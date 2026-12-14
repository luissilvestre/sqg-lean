/-
Bilinear cross-term velocity estimate and continuous dependence of `graphVel` in `C^m` for
`sqg.tex` §13.1 (`Sqg/Strip/RefClose/`).

All results here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`):
1. `graphVel_scaleX_eq`, `graphVel_zero_eq_flat`, `graphVel_none_zero_eq`, `graphVel_zero_indep_x`:
   exact horizontal rescaling and flat-graph identities.
2. `graphVel_cut_sub_zero_eq_series_pub`: Legendre multilinear series representation of
   `graphVel ϱ (some d) P 1 Z - graphVel ϱ (some d) P 1 0` for any small `C³` graph `Z` (proved
   by mollifying `stripExtOp ... Z` via `FinishAux.mollifyAux`, applying public `SQG.Vgraph_cut` +
   `SmoothVel.Tcut_p_sub_zero_eq_tsum` / `Tcut_pZx_eq_tsum`, and passing to the limit via
   `FinishAux.graphScalar_sub_cm_le` + `NearPot.Kd_eq_integral_fderiv`).
3. `graphVel_cut_cross_cm`: uniform-in-`d` bilinear `C^{m+1}` bound `O(δ_b δ_p)` on
   `graphVel_d(Z_b + Z_p) - graphVel_d(Z_b) - graphVel_d(Z_p) + graphVel_d(0)` (`sqg.tex` l.2398).
4. `graphVel_cut_tendsto_cm` and `graphVel_none_tendsto_cm`: uniform-in-parameter `C^m` continuity
   of `(λ, Z) ↦ graphVel ϱ k P λ Z` for both `k = some d` and `k = none` (used to verify
   `RefData.Tendsto` in `FullGraph.lean`).
-/
import Sqg.Strip.RefClose.CmHm
import Sqg.Strip.Finish.GraphCm
import Sqg.Strip.Finish.Mollify

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Finset
open scoped ContDiff Topology

noncomputable section

namespace SQG.RefClose

open SQG.NearPot SQG.Legendre SQG.SmoothVel

/-! ### 1. Exact rescaling and flat-velocity identities -/

lemma physScalar_scaleX_eq (P : Profile) (lam : ℝ) (Z : ℝ × ℝ → ℝ) :
    physScalar P lam Z = physScalar P 1 (fun a => Z (lam * a.1, a.2)) := by
  ext z
  dsimp only [physScalar, graphScalar]
  have heq : ∀ y : ℝ, Z (lam * z.1, y) = Z (lam * (1 * z.1), y) := fun y => by rw [one_mul]
  by_cases h : ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2
  · have h' : ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := by simpa only [← heq] using h
    simp only [h, h', ↓reduceIte]
    congr 2; ext y; simp [heq y]
  · have h' : ¬ ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := by simpa only [← heq] using h
    simp only [h, h', ↓reduceIte]

lemma graphVel_scaleX_eq (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ}
    (hlam : lam ≠ 0) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  simp only [graphVel, physScalar_scaleX_eq P lam Z, div_one, mul_div_cancel₀ _ hlam]

lemma graphVel_zero_eq_flat (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d lam : ℝ)
    (a : ℝ × ℝ) :
    graphVel ϱ (some d) P lam (fun _ => 0) a = Kd ϱ d (fun w => P.b w.2) (a.1 / lam, a.2) := by
  change Kd ϱ d (physScalar P lam (fun _ => 0)) (a.1 / lam, a.2 + 0) = _
  have hsc : physScalar P lam (fun _ => 0) = fun w => P.b w.2 := by
    ext w; dsimp only [physScalar]; exact graphScalar_flat P hP _
  rw [hsc, add_zero]

lemma graphVel_none_zero_eq (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (lam : ℝ)
    (a : ℝ × ℝ) :
    graphVel ϱ none P lam (fun _ => 0) a = (stripU P a.2, 0) := by
  change fullVel ϱ (physScalar P lam (fun _ => 0)) (a.1 / lam, a.2 + 0) = _
  have hsc : physScalar P lam (fun _ => 0) = fun w => P.b w.2 := by
    ext w; dsimp only [physScalar]; exact graphScalar_flat P hP _
  rw [hsc, add_zero]
  exact (fullVel_flat ϱ P hP (a.1 / lam, a.2)).limUnder_eq

/-- Horizontal translation invariance of `Kd ϱ d (fun w => P.b w.2)`. -/
lemma Kd_flat_indep_x (ϱ : GevreyBump) (d : ℝ) (f : ℝ → ℝ) (x₁ x₂ y : ℝ) :
    Kd ϱ d (fun w => f w.2) (x₁, y) = Kd ϱ d (fun w => f w.2) (x₂, y) := by
  have hshift : ∀ t : ℝ, ∀ z : ℝ × ℝ,
      nearPotential ϱ d (fun w => f w.2) (z + (t, 0)) =
        nearPotential ϱ d (fun w => f w.2) z := by
    intro t z
    unfold nearPotential
    have hch := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun z' : ℝ × ℝ => Gcut ϱ d (z + (t, 0) - z') * f z'.2) (t, 0)
    rw [← hch]
    congr 1; funext z'
    have hsub : z + (t, 0) - (z' + (t, 0)) = z - z' := by abel
    have hsnd : (z' + (t, 0)).2 = z'.2 := by simp
    rw [hsub, hsnd]
  have hfd : ∀ v : ℝ × ℝ,
      fderiv ℝ (nearPotential ϱ d (fun w => f w.2)) (x₁, y) v =
      fderiv ℝ (nearPotential ϱ d (fun w => f w.2)) (x₂, y) v := by
    intro v
    have hfun : (fun z : ℝ × ℝ => nearPotential ϱ d (fun w => f w.2) (z + (x₁ - x₂, 0))) =
        nearPotential ϱ d (fun w => f w.2) := funext (hshift (x₁ - x₂))
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := nearPotential ϱ d (fun w => f w.2))
      (x := (x₂, y)) (x₁ - x₂, 0)
    rw [hfun] at hcomp
    have hpt : (x₂, y) + (x₁ - x₂, 0) = (x₁, y) := by ext <;> simp
    rw [hpt] at hcomp
    rw [hcomp]
  unfold Kd
  ext <;> simp [hfd]

lemma graphVel_zero_indep_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d lam₁ lam₂ : ℝ)
    (a : ℝ × ℝ) :
    graphVel ϱ (some d) P lam₁ (fun _ => 0) a = graphVel ϱ (some d) P lam₂ (fun _ => 0) a := by
  rw [graphVel_zero_eq_flat ϱ hP d lam₁ a, graphVel_zero_eq_flat ϱ hP d lam₂ a]
  exact Kd_flat_indep_x ϱ d P.b (a.1 / lam₁) (a.1 / lam₂) a.2

/-! ### 2. Helpers for `env`, `p`, and mollification approximation -/

private lemma profile_p_bounds {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ContDiff ℝ ∞ P.p ∧ (∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0) ∧
    ∃ Mp : ℝ, 0 < Mp ∧ ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ Mp := by
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    unfold Profile.p
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy
      rw [hP.φ_zero y h0 hy]; ring
    · rw [abs_of_nonpos h0] at hy
      rw [← hP.φ_even y, hP.φ_zero (-y) (by linarith) hy]; ring
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have h1 : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
    rw [h1]
    exact (contDiff_infty_iff_deriv.mp hP.b_smooth).2.neg
  have hMp_ex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ M := fun j => by
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ j P.p y‖) :=
      (hp_cd.continuous_iteratedFDeriv (m := j) (by simp)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show -(P.hi + 1) ≤ P.hi + 1 by linarith [hP.lo_pos, hP.lo_lt_hi])) hcont.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j P.p y₀‖, le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-(P.hi + 1)) (P.hi + 1)
    · exact (hy₀ hy).trans (le_max_right _ _)
    · have hopen : IsOpen ((Icc (-P.hi) P.hi)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : y ∈ ((Icc (-P.hi) P.hi)ᶜ : Set ℝ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have hloc : P.p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        exact hp_zero s fun hIoo => hs (abs_le.1 hIoo.2.le)
      have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        cases j with
        | zero => ext; simp
        | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) y
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, h0, norm_zero]
      exact le_max_left _ _
  choose Mpj hMpj_nn hMpj using hMp_ex
  let Mp : ℝ := 1 + ∑ j ∈ range (m + 2), Mpj j
  have hMp_pos : 0 < Mp := by
    have : 0 ≤ ∑ j ∈ range (m + 2), Mpj j := Finset.sum_nonneg fun j _ => hMpj_nn j
    dsimp only [Mp]; linarith
  refine ⟨hp_cd, hp_zero, Mp, hMp_pos, fun j hj y => (hMpj j y).trans ?_⟩
  have hle := Finset.single_le_sum (fun k _ => hMpj_nn k) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  dsimp only [Mp]; linarith

private lemma measurable_rad' : Measurable rad :=
  (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable

private lemma measurable_unitDir' : Measurable unitDir := by
  unfold unitDir
  exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
    (Complex.continuous_ofReal.measurable.comp measurable_rad')

private lemma measurable_K1' (n : ℕ) : Measurable (K1 n) := by
  unfold K1 Lpoly
  refine (measurable_rad'.inv.pow_const (n + 1)).mul ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact Complex.continuous_re.measurable.comp
    ((measurable_unitDir'.pow_const j).mul ((Complex.continuous_conj.measurable.comp measurable_unitDir').pow_const (n - j)))

private lemma measurable_K2' (n : ℕ) : Measurable (K2 n) := by
  unfold K2
  have hconj : Measurable (fun z => starRingEnd ℂ (unitDir z)) :=
    Complex.continuous_conj.measurable.comp measurable_unitDir'
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  have ht1 : Measurable (fun z => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
      (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) :=
    (((measurable_const.mul measurable_fst).mul (measurable_rad'.inv.pow_const (n + 3))).mul
      (Complex.continuous_re.measurable.comp ((measurable_unitDir'.pow_const j).mul (hconj.pow_const (n - j)))))
  have ht2 : Measurable (fun z => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact measurable_const
    · simp only [hj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad'.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir'.pow_const (j - 1))).mul (hconj.pow_const (n - j))))
  have ht3 : Measurable (fun z => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) := by
    by_cases hnj0 : n - j = 0
    · simp only [hnj0, ↓reduceIte]; exact measurable_const
    · simp only [hnj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad'.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir'.pow_const j)).mul (hconj.pow_const (n - j - 1))))
  exact (ht1.add ht2).add ht3

private lemma rad_pow_min_le_env' {n : ℕ} {z : ℝ × ℝ} (hne : z ≠ (0, 0)) :
    (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
      (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
  have hr_pos : 0 < rad z := rad_pos hne
  by_cases h1 : rad z ≤ 1
  · simp only [h1, ↓reduceIte, min_eq_right h1]
    have heq : (rad z)⁻¹ ^ (n + 2) * (rad z) ^ (n + 1) = (rad z)⁻¹ := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
    rw [heq]
  · push Not at h1
    simp only [not_le.2 h1, ↓reduceIte, min_eq_left h1.le, one_pow, mul_one]
    have hinv_le : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    have hpow_le : (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (inv_nonneg.2 hr_pos.le) hinv_le (by omega)
    by_cases hx1 : |z.1| ≤ 1
    · simp only [hx1, ↓reduceIte]
      exact hpow_le.trans (pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv_le)
    · push Not at hx1
      simp only [not_le.2 hx1, ↓reduceIte]
      have hx_pos : 0 < |z.1| := by linarith
      have hx_le_r : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hinv2 : (rad z)⁻¹ ^ 2 ≤ (|z.1| ^ 2)⁻¹ := by
        rw [inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hx_pos) (pow_le_pow_left₀ hx_pos.le hx_le_r 2)
      exact hpow_le.trans hinv2

private lemma deriv_bump_rad_le' (ϱ : GevreyBump) {Mϱ' : ℝ}
    (hMϱ' : ∀ s, |deriv ϱ.toFun s| ≤ Mϱ') {hi d : ℝ} (hhi : 0 < hi) (hd : 4 * (hi + 1) ≤ d)
    (n : ℕ) (z : ℝ × ℝ) :
    |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
      if |z.1| < d / 2 then 0 else Mϱ' * (|z.1| ^ 2)⁻¹ := by
  have hd_pos : 0 < d := by linarith
  by_cases hlt : |z.1| < d / 2
  · simp only [hlt, ↓reduceIte]
    have hdiv : |z.1 / d| < 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith
    rw [(gevreyBump_deriv_props ϱ).1 (z.1 / d) hdiv, mul_zero, abs_zero, zero_mul, zero_mul]
  · simp only [hlt, ↓reduceIte]
    push Not at hlt
    by_cases hge : d ≤ |z.1|
    · have hdiv : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hge
      rw [(gevreyBump_deriv_props ϱ).2.1 (z.1 / d) hdiv, mul_zero, abs_zero, zero_mul, zero_mul]
      have hMnn : 0 ≤ Mϱ' := le_trans (abs_nonneg _) (hMϱ' 0)
      positivity
    · push Not at hge
      have hz1_pos : 0 < |z.1| := by linarith
      have hr_ge : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr_gt1 : 1 < rad z := by linarith
      rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_inv, abs_of_pos hd_pos]
      have hd_inv : d⁻¹ ≤ |z.1|⁻¹ := inv_anti₀ hz1_pos hge.le
      have hr_inv : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
        have h1 : (rad z)⁻¹ ^ (n + 1) ≤ (rad z)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hr_gt1.le) (Nat.succ_pos n)
        rw [pow_one] at h1
        exact h1.trans (inv_anti₀ hz1_pos hr_ge)
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1)
          ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ :=
            mul_le_mul (mul_le_mul hd_inv (hMϱ' _) (abs_nonneg _) (inv_nonneg.2 hz1_pos.le)) hr_inv
              (by positivity) (mul_nonneg (inv_nonneg.2 hz1_pos.le) (le_trans (abs_nonneg _) (hMϱ' 0)))
        _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring

/-- Quantitative `C^k` closeness of `FinishAux.mollifyAux ϱ ε f` to `f` when `f` is `C^{k+1}`
with all derivatives up to `k + 1` bounded by `B`. -/
private lemma mollifyAux_sub_deriv_le (ϱ : GevreyBump) {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (k + 1 : ℕ) f)
    (hfbd : ∀ i ≤ k + 1, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i f z‖ ≤ B) :
    ∀ i ≤ k, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p => FinishAux.mollifyAux ϱ ε f p - f p) z‖ ≤ B * ε := by
  let Iε : ℝ := ∫ y : ℝ × ℝ, FinishAux.mollKer ϱ ε y
  have hIε : 0 < Iε := FinishAux.mollKer_integral_pos ϱ hε
  let K : ℝ × ℝ → ℝ := fun y => Iε⁻¹ * FinishAux.mollKer ϱ ε y
  have hK_nn : ∀ y, 0 ≤ K y := fun y => mul_nonneg (inv_nonneg.2 hIε.le) (FinishAux.mollKer_nonneg ϱ ε y)
  have hK_int : Integrable K volume := (FinishAux.mollKer_integrable ϱ hε).const_mul Iε⁻¹
  have hK_one : ∫ y : ℝ × ℝ, K y = 1 := by
    dsimp only [K, Iε]; rw [integral_const_mul, inv_mul_cancel₀ hIε.ne']
  have hdiff_eq : (fun p => FinishAux.mollifyAux ϱ ε f p - f p) =
      fun p => ∫ y : ℝ × ℝ, K y * (f (p - y) - f p) := by
    funext p
    have hint1 : Integrable (fun y => K y * f (p - y)) volume := by
      refine (hK_int.mul_const B).mono'
        (hK_int.aestronglyMeasurable.mul (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
      exact mul_le_mul_of_nonneg_left (by simpa [norm_iteratedFDeriv_zero] using hfbd 0 (Nat.zero_le _) (p - y)) (hK_nn y)
    have hint2 : Integrable (fun y => K y * f p) volume := hK_int.mul_const (f p)
    have hsplit : (fun y => K y * (f (p - y) - f p)) = fun y => K y * f (p - y) - K y * f p := by
      ext y; ring
    rw [hsplit, integral_sub hint1 hint2, integral_mul_const, hK_one, one_mul]
    unfold FinishAux.mollifyAux
    rw [div_eq_inv_mul, ← integral_const_mul]
    congr 1; congr 1; funext y; dsimp only [K, Iε]; ring
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p y => K y * (f (p - y) - f p)
  let Benv : ℝ × ℝ → ℝ := fun y => (B * ε) * K y
  have hBenv_int : Integrable Benv volume := hK_int.const_mul (B * ε)
  have hBenv_nn : ∀ y, 0 ≤ Benv y := fun y => mul_nonneg (mul_nonneg hB hε.le) (hK_nn y)
  have hF_cd : ∀ y, ContDiff ℝ (k : ℕ) (fun p => F p y) := fun y =>
    contDiff_const.mul (((hf.of_le (by exact_mod_cast Nat.le_succ k)).comp (contDiff_id.sub contDiff_const)).sub
      (hf.of_le (by exact_mod_cast Nat.le_succ k)))
  have hF_meas : ∀ i ≤ k, ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i (fun x => F x y) p) volume := by
    intro i hi p
    have hfi : ContDiff ℝ (i : ℕ) f := hf.of_le (by exact_mod_cast (hi.trans (Nat.le_succ k)))
    have hEq : (fun y => iteratedFDeriv ℝ i (fun x => F x y) p) =
        fun y => K y • (iteratedFDeriv ℝ i f (p - y) - iteratedFDeriv ℝ i f p) := by
      funext y
      have h1 : (fun x => F x y) = K y • ((fun x => f (x + (-y))) - f) := by
        ext x; simp [F, sub_eq_add_neg]
      have hcd_sh : ContDiff ℝ (i : ℕ) (fun x => f (x + (-y))) := hfi.comp (contDiff_id.add contDiff_const)
      rw [h1, iteratedFDeriv_const_smul_apply (a := K y) (f := (fun x => f (x + (-y))) - f)
        ((hcd_sh.sub hfi).contDiffAt),
        iteratedFDeriv_sub_apply (f := fun x => f (x + (-y))) (g := f) hcd_sh.contDiffAt hfi.contDiffAt,
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := f) (-y) p]
      simp only [← sub_eq_add_neg]
    rw [hEq]
    have hcont_d : Continuous (fun y : ℝ × ℝ => iteratedFDeriv ℝ i f (p - y) - iteratedFDeriv ℝ i f p) :=
      ((hfi.continuous_iteratedFDeriv le_rfl).comp (continuous_const.sub continuous_id)).sub continuous_const
    exact hK_int.aestronglyMeasurable.smul hcont_d.aestronglyMeasurable
  have hF_bd : ∀ i ≤ k, ∀ᵐ y ∂volume, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x y) p‖ ≤ Benv y := by
    intro i hi
    refine Eventually.of_forall fun y p => ?_
    have hfi : ContDiff ℝ (i : ℕ) f := hf.of_le (by exact_mod_cast (hi.trans (Nat.le_succ k)))
    have h1 : (fun x => F x y) = K y • ((fun x => f (x + (-y))) - f) := by
      ext x; simp [F, sub_eq_add_neg]
    have hcd_sh : ContDiff ℝ (i : ℕ) (fun x => f (x + (-y))) := hfi.comp (contDiff_id.add contDiff_const)
    rw [h1, iteratedFDeriv_const_smul_apply (a := K y) (f := (fun x => f (x + (-y))) - f)
      ((hcd_sh.sub hfi).contDiffAt),
      iteratedFDeriv_sub_apply (f := fun x => f (x + (-y))) (g := f) hcd_sh.contDiffAt hfi.contDiffAt,
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := f) (-y) p, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hK_nn y)]
    by_cases hy : |y.1| ≤ ε ∧ |y.2| ≤ ε
    · have hnorm_y : ‖(p + -y) - p‖ ≤ ε := by
        rw [add_sub_cancel_left, norm_neg, Prod.norm_def]
        exact max_le (by simpa [Real.norm_eq_abs] using hy.1) (by simpa [Real.norm_eq_abs] using hy.2)
      have hcd_i1 : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ i f) :=
        hf.iteratedFDeriv_right (by norm_cast; omega)
      have hfd_bd : ∀ w : ℝ × ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ i f) w‖ ≤ B := fun w => by
        rw [fderiv_iteratedFDeriv]
        simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact hfbd (i + 1) (Nat.succ_le_succ hi) w
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ i f)
        (fun w _ => hcd_i1.differentiable (by simp) w) (fun w _ => hfd_bd w) convex_univ
        (mem_univ p) (mem_univ (p + -y))
      calc K y * ‖iteratedFDeriv ℝ i f (p + -y) - iteratedFDeriv ℝ i f p‖
          ≤ K y * (B * ‖(p + -y) - p‖) := mul_le_mul_of_nonneg_left hmvt (hK_nn y)
        _ ≤ K y * (B * ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_y hB) (hK_nn y)
        _ = Benv y := by dsimp only [Benv]; ring
    · have hge : ε ≤ |y.1| ∨ ε ≤ |y.2| := by
        rw [not_and_or, not_le, not_le] at hy; exact hy.imp le_of_lt le_of_lt
      have hK0 : K y = 0 := by
        simp [K, FinishAux.mollKer_eq_zero_of_abs_ge ϱ hε hge]
      rw [hK0, zero_mul]; exact hBenv_nn y
  obtain ⟨_, hbd⟩ := contDiff_integral_of_dominated hBenv_int hBenv_nn k F hF_cd hF_meas hF_bd
  intro i hi z
  rw [hdiff_eq]
  calc ‖iteratedFDeriv ℝ i (fun p => ∫ y : ℝ × ℝ, F p y) z‖
      ≤ ∫ y : ℝ × ℝ, Benv y := hbd i hi z
    _ = B * ε := by dsimp only [Benv]; rw [integral_const_mul, hK_one, mul_one]

/-! ### 3. Public Legendre series representation for any small `C³` graph -/

/-- Helper: integrability of each `velTerm1` integrand and uniform bound / summability of `velTerm1`. -/
private lemma velTerm1_int_and_bound (ϱ : GevreyBump) {P : Profile} (_hP : P.IsStrip)
    {Mp : ℝ} (hMp_pos : 0 < Mp) (hp_cd : ContDiff ℝ ∞ P.p)
    (hp_bd : ∀ y : ℝ, |P.p y| ≤ Mp) {d δ : ℝ} (_hd : 4 * (P.hi + 1) ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {Z : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z) (hZ_bd : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) (a : ℝ × ℝ) :
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
    let Renv : ℝ := max 1 (2 * P.hi)
    let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
    (∀ k : ℕ, IntegrableOn (fun z => w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)) S volume) ∧
    (∀ k : ℕ, |velTerm1 P.hi w P.p Z k a| ≤ (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1)) ∧
    Summable (fun k : ℕ => velTerm1 P.hi w P.p Z k a) := by
  intro S Renv w
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * P.hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_bdS : ∫ z in S, env z ≤ 8 * Renv + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by
    have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_m : Measurable w := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hpw : ∀ k : ℕ, ∀ z : ℝ × ℝ, z ≠ (0, 0) →
      |w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| ≤
        Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := fun k z hne => by
    have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    have hdz0 : |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := by
      have h0 := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le 1) a
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hdz : |Z a - Z (a - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdz0.trans
        (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)) (k + 1)
    calc |w z.1| * |K1 (k + 1) z| * |P.p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (k + 1)
        ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
            (hp_bd (a.2 - z.2)) (abs_nonneg _) (by positivity)) hdz (by positivity) (by positivity)
      _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
      _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z :=
          mul_le_mul_of_nonneg_left (rad_pow_min_le_env' hne) (by positivity)
  have hint_n : ∀ k : ℕ, IntegrableOn (fun z => w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)) S volume := by
    intro k
    have hmeas : Measurable (fun z : ℝ × ℝ => w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)) :=
      (((hw_m.comp measurable_fst).mul (measurable_K1' (k + 1))).mul
        (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable
    refine (henv_intS.const_mul (Mp * (1 / 2 : ℝ) ^ (k + 1))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_ne0] with z hne
    rw [Real.norm_eq_abs]; exact hpw k z hne
  have hbd_n : ∀ k : ℕ, |velTerm1 P.hi w P.p Z k a| ≤ (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    unfold velTerm1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have hle : |∫ z in S, w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| ≤
        Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
      calc _ ≤ ∫ z in S, |w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in S, Mp * (1 / 2 : ℝ) ^ (k + 1) * env z :=
            integral_mono_ae (hint_n k).abs (henv_intS.const_mul _) (hae_ne0.mono fun z hne => hpw k z hne)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ∫ z in S, env z := integral_const_mul _ _
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by gcongr
    calc (2 * π)⁻¹ * |∫ z in S, w z.1 * K1 (k + 1) z * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)|
        ≤ (2 * π)⁻¹ * (Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  refine ⟨hint_n, hbd_n, Summable.of_norm_bounded
    (g := fun k => (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _)
    (fun k => by rw [Real.norm_eq_abs]; exact hbd_n k)⟩

/-- Helper: integrability of each `velTerm2` integrand and uniform bound / summability of `velTerm2`. -/
private lemma velTerm2_int_and_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Mp Mϱ' : ℝ} (hMp_pos : 0 < Mp) (hMϱ'_nn : 0 ≤ Mϱ') (hMϱ' : ∀ s, |deriv ϱ.toFun s| ≤ Mϱ')
    (hp_cd : ContDiff ℝ ∞ P.p) (hp_bd : ∀ y : ℝ, |P.p y| ≤ Mp) {d δ : ℝ} (hd : 4 * (P.hi + 1) ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) {Z : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z) (hZ_bd : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) (a : ℝ × ℝ) :
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
    let Renv : ℝ := max 1 (2 * P.hi)
    let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
    let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
    (∀ k : ℕ, IntegrableOn (fun z => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)) S volume) ∧
    (∀ k : ℕ, |velTerm2 P.hi w w' P.p Z k a| ≤ (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1)) ∧
    Summable (fun k : ℕ => velTerm2 P.hi w w' P.p Z k a) := by
  intro S Renv w w'
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * P.hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_bdS : ∫ z in S, env z ≤ 8 * Renv + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by
    have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_m : Measurable w := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hw'_m : Measurable w' :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).measurable
  have hdom2 : ∀ (k : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
      (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1) ≤
        ((k : ℝ) + 1) * (Mϱ' + 3) * env z := by
    intro k z hne
    have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    have h1 : |w' z.1| * |K1 k z| * (min 1 (rad z)) ^ (k + 1) ≤ Mϱ' * env z := by
      have h1a : |w' z.1| * |K1 k z| * (min 1 (rad z)) ^ (k + 1) ≤
          |w' z.1| * (rad z)⁻¹ ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_K1_le k hne) (abs_nonneg _)) (by positivity)
      refine h1a.trans ((deriv_bump_rad_le' ϱ hMϱ' hhi_pos hd k z).trans ?_)
      split_ifs with hlt_half
      · exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hlt_half
        have hz1_gt1 : 1 < |z.1| := by linarith
        have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
        rw [henv_eq]
    have h2 : |w z.1| * |K2 k z| * (min 1 (rad z)) ^ (k + 1) ≤ 3 * ((k : ℝ) + 1) * env z := by
      have h3 : 3 * (k : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) := by linarith
      calc |w z.1| * |K2 k z| * (min 1 (rad z)) ^ (k + 1)
          ≤ 1 * ((3 * (k : ℝ) + 1) * (rad z)⁻¹ ^ (k + 2)) * (min 1 (rad z)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hw1 z.1) (abs_K2_le k hne) (abs_nonneg _) zero_le_one) (by positivity)
        _ = (3 * (k : ℝ) + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
        _ ≤ (3 * ((k : ℝ) + 1)) * env z :=
            mul_le_mul h3 (rad_pow_min_le_env' hne) (by positivity) (by positivity)
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  have hpw : ∀ k : ℕ, ∀ z : ℝ × ℝ, z ≠ (0, 0) →
      |(w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| ≤
        Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := fun k z hne => by
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    rw [abs_mul, abs_mul, abs_pow]
    have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
      calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
        _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
    have hdz0 : |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := by
      have h0 := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le 1) a
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hdz : |Z a - Z (a - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdz0.trans
        (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)) (k + 1)
    calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (k + 1)
        ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
          mul_le_mul (mul_le_mul hker (hp_bd (a.2 - z.2)) (abs_nonneg _) (by positivity)) hdz (by positivity) (by positivity)
      _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
      _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
          mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
      _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
  have hint_n : ∀ k : ℕ, IntegrableOn (fun z => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) *
      (Z a - Z (a - z)) ^ (k + 1)) S volume := by
    intro k
    have hmeas : Measurable (fun z : ℝ × ℝ => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) *
        (Z a - Z (a - z)) ^ (k + 1)) :=
      ((((hw'_m.comp measurable_fst).mul (measurable_K1' k)).add
        ((hw_m.comp measurable_fst).mul (measurable_K2' k))).mul
        (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable
    refine (henv_intS.const_mul (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_ne0] with z hne
    rw [Real.norm_eq_abs]; exact hpw k z hne
  have hbd_n : ∀ k : ℕ, |velTerm2 P.hi w w' P.p Z k a| ≤
      (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    unfold velTerm2
    rw [abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℝ)⁻¹))]
    have hle : |∫ z in S, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| ≤
        Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
      calc _ ≤ ∫ z in S, |(w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in S, Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z :=
            integral_mono_ae (hint_n k).abs (henv_intS.const_mul _) (hae_ne0.mono fun z hne => hpw k z hne)
        _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * ∫ z in S, env z := integral_const_mul _ _
        _ ≤ Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by gcongr
    have hkne : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc (2 * π)⁻¹ * ((k + 1 : ℝ)⁻¹) * |∫ z in S, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (a.2 - z.2) * (Z a - Z (a - z)) ^ (k + 1)|
        ≤ (2 * π)⁻¹ * ((k + 1 : ℝ)⁻¹) * (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by field_simp
  refine ⟨hint_n, hbd_n, Summable.of_norm_bounded
    (g := fun k => (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _)
    (fun k => by rw [Real.norm_eq_abs]; exact hbd_n k)⟩

set_option maxHeartbeats 600000 in
/-- For `d ≥ 4 * (P.hi + 1)` and any small `C³` graph `Z` with global `C³` extension `Ze`,
`graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 0 a` equals the Legendre velocity series
`(∑' n, velTerm1 ... Ze n a, ∑' n, velTerm2 ... Ze n a)` for all `a.2 ∈ P.E`. -/
theorem graphVel_cut_sub_zero_eq_series_pub (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ {d δe : ℝ}, 4 * (P.hi + 1) ≤ d → 0 ≤ δe → δe ≤ ε₀ →
        ∀ {Z Ze : ℝ × ℝ → ℝ},
          ContDiff ℝ (3 : ℕ) Ze →
          (∀ i ≤ 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe) →
          (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q) →
          ∀ {a : ℝ × ℝ}, a.2 ∈ P.E →
            graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
              (∑' n : ℕ, velTerm1 P.hi (fun u => ϱ.toFun (u / d)) P.p Ze n a,
               ∑' n : ℕ, velTerm2 P.hi (fun u => ϱ.toFun (u / d))
                 (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) P.p Ze n a) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, hp_zero, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds hP 1
  have hp_bd0 : ∀ y : ℝ, |P.p y| ≤ Mp := fun y => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hp_bd 0 (Nat.zero_le _) y
  obtain ⟨ε_gs, hε_gs_pos, C_gs, hC_gs_nn, hGS⟩ := FinishAux.graphScalar_contDiff_and_bounds hP 2 (by norm_num)
  obtain ⟨ε_sub, hε_sub_pos, C_sub, hC_sub_nn, hSub⟩ := FinishAux.graphScalar_sub_cm_le hP 1
  obtain ⟨CK, hCK_nn, hMollSm⟩ := FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  obtain ⟨_, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let ε₀ : ℝ := min (min (min ε_gs ε_sub) (min (P.lo / 2) (1 / 4))) (1 / 4)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (lt_min hε_gs_pos hε_sub_pos) (lt_min (by linarith [hP.lo_pos]) (by norm_num))) (by norm_num)
  refine ⟨ε₀, hε₀_pos, min_le_right _ _, ?_⟩
  intro d δe hd hδe0 hδe Z Ze hZe_cd hZe_bd hZe_eq a ha
  have hd_pos : 0 < d := by linarith
  have hδe_gs : δe ≤ ε_gs := hδe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδe_sub : δe ≤ ε_sub := hδe.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδe_lo : δe ≤ P.lo / 2 := hδe.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδe_4 : δe ≤ 1 / 4 := hδe.trans (min_le_right _ _)
  have hZ_cm3 : CmLe P 3 Z δe :=
    CmLe_congr hZe_eq (CmLe_of_contDiff hP hZe_cd fun i hi q _ => hZe_bd i hi q)
  have hZ_ok : GraphOK P Z := graphOK_of_cmLe hP hδe_lo (by linarith) (CmLe_mono_m (by omega) hZ_cm3)
  let eps : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp only [eps]; positivity
  let Zn : ℕ → ℝ × ℝ → ℝ := fun n => FinishAux.mollifyAux ϱ (eps n) Ze
  have hZn_cd3 : ∀ n, ContDiff ℝ (3 : ℕ) (Zn n) ∧
      ∀ i ≤ 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (Zn n) q‖ ≤ δe :=
    fun n => FinishAux.mollifyAux_deriv_le_of_f ϱ (heps_pos n) 3 hδe0 hZe_cd hZe_bd
  have hZn_smooth : ∀ n, SmoothBdd P (Zn n) := by
    intro n k
    have hZe0 : ∀ p, |Ze p| ≤ δe := fun p => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 3) p
    obtain ⟨hsm, hbd⟩ := hMollSm (heps_pos n) hδe0 hZe_cd.continuous hZe0
    let M_k : ℝ := ∑ j ∈ range (k + 1), CK j * (eps n)⁻¹ ^ j * δe
    refine ⟨M_k, CmLe_of_contDiff hP (hsm.of_le (by simp)) fun i hi q _ => ?_⟩
    exact (hbd i q).trans (Finset.single_le_sum (f := fun j => CK j * (eps n)⁻¹ ^ j * δe)
      (fun j _ => by have := hCK_nn j; positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hZn_ok : ∀ n, GraphOK P (Zn n) := fun n =>
    graphOK_of_cmLe hP hδe_lo (by linarith)
      (CmLe_mono_m (by omega) (CmLe_of_contDiff hP (hZn_cd3 n).1 fun i hi q _ => (hZn_cd3 n).2 i hi q))
  have h0_ok : GraphOK P (fun _ => 0) :=
    graphOK_of_cmLe hP (by linarith [hP.lo_pos]) (by norm_num) (CmLe_zero P hP 1 le_rfl)
  have h0_sm : SmoothBdd P (fun _ : ℝ × ℝ => (0 : ℝ)) := fun k => ⟨0, CmLe_zero P hP k le_rfl⟩
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP.lo_pos
  have hseries_n : ∀ n : ℕ,
      graphVel ϱ (some d) P 1 (Zn n) a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
        (∑' k : ℕ, velTerm1 P.hi (fun u => ϱ.toFun (u / d)) P.p (Zn n) k a,
         ∑' k : ℕ, velTerm2 P.hi (fun u => ϱ.toFun (u / d))
           (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) P.p (Zn n) k a) := by
    intro n
    rw [Vgraph_cut ϱ P hP d 1 hd_pos zero_lt_one (Zn n) (hZn_smooth n) (hZn_ok n) a ha,
        Vgraph_cut ϱ P hP d 1 hd_pos zero_lt_one (fun _ => 0) h0_sm h0_ok a ha]
    have hZn_cd2 : ContDiff ℝ (2 : ℕ) (Zn n) := (hZn_cd3 n).1.of_le (by norm_cast)
    have hZn_bd2 : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i (Zn n) q‖ ≤ δe := fun i hi q =>
      (hZn_cd3 n).2 i (by omega) q
    ext
    · simp only [Prod.fst_sub, Tcut, div_one, add_zero, sub_zero, hE_eq]
      exact Tcut_p_sub_zero_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi hp_cd hp_zero hd hδe0 hδe_4 hZn_cd2 hZn_bd2 ha.2
    · simp only [Prod.snd_sub, one_mul, deriv_const, mul_zero, Tcut, div_one, integral_zero, sub_zero, hE_eq]
      exact Tcut_pZx_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi hp_cd hp_zero hd hδe0 hδe_4 hZn_cd2 hZn_bd2 ha.2
  have hshift_int : ∀ (p : ℝ × ℝ) (g : ℝ × ℝ → ℝ),
      (∫ z' : ℝ × ℝ, Gcut ϱ d (p - z') * g z') = ∫ w : ℝ × ℝ, Gcut ϱ d w * g (p - w) := fun p g => by
    have h1 : (fun z' : ℝ × ℝ => Gcut ϱ d (p - z') * g z') =
        fun z' => (fun w => Gcut ϱ d w * g (p - w)) (p - z') := by
      funext z'; simp [sub_sub_cancel]
    rw [h1]
    exact MeasureTheory.integral_sub_left_eq_self (fun w : ℝ × ℝ => Gcut ϱ d w * g (p - w)) volume p
  -- Limit 1 (LHS): `graphVel ϱ (some d) P 1 (Zn n) a → graphVel ϱ (some d) P 1 Z a` as `n → ∞`!
  have hLHS_lim : Tendsto (fun n => graphVel ϱ (some d) P 1 (Zn n) a - graphVel ϱ (some d) P 1 (fun _ => 0) a)
      atTop (𝓝 (graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a)) := by
    refine Tendsto.sub ?_ tendsto_const_nhds
    have hphys1 : ∀ (Z' : ℝ × ℝ → ℝ), physScalar P 1 Z' = graphScalar P Z' := fun Z' => by
      ext z; simp [physScalar]
    simp only [graphVel, selfVel, hphys1, div_one]
    have hZ_gs := hGS Z hZ_ok (CmLe_mono_C hδe_gs (CmLe_mono_m (by omega) hZ_cm3))
    have hZn_gs : ∀ n, ContDiff ℝ (2 : ℕ) (graphScalar P (Zn n)) ∧
        ∀ j ≤ 2, ∀ p, ‖iteratedFDeriv ℝ j (graphScalar P (Zn n)) p‖ ≤ C_gs := fun n =>
      hGS (Zn n) (hZn_ok n) (CmLe_mono_C hδe_gs (CmLe_mono_m (by omega)
        (CmLe_of_contDiff hP (hZn_cd3 n).1 fun i hi q _ => (hZn_cd3 n).2 i hi q)))
    have hKd_Z : Kd ϱ d (graphScalar P Z) (a.1, a.2 + Z a) =
        (-(∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) (0, 1)),
          ∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) (1, 0)) := by
      rw [Kd_eq_integral_fderiv ϱ hd_pos C_gs hZ_gs.1.continuous
        (hZ_gs.1.continuous_fderiv (by simp))
        (fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZ_gs.2 0 (Nat.zero_le 2) p)
        (fun p => by simpa [norm_iteratedFDeriv_one] using hZ_gs.2 1 (by omega) p)
        (fun p => (hZ_gs.1.differentiable (by simp) p).hasFDerivAt)]
      ext
      · simp only [neg_inj]; exact hshift_int _ _
      · exact hshift_int _ _
    have hKd_Zn : ∀ n, Kd ϱ d (graphScalar P (Zn n)) (a.1, a.2 + Zn n a) =
        (-(∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) (0, 1)),
          ∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) (1, 0)) := by
      intro n
      rw [Kd_eq_integral_fderiv ϱ hd_pos C_gs (hZn_gs n).1.continuous
        ((hZn_gs n).1.continuous_fderiv (by simp))
        (fun p => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hZn_gs n).2 0 (Nat.zero_le 2) p)
        (fun p => by simpa [norm_iteratedFDeriv_one] using (hZn_gs n).2 1 (by omega) p)
        (fun p => ((hZn_gs n).1.differentiable (by simp) p).hasFDerivAt)]
      ext
      · simp only [neg_inj]; exact hshift_int _ _
      · exact hshift_int _ _
    have hGcut_int : Integrable (fun w : ℝ × ℝ => |Gcut ϱ d w|) volume :=
      (NearPot.Gcut_integrable ϱ hd_pos).norm
    have hZn_close : ∀ n, ∀ r ≤ 2, ∀ q : ℝ × ℝ,
        ‖iteratedFDeriv ℝ r (fun p => Zn n p - Ze p) q‖ ≤ δe * eps n :=
      fun n => mollifyAux_sub_deriv_le ϱ (heps_pos n) hδe0 2 hZe_cd hZe_bd
    have hZn_a_lim : Tendsto (fun n => Zn n a) atTop (𝓝 (Z a)) := by
      rw [← hZe_eq a ⟨mem_univ _, ha⟩]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa [norm_iteratedFDeriv_zero] using hZn_close n 0 (Nat.zero_le 2) a) ?_)
      have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [eps, mul_zero] using ht.const_mul δe
    let R : ℝ := |a.1| + d + 2
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hcomp_lim : ∀ (v : ℝ × ℝ), ‖v‖ = 1 →
        Tendsto (fun n => ∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v)
          atTop (𝓝 (∫ w : ℝ × ℝ, Gcut ϱ d w * fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v)) := by
      intro v hv
      refine tendsto_integral_of_dominated_convergence (fun w => C_gs * |Gcut ϱ d w|)
        (fun n => (NearPot.Gcut_integrable ϱ hd_pos).aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (((hZn_gs n).1.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (hGcut_int.const_mul C_gs)
        (fun n => Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          have hfd : |fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v| ≤ C_gs := by
            calc |fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v|
                ≤ ‖fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w)‖ * ‖v‖ :=
                  (fderiv ℝ (graphScalar P (Zn n)) _).le_opNorm v
              _ ≤ C_gs * 1 := by
                  rw [hv, ← norm_iteratedFDeriv_one]
                  exact mul_le_mul_of_nonneg_right ((hZn_gs n).2 1 (by omega) _) zero_le_one
              _ = C_gs := mul_one _
          calc |Gcut ϱ d w| * |fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v|
              ≤ |Gcut ϱ d w| * C_gs := mul_le_mul_of_nonneg_left hfd (abs_nonneg _)
            _ = C_gs * |Gcut ϱ d w| := mul_comm _ _)
        (Eventually.of_forall fun w => ?_)
      by_cases hw : d ≤ |w.1|
      · have hG0 : Gcut ϱ d w = 0 := by
          unfold Gcut
          have h1 : 1 ≤ |w.1 / d| := by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hw
          obtain ⟨r, hr1, hr0⟩ := ϱ.support
          rw [hr0 _ (hr1.le.trans h1), zero_mul, zero_div]
        simp [hG0]
      · push Not at hw
        have hltR : |(a.1 - w.1)| < R := by
          dsimp only [R]; have := abs_sub a.1 w.1; linarith
        have hdiff_lim : Tendsto (fun n => fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v -
            fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v) atTop (𝓝 0) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
          simp only [sub_zero]
          have hpt_lim : Tendsto (fun n => ‖fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w) v -
              fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v‖) atTop (𝓝 0) := by
            have hc : Continuous (fun y : ℝ => fderiv ℝ (graphScalar P Z) ((a.1, a.2 + y) - w) v) :=
              (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
                ((hZ_gs.1.continuous_fderiv (by simp)).comp
                  (((continuous_const.prodMk (continuous_const.add continuous_id)).sub continuous_const)))
            have ht := (hc.tendsto (Z a)).comp hZn_a_lim
            exact tendsto_iff_norm_sub_tendsto_zero.mp ht
          have hsub_lim : Tendsto (fun n => C_sub * (δe * eps n)) atTop (𝓝 0) := by
            have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            simpa [eps, mul_zero] using (ht.const_mul δe).const_mul C_sub
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hsub_lim.add hpt_lim)
          have htri : ‖fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v -
                fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v‖ ≤
              ‖fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v -
                fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w) v‖ +
              ‖fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w) v -
                fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          refine htri.trans (add_le_add ?_ le_rfl)
          have hSub_n := hSub (Zn n) Z R (δe * eps n) hR_pos (mul_nonneg hδe0 (heps_pos n).le)
            (hZn_ok n) hZ_ok
            (CmLe_mono_C hδe_sub (CmLe_mono_m (by omega)
              (CmLe_of_contDiff hP (hZn_cd3 n).1 fun i hi q _ => (hZn_cd3 n).2 i hi q)))
            (CmLe_mono_C hδe_sub (CmLe_mono_m (by omega) hZ_cm3))
            (fun r hr q hq => by
              have hcongr : iteratedFDerivWithin ℝ r (fun z => Zn n z - Z z) (univ ×ˢ P.E) q =
                  iteratedFDerivWithin ℝ r (fun z => Zn n z - Ze z) (univ ×ˢ P.E) q :=
                (iteratedFDerivWithin_congr (f₁ := fun z => Zn n z - Z z) (f := fun z => Zn n z - Ze z)
                  (fun p hp => by dsimp only; rw [hZe_eq p hp])
                  (show q ∈ univ ×ˢ P.E from ⟨mem_univ _, hq.2⟩)) r
              rw [hcongr, iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP)
                ((((hZn_cd3 n).1.sub hZe_cd).of_le (by exact_mod_cast (show r ≤ 3 by omega))).contDiffAt)
                ⟨mem_univ _, hq.2⟩]
              exact hZn_close n r hr q)
            1 le_rfl ((a.1, a.2 + Zn n a) - w) (by simpa using hltR)
          rw [norm_iteratedFDeriv_one] at hSub_n
          change ‖fderiv ℝ (graphScalar P (Zn n) - graphScalar P Z) ((a.1, a.2 + Zn n a) - w)‖ ≤ _ at hSub_n
          rw [fderiv_sub (((hZn_gs n).1.differentiable (by simp) _)) ((hZ_gs.1.differentiable (by simp) _))] at hSub_n
          calc ‖fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v -
                fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w) v‖
              = ‖(fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) -
                  fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w)) v‖ := rfl
            _ ≤ ‖fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) -
                  fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Zn n a) - w)‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ v
            _ ≤ C_sub * (δe * eps n) * 1 := by rw [hv]; exact mul_le_mul_of_nonneg_right hSub_n zero_le_one
            _ = C_sub * (δe * eps n) := mul_one _
        have hf_lim : Tendsto (fun n => fderiv ℝ (graphScalar P (Zn n)) ((a.1, a.2 + Zn n a) - w) v)
            atTop (𝓝 (fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v)) := by
          simpa using hdiff_lim.add_const (fderiv ℝ (graphScalar P Z) ((a.1, a.2 + Z a) - w) v)
        exact hf_lim.const_mul (Gcut ϱ d w)
    rw [hKd_Z]
    simp_rw [hKd_Zn]
    exact (hcomp_lim (0, 1) (by simp [Prod.norm_def])).neg.prodMk_nhds
      (hcomp_lim (1, 0) (by simp [Prod.norm_def]))
  -- Limit 2 (RHS): dominated convergence of the `tsum` and integrals as `n → ∞`!
  let Renv : ℝ := max 1 (2 * P.hi)
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * P.hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hZn_pt_lim : ∀ q : ℝ × ℝ, Tendsto (fun n => Zn n q) atTop (𝓝 (Ze q)) := fun q => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by
        simpa [norm_iteratedFDeriv_zero] using
          mollifyAux_sub_deriv_le ϱ (heps_pos n) hδe0 2 hZe_cd hZe_bd 0 (Nat.zero_le 2) q) ?_)
    have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [eps, mul_zero] using ht.const_mul δe
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by
    have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_m : Measurable w := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hw'_m : Measurable w' :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).measurable
  have hRHS1_lim : Tendsto (fun n => ∑' k : ℕ, velTerm1 P.hi w P.p (Zn n) k a)
      atTop (𝓝 (∑' k : ℕ, velTerm1 P.hi w P.p Ze k a)) := by
    let u : ℕ → ℝ := fun k => (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1)
    have hu_sum : Summable u :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _
    refine tendsto_tsum_of_dominated_convergence hu_sum (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · unfold velTerm1
      refine Tendsto.const_mul (2 * π)⁻¹ ?_
      refine tendsto_integral_of_dominated_convergence (fun z => Mp * (1 / 2 : ℝ) ^ (k + 1) * env z)
        (fun n => ((((hw_m.comp measurable_fst).mul (measurable_K1' (k + 1))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub ((hZn_cd3 n).1.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable).aestronglyMeasurable)
        (henv_intS.const_mul _)
        (fun n => by
          filter_upwards [hae_ne0] with z hne
          have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
          have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
          have hdz0 : |Zn n a - Zn n (a - z)| ≤ 2 * δe * min 1 (rad z) := by
            have h0 := norm_iteratedFDeriv_diff_le (m := 1) hδe0 (hZn_cd3 n).1 (hZn_cd3 n).2 z (j := 0) (Nat.zero_le 2) a
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
          have hdz : |Zn n a - Zn n (a - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdz0.trans
              (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)) (k + 1)
          calc |w z.1| * |K1 (k + 1) z| * |P.p (a.2 - z.2)| * |Zn n a - Zn n (a - z)| ^ (k + 1)
              ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
                  (hp_bd0 (a.2 - z.2)) (abs_nonneg _) (by positivity)) hdz (by positivity) (by positivity)
            _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
            _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z :=
                mul_le_mul_of_nonneg_left (rad_pow_min_le_env' hne) (by positivity))
        (Eventually.of_forall fun z =>
          (((hZn_pt_lim a).sub (hZn_pt_lim (a - z))).pow (k + 1)).const_mul _)
    · rw [Real.norm_eq_abs]
      exact (velTerm1_int_and_bound ϱ hP hMp_pos hp_cd hp_bd0 hd hδe0 hδe_4
        ((hZn_cd3 n).1.of_le (by norm_cast)) (fun i hi q => (hZn_cd3 n).2 i (by omega) q) a).2.1 k
  have hRHS2_lim : Tendsto (fun n => ∑' k : ℕ, velTerm2 P.hi w w' P.p (Zn n) k a)
      atTop (𝓝 (∑' k : ℕ, velTerm2 P.hi w w' P.p Ze k a)) := by
    let u : ℕ → ℝ := fun k => (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1)
    have hu_sum : Summable u :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _
    refine tendsto_tsum_of_dominated_convergence hu_sum (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · unfold velTerm2
      refine Tendsto.const_mul (-(2 * π)⁻¹ * ((k + 1 : ℝ)⁻¹)) ?_
      refine tendsto_integral_of_dominated_convergence
        (fun z => Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z)
        (fun n => (((((hw'_m.comp measurable_fst).mul (measurable_K1' k)).add
          ((hw_m.comp measurable_fst).mul (measurable_K2' k))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub ((hZn_cd3 n).1.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable).aestronglyMeasurable)
        (henv_intS.const_mul _)
        (fun n => by
          filter_upwards [hae_ne0] with z hne
          have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
          have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
          have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
            calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
              _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
          have hdz0 : |Zn n a - Zn n (a - z)| ≤ 2 * δe * min 1 (rad z) := by
            have h0 := norm_iteratedFDeriv_diff_le (m := 1) hδe0 (hZn_cd3 n).1 (hZn_cd3 n).2 z (j := 0) (Nat.zero_le 2) a
            simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
          have hdz : |Zn n a - Zn n (a - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdz0.trans
              (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)) (k + 1)
          have hdom2_k : (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1) ≤
              ((k : ℝ) + 1) * (Mϱ' + 3) * env z := by
            have henv_nn : 0 ≤ env z := by dsimp only [env]; split_ifs <;> positivity
            have h1 : |w' z.1| * |K1 k z| * (min 1 (rad z)) ^ (k + 1) ≤ Mϱ' * env z := by
              have h1a : |w' z.1| * |K1 k z| * (min 1 (rad z)) ^ (k + 1) ≤
                  |w' z.1| * (rad z)⁻¹ ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_K1_le k hne) (abs_nonneg _)) (by positivity)
              refine h1a.trans ((deriv_bump_rad_le' ϱ hMϱ' hhi_pos hd k z).trans ?_)
              split_ifs with hlt_half
              · exact mul_nonneg hMϱ'_nn henv_nn
              · push Not at hlt_half
                have hz1_gt1 : 1 < |z.1| := by linarith
                have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
                have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
                  dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
                rw [henv_eq]
            have h2 : |w z.1| * |K2 k z| * (min 1 (rad z)) ^ (k + 1) ≤ 3 * ((k : ℝ) + 1) * env z := by
              have h3 : 3 * (k : ℝ) + 1 ≤ 3 * ((k : ℝ) + 1) := by linarith
              calc |w z.1| * |K2 k z| * (min 1 (rad z)) ^ (k + 1)
                  ≤ 1 * ((3 * (k : ℝ) + 1) * (rad z)⁻¹ ^ (k + 2)) * (min 1 (rad z)) ^ (k + 1) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul (hw1 z.1) (abs_K2_le k hne) (abs_nonneg _) zero_le_one) (by positivity)
                _ = (3 * (k : ℝ) + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
                _ ≤ (3 * ((k : ℝ) + 1)) * env z :=
                    mul_le_mul h3 (rad_pow_min_le_env' hne) (by positivity) (by positivity)
            rw [add_mul]
            have h1le : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn henv_nn
            nlinarith
          calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (a.2 - z.2)| * |Zn n a - Zn n (a - z)| ^ (k + 1)
              ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                mul_le_mul (mul_le_mul hker (hp_bd0 (a.2 - z.2)) (abs_nonneg _) (by positivity)) hdz (by positivity) (by positivity)
            _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
            _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
                mul_le_mul_of_nonneg_left hdom2_k (by positivity)
            _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring)
        (Eventually.of_forall fun z =>
          (((hZn_pt_lim a).sub (hZn_pt_lim (a - z))).pow (k + 1)).const_mul _)
    · rw [Real.norm_eq_abs]
      exact (velTerm2_int_and_bound ϱ hP hMp_pos hMϱ'_nn hMϱ' hp_cd hp_bd0 hd hδe0 hδe_4
        ((hZn_cd3 n).1.of_le (by norm_cast)) (fun i hi q => (hZn_cd3 n).2 i (by omega) q) a).2.1 k
  have hRHS_lim : Tendsto (fun n => graphVel ϱ (some d) P 1 (Zn n) a - graphVel ϱ (some d) P 1 (fun _ => 0) a)
      atTop (𝓝 (∑' k : ℕ, velTerm1 P.hi w P.p Ze k a, ∑' k : ℕ, velTerm2 P.hi w w' P.p Ze k a)) := by
    simp_rw [hseries_n]
    exact hRHS1_lim.prodMk_nhds hRHS2_lim
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-! ### 4. Bilinear cross-term `C^{m+1}` bound (`graphVel_cut_cross_cm`, `sqg.tex` l.2398) -/

/-- Exact binomial identity for `(a + b)^(n + 1) - a^(n + 1) - b^(n + 1)`. -/
private lemma add_pow_sub_sub_eq_sum (a b : ℝ) (n : ℕ) :
    (a + b) ^ (n + 1) - a ^ (n + 1) - b ^ (n + 1) =
      ∑ k ∈ Finset.Ico 1 (n + 1), ((n + 1).choose k : ℝ) * a ^ k * b ^ (n + 1 - k) := by
  rw [add_pow]
  have hsplit : Finset.range (n + 2) = insert 0 (insert (n + 1) (Finset.Ico 1 (n + 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ insert (n + 1) (Finset.Ico 1 (n + 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hn1_not : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
  rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hn1_not]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_self, Nat.choose_self, mul_one]
  have hre : ∑ k ∈ Finset.Ico 1 (n + 1), a ^ k * b ^ (n + 1 - k) * ((n + 1).choose k : ℝ) =
      ∑ k ∈ Finset.Ico 1 (n + 1), ((n + 1).choose k : ℝ) * a ^ k * b ^ (n + 1 - k) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hre]; ring

/-- `C^{m+1}` bound on the cross-polynomial
`a ↦ p(a.2 - z.2) * ((ΔZb + ΔZp)^(n+1) - ΔZb^(n+1) - ΔZp^(n+1))`. -/
private lemma norm_iteratedFDeriv_p_mul_cross_pow_le {m : ℕ} {p : ℝ → ℝ} {Mp : ℝ} (hMp : 0 ≤ Mp)
    (hp_cd : ContDiff ℝ ∞ p) (hp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ Mp)
    {Zb Zp : ℝ × ℝ → ℝ} {δb δp : ℝ} (hδb0 : 0 ≤ δb) (hδb : δb ≤ 1 / 8)
    (hδp0 : 0 ≤ δp) (hδp : δp ≤ 1 / 8)
    (hZb_cd : ContDiff ℝ (m + 2 : ℕ) Zb) (hZb_bd : ∀ i ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ i Zb q‖ ≤ δb)
    (hZp_cd : ContDiff ℝ (m + 2 : ℕ) Zp) (hZp_bd : ∀ i ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ i Zp q‖ ≤ δp)
    (z : ℝ × ℝ) (n : ℕ) {i : ℕ} (hi : i ≤ m + 1) (a : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => p (x.2 - z.2) *
      (((Zb x + Zp x) - (Zb (x - z) + Zp (x - z))) ^ (n + 1) -
        (Zb x - Zb (x - z)) ^ (n + 1) - (Zp x - Zp (x - z)) ^ (n + 1))) a‖ ≤
      32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δb * δp * (min 1 (rad z)) ^ (n + 1) := by
  let pz : ℝ × ℝ → ℝ := fun x => p (x.2 - z.2)
  let gb : ℝ × ℝ → ℝ := fun x => Zb x - Zb (x - z)
  let gp : ℝ × ℝ → ℝ := fun x => Zp x - Zp (x - z)
  have hpz_cd : ContDiff ℝ (m + 1 : ℕ) pz :=
    (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
  have hgb_cd : ContDiff ℝ (m + 1 : ℕ) gb :=
    (hZb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
      ((hZb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
  have hgp_cd : ContDiff ℝ (m + 1 : ℕ) gp :=
    (hZp_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
      ((hZp_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
  have hrew : (fun x : ℝ × ℝ => p (x.2 - z.2) *
        (((Zb x + Zp x) - (Zb (x - z) + Zp (x - z))) ^ (n + 1) -
          (Zb x - Zb (x - z)) ^ (n + 1) - (Zp x - Zp (x - z)) ^ (n + 1))) =
      fun x => ∑ k ∈ Finset.Ico 1 (n + 1),
        ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k)) := by
    funext x
    have hab : (Zb x + Zp x) - (Zb (x - z) + Zp (x - z)) = gb x + gp x := by dsimp only [gb, gp]; ring
    rw [hab, add_pow_sub_sub_eq_sum (gb x) (gp x) n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [pz]; simp [smul_eq_mul]; ring
  rw [hrew]
  have hsum_apply : iteratedFDeriv ℝ i (fun x => ∑ k ∈ Finset.Ico 1 (n + 1),
        ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k))) a =
      ∑ k ∈ Finset.Ico 1 (n + 1), ((n + 1).choose k : ℝ) •
        iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n + 1 - k)) a := by
    have hfin : ∀ s : Finset ℕ,
        iteratedFDeriv ℝ i (fun x => ∑ k ∈ s, ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k))) a =
        ∑ k ∈ s, ((n + 1).choose k : ℝ) • iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n + 1 - k)) a := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        cases i with
        | zero => ext; simp
        | succ i' => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i') (0 : ℝ)) a
      | insert k₀ s hk₀ ih =>
        have hfun : (fun x => ∑ k ∈ insert k₀ s, ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k))) =
            (fun x => ((n + 1).choose k₀ : ℝ) • ((pz x * gb x ^ k₀) * gp x ^ (n + 1 - k₀))) +
            (fun x => ∑ k ∈ s, ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k))) := by
          funext x; exact Finset.sum_insert hk₀
        have hi_le : ((i : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
        have hcd1 : ContDiff ℝ (i : ℕ) (fun x => ((n + 1).choose k₀ : ℝ) • ((pz x * gb x ^ k₀) * gp x ^ (n + 1 - k₀))) := by
          simpa only [smul_eq_mul] using
            ((contDiff_const (c := ((n + 1).choose k₀ : ℝ))).mul ((hpz_cd.mul (hgb_cd.pow k₀)).mul (hgp_cd.pow (n + 1 - k₀)))).of_le hi_le
        have hcd2 : ContDiff ℝ (i : ℕ) (fun x => ∑ k ∈ s, ((n + 1).choose k : ℝ) • ((pz x * gb x ^ k) * gp x ^ (n + 1 - k))) :=
          ContDiff.sum fun k _ => by
            simpa only [smul_eq_mul] using
              ((contDiff_const (c := ((n + 1).choose k : ℝ))).mul ((hpz_cd.mul (hgb_cd.pow k)).mul (hgp_cd.pow (n + 1 - k)))).of_le hi_le
        rw [hfun, iteratedFDeriv_add_apply hcd1.contDiffAt hcd2.contDiffAt, ih, Finset.sum_insert hk₀]
        congr 1
        exact iteratedFDeriv_const_smul_apply (a := ((n + 1).choose k₀ : ℝ))
          ((((hpz_cd.mul (hgb_cd.pow k₀)).mul (hgp_cd.pow (n + 1 - k₀))).of_le hi_le).contDiffAt)
    exact hfin (Finset.Ico 1 (n + 1))
  rw [hsum_apply]
  have hr_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
  have hterm : ∀ k ∈ Finset.Ico 1 (n + 1),
      ‖((n + 1).choose k : ℝ) • iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n + 1 - k)) a‖ ≤
        ((n + 1).choose k : ℝ) * (Mp * ((n + 2 : ℕ) : ℝ) ^ i *
          (4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1)) * (min 1 (rad z)) ^ (n + 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    have hnk1 : 1 ≤ n + 1 - k := by omega
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hleib := norm_iteratedFDeriv_mul_le (n := i) (f := fun x => pz x * gb x ^ k)
      (g := fun x => gp x ^ (n + 1 - k))
      ((hpz_cd.mul (hgb_cd.pow k)).of_le (by exact_mod_cast hi))
      ((hgp_cd.pow (n + 1 - k)).of_le (by exact_mod_cast hi)) a le_rfl
    have hpow_fac : (2 * δb * min 1 (rad z)) ^ k * (2 * δp * min 1 (rad z)) ^ (n + 1 - k) ≤
        (4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1)) * (min 1 (rad z)) ^ (n + 1) := by
      have h1 : (2 * δb) ^ k * (2 * δp) ^ (n + 1 - k) ≤ 4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1) := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨j', hj'⟩ : ∃ j', n + 1 - (k' + 1) = j' + 1 := ⟨n - (k' + 1), by omega⟩
        rw [hj', pow_succ', pow_succ']
        have hsum_kj : k' + j' = n - 1 := by omega
        have hb4 : 2 * δb ≤ 1 / 4 := by linarith
        have hp4 : 2 * δp ≤ 1 / 4 := by linarith
        calc (2 * δb * (2 * δb) ^ k') * (2 * δp * (2 * δp) ^ j')
            = (4 * δb * δp) * ((2 * δb) ^ k' * (2 * δp) ^ j') := by ring
          _ ≤ (4 * δb * δp) * ((1 / 4 : ℝ) ^ k' * (1 / 4 : ℝ) ^ j') :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hb4 k')
                  (pow_le_pow_left₀ (by positivity) hp4 j') (by positivity) (by positivity))
                (by positivity)
          _ = 4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1) := by rw [← pow_add, hsum_kj]
      rw [mul_pow (2 * δb), mul_pow (2 * δp)]
      have hmin_pow : (min 1 (rad z)) ^ k * (min 1 (rad z)) ^ (n + 1 - k) = (min 1 (rad z)) ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      calc (2 * δb) ^ k * (min 1 (rad z)) ^ k * ((2 * δp) ^ (n + 1 - k) * (min 1 (rad z)) ^ (n + 1 - k))
          = ((2 * δb) ^ k * (2 * δp) ^ (n + 1 - k)) * ((min 1 (rad z)) ^ k * (min 1 (rad z)) ^ (n + 1 - k)) := by ring
        _ = ((2 * δb) ^ k * (2 * δp) ^ (n + 1 - k)) * (min 1 (rad z)) ^ (n + 1) := by rw [hmin_pow]
        _ ≤ (4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1)) * (min 1 (rad z)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_nn _)
    calc ‖iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n + 1 - k)) a‖
        ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) *
            ‖iteratedFDeriv ℝ r (fun x => pz x * gb x ^ k) a‖ *
            ‖iteratedFDeriv ℝ (i - r) (fun x => gp x ^ (n + 1 - k)) a‖ := hleib
      _ ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) *
            (Mp * ((k + 1 : ℕ) : ℝ) ^ r * (2 * δb * min 1 (rad z)) ^ k) *
            (((n + 1 - k : ℕ) : ℝ) ^ (i - r) * (2 * δp * min 1 (rad z)) ^ (n + 1 - k)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hri : r ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (norm_iteratedFDeriv_p_mul_diff_pow_le hMp hp_cd hp_bd hδb0 hZb_cd hZb_bd z hk1 (hri.trans hi) a)
              (Nat.cast_nonneg _))
            (norm_iteratedFDeriv_diff_pow_le hδp0 hZp_cd hZp_bd z (n + 1 - k) hnk1 (i - r) ((Nat.sub_le i r).trans hi) a)
            (norm_nonneg _) (by positivity)
      _ = Mp * (∑ r ∈ range (i + 1), (i.choose r : ℝ) * ((k + 1 : ℕ) : ℝ) ^ r *
            ((n + 1 - k : ℕ) : ℝ) ^ (i - r)) *
            ((2 * δb * min 1 (rad z)) ^ k * (2 * δp * min 1 (rad z)) ^ (n + 1 - k)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = Mp * (((k + 1 : ℕ) : ℝ) + ((n + 1 - k : ℕ) : ℝ)) ^ i *
            ((2 * δb * min 1 (rad z)) ^ k * (2 * δp * min 1 (rad z)) ^ (n + 1 - k)) := by
          rw [add_pow]
          congr 2; refine Finset.sum_congr rfl fun r _ => by ring
      _ = Mp * ((n + 2 : ℕ) : ℝ) ^ i *
            ((2 * δb * min 1 (rad z)) ^ k * (2 * δp * min 1 (rad z)) ^ (n + 1 - k)) := by
          congr 3; exact_mod_cast (show (k + 1) + (n + 1 - k) = n + 2 by omega)
      _ ≤ Mp * ((n + 2 : ℕ) : ℝ) ^ i * ((4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1)) * (min 1 (rad z)) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hpow_fac (by positivity)
      _ = Mp * ((n + 2 : ℕ) : ℝ) ^ i * (4 * δb * δp * (1 / 4 : ℝ) ^ (n - 1)) * (min 1 (rad z)) ^ (n + 1) := by ring
  cases n with
  | zero =>
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    positivity
  | succ n' =>
    have hpow_i : ((n' + 1 + 2 : ℕ) : ℝ) ^ i ≤ ((n' + 1 + 2 : ℕ) : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n' + 1 + 2 by omega)) hi
    have hchoose_le : ∑ k ∈ Finset.Ico 1 (n' + 2), ((n' + 2).choose k : ℝ) ≤ (2 : ℝ) ^ (n' + 2) := by
      have hsub : Finset.Ico 1 (n' + 2) ⊆ Finset.range (n' + 3) := by
        intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      calc ∑ k ∈ Finset.Ico 1 (n' + 2), ((n' + 2).choose k : ℝ)
          ≤ ∑ k ∈ Finset.range (n' + 3), ((n' + 2).choose k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (n' + 2) := by exact_mod_cast Nat.sum_range_choose (n' + 2)
    have hpow24 : (2 : ℝ) ^ (n' + 2) * (4 * (1 / 4 : ℝ) ^ n') = 32 * (1 / 2 : ℝ) ^ (n' + 1) := by
      have h1 : (2 : ℝ) ^ (n' + 2) * (1 / 4 : ℝ) ^ n' = 4 * (1 / 2 : ℝ) ^ n' := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow,
          show n' + 2 = 2 + n' by omega, pow_add]
        have h2 : (2 : ℝ) ^ n' * (1 / 2 : ℝ) ^ n' = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ 2 * (2 : ℝ) ^ n' * ((1 / 2 : ℝ) ^ n' * (1 / 2 : ℝ) ^ n')
            = 4 * ((2 : ℝ) ^ n' * (1 / 2 : ℝ) ^ n') * (1 / 2 : ℝ) ^ n' := by ring
          _ = 4 * (1 / 2 : ℝ) ^ n' := by rw [h2, mul_one]
      rw [pow_succ' (1 / 2 : ℝ) n']
      calc (2 : ℝ) ^ (n' + 2) * (4 * (1 / 4 : ℝ) ^ n')
          = 4 * ((2 : ℝ) ^ (n' + 2) * (1 / 4 : ℝ) ^ n') := by ring
        _ = 4 * (4 * (1 / 2 : ℝ) ^ n') := by rw [h1]
        _ = 32 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n') := by ring
    calc ‖∑ k ∈ Finset.Ico 1 (n' + 1 + 1), ((n' + 1 + 1).choose k : ℝ) •
            iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n' + 1 + 1 - k)) a‖
        ≤ ∑ k ∈ Finset.Ico 1 (n' + 1 + 1),
            ‖((n' + 1 + 1).choose k : ℝ) •
              iteratedFDeriv ℝ i (fun x => (pz x * gb x ^ k) * gp x ^ (n' + 1 + 1 - k)) a‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 (n' + 1 + 1),
            ((n' + 1 + 1).choose k : ℝ) * (Mp * ((n' + 1 + 2 : ℕ) : ℝ) ^ i *
              (4 * δb * δp * (1 / 4 : ℝ) ^ n') * (min 1 (rad z)) ^ (n' + 1 + 1)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico 1 (n' + 2), ((n' + 2).choose k : ℝ)) *
            (Mp * ((n' + 1 + 2 : ℕ) : ℝ) ^ i * (4 * (1 / 4 : ℝ) ^ n') * δb * δp * (min 1 (rad z)) ^ (n' + 1 + 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 : ℝ) ^ (n' + 2) *
            (Mp * ((n' + 1 + 2 : ℕ) : ℝ) ^ (m + 1) * (4 * (1 / 4 : ℝ) ^ n') * δb * δp * (min 1 (rad z)) ^ (n' + 1 + 1)) :=
          mul_le_mul hchoose_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_i hMp) (by positivity))
              hδb0) hδp0) (by positivity))
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (n' + 2) * (4 * (1 / 4 : ℝ) ^ n')) *
            (Mp * ((n' + 1 + 2 : ℕ) : ℝ) ^ (m + 1) * δb * δp * (min 1 (rad z)) ^ (n' + 1 + 1)) := by ring
      _ = 32 * Mp * ((n' + 1 + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n' + 1) * δb * δp *
            (min 1 (rad z)) ^ (n' + 1 + 1) := by rw [hpow24]; ring

set_option maxHeartbeats 600000 in
/-- **Bilinear cross-term `C^{m+1}` bound (`sqg.tex` l.2398):**
for any `m ≥ 1`, uniformly in `d ≥ d₀`, if `Zb, Zp` are small in `C^{m+2}(ℝ × E)` with bounds
`δb, δp ≤ ε`, then
`graphVel_d(Zb + Zp) - graphVel_d(Zb) - graphVel_d(Zp) + graphVel_d(0)` has `C^{m+1}` norm at
most `C * δb * δp`. -/
theorem graphVel_cut_cross_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (d : ℝ), d₀ ≤ d →
        ∀ (Zb Zp : ℝ × ℝ → ℝ) (δb δp : ℝ),
          0 ≤ δb → δb ≤ ε → 0 ≤ δp → δp ≤ ε →
          CmLe P (m + 2) Zb δb → CmLe P (m + 2) Zp δp →
          CmLe2 P (m + 1) (fun q =>
            graphVel ϱ (some d) P 1 (fun a => Zb a + Zp a) q -
            graphVel ϱ (some d) P 1 Zb q -
            graphVel ϱ (some d) P 1 Zp q +
            graphVel ϱ (some d) P 1 (fun _ => 0) q) (C * δb * δp) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, hp_zero, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds hP m
  have hp_bd0 : ∀ y : ℝ, |P.p y| ≤ Mp := fun y => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hp_bd 0 (Nat.zero_le _) y
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨ε_ser, hε_ser_pos, hε_ser_4, hSer⟩ := graphVel_cut_sub_zero_eq_series_pub ϱ hP
  obtain ⟨_, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let Renv : ℝ := max 1 (2 * P.hi)
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * P.hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_bdS : ∫ z in S, env z ≤ 8 * Renv + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hpoly_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (m + 1) (r := (1 / 2 : ℝ)) (by norm_num)
    have hshift : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 2)) :=
      h1.comp_injective (add_left_injective 2)
    refine (hshift.mul_left 4).congr fun n => ?_; rw [pow_add]; ring
  let S_poly : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n
  have hS_poly_pos : 0 < S_poly := by
    have h0 : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ 0 := by positivity
    exact lt_of_lt_of_le h0 (hpoly_sum.le_tsum 0 (fun _ _ => by positivity))
  let K_unif : ℝ := (Mϱ' + 3) * (8 * Renv + 16)
  have hK_pos : 0 < K_unif := by dsimp only [K_unif, Renv]; positivity
  let ε : ℝ := min (ε_ser / (2 * C_ext)) (1 / (8 * C_ext))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let d₀ : ℝ := 4 * (P.hi + 1)
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith
  let C : ℝ := (2 * π)⁻¹ * 32 * Mp * K_unif * S_poly * C_ext ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, ε, d₀, hC_pos, hε_pos, hd₀_pos, ?_⟩
  intro d hd Zb Zp δb δp hδb0 hδb hδp0 hδp hZb_cm hZp_cm
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP.lo_pos
  have hZb_cd' : ContDiffOn ℝ (m + 2 : ℕ) Zb ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZb_cm.1
  have hZb_bd' : ∀ i ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Zb ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ δb := by
    rw [← hE_eq]; exact hZb_cm.2
  have hZp_cd' : ContDiffOn ℝ (m + 2 : ℕ) Zp ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZp_cm.1
  have hZp_bd' : ∀ i ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Zp ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ δp := by
    rw [← hE_eq]; exact hZp_cm.2
  let Zeb : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Zb
  let Zep : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Zp
  obtain ⟨hZeb_cd, hZeb_bd⟩ := hExt Zb δb hδb0 hZb_cd' hZb_bd'
  obtain ⟨hZep_cd, hZep_bd⟩ := hExt Zp δp hδp0 hZp_cd' hZp_bd'
  have hZeb_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Zeb q = Zb q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Zb (by rw [← hE_eq]; exact hq.2)
  have hZep_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Zep q = Zp q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Zp (by rw [← hE_eq]; exact hq.2)
  let δeb : ℝ := C_ext * δb
  let δep : ℝ := C_ext * δp
  have hδeb0 : 0 ≤ δeb := mul_nonneg hC_ext_pos.le hδb0
  have hδep0 : 0 ≤ δep := mul_nonneg hC_ext_pos.le hδp0
  have hδeb_8 : δeb ≤ 1 / 8 := by
    have h1 : δb ≤ 1 / (8 * C_ext) := hδb.trans (min_le_right _ _)
    dsimp only [δeb]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδep_8 : δep ≤ 1 / 8 := by
    have h1 : δp ≤ 1 / (8 * C_ext) := hδp.trans (min_le_right _ _)
    dsimp only [δep]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδeb_ser : δeb ≤ ε_ser / 2 := by
    have h1 : δb ≤ ε_ser / (2 * C_ext) := hδb.trans (min_le_left _ _)
    dsimp only [δeb]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδep_ser : δep ≤ ε_ser / 2 := by
    have h1 : δp ≤ ε_ser / (2 * C_ext) := hδp.trans (min_le_left _ _)
    dsimp only [δep]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hZsum_cd : ContDiff ℝ (3 : ℕ) (fun q => Zeb q + Zep q) :=
    (hZeb_cd.add hZep_cd).of_le (by exact_mod_cast (show 3 ≤ m + 2 by omega))
  have hZsum_bd : ∀ i ≤ 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => Zeb x + Zep x) q‖ ≤ δeb + δep := fun i hi q => by
    have h1 := iteratedFDeriv_add_apply (f := Zeb) (g := Zep) (x := q) (i := i)
      ((hZeb_cd.of_le (by exact_mod_cast (show i ≤ m + 2 by omega))).contDiffAt)
      ((hZep_cd.of_le (by exact_mod_cast (show i ≤ m + 2 by omega))).contDiffAt)
    change ‖iteratedFDeriv ℝ i (Zeb + Zep) q‖ ≤ δeb + δep
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hZeb_bd i (by omega) q) (hZep_bd i (by omega) q))
  -- Define the `n`-th cross terms `c1 n`, `c2 n`
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by
    have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_m : Measurable w := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hw'_m : Measurable w' :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).measurable
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  let c1 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    (2 * π)⁻¹ * ∫ z in S, w z.1 * K1 (n + 1) z * P.p (a.2 - z.2) *
      (((Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) ^ (n + 1) -
        (Zeb a - Zeb (a - z)) ^ (n + 1) - (Zep a - Zep (a - z)) ^ (n + 1))
  let c2 : ℕ → ℝ × ℝ → ℝ := fun n a =>
    -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ∫ z in S, (w' z.1 * K1 n z + w z.1 * K2 n z) * P.p (a.2 - z.2) *
      (((Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) ^ (n + 1) -
        (Zeb a - Zeb (a - z)) ^ (n + 1) - (Zep a - Zep (a - z)) ^ (n + 1))
  -- Bound each `c1 n` and `c2 n` in `C^{m+1}` via `contDiff_integral_of_dominated`!
  have hc1_term : ∀ n : ℕ, ContDiff ℝ (m + 1 : ℕ) (c1 n) ∧
      ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (c1 n) a‖ ≤
          ((2 * π)⁻¹ * 32 * Mp * (8 * Renv + 16) * δeb * δep) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    intro n
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
      (2 * π)⁻¹ * w z.1 * K1 (n + 1) z * (P.p (a.2 - z.2) *
        (((Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) ^ (n + 1) -
          (Zeb a - Zeb (a - z)) ^ (n + 1) - (Zep a - Zep (a - z)) ^ (n + 1)))
    let B : ℝ × ℝ → ℝ := fun z =>
      ((2 * π)⁻¹ * 32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) * env z
    have hB_int : Integrable B (volume.restrict S) := henv_intS.const_mul _
    have hB_nn : ∀ z, 0 ≤ B z := fun z => mul_nonneg (by positivity) (henv_nn z)
    have hF_cd : ∀ z, ContDiff ℝ (m + 1 : ℕ) (fun a => F a z) := fun z => by
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => P.p (a.2 - z.2)) :=
        (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
      have hgb : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zeb a - Zeb (a - z)) :=
        (hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgp : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zep a - Zep (a - z)) :=
        (hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgs : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => (Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) :=
        ((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      exact contDiff_const.mul (hpz.mul (((hgs.pow (n + 1)).sub (hgb.pow (n + 1))).sub (hgp.pow (n + 1))))
    have hF_meas : ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) (volume.restrict S) := by
      intro i hi a
      have hcoef_m : Measurable (fun z : ℝ × ℝ => (2 * π)⁻¹ * w z.1 * K1 (n + 1) z) :=
        (measurable_const.mul (hw_m.comp measurable_fst)).mul (measurable_K1' (n + 1))
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => P.p (q.1.2 - q.2.2) *
        (((Zeb q.1 + Zep q.1) - (Zeb (q.1 - q.2) + Zep (q.1 - q.2))) ^ (n + 1) -
          (Zeb q.1 - Zeb (q.1 - q.2)) ^ (n + 1) - (Zep q.1 - Zep (q.1 - q.2)) ^ (n + 1))
      have hH_cd : ContDiff ℝ (m + 1 : ℕ) H := by
        have h1 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => P.p (q.1.2 - q.2.2)) :=
          (hp_cd.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))
        have h2b : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Zeb q.1 - Zeb (q.1 - q.2)) :=
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        have h2p : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Zep q.1 - Zep (q.1 - q.2)) :=
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        have h2s : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            (Zeb q.1 + Zep q.1) - (Zeb (q.1 - q.2) + Zep (q.1 - q.2))) :=
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        exact h1.mul (((h2s.pow (n + 1)).sub (h2b.pow (n + 1))).sub (h2p.pow (n + 1)))
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hH_slice : ∀ z : ℝ × ℝ,
          iteratedFDeriv ℝ i (fun x => H (x, z)) a =
            (iteratedFDeriv ℝ i H (a, z)).compContinuousLinearMap (fun _ => inlL) := fun z => by
        have heq : (fun x : ℝ × ℝ => H (x, z)) = (fun q => H (q + ((0 : ℝ × ℝ), z))) ∘ ⇑inlL := by
          funext x; simp [inlL]
        rw [heq]
        have h1 := inlL.iteratedFDeriv_comp_right (f := fun q => H (q + ((0 : ℝ × ℝ), z)))
          ((hH_cd.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hi)) a (i := i) le_rfl
        rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := H) ((0 : ℝ × ℝ), z) (inlL a)]
        have hpair : inlL a + ((0 : ℝ × ℝ), z) = (a, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hH_cont : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => H (x, z)) a) := by
        simp_rw [hH_slice]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
          ((hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))
      have hF_eq : (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) =
          fun z => ((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) • iteratedFDeriv ℝ i (fun x => H (x, z)) a := by
        funext z
        change iteratedFDeriv ℝ i (((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) • fun x => H (x, z)) a = _
        exact iteratedFDeriv_const_smul_apply (a := (2 * π)⁻¹ * w z.1 * K1 (n + 1) z)
          (((hH_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast hi)).contDiffAt)
      rw [hF_eq]
      exact hcoef_m.aestronglyMeasurable.smul hH_cont.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m + 1, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne a
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => P.p (a.2 - z.2)) :=
        (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
      have hgb : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zeb a - Zeb (a - z)) :=
        (hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgp : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zep a - Zep (a - z)) :=
        (hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgs : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => (Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) :=
        ((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hsmul := iteratedFDeriv_const_smul_apply (a := (2 * π)⁻¹ * w z.1 * K1 (n + 1) z)
        ((hpz.mul (((hgs.pow (n + 1)).sub (hgb.pow (n + 1))).sub (hgp.pow (n + 1)))).of_le
          (by exact_mod_cast hi)).contDiffAt (x := a)
      change ‖iteratedFDeriv ℝ i (((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) •
        fun x => P.p (x.2 - z.2) *
          (((Zeb x + Zep x) - (Zeb (x - z) + Zep (x - z))) ^ (n + 1) -
            (Zeb x - Zeb (x - z)) ^ (n + 1) - (Zep x - Zep (x - z)) ^ (n + 1))) a‖ ≤ B z
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      have hcr := norm_iteratedFDeriv_p_mul_cross_pow_le hMp_pos.le hp_cd hp_bd
        hδeb0 hδeb_8 hδep0 hδep_8 hZeb_cd hZeb_bd hZep_cd hZep_bd z n hi a
      calc (2 * π)⁻¹ * |w z.1| * |K1 (n + 1) z| * _
          ≤ (2 * π)⁻¹ * 1 * (rad z)⁻¹ ^ (n + 2) *
              (32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep * (min 1 (rad z)) ^ (n + 1)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hw1 z.1) (by positivity))
              (abs_K1_le (n + 1) hne) (abs_nonneg _) (by positivity)) hcr (norm_nonneg _) (by positivity)
        _ = ((2 * π)⁻¹ * 32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) *
              ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ B z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env' hne) (by positivity)
    obtain ⟨hcd, hbd⟩ := contDiff_integral_of_dominated hB_int hB_nn (m + 1) F hF_cd hF_meas hF_bd
    have hc1_eq : c1 n = fun a => ∫ z in S, F a z := by
      funext a; dsimp only [c1, F]; rw [← integral_const_mul]; congr 1; funext z; ring
    rw [hc1_eq]
    refine ⟨hcd, fun i hi a => (hbd i hi a).trans ?_⟩
    dsimp only [B]; rw [integral_const_mul]
    calc _ ≤ ((2 * π)⁻¹ * 32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) * (8 * Renv + 16) :=
          mul_le_mul_of_nonneg_left henv_bdS (by positivity)
      _ = _ := by ring
  have hdom2 : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
      (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) * (min 1 (rad z)) ^ (n + 1) ≤
        ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
    intro n z hne
    have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    have h1 : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
      have h1a : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤
          |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)) (by positivity)
      refine h1a.trans ((deriv_bump_rad_le' ϱ hMϱ' hhi_pos hd n z).trans ?_)
      split_ifs with hlt_half
      · exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hlt_half
        have hz1_gt1 : 1 < |z.1| := by linarith
        have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
        rw [henv_eq]
    have h2 : |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
      have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
      calc |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1)
          ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hw1 z.1) (abs_K2_le n hne) (abs_nonneg _) zero_le_one) (by positivity)
        _ = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ (3 * ((n : ℝ) + 1)) * env z :=
            mul_le_mul h3 (rad_pow_min_le_env' hne) (by positivity) (by positivity)
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  have hc2_term : ∀ n : ℕ, ContDiff ℝ (m + 1 : ℕ) (c2 n) ∧
      ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (c2 n) a‖ ≤
          ((2 * π)⁻¹ * 32 * Mp * K_unif * δeb * δep) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    intro n
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
      -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z) * (P.p (a.2 - z.2) *
        (((Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) ^ (n + 1) -
          (Zeb a - Zeb (a - z)) ^ (n + 1) - (Zep a - Zep (a - z)) ^ (n + 1)))
    let B : ℝ × ℝ → ℝ := fun z =>
      ((2 * π)⁻¹ * 32 * Mp * (Mϱ' + 3) * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) * env z
    have hB_int : Integrable B (volume.restrict S) := henv_intS.const_mul _
    have hB_nn : ∀ z, 0 ≤ B z := fun z => mul_nonneg (by positivity) (henv_nn z)
    have hF_cd : ∀ z, ContDiff ℝ (m + 1 : ℕ) (fun a => F a z) := fun z => by
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => P.p (a.2 - z.2)) :=
        (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
      have hgb : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zeb a - Zeb (a - z)) :=
        (hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgp : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zep a - Zep (a - z)) :=
        (hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgs : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => (Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) :=
        ((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      exact contDiff_const.mul (hpz.mul (((hgs.pow (n + 1)).sub (hgb.pow (n + 1))).sub (hgp.pow (n + 1))))
    have hF_meas : ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) (volume.restrict S) := by
      intro i hi a
      have hcoef_m : Measurable (fun z : ℝ × ℝ => -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) :=
        measurable_const.mul (((hw'_m.comp measurable_fst).mul (measurable_K1' n)).add
          ((hw_m.comp measurable_fst).mul (measurable_K2' n)))
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => P.p (q.1.2 - q.2.2) *
        (((Zeb q.1 + Zep q.1) - (Zeb (q.1 - q.2) + Zep (q.1 - q.2))) ^ (n + 1) -
          (Zeb q.1 - Zeb (q.1 - q.2)) ^ (n + 1) - (Zep q.1 - Zep (q.1 - q.2)) ^ (n + 1))
      have hH_cd : ContDiff ℝ (m + 1 : ℕ) H := by
        have h1 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => P.p (q.1.2 - q.2.2)) :=
          (hp_cd.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))
        have h2b : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Zeb q.1 - Zeb (q.1 - q.2)) :=
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        have h2p : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Zep q.1 - Zep (q.1 - q.2)) :=
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        have h2s : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            (Zeb q.1 + Zep q.1) - (Zeb (q.1 - q.2) + Zep (q.1 - q.2))) :=
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        exact h1.mul (((h2s.pow (n + 1)).sub (h2b.pow (n + 1))).sub (h2p.pow (n + 1)))
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hH_slice : ∀ z : ℝ × ℝ,
          iteratedFDeriv ℝ i (fun x => H (x, z)) a =
            (iteratedFDeriv ℝ i H (a, z)).compContinuousLinearMap (fun _ => inlL) := fun z => by
        have heq : (fun x : ℝ × ℝ => H (x, z)) = (fun q => H (q + ((0 : ℝ × ℝ), z))) ∘ ⇑inlL := by
          funext x; simp [inlL]
        rw [heq]
        have h1 := inlL.iteratedFDeriv_comp_right (f := fun q => H (q + ((0 : ℝ × ℝ), z)))
          ((hH_cd.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hi)) a (i := i) le_rfl
        rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := H) ((0 : ℝ × ℝ), z) (inlL a)]
        have hpair : inlL a + ((0 : ℝ × ℝ), z) = (a, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hH_cont : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => H (x, z)) a) := by
        simp_rw [hH_slice]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
          ((hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))
      have hF_eq : (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) =
          fun z => (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) •
            iteratedFDeriv ℝ i (fun x => H (x, z)) a := by
        funext z
        change iteratedFDeriv ℝ i ((-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) •
          fun x => H (x, z)) a = _
        exact iteratedFDeriv_const_smul_apply
          (a := -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z))
          (((hH_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast hi)).contDiffAt)
      rw [hF_eq]
      exact hcoef_m.aestronglyMeasurable.smul hH_cont.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m + 1, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne a
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => P.p (a.2 - z.2)) :=
        (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
      have hgb : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zeb a - Zeb (a - z)) :=
        (hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZeb_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgp : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Zep a - Zep (a - z)) :=
        (hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZep_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hgs : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => (Zeb a + Zep a) - (Zeb (a - z) + Zep (a - z))) :=
        ((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          (((hZeb_cd.add hZep_cd).of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hsmul := iteratedFDeriv_const_smul_apply
        (a := -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z))
        ((hpz.mul (((hgs.pow (n + 1)).sub (hgb.pow (n + 1))).sub (hgp.pow (n + 1)))).of_le
          (by exact_mod_cast hi)).contDiffAt (x := a)
      change ‖iteratedFDeriv ℝ i ((-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) •
        fun x => P.p (x.2 - z.2) *
          (((Zeb x + Zep x) - (Zeb (x - z) + Zep (x - z))) ^ (n + 1) -
            (Zeb x - Zeb (x - z)) ^ (n + 1) - (Zep x - Zep (x - z)) ^ (n + 1))) a‖ ≤ B z
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hker : |w' z.1 * K1 n z + w z.1 * K2 n z| ≤ |w' z.1| * |K1 n z| + |w z.1| * |K2 n z| := by
        calc |w' z.1 * K1 n z + w z.1 * K2 n z| ≤ |w' z.1 * K1 n z| + |w z.1 * K2 n z| := abs_add_le _ _
          _ = |w' z.1| * |K1 n z| + |w z.1| * |K2 n z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
      have hcr := norm_iteratedFDeriv_p_mul_cross_pow_le hMp_pos.le hp_cd hp_bd
        hδeb0 hδeb_8 hδep0 hδep_8 hZeb_cd hZeb_bd hZep_cd hZep_bd z n hi a
      have hnne : ((n : ℝ) + 1) ≠ 0 := by positivity
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * |w' z.1 * K1 n z + w z.1 * K2 n z| * _
          ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) *
              (32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep * (min 1 (rad z)) ^ (n + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hker (by positivity)) hcr (norm_nonneg _) (by positivity)
        _ = ((2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * 32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) *
              ((|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ ((2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * 32 * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) *
              (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
            mul_le_mul_of_nonneg_left (hdom2 n z hne) (by positivity)
        _ = B z := by dsimp only [B]; field_simp
    obtain ⟨hcd, hbd⟩ := contDiff_integral_of_dominated hB_int hB_nn (m + 1) F hF_cd hF_meas hF_bd
    have hc2_eq : c2 n = fun a => ∫ z in S, F a z := by
      funext a; dsimp only [c2, F]; rw [← integral_const_mul]; congr 1; funext z; ring
    rw [hc2_eq]
    refine ⟨hcd, fun i hi a => (hbd i hi a).trans ?_⟩
    dsimp only [B]; rw [integral_const_mul]
    calc _ ≤ ((2 * π)⁻¹ * 32 * Mp * (Mϱ' + 3) * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n * δeb * δep) * (8 * Renv + 16) :=
          mul_le_mul_of_nonneg_left henv_bdS (by positivity)
      _ = _ := by dsimp only [K_unif]; ring
  -- Sum the series with `contDiff_tsum_of_dominated`!
  obtain ⟨hS1_cd, hS1_bd⟩ := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * 32 * Mp * (8 * Renv + 16) * δeb * δep) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) (m + 1) c1 (fun n => (hc1_term n).1) (fun n => (hc1_term n).2)
  obtain ⟨hS2_cd, hS2_bd⟩ := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * 32 * Mp * K_unif * δeb * δep) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) (m + 1) c2 (fun n => (hc2_term n).1) (fun n => (hc2_term n).2)
  -- Identify pointwise with `graphVel(Zb+Zp) - graphVel(Zb) - graphVel(Zp) + graphVel(0)` on `univ ×ˢ P.E`!
  have hpoint : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      graphVel ϱ (some d) P 1 (fun a => Zb a + Zp a) q -
      graphVel ϱ (some d) P 1 Zb q -
      graphVel ϱ (some d) P 1 Zp q +
      graphVel ϱ (some d) P 1 (fun _ => 0) q =
        (∑' n : ℕ, c1 n q, ∑' n : ℕ, c2 n q) := by
    intro q hq
    have hsum_ser := hSer hd (add_nonneg hδeb0 hδep0) (by linarith : δeb + δep ≤ ε_ser)
      (Z := fun a => Zb a + Zp a) (Ze := fun a => Zeb a + Zep a) hZsum_cd hZsum_bd
      (fun p hp => by rw [hZeb_eq p hp, hZep_eq p hp]) hq.2
    have hb_ser := hSer hd hδeb0 (by linarith : δeb ≤ ε_ser)
      (Z := Zb) (Ze := Zeb) (hZeb_cd.of_le (by exact_mod_cast (show 3 ≤ m + 2 by omega)))
      (fun i hi p => hZeb_bd i (by omega) p) hZeb_eq hq.2
    have hp_ser := hSer hd hδep0 (by linarith : δep ≤ ε_ser)
      (Z := Zp) (Ze := Zep) (hZep_cd.of_le (by exact_mod_cast (show 3 ≤ m + 2 by omega)))
      (fun i hi p => hZep_bd i (by omega) p) hZep_eq hq.2
    have halg : graphVel ϱ (some d) P 1 (fun a => Zb a + Zp a) q -
        graphVel ϱ (some d) P 1 Zb q -
        graphVel ϱ (some d) P 1 Zp q +
        graphVel ϱ (some d) P 1 (fun _ => 0) q =
        (graphVel ϱ (some d) P 1 (fun a => Zb a + Zp a) q - graphVel ϱ (some d) P 1 (fun _ => 0) q) -
        (graphVel ϱ (some d) P 1 Zb q - graphVel ϱ (some d) P 1 (fun _ => 0) q) -
        (graphVel ϱ (some d) P 1 Zp q - graphVel ϱ (some d) P 1 (fun _ => 0) q) := by abel
    rw [halg, hsum_ser, hb_ser, hp_ser]
    have hZsum_cd2 : ContDiff ℝ (2 : ℕ) (fun a => Zeb a + Zep a) :=
      (hZeb_cd.add hZep_cd).of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))
    have hZsum_bd2 : ∀ i ≤ 2, ∀ p, ‖iteratedFDeriv ℝ i (fun a => Zeb a + Zep a) p‖ ≤ δeb + δep :=
      fun i hi p => hZsum_bd i (by omega) p
    obtain ⟨hi1_sum, _, hs1_sum⟩ := velTerm1_int_and_bound ϱ hP hMp_pos hp_cd hp_bd0 hd (by linarith) (by linarith) hZsum_cd2 hZsum_bd2 q
    obtain ⟨hi1_b, _, hs1_b⟩ := velTerm1_int_and_bound ϱ hP hMp_pos hp_cd hp_bd0 hd hδeb0 (by linarith)
      (hZeb_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi p => hZeb_bd i (by omega) p) q
    obtain ⟨hi1_p, _, hs1_p⟩ := velTerm1_int_and_bound ϱ hP hMp_pos hp_cd hp_bd0 hd hδep0 (by linarith)
      (hZep_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi p => hZep_bd i (by omega) p) q
    obtain ⟨hi2_sum, _, hs2_sum⟩ := velTerm2_int_and_bound ϱ hP hMp_pos hMϱ'_nn hMϱ' hp_cd hp_bd0 hd (by linarith) (by linarith) hZsum_cd2 hZsum_bd2 q
    obtain ⟨hi2_b, _, hs2_b⟩ := velTerm2_int_and_bound ϱ hP hMp_pos hMϱ'_nn hMϱ' hp_cd hp_bd0 hd hδeb0 (by linarith)
      (hZeb_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi p => hZeb_bd i (by omega) p) q
    obtain ⟨hi2_p, _, hs2_p⟩ := velTerm2_int_and_bound ϱ hP hMp_pos hMϱ'_nn hMϱ' hp_cd hp_bd0 hd hδep0 (by linarith)
      (hZep_cd.of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))) (fun i hi p => hZep_bd i (by omega) p) q
    ext
    · simp only [Prod.fst_sub]
      rw [← hs1_sum.tsum_sub hs1_b, ← (hs1_sum.sub hs1_b).tsum_sub hs1_p]
      refine tsum_congr fun n => ?_
      unfold velTerm1; dsimp only [c1]
      rw [← mul_sub, ← mul_sub]
      congr 1
      have hsub1 : (∫ z in S, w z.1 * K1 (n + 1) z * P.p (q.2 - z.2) *
              (Zeb q + Zep q - (Zeb (q - z) + Zep (q - z))) ^ (n + 1)) -
            (∫ z in S, w z.1 * K1 (n + 1) z * P.p (q.2 - z.2) * (Zeb q - Zeb (q - z)) ^ (n + 1)) =
          ∫ z in S, (w z.1 * K1 (n + 1) z * P.p (q.2 - z.2) *
              (Zeb q + Zep q - (Zeb (q - z) + Zep (q - z))) ^ (n + 1) -
            w z.1 * K1 (n + 1) z * P.p (q.2 - z.2) * (Zeb q - Zeb (q - z)) ^ (n + 1)) :=
        (integral_sub (hi1_sum n) (hi1_b n)).symm
      rw [hsub1]
      have hsub2 := (integral_sub ((hi1_sum n).sub (hi1_b n)) (hi1_p n)).symm
      refine hsub2.trans ?_
      congr 1; funext z; dsimp only [Pi.sub_apply]; ring
    · simp only [Prod.snd_sub]
      rw [← hs2_sum.tsum_sub hs2_b, ← (hs2_sum.sub hs2_b).tsum_sub hs2_p]
      refine tsum_congr fun n => ?_
      unfold velTerm2; dsimp only [c2]
      rw [← mul_sub, ← mul_sub]
      congr 1
      have hsub1 : (∫ z in S, (w' z.1 * K1 n z + w z.1 * K2 n z) * P.p (q.2 - z.2) *
              (Zeb q + Zep q - (Zeb (q - z) + Zep (q - z))) ^ (n + 1)) -
            (∫ z in S, (w' z.1 * K1 n z + w z.1 * K2 n z) * P.p (q.2 - z.2) * (Zeb q - Zeb (q - z)) ^ (n + 1)) =
          ∫ z in S, ((w' z.1 * K1 n z + w z.1 * K2 n z) * P.p (q.2 - z.2) *
              (Zeb q + Zep q - (Zeb (q - z) + Zep (q - z))) ^ (n + 1) -
            (w' z.1 * K1 n z + w z.1 * K2 n z) * P.p (q.2 - z.2) * (Zeb q - Zeb (q - z)) ^ (n + 1)) :=
        (integral_sub (hi2_sum n) (hi2_b n)).symm
      rw [hsub1]
      have hsub2 := (integral_sub ((hi2_sum n).sub (hi2_b n)) (hi2_p n)).symm
      refine hsub2.trans ?_
      congr 1; funext z; dsimp only [Pi.sub_apply]; ring
  have hK1_le : 8 * Renv + 16 ≤ K_unif := by
    have hRenv_pos : 0 < 8 * Renv + 16 := by dsimp only [Renv]; positivity
    dsimp only [K_unif]; nlinarith
  have htsum1_le : ∑' n : ℕ, ((2 * π)⁻¹ * 32 * Mp * (8 * Renv + 16) * δeb * δep) *
      (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) ≤ C * δb * δp := by
    rw [tsum_mul_left]
    have hC_eq : C * δb * δp = ((2 * π)⁻¹ * 32 * Mp * K_unif * δeb * δep) * S_poly := by
      dsimp only [C, δeb, δep]; ring
    rw [hC_eq]
    exact mul_le_mul_of_nonneg_right (by gcongr) hS_poly_pos.le
  have htsum2_eq : ∑' n : ℕ, ((2 * π)⁻¹ * 32 * Mp * K_unif * δeb * δep) *
      (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) = C * δb * δp := by
    rw [tsum_mul_left]; dsimp only [C, S_poly, δeb, δep]; ring
  constructor
  · exact CmLe_congr (fun q hq => (congrArg Prod.fst (hpoint q hq)).symm)
      (CmLe_of_contDiff hP hS1_cd fun i hi q _ => (hS1_bd i hi q).trans htsum1_le)
  · exact CmLe_congr (fun q hq => (congrArg Prod.snd (hpoint q hq)).symm)
      (CmLe_of_contDiff hP hS2_cd fun i hi q _ => (hS2_bd i hi q).trans htsum2_eq.le)

end SQG.RefClose
