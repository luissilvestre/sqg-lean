/-
Self-contained proof of **`Kd_Cm_bound`** (`sqg.tex` line 2484):
`‖K_d W‖_{C^m} ≤ C_m (1 + log d) ‖W‖_{C^{m+1}}` for `d ≥ 2`.

Strategy:
1. Prove a general Banach-valued `C^m` convolution regularity & bound theorem
   `contDiff_conv_smul` by induction on `m` (zero `sorry`).
2. Split `Gcut ϱ d = Gcut ϱ 1 + Gfar ϱ d` where `Gfar ϱ d := Gcut ϱ d - Gcut ϱ 1` is `C^∞_c(ℝ²)`
   supported in `[-d, d]² \ (-1/2, 1/2)²`.
3. Integrate by parts on the smooth far piece (zero boundary terms!) so `Kd ϱ d W = Kd_near + Kd_far`,
   where `Kd_near` convolves `Gcut ϱ 1` (fixed `L¹` norm) with `J ∇ W`, and `Kd_far` convolves
   `J ∇ Gfar ϱ d` (whose `L¹` norm is `O(1 + log d)` via `|u₁| ≥ |u₂|` vs `|u₂| ≥ |u₁|`) with `W`.
4. Apply `contDiff_conv_smul` to both pieces.
-/
import Sqg.Strip.Finish.GapAndKd

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: General `C^m` convolution regularity and derivative bounds -/

/-- Convolution `z ↦ ∫ u, K u • F (z - u)` with integrable scalar kernel `K` and `C^m` bounded
function `F : ℝ × ℝ → E` into any Banach space `E` is `C^m` with
`‖iteratedFDeriv ℝ i G z‖ ≤ (∫ u, |K u|) * B` for all `i ≤ m`. -/
lemma contDiff_conv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : ℕ) {K : ℝ × ℝ → ℝ} (hK : Integrable K volume) {B : ℝ} (_hB : 0 ≤ B)
    {F : ℝ × ℝ → E} (hF : ContDiff ℝ m F)
    (hFbd : ∀ i ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i F z‖ ≤ B) :
    ContDiff ℝ m (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (z - u)) ∧
    ∀ i ≤ m, ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (z - u)) z‖ ≤
        (∫ u : ℝ × ℝ, |K u|) * B := by
  induction m generalizing E with
  | zero =>
    have hF0 : ∀ z, ‖F z‖ ≤ B := fun z => by
      simpa [norm_iteratedFDeriv_zero] using hFbd 0 le_rfl z
    have hFcont : Continuous F := hF.continuous
    have hGcont : Continuous (fun z : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (z - u)) := by
      refine continuous_of_dominated (bound := fun u => |K u| * B) ?_ ?_ (hK.norm.mul_const B) ?_
      · intro z
        exact hK.aestronglyMeasurable.smul
          (hFcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro z
        filter_upwards with u
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hF0 (z - u)) (abs_nonneg _)
      · filter_upwards with u
        exact continuous_const.smul (hFcont.comp (continuous_id.sub continuous_const))
    refine ⟨contDiff_zero.mpr hGcont, fun i hi z => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero]
    calc ‖∫ u : ℝ × ℝ, K u • F (z - u)‖
        ≤ ∫ u : ℝ × ℝ, ‖K u • F (z - u)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ × ℝ, |K u| * B := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hK.norm.mul_const B) (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hF0 (z - u)) (abs_nonneg _)
      _ = (∫ u : ℝ × ℝ, |K u|) * B := integral_mul_const _ _
  | succ m ih =>
    have hFcont : Continuous F := hF.continuous
    have hF'sm : ContDiff ℝ m (fderiv ℝ F) :=
      hF.fderiv_right (by norm_cast)
    have hF'cont : Continuous (fderiv ℝ F) := hF'sm.continuous
    have hF0 : ∀ z, ‖F z‖ ≤ B := fun z => by
      simpa [norm_iteratedFDeriv_zero] using hFbd 0 (Nat.zero_le _) z
    have hF'bd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i (fderiv ℝ F) z‖ ≤ B := fun i hi z => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hFbd (i + 1) (Nat.succ_le_succ hi) z
    have hF'0 : ∀ z, ‖fderiv ℝ F z‖ ≤ B := fun z => by
      simpa [norm_iteratedFDeriv_zero] using hF'bd 0 (Nat.zero_le _) z
    have hFdiff : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
      (hF.differentiable (by simp) z).hasFDerivAt
    -- Differentiate under the integral sign
    have hGfd : ∀ z : ℝ × ℝ,
        HasFDerivAt (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (x - u))
          (∫ u : ℝ × ℝ, K u • fderiv ℝ F (z - u)) z := by
      intro z
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := E)
        (F := fun x u => K u • F (x - u)) (F' := fun x u => K u • fderiv ℝ F (x - u))
        (bound := fun u => |K u| * B) univ_mem ?_ ?_ ?_ ?_ (hK.norm.mul_const B) ?_
      · exact Filter.Eventually.of_forall fun x =>
          hK.aestronglyMeasurable.smul
            (hFcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine (hK.norm.mul_const B).mono'
          (hK.aestronglyMeasurable.smul
            (hFcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hF0 (z - u)) (abs_nonneg _)
      · exact hK.aestronglyMeasurable.smul
          (hF'cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun u x _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hF'0 (x - u)) (abs_nonneg _)
      · exact Filter.Eventually.of_forall fun u x _ => by
          have hsub : HasFDerivAt (fun q : ℝ × ℝ => q - u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
            (hasFDerivAt_id x).sub_const u
          have hcomp : HasFDerivAt (fun q : ℝ × ℝ => F (q - u)) (fderiv ℝ F (x - u)) x := by
            have h := (hFdiff (x - u)).comp x hsub
            rw [ContinuousLinearMap.comp_id] at h
            exact h
          exact hcomp.const_smul (K u)
    have hfd_eq : fderiv ℝ (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (x - u)) =
        fun z => ∫ u : ℝ × ℝ, K u • fderiv ℝ F (z - u) := funext fun z => (hGfd z).fderiv
    obtain ⟨hIH_sm, hIH_bd⟩ := ih hF'sm hF'bd
    have hGsm : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => ∫ u : ℝ × ℝ, K u • F (x - u)) := by
      have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
      rw [hcast, contDiff_succ_iff_fderiv]
      exact ⟨fun z => (hGfd z).differentiableAt, by simp, by rw [hfd_eq]; exact hIH_sm⟩
    refine ⟨hGsm, fun i hi z => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      calc ‖∫ u : ℝ × ℝ, K u • F (z - u)‖
          ≤ ∫ u : ℝ × ℝ, ‖K u • F (z - u)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ × ℝ, |K u| * B := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hK.norm.mul_const B) (Filter.Eventually.of_forall fun u => ?_)
            dsimp only
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hF0 (z - u)) (abs_nonneg _)
        _ = (∫ u : ℝ × ℝ, |K u|) * B := integral_mul_const _ _
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      exact hIH_bd j (Nat.le_of_succ_le_succ hi) z

/-! ### Part 2: The smooth compactly supported far kernel `Gfar ϱ d = Gcut ϱ d - Gcut ϱ 1` -/

/-- The smooth far part of the cut-off potential kernel for `d ≥ 2`. -/
def Gfar (ϱ : GevreyBump) (d : ℝ) (u : ℝ × ℝ) : ℝ :=
  Gcut ϱ d u - Gcut ϱ 1 u

lemma Gfar_eq_zero_near_zero (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {u : ℝ × ℝ}
    (hu1 : |u.1| ≤ 1 / 2) (hu2 : |u.2| ≤ 1 / 2) : Gfar ϱ d u = 0 := by
  have hd0 : 0 < d := by linarith
  have h1d : |u.1 / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd0]
    exact (div_le_iff₀ hd0).mpr (by linarith)
  have h2d : |u.2 / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd0]
    exact (div_le_iff₀ hd0).mpr (by linarith)
  unfold Gfar Gcut
  rw [ϱ.one _ h1d, ϱ.one _ h2d, div_one, div_one, ϱ.one _ hu1, ϱ.one _ hu2, sub_self]

lemma Gfar_eq_zero_of_abs_ge (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {u : ℝ × ℝ}
    (hu : d ≤ |u.1| ∨ d ≤ |u.2|) : Gfar ϱ d u = 0 := by
  have hd0 : 0 < d := by linarith
  have h1 : Gcut ϱ d u = 0 := NearPot.Gcut_eq_zero_of_abs_ge ϱ hd0 hu
  have h2 : Gcut ϱ 1 u = 0 := NearPot.Gcut_eq_zero_of_abs_ge ϱ one_pos
    (hu.imp (fun h => by linarith) (fun h => by linarith))
  simp [Gfar, h1, h2]

lemma contDiff_Gfar (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) :
    ContDiff ℝ ∞ (Gfar ϱ d) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have hopen : {v : ℝ × ℝ | |v.1| < 1 / 2 ∧ |v.2| < 1 / 2} ∈ 𝓝 (0 : ℝ × ℝ) := by
      refine IsOpen.mem_nhds ?_ (by norm_num)
      exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hev : Gfar ϱ d =ᶠ[𝓝 (0 : ℝ × ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hopen] with v hv
      exact Gfar_eq_zero_near_zero ϱ hd hv.1.le hv.2.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (contDiffAt_Gcut ϱ d hu).sub (contDiffAt_Gcut ϱ 1 hu)

lemma fderiv_Gfar_eq_zero_near_zero (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {u : ℝ × ℝ}
    (hu1 : |u.1| < 1 / 2) (hu2 : |u.2| < 1 / 2) : fderiv ℝ (Gfar ϱ d) u = 0 := by
  have hopen : {v : ℝ × ℝ | |v.1| < 1 / 2 ∧ |v.2| < 1 / 2} ∈ 𝓝 u := by
    refine IsOpen.mem_nhds ?_ ⟨hu1, hu2⟩
    exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hev : Gfar ϱ d =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with v hv
    exact Gfar_eq_zero_near_zero ϱ hd hv.1.le hv.2.le
  rw [hev.fderiv_eq, fderiv_const_apply]

lemma fderiv_Gfar_eq_zero_of_abs_gt (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {u : ℝ × ℝ}
    (hu : d < |u.1| ∨ d < |u.2|) : fderiv ℝ (Gfar ϱ d) u = 0 := by
  have hopen : {v : ℝ × ℝ | d < |v.1| ∨ d < |v.2|} ∈ 𝓝 u := by
    refine IsOpen.mem_nhds ?_ hu
    exact (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).union
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
  have hev : Gfar ϱ d =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with v hv
    exact Gfar_eq_zero_of_abs_ge ϱ hd (hv.imp le_of_lt le_of_lt)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-! ### Part 3: Integration by parts for `Gfar ϱ d` -/

lemma ibp_Gfar_fst (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {W : ℝ × ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (_hWbd : ∃ M, ∀ z, |W z| ≤ M ∧ ‖fderiv ℝ W z‖ ≤ M) (z : ℝ × ℝ) :
    ∫ u : ℝ × ℝ, Gfar ϱ d u * fderiv ℝ W (z - u) (1, 0) =
      ∫ u : ℝ × ℝ, fderiv ℝ (Gfar ϱ d) u (1, 0) * W (z - u) := by
  have hGsm := contDiff_Gfar ϱ hd
  have hGcont : Continuous (Gfar ϱ d) := hGsm.continuous
  have hGfd_cont : Continuous (fun u => fderiv ℝ (Gfar ϱ d) u (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous).comp
      ((hGsm.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  have hWcont : Continuous W := hW.continuous
  have hWfd_cont : Continuous (fun p => fderiv ℝ W p (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous).comp
      ((hW.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ))).continuous)
  have hGsupp : HasCompactSupport (Gfar ϱ d) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -d) (b := d)).prod (isCompact_Icc (a := -d) (b := d)))
      fun u hu => by
        by_contra hmem
        have hgt : d ≤ |u.1| ∨ d ≤ |u.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hu (Gfar_eq_zero_of_abs_ge ϱ hd hgt)
  have hGfd_supp : HasCompactSupport (fun u => fderiv ℝ (Gfar ϱ d) u (1, 0)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(d + 1)) (b := d + 1)).prod (isCompact_Icc (a := -(d + 1)) (b := d + 1)))
      fun u hu => by
        by_contra hmem
        have hgt : d < |u.1| ∨ d < |u.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hu (by dsimp only; rw [fderiv_Gfar_eq_zero_of_abs_gt ϱ hd hgt]; rfl)
  have hint1 : Integrable (fun u : ℝ × ℝ => Gfar ϱ d u * fderiv ℝ W (z - u) (1, 0)) volume :=
    (hGcont.mul (hWfd_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hGsupp.mul_right)
  have hint2 : Integrable (fun u : ℝ × ℝ => fderiv ℝ (Gfar ϱ d) u (1, 0) * W (z - u)) volume :=
    (hGfd_cont.mul (hWcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hGfd_supp.mul_right)
  symm
  rw [← sub_eq_zero, ← integral_sub hint2 hint1]
  -- Use Fubini (`integral_prod_symm`) so the inner integral is in `x = u.1`!
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_symm (fun u : ℝ × ℝ =>
        fderiv ℝ (Gfar ϱ d) u (1, 0) * W (z - u) - Gfar ϱ d u * fderiv ℝ W (z - u) (1, 0))
      (by rw [← Measure.volume_eq_prod]; exact hint2.sub hint1)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
  -- Inner 1D integral in `x`: integrand is `deriv (fun x => Gfar ϱ d (x, y) * W (z - (x, y))) x`
  -- supported in `[-(d + 1), d + 1]`!
  let g : ℝ → ℝ := fun x => Gfar ϱ d (x, y) * W (z - (x, y))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
       Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0)) x := by
    intro x
    have hGfd_xy : HasFDerivAt (Gfar ϱ d) (fderiv ℝ (Gfar ϱ d) (x, y)) (x, y) :=
      (hGsm.differentiable (by simp) (x, y)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Gfar ϱ d (t, y)) (fderiv ℝ (Gfar ϱ d) (x, y) (1, 0)) x := by
      have h := hGfd_xy.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
      exact h
    have hline : HasDerivAt (fun t : ℝ => z - (t, y)) (-(1, 0)) x :=
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).const_sub z
    have h2 : HasDerivAt (fun t : ℝ => W (z - (t, y))) (-fderiv ℝ W (z - (x, y)) (1, 0)) x := by
      have hc := ((hW.differentiable (by simp) (z - (x, y))).hasFDerivAt).comp_hasDerivAt x hline
      rw [map_neg] at hc
      exact hc
    have hm := h1.mul h2
    convert hm using 1; ring
  have hsupp_x : ∀ x : ℝ, x ∉ Ioc (-(d + 1)) (d + 1) →
      fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0) = 0 := by
    intro x hx
    have hgt : d < |x| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [fderiv_Gfar_eq_zero_of_abs_gt ϱ hd (Or.inl hgt),
      Gfar_eq_zero_of_abs_ge ϱ hd (Or.inl hgt.le)]
    simp
  have heq_int : ∫ x : ℝ, (fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0)) =
      ∫ x in (-(d + 1))..(d + 1), (fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext x
    by_cases hx : x ∈ Ioc (-(d + 1)) (d + 1)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsupp_x x hx]
  dsimp only
  change ∫ x : ℝ, (fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0)) = 0
  rw [heq_int]
  have hcont_x : Continuous (fun x : ℝ => fderiv ℝ (Gfar ϱ d) (x, y) (1, 0) * W (z - (x, y)) -
      Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (1, 0)) := by
    have hp : Continuous (fun x : ℝ => (x, y)) := continuous_id.prodMk continuous_const
    exact ((hGfd_cont.comp hp).mul (hWcont.comp (continuous_const.sub hp))).sub
      ((hGcont.comp hp).mul (hWfd_cont.comp (continuous_const.sub hp)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_deriv x)
    (hcont_x.intervalIntegrable _ _)]
  have hg1 : g (d + 1) = 0 := by
    simp only [g]
    rw [Gfar_eq_zero_of_abs_ge ϱ hd (Or.inl (by rw [abs_of_pos (by linarith)]; linarith)), zero_mul]
  have hg2 : g (-(d + 1)) = 0 := by
    simp only [g]
    rw [Gfar_eq_zero_of_abs_ge ϱ hd (Or.inl (by rw [abs_of_neg (by linarith)]; linarith)), zero_mul]
  rw [hg1, hg2, sub_self]

lemma ibp_Gfar_snd (ϱ : GevreyBump) {d : ℝ} (hd : 2 ≤ d) {W : ℝ × ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (_hWbd : ∃ M, ∀ z, |W z| ≤ M ∧ ‖fderiv ℝ W z‖ ≤ M) (z : ℝ × ℝ) :
    ∫ u : ℝ × ℝ, Gfar ϱ d u * fderiv ℝ W (z - u) (0, 1) =
      ∫ u : ℝ × ℝ, fderiv ℝ (Gfar ϱ d) u (0, 1) * W (z - u) := by
  have hGsm := contDiff_Gfar ϱ hd
  have hGcont : Continuous (Gfar ϱ d) := hGsm.continuous
  have hGfd_cont : Continuous (fun u => fderiv ℝ (Gfar ϱ d) u (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous).comp
      ((hGsm.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  have hWcont : Continuous W := hW.continuous
  have hWfd_cont : Continuous (fun p => fderiv ℝ W p (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous).comp
      ((hW.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ))).continuous)
  have hGsupp : HasCompactSupport (Gfar ϱ d) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -d) (b := d)).prod (isCompact_Icc (a := -d) (b := d)))
      fun u hu => by
        by_contra hmem
        have hgt : d ≤ |u.1| ∨ d ≤ |u.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hu (Gfar_eq_zero_of_abs_ge ϱ hd hgt)
  have hGfd_supp : HasCompactSupport (fun u => fderiv ℝ (Gfar ϱ d) u (0, 1)) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(d + 1)) (b := d + 1)).prod (isCompact_Icc (a := -(d + 1)) (b := d + 1)))
      fun u hu => by
        by_contra hmem
        have hgt : d < |u.1| ∨ d < |u.2| := by
          simp only [mem_prod, mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with (h | h) | (h | h)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        exact hu (by dsimp only; rw [fderiv_Gfar_eq_zero_of_abs_gt ϱ hd hgt]; rfl)
  have hint1 : Integrable (fun u : ℝ × ℝ => Gfar ϱ d u * fderiv ℝ W (z - u) (0, 1)) volume :=
    (hGcont.mul (hWfd_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hGsupp.mul_right)
  have hint2 : Integrable (fun u : ℝ × ℝ => fderiv ℝ (Gfar ϱ d) u (0, 1) * W (z - u)) volume :=
    (hGfd_cont.mul (hWcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hGfd_supp.mul_right)
  symm
  rw [← sub_eq_zero, ← integral_sub hint2 hint1]
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod (fun u : ℝ × ℝ =>
        fderiv ℝ (Gfar ϱ d) u (0, 1) * W (z - u) - Gfar ϱ d u * fderiv ℝ W (z - u) (0, 1))
      (by rw [← Measure.volume_eq_prod]; exact hint2.sub hint1)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  let g : ℝ → ℝ := fun y => Gfar ϱ d (x, y) * W (z - (x, y))
  have hg_deriv : ∀ y : ℝ, HasDerivAt g
      (fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
       Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1)) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => Gfar ϱ d (x, t)) (fderiv ℝ (Gfar ϱ d) (x, y) (0, 1)) y :=
      ((hGsm.differentiable (by simp) (x, y)).hasFDerivAt).comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    have hline : HasDerivAt (fun t : ℝ => z - (x, t)) (-(0, 1)) y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).const_sub z
    have h2 : HasDerivAt (fun t : ℝ => W (z - (x, t))) (-fderiv ℝ W (z - (x, y)) (0, 1)) y := by
      have hc := ((hW.differentiable (by simp) (z - (x, y))).hasFDerivAt).comp_hasDerivAt y hline
      rw [map_neg] at hc
      exact hc
    have hm := h1.mul h2
    convert hm using 1; ring
  have hsupp_y : ∀ y : ℝ, y ∉ Ioc (-(d + 1)) (d + 1) →
      fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1) = 0 := by
    intro y hy
    have hgt : d < |y| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [fderiv_Gfar_eq_zero_of_abs_gt ϱ hd (Or.inr hgt),
      Gfar_eq_zero_of_abs_ge ϱ hd (Or.inr hgt.le)]
    simp
  have heq_int : ∫ y : ℝ, (fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1)) =
      ∫ y in (-(d + 1))..(d + 1), (fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext y
    by_cases hy : y ∈ Ioc (-(d + 1)) (d + 1)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hsupp_y y hy]
  dsimp only
  change ∫ y : ℝ, (fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
        Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1)) = 0
  rw [heq_int]
  have hcont_y : Continuous (fun y : ℝ => fderiv ℝ (Gfar ϱ d) (x, y) (0, 1) * W (z - (x, y)) -
      Gfar ϱ d (x, y) * fderiv ℝ W (z - (x, y)) (0, 1)) := by
    have hp : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact ((hGfd_cont.comp hp).mul (hWcont.comp (continuous_const.sub hp))).sub
      ((hGcont.comp hp).mul (hWfd_cont.comp (continuous_const.sub hp)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg_deriv y)
    (hcont_y.intervalIntegrable _ _)]
  have hg1 : g (d + 1) = 0 := by
    simp only [g]
    rw [Gfar_eq_zero_of_abs_ge ϱ hd (Or.inr (by rw [abs_of_pos (by linarith)]; linarith)), zero_mul]
  have hg2 : g (-(d + 1)) = 0 := by
    simp only [g]
    rw [Gfar_eq_zero_of_abs_ge ϱ hd (Or.inr (by rw [abs_of_neg (by linarith)]; linarith)), zero_mul]
  rw [hg1, hg2, sub_self]

/-! ### Part 4: `L¹` log bound on `∇ Gfar ϱ d` without polar coordinates -/

/-- Elementary 2D integral bound on the square annulus `[-d, d]² \ (-1/2, 1/2)²`:
`∫_{annulus} 1/(u₁² + u₂²) du ≤ 8 * (1 + log d)` for `d ≥ 2`. -/
lemma integral_inv_sq_annulus_le {d : ℝ} (hd : 2 ≤ d) :
    Integrable (fun u : ℝ × ℝ =>
      if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
      then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) volume ∧
    ∫ u : ℝ × ℝ,
      (if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
       then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) ≤ 8 * (1 + log d) := by
  let S : Set (ℝ × ℝ) := {u | (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)}
  let S1 : Set (ℝ × ℝ) := {u | (1 / 2 ≤ |u.1| ∧ |u.1| ≤ d) ∧ |u.2| ≤ |u.1|}
  let S2 : Set (ℝ × ℝ) := {u | (1 / 2 ≤ |u.2| ∧ |u.2| ≤ d) ∧ |u.1| ≤ |u.2|}
  have hS_meas : MeasurableSet S :=
    ((measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)).inter
      ((measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_lt (continuous_abs.comp continuous_snd).measurable measurable_const)).compl
  have hS1_meas : MeasurableSet S1 :=
    ((measurableSet_le measurable_const (continuous_abs.comp continuous_fst).measurable).inter
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const)).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable
        (continuous_abs.comp continuous_fst).measurable)
  have hS2_meas : MeasurableSet S2 :=
    ((measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)).inter
      (measurableSet_le (continuous_abs.comp continuous_fst).measurable
        (continuous_abs.comp continuous_snd).measurable)
  let f1 : ℝ × ℝ → ℝ := S1.indicator (fun u => 1 / u.1 ^ 2)
  let f2 : ℝ × ℝ → ℝ := S2.indicator (fun u => 1 / u.2 ^ 2)
  -- `f1` is integrable with integral `4 * (log d + log 2)`
  have hf1_int : Integrable f1 volume ∧ ∫ u : ℝ × ℝ, f1 u = 4 * (log d + log 2) := by
    have hbdd_set : S1 ⊆ Icc (-d) d ×ˢ Icc (-d) d := fun u hu =>
      ⟨abs_le.mp hu.1.2, abs_le.mp (hu.2.trans hu.1.2)⟩
    have hf1_int' : Integrable f1 volume := by
      refine Integrable.mono' (g := (Icc (-d) d ×ˢ Icc (-d) d).indicator (fun _ => (4 : ℝ)))
        ((integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)).integrable_indicator
          (measurableSet_Icc.prod measurableSet_Icc)) ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact ((measurable_const.div (measurable_fst.pow_const 2)).indicator hS1_meas).aestronglyMeasurable
      · by_cases hu : u ∈ S1
        · rw [show f1 u = 1 / u.1 ^ 2 by simp [f1, hu], indicator_of_mem (hbdd_set hu),
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h12 : (1 / 4 : ℝ) ≤ u.1 ^ 2 := by
            have := hu.1.1
            have : (1 / 2 : ℝ) ^ 2 ≤ |u.1| ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_abs]; exact this)
            rw [sq_abs] at this; linarith
          rw [div_le_iff₀ (by linarith)]; linarith
        · rw [show f1 u = 0 by simp [f1, hu], norm_zero]
          exact indicator_nonneg (fun _ _ => by norm_num) _
    refine ⟨hf1_int', ?_⟩
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hf1_int']
    have hinner : ∀ x : ℝ, ∫ y : ℝ, f1 (x, y) =
        if 1 / 2 ≤ |x| ∧ |x| ≤ d then 2 / |x| else 0 := by
      intro x
      by_cases hx : 1 / 2 ≤ |x| ∧ |x| ≤ d
      · simp only [hx, and_self, ↓reduceIte]
        have heq : (fun y : ℝ => f1 (x, y)) = (Icc (-|x|) |x|).indicator (fun _ => 1 / x ^ 2) := by
          funext y
          by_cases hy : |y| ≤ |x|
          · have h1 : (x, y) ∈ S1 := ⟨hx, hy⟩
            have h2 : y ∈ Icc (-|x|) |x| := abs_le.mp hy
            simp [f1, h1, h2]
          · have h1 : (x, y) ∉ S1 := fun h => hy h.2
            have h2 : y ∉ Icc (-|x|) |x| := fun h => hy (abs_le.mpr h)
            simp [f1, h1, h2]
        rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg x])]
        have hxpos : 0 < |x| := by linarith [hx.1]
        have hxsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        rw [hxsq]; field_simp [hxpos.ne']; ring
      · simp only [hx, ↓reduceIte]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
        have h1 : (x, y) ∉ S1 := fun h => hx h.1
        simp [f1, h1]
    simp_rw [hinner]
    have hsplit : (fun x : ℝ => if 1 / 2 ≤ |x| ∧ |x| ≤ d then 2 / |x| else 0) =
        fun x => (Icc (1 / 2) d).indicator (fun x => 2 / x) x +
          (Icc (-d) (-(1 / 2))).indicator (fun x => 2 / (-x)) x := by
      funext x
      by_cases hp : x ∈ Icc (1 / 2) d
      · have hn : x ∉ Icc (-d) (-(1 / 2)) := fun h => by linarith [hp.1, h.2]
        have hpos : 0 < x := by linarith [hp.1]
        have hx : 1 / 2 ≤ |x| ∧ |x| ≤ d := by rw [abs_of_pos hpos]; exact hp
        rw [indicator_of_mem hp, indicator_of_notMem hn, add_zero, abs_of_pos hpos]
        split_ifs with h
        · rfl
        · exact absurd hp h
      · by_cases hn : x ∈ Icc (-d) (-(1 / 2))
        · have hneg : x < 0 := by linarith [hn.2]
          have hnx : 1 / 2 ≤ -x ∧ -x ≤ d := ⟨by linarith [hn.2], by linarith [hn.1]⟩
          rw [indicator_of_notMem hp, indicator_of_mem hn, zero_add, abs_of_neg hneg]
          split_ifs with h
          · rfl
          · exact absurd hnx h
        · have hx : ¬(1 / 2 ≤ |x| ∧ |x| ≤ d) := by
            intro h
            rcases le_total 0 x with h0 | h0
            · rw [abs_of_nonneg h0] at h; exact hp h
            · rw [abs_of_nonpos h0] at h; exact hn ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hp, indicator_of_notMem hn, add_zero]
          split_ifs
          rfl
    rw [hsplit]
    have hint_pos : Integrable ((Icc (1 / 2) d).indicator (fun x : ℝ => 2 / x)) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id
        fun x hx => ne_of_gt (by linarith [hx.1])))
    have hint_neg : Integrable ((Icc (-d) (-(1 / 2))).indicator (fun x : ℝ => 2 / (-x))) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact (ContinuousOn.integrableOn_Icc (continuousOn_const.div continuousOn_id.neg
        fun x hx => ne_of_gt (neg_pos.mpr (by linarith [hx.2]))))
    rw [integral_add hint_pos hint_neg]
    have hv_pos : ∫ x : ℝ, (Icc (1 / 2) d).indicator (fun x => 2 / x) x = 2 * (log d + log 2) := by
      rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ d)]
      have h2 : (fun x : ℝ => 2 / x) = fun x => 2 * x⁻¹ := funext fun x => div_eq_mul_inv 2 x
      rw [h2, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) < d)]
      rw [div_div_eq_mul_div, div_one, Real.log_mul (by linarith) (by norm_num)]
    have hv_neg : ∫ x : ℝ, (Icc (-d) (-(1 / 2))).indicator (fun x => 2 / (-x)) x =
        2 * (log d + log 2) := by
      rw [← integral_neg_eq_self]
      have heq : (fun x : ℝ => (Icc (-d) (-(1 / 2))).indicator (fun y => 2 / (-y)) (-x)) =
          (Icc (1 / 2) d).indicator (fun x => 2 / x) := by
        funext x
        by_cases hx : x ∈ Icc (1 / 2) d
        · have hnx : -x ∈ Icc (-d) (-(1 / 2)) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rw [indicator_of_mem hnx, indicator_of_mem hx, neg_neg]
        · have hnx : -x ∉ Icc (-d) (-(1 / 2)) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hnx, indicator_of_notMem hx]
      rw [heq, hv_pos]
    rw [hv_pos, hv_neg]; ring
  -- `f2` is just `f1 ∘ Prod.swap`!
  have hf2_eq : f2 = fun u => f1 u.swap := by
    funext u
    have hmem : u ∈ S2 ↔ u.swap ∈ S1 := by simp [S1, S2]
    by_cases hu : u ∈ S2
    · simp [f1, f2, hu, hmem.mp hu]
    · simp [f1, f2, hu, mt hmem.mpr hu]
  have hf2_int : Integrable f2 volume ∧ ∫ u : ℝ × ℝ, f2 u = 4 * (log d + log 2) := by
    rw [hf2_eq]
    have hpres : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
        (volume : Measure (ℝ × ℝ)) volume := Measure.measurePreserving_swap
    refine ⟨(hpres.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hf1_int.1, ?_⟩
    exact (hpres.integral_comp' f1).trans hf1_int.2
  -- Pointwise domination on `S` by `f1 + f2`!
  have hdom : ∀ u : ℝ × ℝ,
      (if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
       then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) ≤ f1 u + f2 u := by
    intro u
    by_cases hu : (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
    · have hite : (if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
          then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) = 1 / (u.1 ^ 2 + u.2 ^ 2) := by
        split_ifs
        rfl
      rw [hite]
      have hge : 1 / 2 ≤ |u.1| ∨ 1 / 2 ≤ |u.2| := by
        by_contra h; push Not at h; exact hu.2 h
      rcases le_total |u.2| |u.1| with h12 | h21
      · have h1 : 1 / 2 ≤ |u.1| := by rcases hge with h | h <;> linarith
        have hu1 : u ∈ S1 := ⟨⟨h1, hu.1.1⟩, h12⟩
        have hf2_nn : 0 ≤ f2 u := indicator_nonneg (fun _ _ => by positivity) _
        have hle : 1 / (u.1 ^ 2 + u.2 ^ 2) ≤ 1 / u.1 ^ 2 := by
          have hu1pos : 0 < u.1 ^ 2 := by
            have : (0 : ℝ) < |u.1| := by linarith
            exact sq_pos_of_ne_zero (abs_pos.mp this)
          exact one_div_le_one_div_of_le hu1pos (by linarith [sq_nonneg u.2])
        have hf1u : f1 u = 1 / u.1 ^ 2 := indicator_of_mem hu1 _
        linarith
      · have h2 : 1 / 2 ≤ |u.2| := by rcases hge with h | h <;> linarith
        have hu2 : u ∈ S2 := ⟨⟨h2, hu.1.2⟩, h21⟩
        have hf1_nn : 0 ≤ f1 u := indicator_nonneg (fun _ _ => by positivity) _
        have hle : 1 / (u.1 ^ 2 + u.2 ^ 2) ≤ 1 / u.2 ^ 2 := by
          have hu2pos : 0 < u.2 ^ 2 := by
            have : (0 : ℝ) < |u.2| := by linarith
            exact sq_pos_of_ne_zero (abs_pos.mp this)
          exact one_div_le_one_div_of_le hu2pos (by linarith [sq_nonneg u.1])
        have hf2u : f2 u = 1 / u.2 ^ 2 := indicator_of_mem hu2 _
        linarith
    · simp only [hu, ↓reduceIte]
      have hf1_nn : 0 ≤ f1 u := indicator_nonneg (fun _ _ => by positivity) _
      have hf2_nn : 0 ≤ f2 u := indicator_nonneg (fun _ _ => by positivity) _
      linarith
  have hmeas : Measurable (fun u : ℝ × ℝ =>
      if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
      then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) := by
    have heq : (fun u : ℝ × ℝ =>
        if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
        then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) =
        S.indicator (fun u => 1 / (u.1 ^ 2 + u.2 ^ 2)) := by
      funext u
      by_cases hu : (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
      · have hmem : u ∈ S := hu
        rw [indicator_of_mem hmem]
        split_ifs
        rfl
      · have hmem : u ∉ S := hu
        rw [indicator_of_notMem hmem]
        split_ifs
        rfl
    rw [heq]
    exact (measurable_const.div ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).indicator hS_meas
  have hint : Integrable (fun u : ℝ × ℝ =>
      if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
      then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0) volume := by
    refine (hf1_int.1.add hf2_int.1).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    exact hdom u
  refine ⟨hint, ?_⟩
  have hlog2 : log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  calc ∫ u : ℝ × ℝ,
        (if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
         then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0)
      ≤ ∫ u : ℝ × ℝ, (f1 u + f2 u) :=
        integral_mono hint (hf1_int.1.add hf2_int.1) hdom
    _ = (∫ u : ℝ × ℝ, f1 u) + (∫ u : ℝ × ℝ, f2 u) := integral_add hf1_int.1 hf2_int.1
    _ = 4 * (log d + log 2) + 4 * (log d + log 2) := by rw [hf1_int.2, hf2_int.2]
    _ ≤ 8 * (1 + log d) := by linarith

/-! ### Part 4b: `L¹` bound for directional derivatives of `Gfar` -/

lemma Gfar_fderiv_L1_bound (ϱ : GevreyBump) {K₁ : ℝ} (hK₁_nn : 0 ≤ K₁)
    (hK₁ : ∀ d : ℝ, 0 < d → ∀ u : ℝ × ℝ, u ≠ 0 → ‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / (u.1 ^ 2 + u.2 ^ 2))
    {d : ℝ} (hd : 2 ≤ d) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    Integrable (fun u : ℝ × ℝ => fderiv ℝ (Gfar ϱ d) u v) volume ∧
      ∫ u : ℝ × ℝ, |fderiv ℝ (Gfar ϱ d) u v| ≤ 16 * K₁ * (1 + log d) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hann_int, hann_le⟩ := integral_inv_sq_annulus_le hd
  let ann : ℝ × ℝ → ℝ := fun u =>
    if (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2)
    then 1 / (u.1 ^ 2 + u.2 ^ 2) else 0
  have hGfar_fd_le : ∀ u : ℝ × ℝ, ‖fderiv ℝ (Gfar ϱ d) u‖ ≤ (2 * K₁) * ann u := by
    intro u
    by_cases hnear : |u.1| < 1 / 2 ∧ |u.2| < 1 / 2
    · rw [fderiv_Gfar_eq_zero_near_zero ϱ hd hnear.1 hnear.2, norm_zero]
      dsimp only [ann]; split_ifs <;> positivity
    · by_cases hout : d < |u.1| ∨ d < |u.2|
      · rw [fderiv_Gfar_eq_zero_of_abs_gt ϱ hd hout, norm_zero]
        dsimp only [ann]; split_ifs <;> positivity
      · push Not at hout
        have hcond : (|u.1| ≤ d ∧ |u.2| ≤ d) ∧ ¬(|u.1| < 1 / 2 ∧ |u.2| < 1 / 2) := ⟨hout, hnear⟩
        have hann_u : ann u = 1 / (u.1 ^ 2 + u.2 ^ 2) := by
          dsimp only [ann]; split_ifs; rfl
        rw [hann_u]
        have hu : u ≠ 0 := fun h0 => hnear (by subst h0; norm_num)
        have hfd_sub : fderiv ℝ (Gfar ϱ d) u = fderiv ℝ (Gcut ϱ d) u - fderiv ℝ (Gcut ϱ 1) u :=
          fderiv_sub ((contDiffAt_Gcut ϱ d hu).differentiableAt (by simp))
            ((contDiffAt_Gcut ϱ 1 hu).differentiableAt (by simp))
        rw [hfd_sub]
        calc ‖fderiv ℝ (Gcut ϱ d) u - fderiv ℝ (Gcut ϱ 1) u‖
            ≤ ‖fderiv ℝ (Gcut ϱ d) u‖ + ‖fderiv ℝ (Gcut ϱ 1) u‖ := norm_sub_le _ _
          _ ≤ K₁ / (u.1 ^ 2 + u.2 ^ 2) + K₁ / (u.1 ^ 2 + u.2 ^ 2) :=
              add_le_add (hK₁ d hd0 u hu) (hK₁ 1 one_pos u hu)
          _ = 2 * K₁ * (1 / (u.1 ^ 2 + u.2 ^ 2)) := by ring
  have hcont : Continuous (fun u : ℝ × ℝ => fderiv ℝ (Gfar ϱ d) u v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
      (((contDiff_Gfar ϱ hd).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  have hpt : ∀ u : ℝ × ℝ, |fderiv ℝ (Gfar ϱ d) u v| ≤ (2 * K₁) * ann u := fun u => by
    have h1 : |fderiv ℝ (Gfar ϱ d) u v| ≤ ‖fderiv ℝ (Gfar ϱ d) u‖ := by
      calc |fderiv ℝ (Gfar ϱ d) u v| = ‖fderiv ℝ (Gfar ϱ d) u v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (Gfar ϱ d) u‖ * ‖v‖ := (fderiv ℝ (Gfar ϱ d) u).le_opNorm v
        _ ≤ ‖fderiv ℝ (Gfar ϱ d) u‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖fderiv ℝ (Gfar ϱ d) u‖ := mul_one _
    exact h1.trans (hGfar_fd_le u)
  have hint : Integrable (fun u : ℝ × ℝ => fderiv ℝ (Gfar ϱ d) u v) volume :=
    (hann_int.const_mul (2 * K₁)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hpt u)
  have hint_abs : Integrable (fun u : ℝ × ℝ => |fderiv ℝ (Gfar ϱ d) u v|) volume := by
    simpa only [Real.norm_eq_abs] using hint.norm
  refine ⟨hint, ?_⟩
  calc ∫ u : ℝ × ℝ, |fderiv ℝ (Gfar ϱ d) u v|
      ≤ ∫ u : ℝ × ℝ, (2 * K₁) * ann u := integral_mono hint_abs (hann_int.const_mul (2 * K₁)) hpt
    _ = (2 * K₁) * ∫ u : ℝ × ℝ, ann u := integral_const_mul _ _
    _ ≤ (2 * K₁) * (8 * (1 + log d)) := mul_le_mul_of_nonneg_left hann_le (by positivity)
    _ = 16 * K₁ * (1 + log d) := by ring

/-! ### Part 5: `Kd_Cm_bound_core` (`sqg.tex` line 2484) -/

/-- **Complete proof of `Kd_Cm_bound`** (`sqg.tex` line 2484). -/
theorem Kd_Cm_bound_core (ϱ : GevreyBump) (m : ℕ) :
    ∃ Cm : ℝ, ∀ (d B : ℝ) (W : ℝ × ℝ → ℝ), 2 ≤ d → ContDiff ℝ (m + 1 : ℕ) W →
      (∀ i ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ i W z‖ ≤ B) →
      ContDiff ℝ m (Kd ϱ d W) ∧
        ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i (Kd ϱ d W) z‖ ≤ Cm * (1 + log d) * B := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  have hG1_int : Integrable (Gcut ϱ 1) volume := NearPot.Gcut_integrable ϱ one_pos
  let Cnear : ℝ := ∫ u : ℝ × ℝ, |Gcut ϱ 1 u|
  have hCnear_nn : 0 ≤ Cnear := integral_nonneg fun _ => abs_nonneg _
  refine ⟨Cnear + 16 * K₁, fun d B W hd hW hWbd => ?_⟩
  have hd0 : 0 < d := by linarith
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hWbd 0 (Nat.zero_le _) 0)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_cast; omega)
  have hWcont : Continuous W := hW1.continuous
  have hWfd_cont : Continuous (fderiv ℝ W) :=
    (hW1.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ (1 : ℕ))).continuous
  have hW0 : ∀ z, |W z| ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWbd 0 (Nat.zero_le _) z
  have hW'0 : ∀ z, ‖fderiv ℝ W z‖ ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_fderiv] using
      (show ‖iteratedFDeriv ℝ 1 W z‖ ≤ B from hWbd 1 (by omega) z)
  have hWdiff : ∀ z, HasFDerivAt W (fderiv ℝ W z) z := fun z =>
    (hW1.differentiable (by simp) z).hasFDerivAt
  -- Define the two coordinate functions `W₁ = -∂₂ W`, `W₂ = ∂₁ W`
  let L1 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let L2 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hL1_norm : ‖L1‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      have h1 := φ.le_opNorm ((0 : ℝ), (1 : ℝ))
      have hnorm : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      change ‖-(φ ((0 : ℝ), (1 : ℝ)))‖ ≤ 1 * ‖φ‖
      rw [norm_neg]
      simpa [hnorm] using h1
  have hL2_norm : ‖L2‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      have h1 := φ.le_opNorm (1, 0)
      have hnorm : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      change ‖φ (1, 0)‖ ≤ 1 * ‖φ‖
      simpa [hnorm] using h1
  -- Coordinate representation of `Kd ϱ d W z` via `NearPot.Kd_eq_integral_fderiv` and `Gfar` IBP
  have hKd_eq : ∀ z : ℝ × ℝ,
      Kd ϱ d W z =
        ((∫ u : ℝ × ℝ, Gcut ϱ 1 u • (-(fderiv ℝ W (z - u) (0, 1)))) +
          (∫ u : ℝ × ℝ, (-(fderiv ℝ (Gfar ϱ d) u (0, 1))) • W (z - u)),
         (∫ u : ℝ × ℝ, Gcut ϱ 1 u • (fderiv ℝ W (z - u) (1, 0))) +
          (∫ u : ℝ × ℝ, (fderiv ℝ (Gfar ϱ d) u (1, 0)) • W (z - u))) := by
    intro z
    rw [NearPot.Kd_eq_integral_fderiv ϱ hd0 B hWcont hWfd_cont hW0 hW'0 hWdiff z]
    have hchg1 : ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ W z' (0, 1) =
        ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ W (z - u) (0, 1) := by
      have := MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ × ℝ => Gcut ϱ d u * fderiv ℝ W (z - u) (0, 1)) volume z
      simpa only [sub_sub_cancel] using this
    have hchg2 : ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ W z' (1, 0) =
        ∫ u : ℝ × ℝ, Gcut ϱ d u * fderiv ℝ W (z - u) (1, 0) := by
      have := MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ × ℝ => Gcut ϱ d u * fderiv ℝ W (z - u) (1, 0)) volume z
      simpa only [sub_sub_cancel] using this
    rw [hchg1, hchg2]
    have hGsm := contDiff_Gfar ϱ hd
    have hGfar_int : Integrable (Gfar ϱ d) volume :=
      (NearPot.Gcut_integrable ϱ hd0).sub hG1_int
    have hsplit1 : ∀ u, Gcut ϱ d u * fderiv ℝ W (z - u) (0, 1) =
        Gcut ϱ 1 u * fderiv ℝ W (z - u) (0, 1) + Gfar ϱ d u * fderiv ℝ W (z - u) (0, 1) :=
      fun u => by simp [Gfar]; ring
    have hsplit2 : ∀ u, Gcut ϱ d u * fderiv ℝ W (z - u) (1, 0) =
        Gcut ϱ 1 u * fderiv ℝ W (z - u) (1, 0) + Gfar ϱ d u * fderiv ℝ W (z - u) (1, 0) :=
      fun u => by simp [Gfar]; ring
    have hint_n1 : Integrable (fun u : ℝ × ℝ => Gcut ϱ 1 u * fderiv ℝ W (z - u) (0, 1)) volume := by
      refine (hG1_int.norm.mul_const B).mono'
        (hG1_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
            (hWfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |fderiv ℝ W (z - u) (0, 1)| ≤ B := by
        calc |fderiv ℝ W (z - u) (0, 1)| = ‖fderiv ℝ W (z - u) (0, 1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ W (z - u)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ W (z - u)).le_opNorm _
          _ ≤ B * 1 := by simp [Prod.norm_def, hW'0]
          _ = B := mul_one _
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hint_f1 : Integrable (fun u : ℝ × ℝ => Gfar ϱ d u * fderiv ℝ W (z - u) (0, 1)) volume := by
      refine (hGfar_int.norm.mul_const B).mono'
        (hGfar_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
            (hWfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |fderiv ℝ W (z - u) (0, 1)| ≤ B := by
        calc |fderiv ℝ W (z - u) (0, 1)| = ‖fderiv ℝ W (z - u) (0, 1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ W (z - u)‖ * ‖((0 : ℝ), (1 : ℝ))‖ := (fderiv ℝ W (z - u)).le_opNorm _
          _ ≤ B * 1 := by simp [Prod.norm_def, hW'0]
          _ = B := mul_one _
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hint_n2 : Integrable (fun u : ℝ × ℝ => Gcut ϱ 1 u * fderiv ℝ W (z - u) (1, 0)) volume := by
      refine (hG1_int.norm.mul_const B).mono'
        (hG1_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
            (hWfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |fderiv ℝ W (z - u) (1, 0)| ≤ B := by
        calc |fderiv ℝ W (z - u) (1, 0)| = ‖fderiv ℝ W (z - u) (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ W (z - u)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ W (z - u)).le_opNorm _
          _ ≤ B * 1 := by simp [Prod.norm_def, hW'0]
          _ = B := mul_one _
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have hint_f2 : Integrable (fun u : ℝ × ℝ => Gfar ϱ d u * fderiv ℝ W (z - u) (1, 0)) volume := by
      refine (hGfar_int.norm.mul_const B).mono'
        (hGfar_int.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
            (hWfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun u => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |fderiv ℝ W (z - u) (1, 0)| ≤ B := by
        calc |fderiv ℝ W (z - u) (1, 0)| = ‖fderiv ℝ W (z - u) (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ W (z - u)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ W (z - u)).le_opNorm _
          _ ≤ B * 1 := by simp [Prod.norm_def, hW'0]
          _ = B := mul_one _
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    simp_rw [hsplit1, hsplit2]
    rw [integral_add hint_n1 hint_f1, integral_add hint_n2 hint_f2,
      ibp_Gfar_snd ϱ hd hW1 ⟨B, fun p => ⟨hW0 p, hW'0 p⟩⟩ z,
      ibp_Gfar_fst ϱ hd hW1 ⟨B, fun p => ⟨hW0 p, hW'0 p⟩⟩ z]
    ext
    · simp only [smul_eq_mul, mul_neg, neg_mul, integral_neg]; ring
    · simp only [smul_eq_mul]
  -- Now bound `L¹` norms of the two far kernels via `Gfar_fderiv_L1_bound`
  let Kf1 : ℝ × ℝ → ℝ := fun u => -(fderiv ℝ (Gfar ϱ d) u (0, 1))
  let Kf2 : ℝ × ℝ → ℝ := fun u => fderiv ℝ (Gfar ϱ d) u (1, 0)
  have hKf1_raw := Gfar_fderiv_L1_bound ϱ hK₁_nn hK₁ hd (0, 1) (by simp [Prod.norm_def])
  have hKf2_int : Integrable Kf2 volume ∧ ∫ u, |Kf2 u| ≤ 16 * K₁ * (1 + log d) :=
    Gfar_fderiv_L1_bound ϱ hK₁_nn hK₁ hd (1, 0) (by simp [Prod.norm_def])
  have hKf1_int : Integrable Kf1 volume ∧ ∫ u, |Kf1 u| ≤ 16 * K₁ * (1 + log d) := by
    refine ⟨hKf1_raw.1.neg, ?_⟩
    simpa only [Kf1, abs_neg] using hKf1_raw.2
  -- Apply `contDiff_conv_smul` to all 4 convolution pieces!
  have hW_m : ContDiff ℝ m W := hW.of_le (by norm_cast; omega)
  have hW_mbd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i W z‖ ≤ B := fun i hi z =>
    hWbd i (by omega) z
  have hWfd_sm : ContDiff ℝ m (fderiv ℝ W) := hW.fderiv_right (by norm_cast)
  have hF1_sm : ContDiff ℝ m (fun p => -(fderiv ℝ W p (0, 1))) := L1.contDiff.comp hWfd_sm
  have hF2_sm : ContDiff ℝ m (fun p => fderiv ℝ W p (1, 0)) := L2.contDiff.comp hWfd_sm
  have hF1_bd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i (fun p => -(fderiv ℝ W p (0, 1))) z‖ ≤ B := by
    intro i hi z
    have hcomp := L1.norm_iteratedFDeriv_comp_left (f := fderiv ℝ W)
      (hWfd_sm.contDiffAt (x := z)) (show (i : WithTop ℕ∞) ≤ m by exact_mod_cast hi)
    have hfd : ‖iteratedFDeriv ℝ i (fderiv ℝ W) z‖ ≤ B := by
      rw [norm_iteratedFDeriv_fderiv]; exact hWbd (i + 1) (by omega) z
    calc ‖iteratedFDeriv ℝ i (fun p => -(fderiv ℝ W p (0, 1))) z‖
        ≤ ‖L1‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ W) z‖ := hcomp
      _ ≤ 1 * B := mul_le_mul hL1_norm hfd (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hF2_bd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ W p (1, 0)) z‖ ≤ B := by
    intro i hi z
    have hcomp := L2.norm_iteratedFDeriv_comp_left (f := fderiv ℝ W)
      (hWfd_sm.contDiffAt (x := z)) (show (i : WithTop ℕ∞) ≤ m by exact_mod_cast hi)
    have hfd : ‖iteratedFDeriv ℝ i (fderiv ℝ W) z‖ ≤ B := by
      rw [norm_iteratedFDeriv_fderiv]; exact hWbd (i + 1) (by omega) z
    calc ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ W p (1, 0)) z‖
        ≤ ‖L2‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ W) z‖ := hcomp
      _ ≤ 1 * B := mul_le_mul hL2_norm hfd (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  obtain ⟨hn1_sm, hn1_bd⟩ := contDiff_conv_smul m hG1_int hB hF1_sm hF1_bd
  obtain ⟨hn2_sm, hn2_bd⟩ := contDiff_conv_smul m hG1_int hB hF2_sm hF2_bd
  obtain ⟨hf1_sm, hf1_bd⟩ := contDiff_conv_smul m hKf1_int.1 hB hW_m hW_mbd
  obtain ⟨hf2_sm, hf2_bd⟩ := contDiff_conv_smul m hKf2_int.1 hB hW_m hW_mbd
  have hKd_fun : Kd ϱ d W = fun z =>
      ((∫ u, Gcut ϱ 1 u • (-(fderiv ℝ W (z - u) (0, 1)))) + (∫ u, Kf1 u • W (z - u)),
       (∫ u, Gcut ϱ 1 u • (fderiv ℝ W (z - u) (1, 0))) + (∫ u, Kf2 u • W (z - u))) :=
    funext hKd_eq
  rw [hKd_fun]
  have hc1_sm := hn1_sm.add hf1_sm
  have hc2_sm := hn2_sm.add hf2_sm
  refine ⟨hc1_sm.prodMk hc2_sm, fun i hi z => ?_⟩
  have hlog_ge : 1 ≤ 1 + log d := by
    have : 0 ≤ log d := Real.log_nonneg (by linarith)
    linarith
  have hbound_c : ∀ (g₁ g₂ : ℝ × ℝ → ℝ),
      ContDiff ℝ m g₁ → ContDiff ℝ m g₂ →
      ‖iteratedFDeriv ℝ i g₁ z‖ ≤ Cnear * B →
      ‖iteratedFDeriv ℝ i g₂ z‖ ≤ (16 * K₁ * (1 + log d)) * B →
      ‖iteratedFDeriv ℝ i (fun x => g₁ x + g₂ x) z‖ ≤ (Cnear + 16 * K₁) * (1 + log d) * B := by
    intro g₁ g₂ hg₁ hg₂ h1 h2
    have hadd := iteratedFDeriv_add_apply (x := z) (i := i)
      (hg₁.contDiffAt.of_le (by norm_cast)) (hg₂.contDiffAt.of_le (by norm_cast))
    change ‖iteratedFDeriv ℝ i (g₁ + g₂) z‖ ≤ _
    rw [hadd]
    calc ‖iteratedFDeriv ℝ i g₁ z + iteratedFDeriv ℝ i g₂ z‖
        ≤ ‖iteratedFDeriv ℝ i g₁ z‖ + ‖iteratedFDeriv ℝ i g₂ z‖ := norm_add_le _ _
      _ ≤ Cnear * B + 16 * K₁ * (1 + log d) * B := add_le_add h1 h2
      _ ≤ Cnear * (1 + log d) * B + 16 * K₁ * (1 + log d) * B := by
          have : Cnear * B ≤ Cnear * (1 + log d) * B := by
            nlinarith [mul_le_mul_of_nonneg_left hlog_ge hCnear_nn]
          linarith
      _ = (Cnear + 16 * K₁) * (1 + log d) * B := by ring
  have hb1 := hbound_c _ _ hn1_sm hf1_sm (hn1_bd i hi z)
    ((hf1_bd i hi z).trans (mul_le_mul_of_nonneg_right hKf1_int.2 hB))
  have hb2 := hbound_c _ _ hn2_sm hf2_sm (hn2_bd i hi z)
    ((hf2_bd i hi z).trans (mul_le_mul_of_nonneg_right hKf2_int.2 hB))
  -- Product norm on `ℝ × ℝ` is `max`: `‖iteratedFDeriv i (f₁, f₂) z‖ ≤ max ‖D^i f₁‖ ‖D^i f₂‖`!
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hprod : iteratedFDeriv ℝ i (fun z =>
      ((∫ u, Gcut ϱ 1 u • (-(fderiv ℝ W (z - u) (0, 1)))) + (∫ u, Kf1 u • W (z - u)),
       (∫ u, Gcut ϱ 1 u • (fderiv ℝ W (z - u) (1, 0))) + (∫ u, Kf2 u • W (z - u)))) z v =
      (iteratedFDeriv ℝ i (fun z =>
          (∫ u, Gcut ϱ 1 u • (-(fderiv ℝ W (z - u) (0, 1)))) + (∫ u, Kf1 u • W (z - u))) z v,
       iteratedFDeriv ℝ i (fun z =>
          (∫ u, Gcut ϱ 1 u • (fderiv ℝ W (z - u) (1, 0))) + (∫ u, Kf2 u • W (z - u))) z v) := by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (((hc1_sm.prodMk hc2_sm).contDiffAt (x := z)).of_le (by norm_cast : (i : WithTop ℕ∞) ≤ m)) (i := i)
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
      (((hc1_sm.prodMk hc2_sm).contDiffAt (x := z)).of_le (by norm_cast : (i : WithTop ℕ∞) ≤ m)) (i := i)
    ext
    · exact (congrFun (congrArg DFunLike.coe (hfst le_rfl)) v).symm
    · exact (congrFun (congrArg DFunLike.coe (hsnd le_rfl)) v).symm
  rw [hprod, Prod.norm_def]
  refine max_le ?_ ?_
  · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hb1 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hb2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end SQG.FinishAux
