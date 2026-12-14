/-
Helper module for `SQG.series_torus` (`sqg.tex` Lemma `l:series` on the square torus):
- Section 1: Associated strip profile `stripOfTorus P` (`IsStrip`), torus profile cutoffs
  `psiPlusT`/`psiMinusT`, and uniform `SquareFam` derivative bounds.
- Section 2: `graphScalarT_c1`, `graphScalarT_even`, `integral_mul_graphScalarT_sub_b`,
  `far_repr_c1` (via smooth bump mollification), and `graphRHS_torus_zero_mean`.
- Section 3: Smooth `2π`-periodic far kernel `Kfar`, vertical antiderivative `Φfar`,
  and cutoff-difference kernel `Kbump` with 1D Taylor expansion.
- Section 4: Exact torus velocity decomposition at `(x, y + Z(x, y))`, `torusU_isSQGVelocity`,
  and linear mode identification `torus_mode_vel`.
-/
import Sqg.Strip.Wave.StripForcing

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.WaveTorusVel

open SQG.WaveTaylor SQG.WaveStripTaylor SQG.WaveStripMultiOp SQG.WaveStripForcing SQG.WaveMode SQG.FarKernelAux

/-! ### Section 1: Associated strip profile `stripOfTorus` and torus cutoffs `psiPlusT`/`psiMinusT` -/

lemma torus_b_hasDerivAt {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    HasDerivAt P.b (-(Real.sign (sin y) * P.φ y ^ 2)) y := by
  have h := (hP.b_smooth.differentiable (by simp) y).hasDerivAt
  rwa [hP.b_deriv y] at h

lemma torus_b_even {P : Profile} (hP : P.IsTorus) (y : ℝ) : P.b (-y) = P.b y := by
  let g : ℝ → ℝ := fun t => P.b (-t) - P.b t
  have hg : ∀ t, HasDerivAt g 0 t := fun t => by
    have h1 : HasDerivAt (fun s => P.b (-s)) (-(Real.sign (sin (-t)) * P.φ (-t) ^ 2) * (-1)) t :=
      (torus_b_hasDerivAt hP (-t)).comp t (hasDerivAt_neg t)
    have h2 := torus_b_hasDerivAt hP t
    have h0 : -(Real.sign (sin (-t)) * P.φ (-t) ^ 2) * (-1) - (-(Real.sign (sin t) * P.φ t ^ 2)) = 0 := by
      rw [Real.sin_neg, Real.sign_neg, hP.φ_even t]; ring
    simpa only [h0] using h1.fun_sub h2
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) y 0
  simp only [g, neg_zero, sub_self] at hconst
  linarith

lemma torus_b_deriv_eq_neg_p {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ Ioo (-π) π) :
    deriv P.b y = -P.p y := by
  rw [hP.b_deriv y]
  unfold Profile.p
  congr 2
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]
    have hs : sin y < 0 := by
      have h1 := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith [hy.1])
      rw [Real.sin_neg] at h1; linarith
    exact Real.sign_of_neg hs
  · simp
  · rw [Real.sign_of_pos hpos, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos hy.2)]

lemma torus_b_eq_pi_on_Icc {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ Icc P.hi π) :
    P.b y = P.b π := by
  have hconst : ∀ t ∈ Icc P.hi π, deriv P.b t = 0 := fun t ht => by
    rw [hP.b_deriv t]
    have hφ0 : P.φ t = 0 := hP.φ_zero t ⟨by linarith [hP.lo_pos, hP.lo_lt_hi, ht.1], ht.2⟩
      (fun h => by linarith [h.2, ht.1])
    simp [hφ0]
  have hcd : ∀ t ∈ Icc P.hi π, HasDerivAt P.b 0 t := fun t ht => by
    have h := (hP.b_smooth.differentiable (by simp) t).hasDerivAt
    rwa [hconst t ht] at h
  have h0 : ∫ t in y..π, (0 : ℝ) = P.b π - P.b y := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ intervalIntegrable_const
    intro t ht
    rw [uIcc_of_le hy.2] at ht
    exact hcd t ⟨hy.1.trans ht.1, ht.2⟩
  simp only [intervalIntegral.integral_zero] at h0
  linarith

lemma torus_b_eq_zero_on_Icc {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ Icc 0 P.lo) :
    P.b y = P.b 0 := by
  have hconst : ∀ t ∈ Icc 0 P.lo, deriv P.b t = 0 := fun t ht => by
    rw [hP.b_deriv t]
    have hφ0 : P.φ t = 0 := hP.φ_zero t ⟨ht.1, by linarith [hP.lo_lt_hi, hP.hi_lt_pi, ht.2]⟩
      (fun h => by linarith [h.1, ht.2])
    simp [hφ0]
  have hcd : ∀ t ∈ Icc 0 P.lo, HasDerivAt P.b 0 t := fun t ht => by
    have h := (hP.b_smooth.differentiable (by simp) t).hasDerivAt
    rwa [hconst t ht] at h
  have h0 : ∫ t in (0 : ℝ)..y, (0 : ℝ) = P.b y - P.b 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ intervalIntegrable_const
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    exact hcd t ⟨ht.1, ht.2.trans hy.2⟩
  simp only [intervalIntegral.integral_zero] at h0
  linarith

lemma torus_b_periodic {P : Profile} (hP : P.IsTorus) : Function.Periodic P.b (2 * π) := by
  intro y
  let g : ℝ → ℝ := fun t => P.b (t + 2 * π) - P.b t
  have hg : ∀ t, HasDerivAt g 0 t := fun t => by
    have h1 : HasDerivAt (fun s => P.b (s + 2 * π)) (-(Real.sign (sin (t + 2 * π)) * P.φ (t + 2 * π) ^ 2)) t := by
      have hfd1 := (torus_b_hasDerivAt hP (t + 2 * π)).hasFDerivAt
      have hfd2 : HasFDerivAt (fun s : ℝ => s + 2 * π) (ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).add_const (2 * π)
      have hcomp := (hfd1.comp t hfd2).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hcomp
    have h2 := torus_b_hasDerivAt hP t
    have h0 : -(Real.sign (sin (t + 2 * π)) * P.φ (t + 2 * π) ^ 2) -
        (-(Real.sign (sin t) * P.φ t ^ 2)) = 0 := by
      rw [Real.sin_add_two_pi, hP.φ_periodic t]; ring
    simpa only [h0] using h1.fun_sub h2
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) y (-π)
  have hpi : g (-π) = 0 := by
    simp only [g, show -π + 2 * π = π by ring]
    rw [torus_b_even hP π]; ring
  rw [hpi] at hconst
  dsimp only [g] at hconst; linarith

lemma torus_b_zero_sub_pi_pos {P : Profile} (hP : P.IsTorus) : 0 < P.b 0 - P.b π := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hftc : ∫ t in P.lo..P.hi, P.φ t ^ 2 = P.b P.lo - P.b P.hi := by
    have hder : ∀ t ∈ uIcc P.lo P.hi, HasDerivAt (fun s => -P.b s) (P.φ t ^ 2) t := fun t ht => by
      rw [uIcc_of_le hlt.le] at ht
      have h1 := (torus_b_hasDerivAt hP t).fun_neg
      have hs : Real.sign (sin t) = 1 :=
        Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hlo ht.1) (lt_of_le_of_lt ht.2 hhi))
      simpa [hs] using h1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hP.φ_smooth.continuous.pow 2).intervalIntegrable _ _)
    linarith
  have hpos : 0 < ∫ t in P.lo..P.hi, P.φ t ^ 2 := by
    rw [intervalIntegral.integral_of_le hlt.le]
    set mid : ℝ := (P.lo + P.hi) / 2
    have hmid : mid ∈ Ioo P.lo P.hi := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hmid_pos : 0 < P.φ mid ^ 2 := sq_pos_of_pos (hP.φ_pos mid hmid)
    have hopen : IsOpen {t : ℝ | P.φ mid ^ 2 / 2 < P.φ t ^ 2} :=
      isOpen_lt continuous_const (hP.φ_smooth.continuous.pow 2)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen.inter isOpen_Ioo) mid
      ⟨show P.φ mid ^ 2 / 2 < P.φ mid ^ 2 by linarith, hmid⟩
    set r : ℝ := δ / 2
    have hr_pos : 0 < r := by positivity
    have hsub : Ioc (mid - r) (mid + r) ⊆ Ioc P.lo P.hi := fun t ht => by
      have ht_ball : t ∈ Metric.ball mid δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp only [r] at ht; linarith [ht.1], by dsimp only [r] at ht; linarith [ht.2]⟩
      have h1 := (hball ht_ball).2
      exact ⟨h1.1, h1.2.le⟩
    have hlower : ∫ t in Ioc (mid - r) (mid + r), P.φ mid ^ 2 / 2 ≤ ∫ t in Ioc P.lo P.hi, P.φ t ^ 2 := by
      calc ∫ t in Ioc (mid - r) (mid + r), P.φ mid ^ 2 / 2
          ≤ ∫ t in Ioc (mid - r) (mid + r), P.φ t ^ 2 := by
            refine setIntegral_mono_on integrableOn_const
              ((hP.φ_smooth.continuous.pow 2).integrableOn_Ioc) measurableSet_Ioc fun t ht => ?_
            have ht_ball : t ∈ Metric.ball mid δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by dsimp only [r] at ht; linarith [ht.1], by dsimp only [r] at ht; linarith [ht.2]⟩
            exact (hball ht_ball).1.le
        _ ≤ ∫ t in Ioc P.lo P.hi, P.φ t ^ 2 :=
            setIntegral_mono_set ((hP.φ_smooth.continuous.pow 2).integrableOn_Ioc)
              (Eventually.of_forall fun t => sq_nonneg _) (Eventually.of_forall hsub)
    have hval : ∫ _ in Ioc (mid - r) (mid + r), P.φ mid ^ 2 / 2 = (2 * r) * (P.φ mid ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        show mid + r - (mid - r) = 2 * r by ring, ENNReal.toReal_ofReal (by positivity)]
    rw [hval] at hlower
    nlinarith
  have hblo : P.b P.lo = P.b 0 := torus_b_eq_zero_on_Icc hP ⟨hlo.le, le_rfl⟩
  have hbhi : P.b P.hi = P.b π := torus_b_eq_pi_on_Icc hP ⟨le_rfl, hhi.le⟩
  linarith

/-- Associated strip profile `stripOfTorus P` obtained by zeroing `P.b - P.b π` outside `[-π, π]`
and normalizing so `b(0) = 1`. Allows direct reuse of strip theorems (`Vgraph_cut`,
`integral_mul_graphScalar_sub_b`, `psiPlus`, `psiMinus`) on the torus! -/
def stripOfTorus (P : Profile) : Profile where
  b := fun y => if |y| ≤ π then (P.b y - P.b π) / (P.b 0 - P.b π) else 0
  φ := fun y => if |y| ≤ π then P.φ y / √(P.b 0 - P.b π) else 0
  lo := P.lo
  hi := P.hi

lemma stripOfTorus_E (P : Profile) : (stripOfTorus P).E = P.E := rfl

lemma stripOfTorus_p {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : |y| ≤ π) :
    (stripOfTorus P).p y = P.p y / (P.b 0 - P.b π) := by
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  unfold Profile.p stripOfTorus
  simp only [hy, ↓reduceIte, div_pow, Real.sq_sqrt hc0.le]
  ring

lemma stripOfTorus_isStrip {P : Profile} (hP : P.IsTorus) : (stripOfTorus P).IsStrip := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  have hsq : 0 < √(P.b 0 - P.b π) := Real.sqrt_pos.mpr hc0
  have hb_zero_outer : ∀ y : ℝ, P.hi ≤ |y| → |y| ≤ π → P.b y = P.b π := fun y hy1 hy2 => by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy1 hy2; exact torus_b_eq_pi_on_Icc hP ⟨hy1, hy2⟩
    · rw [abs_of_nonpos h0] at hy1 hy2; rw [← torus_b_even hP y]; exact torus_b_eq_pi_on_Icc hP ⟨hy1, hy2⟩
  have hφ_zero_outer : ∀ y : ℝ, P.hi ≤ |y| → |y| ≤ π → P.φ y = 0 := fun y hy1 hy2 => by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy1 hy2
      exact hP.φ_zero y ⟨by linarith, hy2⟩ fun h => by linarith [h.2]
    · rw [abs_of_nonpos h0] at hy1 hy2
      rw [← hP.φ_even y]
      exact hP.φ_zero (-y) ⟨by linarith, hy2⟩ fun h => by linarith [h.2]
  have hb_smooth : ContDiff ℝ ∞ (stripOfTorus P).b := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : |y| < π
    · have hev : (stripOfTorus P).b =ᶠ[𝓝 y] fun t => (P.b t - P.b π) / (P.b 0 - P.b π) := by
        have hopen : IsOpen {t : ℝ | |t| < π} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hy] with t ht
        simp [stripOfTorus, ht.le]
      exact (((hP.b_smooth.sub contDiff_const).div_const _).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hy
      have hev : (stripOfTorus P).b =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | P.hi < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hhi hy)] with t ht
        simp only [stripOfTorus]
        split_ifs with htpi
        · rw [hb_zero_outer t ht.le htpi, sub_self, zero_div]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_smooth : ContDiff ℝ ∞ (stripOfTorus P).φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : |y| < π
    · have hev : (stripOfTorus P).φ =ᶠ[𝓝 y] fun t => P.φ t / √(P.b 0 - P.b π) := by
        have hopen : IsOpen {t : ℝ | |t| < π} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hy] with t ht
        simp [stripOfTorus, ht.le]
      exact ((hP.φ_smooth.div_const _).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hy
      have hev : (stripOfTorus P).φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | P.hi < |t|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hhi hy)] with t ht
        simp only [stripOfTorus]
        split_ifs with htpi
        · rw [hφ_zero_outer t ht.le htpi, zero_div]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact {
    lo_pos := hlo
    lo_lt_hi := hlt
    b_smooth := hb_smooth
    φ_smooth := hφ_smooth
    φ_even := fun y => by simp [stripOfTorus, abs_neg, hP.φ_even]
    φ_pos := fun y hy => by
      change y ∈ Ioo P.lo P.hi at hy
      have hy_pi : |y| ≤ π := by rw [abs_of_pos (lt_trans hlo hy.1)]; linarith [hy.2, hhi]
      simp only [stripOfTorus, hy_pi, ↓reduceIte]
      exact div_pos (hP.φ_pos y hy) hsq
    φ_zero := fun y hy0 hnot => by
      simp only [stripOfTorus]
      split_ifs with hypi
      · rw [abs_of_nonneg hy0] at hypi
        rw [hP.φ_zero y ⟨hy0, hypi⟩ hnot, zero_div]
      · rfl
    b_deriv := fun y => by
      by_cases hy : |y| < π
      · have hev : (stripOfTorus P).b =ᶠ[𝓝 y] fun t => (P.b t - P.b π) / (P.b 0 - P.b π) := by
          have hopen : IsOpen {t : ℝ | |t| < π} := isOpen_lt continuous_abs continuous_const
          filter_upwards [hopen.mem_nhds hy] with t ht
          simp [stripOfTorus, ht.le]
        rw [hev.deriv_eq, stripOfTorus_p hP hy.le]
        have hder : HasDerivAt (fun t => (P.b t - P.b π) / (P.b 0 - P.b π))
            (deriv P.b y / (P.b 0 - P.b π)) y :=
          (((hP.b_smooth.differentiable (by simp) y).hasDerivAt).sub_const _).div_const _
        rw [hder.deriv, torus_b_deriv_eq_neg_p hP (abs_lt.mp hy), neg_div]
      · push Not at hy
        have hev : (stripOfTorus P).b =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {t : ℝ | P.hi < |t|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hhi hy)] with t ht
          simp only [stripOfTorus]
          split_ifs with htpi
          · rw [hb_zero_outer t ht.le htpi, sub_self, zero_div]
          · rfl
        rw [hev.deriv_eq, deriv_const]
        unfold Profile.p
        dsimp only [stripOfTorus]
        split_ifs with hypi
        · rw [hφ_zero_outer y (le_trans hhi.le hy) hypi]; simp
        · simp
    b_top := fun y hy => by
      simp only [stripOfTorus]
      split_ifs with hypi
      · rw [hb_zero_outer y (by rw [abs_of_pos (lt_of_lt_of_le (lt_trans hlo hlt) hy)]; exact hy) hypi,
          sub_self, zero_div]
      · rfl
    b_zero := by
      simp only [stripOfTorus, abs_zero, pi_pos.le, ↓reduceIte]
      exact div_self hc0.ne'
  }

/-- On `(-π, π)`, `graphScalarT P Z` is an affine rescaling of `graphScalar (stripOfTorus P) Z`. -/
lemma graphScalarT_eq_stripOfTorus {P : Profile} (hP : P.IsTorus) (Z : ℝ × ℝ → ℝ)
    {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (-π) π) :
    graphScalarT P Z q = (P.b 0 - P.b π) * graphScalar (stripOfTorus P) Z q + P.b π := by
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  have hmod : toIocMod Real.two_pi_pos (-π) q.2 = q.2 :=
    toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨hq.1, by linarith [hq.2]⟩
  unfold graphScalarT graphScalar
  rw [hmod, stripOfTorus_E]
  split_ifs with hex
  · set s := sSup {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}
    have hs_mem : |s| ≤ π := by
      have hne : {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2}.Nonempty := hex
      have hbdd : BddAbove {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2} :=
        ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
      obtain ⟨y0, hy0⟩ := hex
      have h1 : -P.hi ≤ s := le_trans (abs_le.mp hy0.1.2).1 (le_csSup hbdd hy0)
      have h2 : s ≤ P.hi := csSup_le ⟨y0, hy0⟩ fun y hy => (abs_le.mp hy.1.2).2
      exact abs_le.mpr ⟨by linarith [hP.hi_lt_pi], by linarith [hP.hi_lt_pi]⟩
    simp only [stripOfTorus, hs_mem, ↓reduceIte]
    field_simp [hc0.ne']
    ring
  · have hhi_pi : |P.hi| ≤ π := by
      rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.hi_lt_pi.le
    have hbhi : P.b P.hi = P.b π := torus_b_eq_pi_on_Icc hP ⟨le_rfl, hP.hi_lt_pi.le⟩
    simp only [stripOfTorus, hhi_pi, ↓reduceIte, hbhi, sub_self, zero_div, mul_zero, zero_add]

/-- Smooth cutoff `psiPlusT P` equal to `P.p` on `[P.lo, P.hi]` and `0` outside `(P.lo, P.hi)`. -/
def psiPlusT (P : Profile) (y : ℝ) : ℝ :=
  if y ∈ Icc P.lo P.hi then P.p y else 0

/-- Smooth cutoff `psiMinusT P` equal to `P.p` on `[-P.hi, -P.lo]` and `0` outside `(-P.hi, -P.lo)`. -/
def psiMinusT (P : Profile) (y : ℝ) : ℝ :=
  if y ∈ Icc (-P.hi) (-P.lo) then P.p y else 0

lemma psiPlusT_eq_mul_psiPlus {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    psiPlusT P y = (P.b 0 - P.b π) * psiPlus (stripOfTorus P) y := by
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  unfold psiPlusT psiPlus
  by_cases hy : y ∈ Icc P.lo P.hi
  · have hy0 : 0 ≤ y := le_trans hP.lo_pos.le hy.1
    have hy_pos : 0 < y := lt_of_lt_of_le hP.lo_pos hy.1
    have hypi : |y| ≤ π := by rw [abs_of_nonneg hy0]; exact hy.2.trans hP.hi_lt_pi.le
    simp only [hy, hy0, ↓reduceIte, Profile.p, Real.sign_of_pos hy_pos, one_mul,
      stripOfTorus, hypi, div_pow, Real.sq_sqrt hc0.le]
    field_simp [hc0.ne']
  · simp only [hy, ↓reduceIte]
    split_ifs with hy0
    · have hnot : y ∉ Ioo P.lo P.hi := fun h => hy ⟨h.1.le, h.2.le⟩
      have hφ0 : (stripOfTorus P).φ y = 0 := (stripOfTorus_isStrip hP).φ_zero y hy0 hnot
      simp [hφ0]
    · simp

lemma psiMinusT_eq_mul_psiMinus {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    psiMinusT P y = (P.b 0 - P.b π) * psiMinus (stripOfTorus P) y := by
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  unfold psiMinusT psiMinus
  by_cases hy : y ∈ Icc (-P.hi) (-P.lo)
  · have hy0 : y ≤ 0 := by linarith [hy.2, hP.lo_pos]
    have hy_neg : y < 0 := by linarith [hy.2, hP.lo_pos]
    have hypi : |y| ≤ π := by rw [abs_of_nonpos hy0]; linarith [hy.1, hP.hi_lt_pi]
    simp only [hy, hy0, ↓reduceIte, Profile.p, Real.sign_of_neg hy_neg, neg_one_mul,
      stripOfTorus, hypi, div_pow, Real.sq_sqrt hc0.le]
    field_simp [hc0.ne']
  · simp only [hy, ↓reduceIte]
    split_ifs with hy0
    · have hnot : -y ∉ Ioo P.lo P.hi := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩
      have hφ0 : (stripOfTorus P).φ y = 0 := by
        rw [← (stripOfTorus_isStrip hP).φ_even y]
        exact (stripOfTorus_isStrip hP).φ_zero (-y) (by linarith) hnot
      simp [hφ0]
    · simp

lemma contDiff_psiPlusT {P : Profile} (hP : P.IsTorus) : ContDiff ℝ ∞ (psiPlusT P) := by
  have heq : psiPlusT P = fun y => (P.b 0 - P.b π) * psiPlus (stripOfTorus P) y :=
    funext (psiPlusT_eq_mul_psiPlus hP)
  rw [heq]; exact contDiff_const.mul (contDiff_psiPlus (stripOfTorus_isStrip hP))

lemma contDiff_psiMinusT {P : Profile} (hP : P.IsTorus) : ContDiff ℝ ∞ (psiMinusT P) := by
  have heq : psiMinusT P = fun y => (P.b 0 - P.b π) * psiMinus (stripOfTorus P) y :=
    funext (psiMinusT_eq_mul_psiMinus hP)
  rw [heq]; exact contDiff_const.mul (contDiff_psiMinus (stripOfTorus_isStrip hP))

lemma psiPlusT_eq_zero_of_not_mem {P : Profile} {y : ℝ} (hy : y ∉ Icc P.lo P.hi) :
    psiPlusT P y = 0 := by simp [psiPlusT, hy]

lemma psiMinusT_eq_zero_of_not_mem {P : Profile} {y : ℝ} (hy : y ∉ Icc (-P.hi) (-P.lo)) :
    psiMinusT P y = 0 := by simp [psiMinusT, hy]

lemma psiPlusT_eq_torusP_on_Ioo {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ Ioo 0 π) :
    psiPlusT P y = WaveZ1.torusP P y := by
  have h1 : WaveZ1.torusP P y = P.p y := WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [hy.1, pi_pos], hy.2.le⟩
  rw [h1]
  unfold psiPlusT
  by_cases hmem : y ∈ Icc P.lo P.hi
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    have hnot : y ∉ Ioo P.lo P.hi := fun h => hmem ⟨h.1.le, h.2.le⟩
    have hφ0 : P.φ y = 0 := hP.φ_zero y ⟨hy.1.le, hy.2.le⟩ hnot
    simp [Profile.p, hφ0]

lemma psiMinusT_eq_torusP_on_Ioo {P : Profile} (hP : P.IsTorus) {y : ℝ} (hy : y ∈ Ioo (-π) 0) :
    psiMinusT P y = WaveZ1.torusP P y := by
  have h1 : WaveZ1.torusP P y = P.p y := WaveZ1.torusP_eq_p_on_Icc hP ⟨hy.1.le, by linarith [hy.2, pi_pos]⟩
  rw [h1]
  unfold psiMinusT
  by_cases hmem : y ∈ Icc (-P.hi) (-P.lo)
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    have hnot : -y ∉ Ioo P.lo P.hi := fun h => hmem ⟨by linarith [h.2], by linarith [h.1]⟩
    have hφ0 : P.φ y = 0 := by
      rw [← hP.φ_even y]; exact hP.φ_zero (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ hnot
    simp [Profile.p, hφ0]

/-- Uniform `C^m` bounds on `psiPlusT (fam μ)` and `psiMinusT (fam μ)` across a `SquareFam`! -/
lemma squareFam_psiT_bounds {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ μ ∈ Ioc 0 μ₀, ∀ k ≤ m, ∀ y : ℝ,
      |iteratedDeriv k (psiPlusT (fam μ)) y| ≤ Mp ∧
      |iteratedDeriv k (psiMinusT (fam μ)) y| ≤ Mp := by
  obtain ⟨Mp, _, hMp_nn, _, hsm⟩ := WaveZ1.squareFam_torusP_and_U_smooth hF m
  refine ⟨Mp, hMp_nn, fun μ hμ k hk y => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hlo : (fam μ).lo = a := hF.lo_eq μ hμ
  have hhi : (fam μ).hi = π - a := hF.hi_eq μ hμ
  have hbd := (hsm μ hμ).2.1 k hk
  constructor
  · by_cases hy : y ∈ Ioo 0 π
    · have hev : psiPlusT (fam μ) =ᶠ[𝓝 y] WaveZ1.torusP (fam μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        exact psiPlusT_eq_torusP_on_Ioo hP ht
      rw [hev.iteratedDeriv_eq]; exact hbd y
    · have hev : psiPlusT (fam μ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen ((Icc (fam μ).lo (fam μ).hi)ᶜ) := isClosed_Icc.isOpen_compl
        have hmem : y ∈ (Icc (fam μ).lo (fam μ).hi)ᶜ := fun h => hy ⟨lt_of_lt_of_le hP.lo_pos h.1, lt_of_le_of_lt h.2 hP.hi_lt_pi⟩
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact psiPlusT_eq_zero_of_not_mem ht
      rw [hev.iteratedDeriv_eq, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero, abs_zero]
      exact hMp_nn
  · by_cases hy : y ∈ Ioo (-π) 0
    · have hev : psiMinusT (fam μ) =ᶠ[𝓝 y] WaveZ1.torusP (fam μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        exact psiMinusT_eq_torusP_on_Ioo hP ht
      rw [hev.iteratedDeriv_eq]; exact hbd y
    · have hev : psiMinusT (fam μ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have hopen : IsOpen ((Icc (-(fam μ).hi) (-(fam μ).lo))ᶜ) := isClosed_Icc.isOpen_compl
        have hmem : y ∈ (Icc (-(fam μ).hi) (-(fam μ).lo))ᶜ := fun h =>
          hy ⟨by linarith [h.1, hP.hi_lt_pi], by linarith [h.2, hP.lo_pos]⟩
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact psiMinusT_eq_zero_of_not_mem ht
      rw [hev.iteratedDeriv_eq, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero, abs_zero]
      exact hMp_nn

/-! ### Section 2: `graphScalarT_c1`, `far_repr_c1`, and `graphRHS_torus_zero_mean` -/

/-- Any `SmallZ P 1 M0 M1 Z` on a torus profile yields `WaveSaddle.TightGraph (stripOfTorus P) Z`. -/
lemma SmallZ.toTightGraph_torus {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) :
    WaveSaddle.TightGraph (stripOfTorus P) Z := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hM1_le : M1 ≤ 1 / 4 := by linarith [hSmall.small1, hSmall.M1_nonneg]
  have htwo := (CmLe_iff_two_strips hlo hlt (m := 1)).mp hSmall.bound1
  have hsame : ∀ {a b : ℝ}, a < b →
      (ContDiffOn ℝ 1 Z (univ ×ˢ Icc a b) ∧
        ∀ k ≤ 1, ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k Z (univ ×ˢ Icc a b) q‖ ≤ M1) →
      ∀ (x y y' : ℝ), y ∈ Icc a b → y' ∈ Icc a b → |Z (x, y) - Z (x, y')| ≤ |y - y'| / 4 := by
    intro a b hab hS x y y' hy hy'
    have hconv : Convex ℝ ((univ : Set ℝ) ×ˢ Icc a b) := convex_univ.prod (convex_Icc a b)
    have hdiff : DifferentiableOn ℝ Z (univ ×ˢ Icc a b) := hS.1.differentiableOn (by simp)
    have hfd_le : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖fderivWithin ℝ Z (univ ×ˢ Icc a b) q‖ ≤ M1 := fun q hq => by
      have h1 := hS.2 1 le_rfl q hq
      have heq : ‖iteratedFDerivWithin ℝ 1 Z (univ ×ˢ Icc a b) q‖ = ‖fderivWithin ℝ Z (univ ×ˢ Icc a b) q‖ :=
        norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := Z) (s := univ ×ˢ Icc a b) (x := q) (uniqueDiffOn_strip hab q hq)
      rwa [heq] at h1
    have hmv := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd_le
      (⟨trivial, hy'⟩ : (x, y') ∈ (univ : Set ℝ) ×ˢ Icc a b)
      (⟨trivial, hy⟩ : (x, y) ∈ (univ : Set ℝ) ×ˢ Icc a b)
    rw [Real.norm_eq_abs] at hmv
    have hdist : ‖((x, y) : ℝ × ℝ) - (x, y')‖ = |y - y'| := by
      change max ‖x - x‖ ‖y - y'‖ = |y - y'|
      rw [sub_self, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
    rw [hdist] at hmv
    calc |Z (x, y) - Z (x, y')| ≤ M1 * |y - y'| := hmv
      _ ≤ (1 / 4 : ℝ) * |y - y'| := mul_le_mul_of_nonneg_right hM1_le (abs_nonneg _)
      _ = |y - y'| / 4 := by ring
  refine ⟨fun x y hy => (hSmall.bound0 (x, y) ⟨trivial, hy⟩).trans hSmall.small0, ?_, hSmall.bound1.1.continuousOn⟩
  intro x y hy y' hy' hpos
  change y ∈ P.E at hy; change y' ∈ P.E at hy'
  rw [hE_eq] at hy hy'
  rcases hy with hy1 | hy2 <;> rcases hy' with hy'1 | hy'2
  · exact hsame (by linarith) htwo.2 x y y' hy1 hy'1
  · have : y * y' < 0 := mul_neg_of_neg_of_pos (by linarith [hy1.2]) (by linarith [hy'2.1])
    linarith
  · have : y * y' < 0 := mul_neg_of_pos_of_neg (by linarith [hy2.1]) (by linarith [hy'1.2])
    linarith
  · exact hsame hlt htwo.1 x y y' hy2 hy'2

/-- For a torus profile `P.IsTorus` and small `C¹` `PerX 1` graph `Z`, `graphScalarT P Z` is `C¹`
and `Periodic2` on all of `ℝ²` (by applying `scalar_of_graph_torus` to a time-independent graph). -/
lemma graphScalarT_c1 {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hper : PerX 1 Z) (hM0_hi : M0 ≤ (π - P.hi) / 2) :
    ContDiff ℝ 1 (graphScalarT P Z) ∧ Periodic2 (graphScalarT P Z) := by
  have hSmall_s : SmallZ (stripOfTorus P) 1 M0 M1 Z :=
    ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
  have hok_s : GraphOK (stripOfTorus P) Z := hSmall_s.toGraphOK (stripOfTorus_isStrip hP) one_pos
  have hok : GraphOK P Z := ⟨hok_s.small, hok_s.lip⟩
  have hZ_cd1_base : ContDiffOn ℝ 1 Z (univ ×ˢ P.E) := by
    simpa only [Nat.cast_one] using hSmall.bound1.1
  have hZ_cd1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.2) (Icc (0 : ℝ) 1 ×ˢ (univ ×ˢ P.E)) :=
    hZ_cd1_base.comp contDiffOn_snd (fun _ h => h.2)
  have hres := scalar_of_graph_torus P hP 0 1 zero_lt_one (fun _ _ => (0, 0)) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ => Z) hZ_cd1 (fun _ _ => hper)
    (fun _ _ => ⟨hok, fun x y hy => (hSmall.bound0 (x, y) ⟨trivial, hy⟩).trans hM0_hi⟩)
    (fun s _ q _ => by
      have h0 : HasDerivWithinAt (fun _ : ℝ => Z q) 0 (Icc (0 : ℝ) 1) s :=
        hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (Z q)
      simpa only [zero_mul, sub_zero] using h0)
  refine ⟨?_, hres.2.1 0 ⟨le_rfl, zero_le_one⟩⟩
  have hmap : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ((0 : ℝ), q)) univ :=
    (contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id
  have hslice := hres.1.comp hmap (fun q _ => ⟨⟨le_rfl, zero_le_one⟩, trivial⟩)
  exact contDiffOn_univ.mp hslice

/-- If `OddGraph Z` and small `Z`, then `graphScalarT P Z` is even: `θ(-q) = θ(q)`. -/
lemma graphScalarT_even {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hodd : OddGraph Z) (hM0_hi : M0 ≤ (π - P.hi) / 2) (q : ℝ × ℝ) :
    graphScalarT P Z (-q) = graphScalarT P Z q := by
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have htight : WaveSaddle.TightGraph (stripOfTorus P) Z := SmallZ.toTightGraph_torus hP hSmall
  -- Reduce both sides to `Ioc (-π) π` via `toIocMod`
  have hstrip_even : ∀ p : ℝ × ℝ, graphScalar (stripOfTorus P) Z (-p) = graphScalar (stripOfTorus P) Z p := by
    intro p
    suffices hpos : ∀ w : ℝ × ℝ, 0 ≤ w.2 → graphScalar (stripOfTorus P) Z (-w) = graphScalar (stripOfTorus P) Z w by
      rcases le_total 0 p.2 with h0 | h0
      · exact hpos p h0
      · have h1 := hpos (-p) (by simp only [Prod.snd_neg]; linarith)
        simpa only [neg_neg] using h1.symm
    intro w hw
    rw [show (-w : ℝ × ℝ) = (-w.1, -w.2) from Prod.ext rfl rfl,
      WaveSaddle.graphScalar_eq_indicator_pos hS htight w.1 hw,
      WaveSaddle.graphScalar_eq_indicator_neg hS htight (-w.1) (by linarith)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show (stripOfTorus P).lo ≤ (stripOfTorus P).hi from hP.lo_lt_hi.le),
      ← intervalIntegral.integral_of_le (show -(stripOfTorus P).hi ≤ -(stripOfTorus P).lo by change -P.hi ≤ -P.lo; linarith [hP.lo_lt_hi])]
    have hneg_eq : ∀ y : ℝ, (if -y + Z (-w.1, -y) ≤ -w.2 then -(stripOfTorus P).p (-y) else 0) =
        if w.2 ≤ y + Z (w.1, y) then (stripOfTorus P).p y else 0 := fun y => by
      have hZ_odd : Z (-w.1, -y) = -Z (w.1, y) := by
        simpa only [Prod.neg_mk] using hodd (w.1, y)
      have hcond : (-y + Z (-w.1, -y) ≤ -w.2) ↔ (w.2 ≤ y + Z (w.1, y)) := by
        rw [hZ_odd]; constructor <;> intro h <;> linarith
      rw [profile_p_neg hS.φ_even, neg_neg]
      simp only [hcond]
    have hch2 := intervalIntegral.integral_comp_neg
      (fun y : ℝ => if y + Z (-w.1, y) ≤ -w.2 then -(stripOfTorus P).p y else 0)
      (a := (stripOfTorus P).lo) (b := (stripOfTorus P).hi)
    rw [← hch2]
    exact intervalIntegral.integral_congr fun y _ => hneg_eq y
  -- Now relate `toIocMod (2π) (-π) (-q.2)` to `-toIocMod (2π) (-π) q.2`!
  set r : ℝ := toIocMod Real.two_pi_pos (-π) q.2
  have hr_mem : r ∈ Ioc (-π) π := by
    have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) q.2
    rwa [show -π + 2 * π = π by ring] at h
  by_cases hr_pi : r = π
  · -- At `r = π`, `toIocMod (-q.2) = π` too, and `graphScalar P Z (_, π) = P.b P.hi`!
    have hmod_neg : toIocMod Real.two_pi_pos (-π) (-q.2) = π := by
      have hk := toIocMod_sub_self Real.two_pi_pos (-π) q.2
      set k : ℤ := toIocDiv Real.two_pi_pos (-π) q.2
      rw [zsmul_eq_mul, Int.cast_neg] at hk
      have hq_eq : q.2 = π + (k : ℝ) * (2 * π) := by
        dsimp only [r] at hr_pi; linarith
      have hneg_q : -q.2 = π + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) := by
        rw [hq_eq]; push_cast; ring
      rw [hneg_q, ← zsmul_eq_mul, toIocMod_add_zsmul]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hpi_val : ∀ x : ℝ, graphScalar P Z (x, π) = P.b P.hi := fun x => by
      have hgt : ∀ y ∈ P.E, y + Z (x, y) < π := fun y hy => by
        have h1 := (abs_le.mp hy.2).2
        have h2 := (abs_le.mp ((hSmall.bound0 (x, y) ⟨trivial, hy⟩).trans hM0_hi)).2
        linarith [hP.hi_lt_pi]
      have hmax : P.hi + Z (x, P.hi) ≤ π := (hgt P.hi ⟨by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
        by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩).le
      unfold graphScalar
      have hex : ∃ y ∈ P.E, y + Z (x, y) ≤ π :=
        ⟨P.hi, ⟨by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
          by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩, hmax⟩
      simp only [hex, ↓reduceIte]
      have hsup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ π} = P.hi := by
        apply le_antisymm
        · exact csSup_le hex fun y hy => (abs_le.mp hy.1.2).2
        · exact le_csSup ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
            ⟨⟨by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
              by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩, hmax⟩
      rw [hsup]
    unfold graphScalarT
    simp only [Prod.fst_neg, Prod.snd_neg, hmod_neg, show toIocMod Real.two_pi_pos (-π) q.2 = π from hr_pi]
    rw [hpi_val (-q.1), hpi_val q.1]
  · have hr_open : r ∈ Ioo (-π) π := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 hr_pi⟩
    have hnr_open : -r ∈ Ioo (-π) π := ⟨by linarith [hr_open.2], by linarith [hr_open.1]⟩
    have hmod_neg : toIocMod Real.two_pi_pos (-π) (-q.2) = -r := by
      have hk := toIocMod_sub_self Real.two_pi_pos (-π) q.2
      set k : ℤ := toIocDiv Real.two_pi_pos (-π) q.2
      rw [zsmul_eq_mul, Int.cast_neg] at hk
      have hneg_q : -q.2 = -r + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) := by
        dsimp only [r] at hk ⊢; push_cast; linarith
      rw [hneg_q, ← zsmul_eq_mul, toIocMod_add_zsmul]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hnr_open.1, by linarith [hnr_open.2]⟩
    have h1 : graphScalarT P Z (-q) = graphScalarT P Z (-q.1, -r) := by
      unfold graphScalarT
      simp only [Prod.fst_neg, Prod.snd_neg, hmod_neg,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hnr_open.1, by linarith [hnr_open.2]⟩]
    have h2 : graphScalarT P Z q = graphScalarT P Z (q.1, r) := by
      unfold graphScalarT
      simp only [show toIocMod Real.two_pi_pos (-π) q.2 = r from rfl,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hr_open.1, by linarith [hr_open.2]⟩]
    rw [h1, h2, graphScalarT_eq_stripOfTorus hP Z hnr_open, graphScalarT_eq_stripOfTorus hP Z hr_open]
    have h3 := hstrip_even (q.1, r)
    simp only [Prod.neg_mk] at h3
    rw [h3]

/-- Exact Fubini–FTC formula for `graphScalarT P Z - P.b` on `[-π, π]`. -/
lemma integral_mul_graphScalarT_sub_b {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hM0_hi : M0 ≤ (π - P.hi) / 2) (x : ℝ)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-π) π)) :
    ∫ Y in (-π)..π, F Y * (graphScalarT P Z (x, Y) - P.b Y) =
      ∫ y in P.E, P.p y * ∫ s in y..(y + Z (x, y)), F s := by
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have htight : WaveSaddle.TightGraph (stripOfTorus P) Z := SmallZ.toTightGraph_torus hP hSmall
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  -- Clamp `F` continuously to `[-2π, 2π]`
  let Fext : ℝ → ℝ := fun Y => F (max (-π) (min π Y))
  have hFext_cont : Continuous Fext :=
    hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun Y => by
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith [pi_pos]) (min_le_left _ _)
  have hFext_eq : ∀ Y ∈ Icc (-π) π, Fext Y = F Y := fun Y hY => by
    dsimp only [Fext]
    rw [min_eq_right hY.2, max_eq_right hY.1]
  have hM : (stripOfTorus P).hi + (stripOfTorus P).lo ≤ 2 * π := by
    change P.hi + P.lo ≤ 2 * π; linarith [hP.lo_lt_hi, hP.hi_lt_pi]
  have hstrip_int := WaveSaddle.integral_mul_graphScalar_sub_b hS htight x hM hFext_cont.continuousOn
  -- Outside `[-π, π]`, `graphScalar (stripOfTorus P) Z = 0 = (stripOfTorus P).b`!
  have hzero_outer : ∀ Y : ℝ, π ≤ |Y| → graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y = 0 := fun Y hY => by
    have hbY : (stripOfTorus P).b Y = 0 :=
      WaveSaddle.strip_b_eq_zero_of_abs_ge hS (by change P.hi ≤ |Y|; linarith [hP.hi_lt_pi])
    have hbhi : (stripOfTorus P).b P.hi = 0 := hS.b_top P.hi le_rfl
    have hgs0 : graphScalar (stripOfTorus P) Z (x, Y) = 0 := by
      unfold graphScalar
      rw [stripOfTorus_E]
      rcases le_total 0 Y with hY0 | hY0
      · rw [abs_of_nonneg hY0] at hY
        have hhi_mem : P.hi ∈ P.E := ⟨by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
          by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩
        have hle : P.hi + Z (x, P.hi) ≤ Y := by
          have h1 := (abs_le.mp ((hSmall.bound0 (x, P.hi) ⟨trivial, hhi_mem⟩).trans hM0_hi)).2
          linarith [hP.hi_lt_pi]
        have hex : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨P.hi, hhi_mem, hle⟩
        simp only [hex, ↓reduceIte]
        have hsup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = P.hi :=
          le_antisymm (csSup_le hex fun y hy => (abs_le.mp hy.1.2).2)
            (le_csSup ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩ ⟨hhi_mem, hle⟩)
        rw [hsup]; exact hbhi
      · rw [abs_of_nonpos hY0] at hY
        have hnot : ¬∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
          rintro ⟨y, hy, hle⟩
          have h1 := (abs_le.mp hy.2).1
          have h2 := (abs_le.mp ((hSmall.bound0 (x, y) ⟨trivial, hy⟩).trans hM0_hi)).1
          linarith [hP.hi_lt_pi]
        simp only [hnot, ↓reduceIte]; exact hbhi
    rw [hgs0, hbY, sub_self]
  -- Split `∫_{-2π}^{2π} = ∫_{-2π}^{-π} + ∫_{-π}^{π} + ∫_{π}^{2π}`; outer pieces vanish!
  have hcont_gs : Continuous (fun Y => graphScalar (stripOfTorus P) Z (x, Y)) :=
    (WaveSaddle.graphScalar_continuous hS htight).comp (continuous_const.prodMk continuous_id)
  have hcont_all : Continuous (fun Y => Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y)) :=
    hFext_cont.mul (hcont_gs.sub hS.b_smooth.continuous)
  have hL1 : ∫ Y in (-(2 * π))..(-π), Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) = 0 := by
    have h0 : ∫ Y in (-(2 * π))..(-π), Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) =
        ∫ _ in (-(2 * π))..(-π), (0 : ℝ) := intervalIntegral.integral_congr fun Y hY => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hY
      rw [hzero_outer Y (by rw [abs_of_nonpos (by linarith [hY.2, pi_pos])]; linarith [hY.2]), mul_zero]
    rw [h0, intervalIntegral.integral_zero]
  have hL3 : ∫ Y in π..(2 * π), Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) = 0 := by
    have h0 : ∫ Y in π..(2 * π), Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) =
        ∫ _ in π..(2 * π), (0 : ℝ) := intervalIntegral.integral_congr fun Y hY => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hY
      rw [hzero_outer Y (by rw [abs_of_nonneg (by linarith [hY.1, pi_pos])]; exact hY.1), mul_zero]
    rw [h0, intervalIntegral.integral_zero]
  have hsplit : ∫ Y in (-(2 * π))..(2 * π), Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) =
      ∫ Y in (-π)..π, Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (μ := volume) (-(2 * π)) (-π))
      (hcont_all.intervalIntegrable (μ := volume) (-π) (2 * π))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_all.intervalIntegrable (μ := volume) (-π) π)
      (hcont_all.intervalIntegrable (μ := volume) π (2 * π))
    rw [← h1, ← h2, hL1, hL3, zero_add, add_zero]
  rw [hsplit] at hstrip_int
  -- Multiply by `c₀ = P.b 0 - P.b π`!
  have hLHS : ∫ Y in (-π)..π, F Y * (graphScalarT P Z (x, Y) - P.b Y) =
      (P.b 0 - P.b π) * ∫ Y in (-π)..π, Fext Y * (graphScalar (stripOfTorus P) Z (x, Y) - (stripOfTorus P).b Y) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hae : ∀ᵐ Y ∂(volume.restrict (Ioc (-π) π)), Y ∈ Ioo (-π) π := by
      have hsub : Ioc (-π) π \ Ioo (-π) π = {π} := by
        ext Y; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, hnot⟩
          by_contra hne; exact hnot ⟨h1, lt_of_le_of_ne h2 hne⟩
        · rintro rfl; exact ⟨⟨by linarith [pi_pos], le_rfl⟩, fun h => lt_irrefl _ h.2⟩
      rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
      have hset : {Y : ℝ | ¬(Y ∈ Ioc (-π) π → Y ∈ Ioo (-π) π)} = {π} := by
        ext Y; simp only [mem_ofPred_eq, not_imp, mem_singleton_iff]
        rw [← Set.mem_sdiff, hsub, mem_singleton_iff]
      rw [hset]; exact measure_singleton π
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae] with Y hY
    have hY_cc : Y ∈ Icc (-π) π := ⟨hY.1.le, hY.2.le⟩
    have hY_abs : |Y| ≤ π := abs_le.mpr hY_cc
    rw [hFext_eq Y hY_cc, graphScalarT_eq_stripOfTorus hP Z hY]
    simp only [stripOfTorus, hY_abs, ↓reduceIte]
    field_simp [hc0.ne']
    ring
  rw [hLHS, hstrip_int, stripOfTorus_E, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y hy => ?_
  have hy_pi : |y| ≤ π := hy.2.trans hP.hi_lt_pi.le
  rw [stripOfTorus_p hP hy_pi]
  have hF_congr : ∫ s in y..(y + Z (x, y)), Fext s = ∫ s in y..(y + Z (x, y)), F s := by
    refine intervalIntegral.integral_congr fun s hs => hFext_eq s ?_
    have hy1 : |y| ≤ P.hi := hy.2
    have hZ_le : |Z (x, y)| ≤ (π - P.hi) / 2 := (hSmall.bound0 (x, y) ⟨trivial, hy⟩).trans hM0_hi
    have hy_cc := abs_le.mp hy1
    have hZ_cc := abs_le.mp hZ_le
    rcases le_total y (y + Z (x, y)) with hle | hle
    · rw [uIcc_of_le hle] at hs
      exact ⟨by linarith [hs.1, hP.hi_lt_pi], by linarith [hs.2, hP.hi_lt_pi]⟩
    · rw [uIcc_of_ge hle] at hs
      exact ⟨by linarith [hs.1, hP.hi_lt_pi], by linarith [hs.2, hP.hi_lt_pi]⟩
  rw [hF_congr]
  field_simp [hc0.ne']

/-! ### Section 2b: Smooth bump mollifier & `far_repr_c1` & `graphRHS_torus_zero_mean` -/

/-- Canonical fixed `GevreyBump` for torus velocity decomposition. -/
def torusBump : GevreyBump := Classical.choice exists_gevreyBump

/-- 2D product bump `ϱ₀(w.1 / ε) * ϱ₀(w.2 / ε)`. -/
def bump2D (ε : ℝ) (w : ℝ × ℝ) : ℝ :=
  torusBump.toFun (w.1 / ε) * torusBump.toFun (w.2 / ε)

/-- Total mass of `bump2D ε`. -/
def bumpMass (ε : ℝ) : ℝ := ∫ w : ℝ × ℝ, bump2D ε w

/-- Normalized smooth radial-like mollifier kernel of width `ε`. -/
def mollKer (ε : ℝ) (w : ℝ × ℝ) : ℝ := (bumpMass ε)⁻¹ * bump2D ε w

/-- Mollification `mollify ε g z = ∫ w, mollKer ε w • g (z - w)`. -/
def mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ)
    (g : ℝ × ℝ → E) (z : ℝ × ℝ) : E :=
  ∫ w : ℝ × ℝ, mollKer ε w • g (z - w)

lemma bump2D_nonneg (ε : ℝ) (w : ℝ × ℝ) : 0 ≤ bump2D ε w :=
  mul_nonneg (torusBump.range _).1 (torusBump.range _).1

lemma bump2D_even (ε : ℝ) (w : ℝ × ℝ) : bump2D ε (-w) = bump2D ε w := by
  simp only [bump2D, Prod.fst_neg, Prod.snd_neg, neg_div, torusBump.even]

lemma bump2D_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {w : ℝ × ℝ} (hw : ε ≤ |w.1| ∨ ε ≤ |w.2|) :
    bump2D ε w = 0 := by
  obtain ⟨r, hr, hzero⟩ := torusBump.support
  unfold bump2D
  rcases hw with h1 | h2
  · have : r ≤ |w.1 / ε| := le_trans hr.le (by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]; exact h1)
    rw [hzero _ this, zero_mul]
  · have : r ≤ |w.2 / ε| := le_trans hr.le (by rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]; exact h2)
    rw [hzero _ this, mul_zero]

lemma bump2D_contDiff {ε : ℝ} : ContDiff ℝ ∞ (bump2D ε) :=
  (torusBump.smooth.comp (contDiff_fst.div_const ε)).mul
    (torusBump.smooth.comp (contDiff_snd.div_const ε))

lemma bump2D_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (bump2D ε) volume := by
  have hcomp : HasCompactSupport (bump2D ε) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-ε) ε ×ˢ Icc (-ε) ε))
      fun w hw => by
        by_contra hnot
        apply hw
        refine bump2D_eq_zero_of_ge hε ?_
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with (h1 | h1) | (h2 | h2)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
  exact bump2D_contDiff.continuous.integrable_of_hasCompactSupport hcomp

lemma bumpMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < bumpMass ε := by
  unfold bumpMass
  set B : Set (ℝ × ℝ) := Icc (-(ε / 4)) (ε / 4) ×ˢ Icc (-(ε / 4)) (ε / 4)
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have h1 : ∫ w in B, (1 : ℝ) ≤ ∫ w in B, bump2D ε w := by
    have hB_fin : volume B ≠ ⊤ := by
      rw [show B = Icc (-(ε / 4)) (ε / 4) ×ˢ Icc (-(ε / 4)) (ε / 4) from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine setIntegral_mono_on (integrableOn_const hB_fin)
      ((bump2D_integrable hε).integrableOn) hB_meas fun w hw => ?_
    have hw1 : |w.1 / ε| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      have := abs_le.mpr hw.1; linarith
    have hw2 : |w.2 / ε| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      have := abs_le.mpr hw.2; linarith
    simp [bump2D, torusBump.one _ hw1, torusBump.one _ hw2]
  have h2 : ∫ w in B, bump2D ε w ≤ ∫ w : ℝ × ℝ, bump2D ε w :=
    setIntegral_le_integral (bump2D_integrable hε) (Eventually.of_forall (bump2D_nonneg ε))
  have hvol : ∫ _ in B, (1 : ℝ) = (ε / 2) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      show B = Icc (-(ε / 4)) (ε / 4) ×ˢ Icc (-(ε / 4)) (ε / 4) from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show ε / 4 - -(ε / 4) = ε / 2 by ring, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity), sq]
  rw [hvol] at h1
  nlinarith [sq_pos_of_pos (show 0 < ε / 2 by positivity)]

lemma mollKer_nonneg {ε : ℝ} (hε : 0 < ε) (w : ℝ × ℝ) : 0 ≤ mollKer ε w :=
  mul_nonneg (inv_nonneg.mpr (bumpMass_pos hε).le) (bump2D_nonneg ε w)

lemma mollKer_even (ε : ℝ) (w : ℝ × ℝ) : mollKer ε (-w) = mollKer ε w := by
  simp [mollKer, bump2D_even]

lemma mollKer_eq_zero_of_ge {ε : ℝ} (hε : 0 < ε) {w : ℝ × ℝ} (hw : ε ≤ |w.1| ∨ ε ≤ |w.2|) :
    mollKer ε w = 0 := by
  simp [mollKer, bump2D_eq_zero_of_ge hε hw]

lemma mollKer_contDiff {ε : ℝ} : ContDiff ℝ ∞ (mollKer ε) :=
  contDiff_const.mul bump2D_contDiff

lemma mollKer_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (mollKer ε) volume :=
  (bump2D_integrable hε).const_mul _

lemma integral_mollKer {ε : ℝ} (hε : 0 < ε) : ∫ w : ℝ × ℝ, mollKer ε w = 1 := by
  unfold mollKer
  rw [MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (bumpMass_pos hε).ne'

lemma mollify_periodic2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    {g : ℝ × ℝ → E} (hper : Periodic2 g) : Periodic2 (mollify ε g) := fun x y => by
  unfold mollify
  constructor
  · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have h1 : (x + 2 * π, y) - w = ((x - w.1) + 2 * π, y - w.2) := Prod.ext (by simp only [Prod.fst_sub]; ring) rfl
    rw [h1, (hper (x - w.1) (y - w.2)).1]; rfl
  · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have h1 : (x, y + 2 * π) - w = (x - w.1, (y - w.2) + 2 * π) := Prod.ext rfl (by simp only [Prod.snd_sub]; ring)
    rw [h1, (hper (x - w.1) (y - w.2)).2]; rfl

lemma mollify_even {ε : ℝ} {g : ℝ × ℝ → ℝ} (heven : ∀ z, g (-z) = g z) (z : ℝ × ℝ) :
    mollify ε g (-z) = mollify ε g z := by
  unfold mollify
  have hch := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure (ℝ × ℝ)))
    (fun w : ℝ × ℝ => mollKer ε w • g (-z - w))
  rw [← hch]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [mollKer_even, show -z - -w = -(z - w) by abel, heven]

lemma mollify_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (hε : 0 < ε) {g : ℝ × ℝ → E} (hg : Continuous g) (hper : Periodic2 g) :
    ContDiff ℝ ∞ (mollify ε g) := by
  -- Rewrite as `z ↦ ∫ y, mollKer ε (z - y) • g y` and differentiate under the integral sign on every compact ball!
  obtain ⟨Mg, hMg_nn, hMg⟩ := periodic2_continuous_bdd hg hper
  have heq : ∀ z : ℝ × ℝ, mollify ε g z = ∫ y : ℝ × ℝ, mollKer ε (z - y) • g y := fun z => by
    unfold mollify
    have hch := MeasureTheory.integral_sub_left_eq_self (fun w : ℝ × ℝ => mollKer ε w • g (z - w)) volume z
    simpa only [sub_sub_cancel] using hch.symm
  rw [contDiff_iff_contDiffAt]
  intro z₀
  rw [contDiffAt_infty]
  intro m
  -- On the closed ball `‖z - z₀‖ ≤ 1`, `mollKer ε (z - y) = 0` outside the compact box `K` around `z₀`!
  set R : ℝ := ‖z₀‖ + 1 + ε
  set K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hball_eq : ∀ z : ℝ × ℝ, z ∈ (univ : Set ℝ) ×ˢ Icc (z₀.2 - 1) (z₀.2 + 1) →
      ‖z - z₀‖ ≤ 1 → mollify ε g z = ∫ y in K, mollKer ε (z - y) • g y := fun z _ hz => by
    rw [heq z]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hge : ε ≤ |(z - y).1| ∨ ε ≤ |(z - y).2| := by
      have hz1 : |z.1| ≤ ‖z₀‖ + 1 := by
        have h1 : |z.1 - z₀.1| ≤ 1 := (norm_fst_le (z - z₀)).trans hz
        have h2 : |z₀.1| ≤ ‖z₀‖ := norm_fst_le z₀
        have h3 := abs_sub_abs_le_abs_sub z.1 z₀.1
        linarith
      have hz2 : |z.2| ≤ ‖z₀‖ + 1 := by
        have h1 : |z.2 - z₀.2| ≤ 1 := (norm_snd_le (z - z₀)).trans hz
        have h2 : |z₀.2| ≤ ‖z₀‖ := norm_snd_le z₀
        have h3 := abs_sub_abs_le_abs_sub z.2 z₀.2
        linarith
      simp only [K, mem_prod, mem_Icc, not_and_or, not_le] at hy
      simp only [Prod.fst_sub, Prod.snd_sub]
      rcases hy with (h1 | h1) | (h2 | h2)
      · left; have := abs_le.mp hz1; rw [abs_of_pos (by dsimp only [R] at h1; linarith)]; dsimp only [R] at h1; linarith
      · left; have := abs_le.mp hz1; rw [abs_of_neg (by dsimp only [R] at h1; linarith)]; dsimp only [R] at h1; linarith
      · right; have := abs_le.mp hz2; rw [abs_of_pos (by dsimp only [R] at h2; linarith)]; dsimp only [R] at h2; linarith
      · right; have := abs_le.mp hz2; rw [abs_of_neg (by dsimp only [R] at h2; linarith)]; dsimp only [R] at h2; linarith
    rw [mollKer_eq_zero_of_ge hε hge, zero_smul]
  -- Bound `‖iteratedFDeriv ℝ k (mollKer ε) w‖` uniformly on `ℝ × ℝ` for `k ≤ m`!
  have hmk_bdd : ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ k ≤ m, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ k (mollKer ε) w‖ ≤ Mk := by
    have hK0 : IsCompact (Icc (-ε) ε ×ˢ Icc (-ε) ε) := isCompact_Icc.prod isCompact_Icc
    have hex : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ w : ℝ × ℝ, ‖iteratedFDeriv ℝ k (mollKer ε) w‖ ≤ Ck := fun k => by
      obtain ⟨C0, hC0⟩ := hK0.exists_bound_of_continuousOn
        ((mollKer_contDiff (ε := ε)).continuous_iteratedFDeriv (by simp) |>.continuousOn)
      refine ⟨max C0 0, le_max_right _ _, fun w => ?_⟩
      by_cases hw : w ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε
      · exact (hC0 w hw).trans (le_max_left _ _)
      · have hev : mollKer ε =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          have hopen : IsOpen ((Icc (-ε) ε ×ˢ Icc (-ε) ε)ᶜ) := (isClosed_Icc.prod isClosed_Icc).isOpen_compl
          filter_upwards [hopen.mem_nhds hw] with u hu
          simp only [mem_compl_iff, mem_prod, mem_Icc, not_and_or, not_le] at hu
          refine mollKer_eq_zero_of_ge hε ?_
          rcases hu with (h1 | h1) | (h2 | h2)
          · left; rw [abs_of_neg (by linarith)]; linarith
          · left; rw [abs_of_pos (by linarith)]; linarith
          · right; rw [abs_of_neg (by linarith)]; linarith
          · right; rw [abs_of_pos (by linarith)]; linarith
        rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
        cases k with
        | zero => simp
        | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
    choose Ck hCk using hex
    refine ⟨∑ k ∈ Finset.range (m + 1), Ck k, Finset.sum_nonneg fun k _ => (hCk k).1, fun k hk w => ?_⟩
    exact (hCk k).2 w |>.trans (Finset.single_le_sum (fun j _ => (hCk j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  obtain ⟨Mk, hMk_nn, hMk⟩ := hmk_bdd
  -- Apply `contDiffOn_integral_of_dominated` on `S := univ ×ˢ Icc (z₀.2 - 1) (z₀.2 + 1)` with `μ := volume.restrict K`!
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc (z₀.2 - 1) (z₀.2 + 1)
  have hab : z₀.2 - 1 < z₀.2 + 1 := by linarith
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
  let G : (ℝ × ℝ) → (ℝ × ℝ) → E := fun y z => mollKer ε (z - y) • g y
  have hG_cd : ∀ y : ℝ × ℝ, ContDiffOn ℝ m (G y) S := fun y =>
    ((mollKer_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffOn.smul contDiffOn_const
  have hG_bd : ∀ y : ℝ × ℝ, ∀ k ≤ m, ∀ z ∈ S, ‖iteratedFDerivWithin ℝ k (G y) S z‖ ≤ Mk * Mg := fun y k hk z hz => by
    have hsm : ContDiff ℝ ∞ (G y) := (mollKer_contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hsm.contDiffAt.of_le (by simp)) hz]
    -- `iteratedFDeriv ℝ k (fun z => mollKer ε (z - y) • g y) z` has norm `= ‖iteratedFDeriv ℝ k (mollKer ε) (z - y)‖ * ‖g y‖`
    let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g y)
    have hG_comp : G y = L ∘ (fun z => mollKer ε (z - y)) := funext fun z => by simp [G, L]
    have hmk_cd : ContDiffAt ℝ k (fun z' => mollKer ε (z' - y)) z :=
      (mollKer_contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)
    rw [hG_comp, L.iteratedFDeriv_comp_left hmk_cd le_rfl]
    have h1 := L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ k (fun z => mollKer ε (z - y)) z)
    have hL_norm : ‖L‖ ≤ Mg := by
      refine ContinuousLinearMap.opNorm_le_bound _ hMg_nn fun t => ?_
      simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hMg y) (norm_nonneg t)
    have htr : iteratedFDeriv ℝ k (fun z => mollKer ε (z - y)) z = iteratedFDeriv ℝ k (mollKer ε) (z - y) := by
      have hrew : (fun z : ℝ × ℝ => mollKer ε (z - y)) = fun z => mollKer ε (z + (-y)) :=
        funext fun z => by rw [sub_eq_add_neg]
      rw [hrew, iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    rw [htr] at h1 ⊢
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k (mollKer ε) (z - y))‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (mollKer ε) (z - y)‖ := h1
      _ ≤ Mg * Mk := mul_le_mul hL_norm (hMk k hk (z - y)) (norm_nonneg _) hMg_nn
      _ = Mk * Mg := mul_comm _ _
  have hG_meas : ∀ k ≤ m, ∀ z ∈ S, AEStronglyMeasurable (fun y => iteratedFDerivWithin ℝ k (G y) S z) (volume.restrict K) := by
    intro k hk z hz
    -- Continuous in `y`!
    have hcont_y : Continuous (fun y : ℝ × ℝ => iteratedFDerivWithin ℝ k (G y) S z) := by
      have hrew : (fun y : ℝ × ℝ => iteratedFDerivWithin ℝ k (G y) S z) = fun y =>
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g y)).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (mollKer ε) (z - y)) := funext fun y => by
        have hsm : ContDiff ℝ ∞ (G y) := (mollKer_contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (hsm.contDiffAt.of_le (by simp)) hz]
        let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g y)
        have hG_comp : G y = L ∘ (fun z' => mollKer ε (z' - y)) := funext fun z' => by simp [G, L]
        have hmk_cd : ContDiffAt ℝ k (fun z' => mollKer ε (z' - y)) z :=
          (mollKer_contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)
        rw [hG_comp, L.iteratedFDeriv_comp_left hmk_cd le_rfl]
        congr 1
        have hrew' : (fun z' : ℝ × ℝ => mollKer ε (z' - y)) = fun z' => mollKer ε (z' + (-y)) :=
          funext fun z' => by rw [sub_eq_add_neg]
        rw [hrew', iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
      rw [hrew]
      have hc1 : Continuous (fun y : ℝ × ℝ => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g y)) := by
        have hlip : LipschitzWith 1 (fun v : E => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v) := by
          refine LipschitzWith.of_dist_le_mul fun v w => ?_
          rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_
          change ‖t • v - t • w‖ ≤ ‖v - w‖ * ‖t‖
          rw [← smul_sub, norm_smul, mul_comm]
        exact hlip.continuous.comp hg
      have hc2 : Continuous (fun y : ℝ × ℝ => iteratedFDeriv ℝ k (mollKer ε) (z - y)) :=
        ((mollKer_contDiff (ε := ε)).continuous_iteratedFDeriv (by simp)).comp (continuous_const.sub continuous_id)
      exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => ℝ × ℝ) ℝ E).continuous₂.comp₂ hc1 hc2
    exact hcont_y.aestronglyMeasurable
  have hB_int : Integrable (fun _ : ℝ × ℝ => Mk * Mg) (volume.restrict K) :=
    integrableOn_const hK_comp.measure_lt_top.ne
  obtain ⟨hcd_int, _⟩ := contDiffOn_integral_of_dominated hab m G (fun _ => Mk * Mg)
    (Eventually.of_forall hG_cd) hG_meas (fun k hk => Eventually.of_forall fun y => hG_bd y k hk) hB_int
  -- On the open ball `Metric.ball z₀ 1`, `mollify ε g z = ∫ y in K, G y z` and `ball z₀ 1 ⊆ S`!
  have hball_sub : Metric.ball z₀ 1 ⊆ S := fun z hz => by
    have h2 : |z.2 - z₀.2| < 1 := lt_of_le_of_lt (norm_snd_le (z - z₀)) (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
    have h2' := abs_lt.mp h2
    exact ⟨trivial, by linarith, by linarith⟩
  have hcd_at : ContDiffAt ℝ m (fun z => ∫ y in K, G y z) z₀ :=
    (hcd_int z₀ (hball_sub (Metric.mem_ball_self zero_lt_one))).contDiffAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)) hball_sub)
  refine hcd_at.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
  exact hball_eq z (hball_sub hz) (by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz.le)

lemma mollify_tendsto_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ × ℝ → E} (hg : Continuous g) (hper : Periodic2 g) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ z : ℝ × ℝ, ‖mollify ε g z - g z‖ ≤ δ := by
  -- `g` is continuous and `Periodic2`, hence uniformly continuous on `ℝ × ℝ`!
  have huc : UniformContinuous g := by
    -- Uniformly continuous on compact `[-2π, 2π]²`, extend by `Periodic2`!
    rw [Metric.uniformContinuous_iff]
    intro δ hδ
    have hK : IsCompact (Icc (-(2 * π)) (2 * π) ×ˢ Icc (-(2 * π)) (2 * π)) := isCompact_Icc.prod isCompact_Icc
    have hucK := hK.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hucK
    obtain ⟨η, hη_pos, hη⟩ := hucK δ hδ
    refine ⟨min η π, lt_min hη_pos pi_pos, fun p q hpq => ?_⟩
    -- Shift `p` into `[-π, π]²` by `2π k`; then `q` lands in `[-2π, 2π]²`!
    set kx : ℤ := ⌊(p.1 + π) / (2 * π)⌋
    set ky : ℤ := ⌊(p.2 + π) / (2 * π)⌋
    set p' : ℝ × ℝ := (p.1 - (kx : ℝ) * (2 * π), p.2 - (ky : ℝ) * (2 * π))
    set q' : ℝ × ℝ := (q.1 - (kx : ℝ) * (2 * π), q.2 - (ky : ℝ) * (2 * π))
    have hp'_cell : p' ∈ Icc (-π) π ×ˢ Icc (-π) π := by
      have h1 : ∀ t : ℝ, t - (⌊(t + π) / (2 * π)⌋ : ℝ) * (2 * π) ∈ Icc (-π) π := fun t => by
        have hf1 := Int.floor_le ((t + π) / (2 * π))
        have hf2 := Int.lt_floor_add_one ((t + π) / (2 * π))
        have h1' := (le_div_iff₀ Real.two_pi_pos).mp hf1
        have h2' := (div_lt_iff₀ Real.two_pi_pos).mp hf2
        exact ⟨by linarith, by linarith⟩
      exact ⟨h1 p.1, h1 p.2⟩
    have hdist_eq : dist p' q' = dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1; ext <;> simp [p', q']
    have hp'_K : p' ∈ Icc (-(2 * π)) (2 * π) ×ˢ Icc (-(2 * π)) (2 * π) :=
      ⟨⟨by linarith [hp'_cell.1.1, pi_pos], by linarith [hp'_cell.1.2, pi_pos]⟩,
       ⟨by linarith [hp'_cell.2.1, pi_pos], by linarith [hp'_cell.2.2, pi_pos]⟩⟩
    have hq'_K : q' ∈ Icc (-(2 * π)) (2 * π) ×ˢ Icc (-(2 * π)) (2 * π) := by
      have hd_pi : ‖q' - p'‖ < π := by
        rw [← dist_eq_norm, dist_comm, hdist_eq]
        exact lt_of_lt_of_le hpq (min_le_right _ _)
      have h1 : |q'.1 - p'.1| < π := lt_of_le_of_lt (norm_fst_le (q' - p')) hd_pi
      have h2 : |q'.2 - p'.2| < π := lt_of_le_of_lt (norm_snd_le (q' - p')) hd_pi
      have h1' := abs_lt.mp h1; have h2' := abs_lt.mp h2
      exact ⟨⟨by linarith [hp'_cell.1.1], by linarith [hp'_cell.1.2]⟩,
             ⟨by linarith [hp'_cell.2.1], by linarith [hp'_cell.2.2]⟩⟩
    have hshift : ∀ (m n : ℤ) (w : ℝ × ℝ), g (w.1 - (m : ℝ) * (2 * π), w.2 - (n : ℝ) * (2 * π)) = g w := by
      intro m n w
      have hper1 : Function.Periodic (fun x => g (x, w.2 - (n : ℝ) * (2 * π))) (2 * π) := fun x => (hper x _).1
      have hper2 : Function.Periodic (fun y => g (w.1, y)) (2 * π) := fun y => (hper w.1 y).2
      have h1 := hper1.int_mul (-m) w.1
      have h2 := hper2.int_mul (-n) w.2
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
      exact h1.trans h2
    rw [← hshift kx ky p, ← hshift kx ky q]
    exact hη p' hp'_K q' hq'_K (by rw [hdist_eq]; exact lt_of_lt_of_le hpq (min_le_left _ _))
  intro δ hδ
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ hδ
  refine ⟨η / 2, by positivity, fun ε hε hε_le z => ?_⟩
  have h1 : g z = ∫ w : ℝ × ℝ, mollKer ε w • g z := by
    have hsm := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (g z)).integral_comp_comm
      (mollKer_integrable hε)
    simpa [integral_mollKer hε] using hsm.symm
  have hint1 : Integrable (fun w : ℝ × ℝ => mollKer ε w • g (z - w)) volume := by
    obtain ⟨Mg, hMg_nn, hMg⟩ := periodic2_continuous_bdd hg hper
    refine ((mollKer_integrable hε).const_mul Mg).mono'
      (mollKer_contDiff.continuous.smul (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMg _) (mollKer_nonneg hε w)
  have hint2 : Integrable (fun w : ℝ × ℝ => mollKer ε w • g z) volume :=
    (mollKer_integrable hε).smul_const (g z)
  rw [mollify, h1, ← MeasureTheory.integral_sub hint1 hint2]
  calc ‖∫ w : ℝ × ℝ, (mollKer ε w • g (z - w) - mollKer ε w • g z)‖
      ≤ ∫ w : ℝ × ℝ, ‖mollKer ε w • g (z - w) - mollKer ε w • g z‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ × ℝ, mollKer ε w * δ := by
        refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((mollKer_integrable hε).mul_const δ) (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w)]
        by_cases hw : |w.1| < ε ∧ |w.2| < ε
        · have hdist : dist (z - w) z < η := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            change max ‖w.1‖ ‖w.2‖ < η
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_lt (by linarith) (by linarith)
          have hbd := hη hdist
          rw [dist_eq_norm] at hbd
          exact mul_le_mul_of_nonneg_left hbd.le (mollKer_nonneg hε w)
        · push Not at hw
          have h0 : mollKer ε w = 0 := by
            by_cases h1 : ε ≤ |w.1|
            · exact mollKer_eq_zero_of_ge hε (Or.inl h1)
            · push Not at h1; exact mollKer_eq_zero_of_ge hε (Or.inr (hw h1))
          simp [h0]
    _ = δ := by rw [MeasureTheory.integral_mul_const, integral_mollKer hε, one_mul]

lemma fourierCoeff_mollify {ε : ℝ} (hε : 0 < ε) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hper : Periodic2 g) (k : ℤ × ℤ) :
    fourierCoeff (fun z => ((mollify ε g z : ℝ) : ℂ)) k =
      (∫ w : ℝ × ℝ, (mollKer ε w : ℂ) * Complex.exp (-Complex.I * (k.1 * w.1 + k.2 * w.2))) *
        fourierCoeff (fun z => (g z : ℂ)) k := by
  -- Use Fubini on `[0, 2π]² × ℝ²` + `Periodic2 g`!
  set μ2 : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨Mg, hMg_nn, hMg⟩ := periodic2_continuous_bdd hg hper
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun ⟨z, w⟩ =>
    Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) * ((mollKer ε w : ℂ) * (g (z - w) : ℂ))
  have hcont_exp : Continuous (fun z : ℝ × ℝ => Complex.exp (-Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
       (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))
  have hF_meas : AEStronglyMeasurable F (μ2.prod volume) := by
    have hcont : Continuous F := by
      unfold F
      exact (hcont_exp.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (mollKer_contDiff.continuous.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp (hg.comp (continuous_fst.sub continuous_snd))))
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable F (μ2.prod volume) := by
    have hμ2_fin : IsFiniteMeasure μ2 := by
      refine ⟨?_⟩
      show ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) univ < ⊤
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hdom1 : Integrable (fun _ : ℝ × ℝ => Mg) μ2 := integrable_const Mg
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Mg * mollKer ε p.2) (μ2.prod volume) :=
      hdom1.mul_prod (mollKer_integrable hε)
    refine hdom.mono' hF_meas (Eventually.of_forall fun p => ?_)
    simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mollKer_nonneg hε p.2)]
    have hexp1 : ‖Complex.exp (-Complex.I * ((k.1 : ℂ) * p.1.1 + (k.2 : ℂ) * p.1.2))‖ = 1 := by
      have : -Complex.I * ((k.1 : ℂ) * p.1.1 + (k.2 : ℂ) * p.1.2) =
          ↑(-((k.1 : ℝ) * p.1.1 + (k.2 : ℝ) * p.1.2)) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul, mul_comm (mollKer ε p.2)]
    exact mul_le_mul_of_nonneg_right (hMg _) (mollKer_nonneg hε p.2)
  have hfc_eq : ∀ h : ℝ × ℝ → ℂ, Continuous h →
      fourierCoeff h k = ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z : ℝ × ℝ, Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) * h z ∂μ2 := by
    intro h hh
    unfold fourierCoeff
    congr 1
    simp_rw [intervalIntegral.integral_of_le h02pi]
    have hint : Integrable (fun z : ℝ × ℝ => Complex.exp (-Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2)) * h z) μ2 := by
      have hcont : Continuous (fun z : ℝ × ℝ => Complex.exp (-Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2)) * h z) :=
        hcont_exp.mul hh
      have hsub : Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) (2 * π) ⊆ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
        Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
      have hi := (hcont.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
      change Integrable _ ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π))))
      rwa [Measure.prod_restrict]
    exact (MeasureTheory.integral_prod _ hint).symm
  have hmoll_cont : Continuous (fun z => ((mollify ε g z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (mollify_contDiff hε hg hper).continuous
  rw [hfc_eq _ hmoll_cont, hfc_eq (fun z => (g z : ℂ)) (Complex.continuous_ofReal.comp hg)]
  have hL : ∫ z : ℝ × ℝ, Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) * ((mollify ε g z : ℝ) : ℂ) ∂μ2 =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F p ∂(μ2.prod volume) := by
    rw [MeasureTheory.integral_prod F hF_int]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [F, mollify]
    have hint_m : Integrable (fun w : ℝ × ℝ => mollKer ε w • g (z - w)) volume := by
      refine ((mollKer_integrable hε).const_mul Mg).mono'
        (mollKer_contDiff.continuous.smul (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMg _) (mollKer_nonneg hε w)
    have hof := Complex.ofRealCLM.integral_comp_comm hint_m
    simp only [Complex.ofRealCLM_apply] at hof
    rw [← hof, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [smul_eq_mul]
  rw [hL, MeasureTheory.integral_prod_symm F hF_int]
  -- For each `w`, shift `z ↦ z + w` inside `∫ z ∂μ2` using `Periodic2`!
  have hinner : ∀ w : ℝ × ℝ, ∫ z : ℝ × ℝ, F (z, w) ∂μ2 =
      ((mollKer ε w : ℂ) * Complex.exp (-Complex.I * (k.1 * w.1 + k.2 * w.2))) *
        ∫ z : ℝ × ℝ, Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) * (g z : ℂ) ∂μ2 := fun w => by
    have heq : ∀ z : ℝ × ℝ, F (z, w) = ((mollKer ε w : ℂ) * Complex.exp (-Complex.I * (k.1 * w.1 + k.2 * w.2))) *
        (Complex.exp (-Complex.I * (k.1 * (z.1 - w.1) + k.2 * (z.2 - w.2))) * (g (z - w) : ℂ)) := fun z => by
      simp only [F]
      have hexp : Complex.exp (-Complex.I * ((k.1 : ℂ) * z.1 + (k.2 : ℂ) * z.2)) =
          Complex.exp (-Complex.I * ((k.1 : ℂ) * w.1 + (k.2 : ℂ) * w.2)) *
            Complex.exp (-Complex.I * ((k.1 : ℂ) * (z.1 - w.1) + (k.2 : ℂ) * (z.2 - w.2))) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [heq]
    rw [MeasureTheory.integral_const_mul]
    refine congrArg (((mollKer ε w : ℂ) * Complex.exp (-Complex.I * (k.1 * w.1 + k.2 * w.2))) * ·) ?_
    -- Shift `(z.1, z.2) ↦ (z.1 - w.1, z.2 - w.2)` by `Periodic2`!
    let ψ : ℝ × ℝ → ℂ := fun z => Complex.exp (-Complex.I * (k.1 * z.1 + k.2 * z.2)) * (g z : ℂ)
    have hψ_cont : Continuous ψ := hcont_exp.mul (Complex.continuous_ofReal.comp hg)
    have hψ_per : Periodic2 ψ := fun x y => by
      constructor
      · simp only [ψ, (hper x y).1]
        refine congrArg (· * (g (x, y) : ℂ)) ?_
        have : -Complex.I * ((k.1 : ℂ) * ↑(x + 2 * π) + (k.2 : ℂ) * ↑y) =
            -Complex.I * ((k.1 : ℂ) * ↑x + (k.2 : ℂ) * ↑y) + ((-k.1 : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp only [ψ, (hper x y).2]
        refine congrArg (· * (g (x, y) : ℂ)) ?_
        have : -Complex.I * ((k.1 : ℂ) * ↑x + (k.2 : ℂ) * ↑(y + 2 * π)) =
            -Complex.I * ((k.1 : ℂ) * ↑x + (k.2 : ℂ) * ↑y) + ((-k.2 : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hψ_int : ∀ c : ℝ × ℝ, Integrable (fun z => ψ (z - c)) μ2 := fun c => by
      have hc := hψ_cont.comp (continuous_id.sub (continuous_const (y := c)))
      have hsub : Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) (2 * π) ⊆ Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) :=
        Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
      have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
      change Integrable _ ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π))))
      rwa [Measure.prod_restrict]
    have hsub_ψ : ∀ z : ℝ × ℝ, Complex.exp (-Complex.I * (k.1 * (z.1 - w.1) + k.2 * (z.2 - w.2))) * (g (z - w) : ℂ) =
        ψ (z - w) := fun z => by
      simp only [ψ, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub]
    simp_rw [hsub_ψ]
    rw [MeasureTheory.integral_prod _ (hψ_int w),
      MeasureTheory.integral_prod _ (by simpa only [sub_zero] using hψ_int 0)]
    simp_rw [← intervalIntegral.integral_of_le h02pi]
    have hsub_eq : ∀ x y : ℝ, (x, y) - w = (x - w.1, y - w.2) := fun _ _ => Prod.ext rfl rfl
    simp_rw [hsub_eq]
    have hstep1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * π), ψ (x - w.1, y - w.2) = ∫ y in (0 : ℝ)..(2 * π), ψ (x - w.1, y) := fun x => by
      have hch := intervalIntegral.integral_comp_sub_right (fun y => ψ (x - w.1, y)) w.2 (a := (0 : ℝ)) (b := 2 * π)
      rw [hch]
      have hper_y : Function.Periodic (fun y => ψ (x - w.1, y)) (2 * π) := fun y => (hψ_per (x - w.1) y).2
      have hsh := hper_y.intervalIntegral_add_eq (0 - w.2) 0
      simpa only [sub_add_eq_add_sub, zero_add] using hsh
    simp_rw [hstep1]
    have hchx := intervalIntegral.integral_comp_sub_right (fun x => ∫ y in (0 : ℝ)..(2 * π), ψ (x, y)) w.1 (a := (0 : ℝ)) (b := 2 * π)
    rw [hchx]
    have hper_x : Function.Periodic (fun x => ∫ y in (0 : ℝ)..(2 * π), ψ (x, y)) (2 * π) := fun x =>
      intervalIntegral.integral_congr fun y _ => (hψ_per x y).1
    have hshx := hper_x.intervalIntegral_add_eq (0 - w.1) 0
    simpa only [sub_add_eq_add_sub, zero_add] using hshx
  simp_rw [hinner]
  rw [MeasureTheory.integral_mul_const, mul_left_comm]

lemma isSQGVelocity_mollify {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hper : Periodic2 f) (hu : IsSQGVelocity f u) :
    IsSQGVelocity (mollify ε f) (mollify ε u) := by
  obtain ⟨huc, hup, hu10, hu20, huk⟩ := hu
  have hm1 : (fun z => ((mollify ε u z).1 : ℂ)) = fun z => ((mollify ε (fun w => (u w).1) z : ℝ) : ℂ) := by
    funext z; congr 1
    unfold mollify
    have hint : Integrable (fun w : ℝ × ℝ => mollKer ε w • u (z - w)) volume := by
      obtain ⟨Mu, _, hMu⟩ := periodic2_continuous_bdd huc hup
      refine ((mollKer_integrable hε).const_mul Mu).mono'
        (mollKer_contDiff.continuous.smul (huc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMu _) (mollKer_nonneg hε w)
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint
    simpa only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] using h1.symm
  have hm2 : (fun z => ((mollify ε u z).2 : ℂ)) = fun z => ((mollify ε (fun w => (u w).2) z : ℝ) : ℂ) := by
    funext z; congr 1
    unfold mollify
    have hint : Integrable (fun w : ℝ × ℝ => mollKer ε w • u (z - w)) volume := by
      obtain ⟨Mu, _, hMu⟩ := periodic2_continuous_bdd huc hup
      refine ((mollKer_integrable hε).const_mul Mu).mono'
        (mollKer_contDiff.continuous.smul (huc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMu _) (mollKer_nonneg hε w)
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] using h1.symm
  refine ⟨(mollify_contDiff hε huc hup).continuous, mollify_periodic2 hup, ?_, ?_, fun k hk => ?_⟩
  · rw [hm1, fourierCoeff_mollify hε (g := fun w => (u w).1) (continuous_fst.comp huc) (hup.comp Prod.fst), hu10, mul_zero]
  · rw [hm2, fourierCoeff_mollify hε (g := fun w => (u w).2) (continuous_snd.comp huc) (hup.comp Prod.snd), hu20, mul_zero]
  · rw [hm1, hm2,
      fourierCoeff_mollify hε (g := fun w => (u w).1) (continuous_fst.comp huc) (hup.comp Prod.fst),
      fourierCoeff_mollify hε (g := fun w => (u w).2) (continuous_snd.comp huc) (hup.comp Prod.snd),
      fourierCoeff_mollify hε hf hper, (huk k hk).1, (huk k hk).2]
    exact ⟨by ring, by ring⟩

/-- `HasFDerivAt` for `nearPotential ϱ d f` under `ContDiff ℝ 1 f` + `Periodic2 f`. -/
lemma hasFDerivAt_nearPotential_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Periodic2 f) (z : ℝ × ℝ) :
    HasFDerivAt (nearPotential ϱ d f)
      (∫ y in cell, Gcut ϱ d y • fderiv ℝ f (z - y)) z := by
  have heq : nearPotential ϱ d f = fun w => ∫ y in cell, Gcut ϱ d y * f (w - y) :=
    funext (nearPotential_eq_cell ϱ hd hd' f)
  rw [heq]
  obtain ⟨M0, _, hfbdd⟩ := periodic2_continuous_bdd hf.continuous hper
  obtain ⟨M1, _, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv one_ne_zero)
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun w y => Gcut ϱ d y * f (w - y)) (F' := fun w y => Gcut ϱ d y • fderiv ℝ f (w - y))
    (s := univ) (bound := fun y => M1 * ‖Gcut ϱ d y‖) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun w => ?_
    exact hGint.aestronglyMeasurable.mul
      (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Integrable.mono' (hGint.norm.const_mul M0) ?_ ?_
    · exact hGint.aestronglyMeasurable.mul
        (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfbdd _) (norm_nonneg _)
  · exact hGint.aestronglyMeasurable.smul
      ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y w _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)
  · exact hGint.norm.const_mul M1
  · refine Eventually.of_forall fun y w _ => ?_
    have h1 : HasFDerivAt f (fderiv ℝ f (w - y)) (w - y) :=
      (hf.differentiable one_ne_zero _).hasFDerivAt
    have h2 : HasFDerivAt (fun x => x - y) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) w :=
      (hasFDerivAt_id w).sub_const y
    simpa using (h1.comp w h2).const_mul (Gcut ϱ d y)

lemma Kd_c1_continuous_and_mollify (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Periodic2 f) :
    Continuous (Kd ϱ d f) ∧ Periodic2 (Kd ϱ d f) ∧
    ∀ ε > 0, ∀ z : ℝ × ℝ, Kd ϱ d (mollify ε f) z = mollify ε (Kd ϱ d f) z := by
  obtain ⟨M1, hM1_nn, hf'bdd⟩ := periodic2_continuous_bdd (hf.continuous_fderiv one_ne_zero)
    (periodic2_fderiv hper)
  have hGint := integrableOn_Gcut_cell ϱ (d := d)
  have hKd_eq : ∀ z : ℝ × ℝ, Kd ϱ d f z =
      (-(∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (0, 1)),
        ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0)) := fun z => by
    unfold Kd
    have hfd := (hasFDerivAt_nearPotential_c1 ϱ hd hd' hf hper z).fderiv
    have hint : IntegrableOn (fun y => Gcut ϱ d y • fderiv ℝ f (z - y)) cell :=
      (hGint.norm.const_mul M1).mono'
        (hGint.aestronglyMeasurable.smul
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _))
    have happ : ∀ v : ℝ × ℝ, fderiv ℝ (nearPotential ϱ d f) z v =
        ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) v := fun v => by
      rw [hfd]
      have h1 := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint
      simpa only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] using h1.symm
    ext <;> simp [happ]
  have hcont : Continuous (Kd ϱ d f) := by
    have hcomp : ∀ v : ℝ × ℝ, Continuous (fun z : ℝ × ℝ => ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) v) := fun v => by
      refine continuous_of_dominated
        (bound := fun y => (M1 * ‖v‖) * ‖Gcut ϱ d y‖) ?_ ?_ (hGint.norm.const_mul _) ?_
      · intro z
        exact hGint.aestronglyMeasurable.mul
          (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (hf.continuous_fderiv one_ne_zero)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro z
        refine Eventually.of_forall fun y => ?_
        rw [norm_mul, mul_comm]
        calc ‖fderiv ℝ f (z - y) v‖ * ‖Gcut ϱ d y‖
            ≤ (‖fderiv ℝ f (z - y)‖ * ‖v‖) * ‖Gcut ϱ d y‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ f (z - y)).le_opNorm v) (norm_nonneg _)
          _ ≤ (M1 * ‖v‖) * ‖Gcut ϱ d y‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)) (norm_nonneg _)
      · refine Eventually.of_forall fun y => ?_
        exact continuous_const.mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hf.continuous_fderiv one_ne_zero)).comp (continuous_id.sub continuous_const))
    have heq : Kd ϱ d f = fun z => (-(∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (0, 1)),
        ∫ y in cell, Gcut ϱ d y * fderiv ℝ f (z - y) (1, 0)) := funext hKd_eq
    rw [heq]
    exact (hcomp (0, 1)).neg.prodMk (hcomp (1, 0))
  have hper_Kd : Periodic2 (Kd ϱ d f) := fun x y => by
    have hfp := periodic2_fderiv hper
    constructor
    · rw [hKd_eq, hKd_eq]
      have h1 : ∀ v : ℝ × ℝ, ∀ w : ℝ × ℝ, fderiv ℝ f ((x + 2 * π, y) - w) v = fderiv ℝ f ((x, y) - w) v := fun v w => by
        rw [show (x + 2 * π, y) - w = ((x - w.1) + 2 * π, y - w.2) from Prod.ext (by simp only [Prod.fst_sub]; ring) rfl, (hfp _ _).1]; rfl
      ext <;> simp [h1]
    · rw [hKd_eq, hKd_eq]
      have h1 : ∀ v : ℝ × ℝ, ∀ w : ℝ × ℝ, fderiv ℝ f ((x, y + 2 * π) - w) v = fderiv ℝ f ((x, y) - w) v := fun v w => by
        rw [show (x, y + 2 * π) - w = (x - w.1, (y - w.2) + 2 * π) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring), (hfp _ _).2]; rfl
      ext <;> simp [h1]
  refine ⟨hcont, hper_Kd, fun ε hε z => ?_⟩
  -- `nearPotential ϱ d (mollify ε f) = mollify ε (nearPotential ϱ d f)` by Fubini, then differentiate!
  obtain ⟨M0, _, hfbdd⟩ := periodic2_continuous_bdd hf.continuous hper
  have hpot_moll : ∀ x : ℝ × ℝ, nearPotential ϱ d (mollify ε f) x = mollify ε (nearPotential ϱ d f) x := fun x => by
    rw [nearPotential_eq_cell ϱ hd hd']
    simp_rw [mollify, nearPotential_eq_cell ϱ hd hd']
    let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ⟨y, w⟩ => Gcut ϱ d y * (mollKer ε w * f (x - y - w))
    have hF_meas : AEStronglyMeasurable F ((volume.restrict cell).prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Gcut ϱ d p.1) ((volume.restrict cell).prod volume) :=
        hGint.aestronglyMeasurable.comp_fst
      have hm2 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => mollKer ε p.2 * f (x - p.1 - p.2))
          ((volume.restrict cell).prod volume) :=
        ((mollKer_contDiff.continuous.comp continuous_snd).mul
          (hf.continuous.comp ((continuous_const.sub continuous_fst).sub continuous_snd))).aestronglyMeasurable
      exact hm1.mul hm2
    have hF_int : Integrable F ((volume.restrict cell).prod volume) := by
      have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (M0 * ‖Gcut ϱ d p.1‖) * mollKer ε p.2)
          ((volume.restrict cell).prod volume) :=
        (hGint.norm.const_mul M0).mul_prod (mollKer_integrable hε)
      refine hdom.mono' hF_meas (Eventually.of_forall fun p => ?_)
      simp only [F, norm_mul, Real.norm_of_nonneg (mollKer_nonneg hε p.2)]
      calc ‖Gcut ϱ d p.1‖ * (mollKer ε p.2 * ‖f (x - p.1 - p.2)‖)
          ≤ ‖Gcut ϱ d p.1‖ * (mollKer ε p.2 * M0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfbdd _) (mollKer_nonneg hε p.2)) (norm_nonneg _)
        _ = M0 * ‖Gcut ϱ d p.1‖ * mollKer ε p.2 := by ring
    have hL : ∫ y in cell, Gcut ϱ d y * ∫ w : ℝ × ℝ, mollKer ε w • f (x - y - w) =
        ∫ p : (ℝ × ℝ) × (ℝ × ℝ), F p ∂((volume.restrict cell).prod volume) := by
      rw [MeasureTheory.integral_prod F hF_int]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F, smul_eq_mul, MeasureTheory.integral_const_mul]
    rw [hL, MeasureTheory.integral_prod_symm F hF_int]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [F]
    rw [smul_eq_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [show x - y - w = x - w - y by abel]; ring
  have hpot_fd : HasFDerivAt (mollify ε (nearPotential ϱ d f))
      (∫ w : ℝ × ℝ, mollKer ε w • fderiv ℝ (nearPotential ϱ d f) (z - w)) z := by
    have hpot_c1 : ∀ x, HasFDerivAt (nearPotential ϱ d f) (fderiv ℝ (nearPotential ϱ d f) x) x := fun x =>
      (hasFDerivAt_nearPotential_c1 ϱ hd hd' hf hper x).fderiv ▸ hasFDerivAt_nearPotential_c1 ϱ hd hd' hf hper x
    have hpot_cont : Continuous (nearPotential ϱ d f) := by
      refine continuous_iff_continuousAt.mpr fun x => (hpot_c1 x).continuousAt
    have hpot_per : Periodic2 (nearPotential ϱ d f) := fun x y => by
      constructor
      · rw [nearPotential_eq_cell ϱ hd hd', nearPotential_eq_cell ϱ hd hd']
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [show (x + 2 * π, y) - w = ((x - w.1) + 2 * π, y - w.2) from Prod.ext (by simp only [Prod.fst_sub]; ring) rfl, (hper _ _).1]; rfl
      · rw [nearPotential_eq_cell ϱ hd hd', nearPotential_eq_cell ϱ hd hd']
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [show (x, y + 2 * π) - w = (x - w.1, (y - w.2) + 2 * π) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring), (hper _ _).2]; rfl
    obtain ⟨Mp0, _, hMp0⟩ := periodic2_continuous_bdd hpot_cont hpot_per
    have hfd_cont : Continuous (fderiv ℝ (nearPotential ϱ d f)) := by
      have hrew : fderiv ℝ (nearPotential ϱ d f) = fun x => ∫ y in cell, Gcut ϱ d y • fderiv ℝ f (x - y) :=
        funext fun x => (hasFDerivAt_nearPotential_c1 ϱ hd hd' hf hper x).fderiv
      rw [hrew]
      refine continuous_of_dominated (bound := fun y => M1 * ‖Gcut ϱ d y‖) ?_ ?_ (hGint.norm.const_mul M1) ?_
      · intro x; exact hGint.aestronglyMeasurable.smul
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)
      · refine Eventually.of_forall fun y => ?_
        exact (continuous_const : Continuous fun _ : ℝ × ℝ => Gcut ϱ d y).smul
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const))
    obtain ⟨Mp1, _, hMp1⟩ := periodic2_continuous_bdd hfd_cont (periodic2_fderiv hpot_per)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun x w => mollKer ε w * nearPotential ϱ d f (x - w))
      (F' := fun x w => mollKer ε w • fderiv ℝ (nearPotential ϱ d f) (x - w))
      (s := univ) (bound := fun w => Mp1 * mollKer ε w) univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x =>
        (mollKer_contDiff.continuous.mul (hpot_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine ((mollKer_integrable hε).const_mul Mp0).mono'
        (mollKer_contDiff.continuous.mul (hpot_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMp0 _) (mollKer_nonneg hε w)
    · exact (mollKer_contDiff.continuous.smul (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun w x _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
      exact mul_le_mul_of_nonneg_right (hMp1 _) (mollKer_nonneg hε w)
    · exact (mollKer_integrable hε).const_mul Mp1
    · refine Eventually.of_forall fun w x _ => ?_
      have h1 := hpot_c1 (x - w)
      have h2 : HasFDerivAt (fun t : ℝ × ℝ => t - w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
        (hasFDerivAt_id x).sub_const w
      simpa using (h1.comp x h2).const_mul (mollKer ε w)
  have hfd_eq : fderiv ℝ (nearPotential ϱ d (mollify ε f)) z =
      ∫ w : ℝ × ℝ, mollKer ε w • fderiv ℝ (nearPotential ϱ d f) (z - w) := by
    rw [show nearPotential ϱ d (mollify ε f) = mollify ε (nearPotential ϱ d f) from funext hpot_moll]
    exact hpot_fd.fderiv
  have hint_fd : Integrable (fun w : ℝ × ℝ => mollKer ε w • fderiv ℝ (nearPotential ϱ d f) (z - w)) volume := by
    have hpot_per : Periodic2 (nearPotential ϱ d f) := fun x y => by
      constructor
      · rw [nearPotential_eq_cell ϱ hd hd', nearPotential_eq_cell ϱ hd hd']
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [show (x + 2 * π, y) - w = ((x - w.1) + 2 * π, y - w.2) from Prod.ext (by simp only [Prod.fst_sub]; ring) rfl, (hper _ _).1]; rfl
      · rw [nearPotential_eq_cell ϱ hd hd', nearPotential_eq_cell ϱ hd hd']
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [show (x, y + 2 * π) - w = (x - w.1, (y - w.2) + 2 * π) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring), (hper _ _).2]; rfl
    have hfd_cont : Continuous (fderiv ℝ (nearPotential ϱ d f)) := by
      have hrew : fderiv ℝ (nearPotential ϱ d f) = fun x => ∫ y in cell, Gcut ϱ d y • fderiv ℝ f (x - y) :=
        funext fun x => (hasFDerivAt_nearPotential_c1 ϱ hd hd' hf hper x).fderiv
      rw [hrew]
      refine continuous_of_dominated (bound := fun y => M1 * ‖Gcut ϱ d y‖) ?_ ?_ (hGint.norm.const_mul M1) ?_
      · intro x; exact hGint.aestronglyMeasurable.smul
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro x; refine Eventually.of_forall fun y => ?_
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hf'bdd _) (norm_nonneg _)
      · refine Eventually.of_forall fun y => ?_
        exact (continuous_const : Continuous fun _ : ℝ × ℝ => Gcut ϱ d y).smul
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const))
    obtain ⟨Mp1, _, hMp1⟩ := periodic2_continuous_bdd hfd_cont (periodic2_fderiv hpot_per)
    refine ((mollKer_integrable hε).const_mul Mp1).mono'
      (mollKer_contDiff.continuous.smul (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMp1 _) (mollKer_nonneg hε w)
  have hint_Kd : Integrable (fun w : ℝ × ℝ => mollKer ε w • Kd ϱ d f (z - w)) volume := by
    obtain ⟨MK, _, hMK⟩ := periodic2_continuous_bdd hcont hper_Kd
    refine ((mollKer_integrable hε).const_mul MK).mono'
      (mollKer_contDiff.continuous.smul (hcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKer_nonneg hε w), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMK _) (mollKer_nonneg hε w)
  ext
  · change -(fderiv ℝ (nearPotential ϱ d (mollify ε f)) z (0, 1)) = (mollify ε (Kd ϱ d f) z).1
    rw [hfd_eq]
    unfold mollify
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).integral_comp_comm hint_fd
    have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_Kd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at h1
    simp only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] at h2
    rw [← h1, ← h2, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => by unfold Kd; ring)
  · change fderiv ℝ (nearPotential ϱ d (mollify ε f)) z (1, 0) = (mollify ε (Kd ϱ d f) z).2
    rw [hfd_eq]
    unfold mollify
    have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integral_comp_comm hint_fd
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_Kd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at h1
    simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] at h2
    rw [← h1, ← h2]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => by unfold Kd; rfl)

/-- **`far_repr` for `ContDiff ℝ 1` periodic scalars** (via smooth bump mollification + `far_repr`). -/
theorem far_repr_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 1 f) (hper : Periodic2 f)
    (hu : IsSQGVelocity f u) (z : ℝ × ℝ) :
    u z - Kd ϱ d f z = ∫ y in cell, f (z - y) • farKernel ϱ d y := by
  obtain ⟨hKd_cont, hKd_per, hKd_moll⟩ := Kd_c1_continuous_and_mollify ϱ hd hd' hf hper
  obtain ⟨_, hfk_bd⟩ := farKernel_bound ϱ
  have hfk_cont : ContinuousOn (farKernel ϱ d) cell :=
    (hfk_bd d hd hd').1.continuousOn.mono fun y hy =>
      ⟨⟨by linarith [hy.1.1, pi_pos], by linarith [hy.1.2, pi_pos]⟩,
       ⟨by linarith [hy.2.1, pi_pos], by linarith [hy.2.2, pi_pos]⟩⟩
  obtain ⟨Mfk, hMfk⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hfk_cont
  have hMfk_nn : 0 ≤ max Mfk 0 := le_max_right _ _
  have hcell_vol : volume.real cell = (2 * π) ^ 2 := by
    rw [Measure.real, show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show π - -π = 2 * π by ring, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      ENNReal.toReal_ofReal (by positivity), sq]
  -- Show `‖(u z - Kd ϱ d f z) - ∫ y in cell, f (z - y) • farKernel ϱ d y‖ ≤ δ` for every `δ > 0`!
  refine eq_of_forall_dist_le fun δ hδ => ?_
  rw [dist_eq_norm]
  set η : ℝ := δ / (3 * (max Mfk 0 * (2 * π) ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε1, hε1, h1⟩ := mollify_tendsto_uniform hu.1 hu.2.1 (δ / 3) (by positivity)
  obtain ⟨ε2, hε2, h2⟩ := mollify_tendsto_uniform hKd_cont hKd_per (δ / 3) (by positivity)
  obtain ⟨ε3, hε3, h3⟩ := mollify_tendsto_uniform hf.continuous hper η hη_pos
  set ε : ℝ := min ε1 (min ε2 ε3)
  have hε : 0 < ε := lt_min hε1 (lt_min hε2 hε3)
  have hfar_ε := far_repr ϱ hd hd' (mollify_contDiff hε hf.continuous hper)
    (mollify_periodic2 hper) (isSQGVelocity_mollify hε hf.continuous hper hu) z
  rw [hKd_moll ε hε z] at hfar_ε
  have hdiff_far : ‖(∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) -
      ∫ y in cell, f (z - y) • farKernel ϱ d y‖ ≤ δ / 3 := by
    have hi1 : IntegrableOn (fun y => mollify ε f (z - y) • farKernel ϱ d y) cell :=
      (((mollify_contDiff hε hf.continuous hper).continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul
        hfk_cont).integrableOn_compact Repr.isCompact_cell
    have hi2 : IntegrableOn (fun y => f (z - y) • farKernel ϱ d y) cell :=
      ((hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul
        hfk_cont).integrableOn_compact Repr.isCompact_cell
    rw [← integral_sub hi1 hi2]
    calc ‖∫ y in cell, (mollify ε f (z - y) • farKernel ϱ d y - f (z - y) • farKernel ϱ d y)‖
        ≤ ∫ y in cell, ‖mollify ε f (z - y) • farKernel ϱ d y - f (z - y) • farKernel ϱ d y‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ in cell, η * max Mfk 0 := by
          refine setIntegral_mono_on (hi1.sub hi2).norm
            (integrableOn_const Repr.isCompact_cell.measure_lt_top.ne) Repr.measurableSet_cell fun y hy => ?_
          rw [← sub_smul, norm_smul]
          exact mul_le_mul (h3 ε hε ((min_le_right _ _).trans (min_le_right _ _)) (z - y))
            ((hMfk y hy).trans (le_max_left _ _)) (norm_nonneg _) hη_pos.le
      _ = (2 * π) ^ 2 * (η * max Mfk 0) := by rw [setIntegral_const, smul_eq_mul, hcell_vol]
      _ ≤ δ / 3 := by
          dsimp only [η]
          have hden : 0 < 3 * (max Mfk 0 * (2 * π) ^ 2 + 1) := by positivity
          rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hden]
          nlinarith [sq_nonneg (2 * π), hδ]
  have hsplit : (u z - Kd ϱ d f z) - ∫ y in cell, f (z - y) • farKernel ϱ d y =
      (u z - mollify ε u z) + (mollify ε (Kd ϱ d f) z - Kd ϱ d f z) +
      ((∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) - ∫ y in cell, f (z - y) • farKernel ϱ d y) := by
    rw [← hfar_ε]; abel
  rw [hsplit]
  have h1' : ‖u z - mollify ε u z‖ ≤ δ / 3 := by
    rw [norm_sub_rev]; exact h1 ε hε (min_le_left _ _) z
  have h2' : ‖mollify ε (Kd ϱ d f) z - Kd ϱ d f z‖ ≤ δ / 3 :=
    h2 ε hε ((min_le_right _ _).trans (min_le_left _ _)) z
  calc ‖(u z - mollify ε u z) + (mollify ε (Kd ϱ d f) z - Kd ϱ d f z) +
          ((∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) - ∫ y in cell, f (z - y) • farKernel ϱ d y)‖
      ≤ ‖(u z - mollify ε u z) + (mollify ε (Kd ϱ d f) z - Kd ϱ d f z)‖ +
          ‖(∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) - ∫ y in cell, f (z - y) • farKernel ϱ d y‖ :=
        norm_add_le _ _
    _ ≤ (‖u z - mollify ε u z‖ + ‖mollify ε (Kd ϱ d f) z - Kd ϱ d f z‖) +
          ‖(∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) - ∫ y in cell, f (z - y) • farKernel ϱ d y‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (δ / 3 + δ / 3) + δ / 3 := add_le_add (add_le_add h1' h2') hdiff_far
    _ = δ := by ring

/-- Zero horizontal mean of `graphRHS 1 0 0 u Z` on the square torus (via `mollify ε u`,
`IsSQGVelocity.div_free`, `IsSQGVelocity.odd`, and 1D Leibniz rule). -/
theorem graphRHS_torus_zero_mean {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    {u : ℝ × ℝ → ℝ × ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hodd : OddGraph Z) (hper : PerX 1 Z)
    (hM0_hi : M0 ≤ (π - P.hi) / 2) (hu : IsSQGVelocity (graphScalarT P Z) u)
    {y : ℝ} (hy : y ∈ P.E) :
    ∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) u Z (x, y) = 0 := by
  obtain ⟨hf_c1, hf_per⟩ := graphScalarT_c1 hP hSmall hper hM0_hi
  have hf_even : ∀ z, graphScalarT P Z (-z) = graphScalarT P Z z :=
    graphScalarT_even hP hSmall hodd hM0_hi
  have hZx_cm : CmLe P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hP.lo_pos hP.lo_lt_hi hSmall.bound1
  have hZ_diff_x : ∀ x : ℝ, HasDerivAt (fun t => Z (t, y)) (deriv (fun t => Z (t, y)) x) x := fun x => by
    have hfd := (hSmall.bound1.1.differentiableOn (by simp)) (x, y) ⟨trivial, hy⟩
    have hline : HasDerivWithinAt (fun t : ℝ => (t, y)) (1, 0) univ x :=
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).hasDerivWithinAt
    have hcomp := hfd.hasFDerivWithinAt.comp_hasDerivWithinAt x hline
      (fun t _ => (⟨trivial, hy⟩ : (t, y) ∈ (univ : Set ℝ) ×ˢ P.E))
    rw [hasDerivWithinAt_univ] at hcomp
    exact hcomp.differentiableAt.hasDerivAt
  have hZ_cont_x : Continuous (fun x => Z (x, y)) :=
    hSmall.bound1.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩
  have hZx_cont_x : Continuous (fun x => deriv (fun t => Z (t, y)) x) :=
    hZx_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩
  -- For any `ε > 0`, `∫_0^{2π} graphRHS 1 0 0 (mollify ε u) Z (x, y) = 0`!
  have hzero_ε : ∀ ε > 0, ∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) (mollify ε u) Z (x, y) = 0 := by
    intro ε hε
    set uε := mollify ε u
    have huε_sqg : IsSQGVelocity (mollify ε (graphScalarT P Z)) uε :=
      isSQGVelocity_mollify hε hf_c1.continuous hf_per hu
    have huε_cd : ContDiff ℝ ∞ uε := mollify_contDiff hε hu.1 hu.2.1
    have huε_odd : ∀ z, uε (-z) = -uε z :=
      huε_sqg.odd (mollify_contDiff hε hf_c1.continuous hf_per).continuous
        (mollify_periodic2 hf_per) (mollify_even hf_even)
    have hdiv : ∀ z : ℝ × ℝ, (fderiv ℝ uε z (1, 0)).1 + (fderiv ℝ uε z (0, 1)).2 = 0 :=
      huε_sqg.div_free (huε_cd.of_le (by simp))
    -- Define `g(x) := ∫ Y in (0 : ℝ)..(y + Z (x, y)), (uε (x, Y)).1`
    let g : ℝ → ℝ := fun x => ∫ Y in (0 : ℝ)..(y + Z (x, y)), (uε (x, Y)).1
    have hg_deriv : ∀ x : ℝ, HasDerivAt g
        ((uε (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x -
          (uε (x, y + Z (x, y))).2 + (uε (x, 0)).2) x := fun x => by
      -- Express `g(t) = (y + Z (t, y)) * ∫ θ in (0 : ℝ)..1, (uε (t, θ * (y + Z (t, y)))).1`
      -- or differentiate `F(t, b) := ∫ Y in 0..b, (uε (t, Y)).1` at `(x, y + Z(x, y))`!
      set b₀ : ℝ := y + Z (x, y)
      set R : ℝ := |b₀| + 1
      have hu1_cd : ContDiff ℝ 1 (fun z => (uε z).1) := (contDiff_fst.comp huε_cd).of_le (by simp)
      obtain ⟨Mfd, _, hMfd⟩ := periodic2_continuous_bdd (huε_cd.continuous_fderiv (by simp))
        (periodic2_fderiv (mollify_periodic2 hu.2.1))
      -- `t ↦ ∫ Y in 0..b₀, (uε (t, Y)).1` has derivative `∫ Y in 0..b₀, (fderiv uε (x, Y) (1, 0)).1`
      have hpart1 : HasDerivAt (fun t : ℝ => ∫ Y in (0 : ℝ)..b₀, (uε (t, Y)).1)
          (∫ Y in (0 : ℝ)..b₀, (fderiv ℝ uε (x, Y) (1, 0)).1) x := by
        have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun t Y => (uε (t, Y)).1) (F' := fun t Y => (fderiv ℝ uε (t, Y) (1, 0)).1)
          (bound := fun _ => Mfd) (a := (0 : ℝ)) (b := b₀) (x₀ := x) (s := univ) univ_mem
          (Eventually.of_forall fun t => (continuous_fst.comp (huε_cd.continuous.comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          ((continuous_fst.comp (huε_cd.continuous.comp
            (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((continuous_fst.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp
            ((huε_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
          (Eventually.of_forall fun Y _ t _ => by
            calc ‖(fderiv ℝ uε (t, Y) (1, 0)).1‖ ≤ ‖fderiv ℝ uε (t, Y) (1, 0)‖ := norm_fst_le _
              _ ≤ ‖fderiv ℝ uε (t, Y)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ uε (t, Y)).le_opNorm _
              _ = ‖fderiv ℝ uε (t, Y)‖ := by simp [Prod.norm_def]
              _ ≤ Mfd := hMfd (t, Y))
          (intervalIntegrable_const (μ := volume))
          (Eventually.of_forall fun Y _ t _ => by
            have hfd := (huε_cd.differentiable (by simp) (t, Y)).hasFDerivAt
            have hline : HasDerivAt (fun s : ℝ => (s, Y)) ((1 : ℝ), (0 : ℝ)) t :=
              (hasDerivAt_id t).prodMk (hasDerivAt_const t Y)
            have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (t, Y) hfd
            simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply] using
              hcomp.comp_hasDerivAt t hline)
        exact h1.2
      -- Compute `∫ Y in 0..b₀, (fderiv uε (x, Y) (1, 0)).1 = -(uε (x, b₀)).2 + (uε (x, 0)).2` by `hdiv` + FTC!
      have hdiv_int : ∫ Y in (0 : ℝ)..b₀, (fderiv ℝ uε (x, Y) (1, 0)).1 =
          -((uε (x, b₀)).2 - (uε (x, 0)).2) := by
        have hrew : ∀ Y : ℝ, (fderiv ℝ uε (x, Y) (1, 0)).1 = -(fderiv ℝ uε (x, Y) (0, 1)).2 := fun Y => by
          linarith [hdiv (x, Y)]
        simp_rw [hrew]
        rw [intervalIntegral.integral_neg]
        congr 1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun Y => (uε (x, Y)).2) (fun Y _ => ?_) ?_
        · have hfd := (huε_cd.differentiable (by simp) (x, Y)).hasFDerivAt
          have hline : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) Y :=
            (hasDerivAt_const Y x).prodMk (hasDerivAt_id Y)
          have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (x, Y) hfd
          simpa only [Function.comp_def, ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply] using
            hcomp.comp_hasDerivAt Y hline
        · exact (continuous_snd.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp
            ((huε_cd.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      -- Split `g(t) - g(x) = [∫_0^{b₀} (uε(t, Y).1 - uε(x, Y).1)] + ∫_{b₀}^{b(t)} uε(t, Y).1`!
      have hpart2 : HasDerivAt (fun t : ℝ => ∫ Y in b₀..(y + Z (t, y)), (uε (t, Y)).1)
          ((uε (x, b₀)).1 * deriv (fun t => Z (t, y)) x) x := by
        -- Compare with `(uε (x, b₀)).1 * (Z(t, y) - Z(x, y))`: error is `o(|t - x|)`!
        have hb_der : HasDerivAt (fun t => y + Z (t, y)) (deriv (fun t => Z (t, y)) x) x := by
          simpa only [zero_add] using (hasDerivAt_const x y).fun_add (hZ_diff_x x)
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hslope_b := hasDerivAt_iff_tendsto_slope_zero.mp hb_der
        -- `t⁻¹ • ∫_{b₀}^{b(x+t)} uε(x+t, Y).1 - uε(x, b₀).1 * Z'(x)`
        -- `= uε(x, b₀).1 * (t⁻¹ * (b(x+t) - b₀) - Z'(x)) + t⁻¹ * ∫_{b₀}^{b(x+t)} (uε(x+t, Y).1 - uε(x, b₀).1)`
        have hterm1 : Tendsto (fun t : ℝ => (uε (x, b₀)).1 * (t⁻¹ * ((y + Z (x + t, y)) - b₀))) (𝓝[≠] 0)
            (𝓝 ((uε (x, b₀)).1 * deriv (fun s => Z (s, y)) x)) :=
          (hslope_b.const_mul (uε (x, b₀)).1).congr fun t => by simp [smul_eq_mul, b₀]
        have hterm2 : Tendsto (fun t : ℝ => t⁻¹ * ∫ Y in b₀..(y + Z (x + t, y)), ((uε (x + t, Y)).1 - (uε (x, b₀)).1))
            (𝓝[≠] 0) (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro δ hδ
          have hu1_cont : Continuous (fun z : ℝ × ℝ => (uε z).1) := continuous_fst.comp huε_cd.continuous
          obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hu1_cont.continuousAt (x := (x, b₀)))
            (δ / (|deriv (fun s => Z (s, y)) x| + 2)) (by positivity)
          have hclose_b : ∀ᶠ t in 𝓝[≠] 0, |y + Z (x + t, y) - b₀| < ρ ∧
              |t⁻¹ * ((y + Z (x + t, y)) - b₀)| ≤ |deriv (fun s => Z (s, y)) x| + 1 := by
            have h1 : ∀ᶠ t in 𝓝[≠] 0, |y + Z (x + t, y) - b₀| < ρ := by
              have hcont : ContinuousAt (fun t : ℝ => y + Z (x + t, y)) 0 :=
                continuousAt_const.add ((hZ_cont_x.continuousAt (x := x + 0)).comp (continuousAt_const.add continuousAt_id))
              have hlim : Tendsto (fun t : ℝ => y + Z (x + t, y)) (𝓝[≠] 0) (𝓝 b₀) := by
                have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
                simpa only [add_zero, b₀] using this
              filter_upwards [hlim.eventually (Metric.ball_mem_nhds b₀ hρ_pos)] with t ht
              simpa only [Metric.mem_ball, Real.dist_eq] using ht
            have h2 : ∀ᶠ t in 𝓝[≠] 0, |t⁻¹ * ((y + Z (x + t, y)) - b₀)| ≤ |deriv (fun s => Z (s, y)) x| + 1 := by
              filter_upwards [hslope_b.eventually (Metric.ball_mem_nhds (deriv (fun s => Z (s, y)) x) zero_lt_one)] with t ht
              have ht' : |t⁻¹ * (y + Z (x + t, y) - (y + Z (x, y))) - deriv (fun s => Z (s, y)) x| < 1 := by
                simpa only [Metric.mem_ball, Real.dist_eq, smul_eq_mul] using ht
              have h3 := abs_sub_abs_le_abs_sub (t⁻¹ * (y + Z (x + t, y) - b₀)) (deriv (fun s => Z (s, y)) x)
              dsimp only [b₀] at *; linarith
            exact h1.and h2
          have hclose_t : ∀ᶠ t in 𝓝[≠] 0, |t| < ρ := by
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ_pos)] with t ht
            simpa [Metric.mem_ball, Real.dist_eq] using ht
          filter_upwards [hclose_b, hclose_t, self_mem_nhdsWithin] with t ⟨hbρ, hbd_slope⟩ htρ ht0
          rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
          have hint_bd : |∫ Y in b₀..(y + Z (x + t, y)), ((uε (x + t, Y)).1 - (uε (x, b₀)).1)| ≤
              (δ / (|deriv (fun s => Z (s, y)) x| + 2)) * |y + Z (x + t, y) - b₀| := by
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun Y hY => ?_
            rw [Real.norm_eq_abs]
            have hY_cc : Y ∈ uIcc b₀ (y + Z (x + t, y)) := Set.Ioc_subset_Icc_self hY
            have hY_dist : dist (x + t, Y) (x, b₀) < ρ := by
              rw [dist_eq_norm]
              change max ‖x + t - x‖ ‖Y - b₀‖ < ρ
              rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs]
              refine max_lt htρ ?_
              rcases le_total b₀ (y + Z (x + t, y)) with hle | hle
              · rw [uIcc_of_le hle] at hY_cc
                rw [abs_of_nonneg (by linarith [hY_cc.1])]
                have := abs_of_nonneg (sub_nonneg.mpr hle); linarith [hY_cc.2]
              · rw [uIcc_of_ge hle] at hY_cc
                rw [abs_of_nonpos (by linarith [hY_cc.2])]
                have := abs_of_nonpos (sub_nonpos.mpr hle); linarith [hY_cc.1]
            have hres := hρ hY_dist
            rw [Real.dist_eq] at hres
            exact hres.le
          calc |t|⁻¹ * |∫ Y in b₀..(y + Z (x + t, y)), ((uε (x + t, Y)).1 - (uε (x, b₀)).1)|
              ≤ |t|⁻¹ * ((δ / (|deriv (fun s => Z (s, y)) x| + 2)) * |y + Z (x + t, y) - b₀|) :=
                mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (abs_nonneg _))
            _ = (δ / (|deriv (fun s => Z (s, y)) x| + 2)) * |t⁻¹ * ((y + Z (x + t, y)) - b₀)| := by
                rw [abs_mul, abs_inv]; ring
            _ ≤ (δ / (|deriv (fun s => Z (s, y)) x| + 2)) * (|deriv (fun s => Z (s, y)) x| + 1) :=
                mul_le_mul_of_nonneg_left hbd_slope (by positivity)
            _ < δ := by
                have hpos : 0 < |deriv (fun s => Z (s, y)) x| + 2 := by positivity
                rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
                nlinarith [abs_nonneg (deriv (fun s => Z (s, y)) x)]
        have hsum := hterm1.add hterm2
        rw [add_zero] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht0
        simp only [smul_eq_mul, b₀, intervalIntegral.integral_same, sub_zero]
        have hi1 : IntervalIntegrable (fun Y => (uε (x + t, Y)).1) volume (y + Z (x, y)) (y + Z (x + t, y)) :=
          (continuous_fst.comp (huε_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have htot := hpart1.fun_add hpart2
      have hfun_eq : (fun t : ℝ => (∫ Y in (0 : ℝ)..b₀, (uε (t, Y)).1) +
            ∫ Y in b₀..(y + Z (t, y)), (uε (t, Y)).1) = g := funext fun t =>
        intervalIntegral.integral_add_adjacent_intervals
          ((continuous_fst.comp (huε_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
          ((continuous_fst.comp (huε_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      rw [hfun_eq, hdiv_int] at htot
      refine htot.congr_deriv ?_; ring
    -- Integrate `hg_deriv` on `[0, 2π]`!
    have hcont_rhs : Continuous (fun x => (uε (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x -
        (uε (x, y + Z (x, y))).2 + (uε (x, 0)).2) := by
      have hc1 : Continuous (fun x => uε (x, y + Z (x, y))) :=
        huε_cd.continuous.comp (continuous_id.prodMk (continuous_const.add hZ_cont_x))
      exact (((continuous_fst.comp hc1).mul hZx_cont_x).sub (continuous_snd.comp hc1)).add
        (continuous_snd.comp (huε_cd.continuous.comp (continuous_id.prodMk continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_deriv x)
      (hcont_rhs.intervalIntegrable 0 (2 * π))
    have hg_per : g (2 * π) = g 0 := by
      dsimp only [g]
      have hZ2pi : Z (2 * π, y) = Z (0, y) := by simpa using hper (0, y)
      rw [hZ2pi]
      refine intervalIntegral.integral_congr fun Y _ => ?_
      have hu2pi : uε (2 * π, Y) = uε (0, Y) := by simpa using (mollify_periodic2 hu.2.1 0 Y).1
      rw [hu2pi]
    rw [hg_per, sub_self] at hftc
    -- Also `∫_0^{2π} (uε (x, 0)).2 = 0` because `uε(-x, 0) = -uε(x, 0)` and `2π`-periodic!
    have hu2_zero : ∫ x in (0 : ℝ)..(2 * π), (uε (x, 0)).2 = 0 := by
      have hch := intervalIntegral.integral_comp_sub_left (fun x => (uε (x, 0)).2) (2 * π) (a := (0 : ℝ)) (b := 2 * π)
      simp only [sub_self, sub_zero] at hch
      have hflip : ∀ t : ℝ, (uε (2 * π - t, 0)).2 = -(uε (t, 0)).2 := fun t => by
        have h1 : uε (2 * π - t, 0) = uε (-t, 0) := by
          rw [show (2 * π - t : ℝ) = -t + 2 * π by ring]; exact (mollify_periodic2 hu.2.1 (-t) 0).1
        rw [h1, show ((-t, (0 : ℝ)) : ℝ × ℝ) = -(t, 0) by ext <;> simp, huε_odd (t, 0), Prod.snd_neg]
      simp_rw [hflip, intervalIntegral.integral_neg] at hch
      linarith
    have hi_gr : IntervalIntegrable (fun x => (uε (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x -
        (uε (x, y + Z (x, y))).2) volume 0 (2 * π) := by
      have hc1 : Continuous (fun x => uε (x, y + Z (x, y))) :=
        huε_cd.continuous.comp (continuous_id.prodMk (continuous_const.add hZ_cont_x))
      exact (((continuous_fst.comp hc1).mul hZx_cont_x).sub (continuous_snd.comp hc1)).intervalIntegrable _ _
    have hi_u2 : IntervalIntegrable (fun x => (uε (x, 0)).2) volume 0 (2 * π) :=
      (continuous_snd.comp (huε_cd.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi_gr hi_u2, hu2_zero, add_zero] at hftc
    have hgr_eq : ∀ x : ℝ, graphRHS 1 0 (fun _ => 0) uε Z (x, y) =
        -((uε (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x - (uε (x, y + Z (x, y))).2) := fun x => by
      unfold graphRHS graphC graphA; simp only [Prod.fst_zero, Prod.snd_zero]; ring
    simp_rw [hgr_eq, intervalIntegral.integral_neg, hftc, neg_zero]
  -- Pass `ε → 0⁺` via uniform convergence `mollify ε u → u`!
  refine eq_of_forall_dist_le fun δ hδ => ?_
  rw [Real.dist_eq, sub_zero]
  have hM1_nn : 0 ≤ M1 := hSmall.M1_nonneg
  set η : ℝ := δ / (2 * π * (1 + M1) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε0, hε0, hε_bd⟩ := mollify_tendsto_uniform hu.1 hu.2.1 η hη_pos
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hc_u : Continuous (fun x => graphRHS 1 0 (fun _ => 0) u Z (x, y)) := by
    have hc1 : Continuous (fun x => u (x, y + Z (x, y))) :=
      hu.1.comp (continuous_id.prodMk (continuous_const.add hZ_cont_x))
    have hrew : (fun x => graphRHS 1 0 (fun _ => 0) u Z (x, y)) =
        fun x => (u (x, y + Z (x, y))).2 - (u (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x := by
      funext x; unfold graphRHS graphC graphA; simp only [Prod.fst_zero, Prod.snd_zero]; ring
    rw [hrew]
    exact (continuous_snd.comp hc1).sub ((continuous_fst.comp hc1).mul hZx_cont_x)
  have hc_uε : Continuous (fun x => graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y)) := by
    have hc1 : Continuous (fun x => mollify ε0 u (x, y + Z (x, y))) :=
      (mollify_contDiff hε0 hu.1 hu.2.1).continuous.comp (continuous_id.prodMk (continuous_const.add hZ_cont_x))
    have hrew : (fun x => graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y)) =
        fun x => (mollify ε0 u (x, y + Z (x, y))).2 -
          (mollify ε0 u (x, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x := by
      funext x; unfold graphRHS graphC graphA; simp only [Prod.fst_zero, Prod.snd_zero]; ring
    rw [hrew]
    exact (continuous_snd.comp hc1).sub ((continuous_fst.comp hc1).mul hZx_cont_x)
  have hsub : (∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) u Z (x, y)) =
      (∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) u Z (x, y)) -
        ∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y) := by
    rw [hzero_ε ε0 hε0, sub_zero]
  rw [hsub, ← intervalIntegral.integral_sub (hc_u.intervalIntegrable _ _) (hc_uε.intervalIntegrable _ _)]
  calc |∫ x in (0 : ℝ)..(2 * π), (graphRHS 1 0 (fun _ => 0) u Z (x, y) -
          graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y))|
      ≤ ∫ x in (0 : ℝ)..(2 * π), |graphRHS 1 0 (fun _ => 0) u Z (x, y) -
          graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y)| :=
        intervalIntegral.abs_integral_le_integral_abs h02pi
    _ ≤ ∫ _ in (0 : ℝ)..(2 * π), η * (1 + M1) := by
        refine intervalIntegral.integral_mono_on h02pi
          ((hc_u.sub hc_uε).abs.intervalIntegrable _ _) intervalIntegrable_const fun x _ => ?_
        have hbd := hε_bd ε0 hε0 le_rfl (x, y + Z (x, y))
        rw [norm_sub_rev] at hbd
        have h1 : |(u (x, y + Z (x, y))).1 - (mollify ε0 u (x, y + Z (x, y))).1| ≤ η :=
          (norm_fst_le (u (x, y + Z (x, y)) - mollify ε0 u (x, y + Z (x, y)))).trans hbd
        have h2 : |(u (x, y + Z (x, y))).2 - (mollify ε0 u (x, y + Z (x, y))).2| ≤ η :=
          (norm_snd_le (u (x, y + Z (x, y)) - mollify ε0 u (x, y + Z (x, y)))).trans hbd
        have hZx : |deriv (fun t => Z (t, y)) x| ≤ M1 := by
          have := hZx_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
          rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        have hrew : graphRHS 1 0 (fun _ => 0) u Z (x, y) -
            graphRHS 1 0 (fun _ => 0) (mollify ε0 u) Z (x, y) =
            ((u (x, y + Z (x, y))).2 - (mollify ε0 u (x, y + Z (x, y))).2) -
              ((u (x, y + Z (x, y))).1 - (mollify ε0 u (x, y + Z (x, y))).1) * deriv (fun t => Z (t, y)) x := by
          unfold graphRHS graphC graphA; simp only [Prod.fst_zero, Prod.snd_zero]; ring
        rw [hrew]
        calc _ ≤ |(u (x, y + Z (x, y))).2 - (mollify ε0 u (x, y + Z (x, y))).2| +
                |((u (x, y + Z (x, y))).1 - (mollify ε0 u (x, y + Z (x, y))).1) * deriv (fun t => Z (t, y)) x| :=
              abs_sub _ _
          _ = |(u (x, y + Z (x, y))).2 - (mollify ε0 u (x, y + Z (x, y))).2| +
                |(u (x, y + Z (x, y))).1 - (mollify ε0 u (x, y + Z (x, y))).1| * |deriv (fun t => Z (t, y)) x| := by
              rw [abs_mul]
          _ ≤ η + η * M1 := add_le_add h2 (mul_le_mul h1 hZx (abs_nonneg _) hη_pos.le)
          _ = η * (1 + M1) := by ring
    _ = 2 * π * (η * (1 + M1)) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    _ ≤ δ := by
        dsimp only [η]
        have hden : 0 < 2 * π * (1 + M1) + 1 := by positivity
        have hmul : 2 * π * (δ / (2 * π * (1 + M1) + 1) * (1 + M1)) =
            δ * (2 * π * (1 + M1)) / (2 * π * (1 + M1) + 1) := by ring
        rw [hmul, div_le_iff₀ hden]
        nlinarith [hδ, hSmall.M1_nonneg]

/-! ### Section 3: 1D Integral Taylor Remainder, Periodized `Kfar`, `Φfar`, and `Kbump` -/

/-- Auxiliary: if `f` is `C^{k+m}` at `t`, then `iteratedDeriv k f` is `C^m` at `t`. -/
lemma contDiffAt_iteratedDeriv_sub {f : ℝ → ℝ} {t : ℝ} :
    ∀ (k m : ℕ), ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) f t →
      ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t
  | 0, m, hf => by simpa only [zero_add, iteratedDeriv_zero] using hf
  | k + 1, m, hf => by
      rw [iteratedDeriv_succ]
      have h1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv k f) t := by
        refine contDiffAt_iteratedDeriv_sub k (m + 1) ?_
        have heq : ((k + (m + 1) : ℕ) : WithTop ℕ∞) = ((k + 1 + m : ℕ) : WithTop ℕ∞) := by
          congr 1; omega
        rwa [heq]
      exact (h1.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const

/-- 1D integral Taylor remainder formula for `f : ℝ → ℝ` smooth (`C^{n+1}`) at every point of
`Icc (-R) R`, with `|Δ| ≤ R`. -/
lemma taylor_integral_rem {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∀ (n : ℕ), (∀ t ∈ Icc (-R) R, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f t) →
      ∀ {Δ : ℝ}, |Δ| ≤ R →
        f Δ - ∑ p ∈ Finset.range (n + 1), ((p.factorial : ℝ)⁻¹ * iteratedDeriv p f 0) * Δ ^ p =
          ((n.factorial : ℝ)⁻¹ * Δ ^ (n + 1)) *
            ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * iteratedDeriv (n + 1) f (θ * Δ)
  | 0, hf, Δ, hΔ => by
      simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, pow_zero, mul_one, iteratedDeriv_zero, pow_one, zero_add]
      have hsub : ∀ θ ∈ uIcc (0 : ℝ) 1, θ * Δ ∈ Icc (-R) R := fun θ hθ => by
        rw [uIcc_of_le zero_le_one] at hθ
        have h1 : |θ * Δ| ≤ R := by
          rw [abs_mul, abs_of_nonneg hθ.1]
          calc θ * |Δ| ≤ 1 * |Δ| := mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
            _ = |Δ| := one_mul _
            _ ≤ R := hΔ
        exact abs_le.mp h1
      have hder : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => f (s * Δ)) (Δ * iteratedDeriv 1 f (θ * Δ)) θ := fun θ hθ => by
        have hdiff : DifferentiableAt ℝ f (θ * Δ) := (hf _ (hsub θ hθ)).differentiableAt (by simp)
        have h1 : HasDerivAt f (iteratedDeriv 1 f (θ * Δ)) (θ * Δ) := by
          rw [iteratedDeriv_one]; exact hdiff.hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => s * Δ) Δ θ := by
          simpa only [one_mul] using hasDerivAt_mul_const (x := θ) Δ
        have hcomp := (h1.hasFDerivAt.comp θ h2.hasFDerivAt).hasDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hcomp
      have hcont : ContinuousOn (fun θ : ℝ => Δ * iteratedDeriv 1 f (θ * Δ)) (uIcc 0 1) := by
        refine continuousOn_const.mul ?_
        intro θ hθ
        have hc : ContinuousAt (iteratedDeriv 1 f) ((fun s : ℝ => s * Δ) θ) :=
          (contDiffAt_iteratedDeriv_sub 1 0 (hf _ (hsub θ hθ))).continuousAt
        have hmul : ContinuousAt (fun s : ℝ => s * Δ) θ := (continuous_id.mul continuous_const).continuousAt
        exact (ContinuousAt.comp (g := iteratedDeriv 1 f) (f := fun s : ℝ => s * Δ) hc hmul).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hcont.intervalIntegrable)
      simp only [one_mul, zero_mul] at hftc
      rw [← intervalIntegral.integral_const_mul]
      exact hftc.symm
  | n + 1, hf, Δ, hΔ => by
      have hf_prev : ∀ t ∈ Icc (-R) R, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f t := fun t ht =>
        (hf t ht).of_le (by norm_cast; omega)
      have ih := taylor_integral_rem hR n hf_prev hΔ
      have hsub : ∀ θ ∈ uIcc (0 : ℝ) 1, θ * Δ ∈ Icc (-R) R := fun θ hθ => by
        rw [uIcc_of_le zero_le_one] at hθ
        have h1 : |θ * Δ| ≤ R := by
          rw [abs_mul, abs_of_nonneg hθ.1]
          calc θ * |Δ| ≤ 1 * |Δ| := mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)
            _ = |Δ| := one_mul _
            _ ≤ R := hΔ
        exact abs_le.mp h1
      let u : ℝ → ℝ := fun θ => iteratedDeriv (n + 1) f (θ * Δ)
      let v : ℝ → ℝ := fun θ => -(((n + 1 : ℕ) : ℝ)⁻¹ * (1 - θ) ^ (n + 1))
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hu_der : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt u (Δ * iteratedDeriv (n + 2) f (θ * Δ)) θ := fun θ hθ => by
        have hcd : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv (n + 1) f) (θ * Δ) :=
          contDiffAt_iteratedDeriv_sub (n + 1) 1 (hf _ (hsub θ hθ))
        have h1 : HasDerivAt (iteratedDeriv (n + 1) f) (iteratedDeriv (n + 2) f (θ * Δ)) (θ * Δ) := by
          rw [iteratedDeriv_succ (n := n + 1)]
          exact (hcd.differentiableAt (by simp)).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => s * Δ) Δ θ := by
          simpa only [one_mul] using hasDerivAt_mul_const (x := θ) Δ
        have hcomp := (h1.hasFDerivAt.comp θ h2.hasFDerivAt).hasDerivAt
        simpa only [u, Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hcomp
      have hv_der : ∀ θ : ℝ, HasDerivAt v ((1 - θ) ^ n) θ := fun θ => by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) θ := by
          simpa only [zero_sub] using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id' θ)
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (1 - θ) ^ n * (-1)) θ := h1.pow (n + 1)
        have h3 := (h2.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)).fun_neg
        have hval : -((((n + 1 : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * (1 - θ) ^ n * (-1))) = (1 - θ) ^ n := by
          field_simp [hn1_ne]
        simpa only [v, hval] using h3
      have hprod_der : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => v s * u s)
            ((1 - θ) ^ n * iteratedDeriv (n + 1) f (θ * Δ) -
              (((n + 1 : ℕ) : ℝ)⁻¹ * Δ) * ((1 - θ) ^ (n + 1) * iteratedDeriv (n + 2) f (θ * Δ))) θ := fun θ hθ => by
        have hp := (hv_der θ).fun_mul (hu_der θ hθ)
        refine hp.congr_deriv ?_
        dsimp only [u, v]; ring
      have hc1 : ContinuousOn (fun θ : ℝ => (1 - θ) ^ n * iteratedDeriv (n + 1) f (θ * Δ)) (uIcc 0 1) := by
        refine (continuous_const.sub continuous_id |>.pow n).continuousOn.mul ?_
        intro θ hθ
        have hc : ContinuousAt (iteratedDeriv (n + 1) f) ((fun s : ℝ => s * Δ) θ) :=
          (contDiffAt_iteratedDeriv_sub (n + 1) 0 (hf_prev _ (hsub θ hθ))).continuousAt
        have hmul : ContinuousAt (fun s : ℝ => s * Δ) θ := (continuous_id.mul continuous_const).continuousAt
        exact (ContinuousAt.comp (g := iteratedDeriv (n + 1) f) (f := fun s : ℝ => s * Δ) hc hmul).continuousWithinAt
      have hc2 : ContinuousOn (fun θ : ℝ => (1 - θ) ^ (n + 1) * iteratedDeriv (n + 2) f (θ * Δ)) (uIcc 0 1) := by
        refine (continuous_const.sub continuous_id |>.pow (n + 1)).continuousOn.mul ?_
        intro θ hθ
        have hc : ContinuousAt (iteratedDeriv (n + 2) f) ((fun s : ℝ => s * Δ) θ) :=
          (contDiffAt_iteratedDeriv_sub (n + 2) 0 (hf _ (hsub θ hθ))).continuousAt
        have hmul : ContinuousAt (fun s : ℝ => s * Δ) θ := (continuous_id.mul continuous_const).continuousAt
        exact (ContinuousAt.comp (g := iteratedDeriv (n + 2) f) (f := fun s : ℝ => s * Δ) hc hmul).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der
        ((hc1.sub (hc2.const_mul _)).intervalIntegrable)
      rw [intervalIntegral.integral_sub hc1.intervalIntegrable (hc2.const_mul _).intervalIntegrable,
        intervalIntegral.integral_const_mul] at hftc
      have hv1 : v 1 = 0 := by simp [v]
      have hv0 : v 0 = -(((n + 1 : ℕ) : ℝ)⁻¹) := by simp [v]
      have hu0 : u 0 = iteratedDeriv (n + 1) f 0 := by simp [u]
      rw [hv1, zero_mul, hv0, hu0] at hftc
      have hibp : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * iteratedDeriv (n + 1) f (θ * Δ) =
          (((n + 1 : ℕ) : ℝ)⁻¹) * iteratedDeriv (n + 1) f 0 +
            (((n + 1 : ℕ) : ℝ)⁻¹ * Δ) * ∫ θ in (0 : ℝ)..1, (1 - θ) ^ (n + 1) * iteratedDeriv (n + 2) f (θ * Δ) := by
        linarith
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih, hibp]
      have hfac : ((Nat.factorial (n + 1) : ℝ)⁻¹) = ((n.factorial : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
      rw [hfac]
      ring

/-- Periodized smooth far kernel `Kfar ϱ d (u, v) = farKernel ϱ d (u mod 2π, v mod 2π)`. -/
def Kfar (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  farKernel ϱ d (toIocMod Real.two_pi_pos (-π) z.1, toIocMod Real.two_pi_pos (-π) z.2)

lemma Kfar_periodic2 (ϱ : GevreyBump) (d : ℝ) : Periodic2 (Kfar ϱ d) := fun x y => by
  unfold Kfar
  constructor
  · rw [toIocMod_add_right]
  · rw [toIocMod_add_right]

lemma nearKernel_eq_zero_of_abs_gt (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {z : ℝ × ℝ}
    (hz : d < |z.1| ∨ d < |z.2|) : nearKernel ϱ d z = 0 := by
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  have hG0 : Gcut ϱ d =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    rcases hz with h1 | h2
    · have hopen : IsOpen {w : ℝ × ℝ | d < |w.1|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
      filter_upwards [hopen.mem_nhds h1] with w hw
      have hgt : r ≤ |w.1 / d| := le_trans hr.le (by
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hw.le)
      simp [Gcut, hzero _ hgt]
    · have hopen : IsOpen {w : ℝ × ℝ | d < |w.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [hopen.mem_nhds h2] with w hw
      have hgt : r ≤ |w.2 / d| := le_trans hr.le (by
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hw.le)
      simp [Gcut, hzero _ hgt]
  have hfd : fderiv ℝ (Gcut ϱ d) z = 0 := by
    rw [hG0.fderiv_eq, fderiv_const_apply]
  simp [nearKernel, hfd]

/-- On `(-3π/2, 3π/2)²`, `Kfar ϱ d` agrees identically with `farKernel ϱ d` (for `0 < d < 1/4`)! -/
lemma Kfar_eq_farKernel_of_mem_box (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {z : ℝ × ℝ} (hz1 : |z.1| < 3 * π / 2) (hz2 : |z.2| < 3 * π / 2) :
    Kfar ϱ d z = farKernel ϱ d z := by
  set w : ℝ × ℝ := (toIocMod Real.two_pi_pos (-π) z.1, toIocMod Real.two_pi_pos (-π) z.2)
  have hvel : velKernel w = velKernel z := by
    have hk1 := toIocMod_sub_self Real.two_pi_pos (-π) z.1
    have hk2 := toIocMod_sub_self Real.two_pi_pos (-π) z.2
    set k1 : ℤ := toIocDiv Real.two_pi_pos (-π) z.1
    set k2 : ℤ := toIocDiv Real.two_pi_pos (-π) z.2
    rw [zsmul_eq_mul, Int.cast_neg] at hk1 hk2
    have hper1 : Function.Periodic (fun x => velKernel (x, w.2)) (2 * π) := fun x =>
      (velKernel_periodic x w.2).1
    have hper2 : Function.Periodic (fun y => velKernel (z.1, y)) (2 * π) := fun y =>
      (velKernel_periodic z.1 y).2
    have h1 : velKernel (w.1, w.2) = velKernel (z.1, w.2) := by
      have heq : w.1 = z.1 + ((-k1 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      rw [heq]; exact hper1.int_mul (-k1) z.1
    have h2 : velKernel (z.1, w.2) = velKernel (z.1, z.2) := by
      have heq : w.2 = z.2 + ((-k2 : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
      rw [heq]; exact hper2.int_mul (-k2) z.2
    exact h1.trans h2
  have hnear : nearKernel ϱ d w = nearKernel ϱ d z := by
    by_cases heq : w = z
    · rw [heq]
    · have hd_lt : d < π / 2 := by linarith [pi_gt_three]
      have hcoord : (d < |w.1| ∧ d < |z.1|) ∨ (d < |w.2| ∧ d < |z.2|) := by
        have hstep : ∀ {a : ℝ}, |a| < 3 * π / 2 →
            toIocMod Real.two_pi_pos (-π) a ≠ a →
            d < |toIocMod Real.two_pi_pos (-π) a| ∧ d < |a| := fun {a} ha hne => by
          have hk := toIocMod_sub_self Real.two_pi_pos (-π) a
          set k : ℤ := toIocDiv Real.two_pi_pos (-π) a
          rw [zsmul_eq_mul, Int.cast_neg] at hk
          have hk_ne : k ≠ 0 := by
            intro h0
            have hk0 : toIocMod Real.two_pi_pos (-π) a - a = 0 := by
              rw [hk, show (k : ℝ) = 0 from by exact_mod_cast h0]; ring
            exact hne (sub_eq_zero.mp hk0)
          have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
            have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
            exact_mod_cast this
          have hdiff : 2 * π ≤ |toIocMod Real.two_pi_pos (-π) a - a| := by
            have : |toIocMod Real.two_pi_pos (-π) a - a| = |(k : ℝ)| * (2 * π) := by
              rw [hk, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos]
            rw [this]; nlinarith [pi_pos]
          have hmem : toIocMod Real.two_pi_pos (-π) a ∈ Ioc (-π) π := by
            have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) a
            rwa [show -π + 2 * π = π by ring] at h
          have hmod_le : |toIocMod Real.two_pi_pos (-π) a| ≤ π := abs_le.mpr ⟨hmem.1.le, hmem.2⟩
          have htri := abs_sub (toIocMod Real.two_pi_pos (-π) a) a
          exact ⟨by linarith, by linarith⟩
        by_cases h1 : w.1 ≠ z.1
        · left; exact hstep hz1 h1
        · push Not at h1
          have h2 : w.2 ≠ z.2 := fun h2 => heq (Prod.ext h1 h2)
          right; exact hstep hz2 h2
      rcases hcoord with ⟨hw_gt, hz_gt⟩ | ⟨hw_gt, hz_gt⟩
      · rw [nearKernel_eq_zero_of_abs_gt ϱ hd (Or.inl hw_gt),
            nearKernel_eq_zero_of_abs_gt ϱ hd (Or.inl hz_gt)]
      · rw [nearKernel_eq_zero_of_abs_gt ϱ hd (Or.inr hw_gt),
            nearKernel_eq_zero_of_abs_gt ϱ hd (Or.inr hz_gt)]
  change velKernel w - nearKernel ϱ d w = velKernel z - nearKernel ϱ d z
  rw [hvel, hnear]

lemma Kfar_eq_farKernel_on_cell (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {z : ℝ × ℝ} (hz : z ∈ cell) : Kfar ϱ d z = farKernel ϱ d z :=
  Kfar_eq_farKernel_of_mem_box ϱ hd hd'
    (by have := abs_le.mpr hz.1; linarith [pi_pos])
    (by have := abs_le.mpr hz.2; linarith [pi_pos])

lemma Kfar_contDiff_and_bound (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) :
    ContDiff ℝ ∞ (Kfar ϱ d) ∧
    ∀ m : ℕ, ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Kfar ϱ d) z‖ ≤ C := by
  obtain ⟨Cf, hfk_bd⟩ := farKernel_bound ϱ
  have ⟨hfk_cd, _⟩ := hfk_bd d hd hd'
  have hloc : ∀ z₀ : ℝ × ℝ, ∃ shift : ℝ × ℝ,
      ‖z₀ - shift‖ ≤ π ∧
      ∀ᶠ z in 𝓝 z₀, Kfar ϱ d z = farKernel ϱ d (z - shift) := fun z₀ => by
    set kx : ℤ := ⌊(z₀.1 + π) / (2 * π)⌋
    set ky : ℤ := ⌊(z₀.2 + π) / (2 * π)⌋
    set sh : ℝ × ℝ := ((kx : ℝ) * (2 * π), (ky : ℝ) * (2 * π))
    have hcell : ∀ t : ℝ, |t - (⌊(t + π) / (2 * π)⌋ : ℝ) * (2 * π)| ≤ π := fun t => by
      have hf1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t + π) / (2 * π)))
      have hf2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((t + π) / (2 * π)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnorm0 : ‖z₀ - sh‖ ≤ π := by
      change max ‖z₀.1 - sh.1‖ ‖z₀.2 - sh.2‖ ≤ π
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hcell z₀.1) (hcell z₀.2)
    refine ⟨sh, hnorm0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z₀ (show 0 < π / 2 by positivity)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : |(z - sh).1| < 3 * π / 2 := by
      have ha : |z.1 - z₀.1| < π / 2 := lt_of_le_of_lt (norm_fst_le (z - z₀)) hz
      have hb : |z₀.1 - sh.1| ≤ π := hcell z₀.1
      have htri := abs_add_le (z.1 - z₀.1) (z₀.1 - sh.1)
      have heq : (z - sh).1 = (z.1 - z₀.1) + (z₀.1 - sh.1) := by simp [Prod.fst_sub]
      rw [heq]; linarith
    have h2 : |(z - sh).2| < 3 * π / 2 := by
      have ha : |z.2 - z₀.2| < π / 2 := lt_of_le_of_lt (norm_snd_le (z - z₀)) hz
      have hb : |z₀.2 - sh.2| ≤ π := hcell z₀.2
      have htri := abs_add_le (z.2 - z₀.2) (z₀.2 - sh.2)
      have heq : (z - sh).2 = (z.2 - z₀.2) + (z₀.2 - sh.2) := by simp [Prod.snd_sub]
      rw [heq]; linarith
    have hper_sh : Kfar ϱ d z = Kfar ϱ d (z - sh) := by
      have hper1 : Function.Periodic (fun x => Kfar ϱ d (x, z.2 - sh.2)) (2 * π) := fun x =>
        (Kfar_periodic2 ϱ d x _).1
      have hper2 : Function.Periodic (fun y => Kfar ϱ d (z.1, y)) (2 * π) := fun y =>
        (Kfar_periodic2 ϱ d z.1 y).2
      have ha := hper1.int_mul (-kx) z.1
      have hb := hper2.int_mul (-ky) z.2
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at ha hb
      exact (ha.trans hb).symm
    rw [hper_sh]
    exact Kfar_eq_farKernel_of_mem_box ϱ hd hd' h1 h2
  have hcd : ContDiff ℝ ∞ (Kfar ϱ d) := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    obtain ⟨sh, hnorm0, hev⟩ := hloc z₀
    have hmem_open : z₀ - sh ∈ Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π) := by
      have h1 : |(z₀ - sh).1| ≤ π := (norm_fst_le _).trans hnorm0
      have h2 : |(z₀ - sh).2| ≤ π := (norm_snd_le _).trans hnorm0
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩⟩
    have hfk_at : ContDiffAt ℝ ∞ (farKernel ϱ d) ((fun z : ℝ × ℝ => z - sh) z₀) :=
      (hfk_cd (z₀ - sh) hmem_open).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem_open)
    have hsub_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z - sh) z₀ := contDiffAt_id.sub contDiffAt_const
    have hcomp_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => farKernel ϱ d (z - sh)) z₀ :=
      ContDiffAt.comp (g := farKernel ϱ d) (f := fun z : ℝ × ℝ => z - sh) z₀ hfk_at hsub_at
    exact hcomp_at.congr_of_eventuallyEq hev
  refine ⟨hcd, fun m => ?_⟩
  have hex : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ k (Kfar ϱ d) z‖ ≤ Ck := fun k => by
    obtain ⟨C0, hC0⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn
      ((hcd.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn)
    refine ⟨max C0 0, le_max_right _ _, fun z => ?_⟩
    set kx : ℤ := ⌊(z.1 + π) / (2 * π)⌋
    set ky : ℤ := ⌊(z.2 + π) / (2 * π)⌋
    set sh : ℝ × ℝ := ((kx : ℝ) * (2 * π), (ky : ℝ) * (2 * π))
    have hcell : ∀ t : ℝ, t - (⌊(t + π) / (2 * π)⌋ : ℝ) * (2 * π) ∈ Icc (-π) π := fun t => by
      have hf1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t + π) / (2 * π)))
      have hf2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((t + π) / (2 * π)))
      exact ⟨by linarith, by linarith⟩
    have hmem : z - sh ∈ cell := ⟨hcell z.1, hcell z.2⟩
    have hshift : (fun w : ℝ × ℝ => Kfar ϱ d (w + (-sh))) = Kfar ϱ d := funext fun w => by
      have hper1 : Function.Periodic (fun x => Kfar ϱ d (x, w.2 - sh.2)) (2 * π) := fun x =>
        (Kfar_periodic2 ϱ d x _).1
      have hper2 : Function.Periodic (fun y => Kfar ϱ d (w.1, y)) (2 * π) := fun y =>
        (Kfar_periodic2 ϱ d w.1 y).2
      have ha := hper1.int_mul (-kx) w.1
      have hb := hper2.int_mul (-ky) w.2
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at ha hb
      have heq : w + (-sh) = (w.1 - sh.1, w.2 - sh.2) := Prod.ext (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
      rw [heq]; exact ha.trans hb
    have hfd_eq : iteratedFDeriv ℝ k (Kfar ϱ d) z = iteratedFDeriv ℝ k (Kfar ϱ d) (z - sh) := by
      conv_lhs => rw [← hshift]
      rw [iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    rw [hfd_eq]
    exact (hC0 (z - sh) hmem).trans (le_max_left _ _)
  choose Ck hCk using hex
  refine ⟨∑ k ∈ Finset.range (m + 1), Ck k, Finset.sum_nonneg fun k _ => (hCk k).1, fun k hk z => ?_⟩
  exact (hCk k).2 z |>.trans
    (Finset.single_le_sum (fun j _ => (hCk j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma Kfar_odd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (z : ℝ × ℝ) :
    Kfar ϱ d (-z) = -Kfar ϱ d z := by
  set kx : ℤ := ⌊(z.1 + π) / (2 * π)⌋
  set ky : ℤ := ⌊(z.2 + π) / (2 * π)⌋
  set sh : ℝ × ℝ := ((kx : ℝ) * (2 * π), (ky : ℝ) * (2 * π))
  have hcell : ∀ t : ℝ, t - (⌊(t + π) / (2 * π)⌋ : ℝ) * (2 * π) ∈ Icc (-π) π := fun t => by
    have hf1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t + π) / (2 * π)))
    have hf2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((t + π) / (2 * π)))
    exact ⟨by linarith, by linarith⟩
  have hmem : z - sh ∈ cell := ⟨hcell z.1, hcell z.2⟩
  have hmem_neg : -(z - sh) ∈ cell := by
    have h1 := hmem.1; have h2 := hmem.2
    exact ⟨⟨by simp only [Prod.fst_neg]; linarith [h1.2], by simp only [Prod.fst_neg]; linarith [h1.1]⟩,
           ⟨by simp only [Prod.snd_neg]; linarith [h2.2], by simp only [Prod.snd_neg]; linarith [h2.1]⟩⟩
  have hper_sh : ∀ (m n : ℤ) (w : ℝ × ℝ),
      Kfar ϱ d (w.1 + (m : ℝ) * (2 * π), w.2 + (n : ℝ) * (2 * π)) = Kfar ϱ d w := fun m n w => by
    have hper1 : Function.Periodic (fun x => Kfar ϱ d (x, w.2 + (n : ℝ) * (2 * π))) (2 * π) := fun x =>
      (Kfar_periodic2 ϱ d x _).1
    have hper2 : Function.Periodic (fun y => Kfar ϱ d (w.1, y)) (2 * π) := fun y =>
      (Kfar_periodic2 ϱ d w.1 y).2
    exact (hper1.int_mul m w.1).trans (hper2.int_mul n w.2)
  have h1 : Kfar ϱ d z = Kfar ϱ d (z - sh) := by
    have := hper_sh (-kx) (-ky) z
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
    exact this.symm
  have h2 : Kfar ϱ d (-z) = Kfar ϱ d (-(z - sh)) := by
    have := hper_sh kx ky (-z)
    have heq : ((-z).1 + (kx : ℝ) * (2 * π), (-z).2 + (ky : ℝ) * (2 * π)) = -(z - sh) := by
      ext <;> simp [sh] <;> ring
    rw [heq] at this
    exact this.symm
  rw [h1, h2, Kfar_eq_farKernel_on_cell ϱ hd hd' hmem, Kfar_eq_farKernel_on_cell ϱ hd hd' hmem_neg]
  exact farKernel_odd ϱ hd (z - sh)

/-- Reflection symmetry of `Kfar ϱ d` in the first variable:
`Kfar ϱ d (-u, v) = ((Kfar ϱ d (u, v)).1, -(Kfar ϱ d (u, v)).2)`. -/
lemma Kfar_refl_fst (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (u v : ℝ) :
    Kfar ϱ d (-u, v) = ((Kfar ϱ d (u, v)).1, -(Kfar ϱ d (u, v)).2) := by
  have hfk_refl : ∀ x y : ℝ, farKernel ϱ d (-x, y) = ((farKernel ϱ d (x, y)).1, -(farKernel ϱ d (x, y)).2) := by
    intro x y
    have heuc : ∀ a b : ℝ, euclidKernel (-a, b) =
        ((euclidKernel (a, b)).1, -(euclidKernel (a, b)).2) := fun a b => by
      simp only [euclidKernel, elen, neg_sq, neg_neg]
      ext
      · rfl
      · ring
    have hvel : velKernel (-x, y) = ((velKernel (x, y)).1, -(velKernel (x, y)).2) := by
      let σ : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
      have hterm : ∀ n : ℤ × ℤ,
          kernelTerm (-x, y) (σ n) =
            ((kernelTerm (x, y) n).1, -(kernelTerm (x, y) n).2) := fun n => by
        by_cases hn : n = 0
        · subst hn
          have hσ0 : σ 0 = 0 := Prod.ext (by simp [σ]) (by simp [σ])
          rw [hσ0, KernelAux.kernelTerm_zero, KernelAux.kernelTerm_zero]
          ext <;> simp
        · have hσn : σ n ≠ 0 := fun h0 => hn (Prod.ext
            (neg_eq_zero.mp (show -n.1 = 0 from congrArg Prod.fst h0))
            (show n.2 = 0 from congrArg Prod.snd h0))
          rw [KernelAux.kernelTerm_of_ne _ hσn, KernelAux.kernelTerm_of_ne _ hn]
          have hlat : (-x, y) + latticePt (σ n) =
              (-((x, y) + latticePt n).1, ((x, y) + latticePt n).2) :=
            Prod.ext (by simp [σ, latticePt]; ring) (by simp [σ, latticePt])
          have hlat_sub : (-x, y) - latticePt (σ n) =
              (-((x, y) - latticePt n).1, ((x, y) - latticePt n).2) :=
            Prod.ext (by simp [σ, latticePt]; ring) (by simp [σ, latticePt])
          rw [hlat, hlat_sub, heuc, heuc]
          simp only [Prod.mk.eta]
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
      unfold velKernel
      have htsum : ∑' n : ℤ × ℤ, kernelTerm (-x, y) n =
          ((∑' n : ℤ × ℤ, kernelTerm (x, y) n).1,
           -(∑' n : ℤ × ℤ, kernelTerm (x, y) n).2) := by
        rw [← Equiv.tsum_eq σ (fun n => kernelTerm (-x, y) n)]
        simp_rw [hterm]
        let R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
        have hR : ∀ p : ℝ × ℝ, R p = (p.1, -p.2) := fun p => rfl
        simp_rw [← hR]
        by_cases hs : Summable (fun n : ℤ × ℤ => kernelTerm (x, y) n)
        · exact (R.hasSum hs.hasSum).tsum_eq
        · have hns : ¬Summable (fun n : ℤ × ℤ => R (kernelTerm (x, y) n)) := fun h => by
            have hinv : ∀ p : ℝ × ℝ, R (R p) = p := fun p => by ext <;> simp [R]
            have h2 := R.summable h
            simp_rw [hinv] at h2
            exact hs h2
          rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, map_zero]
      rw [heuc x y, htsum]
      exact Prod.ext rfl (by simp; ring)
    have hnear : nearKernel ϱ d (-x, y) = ((nearKernel ϱ d (x, y)).1, -(nearKernel ϱ d (x, y)).2) := by
      let R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hG_refl : Gcut ϱ d ∘ R = Gcut ϱ d := funext fun w => by
        simp [Gcut, neg_div, ϱ.even, R]
      have hfd_refl : ∀ v : ℝ × ℝ, fderiv ℝ (Gcut ϱ d) (-x, y) (R v) = fderiv ℝ (Gcut ϱ d) (x, y) v := fun v => by
        have hRxy : R (-x, y) = (x, y) := by ext <;> simp [R]
        have hRxy' : R (x, y) = (-x, y) := by ext <;> simp [R]
        by_cases hdiff : DifferentiableAt ℝ (Gcut ϱ d) (x, y)
        · have h1 := (hRxy.symm ▸ hdiff.hasFDerivAt).comp (-x, y) R.hasFDerivAt
          rw [hRxy] at h1
          have h2 : HasFDerivAt (Gcut ϱ d) ((fderiv ℝ (Gcut ϱ d) (x, y)).comp R) (-x, y) := by
            rwa [hG_refl] at h1
          have hRR : R (R v) = v := by ext <;> simp [R]
          rw [h2.fderiv]; simp [hRR]
        · have hndiff : ¬DifferentiableAt ℝ (Gcut ϱ d) (-x, y) := fun h => by
            have h1 : DifferentiableAt ℝ (Gcut ϱ d ∘ R) (x, y) :=
              (hRxy'.symm ▸ h).comp (x, y) R.differentiableAt
            have h2 : DifferentiableAt ℝ (Gcut ϱ d) (x, y) := by rwa [hG_refl] at h1
            exact hdiff h2
          rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hndiff]
          simp
      have h1 := hfd_refl (0, 1)
      have h2 := hfd_refl (1, 0)
      have hR01 : R (0, 1) = (0, 1) := by ext <;> simp [R]
      have hR10 : R (1, 0) = (-1, 0) := by ext <;> simp [R]
      rw [hR01] at h1
      rw [hR10, show ((-1 : ℝ), (0 : ℝ)) = -(1, 0) by ext <;> simp, map_neg] at h2
      unfold nearKernel
      ext
      · dsimp only; rw [h1]
      · dsimp only; linarith
    change velKernel (-x, y) - nearKernel ϱ d (-x, y) =
      ((velKernel (x, y) - nearKernel ϱ d (x, y)).1, -(velKernel (x, y) - nearKernel ϱ d (x, y)).2)
    rw [hvel, hnear]
    exact Prod.ext rfl (by simp; ring)
  set kx : ℤ := ⌊(u + π) / (2 * π)⌋
  set ky : ℤ := ⌊(v + π) / (2 * π)⌋
  set u' : ℝ := u - (kx : ℝ) * (2 * π)
  set v' : ℝ := v - (ky : ℝ) * (2 * π)
  have hcell : ∀ t : ℝ, t - (⌊(t + π) / (2 * π)⌋ : ℝ) * (2 * π) ∈ Icc (-π) π := fun t => by
    have hf1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t + π) / (2 * π)))
    have hf2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((t + π) / (2 * π)))
    exact ⟨by linarith, by linarith⟩
  have hmem : (u', v') ∈ cell := ⟨hcell u, hcell v⟩
  have hmem' : (-u', v') ∈ cell := ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, hmem.2⟩
  have hper_sh : ∀ (m n : ℤ) (w : ℝ × ℝ),
      Kfar ϱ d (w.1 + (m : ℝ) * (2 * π), w.2 + (n : ℝ) * (2 * π)) = Kfar ϱ d w := fun m n w => by
    have hper1 : Function.Periodic (fun x => Kfar ϱ d (x, w.2 + (n : ℝ) * (2 * π))) (2 * π) := fun x =>
      (Kfar_periodic2 ϱ d x _).1
    have hper2 : Function.Periodic (fun y => Kfar ϱ d (w.1, y)) (2 * π) := fun y =>
      (Kfar_periodic2 ϱ d w.1 y).2
    exact (hper1.int_mul m w.1).trans (hper2.int_mul n w.2)
  have h1 : Kfar ϱ d (u, v) = Kfar ϱ d (u', v') := by
    have := hper_sh (-kx) (-ky) (u, v)
    simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at this
    exact this.symm
  have h2 : Kfar ϱ d (-u, v) = Kfar ϱ d (-u', v') := by
    have := hper_sh kx (-ky) (-u, v)
    have heq : (-u + (kx : ℝ) * (2 * π), v + ((-ky : ℤ) : ℝ) * (2 * π)) = (-u', v') := by
      ext <;> simp [u', v'] <;> ring
    rw [heq] at this
    exact this.symm
  rw [h1, h2, Kfar_eq_farKernel_on_cell ϱ hd hd' hmem, Kfar_eq_farKernel_on_cell ϱ hd hd' hmem']
  exact hfk_refl u' v'

/-- Vertical antiderivative of the periodized far kernel: `Φfar ϱ d (u, v) = ∫ s in 0..v, Kfar ϱ d (u, s)`. -/
def Φfar (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ∫ s in (0 : ℝ)..z.2, Kfar ϱ d (z.1, s)

lemma Φfar_eq_smul_integral (ϱ : GevreyBump) (d : ℝ) (z : ℝ × ℝ) :
    Φfar ϱ d z = z.2 • ∫ t in (0 : ℝ)..1, Kfar ϱ d (z.1, z.2 * t) := by
  unfold Φfar
  by_cases hz2 : z.2 = 0
  · simp [hz2]
  · have h := intervalIntegral.integral_comp_mul_left (fun s => Kfar ϱ d (z.1, s)) (a := (0 : ℝ)) (b := 1) hz2
    simp only [mul_zero, mul_one] at h
    have h' := congrArg (z.2 • ·) h
    rw [smul_smul, mul_inv_cancel₀ hz2, one_smul] at h'
    exact h'.symm

lemma hasDerivAt_Φfar_snd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (u v : ℝ) :
    HasDerivAt (fun s => Φfar ϱ d (u, s)) (Kfar ϱ d (u, v)) v := by
  let g : ℝ → ℝ × ℝ := fun s => Kfar ϱ d (u, s)
  have hcont : Continuous g :=
    (Kfar_contDiff_and_bound ϱ hd hd').1.continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (f := g) (a := (0 : ℝ)) (b := v)
    (hcont.intervalIntegrable (μ := volume) 0 v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v)) hcont.continuousAt

lemma Φfar_per_fst (ϱ : GevreyBump) (d : ℝ) (u v : ℝ) :
    Φfar ϱ d (u + 2 * π, v) = Φfar ϱ d (u, v) := by
  unfold Φfar
  refine intervalIntegral.integral_congr fun s _ => (Kfar_periodic2 ϱ d u s).1

lemma Φfar_even (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (z : ℝ × ℝ) :
    Φfar ϱ d (-z) = Φfar ϱ d z := by
  unfold Φfar
  simp only [Prod.fst_neg, Prod.snd_neg]
  have hch := intervalIntegral.integral_comp_neg (fun s => Kfar ϱ d (-z.1, s)) (a := (0 : ℝ)) (b := z.2)
  rw [neg_zero, intervalIntegral.integral_symm (a := 0) (b := -z.2)] at hch
  have hneg : ∀ s : ℝ, Kfar ϱ d (-z.1, -s) = -Kfar ϱ d (z.1, s) := fun s => by
    simpa only [Prod.neg_mk] using Kfar_odd ϱ hd hd' (z.1, s)
  simp_rw [hneg, intervalIntegral.integral_neg] at hch
  exact neg_injective hch.symm

lemma Φfar_refl_fst (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (u v : ℝ) :
    Φfar ϱ d (-u, v) = ((Φfar ϱ d (u, v)).1, -(Φfar ϱ d (u, v)).2) := by
  unfold Φfar
  have hcont : Continuous (fun s => Kfar ϱ d (u, s)) :=
    (Kfar_contDiff_and_bound ϱ hd hd').1.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : (∫ s in (0 : ℝ)..v, Kfar ϱ d (-u, s)) =
      ∫ s in (0 : ℝ)..v, ((Kfar ϱ d (u, s)).1, -(Kfar ϱ d (u, s)).2) :=
    intervalIntegral.integral_congr fun s _ => Kfar_refl_fst ϱ hd hd' u s
  rw [h1]
  let R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  exact R.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 v)

/-- General helper: if `Ψ : ℝ × E → F` is `C^∞` on all of `ℝ × E` and its `x`-derivatives of order `≤ m`
are bounded on `[0, 1] × E` by `C`, then `x ↦ ∫ θ in (0 : ℝ)..1, Ψ (θ, x)` is `C^∞` on `E` and
`iteratedFDeriv ℝ k (fun x => ∫ θ in 0..1, Ψ (θ, x)) x = ∫ θ in 0..1, iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x`. -/
lemma contDiff_integral_unit_interval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Ψ : ℝ × E → F} (hΨ : ContDiff ℝ ∞ Ψ)
    (hbdd : ∀ k : ℕ, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x‖ ≤ C) :
    ContDiff ℝ ∞ (fun x : E => ∫ θ in (0 : ℝ)..1, Ψ (θ, x)) ∧
    ∀ (k : ℕ) (x : E),
      iteratedFDeriv ℝ k (fun y : E => ∫ θ in (0 : ℝ)..1, Ψ (θ, y)) x =
        ∫ θ in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x := by
  let inrE : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hfd_eq : ∀ (k : ℕ) (θ : ℝ) (x : E),
      iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x =
        (iteratedFDeriv ℝ k Ψ (θ, x)).compContinuousLinearMap (fun _ => inrE) := fun k θ x => by
    have hcomp : (fun y : E => Ψ (θ, y)) = (fun p : ℝ × E => Ψ (p + (θ, 0))) ∘ inrE := funext fun y => by
      simp [inrE]
    have htr : ContDiff ℝ k (fun p : ℝ × E => Ψ (p + (θ, 0))) :=
      (hΨ.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    rw [hcomp, inrE.iteratedFDeriv_comp_right htr x le_rfl]
    rw [iteratedFDeriv_comp_add_right]
    have hpt : inrE x + (θ, (0 : E)) = (θ, x) := by ext <;> simp [inrE]
    rw [hpt]
  have hcont_pair : ∀ k : ℕ, Continuous (fun p : ℝ × E => iteratedFDeriv ℝ k (fun y => Ψ (p.1, y)) p.2) := fun k => by
    have hrew : (fun p : ℝ × E => iteratedFDeriv ℝ k (fun y => Ψ (p.1, y)) p.2) =
        fun p => ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inrE)
          (iteratedFDeriv ℝ k Ψ p) := funext fun p => hfd_eq k p.1 p.2
    rw [hrew]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inrE)).continuous.comp
      ((hΨ.of_le (by simp)).continuous_iteratedFDeriv (m := k) le_rfl)
  let J : E → F := fun x => ∫ θ in (0 : ℝ)..1, Ψ (θ, x)
  have hind : ∀ k : ℕ, ContDiff ℝ (k : ℕ∞) J ∧
      ∀ x : E, iteratedFDeriv ℝ k J x = ∫ θ in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, fun x => ?_⟩
        · have hcontJ : Continuous J := by
            obtain ⟨C0, _, hC0⟩ := hbdd 0
            have hJ_eq : J = fun x => ∫ θ in Ioc (0 : ℝ) 1, Ψ (θ, x) := funext fun x => by
              simp [J, intervalIntegral.integral_of_le zero_le_one]
            rw [hJ_eq]
            refine continuous_of_dominated (bound := fun _ => C0)
              (fun x => (hΨ.continuous.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable)
              (fun x => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => by
                have h0 := hC0 θ (Ioc_subset_Icc_self hθ) x
                rwa [norm_iteratedFDeriv_zero] at h0))
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              (Eventually.of_forall fun θ => hΨ.continuous.comp ((continuous_const (y := θ)).prodMk continuous_id))
          simpa only [Nat.cast_zero, WithTop.coe_zero] using contDiff_zero.mpr hcontJ
        · ext v
          simp only [iteratedFDeriv_zero_apply]
          have hint : IntervalIntegrable (fun θ => iteratedFDeriv ℝ 0 (fun y => Ψ (θ, y)) x) volume 0 1 :=
            ((hcont_pair 0).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
          let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) F →L[ℝ] F :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F v
          have hev := ev.intervalIntegral_comp_comm hint
          simpa only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_zero_apply] using hev
    | succ k ih =>
        obtain ⟨hJ_cdk, hJ_eqk⟩ := ih
        obtain ⟨Ck1, _, hCk1⟩ := hbdd (k + 1)
        let curryIso := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
        have hfd_J : ∀ x₀ : E, HasFDerivAt (iteratedFDeriv ℝ k J)
            (∫ θ in Ioc (0 : ℝ) 1, fderiv ℝ (iteratedFDeriv ℝ k (fun y => Ψ (θ, y))) x₀) x₀ := fun x₀ => by
          have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume.restrict (Ioc (0 : ℝ) 1))
            (F := fun x θ => iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) x)
            (F' := fun x θ => fderiv ℝ (iteratedFDeriv ℝ k (fun y => Ψ (θ, y))) x)
            (s := univ) (bound := fun _ => Ck1) univ_mem
            (Eventually.of_forall fun x => ((hcont_pair k).comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable)
            (((hcont_pair k).comp (continuous_id.prodMk (continuous_const (y := x₀)))).continuousOn.integrableOn_compact
              (μ := volume) isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
            (by
              have heq : (fun θ => fderiv ℝ (iteratedFDeriv ℝ k (fun y => Ψ (θ, y))) x₀) =
                  fun θ => curryIso (iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x₀) := funext fun θ => by
                rw [iteratedFDeriv_succ_eq_comp_left]; simp [curryIso]
              rw [heq]
              exact (curryIso.continuous.comp ((hcont_pair (k + 1)).comp (continuous_id.prodMk (continuous_const (y := x₀))))).aestronglyMeasurable)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ x _ => by
              have hrew : fderiv ℝ (iteratedFDeriv ℝ k (fun y => Ψ (θ, y))) x =
                  curryIso (iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x) := by
                rw [iteratedFDeriv_succ_eq_comp_left]; simp [curryIso]
              rw [hrew, curryIso.norm_map]
              exact hCk1 θ (Ioc_subset_Icc_self hθ) x))
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            (Eventually.of_forall fun θ x _ => by
              have hθ : ContDiff ℝ ∞ (fun y => Ψ (θ, y)) := hΨ.comp (contDiff_const.prodMk contDiff_id)
              exact ((hθ.iteratedFDeriv_right (m := (1 : WithTop ℕ∞)) (i := k) (by simp)).differentiable (by simp) x).hasFDerivAt)
          refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
          rw [hJ_eqk x, intervalIntegral.integral_of_le zero_le_one]
        have hJ_eq_succ : ∀ x : E,
            iteratedFDeriv ℝ (k + 1) J x = ∫ θ in (0 : ℝ)..1, iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x := fun x => by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hfd_J x).fderiv,
            intervalIntegral.integral_of_le zero_le_one]
          have heq : (fun θ => fderiv ℝ (iteratedFDeriv ℝ k (fun y => Ψ (θ, y))) x) =
              fun θ => curryIso (iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x) := funext fun θ => by
            rw [iteratedFDeriv_succ_eq_comp_left]; simp [curryIso]
          have hint : IntegrableOn (fun θ => iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x) (Ioc (0 : ℝ) 1) :=
            ((hcont_pair (k + 1)).comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn.integrableOn_compact
              (μ := volume) isCompact_Icc |>.mono_set Ioc_subset_Icc_self
          have hint_comm : curryIso (∫ θ in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x) =
              ∫ θ in Ioc (0 : ℝ) 1, curryIso (iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x) :=
            (curryIso.toContinuousLinearMap.integral_comp_comm hint).symm
          rw [heq, ← hint_comm]
          exact curryIso.symm_apply_apply _
        have hcont_succ : Continuous (iteratedFDeriv ℝ (k + 1) J) := by
          have hrew : iteratedFDeriv ℝ (k + 1) J = fun x =>
              ∫ θ in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ (k + 1) (fun y => Ψ (θ, y)) x := funext fun x => by
            rw [hJ_eq_succ x, intervalIntegral.integral_of_le zero_le_one]
          rw [hrew]
          refine continuous_of_dominated (bound := fun _ => Ck1)
            (fun x => ((hcont_pair (k + 1)).comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable)
            (fun x => (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => hCk1 θ (Ioc_subset_Icc_self hθ) x))
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            (Eventually.of_forall fun θ => (hcont_pair (k + 1)).comp ((continuous_const (y := θ)).prodMk continuous_id))
        refine ⟨?_, hJ_eq_succ⟩
        rw [contDiff_iff_continuous_differentiable]
        constructor
        · intro j hj
          have hj' : j ≤ k + 1 := by exact_mod_cast hj
          by_cases hjk : j = k + 1
          · subst hjk; exact hcont_succ
          · have hjle : (j : WithTop ℕ∞) ≤ ((k : ℕ∞) : WithTop ℕ∞) := by
              exact_mod_cast Nat.le_of_lt_succ (lt_of_le_of_ne hj' hjk)
            exact hJ_cdk.continuous_iteratedFDeriv hjle
        · intro j hj
          have hj' : j < k + 1 := by exact_mod_cast hj
          by_cases hjk : j = k
          · subst hjk; exact fun x => (hfd_J x).differentiableAt
          · have hjlt : (j : ℕ∞) < (k : ℕ∞) := by exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.mp hj') hjk
            exact (contDiff_iff_continuous_differentiable.mp hJ_cdk).2 j hjlt
  exact ⟨contDiff_infty.mpr fun k => (hind k).1, fun k x => (hind k).2 x⟩

/-- `Φfar ϱ d` is `C^∞` on all of `ℝ × ℝ`, with uniform derivative bounds on every horizontal strip `|v| ≤ R`. -/
lemma Φfar_contDiff_and_bound (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) :
    ContDiff ℝ ∞ (Φfar ϱ d) ∧
    ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
      ∃ C ≥ 0, ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (Φfar ϱ d) z‖ ≤ C := by
  obtain ⟨hK_cd, hK_bd⟩ := Kfar_contDiff_and_bound ϱ hd hd'
  let Ψ : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => Kfar ϱ d (p.2.1, p.2.2 * p.1)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    hK_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).mul contDiff_fst))
  have hΨ_bdd : ∀ k : ℕ, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun y => Ψ (θ, y)) z‖ ≤ C := fun k => by
    obtain ⟨CK, hCK_nn, hCK⟩ := hK_bd k
    refine ⟨CK, hCK_nn, fun θ hθ z => ?_⟩
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (θ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcomp : (fun y : ℝ × ℝ => Ψ (θ, y)) = Kfar ϱ d ∘ L := funext fun y => by
      simp [Ψ, L, mul_comm]
    rw [hcomp, L.iteratedFDeriv_comp_right (hK_cd.of_le (by simp)) z le_rfl]
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]; change max ‖w.1‖ ‖θ * w.2‖ ≤ max ‖w.1‖ ‖w.2‖
      rw [norm_mul]; simp only [Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (le_max_right _ _))
    have hprod_le : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hLn
    calc _ ≤ ‖iteratedFDeriv ℝ k (Kfar ϱ d) (L z)‖ * ∏ _ : Fin k, ‖L‖ :=
          (iteratedFDeriv ℝ k (Kfar ϱ d) (L z)).norm_compContinuousLinearMap_le _
      _ ≤ CK * 1 := mul_le_mul (hCK k le_rfl (L z)) hprod_le
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hCK_nn
      _ = CK := mul_one _
  have hI_cd := (contDiff_integral_unit_interval hΨ_cd hΨ_bdd).1
  have hΦ_eq : Φfar ϱ d = fun z => z.2 • ∫ θ in (0 : ℝ)..1, Ψ (θ, z) := funext (Φfar_eq_smul_integral ϱ d)
  have hΦ_cd : ContDiff ℝ ∞ (Φfar ϱ d) := by rw [hΦ_eq]; exact contDiff_snd.smul hI_cd
  refine ⟨hΦ_cd, fun m R hR => ?_⟩
  have hex : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ k (Φfar ϱ d) z‖ ≤ Ck := fun k => by
    have hK : IsCompact (Icc (-π) π ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
      ((hΦ_cd.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn)
    refine ⟨max C0 0, le_max_right _ _, fun z hz => ?_⟩
    set kx : ℤ := ⌊(z.1 + π) / (2 * π)⌋
    set sh : ℝ × ℝ := ((kx : ℝ) * (2 * π), 0)
    have hmem : z - sh ∈ Icc (-π) π ×ˢ Icc (-R) R := by
      have hf1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((z.1 + π) / (2 * π)))
      have hf2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((z.1 + π) / (2 * π)))
      exact ⟨⟨by simp [sh]; linarith, by simp [sh]; linarith⟩, by simpa [sh] using abs_le.mp hz⟩
    have hshift : (fun w : ℝ × ℝ => Φfar ϱ d (w + (-sh))) = Φfar ϱ d := funext fun w => by
      have hper1 : Function.Periodic (fun x => Φfar ϱ d (x, w.2)) (2 * π) := fun x => Φfar_per_fst ϱ d x w.2
      have ha := hper1.int_mul (-kx) w.1
      simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at ha
      have heq : w + (-sh) = (w.1 - (kx : ℝ) * (2 * π), w.2) := by ext <;> simp [sh, sub_eq_add_neg]
      rw [heq]; exact ha
    have hfd_eq : iteratedFDeriv ℝ k (Φfar ϱ d) z = iteratedFDeriv ℝ k (Φfar ϱ d) (z - sh) := by
      conv_lhs => rw [← hshift]
      rw [iteratedFDeriv_comp_add_right, ← sub_eq_add_neg]
    rw [hfd_eq]
    exact (hC0 (z - sh) hmem).trans (le_max_left _ _)
  choose Ck hCk using hex
  refine ⟨∑ k ∈ Finset.range (m + 1), Ck k, Finset.sum_nonneg fun k _ => (hCk k).1, fun k hk z hz => ?_⟩
  exact (hCk k).2 z hz |>.trans
    (Finset.single_le_sum (fun j _ => (hCk j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- Smooth globally-defined bump-difference kernel `Kbump ϱ d u v Δ`:
smooth on ALL of `ℝ³`, compactly supported in `[-d, d] × [-2d, 2d] × [-d/5, d/5]`, and for `|Δ| ≤ d/10`
equals `Gcut ϱ d (u, v + Δ) - Gcut ϱ d (u, v) - ϱ(u/d) * ϱ(v/d) * deltaKer u v Δ`! -/
def Kbump (ϱ : GevreyBump) (d u v Δ : ℝ) : ℝ :=
  torusBump.toFun (Δ / (d / 5)) *
    if |v| < 7 * d / 25 then 0
    else ϱ.toFun (u / d) * (ϱ.toFun ((v + Δ) / d) - ϱ.toFun (v / d)) / (2 * π * √(u ^ 2 + (v + Δ) ^ 2))

lemma Gcut_sub_eq_deltaKer_add_Kbump (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u v Δ : ℝ}
    (hΔ : |Δ| ≤ d / 10) :
    Gcut ϱ d (u, v + Δ) - Gcut ϱ d (u, v) =
      ϱ.toFun (u / d) * ϱ.toFun (v / d) * deltaKer u v Δ + Kbump ϱ d u v Δ := by
  have hχ : torusBump.toFun (Δ / (d / 5)) = 1 := by
    refine torusBump.one _ ?_
    rw [abs_div, abs_of_pos (by positivity : 0 < d / 5), div_le_iff₀ (by positivity)]
    linarith
  have hrpow : ∀ a : ℝ, 0 ≤ a → a ^ (-(1 / 2 : ℝ)) = (√a)⁻¹ := fun a ha => by
    rw [Real.rpow_neg ha, Real.sqrt_eq_rpow]
  unfold Gcut deltaKer Kbump
  dsimp only
  rw [hχ, one_mul, hrpow _ (by positivity), hrpow _ (by positivity)]
  split_ifs with hv
  · have hv1 : |v / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith
    have hv2 : |(v + Δ) / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      have htri := abs_add_le v Δ
      linarith
    rw [ϱ.one _ hv1, ϱ.one _ hv2]
    ring
  · ring

lemma Kbump_zero (ϱ : GevreyBump) (d u v : ℝ) : Kbump ϱ d u v 0 = 0 := by
  unfold Kbump; split_ifs <;> simp

lemma Kbump_eq_zero_of_support (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u v Δ : ℝ}
    (hsupp : d ≤ |u| ∨ 2 * d ≤ |v| ∨ d / 5 ≤ |Δ|) : Kbump ϱ d u v Δ = 0 := by
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  obtain ⟨rt, hrt, hzerot⟩ := torusBump.support
  unfold Kbump
  by_cases hΔ : d / 5 ≤ |Δ|
  · have h1 : rt ≤ |Δ / (d / 5)| := le_trans hrt.le (by
      rw [abs_div, abs_of_pos (by positivity : 0 < d / 5), le_div_iff₀ (by positivity), one_mul]; exact hΔ)
    rw [hzerot _ h1, zero_mul]
  · push Not at hΔ
    rcases hsupp with hu | hv2 | hΔ'
    · split_ifs
      · simp
      · have h1 : r ≤ |u / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hu)
        rw [hzero _ h1]; ring
    · split_ifs
      · simp
      · have h1 : r ≤ |v / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
        have h2 : r ≤ |(v + Δ) / d| := le_trans hr.le (by
          rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]
          have htri := abs_sub_abs_le_abs_sub v (-Δ)
          rw [abs_neg, sub_neg_eq_add] at htri
          linarith)
        rw [hzero _ h1, hzero _ h2]; ring
    · linarith

lemma Kbump_neg (ϱ : GevreyBump) (d u v Δ : ℝ) :
    Kbump ϱ d (-u) (-v) (-Δ) = Kbump ϱ d u v Δ := by
  unfold Kbump
  rw [show (-Δ) / (d / 5) = -(Δ / (d / 5)) by ring, torusBump.even, abs_neg]
  split_ifs with hv
  · rfl
  · have h1 : (-v + -Δ) / d = -((v + Δ) / d) := by ring
    have h2 : (-u) / d = -(u / d) := by ring
    have h3 : (-v) / d = -(v / d) := by ring
    rw [h1, h2, h3, ϱ.even, ϱ.even, ϱ.even, neg_sq, show (-v + -Δ) ^ 2 = (v + Δ) ^ 2 by ring]

lemma Kbump_refl_u (ϱ : GevreyBump) (d u v Δ : ℝ) :
    Kbump ϱ d (-u) v Δ = Kbump ϱ d u v Δ := by
  unfold Kbump
  split_ifs with hv
  · rfl
  · rw [show (-u) / d = -(u / d) by ring, ϱ.even, neg_sq]

/-- `Kbump ϱ d` is `C^∞` on ALL of `(ℝ × ℝ) × ℝ`! -/
lemma Kbump_contDiff (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2) := by
  obtain ⟨rt, hrt, hzerot⟩ := torusBump.support
  rw [contDiff_iff_contDiffAt]
  intro w₀
  by_cases hΔ : rt * (d / 5) < |w₀.2|
  · have hev : (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2) =ᶠ[𝓝 w₀] fun _ => (0 : ℝ) := by
      have ho : IsOpen {w : (ℝ × ℝ) × ℝ | rt * (d / 5) < |w.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [ho.mem_nhds hΔ] with w hw
      have h1 : rt ≤ |w.2 / (d / 5)| := by
        rw [abs_div, abs_of_pos (by positivity : 0 < d / 5), le_div_iff₀ (by positivity)]
        exact hw.le
      simp [Kbump, hzerot _ h1]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hΔ
    have hΔ_lt : |w₀.2| < d / 5 := by
      have : rt * (d / 5) < 1 * (d / 5) := mul_lt_mul_of_pos_right hrt (by positivity)
      linarith
    by_cases hv : |w₀.1.2| < 29 * d / 100
    · have hev : (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2) =ᶠ[𝓝 w₀] fun _ => (0 : ℝ) := by
        have ho : IsOpen {w : (ℝ × ℝ) × ℝ | |w.1.2| < 29 * d / 100 ∧ |w.2| < d / 5} :=
          (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const).inter
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
        filter_upwards [ho.mem_nhds ⟨hv, hΔ_lt⟩] with w hw
        unfold Kbump
        split_ifs with hlt
        · simp
        · have hv1 : |w.1.2 / d| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; linarith [hw.1]
          have hv2 : |(w.1.2 + w.2) / d| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
            have := abs_add_le w.1.2 w.2; linarith [hw.1, hw.2]
          rw [ϱ.one _ hv1, ϱ.one _ hv2]; ring
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hv
      have hev : (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2) =ᶠ[𝓝 w₀]
          fun w => torusBump.toFun (w.2 / (d / 5)) *
            (ϱ.toFun (w.1.1 / d) * (ϱ.toFun ((w.1.2 + w.2) / d) - ϱ.toFun (w.1.2 / d)) /
              (2 * π * √(w.1.1 ^ 2 + (w.1.2 + w.2) ^ 2))) := by
        have ho : IsOpen {w : (ℝ × ℝ) × ℝ | 7 * d / 25 < |w.1.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp continuous_fst))
        filter_upwards [ho.mem_nhds (by linarith : 7 * d / 25 < |w₀.1.2|)] with w hw
        unfold Kbump
        rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (not_lt.mpr hw.le))]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hu_cd : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.1) w₀ := (contDiff_fst.comp contDiff_fst).contDiffAt
      have hv_cd : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.1.2) w₀ := (contDiff_snd.comp contDiff_fst).contDiffAt
      have hΔ_cd : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => w.2) w₀ := contDiff_snd.contDiffAt
      have hχ_cd : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => torusBump.toFun (w.2 / (d / 5))) w₀ :=
        torusBump.smooth.contDiffAt.comp w₀ (hΔ_cd.div_const (d / 5))
      have hnum : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ =>
          ϱ.toFun (w.1.1 / d) * (ϱ.toFun ((w.1.2 + w.2) / d) - ϱ.toFun (w.1.2 / d))) w₀ :=
        (ϱ.smooth.contDiffAt.comp w₀ (hu_cd.div_const d)).mul
          ((ϱ.smooth.contDiffAt.comp w₀ ((hv_cd.add hΔ_cd).div_const d)).sub
            (ϱ.smooth.contDiffAt.comp w₀ (hv_cd.div_const d)))
      have hpos : 0 < w₀.1.1 ^ 2 + (w₀.1.2 + w₀.2) ^ 2 := by
        have htri := abs_sub_abs_le_abs_sub w₀.1.2 (-w₀.2)
        rw [abs_neg, sub_neg_eq_add] at htri
        have hvd : 9 * d / 100 < |w₀.1.2 + w₀.2| := by linarith
        have hsq : 0 < (w₀.1.2 + w₀.2) ^ 2 := by
          rw [← sq_abs]; exact sq_pos_of_pos (lt_trans (by positivity) hvd)
        nlinarith [sq_nonneg w₀.1.1]
      have hden : ContDiffAt ℝ ∞ (fun w : (ℝ × ℝ) × ℝ =>
          2 * π * √(w.1.1 ^ 2 + (w.1.2 + w.2) ^ 2)) w₀ :=
        contDiffAt_const.mul (((hu_cd.pow 2).add ((hv_cd.add hΔ_cd).pow 2)).sqrt hpos.ne')
      exact hχ_cd.mul (hnum.div hden (mul_ne_zero (by positivity) (Real.sqrt_pos.mpr hpos).ne'))

/-- Relating 1D `iteratedDeriv p (fun Δ => F (x, Δ)) t` to multivariable `iteratedFDeriv ℝ p F (x, t)`
for a globally `C^∞` function `F : E × ℝ → ℝ`. -/
lemma iteratedDeriv_snd_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (x : E) (t : ℝ) (p : ℕ) :
    iteratedDeriv p (fun Δ : ℝ => F (x, Δ)) t =
      iteratedFDeriv ℝ p F (x, t) (fun _ : Fin p => ((0 : E), (1 : ℝ))) := by
  let L : ℝ →L[ℝ] E × ℝ := ContinuousLinearMap.inr ℝ E ℝ
  have hcomp : (fun Δ : ℝ => F (x, Δ)) = (fun w : E × ℝ => F (w + (x, 0))) ∘ L := funext fun Δ => by
    simp [L]
  have htr : ContDiff ℝ p (fun w : E × ℝ => F (w + (x, 0))) :=
    (hF.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, L.iteratedFDeriv_comp_right htr t le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_comp_add_right]
  have heq : L t + (x, 0) = (x, t) := by ext <;> simp [L]
  rw [heq]; rfl

/-- `p`-th Taylor coefficient of `Kbump ϱ d u v Δ` at `Δ = 0`. -/
def kbKer (ϱ : GevreyBump) (d : ℝ) (p : ℕ) (u v : ℝ) : ℝ :=
  (p.factorial : ℝ)⁻¹ * iteratedDeriv p (fun Δ => Kbump ϱ d u v Δ) 0

/-- `n`-th Taylor remainder kernel of `Kbump ϱ d u v Δ`. -/
def kbRem (ϱ : GevreyBump) (d : ℝ) (n : ℕ) (u v Δ : ℝ) : ℝ :=
  (n.factorial : ℝ)⁻¹ *
    ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * iteratedDeriv (n + 1) (fun t => Kbump ϱ d u v t) (θ * Δ)

lemma Kbump_taylor_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (n : ℕ) (u v Δ : ℝ) :
    Kbump ϱ d u v Δ =
      ∑ p ∈ Finset.Icc 1 n, kbKer ϱ d p u v * Δ ^ p + kbRem ϱ d n u v Δ * Δ ^ (n + 1) := by
  have hcd := Kbump_contDiff ϱ hd
  have hf_at : ∀ t ∈ Icc (-|Δ|) |Δ|,
      ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun s => Kbump ϱ d u v s) t := fun t _ =>
    ((hcd.comp ((contDiff_const (c := (u, v))).prodMk contDiff_id)).contDiffAt).of_le (by simp)
  have htay := taylor_integral_rem (R := |Δ|) (abs_nonneg _) n hf_at le_rfl
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at htay
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one,
    iteratedDeriv_zero, Kbump_zero, zero_add] at htay
  unfold kbKer kbRem
  linarith

lemma kbKer_props (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (p : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => kbKer ϱ d p q.1 q.2) ∧
    (∀ u v, d ≤ |u| ∨ 2 * d ≤ |v| → kbKer ϱ d p u v = 0) ∧
    (∀ u v, kbKer ϱ d p (-u) (-v) = (-1 : ℝ) ^ p * kbKer ϱ d p u v) ∧
    (∀ u v, kbKer ϱ d p (-u) v = kbKer ϱ d p u v) ∧
    (∀ m : ℕ, ∃ C ≥ 0, ∀ k ≤ m, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => kbKer ϱ d p w.1 w.2) q‖ ≤ C) := by
  have hF_cd := Kbump_contDiff ϱ hd
  have hrew : (fun q : ℝ × ℝ => kbKer ϱ d p q.1 q.2) = fun q =>
      (p.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ p (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2) (q, 0)
          (fun _ : Fin p => ((0, 0), 1)) := funext fun q => by
    unfold kbKer
    congr 1
    exact iteratedDeriv_snd_eq_iteratedFDeriv hF_cd q 0 p
  have hcd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => kbKer ϱ d p q.1 q.2) := by
    rw [hrew]
    have hifd : ContDiff ℝ ∞ (iteratedFDeriv ℝ p (fun w : (ℝ × ℝ) × ℝ => Kbump ϱ d w.1.1 w.1.2 w.2)) :=
      hF_cd.iteratedFDeriv_right (m := ∞) (i := p) (by simp)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin p => (ℝ × ℝ) × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => (ℝ × ℝ) × ℝ) ℝ (fun _ => ((0, 0), 1))
    exact contDiff_const.mul (ev.contDiff.comp (hifd.comp (contDiff_id.prodMk contDiff_const)))
  have hsupp : ∀ u v, d ≤ |u| ∨ 2 * d ≤ |v| → kbKer ϱ d p u v = 0 := fun u v huv => by
    unfold kbKer
    have h0 : (fun Δ : ℝ => Kbump ϱ d u v Δ) = 0 := funext fun Δ =>
      Kbump_eq_zero_of_support ϱ hd (by rcases huv with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    rw [h0, iteratedDeriv_const_zero, mul_zero]
  have hneg : ∀ u v, kbKer ϱ d p (-u) (-v) = (-1 : ℝ) ^ p * kbKer ϱ d p u v := fun u v => by
    unfold kbKer
    have heq : (fun Δ : ℝ => Kbump ϱ d (-u) (-v) Δ) = fun Δ => Kbump ϱ d u v (-Δ) := funext fun Δ => by
      simpa only [neg_neg] using Kbump_neg ϱ d u v (-Δ)
    rw [heq]
    have hneg_id : ∀ (k : ℕ) (f : ℝ → ℝ) (t : ℝ),
        iteratedDeriv k (fun s => f (-s)) t = (-1 : ℝ) ^ k * iteratedDeriv k f (-t) := by
      intro k
      induction k with
      | zero => intro f t; simp [iteratedDeriv_zero]
      | succ k ih =>
          intro f t
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfun : iteratedDeriv k (fun s => f (-s)) = fun s => (-1 : ℝ) ^ k * iteratedDeriv k f (-s) :=
            funext (ih f)
          rw [hfun, deriv_const_mul_field]
          have hcn : deriv (fun s => iteratedDeriv k f (-s)) t = -deriv (iteratedDeriv k f) (-t) :=
            deriv_comp_neg (iteratedDeriv k f) t
          rw [hcn]
          ring
    rw [hneg_id p (fun s => Kbump ϱ d u v s) 0, neg_zero]
    ring
  have hrefl : ∀ u v, kbKer ϱ d p (-u) v = kbKer ϱ d p u v := fun u v => by
    unfold kbKer
    simp_rw [Kbump_refl_u]
  refine ⟨hcd, hsupp, hneg, hrefl, fun m => ?_⟩
  have hK : IsCompact (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)) := isCompact_Icc.prod isCompact_Icc
  have hex : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun w : ℝ × ℝ => kbKer ϱ d p w.1 w.2) q‖ ≤ Ck := fun k => by
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
      ((hcd.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn)
    refine ⟨max C0 0, le_max_right _ _, fun q => ?_⟩
    by_cases hq : q ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)
    · exact (hC0 q hq).trans (le_max_left _ _)
    · have hev : (fun w : ℝ × ℝ => kbKer ϱ d p w.1 w.2) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        have ho : IsOpen ((Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))ᶜ) :=
          (isClosed_Icc.prod isClosed_Icc).isOpen_compl
        filter_upwards [ho.mem_nhds hq] with w hw
        simp only [mem_compl_iff, mem_prod, mem_Icc, not_and_or, not_le] at hw
        refine hsupp w.1 w.2 ?_
        rcases hw with (h1 | h1) | (h2 | h2)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
        · right; rw [abs_of_pos (by linarith)]; linarith
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  choose Ck hCk using hex
  refine ⟨∑ k ∈ Finset.range (m + 1), Ck k, Finset.sum_nonneg fun k _ => (hCk k).1, fun k hk q => ?_⟩
  exact (hCk k).2 q |>.trans
    (Finset.single_le_sum (fun j _ => (hCk j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma kbRem_props (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℝ => kbRem ϱ d n w.1.1 w.1.2 w.2) ∧
    (∀ u v Δ, d ≤ |u| ∨ 2 * d ≤ |v| → kbRem ϱ d n u v Δ = 0) ∧
    (∀ u v Δ, kbRem ϱ d n (-u) (-v) (-Δ) = (-1 : ℝ) ^ (n + 1) * kbRem ϱ d n u v Δ) ∧
    (∀ u v Δ, kbRem ϱ d n (-u) v Δ = kbRem ϱ d n u v Δ) ∧
    (∀ m : ℕ, ∃ C ≥ 0, ∀ k ≤ m, ∀ w : (ℝ × ℝ) × ℝ,
      ‖iteratedFDeriv ℝ k (fun w' : (ℝ × ℝ) × ℝ => kbRem ϱ d n w'.1.1 w'.1.2 w'.2) w‖ ≤ C) := by
  have hF_cd := Kbump_contDiff ϱ hd
  let G : (ℝ × ℝ) × ℝ → ℝ := fun w =>
    iteratedFDeriv ℝ (n + 1) (fun z : (ℝ × ℝ) × ℝ => Kbump ϱ d z.1.1 z.1.2 z.2) w
      (fun _ : Fin (n + 1) => ((0, 0), 1))
  have hG_cd : ContDiff ℝ ∞ G := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => (ℝ × ℝ) × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => (ℝ × ℝ) × ℝ) ℝ (fun _ => ((0, 0), 1))
    exact ev.contDiff.comp (hF_cd.iteratedFDeriv_right (m := ∞) (i := n + 1) (by simp))
  have hG_supp : ∀ w : (ℝ × ℝ) × ℝ, d ≤ |w.1.1| ∨ 2 * d ≤ |w.1.2| ∨ d / 5 < |w.2| → G w = 0 := by
    intro w hsupp
    rw [show G w = iteratedDeriv (n + 1) (fun Δ => Kbump ϱ d w.1.1 w.1.2 Δ) w.2 from
      (iteratedDeriv_snd_eq_iteratedFDeriv hF_cd w.1 w.2 (n + 1)).symm]
    rcases hsupp with hu | hv | hΔ
    · have h0 : (fun Δ : ℝ => Kbump ϱ d w.1.1 w.1.2 Δ) = 0 := funext fun Δ =>
        Kbump_eq_zero_of_support ϱ hd (Or.inl hu)
      rw [h0, iteratedDeriv_const_zero]
    · have h0 : (fun Δ : ℝ => Kbump ϱ d w.1.1 w.1.2 Δ) = 0 := funext fun Δ =>
        Kbump_eq_zero_of_support ϱ hd (Or.inr (Or.inl hv))
      rw [h0, iteratedDeriv_const_zero]
    · have hev : (fun Δ : ℝ => Kbump ϱ d w.1.1 w.1.2 Δ) =ᶠ[𝓝 w.2] fun _ => (0 : ℝ) := by
        have ho : IsOpen {Δ : ℝ | d / 5 < |Δ|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [ho.mem_nhds hΔ] with Δ hΔ'
        exact Kbump_eq_zero_of_support ϱ hd (Or.inr (Or.inr hΔ'.le))
      rw [hev.iteratedDeriv_eq, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero]
  have hG_bdd : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ w : (ℝ × ℝ) × ℝ, ‖iteratedFDeriv ℝ k G w‖ ≤ Ck := fun k => by
    have hK : IsCompact ((Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)) ×ˢ Icc (-(d / 5)) (d / 5)) :=
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn
      ((hG_cd.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn)
    refine ⟨max C0 0, le_max_right _ _, fun w => ?_⟩
    by_cases hw : w ∈ (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)) ×ˢ Icc (-(d / 5)) (d / 5)
    · exact (hC0 w hw).trans (le_max_left _ _)
    · have hev : G =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        have ho : IsOpen (((Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)) ×ˢ Icc (-(d / 5)) (d / 5))ᶜ) :=
          ((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).isOpen_compl
        filter_upwards [ho.mem_nhds hw] with z hz
        simp only [mem_compl_iff, mem_prod, mem_Icc, not_and_or, not_le] at hz
        refine hG_supp z ?_
        rcases hz with ((h1 | h1) | (h2 | h2)) | (h3 | h3)
        · left; rw [abs_of_neg (by linarith)]; linarith
        · left; rw [abs_of_pos (by linarith)]; linarith
        · right; left; rw [abs_of_neg (by linarith)]; linarith
        · right; left; rw [abs_of_pos (by linarith)]; linarith
        · right; right; rw [abs_of_neg (by linarith)]; linarith
        · right; right; rw [abs_of_pos (by linarith)]; linarith
      rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
      cases k with
      | zero => simp
      | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp
  let Ψ : ℝ × ((ℝ × ℝ) × ℝ) → ℝ := fun p => (n.factorial : ℝ)⁻¹ * (1 - p.1) ^ n * G (p.2.1, p.1 * p.2.2)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    (contDiff_const.mul ((contDiff_const.sub contDiff_fst).pow n)).mul
      (hG_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.mul (contDiff_snd.comp contDiff_snd))))
  have hΨ_bdd : ∀ k : ℕ, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w : (ℝ × ℝ) × ℝ,
      ‖iteratedFDeriv ℝ k (fun z => Ψ (θ, z)) w‖ ≤ C := fun k => by
    obtain ⟨CG, hCG_nn, hCG⟩ := hG_bdd k
    refine ⟨CG, hCG_nn, fun θ hθ w => ?_⟩
    let L : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (θ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    have hcomp : (fun z : (ℝ × ℝ) × ℝ => Ψ (θ, z)) = ((n.factorial : ℝ)⁻¹ * (1 - θ) ^ n) • (G ∘ L) := rfl
    rw [hcomp, iteratedFDeriv_const_smul_apply ((hG_cd.comp L.contDiff).contDiffAt.of_le (by simp)),
      L.iteratedFDeriv_comp_right (hG_cd.of_le (by simp)) w le_rfl, norm_smul, Real.norm_eq_abs]
    have hcoef : |(n.factorial : ℝ)⁻¹ * (1 - θ) ^ n| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [hθ.2]) _))]
      have h1' : (n.factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n))
      have h2' : (1 - θ) ^ n ≤ 1 := pow_le_one₀ (by linarith [hθ.2]) (by linarith [hθ.1])
      nlinarith [pow_nonneg (show 0 ≤ 1 - θ by linarith [hθ.2]) n]
    have hLn : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]; change max ‖z.1‖ ‖θ * z.2‖ ≤ max ‖z.1‖ ‖z.2‖
      rw [norm_mul]; simp only [Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (le_max_right _ _))
    have hprod_le : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hLn
    have h1 : ‖(iteratedFDeriv ℝ k G (L w)).compContinuousLinearMap (fun _ => L)‖ ≤ CG := by
      calc _ ≤ ‖iteratedFDeriv ℝ k G (L w)‖ * ∏ _ : Fin k, ‖L‖ :=
            (iteratedFDeriv ℝ k G (L w)).norm_compContinuousLinearMap_le _
        _ ≤ CG * 1 := mul_le_mul (hCG (L w)) hprod_le
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hCG_nn
        _ = CG := mul_one _
    calc |(n.factorial : ℝ)⁻¹ * (1 - θ) ^ n| * _ ≤ 1 * CG := mul_le_mul hcoef h1 (norm_nonneg _) zero_le_one
      _ = CG := one_mul _
  obtain ⟨hJ_cd, hJ_fd⟩ := contDiff_integral_unit_interval hΨ_cd hΨ_bdd
  have hrem_eq : (fun w : (ℝ × ℝ) × ℝ => kbRem ϱ d n w.1.1 w.1.2 w.2) =
      fun w => ∫ θ in (0 : ℝ)..1, Ψ (θ, w) := funext fun w => by
    unfold kbRem
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 := iteratedDeriv_snd_eq_iteratedFDeriv hF_cd w.1 (θ * w.2) (n + 1)
    change (n.factorial : ℝ)⁻¹ * ((1 - θ) ^ n * iteratedDeriv (n + 1) (fun t => Kbump ϱ d w.1.1 w.1.2 t) (θ * w.2)) =
      (n.factorial : ℝ)⁻¹ * (1 - θ) ^ n * G (w.1, θ * w.2)
    rw [← mul_assoc]
    congr 1
  refine ⟨hrem_eq ▸ hJ_cd, ?_, ?_, ?_, fun m => ?_⟩
  · intro u v Δ huv
    have h0 : (fun t : ℝ => Kbump ϱ d u v t) = 0 := funext fun t =>
      Kbump_eq_zero_of_support ϱ hd (by rcases huv with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    have h0' : ∀ t : ℝ, iteratedDeriv (n + 1) (fun s => Kbump ϱ d u v s) t = 0 := fun t => by
      rw [h0, iteratedDeriv_const_zero]
    unfold kbRem
    simp_rw [h0', mul_zero, intervalIntegral.integral_zero, mul_zero]
  · intro u v Δ
    unfold kbRem
    have hneg_id : ∀ (k : ℕ) (f : ℝ → ℝ) (t : ℝ),
        iteratedDeriv k (fun s => f (-s)) t = (-1 : ℝ) ^ k * iteratedDeriv k f (-t) := by
      intro k
      induction k with
      | zero => intro f t; simp [iteratedDeriv_zero]
      | succ k ih =>
          intro f t
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfun : iteratedDeriv k (fun s => f (-s)) = fun s => (-1 : ℝ) ^ k * iteratedDeriv k f (-s) :=
            funext (ih f)
          rw [hfun, deriv_const_mul_field]
          have hcn : deriv (fun s => iteratedDeriv k f (-s)) t = -deriv (iteratedDeriv k f) (-t) :=
            deriv_comp_neg (iteratedDeriv k f) t
          rw [hcn]
          ring
    have heq : (fun t : ℝ => Kbump ϱ d (-u) (-v) t) = fun t => Kbump ϱ d u v (-t) := funext fun t => by
      simpa only [neg_neg] using Kbump_neg ϱ d u v (-t)
    simp_rw [heq, hneg_id (n + 1) (fun s => Kbump ϱ d u v s), mul_neg, neg_neg]
    have hpull : ∀ θ : ℝ, (1 - θ) ^ n * ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) (fun s => Kbump ϱ d u v s) (θ * Δ)) =
        (-1 : ℝ) ^ (n + 1) * ((1 - θ) ^ n * iteratedDeriv (n + 1) (fun s => Kbump ϱ d u v s) (θ * Δ)) := fun _ => by ring
    simp_rw [hpull, intervalIntegral.integral_const_mul]
    ring
  · intro u v Δ
    unfold kbRem
    simp_rw [Kbump_refl_u]
  · choose Ck hCk using hΨ_bdd
    refine ⟨∑ k ∈ Finset.range (m + 1), Ck k, Finset.sum_nonneg fun k _ => (hCk k).1, fun k hk w => ?_⟩
    rw [hrem_eq, hJ_fd k w]
    have hnorm : ‖∫ θ in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun z => Ψ (θ, z)) w‖ ≤ Ck k := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Ck k)
        (f := fun θ => iteratedFDeriv ℝ k (fun z => Ψ (θ, z)) w) fun θ hθ => by
          rw [uIoc_of_le zero_le_one] at hθ
          exact (hCk k).2 θ (Ioc_subset_Icc_self hθ) w
      simpa using h1
    exact hnorm.trans (Finset.single_le_sum (fun j _ => (hCk j).1) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-! ### Section 4: Near/Far Graph Velocity Formulas, `torusU_isSQGVelocity`, and `torus_mode_vel` -/

/-- Exact `Kd` formula for `graphScalarT P Z` on the graph `(q.1, q.2 + Z q)`:
reduces directly to `WaveStripTaylor.Vgraph_cut` on `stripOfTorus P`! -/
theorem Kd_graphScalarT_eq_Tcut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ} (hZ : SmoothBdd P Z) (hSmall : SmallZ P 1 M0 M1 Z) (hM0_d : M0 ≤ d / 4)
    (hper : PerX 1 Z) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    Kd ϱ d (graphScalarT P Z) (q.1, q.2 + Z q) =
      (Tcut ϱ d 1 P Z (fun r => P.p r.2) q,
       Tcut ϱ d 1 P Z (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) q) := by
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
  have hM0_hi : M0 ≤ (π - P.hi) / 2 := by linarith
  have hSmall_s : SmallZ (stripOfTorus P) 1 M0 M1 Z :=
    ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
  set z₀ : ℝ × ℝ := (q.1, q.2 + Z q)
  -- On the open ball `Metric.ball z₀ (d / 4)`, `nearPotential ϱ d (graphScalarT P Z) z` equals
  -- `c₀ * nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z + P.b π * ∫ y in cell, Gcut ϱ d y`!
  have hpot_ev : nearPotential ϱ d (graphScalarT P Z) =ᶠ[𝓝 z₀]
      fun z => (P.b 0 - P.b π) * nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z +
        P.b π * ∫ y in cell, Gcut ϱ d y := by
    obtain ⟨r, hr, hzero⟩ := ϱ.support
    filter_upwards [Metric.ball_mem_nhds z₀ (show 0 < d / 4 by positivity)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz2_lt : |z.2| < P.hi + d / 2 := by
      have ha : |z.2 - z₀.2| < d / 4 := lt_of_le_of_lt (norm_snd_le (z - z₀)) hz
      have hb : |Z q| ≤ d / 4 := (hSmall.bound0 q ⟨trivial, hq⟩).trans hM0_d
      have hq2 : |q.2| ≤ P.hi := hq.2
      have htri1 := abs_add_le (z.2 - z₀.2) z₀.2
      have htri2 := abs_add_le q.2 (Z q)
      have heq : z.2 = (z.2 - z₀.2) + z₀.2 := by ring
      rw [heq]; dsimp only [z₀] at htri1 ⊢; linarith
    -- Express both `nearPotential`s as integrals over `cell`!
    have hGsupp : ∀ y : ℝ × ℝ, y ∉ cell → Gcut ϱ d y = 0 := fun y hy =>
      Gcut_zero_of_not_mem_cell ϱ hd hd' hy
    have hnp_cell : ∀ f : ℝ × ℝ → ℝ, nearPotential ϱ d f z = ∫ y in cell, Gcut ϱ d y * f (z - y) := fun f => by
      unfold nearPotential
      have hch := MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d y * f (z - y)) volume z
      simp only [sub_sub_cancel] at hch
      rw [hch]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGsupp y hy, zero_mul]).symm
    rw [hnp_cell (graphScalarT P Z), hnp_cell (graphScalar (stripOfTorus P) Z)]
    have hGint : IntegrableOn (Gcut ϱ d) cell := integrableOn_Gcut_cell ϱ (d := d)
    have hcont_s : Continuous (graphScalar (stripOfTorus P) Z) :=
      WaveSaddle.graphScalar_continuous hS (SmallZ.toTightGraph_torus hP hSmall)
    have hbdd_s : ∃ Ms, ∀ w ∈ cell, ‖graphScalar (stripOfTorus P) Z (z - w)‖ ≤ Ms :=
      Repr.isCompact_cell.exists_bound_of_continuousOn
        (hcont_s.comp (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨Ms, hMs⟩ := hbdd_s
    have hi_s : IntegrableOn (fun y => Gcut ϱ d y * graphScalar (stripOfTorus P) Z (z - y)) cell := by
      refine (hGint.norm.const_mul (max Ms 0)).mono'
        (hGint.aestronglyMeasurable.mul (hcont_s.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      refine (ae_restrict_iff' Repr.measurableSet_cell).mpr (Eventually.of_forall fun y hy => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMs y hy).trans (le_max_left _ _)) (norm_nonneg _)
    have hsc1 : (P.b 0 - P.b π) * ∫ y in cell, Gcut ϱ d y * graphScalar (stripOfTorus P) Z (z - y) =
        ∫ y in cell, (P.b 0 - P.b π) * (Gcut ϱ d y * graphScalar (stripOfTorus P) Z (z - y)) :=
      (MeasureTheory.integral_const_mul (P.b 0 - P.b π) _).symm
    have hsc2 : P.b π * ∫ y in cell, Gcut ϱ d y = ∫ y in cell, P.b π * Gcut ϱ d y :=
      (MeasureTheory.integral_const_mul (P.b π) _).symm
    rw [hsc1, hsc2, ← MeasureTheory.integral_add (hi_s.const_mul _) (hGint.const_mul _)]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y hy => ?_
    by_cases hy2 : d ≤ |y.2|
    · have h0 : Gcut ϱ d y = 0 := by
        have hgt : r ≤ |y.2 / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hy2)
        simp [Gcut, hzero _ hgt]
      simp [h0]
    · push Not at hy2
      have hzy_lt : |(z - y).2| < π := by
        have htri := abs_sub z.2 y.2
        change |z.2 - y.2| < π
        linarith
      rw [graphScalarT_eq_stripOfTorus hP Z (abs_lt.mp hzy_lt)]
      ring
  have hKd_scale : Kd ϱ d (graphScalarT P Z) z₀ =
      (P.b 0 - P.b π) • Kd ϱ d (graphScalar (stripOfTorus P) Z) z₀ := by
    have hfd : fderiv ℝ (nearPotential ϱ d (graphScalarT P Z)) z₀ =
        (P.b 0 - P.b π) • fderiv ℝ (nearPotential ϱ d (graphScalar (stripOfTorus P) Z)) z₀ := by
      rw [hpot_ev.fderiv_eq]
      -- `fderiv` of `z ↦ c₀ * g z + const`!
      have hdiff_s : DifferentiableAt ℝ (nearPotential ϱ d (graphScalar (stripOfTorus P) Z)) z₀ := by
        -- From `Vgraph_cut` or `hasFDerivAt_nearPotential_c1`? Actually `graphScalar (stripOfTorus P) Z`
        -- is `C¹` and bounded on `ℝ²` (`Vgraph_cut` uses `Kd`, let's just check if `DifferentiableAt` is needed:
        -- `fderiv_add_const` doesn't even need `DifferentiableAt`, and `fderiv_const_mul_field` doesn't either?
        -- Actually `fderiv_const_mul` works for ANY `f` when `c₀ ≠ 0` via `DifferentiableAt` or `fderiv_const_smul`!)
        have h1 : DifferentiableAt ℝ (nearPotential ϱ d (graphScalarT P Z)) z₀ := by
          obtain ⟨hcd1, hper1⟩ := graphScalarT_c1 hP hSmall hper hM0_hi
          exact (hasFDerivAt_nearPotential_c1 ϱ hd hd' hcd1 hper1 z₀).differentiableAt
        have h2 : DifferentiableAt ℝ (fun z => (P.b 0 - P.b π) * nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z +
            P.b π * ∫ y in cell, Gcut ϱ d y) z₀ := h1.congr_of_eventuallyEq hpot_ev.symm
        have h3 : DifferentiableAt ℝ (fun z => (P.b 0 - P.b π) * nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z) z₀ := by
          have hsub := h2.fun_sub (differentiableAt_const (P.b π * ∫ y in cell, Gcut ϱ d y))
          refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
          dsimp only; ring
        have h4 : DifferentiableAt ℝ (fun z => (P.b 0 - P.b π)⁻¹ * ((P.b 0 - P.b π) *
            nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z)) z₀ := h3.const_mul _
        refine h4.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
      have hfd1 : fderiv ℝ (fun z => (P.b 0 - P.b π) * nearPotential ϱ d (graphScalar (stripOfTorus P) Z) z +
          P.b π * ∫ y in cell, Gcut ϱ d y) z₀ =
          fderiv ℝ ((P.b 0 - P.b π) • nearPotential ϱ d (graphScalar (stripOfTorus P) Z)) z₀ :=
        fderiv_add_const _
      rw [hfd1, fderiv_const_smul hdiff_s]
    unfold Kd
    rw [hfd]
    ext <;> simp [smul_apply, smul_eq_mul]
  rw [hKd_scale]
  -- Apply `Vgraph_cut` to `stripOfTorus P`!
  have hok_s : GraphOK (stripOfTorus P) Z := hSmall_s.toGraphOK hS one_pos
  have hZ_s : SmoothBdd (stripOfTorus P) Z := hZ
  have hvcut := Vgraph_cut ϱ (stripOfTorus P) hS d 1 hd one_pos Z hZ_s hok_s q hq
  unfold graphVel at hvcut
  have hphys_eq : physScalar (stripOfTorus P) 1 Z = graphScalar (stripOfTorus P) Z := by
    funext w; unfold physScalar; simp only [one_mul]
  rw [hphys_eq, div_one, one_mul] at hvcut
  change Kd ϱ d (graphScalar (stripOfTorus P) Z) z₀ = _ at hvcut
  rw [hvcut]
  -- Now use `c₀ * Tcut ϱ d 1 (stripOfTorus P) Z f q = Tcut ϱ d 1 P Z (c₀ * f) q` and `c₀ * (stripOfTorus P).p = P.p`!
  have hTcut_scale : ∀ f : ℝ × ℝ → ℝ,
      (P.b 0 - P.b π) * Tcut ϱ d 1 (stripOfTorus P) Z f q = Tcut ϱ d 1 P Z (fun r => (P.b 0 - P.b π) * f r) q := fun f => by
    unfold Tcut
    rw [stripOfTorus_E, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
    ring
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, hTcut_scale]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' =>
      setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => ?_)
    dsimp only
    have hr_pi : |y'| ≤ π := le_of_lt (lt_of_le_of_lt hy'.2 hP.hi_lt_pi)
    rw [stripOfTorus_p hP hr_pi, mul_div_cancel₀ _ hc0.ne']
  · simp only [Prod.smul_snd, smul_eq_mul, hTcut_scale]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' =>
      setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => ?_)
    dsimp only
    have hr_pi : |y'| ≤ π := le_of_lt (lt_of_le_of_lt hy'.2 hP.hi_lt_pi)
    rw [stripOfTorus_p hP hr_pi]
    field_simp [hc0.ne']

/-- Exact far-velocity integral formula on the graph `(q.1, q.2 + Z q)`:
depends ONLY on the height difference `Z q - Z (x', y')` inside the smooth kernel `Φfar ϱ d`! -/
theorem u_far_graphScalarT_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hM0_hi : M0 ≤ (π - P.hi) / 2)
    (hper : PerX 1 Z) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    ∫ y in cell, graphScalarT P Z ((q.1, q.2 + Z q) - y) • farKernel ϱ d y =
      - ∫ x' in (-π)..π, ∫ y' in P.E,
          P.p y' • Φfar ϱ d (q.1 - x', q.2 - y' + (Z q - Z (x', y'))) := by
  obtain ⟨hf_c1, hf_per⟩ := graphScalarT_c1 hP hSmall hper hM0_hi
  obtain ⟨hK_cd, _⟩ := Kfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  set z : ℝ × ℝ := (q.1, q.2 + Z q)
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  -- Step 1: Replace `farKernel` by `Kfar` on `cell` and change variables `w = z - y` using `Periodic2`!
  have hstep1 : ∫ y in cell, graphScalarT P Z (z - y) • farKernel ϱ d y =
      ∫ x' in (-π)..π, ∫ Y in (-π)..π, graphScalarT P Z (x', Y) • Kfar ϱ d (z.1 - x', z.2 - Y) := by
    have h1 : ∫ y in cell, graphScalarT P Z (z - y) • farKernel ϱ d y =
        ∫ y in cell, graphScalarT P Z (z - y) • Kfar ϱ d y :=
      setIntegral_congr_fun Repr.measurableSet_cell fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd hd' hy]
    rw [h1]
    have hcont : Continuous (fun y : ℝ × ℝ => graphScalarT P Z (z - y) • Kfar ϱ d y) :=
      (hf_c1.continuous.comp (continuous_const.sub continuous_id)).smul hK_cd.continuous
    have hcell_eq : (∫ y in cell, graphScalarT P Z (z - y) • Kfar ϱ d y) =
        ∫ u in (-π)..π, ∫ v in (-π)..π, graphScalarT P Z (z.1 - u, z.2 - v) • Kfar ϱ d (u, v) := by
      have hi : IntegrableOn (fun y : ℝ × ℝ => graphScalarT P Z (z - y) • Kfar ϱ d y)
          (Icc (-π) π ×ˢ Icc (-π) π) :=
        hcont.continuousOn.integrableOn_compact Repr.isCompact_cell
      rw [show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict])]
      simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      rfl
    rw [hcell_eq]
    let F : ℝ → ℝ → ℝ × ℝ := fun x y => graphScalarT P Z (x, y) • Kfar ϱ d (z.1 - x, z.2 - y)
    have hper_F1 : ∀ x y : ℝ, F (x + 2 * π) y = F x y := fun x y => by
      dsimp only [F]
      have hK : Kfar ϱ d (z.1 - (x + 2 * π), z.2 - y) = Kfar ϱ d (z.1 - x, z.2 - y) := by
        have h1 : z.1 - (x + 2 * π) = (z.1 - x) - 2 * π := by ring
        rw [h1]
        have h2 := (Kfar_periodic2 ϱ d ((z.1 - x) - 2 * π) (z.2 - y)).1
        rw [sub_add_cancel] at h2
        exact h2.symm
      rw [(hf_per x y).1, hK]
    have hper_F2 : ∀ x y : ℝ, F x (y + 2 * π) = F x y := fun x y => by
      dsimp only [F]
      have hK : Kfar ϱ d (z.1 - x, z.2 - (y + 2 * π)) = Kfar ϱ d (z.1 - x, z.2 - y) := by
        have h1 : z.2 - (y + 2 * π) = (z.2 - y) - 2 * π := by ring
        rw [h1]
        have h2 := (Kfar_periodic2 ϱ d (z.1 - x) ((z.2 - y) - 2 * π)).2
        rw [sub_add_cancel] at h2
        exact h2.symm
      rw [(hf_per x y).2, hK]
    have hinner : ∀ u : ℝ, ∫ v in (-π)..π, graphScalarT P Z (z.1 - u, z.2 - v) • Kfar ϱ d (u, v) =
        ∫ Y in (-π)..π, F (z.1 - u) Y := fun u => by
      have hrew : (fun v : ℝ => graphScalarT P Z (z.1 - u, z.2 - v) • Kfar ϱ d (u, v)) =
          fun v => F (z.1 - u) (z.2 - v) := funext fun v => by
        dsimp only [F]; rw [sub_sub_cancel, sub_sub_cancel]
      rw [hrew, intervalIntegral.integral_comp_sub_left (F (z.1 - u)) z.2]
      have hper_Y : Function.Periodic (F (z.1 - u)) (2 * π) := hper_F2 (z.1 - u)
      have hsh := hper_Y.intervalIntegral_add_eq (z.2 - π) (-π)
      simpa only [show z.2 - π + 2 * π = z.2 - -π by ring, show -π + 2 * π = π by ring] using hsh
    simp_rw [hinner]
    rw [intervalIntegral.integral_comp_sub_left (fun x' => ∫ Y in (-π)..π, F x' Y) z.1]
    have hper_x : Function.Periodic (fun x' => ∫ Y in (-π)..π, F x' Y) (2 * π) := fun x' =>
      intervalIntegral.integral_congr fun Y _ => hper_F1 x' Y
    have hshx := hper_x.intervalIntegral_add_eq (z.1 - π) (-π)
    simpa only [show z.1 - π + 2 * π = z.1 - -π by ring, show -π + 2 * π = π by ring] using hshx
  rw [hstep1]
  -- Step 2: For each `x'`, split `θ(x', Y) = (θ(x', Y) - P.b Y) + P.b Y` and integrate in `Y`!
  have hinner_split : ∀ x' : ℝ,
      ∫ Y in (-π)..π, graphScalarT P Z (x', Y) • Kfar ϱ d (z.1 - x', z.2 - Y) =
        P.b π • (Φfar ϱ d (z.1 - x', z.2 + π) - Φfar ϱ d (z.1 - x', z.2 - π)) -
          ∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y'))) := fun x' => by
    have hc_θ : Continuous (fun Y => graphScalarT P Z (x', Y)) :=
      hf_c1.continuous.comp (continuous_const.prodMk continuous_id)
    have hc_b : Continuous P.b := hP.b_smooth.continuous
    have hc_K : Continuous (fun Y => Kfar ϱ d (z.1 - x', z.2 - Y)) :=
      hK_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    have hsplit : (∫ Y in (-π)..π, graphScalarT P Z (x', Y) • Kfar ϱ d (z.1 - x', z.2 - Y)) =
        (∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) • Kfar ϱ d (z.1 - x', z.2 - Y)) +
        (∫ Y in (-π)..π, P.b Y • Kfar ϱ d (z.1 - x', z.2 - Y)) := by
      have hi1 : IntervalIntegrable (fun Y => (graphScalarT P Z (x', Y) - P.b Y) • Kfar ϱ d (z.1 - x', z.2 - Y))
          volume (-π) π := ((hc_θ.sub hc_b).smul hc_K).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun Y => P.b Y • Kfar ϱ d (z.1 - x', z.2 - Y))
          volume (-π) π := (hc_b.smul hc_K).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun Y _ => by rw [← add_smul, sub_add_cancel]
    rw [hsplit]
    -- Part A: `∫ Y in (-π)..π, (θ(x', Y) - P.b Y) • Kfar(z.1 - x', z.2 - Y)` via `integral_mul_graphScalarT_sub_b`!
    have hpartA : ∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) • Kfar ϱ d (z.1 - x', z.2 - Y) =
        ∫ y' in P.E, P.p y' • (Φfar ϱ d (z.1 - x', z.2 - y') -
          Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) := by
      have hftc_s : ∀ y' : ℝ, ∫ s in y'..(y' + Z (x', y')), Kfar ϱ d (z.1 - x', z.2 - s) =
          Φfar ϱ d (z.1 - x', z.2 - y') - Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y'))) := fun y' => by
        have hder : ∀ s ∈ uIcc y' (y' + Z (x', y')),
            HasDerivAt (fun t => -Φfar ϱ d (z.1 - x', z.2 - t)) (Kfar ϱ d (z.1 - x', z.2 - s)) s := fun s _ => by
          have h1 := (hasDerivAt_Φfar_snd ϱ hd hd' (z.1 - x') (z.2 - s)).hasFDerivAt
          have h2 : HasFDerivAt (fun t : ℝ => z.2 - t) (-ContinuousLinearMap.id ℝ ℝ) s := by
            simpa only [zero_sub, id_eq] using (hasFDerivAt_const z.2 s).fun_sub (hasFDerivAt_id s)
          have hcomp := (h1.comp s h2).hasDerivAt.fun_neg
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, neg_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul,
            neg_neg] using hcomp
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc_K.intervalIntegrable (μ := volume) _ _)
        rw [hftc, show z.2 - (y' + Z (x', y')) = q.2 - y' + (Z q - Z (x', y')) by dsimp only [z]; ring]
        abel
      have hint_A : IntegrableOn (fun y' => P.p y' • (Φfar ϱ d (z.1 - x', z.2 - y') -
          Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y'))))) P.E := by
        have hE_comp : IsCompact P.E := by
          rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
        have hc_p : ContinuousOn P.p P.E := by
          refine (ContinuousOn.congr (f := WaveZ1.torusP P) ?_ fun y' hy' => (WaveZ1.torusP_eq_p_on_Icc hP
            ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi], by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm)
          have htp_cd : Continuous (WaveZ1.torusP P) := by
            have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
            rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
          exact htp_cd.continuousOn
        have hc_Z : ContinuousOn (fun y' => Z (x', y')) P.E :=
          hSmall.bound1.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨trivial, hy'⟩
        have hc_Φ1 : ContinuousOn (fun y' => Φfar ϱ d (z.1 - x', z.2 - y')) P.E :=
          (hΦ_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn
        have hc_Φ2 : ContinuousOn (fun y' => Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) P.E :=
          hΦ_cd.continuous.comp_continuousOn (continuousOn_const.prodMk
            ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.sub hc_Z)))
        exact (hc_p.smul (hc_Φ1.sub hc_Φ2)).integrableOn_compact hE_comp
      have hi_diff : IntervalIntegrable (fun Y => (graphScalarT P Z (x', Y) - P.b Y) • Kfar ϱ d (z.1 - x', z.2 - Y))
          volume (-π) π := ((hc_θ.sub hc_b).smul hc_K).intervalIntegrable _ _
      ext
      · have hL := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi_diff
        have hR := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_A
        simp only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] at hL hR
        rw [← hL, ← hR]
        have h1 := integral_mul_graphScalarT_sub_b hP hSmall hM0_hi x'
          (F := fun Y => (Kfar ϱ d (z.1 - x', z.2 - Y)).1) (continuous_fst.comp hc_K).continuousOn
        have hcomm : (∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) * (Kfar ϱ d (z.1 - x', z.2 - Y)).1) =
            ∫ Y in (-π)..π, (Kfar ϱ d (z.1 - x', z.2 - Y)).1 * (graphScalarT P Z (x', Y) - P.b Y) :=
          intervalIntegral.integral_congr fun _ _ => mul_comm _ _
        rw [hcomm, h1]
        refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
        congr 1
        have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm (hc_K.intervalIntegrable (μ := volume) y' (y' + Z (x', y')))
        simpa only [ContinuousLinearMap.coe_fst', hftc_s y'] using h2
      · have hL := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi_diff
        have hR := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_A
        simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] at hL hR
        rw [← hL, ← hR]
        have h1 := integral_mul_graphScalarT_sub_b hP hSmall hM0_hi x'
          (F := fun Y => (Kfar ϱ d (z.1 - x', z.2 - Y)).2) (continuous_snd.comp hc_K).continuousOn
        have hcomm : (∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) * (Kfar ϱ d (z.1 - x', z.2 - Y)).2) =
            ∫ Y in (-π)..π, (Kfar ϱ d (z.1 - x', z.2 - Y)).2 * (graphScalarT P Z (x', Y) - P.b Y) :=
          intervalIntegral.integral_congr fun _ _ => mul_comm _ _
        rw [hcomm, h1]
        refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
        congr 1
        have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm (hc_K.intervalIntegrable (μ := volume) y' (y' + Z (x', y')))
        simpa only [ContinuousLinearMap.coe_snd', hftc_s y'] using h2
    -- Part B: IBP on `∫ Y in (-π)..π, P.b Y • Kfar(z.1 - x', z.2 - Y)`!
    have hpartB : ∫ Y in (-π)..π, P.b Y • Kfar ϱ d (z.1 - x', z.2 - Y) =
        P.b π • (Φfar ϱ d (z.1 - x', z.2 + π) - Φfar ϱ d (z.1 - x', z.2 - π)) -
          ∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', z.2 - y') := by
      have htp_cont : Continuous (WaveZ1.torusP P) := by
        have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
        rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
      have hc_Φ : Continuous (fun Y => Φfar ϱ d (z.1 - x', z.2 - Y)) :=
        hΦ_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
      have hder : ∀ Y ∈ uIcc (-π) π,
          HasDerivAt (fun t => P.b t • (-Φfar ϱ d (z.1 - x', z.2 - t)))
            (P.b Y • Kfar ϱ d (z.1 - x', z.2 - Y) + WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y)) Y := fun Y _ => by
        have hb_der : HasDerivAt P.b (-WaveZ1.torusP P Y) Y := by
          have h1 := (hP.b_smooth.differentiable (by simp) Y).hasDerivAt
          have h2 := WaveZ1.torusP_eq_neg_deriv_b hP Y
          have h3 : deriv P.b Y = -WaveZ1.torusP P Y := by linarith
          rwa [h3] at h1
        have hΦ_der : HasDerivAt (fun t => -Φfar ϱ d (z.1 - x', z.2 - t)) (Kfar ϱ d (z.1 - x', z.2 - Y)) Y := by
          have h1 := (hasDerivAt_Φfar_snd ϱ hd hd' (z.1 - x') (z.2 - Y)).hasFDerivAt
          have h2 : HasFDerivAt (fun t : ℝ => z.2 - t) (-ContinuousLinearMap.id ℝ ℝ) Y := by
            simpa only [zero_sub, id_eq] using (hasFDerivAt_const z.2 Y).fun_sub (hasFDerivAt_id Y)
          have hcomp := (h1.comp Y h2).hasDerivAt.fun_neg
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, neg_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul,
            neg_neg] using hcomp
        have hsm := hb_der.smul hΦ_der
        refine hsm.congr_deriv ?_
        simp only [neg_smul, smul_neg, neg_neg, add_comm]
      have hiB1 : IntervalIntegrable (fun Y => P.b Y • Kfar ϱ d (z.1 - x', z.2 - Y)) volume (-π) π :=
        (hc_b.smul hc_K).intervalIntegrable _ _
      have hiB2 : IntervalIntegrable (fun Y => WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y)) volume (-π) π :=
        (htp_cont.smul hc_Φ).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hiB1.add hiB2)
      rw [intervalIntegral.integral_add hiB1 hiB2] at hftc
      have hE_int : ∫ Y in (-π)..π, WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y) =
          ∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', z.2 - y') := by
        rw [intervalIntegral.integral_of_le hpi_le]
        have hsub : P.E ⊆ Ioc (-π) π := fun y hy => by
          have := abs_le.mp hy.2; exact ⟨by linarith [hP.hi_lt_pi], by linarith [hP.hi_lt_pi]⟩
        have h1 : ∫ Y in Ioc (-π) π, WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y) =
            ∫ Y in P.E, WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y) := by
          refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (f := fun Y => WaveZ1.torusP P Y • Φfar ϱ d (z.1 - x', z.2 - Y))
            measurableSet_Ioc.nullMeasurableSet hsub ?_
          refine Eventually.of_forall fun Y hY => ?_
          have hY_cc : Y ∈ Icc (-π) π := Ioc_subset_Icc_self hY.1
          rw [WaveZ1.torusP_eq_p_on_Icc hP hY_cc]
          have hp0 : P.p Y = 0 := by
            unfold Profile.p
            have hnot : |Y| ∉ Ioo P.lo P.hi := fun h => hY.2 ⟨h.1.le, h.2.le⟩
            have hφ0 : P.φ Y = 0 := by
              rcases le_or_gt 0 Y with h0 | h0
              · rw [abs_of_nonneg h0] at hnot
                exact hP.φ_zero Y ⟨h0, hY_cc.2⟩ hnot
              · rw [abs_of_neg h0] at hnot
                rw [← hP.φ_even]
                exact hP.φ_zero (-Y) ⟨by linarith, by linarith [hY_cc.1]⟩ hnot
            simp [hφ0]
          rw [hp0, zero_smul]
        rw [h1]
        refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => ?_
        rw [WaveZ1.torusP_eq_p_on_Icc hP (Ioc_subset_Icc_self (hsub hy'))]
      rw [hE_int, torus_b_even hP π, show z.2 - -π = z.2 + π by ring] at hftc
      have hb_eq : P.b π • -Φfar ϱ d (z.1 - x', z.2 - π) - P.b π • -Φfar ϱ d (z.1 - x', z.2 + π) =
          P.b π • (Φfar ϱ d (z.1 - x', z.2 + π) - Φfar ϱ d (z.1 - x', z.2 - π)) := by
        simp only [smul_neg, smul_sub]; abel
      rw [hb_eq] at hftc
      exact eq_sub_of_add_eq hftc
    rw [hpartA, hpartB]
    have hi1 : IntegrableOn (fun y' => P.p y' • Φfar ϱ d (z.1 - x', z.2 - y')) P.E := by
      have hE_comp : IsCompact P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
      have htp_cont : Continuous (WaveZ1.torusP P) := by
        have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
        rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
      have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y' hy' =>
        (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
          by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm
      exact (hc_p.smul (hΦ_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact hE_comp
    have hi2 : IntegrableOn (fun y' => P.p y' • Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) P.E := by
      have hE_comp : IsCompact P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
      have htp_cont : Continuous (WaveZ1.torusP P) := by
        have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
        rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
      have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y' hy' =>
        (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
          by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm
      have hc_Z : ContinuousOn (fun y' => Z (x', y')) P.E :=
        hSmall.bound1.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨trivial, hy'⟩
      have hc_Φ2 : ContinuousOn (fun y' => Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) P.E :=
        hΦ_cd.continuous.comp_continuousOn (continuousOn_const.prodMk
          ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.sub hc_Z)))
      exact (hc_p.smul hc_Φ2).integrableOn_compact hE_comp
    have hsub_int : ∫ y' in P.E, P.p y' • (Φfar ϱ d (z.1 - x', z.2 - y') -
          Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) =
        (∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', z.2 - y')) -
          ∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y'))) := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun _ _ => smul_sub _ _ _
    rw [hsub_int]
    abel
  simp_rw [hinner_split]
  -- Step 3: The boundary term integrates to `0` over `x' ∈ [-π, π]` by `Kfar_odd` + `Kfar_periodic2`!
  have hbdy_cont : Continuous (fun x' => P.b π • (Φfar ϱ d (z.1 - x', z.2 + π) - Φfar ϱ d (z.1 - x', z.2 - π))) := by
    have h1 : Continuous (fun x' : ℝ => Φfar ϱ d (z.1 - x', z.2 + π)) :=
      hΦ_cd.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    have h2 : Continuous (fun x' : ℝ => Φfar ϱ d (z.1 - x', z.2 - π)) :=
      hΦ_cd.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    exact (h1.fun_sub h2).const_smul (P.b π)
  have hmain_cont : Continuous (fun x' => ∫ y' in P.E, P.p y' • Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) := by
    have hE_comp : IsCompact P.E := by
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
    have htp_cont : Continuous (WaveZ1.torusP P) := by
      have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
      rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
    obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn htp_cont.continuousOn
    obtain ⟨CΦ, hCΦ_nn, hCΦ⟩ := (Φfar_contDiff_and_bound ϱ hd hd').2 0 (|q.2| + P.hi + 2 * M0)
      (by linarith [abs_nonneg q.2, hP.lo_pos, hP.lo_lt_hi, hSmall.M0_nonneg])
    refine continuous_of_dominated (bound := fun _ => max Mp 0 * CΦ) ?_ ?_
      (integrableOn_const hE_comp.measure_lt_top.ne) ?_
    · intro x'
      have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y' hy' =>
        (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
          by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm
      have hc_Z : ContinuousOn (fun y' => Z (x', y')) P.E :=
        hSmall.bound1.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun y' hy' => ⟨trivial, hy'⟩
      have hc_Φ : ContinuousOn (fun y' => Φfar ϱ d (z.1 - x', q.2 - y' + (Z q - Z (x', y')))) P.E :=
        hΦ_cd.continuous.comp_continuousOn (continuousOn_const.prodMk
          ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.sub hc_Z)))
      exact (hc_p.smul hc_Φ).aestronglyMeasurable (measurableSet_E hP.lo_pos)
    · intro x'
      refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
      have hp_le : |P.p y'| ≤ max Mp 0 := by
        rw [← WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
          by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩]
        exact (hMp y' hy').trans (le_max_left _ _)
      have harg_le : |q.2 - y' + (Z q - Z (x', y'))| ≤ |q.2| + P.hi + 2 * M0 := by
        have h1 : |y'| ≤ P.hi := hy'.2
        have h2 : |Z q| ≤ M0 := hSmall.bound0 q ⟨trivial, hq⟩
        have h3 : |Z (x', y')| ≤ M0 := hSmall.bound0 (x', y') ⟨trivial, hy'⟩
        have t1 := abs_add_le (q.2 - y') (Z q - Z (x', y'))
        have t2 := abs_sub q.2 y'
        have t3 := abs_sub (Z q) (Z (x', y'))
        linarith
      have hΦ0 := hCΦ 0 le_rfl (z.1 - x', q.2 - y' + (Z q - Z (x', y'))) harg_le
      rw [norm_iteratedFDeriv_zero] at hΦ0
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hp_le hΦ0 (norm_nonneg _) (le_max_right _ _)
    · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
      have hc_Z : Continuous (fun x' => Z (x', y')) :=
        hSmall.bound1.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x' => ⟨trivial, hy'⟩
      exact (hΦ_cd.continuous.comp
        ((continuous_const.fun_sub continuous_id).prodMk
          (continuous_const.fun_add (continuous_const.fun_sub hc_Z)))).const_smul (P.p y')
  have hbdy_zero : ∫ x' in (-π)..π, P.b π • (Φfar ϱ d (z.1 - x', z.2 + π) - Φfar ϱ d (z.1 - x', z.2 - π)) = 0 := by
    have hdiff : ∀ u : ℝ, Φfar ϱ d (u, z.2 + π) - Φfar ϱ d (u, z.2 - π) = ∫ s in (-π)..π, Kfar ϱ d (u, s) := fun u => by
      have hc : Continuous (fun s => Kfar ϱ d (u, s)) :=
        hK_cd.continuous.comp (continuous_const.prodMk continuous_id)
      unfold Φfar
      have heq : (∫ s in (0 : ℝ)..(z.2 + π), Kfar ϱ d (u, s)) - ∫ s in (0 : ℝ)..(z.2 - π), Kfar ϱ d (u, s) =
          ∫ s in (z.2 - π)..(z.2 + π), Kfar ϱ d (u, s) := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) 0 (z.2 - π)) (hc.intervalIntegrable (μ := volume) (z.2 - π) (z.2 + π))
        exact (eq_sub_of_add_eq' this).symm
      rw [heq]
      have hper : Function.Periodic (fun s => Kfar ϱ d (u, s)) (2 * π) := fun s => (Kfar_periodic2 ϱ d u s).2
      have hsh := hper.intervalIntegral_add_eq (z.2 - π) (-π)
      simpa only [show z.2 - π + 2 * π = z.2 + π by ring, show -π + 2 * π = π by ring] using hsh
    simp_rw [hdiff, intervalIntegral.integral_smul]
    -- `∫ x' in (-π)..π, ∫ s in (-π)..π, Kfar ϱ d (z.1 - x', s) = 0` by periodicity in `u = z.1 - x'` + `Kfar_odd`!
    have hinner_per : Function.Periodic (fun u => ∫ s in (-π)..π, Kfar ϱ d (u, s)) (2 * π) := fun u =>
      intervalIntegral.integral_congr fun s _ => (Kfar_periodic2 ϱ d u s).1
    have hch := intervalIntegral.integral_comp_sub_left (fun u => ∫ s in (-π)..π, Kfar ϱ d (u, s)) z.1 (a := -π) (b := π)
    rw [hch]
    have hsh := hinner_per.intervalIntegral_add_eq (z.1 - π) (-π)
    have hsh' : ∫ u in (z.1 - π)..(z.1 - -π), ∫ s in (-π)..π, Kfar ϱ d (u, s) =
        ∫ u in (-π)..π, ∫ s in (-π)..π, Kfar ϱ d (u, s) := by
      simpa only [show z.1 - π + 2 * π = z.1 - -π by ring, show -π + 2 * π = π by ring] using hsh
    rw [hsh']
    have hodd_int : ∫ u in (-π)..π, ∫ s in (-π)..π, Kfar ϱ d (u, s) = 0 := by
      have hneg1 := intervalIntegral.integral_comp_neg (fun u => ∫ s in (-π)..π, Kfar ϱ d (u, s)) (a := -π) (b := π)
      simp only [neg_neg] at hneg1
      have hflip : ∀ u : ℝ, ∫ s in (-π)..π, Kfar ϱ d (-u, s) = -(∫ s in (-π)..π, Kfar ϱ d (u, s)) := fun u => by
        have hneg2 := intervalIntegral.integral_comp_neg (fun s => Kfar ϱ d (-u, s)) (a := -π) (b := π)
        simp only [neg_neg] at hneg2
        rw [← hneg2]
        have hpt : ∀ s : ℝ, Kfar ϱ d (-u, -s) = -Kfar ϱ d (u, s) := fun s => by
          simpa only [Prod.neg_mk] using Kfar_odd ϱ hd hd' (u, s)
        simp_rw [hpt, intervalIntegral.integral_neg]
      simp_rw [hflip, intervalIntegral.integral_neg] at hneg1
      ext
      · have h1 := congrArg Prod.fst hneg1; simp only [Prod.fst_neg, Prod.fst_zero] at h1 ⊢; linarith
      · have h2 := congrArg Prod.snd hneg1; simp only [Prod.snd_neg, Prod.snd_zero] at h2 ⊢; linarith
    rw [hodd_int, smul_zero]
  rw [intervalIntegral.integral_sub (hbdy_cont.intervalIntegrable _ _) (hmain_cont.intervalIntegrable _ _),
    hbdy_zero, zero_sub]

/-- Every `C¹` `Periodic2` scalar has a unique SQG velocity, given explicitly by the near+far
splitting `Kd ϱ d f + ∫_{cell} f(z - y) • farKernel ϱ d y`. -/
theorem exists_isSQGVelocity_c1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : Periodic2 f) :
    IsSQGVelocity f (fun z => Kd ϱ d f z + ∫ y in cell, f (z - y) • farKernel ϱ d y) := by
  let u : ℝ × ℝ → ℝ × ℝ := fun z => Kd ϱ d f z + ∫ y in cell, f (z - y) • farKernel ϱ d y
  obtain ⟨hKd_cont, hKd_per, hKd_moll⟩ := Kd_c1_continuous_and_mollify ϱ hd hd' hf hper
  obtain ⟨hKfar_cd, hKfar_bd⟩ := Kfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨CK, hCK_nn, hCK⟩ := hKfar_bd 0
  have hfk_bound : ∀ y ∈ cell, ‖farKernel ϱ d y‖ ≤ CK := fun y hy => by
    rw [← Kfar_eq_farKernel_on_cell ϱ hd hd' hy]
    have h0 := hCK 0 le_rfl y
    rwa [norm_iteratedFDeriv_zero] at h0
  obtain ⟨Mf, hMf_nn, hMf⟩ := periodic2_continuous_bdd hf.continuous hper
  have hfar_cont : Continuous (fun z : ℝ × ℝ => ∫ y in cell, f (z - y) • farKernel ϱ d y) := by
    refine continuous_of_dominated (bound := fun _ => Mf * CK) ?_ ?_
      (integrableOn_const Repr.isCompact_cell.measure_lt_top.ne) ?_
    · intro z
      have h1 : ContinuousOn (fun y => f (z - y) • Kfar ϱ d y) cell :=
        ((hf.continuous.comp (continuous_const.sub continuous_id)).smul hKfar_cd.continuous).continuousOn
      have h2 : ContinuousOn (fun y => f (z - y) • farKernel ϱ d y) cell :=
        h1.congr fun y hy => by dsimp only; rw [Kfar_eq_farKernel_on_cell ϱ hd hd' hy]
      exact h2.aestronglyMeasurable Repr.measurableSet_cell
    · intro z
      refine (ae_restrict_iff' Repr.measurableSet_cell).mpr (Eventually.of_forall fun y hy => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMf (z - y)) (hfk_bound y hy) (norm_nonneg _) hMf_nn
    · refine (ae_restrict_iff' Repr.measurableSet_cell).mpr (Eventually.of_forall fun y _ => ?_)
      exact (hf.continuous.comp (continuous_id.sub continuous_const)).smul continuous_const
  have hu_cont : Continuous u := hKd_cont.add hfar_cont
  have hu_per : Periodic2 u := fun x y => by
    have hfar_per : Periodic2 (fun z : ℝ × ℝ => ∫ w in cell, f (z - w) • farKernel ϱ d w) := fun a b => by
      constructor
      · refine setIntegral_congr_fun Repr.measurableSet_cell fun w _ => ?_
        rw [show (a + 2 * π, b) - w = ((a - w.1) + 2 * π, b - w.2) from Prod.ext (by simp only [Prod.fst_sub]; ring) rfl,
          (hper _ _).1]; rfl
      · refine setIntegral_congr_fun Repr.measurableSet_cell fun w _ => ?_
        rw [show (a, b + 2 * π) - w = (a - w.1, (b - w.2) + 2 * π) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring),
          (hper _ _).2]; rfl
    exact ⟨by simp only [u, (hKd_per x y).1, (hfar_per x y).1],
           by simp only [u, (hKd_per x y).2, (hfar_per x y).2]⟩
  -- For each `ε > 0`, `mollify ε f` is smooth and periodic, so `exists_velocity` gives `u_ε`
  -- with `IsSQGVelocity (mollify ε f) u_ε`, and `far_repr_c1` gives `u_ε → u` uniformly as `ε → 0⁺`!
  have hu_eps : ∀ ε : ℝ, 0 < ε → ∃ uε : ℝ × ℝ → ℝ × ℝ,
      IsSQGVelocity (mollify ε f) uε ∧
      ∀ z : ℝ × ℝ, uε z = mollify ε (Kd ϱ d f) z +
        ∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y := fun ε hε => by
    obtain ⟨uε, huε_sm, huε_sqg⟩ := exists_velocity (mollify_contDiff hε hf.continuous hper)
      (mollify_periodic2 hper)
    refine ⟨uε, huε_sqg, fun z => ?_⟩
    have hfr := far_repr_c1 ϱ hd hd' ((mollify_contDiff hε hf.continuous hper).of_le (by simp))
      (mollify_periodic2 hper) huε_sqg z
    rw [hKd_moll ε hε z] at hfr
    exact eq_add_of_sub_eq' hfr
  -- Uniform bound on `|fourierCoeff g k - fourierCoeff h k| ≤ sup ‖g - h‖`:
  have hfc_close : ∀ (g h : ℝ × ℝ → ℝ) (η : ℝ), Continuous g → Continuous h → 0 ≤ η →
      (∀ z, |g z - h z| ≤ η) → ∀ k : ℤ × ℤ,
        ‖fourierCoeff (fun z => (g z : ℂ)) k - fourierCoeff (fun z => (h z : ℂ)) k‖ ≤ η := by
    intro g h η hg hh hη hbd k
    have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    unfold fourierCoeff
    rw [← mul_sub]
    have hsub_int : (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (g (x, y) : ℂ)) -
        (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (h (x, y) : ℂ)) =
        ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * ((g (x, y) - h (x, y) : ℝ) : ℂ) := by
      have hce : Continuous (fun p : ℝ × ℝ => Complex.exp (-Complex.I * ((k.1 : ℂ) * p.1 + (k.2 : ℂ) * p.2))) := by
        fun_prop
      have hcg : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) * (g (x, y) : ℂ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hce.mul (Complex.continuous_ofReal.comp hg)) 0 (2 * π)
      have hch : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ))) * (h (x, y) : ℂ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hce.mul (Complex.continuous_ofReal.comp hh)) 0 (2 * π)
      rw [← intervalIntegral.integral_sub (hcg.intervalIntegrable _ _) (hch.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hi1 : IntervalIntegrable (fun y => Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (g (x, y) : ℂ))
          volume 0 (2 * π) :=
        ((hce.comp (continuous_const.prodMk continuous_id)).mul
          (Complex.continuous_ofReal.comp (hg.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (h (x, y) : ℂ))
          volume 0 (2 * π) :=
        ((hce.comp (continuous_const.prodMk continuous_id)).mul
          (Complex.continuous_ofReal.comp (hh.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun y _ => by push_cast; ring
    rw [hsub_int, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hinner_bd : ∀ x : ℝ, ‖∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * ((g (x, y) - h (x, y) : ℝ) : ℂ)‖ ≤
        η * (2 * π) := fun x => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π) (C := η)
        (f := fun y => Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * ((g (x, y) - h (x, y) : ℝ) : ℂ))
        fun y _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hexp1 : ‖Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y))‖ = 1 := by
            have : -Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y) =
                ↑(-((k.1 : ℝ) * x + (k.2 : ℝ) * y)) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp1, one_mul]
          exact hbd (x, y)
      simpa only [sub_zero, abs_of_pos h2pi_pos] using h1
    have houter_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := η * (2 * π))
      (f := fun x => ∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * ((g (x, y) - h (x, y) : ℝ) : ℂ))
      fun x _ => hinner_bd x
    simp only [sub_zero, abs_of_pos h2pi_pos] at houter_bd
    calc ((2 * π) ^ 2)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
            Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * ((g (x, y) - h (x, y) : ℝ) : ℂ)‖
        ≤ ((2 * π) ^ 2)⁻¹ * (η * (2 * π) * (2 * π)) := by gcongr
      _ = η := by field_simp
  have hcell_vol : volume.real cell = (2 * π) ^ 2 := by
    rw [Measure.real, show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      show π - -π = 2 * π by ring, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      ENNReal.toReal_ofReal (by positivity), sq]
  -- Given any `η > 0`, pick `ε > 0` small enough that `|mollify ε f - f| ≤ η` and `‖u_ε - u‖ ≤ η`!
  have happrox : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ uε : ℝ × ℝ → ℝ × ℝ,
      IsSQGVelocity (mollify ε f) uε ∧
      (∀ z, |mollify ε f z - f z| ≤ η) ∧
      (∀ z, ‖uε z - u z‖ ≤ η) := fun η hη => by
    let α : ℝ := min (η / 2) (η / (2 * ((2 * π) ^ 2 * CK + 1)))
    have hα : 0 < α := lt_min (by positivity) (by positivity)
    obtain ⟨ε₁, hε₁, h1⟩ := mollify_tendsto_uniform hf.continuous hper α hα
    obtain ⟨ε₂, hε₂, h2⟩ := mollify_tendsto_uniform hKd_cont hKd_per (η / 2) (by positivity)
    let ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    obtain ⟨uε, huε_sqg, huε_eq⟩ := hu_eps ε hε
    refine ⟨ε, hε, uε, huε_sqg, ?_, ?_⟩
    · intro z
      have h := h1 ε hε (min_le_left _ _) z
      rw [Real.norm_eq_abs] at h
      exact h.trans ((min_le_left _ _).trans (by linarith))
    · intro z
      rw [huε_eq z]
      have hdiff : mollify ε (Kd ϱ d f) z + (∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) - u z =
          (mollify ε (Kd ϱ d f) z - Kd ϱ d f z) +
          ((∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) -
           (∫ y in cell, f (z - y) • farKernel ϱ d y)) := by
        dsimp only [u]; abel
      rw [hdiff]
      have ht1 : ‖mollify ε (Kd ϱ d f) z - Kd ϱ d f z‖ ≤ η / 2 := h2 ε hε (min_le_right _ _) z
      have hfar_int : ∀ g : ℝ × ℝ → ℝ, Continuous g → Periodic2 g →
          IntegrableOn (fun y => g (z - y) • farKernel ϱ d y) cell := fun g hg hgp => by
        have hc1 : ContinuousOn (fun y => g (z - y) • Kfar ϱ d y) cell :=
          ((hg.comp (continuous_const.sub continuous_id)).smul hKfar_cd.continuous).continuousOn
        exact (hc1.congr fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd hd' hy]).integrableOn_compact
          Repr.isCompact_cell
      have hsub_far : (∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) -
          (∫ y in cell, f (z - y) • farKernel ϱ d y) =
          ∫ y in cell, (mollify ε f (z - y) - f (z - y)) • farKernel ϱ d y := by
        rw [← integral_sub
          (hfar_int _ (mollify_contDiff hε hf.continuous hper).continuous (mollify_periodic2 hper))
          (hfar_int _ hf.continuous hper)]
        exact setIntegral_congr_fun Repr.measurableSet_cell fun y _ => (sub_smul _ _ _).symm
      have ht2 : ‖∫ y in cell, (mollify ε f (z - y) - f (z - y)) • farKernel ϱ d y‖ ≤ η / 2 := by
        have hbd_in : ∀ y ∈ cell, ‖(mollify ε f (z - y) - f (z - y)) • farKernel ϱ d y‖ ≤ α * CK := fun y hy => by
          rw [norm_smul, Real.norm_eq_abs]
          have h := h1 ε hε (min_le_left _ _) (z - y)
          rw [Real.norm_eq_abs] at h
          exact mul_le_mul h (hfk_bound y hy) (norm_nonneg _) hα.le
        have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) Repr.isCompact_cell.measure_lt_top hbd_in
        rw [hcell_vol] at hle
        have hα2 : α ≤ η / (2 * ((2 * π) ^ 2 * CK + 1)) := min_le_right _ _
        calc ‖∫ y in cell, (mollify ε f (z - y) - f (z - y)) • farKernel ϱ d y‖
            ≤ α * CK * (2 * π) ^ 2 := by linarith
          _ = α * ((2 * π) ^ 2 * CK) := by ring
          _ ≤ (η / (2 * ((2 * π) ^ 2 * CK + 1))) * ((2 * π) ^ 2 * CK + 1) := by
              have h1' : (2 * π) ^ 2 * CK ≤ (2 * π) ^ 2 * CK + 1 := by linarith
              calc α * ((2 * π) ^ 2 * CK) ≤ α * ((2 * π) ^ 2 * CK + 1) :=
                    mul_le_mul_of_nonneg_left h1' hα.le
                _ ≤ _ := mul_le_mul_of_nonneg_right hα2 (by positivity)
          _ = η / 2 := by field_simp
      calc ‖(mollify ε (Kd ϱ d f) z - Kd ϱ d f z) +
              ((∫ y in cell, mollify ε f (z - y) • farKernel ϱ d y) -
               (∫ y in cell, f (z - y) • farKernel ϱ d y))‖
          ≤ ‖mollify ε (Kd ϱ d f) z - Kd ϱ d f z‖ +
            ‖∫ y in cell, (mollify ε f (z - y) - f (z - y)) • farKernel ϱ d y‖ := by
              rw [hsub_far]; exact norm_add_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add ht1 ht2
        _ = η := by ring
  refine ⟨hu_cont, hu_per, ?_, ?_, ?_⟩
  · refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [dist_zero_right]
    obtain ⟨ε, hε, uε, huε_sqg, _, huε_bd⟩ := happrox δ hδ
    have h0 := huε_sqg.2.2.1
    calc ‖fourierCoeff (fun x => ((u x).1 : ℂ)) 0‖
        = ‖fourierCoeff (fun x => ((u x).1 : ℂ)) 0 - fourierCoeff (fun x => ((uε x).1 : ℂ)) 0‖ := by rw [h0, sub_zero]
      _ ≤ δ := hfc_close _ _ δ (continuous_fst.comp hu_cont) (continuous_fst.comp huε_sqg.1) hδ.le
          (fun z => (norm_fst_le (u z - uε z)).trans (by rw [norm_sub_rev]; exact huε_bd z)) 0
  · refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [dist_zero_right]
    obtain ⟨ε, hε, uε, huε_sqg, _, huε_bd⟩ := happrox δ hδ
    have h0 := huε_sqg.2.2.2.1
    calc ‖fourierCoeff (fun x => ((u x).2 : ℂ)) 0‖
        = ‖fourierCoeff (fun x => ((u x).2 : ℂ)) 0 - fourierCoeff (fun x => ((uε x).2 : ℂ)) 0‖ := by rw [h0, sub_zero]
      _ ≤ δ := hfc_close _ _ δ (continuous_snd.comp hu_cont) (continuous_snd.comp huε_sqg.1) hδ.le
          (fun z => (norm_snd_le (u z - uε z)).trans (by rw [norm_sub_rev]; exact huε_bd z)) 0
  · intro k hk
    have hkn : 0 < √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      have h1 : (k.1 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      have h2 : (k.2 : ℝ) = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
      exact hk (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
    have hmult1 : ‖Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hkn.le, div_le_one hkn]
      have hsq : |(k.2 : ℝ)| ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg (k.1 : ℝ)]
      exact Real.le_sqrt_of_sq_le hsq
    have hmult2 : ‖Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hkn.le, div_le_one hkn]
      have hsq : |(k.1 : ℝ)| ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        rw [sq_abs]; linarith [sq_nonneg (k.2 : ℝ)]
      exact Real.le_sqrt_of_sq_le hsq
    constructor
    · refine eq_of_forall_dist_le fun δ hδ => ?_
      rw [dist_eq_norm]
      obtain ⟨ε, hε, uε, huε_sqg, hfε_bd, huε_bd⟩ := happrox (δ / 2) (by positivity)
      have hrel := (huε_sqg.2.2.2.2 k hk).1
      have hsplit : fourierCoeff (fun x => ((u x).1 : ℂ)) k -
            Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) * fourierCoeff (fun x => (f x : ℂ)) k =
          (fourierCoeff (fun x => ((u x).1 : ℂ)) k - fourierCoeff (fun x => ((uε x).1 : ℂ)) k) +
          Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
            (fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k) := by
        rw [hrel]; ring
      rw [hsplit]
      have hb1 := hfc_close _ _ (δ / 2) (continuous_fst.comp hu_cont) (continuous_fst.comp huε_sqg.1)
        (by positivity) (fun z => (norm_fst_le (u z - uε z)).trans (by rw [norm_sub_rev]; exact huε_bd z)) k
      have hb2 := hfc_close _ _ (δ / 2) (mollify_contDiff hε hf.continuous hper).continuous hf.continuous
        (by positivity) hfε_bd k
      calc ‖(fourierCoeff (fun x => ((u x).1 : ℂ)) k - fourierCoeff (fun x => ((uε x).1 : ℂ)) k) +
              Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
                (fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k)‖
          ≤ ‖fourierCoeff (fun x => ((u x).1 : ℂ)) k - fourierCoeff (fun x => ((uε x).1 : ℂ)) k‖ +
            ‖Complex.I * (-(k.2 : ℂ)) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ)‖ *
              ‖fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k‖ := by
            exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ δ / 2 + 1 * (δ / 2) := add_le_add hb1 (mul_le_mul hmult1 hb2 (norm_nonneg _) zero_le_one)
        _ = δ := by ring
    · refine eq_of_forall_dist_le fun δ hδ => ?_
      rw [dist_eq_norm]
      obtain ⟨ε, hε, uε, huε_sqg, hfε_bd, huε_bd⟩ := happrox (δ / 2) (by positivity)
      have hrel := (huε_sqg.2.2.2.2 k hk).2
      have hsplit : fourierCoeff (fun x => ((u x).2 : ℂ)) k -
            Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) * fourierCoeff (fun x => (f x : ℂ)) k =
          (fourierCoeff (fun x => ((u x).2 : ℂ)) k - fourierCoeff (fun x => ((uε x).2 : ℂ)) k) +
          Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
            (fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k) := by
        rw [hrel]; ring
      rw [hsplit]
      have hb1 := hfc_close _ _ (δ / 2) (continuous_snd.comp hu_cont) (continuous_snd.comp huε_sqg.1)
        (by positivity) (fun z => (norm_snd_le (u z - uε z)).trans (by rw [norm_sub_rev]; exact huε_bd z)) k
      have hb2 := hfc_close _ _ (δ / 2) (mollify_contDiff hε hf.continuous hper).continuous hf.continuous
        (by positivity) hfε_bd k
      calc ‖(fourierCoeff (fun x => ((u x).2 : ℂ)) k - fourierCoeff (fun x => ((uε x).2 : ℂ)) k) +
              Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
                (fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k)‖
          ≤ ‖fourierCoeff (fun x => ((u x).2 : ℂ)) k - fourierCoeff (fun x => ((uε x).2 : ℂ)) k‖ +
            ‖Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ)‖ *
              ‖fourierCoeff (fun x => ((mollify ε f x : ℝ) : ℂ)) k - fourierCoeff (fun x => (f x : ℂ)) k‖ := by
            exact (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ δ / 2 + 1 * (δ / 2) := add_le_add hb1 (mul_le_mul hmult2 hb2 (norm_nonneg _) zero_le_one)
        _ = δ := by ring

/-- Classical Fourier cosine integral of `log(2 |sin(u/2)|)` for `n ≥ 1`:
`∫ u in (-π)..π, log (2 * |sin (u / 2)|) * cos (n * u) = -π / n`. -/
lemma integral_log_two_sin_mul_cos {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * Real.cos ((n : ℝ) * u) = -π / (n : ℝ) := by
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  let F : ℝ → ℝ := fun r => ∫ u in (-π)..π, Real.log (1 - 2 * r * Real.cos u + r ^ 2) * Real.cos ((n : ℝ) * u)
  -- Helper: `0 < 1 - 2 * r * cos u + r²` whenever `|r| < 1`.
  have hpos : ∀ {r : ℝ}, |r| < 1 → ∀ u : ℝ, 0 < 1 - 2 * r * Real.cos u + r ^ 2 := fun {r} hr u => by
    have hc : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
    have h1 : r * Real.cos u ≤ |r| := by
      calc r * Real.cos u ≤ |r * Real.cos u| := le_abs_self _
        _ = |r| * |Real.cos u| := abs_mul _ _
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        _ = |r| := mul_one _
    have h2 : (1 - |r|) ^ 2 ≤ 1 - 2 * r * Real.cos u + r ^ 2 := by
      have : |r| ^ 2 = r ^ 2 := sq_abs r
      nlinarith
    have h3 : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  -- Step 1: Poisson kernel Fourier coefficient: for `0 ≤ r < 1`,
  -- `∫ u in (-π)..π, ((1 - r²) / (1 - 2 r cos u + r²)) * cos (n u) = 2 * π * r ^ n`.
  have hpoisson : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      ∫ u in (-π)..π, ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) =
        2 * π * r ^ n := fun {r} hr0 hr1 => by
    -- Pointwise series `(1 - r²) / (1 - 2 r cos u + r²) = 1 + 2 * ∑' k : ℕ, r^(k+1) * cos ((k+1) u)`
    have hseries : ∀ u : ℝ,
        HasSum (fun k : ℕ => (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)))
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) := fun u => by
      let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (u : ℂ))
      have hz_norm : ‖z‖ < 1 := by
        simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1
      have hgeom : HasSum (fun k : ℕ => z ^ k) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz_norm
      have h2geom : HasSum (fun k : ℕ => (2 : ℂ) * z ^ k) ((2 : ℂ) * (1 - z)⁻¹) := hgeom.mul_left 2
      have hshift : HasSum (fun k : ℕ => (if k = 0 then (1 : ℂ) else (2 : ℂ) * z ^ k))
          ((2 : ℂ) * (1 - z)⁻¹ - 1) := by
        have hsub : HasSum (fun k : ℕ => (2 : ℂ) * z ^ k - (if k = 0 then (1 : ℂ) else 0))
            ((2 : ℂ) * (1 - z)⁻¹ - 1) := by
          refine h2geom.sub ?_
          simpa only [tsum_ite_eq] using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
        refine hsub.congr_fun fun k => ?_
        by_cases hk : k = 0
        · subst hk; simp only [ite_true, pow_zero, mul_one]; norm_num
        · simp [hk]
      have hre := Complex.reCLM.hasSum hshift
      have hre_val : Complex.reCLM ((2 : ℂ) * (1 - z)⁻¹ - 1) =
          (1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2) := by
        have h1mz_ne : 1 - z ≠ 0 := by
          intro h0
          have h1 : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
          linarith
        have he : Complex.exp (Complex.I * (u : ℂ)) = (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have hre_z : z.re = r * Real.cos u := by
          simp only [z, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
        have him_z : z.im = r * Real.sin u := by
          simp only [z, he, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
        have hnsq : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos u + r ^ 2 := by
          rw [Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hre_z, him_z]
          have hcs := Real.cos_sq_add_sin_sq u
          nlinarith
        have hfrac : (2 : ℂ) * (1 - z)⁻¹ - 1 = (1 + z) * (1 - z)⁻¹ := by
          field_simp [h1mz_ne]; ring
        simp only [Complex.reCLM_apply, hfrac, Complex.mul_re, Complex.inv_re, Complex.inv_im,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          hre_z, him_z, hnsq]
        have hcs := Real.cos_sq_add_sin_sq u
        have hden : 1 - 2 * r * Real.cos u + r ^ 2 ≠ 0 := (hpos (by rw [abs_of_nonneg hr0]; exact hr1) u).ne'
        rw [show (1 + r * Real.cos u) * ((1 - r * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) -
              (0 + r * Real.sin u) * (-(0 - r * Real.sin u) / (1 - 2 * r * Real.cos u + r ^ 2)) =
            ((1 + r * Real.cos u) * (1 - r * Real.cos u) - r ^ 2 * Real.sin u ^ 2) /
              (1 - 2 * r * Real.cos u + r ^ 2) by ring]
        congr 1
        nlinarith [hcs, sq_nonneg r]
      rw [hre_val] at hre
      refine hre.congr_fun fun k => ?_
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ite_false, Complex.reCLM_apply, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero]
        have hpow : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (((k : ℝ) * u : ℝ) : ℂ)) := by
          simp only [z, mul_pow, ← Complex.exp_natCast_mul]
          congr 1; · norm_cast
          · congr 1; push_cast; ring
        have hek : Complex.exp (Complex.I * (((k : ℝ) * u : ℝ) : ℂ)) =
            (Real.cos ((k : ℝ) * u) : ℂ) + (Real.sin ((k : ℝ) * u) : ℂ) * Complex.I := by
          rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [hpow, hek]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
        ring
    -- Multiply by `cos (n * u)` and integrate termwise over `[-π, π]`!
    have hterm_int : ∀ k : ℕ, IntegrableOn
        (fun u => (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u))
        (Ioc (-π) π) := fun k => by
      have hc : Continuous (fun u => (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u)) := by
        by_cases hk : k = 0 <;> simp only [hk, ite_true, ite_false] <;> fun_prop
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hsum_norm : Summable (fun k : ℕ =>
        ∫ u in Ioc (-π) π, ‖(if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u)‖) := by
      have hgeom_r : Summable (fun k : ℕ => 2 * (2 * π) * r ^ k) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      refine hgeom_r.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
      have hbd : ∀ u ∈ Ioc (-π) π,
          ‖(if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u)‖ ≤
            2 * r ^ k := fun u _ => by
        by_cases hk : k = 0
        · subst hk; simp only [ite_true, one_mul, pow_zero, mul_one, Real.norm_eq_abs]
          exact (Real.abs_cos_le_one _).trans (by norm_num)
        · simp only [hk, ite_false, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ k)]
          calc 2 * r ^ k * |Real.cos ((k : ℝ) * u)| * |Real.cos ((n : ℝ) * u)|
              ≤ 2 * r ^ k * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * r ^ k := by ring
      have hle := MeasureTheory.setIntegral_mono_on (hterm_int k).norm
        (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc hbd
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        show π - -π = 2 * π by ring, ENNReal.toReal_ofReal (by positivity)] at hle
      linarith
    have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
    have hpt : ∀ u : ℝ,
        ∑' k : ℕ, (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u) =
          ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) := fun u =>
      ((hseries u).mul_right (Real.cos ((n : ℝ) * u))).tsum_eq
    rw [intervalIntegral.integral_of_le hpi_le]
    have hEq_int : ∫ u in Ioc (-π) π, ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) =
        ∑' k : ℕ, ∫ u in Ioc (-π) π,
          (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u) := by
      rw [htsum.tsum_eq]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ => (hpt u).symm
    rw [hEq_int]
    have hterm_val : ∀ k : ℕ,
        (∫ u in Ioc (-π) π, (if k = 0 then (1 : ℝ) else 2 * r ^ k * Real.cos ((k : ℝ) * u)) * Real.cos ((n : ℝ) * u)) =
          if k = n then 2 * π * r ^ n else 0 := fun k => by
      rw [← intervalIntegral.integral_of_le hpi_le]
      by_cases hk0 : k = 0
      · subst hk0
        have hne : (0 : ℕ) ≠ n := by omega
        simp only [ite_true, one_mul, hne, ite_false]
        have h0 := WaveStripForcing.integral_cos_nat_mul n
        have hper : Function.Periodic (fun u => Real.cos ((n : ℝ) * u)) (2 * π) := fun u => by
          dsimp only; rw [mul_add, Real.cos_add_nat_mul_two_pi]
        have hsh := hper.intervalIntegral_add_eq (-π) 0
        rw [show -π + 2 * π = π by ring, zero_add] at hsh
        rw [hsh, h0]; simp [hne.symm]
      · simp only [hk0, ite_false]
        have hpull : (∫ u in (-π)..π, 2 * r ^ k * Real.cos ((k : ℝ) * u) * Real.cos ((n : ℝ) * u)) =
            2 * r ^ k * ∫ u in (-π)..π, Real.cos ((k : ℝ) * u) * Real.cos ((n : ℝ) * u) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun u _ => by ring
        rw [hpull]
        have hper : Function.Periodic (fun u => Real.cos ((k : ℝ) * u) * Real.cos ((n : ℝ) * u)) (2 * π) := fun u => by
          dsimp only; rw [mul_add, mul_add, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
        have hsh := hper.intervalIntegral_add_eq (-π) 0
        rw [show -π + 2 * π = π by ring, zero_add] at hsh
        rw [hsh, WaveStripForcing.integral_cos_mul_cos k n]
        by_cases hkn : k = n
        · subst hkn; simp [hk0]; ring
        · simp [hkn]
    simp_rw [hterm_val, tsum_ite_eq]
  -- Step 2: Differentiate `F r` for `r ∈ (0, 1)` to get `F' r = -2 * π * r^(n - 1)`, hence `F r = -2 * π * r^n / n`!
  have hF_deriv : ∀ {r : ℝ}, 0 < r → r < 1 →
      HasDerivAt F (-2 * π * r ^ (n - 1)) r := fun {r} hr0 hr1 => by
    let ε : ℝ := min (r / 2) ((1 - r) / 2)
    have hε : 0 < ε := lt_min (by positivity) (by linarith)
    have hball_sub : ∀ s ∈ Metric.ball r ε, 0 < s ∧ s < 1 := fun s hs => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      have h1 : ε ≤ r / 2 := min_le_left _ _
      have h2 : ε ≤ (1 - r) / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hdiff_u : ∀ s ∈ Metric.ball r ε, ∀ u : ℝ,
        HasDerivAt (fun t => Real.log (1 - 2 * t * Real.cos u + t ^ 2) * Real.cos ((n : ℝ) * u))
          (((2 * s - 2 * Real.cos u) / (1 - 2 * s * Real.cos u + s ^ 2)) * Real.cos ((n : ℝ) * u)) s := by
      intro s hs u
      obtain ⟨hs0, hs1⟩ := hball_sub s hs
      have hp := hpos (by rw [abs_of_pos hs0]; exact hs1) u
      have hpoly : HasDerivAt (fun t : ℝ => 1 - 2 * t * Real.cos u + t ^ 2) (2 * s - 2 * Real.cos u) s := by
        have h1 : HasDerivAt (fun t : ℝ => 2 * t * Real.cos u) (2 * Real.cos u) s := by
          have := (hasDerivAt_id' s).const_mul (2 : ℝ) |>.mul_const (Real.cos u)
          simpa only [mul_one] using this
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        have h3 := ((hasDerivAt_const s (1 : ℝ)).sub h1).add h2
        refine h3.congr_deriv (by ring)
      exact (hpoly.log hp.ne').mul_const (Real.cos ((n : ℝ) * u))
    let M : ℝ := 4 / ((1 - (r + ε)) ^ 2)
    have hM_den : 0 < 1 - (r + ε) := by
      have : ε ≤ (1 - r) / 2 := min_le_right _ _
      linarith
    have hderiv_raw := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u => Real.log (1 - 2 * s * Real.cos u + s ^ 2) * Real.cos ((n : ℝ) * u))
      (F' := fun s u => ((2 * s - 2 * Real.cos u) / (1 - 2 * s * Real.cos u + s ^ 2)) * Real.cos ((n : ℝ) * u))
      (μ := volume) (x₀ := r) (a := -π) (b := π) (Metric.ball_mem_nhds r hε)
      (by
        filter_upwards [Metric.ball_mem_nhds r hε] with s hs
        obtain ⟨hs0, hs1⟩ := hball_sub s hs
        have hc : Continuous (fun u => Real.log (1 - 2 * s * Real.cos u + s ^ 2) * Real.cos ((n : ℝ) * u)) :=
          (Continuous.log (by fun_prop) fun u => (hpos (by rw [abs_of_pos hs0]; exact hs1) u).ne').mul (by fun_prop)
        exact hc.aestronglyMeasurable)
      (by
        have hc : Continuous (fun u => Real.log (1 - 2 * r * Real.cos u + r ^ 2) * Real.cos ((n : ℝ) * u)) :=
          (Continuous.log (by fun_prop) fun u => (hpos (by rw [abs_of_pos hr0]; exact hr1) u).ne').mul (by fun_prop)
        exact hc.intervalIntegrable _ _)
      (by
        have hc : Continuous (fun u => ((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u)) :=
          (Continuous.div (by fun_prop) (by fun_prop) fun u => (hpos (by rw [abs_of_pos hr0]; exact hr1) u).ne').mul (by fun_prop)
        exact hc.aestronglyMeasurable)
      (bound := fun _ => M)
      (Eventually.of_forall fun u _ s hs => by
        obtain ⟨hs0, hs1⟩ := hball_sub s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have hden_ge : (1 - (r + ε)) ^ 2 ≤ 1 - 2 * s * Real.cos u + s ^ 2 := by
          have hc : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
          have h1 : s * Real.cos u ≤ s := by
            calc s * Real.cos u ≤ |s * Real.cos u| := le_abs_self _
              _ = s * |Real.cos u| := by rw [abs_mul, abs_of_pos hs0]
              _ ≤ s * 1 := mul_le_mul_of_nonneg_left hc hs0.le
              _ = s := mul_one _
          have h2 : (1 - s) ^ 2 ≤ 1 - 2 * s * Real.cos u + s ^ 2 := by nlinarith
          have h3 : 1 - (r + ε) ≤ 1 - s := by linarith
          exact (pow_le_pow_left₀ hM_den.le h3 2).trans h2
        have hnum_le : |2 * s - 2 * Real.cos u| ≤ 4 := by
          have := Real.abs_cos_le_one u
          have := abs_sub (2 * s) (2 * Real.cos u)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs0,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hpos (by rw [abs_of_pos hs0]; exact hs1) u)]
        calc |2 * s - 2 * Real.cos u| / (1 - 2 * s * Real.cos u + s ^ 2) * |Real.cos ((n : ℝ) * u)|
            ≤ 4 / (1 - (r + ε)) ^ 2 * 1 := by
              refine mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              exact div_le_div₀ (by norm_num) hnum_le (sq_pos_of_pos hM_den) hden_ge
          _ = M := by ring)
      (intervalIntegrable_const)
      (Eventually.of_forall fun u _ s hs => hdiff_u s hs u)).2
    -- Evaluate `∫_{-π}^π ((2 r - 2 cos u) / (1 - 2 r cos u + r²)) * cos (n u) = -2 * π * r^(n-1)`!
    have hval : ∫ u in (-π)..π, ((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) =
        -2 * π * r ^ (n - 1) := by
      have hmul : r * ∫ u in (-π)..π, ((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) =
          -2 * π * r ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        have hpt : ∀ u : ℝ, r * (((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u)) =
            Real.cos ((n : ℝ) * u) - ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) := fun u => by
          have hd : 1 - 2 * r * Real.cos u + r ^ 2 ≠ 0 := (hpos (by rw [abs_of_pos hr0]; exact hr1) u).ne'
          have h1 : r * ((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) =
              1 - (1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2) := by
            rw [mul_div_assoc', eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hd]; ring
          calc r * (((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u))
              = (r * ((2 * r - 2 * Real.cos u) / (1 - 2 * r * Real.cos u + r ^ 2))) * Real.cos ((n : ℝ) * u) := by ring
            _ = (1 - (1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u) := by rw [h1]
            _ = _ := by ring
        simp_rw [hpt]
        have hc1 : Continuous (fun u => Real.cos ((n : ℝ) * u)) := by fun_prop
        have hc2 : Continuous (fun u => ((1 - r ^ 2) / (1 - 2 * r * Real.cos u + r ^ 2)) * Real.cos ((n : ℝ) * u)) :=
          (Continuous.div continuous_const (by fun_prop) fun u => (hpos (by rw [abs_of_pos hr0]; exact hr1) u).ne').mul hc1
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        have hcos0 : ∫ u in (-π)..π, Real.cos ((n : ℝ) * u) = 0 := by
          have hper : Function.Periodic (fun u => Real.cos ((n : ℝ) * u)) (2 * π) := fun u => by
            dsimp only; rw [mul_add, Real.cos_add_nat_mul_two_pi]
          have hsh := hper.intervalIntegral_add_eq (-π) 0
          rw [show -π + 2 * π = π by ring, zero_add] at hsh
          rw [hsh, WaveStripForcing.integral_cos_nat_mul n]; simp [show n ≠ 0 by omega]
        rw [hcos0, hpoisson hr0.le hr1, zero_sub]; ring
      have hrn : r ^ n = r * r ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hrn] at hmul
      exact mul_left_cancel₀ hr0.ne' (by linarith)
    rwa [hval] at hderiv_raw
  have hF_cont : ContinuousOn F (Ico 0 1) := by
    intro r hr
    have hball : ∃ δ > 0, ∀ s, |s - r| < δ → |s| < (1 + r) / 2 := by
      refine ⟨(1 - r) / 2, by linarith [hr.2], fun s hs => ?_⟩
      have := abs_lt.mp hs
      rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
    obtain ⟨δ, hδ, hδ_bd⟩ := hball
    have hcont_at : ContinuousAt F r := by
      have hF_rew : F = fun s => ∫ u in Ioc (-π) π, Real.log (1 - 2 * s * Real.cos u + s ^ 2) * Real.cos ((n : ℝ) * u) :=
        funext fun s => intervalIntegral.integral_of_le hpi_le
      rw [hF_rew]
      refine continuousAt_of_dominated (bound := fun _ => max (Real.log 4) |Real.log ((1 - (1 + r) / 2) ^ 2)|)
        (by
          filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hs1 : |s| < 1 := lt_trans (hδ_bd s hs) (by linarith [hr.2])
          exact ((Continuous.log (by fun_prop) fun u => (hpos hs1 u).ne').mul (by fun_prop)).aestronglyMeasurable)
        ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
      · filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have hs_lt : |s| < (1 + r) / 2 := hδ_bd s hs
        have hs1 : |s| < 1 := lt_trans hs_lt (by linarith [hr.2])
        filter_upwards with u
        have hlo : (1 - (1 + r) / 2) ^ 2 ≤ 1 - 2 * s * Real.cos u + s ^ 2 := by
          have hc := Real.abs_cos_le_one u
          have h1 : s * Real.cos u ≤ |s| := by
            calc s * Real.cos u ≤ |s * Real.cos u| := le_abs_self _
              _ = |s| * |Real.cos u| := abs_mul _ _
              _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
              _ = |s| := mul_one _
          have h2 : (1 - |s|) ^ 2 ≤ 1 - 2 * s * Real.cos u + s ^ 2 := by
            have := sq_abs s; nlinarith
          exact (pow_le_pow_left₀ (by linarith [hr.2]) (by linarith) 2).trans h2
        have hhi : 1 - 2 * s * Real.cos u + s ^ 2 ≤ 4 := by
          have hc := Real.abs_cos_le_one u
          have h1 : -(s * Real.cos u) ≤ |s| := by
            calc -(s * Real.cos u) ≤ |s * Real.cos u| := neg_le_abs _
              _ = |s| * |Real.cos u| := abs_mul _ _
              _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
              _ = |s| := mul_one _
          have := sq_abs s; nlinarith [abs_nonneg s]
        have hlog_lo : Real.log ((1 - (1 + r) / 2) ^ 2) ≤ Real.log (1 - 2 * s * Real.cos u + s ^ 2) :=
          Real.log_le_log (sq_pos_of_pos (by linarith [hr.2])) hlo
        have hlog_hi : Real.log (1 - 2 * s * Real.cos u + s ^ 2) ≤ Real.log 4 :=
          Real.log_le_log (hpos hs1 u) hhi
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.log (1 - 2 * s * Real.cos u + s ^ 2)| * |Real.cos ((n : ℝ) * u)|
            ≤ |Real.log (1 - 2 * s * Real.cos u + s ^ 2)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |Real.log (1 - 2 * s * Real.cos u + s ^ 2)| := mul_one _
          _ ≤ max (Real.log 4) |Real.log ((1 - (1 + r) / 2) ^ 2)| := by
              rw [abs_le]; constructor
              · linarith [neg_abs_le (Real.log ((1 - (1 + r) / 2) ^ 2)), le_max_right (Real.log 4) |Real.log ((1 - (1 + r) / 2) ^ 2)|]
              · exact hlog_hi.trans (le_max_left _ _)
      · filter_upwards with u
        have hpoly : ContinuousAt (fun s : ℝ => 1 - 2 * s * Real.cos u + s ^ 2) r :=
          (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)).add (continuousAt_id.pow 2)
        exact (hpoly.log (hpos (by rw [abs_of_nonneg hr.1]; exact hr.2) u).ne').mul continuousAt_const
    exact hcont_at.continuousWithinAt
  have hF_eq : ∀ {r : ℝ}, 0 ≤ r → r < 1 → F r = -2 * π * r ^ n / (n : ℝ) := fun {r} hr0 hr1 => by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp [F, zero_pow (show n ≠ 0 by omega)]
    · -- FTC on `[ε, r]` for `0 < ε < r`, then `ε → 0⁺` via `hF_cont`!
      have hftc_eps : ∀ {ε : ℝ}, 0 < ε → ε ≤ r →
          F r - (-2 * π * r ^ n / (n : ℝ)) = F ε - (-2 * π * ε ^ n / (n : ℝ)) := fun {ε} hε hεr => by
        have hdiff : ∀ s ∈ uIcc ε r,
            HasDerivAt (fun t => F t - (-2 * π * t ^ n / (n : ℝ))) 0 s := fun s hs => by
          rw [uIcc_of_le hεr] at hs
          have h1 := hF_deriv (lt_of_lt_of_le hε hs.1) (lt_of_le_of_lt hs.2 hr1)
          have h2 : HasDerivAt (fun t : ℝ => -2 * π * t ^ n / (n : ℝ)) (-2 * π * s ^ (n - 1)) s := by
            have hp := ((hasDerivAt_pow n s).const_mul (-2 * π)).div_const (n : ℝ)
            refine hp.congr_deriv ?_
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp [hn0]
          simpa only [sub_self] using h1.fun_sub h2
        have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at h0
        linarith
      let eseq : ℕ → ℝ := fun k => r / ((k : ℝ) + 2)
      have heseq_lim : Tendsto eseq atTop (𝓝[≥] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k => by show 0 ≤ r / ((k : ℝ) + 2); positivity)
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
            dsimp only [Function.comp_def]; push_cast; ring
        simpa only [eseq, mul_zero, mul_one_div] using h1.const_mul r
      have hF_lim0 : Tendsto (fun k : ℕ => F (eseq k)) atTop (𝓝 (F 0)) := by
        have hc0 : ContinuousWithinAt F (Ico 0 1) 0 := hF_cont 0 ⟨le_rfl, zero_lt_one⟩
        refine hc0.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_nhds_of_tendsto_nhdsWithin heseq_lim) (Eventually.of_forall fun k => ?_))
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact ⟨by show 0 ≤ r / ((k : ℝ) + 2); positivity,
          (div_le_self hr_pos.le (by linarith)).trans_lt hr1⟩
      have hrhs_lim0 : Tendsto (fun k : ℕ => F (eseq k) - (-2 * π * (eseq k) ^ n / (n : ℝ))) atTop (𝓝 0) := by
        have h0 : F 0 = 0 := by simp [F]
        have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
        have hpoly : Tendsto (fun k : ℕ => -2 * π * (eseq k) ^ n / (n : ℝ)) atTop (𝓝 0) := by
          have h := (((tendsto_nhds_of_tendsto_nhdsWithin heseq_lim).pow n).const_mul (-2 * π)).div_const (n : ℝ)
          simpa only [h0n, mul_zero, zero_div] using h
        simpa only [h0, sub_zero] using hF_lim0.sub hpoly
      have hconst_seq : ∀ k : ℕ, F (eseq k) - (-2 * π * (eseq k) ^ n / (n : ℝ)) = F r - (-2 * π * r ^ n / (n : ℝ)) := fun k => by
        have hε_pos : 0 < eseq k := by show 0 < r / ((k : ℝ) + 2); positivity
        have hε_le : eseq k ≤ r := div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact (hftc_eps hε_pos hε_le).symm
      simp_rw [hconst_seq] at hrhs_lim0
      have heq0 := tendsto_nhds_unique tendsto_const_nhds hrhs_lim0
      linarith
  -- Step 3: Pass `r → 1⁻` via Dominated Convergence!
  let rseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hrseq_mem : ∀ k : ℕ, 1 / 2 ≤ rseq k ∧ rseq k < 1 := fun k => by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    constructor
    · simp only [rseq]
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    · simp only [rseq]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
  have hrseq_lim : Tendsto rseq atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => by
        dsimp only [Function.comp_def]; push_cast; ring
    simpa only [rseq, sub_zero] using tendsto_const_nhds.sub h1
  have hlim_rhs : Tendsto (fun k : ℕ => F (rseq k)) atTop (𝓝 (-2 * π / (n : ℝ))) := by
    have heq : (fun k : ℕ => F (rseq k)) = fun k => -2 * π * (rseq k) ^ n / (n : ℝ) :=
      funext fun k => hF_eq (by linarith [(hrseq_mem k).1]) (hrseq_mem k).2
    rw [heq]
    have h := ((hrseq_lim.pow n).const_mul (-2 * π)).div_const (n : ℝ)
    simpa only [one_pow, mul_one] using h
  have hlim_lhs : Tendsto (fun k : ℕ => F (rseq k)) atTop
      (𝓝 (∫ u in (-π)..π, (2 * Real.log (2 * |Real.sin (u / 2)|)) * Real.cos ((n : ℝ) * u))) := by
    simp only [F, intervalIntegral.integral_of_le hpi_le]
    let g_dom : ℝ → ℝ := fun u => Real.log 4 + Real.log 2 + 2 * |Real.log (2 * |Real.sin (u / 2)|)|
    have hg_int : IntegrableOn g_dom (Ioc (-π) π) := by
      have hlog_int : IntegrableOn (fun u => |Real.log (2 * |Real.sin (u / 2)|)|) (Ioc (-π) π) :=
        (WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).norm
      exact (integrableOn_const measure_Ioc_lt_top.ne).add (hlog_int.const_mul 2)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence g_dom ?_ hg_int ?_ ?_
    · intro k
      have hk := hrseq_mem k
      exact ((Continuous.log (by fun_prop) fun u => (hpos (by rw [abs_of_nonneg (by linarith [hk.1])]; exact hk.2) u).ne').mul
        (by fun_prop)).aestronglyMeasurable
    · intro k
      have hk := hrseq_mem k
      have hne0 : ∀ᵐ u ∂(volume.restrict (Ioc (-π) π)), u ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with u hu hu0
      have hsin_pos : 0 < |Real.sin (u / 2)| := by
        rw [abs_pos]
        intro hs0
        rw [Real.sin_eq_zero_iff] at hs0
        obtain ⟨m, hm⟩ := hs0
        have hm0 : m = 0 := by
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := by
            constructor <;> nlinarith [hu.1, hu.2, pi_pos]
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
        subst hm0; simp at hm; exact hu0 (by linarith)
      have htr : 1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2 =
          (1 - rseq k) ^ 2 + 4 * rseq k * Real.sin (u / 2) ^ 2 := by
        have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
          have h1 := Real.cos_two_mul' (u / 2)
          have h2 := Real.cos_sq_add_sin_sq (u / 2)
          rw [show 2 * (u / 2) = u by ring] at h1
          linarith
        rw [hcos]; ring
      have hlo : (1 / 2 : ℝ) * (2 * |Real.sin (u / 2)|) ^ 2 ≤ 1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2 := by
        rw [htr, mul_pow, sq_abs]
        nlinarith [sq_nonneg (1 - rseq k), sq_nonneg (Real.sin (u / 2)), hk.1]
      have hhi : 1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2 ≤ 4 := by
        have hc := Real.abs_cos_le_one u
        have h1 : -(rseq k * Real.cos u) ≤ rseq k := by
          have := (abs_le.mp hc).1; nlinarith [hk.1]
        nlinarith [hk.1, hk.2]
      have hlog_lo : -Real.log 2 + 2 * Real.log (2 * |Real.sin (u / 2)|) ≤
          Real.log (1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2) * (2 * |Real.sin (u / 2)|) ^ 2) hlo
        rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv, Real.log_pow] at h1
        linarith
      have hlog_hi : Real.log (1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2) ≤ Real.log 4 :=
        Real.log_le_log (hpos (by rw [abs_of_nonneg (by linarith [hk.1])]; exact hk.2) u) hhi
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.log (1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2)| * |Real.cos ((n : ℝ) * u)|
          ≤ |Real.log (1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |Real.log (1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2)| := mul_one _
        _ ≤ g_dom u := by
            have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            dsimp only [g_dom]
            rw [abs_le]; constructor
            · linarith [neg_abs_le (Real.log (2 * |Real.sin (u / 2)|))]
            · linarith [abs_nonneg (Real.log (2 * |Real.sin (u / 2)|))]
    · have hne0 : ∀ᵐ u ∂(volume.restrict (Ioc (-π) π)), u ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne0] with u hu hu0
      have hsin_pos : 0 < |Real.sin (u / 2)| := by
        rw [abs_pos]; intro hs0; rw [Real.sin_eq_zero_iff] at hs0; obtain ⟨m, hm⟩ := hs0
        have hm0 : m = 0 := by
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by nlinarith [hu.1, pi_pos], by nlinarith [hu.2, pi_pos]⟩
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
        subst hm0; simp at hm; exact hu0 (by linarith)
      have hlim_in : Tendsto (fun k => 1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2) atTop
          (𝓝 ((2 * |Real.sin (u / 2)|) ^ 2)) := by
        have h1 : Tendsto (fun k => 1 - 2 * rseq k * Real.cos u + (rseq k) ^ 2) atTop
            (𝓝 (1 - 2 * 1 * Real.cos u + 1 ^ 2)) :=
          ((tendsto_const_nhds.sub ((hrseq_lim.const_mul 2).mul_const (Real.cos u))).add (hrseq_lim.pow 2))
        have hcos : 1 - 2 * 1 * Real.cos u + 1 ^ 2 = (2 * |Real.sin (u / 2)|) ^ 2 := by
          have h2 := Real.cos_two_mul' (u / 2)
          have h3 := Real.cos_sq_add_sin_sq (u / 2)
          rw [show 2 * (u / 2) = u by ring] at h2
          rw [mul_pow, sq_abs]; linarith
        rwa [hcos] at h1
      have hlog_lim := (hlim_in.log (by positivity)).mul_const (Real.cos ((n : ℝ) * u))
      simpa only [Real.log_pow, Nat.cast_ofNat] using hlog_lim
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_rhs
  have hpull : ∫ u in (-π)..π, (2 * Real.log (2 * |Real.sin (u / 2)|)) * Real.cos ((n : ℝ) * u) =
      2 * ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * Real.cos ((n : ℝ) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [hpull] at heq_lim
  have h2 : -2 * π / (n : ℝ) = 2 * (-π / (n : ℝ)) := by ring
  linarith

/-- The background torus shear `(torusU P y, 0)` is the exact SQG velocity of `P.b y`! -/
theorem torusU_isSQGVelocity {P : Profile} (hP : P.IsTorus) :
    IsSQGVelocity (fun q : ℝ × ℝ => P.b q.2) (fun q : ℝ × ℝ => (torusU P q.2, 0)) := by
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  have htp_cont : Continuous (WaveZ1.torusP P) := by
    have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
    rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
  have htp_per : Function.Periodic (WaveZ1.torusP P) (2 * π) := WaveZ1.torusP_periodic hP
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-π) π) htp_cont.continuousOn
  have htp_bdd : ∀ y : ℝ, |WaveZ1.torusP P y| ≤ max Mp 0 := fun y => by
    let y' := toIocMod Real.two_pi_pos (-π) y
    have hy'_mem : y' ∈ Icc (-π) π := by
      have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      exact ⟨hm.1.le, by linarith [hm.2]⟩
    have hy'_eq : WaveZ1.torusP P y = WaveZ1.torusP P y' := by
      have hsub := toIocMod_sub_self Real.two_pi_pos (-π) y
      rw [zsmul_eq_mul, Int.cast_neg] at hsub
      have hy_eq : y = y' + (toIocDiv Real.two_pi_pos (-π) y : ℝ) * (2 * π) := by dsimp only [y']; linarith
      rw [hy_eq]
      exact htp_per.int_mul (toIocDiv Real.two_pi_pos (-π) y) y'
    rw [hy'_eq]; exact (hMp y' hy'_mem).trans (le_max_left _ _)
  have hU_cont : Continuous (torusU P) := by
    have heq : torusU P = fun y => -(1 / π) * ∫ u in Ioc (-π) π,
        Real.log (2 * |Real.sin (u / 2)|) * WaveZ1.torusP P (y - u) := funext fun y => by
      rw [WaveZ1.torusU_eq_conv hP y, intervalIntegral.integral_of_le hpi_le]
    rw [heq]
    refine continuous_const.mul (continuous_of_dominated
      (bound := fun u => max Mp 0 * |Real.log (2 * |Real.sin (u / 2)|)|) ?_ ?_
      ((WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).norm.const_mul _) ?_)
    · intro y
      exact ((WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul
        (htp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · intro y
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (htp_bdd (y - u)) (abs_nonneg _)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u _ => ?_)
      exact continuous_const.mul (htp_cont.comp (continuous_id.sub continuous_const))
  have hU_per : Function.Periodic (torusU P) (2 * π) := WaveZ1.torusU_periodic hP
  -- Helper: 2D `fourierCoeff` of a `y`-only periodic continuous function `g q.2`!
  have hfc_y : ∀ (g : ℝ → ℝ), Continuous g → Function.Periodic g (2 * π) → ∀ k : ℤ × ℤ,
      fourierCoeff (fun q => (g q.2 : ℂ)) k =
        if k.1 = 0 then ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-π)..π, Complex.exp (-Complex.I * (k.2 : ℂ) * y) * (g y : ℂ)
        else 0 := fun g hg hgp k => by
    unfold fourierCoeff
    have hfact : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.1 * x + k.2 * y)) * (g y : ℂ)) =
        Complex.exp (-Complex.I * (k.1 : ℂ) * x) *
          ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.2 : ℂ) * y) * (g y : ℂ) := fun x => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
    simp_rw [hfact, intervalIntegral.integral_mul_const]
    have hx_int : ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.1 : ℂ) * x) =
        if k.1 = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
      by_cases hk1 : k.1 = 0
      · simp [hk1]
      · simp only [hk1, ite_false]
        have hc_ne : -Complex.I * (k.1 : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hk1)
        have hder : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
            HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (k.1 : ℂ) * t) / (-Complex.I * (k.1 : ℂ)))
              (Complex.exp (-Complex.I * (k.1 : ℂ) * x)) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (k.1 : ℂ) * (t : ℂ)) (-Complex.I * (k.1 : ℂ)) x := by
            have := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (k.1 : ℂ))
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
          have h2 := h1.cexp.div_const (-Complex.I * (k.1 : ℂ))
          refine h2.congr_deriv ?_
          field_simp [hc_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hexp2pi : Complex.exp (-Complex.I * (k.1 : ℂ) * ↑(2 * π)) = 1 := by
          have : -Complex.I * (k.1 : ℂ) * ↑(2 * π) = ((-k.1 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp2pi]; simp
    rw [hx_int]
    by_cases hk1 : k.1 = 0
    · simp only [hk1, ite_true]
      have hper_y : Function.Periodic (fun y : ℝ => Complex.exp (-Complex.I * (k.2 : ℂ) * y) * (g y : ℂ)) (2 * π) := fun y => by
        dsimp only
        rw [hgp y]; congr 1
        have : -Complex.I * (k.2 : ℂ) * ↑(y + 2 * π) =
            -Complex.I * (k.2 : ℂ) * y + ((-k.2 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hsh := hper_y.intervalIntegral_add_eq (-π) 0
      rw [show -π + 2 * π = π by ring, zero_add] at hsh
      rw [← hsh]
      have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [h2pi_ne]
    · simp [hk1]
  -- Fubini convolution identity for `∫ y in (-π)..π, exp(-I k₂ y) * torusU P y`:
  have hconv_fc : ∀ k2 : ℤ,
      ∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (torusU P y : ℂ) =
        -((1 / π : ℝ) : ℂ) *
          (∫ u in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * u) * (Real.log (2 * |Real.sin (u / 2)|) : ℂ)) *
          (∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (WaveZ1.torusP P y : ℂ)) := fun k2 => by
    let μI : Measure ℝ := volume.restrict (Ioc (-π) π)
    let F : ℝ × ℝ → ℂ := fun p =>
      Complex.exp (-Complex.I * (k2 : ℂ) * p.1) *
        ((Real.log (2 * |Real.sin (p.2 / 2)|) : ℂ) * (WaveZ1.torusP P (p.1 - p.2) : ℂ))
    have hF_int : Integrable F (μI.prod μI) := by
      have hmeas : AEStronglyMeasurable F (μI.prod μI) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * p.1)) (μI.prod μI) :=
          (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * p.1)).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (Real.log (2 * |Real.sin (p.2 / 2)|) : ℂ)) (μI.prod μI) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).aestronglyMeasurable).comp_snd
        have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => (WaveZ1.torusP P (p.1 - p.2) : ℂ)) (μI.prod μI) :=
          (Complex.continuous_ofReal.comp (htp_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
        exact h1.mul (h2.mul h3)
      have hdom : Integrable (fun p : ℝ × ℝ => (max Mp 0) * |Real.log (2 * |Real.sin (p.2 / 2)|)|) (μI.prod μI) :=
        (integrable_const (max Mp 0) (μ := μI)).mul_prod
          (WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).norm
      refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (-Complex.I * (k2 : ℂ) * p.1)‖ = 1 := by
        have : -Complex.I * (k2 : ℂ) * (p.1 : ℂ) = ↑(-((k2 : ℝ) * p.1)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul, mul_comm (|Real.log (2 * |Real.sin (p.2 / 2)|)|)]
      exact mul_le_mul_of_nonneg_right (htp_bdd (p.1 - p.2)) (abs_nonneg _)
    have hL : ∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (torusU P y : ℂ) =
        -((1 / π : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F p ∂(μI.prod μI) := by
      rw [intervalIntegral.integral_of_le hpi_le, MeasureTheory.integral_prod F hF_int, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [WaveZ1.torusU_eq_conv hP y, intervalIntegral.integral_of_le hpi_le]
      have hint_u : Integrable (fun u => Real.log (2 * |Real.sin (u / 2)|) * WaveZ1.torusP P (y - u)) μI := by
        refine ((WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
          ((WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.mul
            (htp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (htp_bdd (y - u)) (abs_nonneg _)
      have hof := Complex.ofRealCLM.integral_comp_comm hint_u
      simp only [Complex.ofRealCLM_apply] at hof
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
      change Complex.exp (-Complex.I * (k2 : ℂ) * y) *
          (-((1 / π : ℝ) : ℂ) * ↑(∫ u : ℝ, Real.log (2 * |Real.sin (u / 2)|) * WaveZ1.torusP P (y - u) ∂μI)) = _
      rw [← hof]
      have hpull1 : Complex.exp (-Complex.I * (k2 : ℂ) * y) *
          (-((1 / π : ℝ) : ℂ) * ∫ u : ℝ, ((Real.log (2 * |Real.sin (u / 2)|) * WaveZ1.torusP P (y - u) : ℝ) : ℂ) ∂μI) =
          -((1 / π : ℝ) : ℂ) * (Complex.exp (-Complex.I * (k2 : ℂ) * y) *
            ∫ u : ℝ, ((Real.log (2 * |Real.sin (u / 2)|) * WaveZ1.torusP P (y - u) : ℝ) : ℂ) ∂μI) := by ring
      rw [hpull1]
      congr 1
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [F, Complex.ofReal_mul]
    rw [hL, MeasureTheory.integral_prod_symm F hF_int]
    have hinner : ∀ u : ℝ, ∫ y : ℝ, F (y, u) ∂μI =
        (Complex.exp (-Complex.I * (k2 : ℂ) * u) * (Real.log (2 * |Real.sin (u / 2)|) : ℂ)) *
          ∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (WaveZ1.torusP P y : ℂ) := fun u => by
      have heq : ∀ y : ℝ, F (y, u) =
          (Complex.exp (-Complex.I * (k2 : ℂ) * u) * (Real.log (2 * |Real.sin (u / 2)|) : ℂ)) *
            (Complex.exp (-Complex.I * (k2 : ℂ) * ↑(y - u)) * (WaveZ1.torusP P (y - u) : ℂ)) := fun y => by
        simp only [F]
        have hexp : Complex.exp (-Complex.I * (k2 : ℂ) * y) =
            Complex.exp (-Complex.I * (k2 : ℂ) * u) * Complex.exp (-Complex.I * (k2 : ℂ) * ↑(y - u)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      simp_rw [heq]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← intervalIntegral.integral_of_le hpi_le]
      let ψ : ℝ → ℂ := fun t => Complex.exp (-Complex.I * (k2 : ℂ) * t) * (WaveZ1.torusP P t : ℂ)
      have hψ_per : Function.Periodic ψ (2 * π) := fun t => by
        simp only [ψ, htp_per t]; congr 1
        have : -Complex.I * (k2 : ℂ) * ↑(t + 2 * π) =
            -Complex.I * (k2 : ℂ) * t + ((-k2 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hch := intervalIntegral.integral_comp_sub_right ψ u (a := -π) (b := π)
      rw [hch]
      have hsh := hψ_per.intervalIntegral_add_eq (-π - u) (-π)
      simpa only [show -π - u + 2 * π = π - u by ring, show -π + 2 * π = π by ring] using hsh
    simp_rw [hinner]
    rw [MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hpi_le, mul_assoc]
  -- Also IBP for `∫ y in (-π)..π, exp(-I k₂ y) * torusP P y = -I k₂ * ∫ y in (-π)..π, exp(-I k₂ y) * P.b y`:
  have hibp_b : ∀ k2 : ℤ,
      ∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (WaveZ1.torusP P y : ℂ) =
        -Complex.I * (k2 : ℂ) * ∫ y in (-π)..π, Complex.exp (-Complex.I * (k2 : ℂ) * y) * (P.b y : ℂ) := fun k2 => by
    have hder : ∀ y ∈ uIcc (-π) π,
        HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * t) * (P.b t : ℂ))
          ((-Complex.I * (k2 : ℂ)) * (Complex.exp (-Complex.I * (k2 : ℂ) * y) * (P.b y : ℂ)) -
            Complex.exp (-Complex.I * (k2 : ℂ) * y) * (WaveZ1.torusP P y : ℂ)) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * t))
          ((-Complex.I * (k2 : ℂ)) * Complex.exp (-Complex.I * (k2 : ℂ) * y)) y := by
        have ha : HasDerivAt (fun t : ℝ => -Complex.I * (k2 : ℂ) * (t : ℂ)) (-Complex.I * (k2 : ℂ)) y := by
          have := (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (k2 : ℂ))
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
        simpa only [mul_comm] using ha.cexp
      have h2 : HasDerivAt (fun t : ℝ => (P.b t : ℂ)) (-(WaveZ1.torusP P y : ℂ)) y := by
        have hb : HasDerivAt P.b (-WaveZ1.torusP P y) y := by
          have := (hP.b_smooth.differentiable (by simp) y).hasDerivAt
          have htp := WaveZ1.torusP_eq_neg_deriv_b hP y
          rwa [show deriv P.b y = -WaveZ1.torusP P y by linarith] at this
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hb
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using hc
      exact (h1.mul h2).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun y : ℝ => (-Complex.I * (k2 : ℂ)) *
        (Complex.exp (-Complex.I * (k2 : ℂ) * y) * (P.b y : ℂ))) volume (-π) π :=
      (continuous_const.mul ((by fun_prop : Continuous fun y : ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * y)).mul
        (Complex.continuous_ofReal.comp hP.b_smooth.continuous))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ =>
        Complex.exp (-Complex.I * (k2 : ℂ) * y) * (WaveZ1.torusP P y : ℂ)) volume (-π) π :=
      ((by fun_prop : Continuous fun y : ℝ => Complex.exp (-Complex.I * (k2 : ℂ) * y)).mul
        (Complex.continuous_ofReal.comp htp_cont)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have hbdy : Complex.exp (-Complex.I * (k2 : ℂ) * ↑π) * (P.b π : ℂ) -
        Complex.exp (-Complex.I * (k2 : ℂ) * ↑(-π)) * (P.b (-π) : ℂ) = 0 := by
      rw [torus_b_even hP π]
      have hexp : Complex.exp (-Complex.I * (k2 : ℂ) * ↑π) = Complex.exp (-Complex.I * (k2 : ℂ) * ↑(-π)) := by
        have : -Complex.I * (k2 : ℂ) * ↑π =
            -Complex.I * (k2 : ℂ) * ↑(-π) + ((-k2 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp, sub_self]
    rw [hbdy] at hftc
    exact (sub_eq_zero.mp hftc).symm
  refine ⟨(hU_cont.comp continuous_snd).prodMk continuous_const,
    fun x y => ⟨rfl, Prod.ext (hU_per y) rfl⟩, ?_, ?_, ?_⟩
  · -- `k = (0, 0)` first component:
    change fourierCoeff (fun q : ℝ × ℝ => (torusU P q.2 : ℂ)) (0, 0) = 0
    rw [hfc_y (torusU P) hU_cont hU_per (0, 0)]
    simp only [ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [show (∫ y in (-π)..π, (torusU P y : ℂ)) =
        ∫ y in (-π)..π, Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * y) * (torusU P y : ℂ) by simp]
    rw [hconv_fc 0, hibp_b 0]
    simp
  · -- `k = (0, 0)` second component:
    simp [fourierCoeff]
  · intro k hk
    constructor
    · rw [hfc_y (torusU P) hU_cont hU_per k, hfc_y P.b hP.b_smooth.continuous (torus_b_periodic hP) k]
      by_cases hk1 : k.1 = 0
      · simp only [hk1, ite_true]
        have hk2 : k.2 ≠ 0 := fun h0 => hk (Prod.ext hk1 h0)
        rw [Int.cast_zero, show √((0 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) = |(k.2 : ℝ)| by simp [Real.sqrt_sq_eq_abs]]
        rw [hconv_fc k.2, hibp_b k.2]
        -- Evaluate `∫ u in (-π)..π, exp(-I k₂ u) * log(2 |sin(u/2)|) = -π / |k₂|`!
        have hlog_fc : ∫ u in (-π)..π, Complex.exp (-Complex.I * (k.2 : ℂ) * u) *
            (Real.log (2 * |Real.sin (u / 2)|) : ℂ) = ((-π / |(k.2 : ℝ)| : ℝ) : ℂ) := by
          have heuler : ∀ u : ℝ, Complex.exp (-Complex.I * (k.2 : ℂ) * u) * (Real.log (2 * |Real.sin (u / 2)|) : ℂ) =
              ((Real.log (2 * |Real.sin (u / 2)|) * Real.cos ((k.2 : ℝ) * u) : ℝ) : ℂ) -
              Complex.I * ((Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u) : ℝ) : ℂ) := fun u => by
            have : -Complex.I * (k.2 : ℂ) * (u : ℂ) = ↑(-((k.2 : ℝ) * u)) * Complex.I := by push_cast; ring
            rw [this, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
            push_cast; ring
          simp_rw [heuler]
          have hlog_ii : IntervalIntegrable (fun u => Real.log (2 * |Real.sin (u / 2)|)) volume (-π) π :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr
              (WaveZ1.integrableOn_log_two_abs_sin.mono_set Ioc_subset_Icc_self)
          have hi_cos : IntervalIntegrable (fun u => Real.log (2 * |Real.sin (u / 2)|) * Real.cos ((k.2 : ℝ) * u))
              volume (-π) π := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le] at hlog_ii ⊢
            refine hlog_ii.norm.mono' (hlog_ii.aestronglyMeasurable.mul (by fun_prop : Continuous fun u => Real.cos ((k.2 : ℝ) * u)).aestronglyMeasurable)
              (Eventually.of_forall fun u => ?_)
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          have hi_sin : IntervalIntegrable (fun u => Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u))
              volume (-π) π := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le] at hlog_ii ⊢
            refine hlog_ii.norm.mono' (hlog_ii.aestronglyMeasurable.mul (by fun_prop : Continuous fun u => Real.sin ((k.2 : ℝ) * u)).aestronglyMeasurable)
              (Eventually.of_forall fun u => ?_)
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          have hi_cosC : IntervalIntegrable (fun u => ((Real.log (2 * |Real.sin (u / 2)|) * Real.cos ((k.2 : ℝ) * u) : ℝ) : ℂ))
              volume (-π) π :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr
              (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp hi_cos))
          have hi_sinC : IntervalIntegrable (fun u => ((Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u) : ℝ) : ℂ))
              volume (-π) π :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mpr
              (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le).mp hi_sin))
          rw [intervalIntegral.integral_sub hi_cosC (hi_sinC.const_mul Complex.I),
            intervalIntegral.integral_const_mul]
          have hof1 := Complex.ofRealCLM.intervalIntegral_comp_comm hi_cos
          have hof2 := Complex.ofRealCLM.intervalIntegral_comp_comm hi_sin
          simp only [Complex.ofRealCLM_apply] at hof1 hof2
          rw [hof1, hof2]
          -- Odd `sin` integral is `0`!
          have hsin0 : ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u) = 0 := by
            have hneg := intervalIntegral.integral_comp_neg
              (fun u => Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u)) (a := -π) (b := π)
            simp only [neg_neg] at hneg
            have hodd : ∀ u : ℝ, Real.log (2 * |Real.sin (-u / 2)|) * Real.sin ((k.2 : ℝ) * -u) =
                -(Real.log (2 * |Real.sin (u / 2)|) * Real.sin ((k.2 : ℝ) * u)) := fun u => by
              rw [neg_div, Real.sin_neg, abs_neg, mul_neg, Real.sin_neg]; ring
            simp_rw [hodd, intervalIntegral.integral_neg] at hneg
            linarith
          rw [hsin0, Complex.ofReal_zero, mul_zero, sub_zero]
          congr 1
          have hcos_abs : ∀ u : ℝ, Real.cos ((k.2 : ℝ) * u) = Real.cos ((k.2.natAbs : ℝ) * u) := fun u => by
            rcases le_or_gt 0 k.2 with h | h
            · have h1 : (k.2.natAbs : ℤ) = k.2 := Int.natAbs_of_nonneg h
              have h2 : (k.2.natAbs : ℝ) = (k.2 : ℝ) := by rw [← Int.cast_natCast, h1]
              rw [h2]
            · have h1 : (k.2.natAbs : ℤ) = -k.2 := Int.ofNat_natAbs_of_nonpos h.le
              have h2 : (k.2.natAbs : ℝ) = -(k.2 : ℝ) := by rw [← Int.cast_natCast, h1, Int.cast_neg]
              rw [h2, neg_mul, Real.cos_neg]
          simp_rw [hcos_abs]
          rw [integral_log_two_sin_mul_cos (Int.natAbs_pos.mpr hk2)]
          congr 1
          have habs_nat : |(k.2 : ℝ)| = (k.2.natAbs : ℝ) := by
            rcases le_or_gt 0 k.2 with h | h
            · have h1 : (k.2.natAbs : ℤ) = k.2 := Int.natAbs_of_nonneg h
              have h2 : (k.2.natAbs : ℝ) = (k.2 : ℝ) := by rw [← Int.cast_natCast, h1]
              rw [h2, abs_of_nonneg (by exact_mod_cast h)]
            · have h1 : (k.2.natAbs : ℤ) = -k.2 := Int.ofNat_natAbs_of_nonpos h.le
              have h2 : (k.2.natAbs : ℝ) = -(k.2 : ℝ) := by rw [← Int.cast_natCast, h1, Int.cast_neg]
              rw [h2, abs_of_neg (by exact_mod_cast h)]
          rw [habs_nat]
        rw [hlog_fc]
        have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
        have hk2_abs_pos : 0 < |(k.2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk2)
        have hk2_ne : ((|(k.2 : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk2_abs_pos.ne'
        push_cast
        field_simp [hpi_ne, hk2_ne]
      · simp [hk1]
    · -- Second component: `u₂ = 0`, and `k.1 * fourierCoeff (P.b) k = 0`!
      rw [hfc_y P.b hP.b_smooth.continuous (torus_b_periodic hP) k]
      have h0 : fourierCoeff (fun _ : ℝ × ℝ => ((0 : ℝ) : ℂ)) k = 0 := by simp [fourierCoeff]
      rw [h0]
      by_cases hk1 : k.1 = 0 <;> simp [hk1]

/-- Exact background shear splitting at `Z = 0`:
`(torusU P q.2, 0) = (Tcut ϱ d 1 P 0 (fun r => P.p r.2) q, 0) - ∫_{-π}^π ∫_{P.E} P.p y' • Φfar(q.1 - x', q.2 - y')`. -/
theorem torusU_eq_Tcut_add_u_far (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    torusU P q.2 = Tcut ϱ d 1 P 0 (fun r => P.p r.2) q -
        ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (q.1 - x', q.2 - y')).1 ∧
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (q.1 - x', q.2 - y')).2 = 0 := by
  have hZ0_sm : SmoothBdd P (0 : ℝ × ℝ → ℝ) := fun m => ⟨0, by
    refine ⟨contDiffOn_const, fun k _ _ _ => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => (0 : ℝ)) (univ ×ˢ P.E) _‖ ≤ 0
      rw [iteratedFDerivWithin_const_of_ne hk]; simp⟩
  have hZ0_small : SmallZ P 1 0 0 (0 : ℝ × ℝ → ℝ) := by
    refine ⟨le_rfl, le_rfl, fun _ _ => by simp, ⟨contDiffOn_const, fun k _ _ _ => by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => (0 : ℝ)) (univ ×ˢ P.E) _‖ ≤ 0
        rw [iteratedFDerivWithin_const_of_ne hk]; simp⟩, by linarith [hP.lo_pos, hP.lo_lt_hi], by norm_num⟩
  have hZ0_per : PerX 1 (0 : ℝ × ℝ → ℝ) := fun _ => rfl
  have hgs0 : graphScalarT P (0 : ℝ × ℝ → ℝ) = fun z => P.b z.2 := by
    funext z
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hz_per : Periodic2 (graphScalarT P (0 : ℝ × ℝ → ℝ)) :=
      (graphScalarT_c1 hP hZ0_small hZ0_per (by linarith [hP.hi_lt_pi])).2
    -- Reduce `z.2` mod `2π` to `Ioc (-π) π`!
    let y' := toIocMod Real.two_pi_pos (-π) z.2
    have hy'_mem : y' ∈ Ioc (-π) π := by
      simpa only [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc Real.two_pi_pos (-π) z.2
    have hshift_eq : z.2 = y' + (toIocDiv Real.two_pi_pos (-π) z.2 : ℤ) * (2 * π) := by
      have h := toIocMod_sub_self Real.two_pi_pos (-π) z.2
      rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [y']; linarith
    have h1 : graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, z.2) = graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, y') := by
      have hper_y : Function.Periodic (fun y => graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, y)) (2 * π) := fun y =>
        (hz_per z.1 y).2
      rw [hshift_eq]
      exact hper_y.int_mul _ _
    have h2 : P.b z.2 = P.b y' := by
      rw [hshift_eq]
      exact (torus_b_periodic hP).int_mul _ _
    rw [h1, h2]
    rcases eq_or_lt_of_le hy'_mem.2 with hy_pi | hy_lt
    · rw [hy_pi]
      have hcont : Continuous (fun y => graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, y)) :=
        (graphScalarT_c1 hP hZ0_small hZ0_per (by linarith [hP.hi_lt_pi])).1.continuous.comp
          (continuous_const.prodMk continuous_id)
      have hlim1 : Tendsto (fun n : ℕ => graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, π - 1 / ((n : ℝ) + 2)))
          atTop (𝓝 (graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, π))) :=
        hcont.continuousAt.tendsto.comp (by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_def]; push_cast; ring
          simpa only [sub_zero] using tendsto_const_nhds.sub h1)
      have hlim2 : Tendsto (fun n : ℕ => P.b (π - 1 / ((n : ℝ) + 2))) atTop (𝓝 (P.b π)) :=
        hP.b_smooth.continuous.continuousAt.tendsto.comp (by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_def]; push_cast; ring
          simpa only [sub_zero] using tendsto_const_nhds.sub h1)
      have hev : ∀ n : ℕ, graphScalarT P (0 : ℝ × ℝ → ℝ) (z.1, π - 1 / ((n : ℝ) + 2)) =
          P.b (π - 1 / ((n : ℝ) + 2)) := fun n => by
        have hlt : |π - 1 / ((n : ℝ) + 2)| < π := by
          have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          rw [abs_lt]; constructor <;> linarith [pi_gt_three]
        rw [graphScalarT_eq_stripOfTorus hP 0 (abs_lt.mp hlt)]
        have hgs_s0 : graphScalar (stripOfTorus P) (0 : ℝ × ℝ → ℝ) (z.1, π - 1 / ((n : ℝ) + 2)) =
            (stripOfTorus P).b (π - 1 / ((n : ℝ) + 2)) :=
          graphScalar_flat (stripOfTorus P) (stripOfTorus_isStrip hP) (z.1, π - 1 / ((n : ℝ) + 2))
        rw [hgs_s0]
        unfold stripOfTorus; dsimp only
        simp only [hlt.le, ite_true]
        have hc0 : P.b 0 - P.b π ≠ 0 := (torus_b_zero_sub_pi_pos hP).ne'
        field_simp [hc0]; ring
      simp_rw [hev] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    · have hlt : |y'| < π := abs_lt.mpr ⟨hy'_mem.1, hy_lt⟩
      rw [graphScalarT_eq_stripOfTorus hP 0 (abs_lt.mp hlt)]
      have hval : graphScalar (stripOfTorus P) (0 : ℝ × ℝ → ℝ) (z.1, y') = (stripOfTorus P).b y' :=
        graphScalar_flat (stripOfTorus P) (stripOfTorus_isStrip hP) (z.1, y')
      rw [hval]
      unfold stripOfTorus; dsimp only
      simp only [hlt.le, ite_true]
      have hc0 : P.b 0 - P.b π ≠ 0 := (torus_b_zero_sub_pi_pos hP).ne'
      field_simp [hc0]; ring
  have hfar := far_repr_c1 ϱ hd hd' ((hP.b_smooth.of_le (by simp)).comp contDiff_snd)
    (fun x y => ⟨rfl, torus_b_periodic hP y⟩) (torusU_isSQGVelocity hP) q
  change (torusU P q.2, 0) - Kd ϱ d (fun z => P.b z.2) q =
    ∫ y in cell, (fun z => P.b z.2) (q - y) • farKernel ϱ d y at hfar
  rw [← hgs0] at hfar
  have hKd := Kd_graphScalarT_eq_Tcut ϱ hd hd' hP hd_hi hZ0_sm hZ0_small (by positivity) hZ0_per hq
  have huf := u_far_graphScalarT_eq ϱ hd hd' hP hZ0_small (by linarith [hP.hi_lt_pi]) hZ0_per hq
  simp only [Pi.zero_apply, add_zero, sub_self, deriv_const', mul_zero] at hKd huf
  have hTcut0 : Tcut ϱ d 1 P 0 (fun _ => (0 : ℝ)) q = 0 := by simp [Tcut]
  rw [hTcut0] at hKd
  rw [hKd, huf] at hfar
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have htp_cont : Continuous (WaveZ1.torusP P) := by
    have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
    rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
  have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y' hy' =>
    (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
      by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm
  obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  have hint_x : IntervalIntegrable (fun x' => ∫ y' in P.E, P.p y' • Φfar ϱ d (q.1 - x', q.2 - y')) volume (-π) π := by
    have hc : Continuous (fun x' => ∫ y' in P.E, P.p y' • Φfar ϱ d (q.1 - x', q.2 - y')) := by
      obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn htp_cont.continuousOn
      obtain ⟨CΦ, hCΦ_nn, hCΦ⟩ := (Φfar_contDiff_and_bound ϱ hd hd').2 0 (|q.2| + P.hi)
        (by linarith [abs_nonneg q.2, hP.lo_pos, hP.lo_lt_hi])
      refine continuous_of_dominated (bound := fun _ => max Mp 0 * CΦ) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · intro x'
        exact (hc_p.smul (hΦ_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn).aestronglyMeasurable
          (measurableSet_E hP.lo_pos)
      · intro x'
        refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hp : |P.p y'| ≤ max Mp 0 := by
          rw [← WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
            by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩]
          exact (hMp y' hy').trans (le_max_left _ _)
        have harg : |q.2 - y'| ≤ |q.2| + P.hi := (abs_sub q.2 y').trans (by linarith [hy'.2])
        have hΦ0 := hCΦ 0 le_rfl (q.1 - x', q.2 - y') harg
        rw [norm_iteratedFDeriv_zero] at hΦ0
        exact mul_le_mul hp hΦ0 (norm_nonneg _) (le_max_right _ _)
      · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' _ => ?_)
        exact (hΦ_cd.continuous.comp ((continuous_const.fun_sub continuous_id).prodMk continuous_const)).const_smul (P.p y')
    exact hc.intervalIntegrable _ _
  have hint_y : ∀ x' : ℝ, IntegrableOn (fun y' => P.p y' • Φfar ϱ d (q.1 - x', q.2 - y')) P.E := fun x' =>
    (hc_p.smul (hΦ_cd.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn).integrableOn_compact hE_comp
  have h1 := congrArg Prod.fst hfar
  have h2 := congrArg Prod.snd hfar
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, sub_zero] at h1 h2
  have hfst_int : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (q.1 - x', q.2 - y')).1 =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (q.1 - x', q.2 - y')).1 := by
    have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint_x
    simp only [ContinuousLinearMap.coe_fst'] at ha
    rw [← ha]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    have hb := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hint_y x')
    simpa only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] using hb.symm
  have hsnd_int : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (q.1 - x', q.2 - y')).2 =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (q.1 - x', q.2 - y')).2 := by
    have ha := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint_x
    simp only [ContinuousLinearMap.coe_snd'] at ha
    rw [← ha]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    have hb := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hint_y x')
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] using hb.symm
  rw [hfst_int] at h1
  rw [hsnd_int] at h2
  exact ⟨by linarith, by linarith⟩

section TorusExt
open Classical

/-- `2π`-periodic zero-extension of `P.p y * A y` for a function `A` defined on `P.E`. -/
def torusExt (P : Profile) (A : ℝ → ℝ) (y : ℝ) : ℝ :=
  if toIocMod Real.two_pi_pos (-π) y ∈ P.E then
    WaveZ1.torusP P y * A (toIocMod Real.two_pi_pos (-π) y)
  else 0

lemma torusExt_periodic {P : Profile} (hP : P.IsTorus) (A : ℝ → ℝ) :
    Function.Periodic (torusExt P A) (2 * π) := fun y => by
  unfold torusExt
  rw [toIocMod_add_right, WaveZ1.torusP_periodic hP y]

lemma torusExt_eq_on_Icc {P : Profile} (hP : P.IsTorus) (A : ℝ → ℝ) {y : ℝ} (hy : y ∈ Icc (-π) π) :
    torusExt P A y = if y ∈ P.E then P.p y * A y else 0 := by
  unfold torusExt
  rcases eq_or_lt_of_le hy.1 with rfl | hy1
  · have hmod : toIocMod Real.two_pi_pos (-π) (-π) = π := by
      rw [← toIocMod_add_right Real.two_pi_pos (-π) (-π), show -π + 2 * π = π by ring]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [pi_pos], by linarith⟩
    have hnot : π ∉ P.E := fun h => by linarith [abs_le.mp h.2, hP.hi_lt_pi]
    have hnot2 : -π ∉ P.E := fun h => by
      have := h.2; rw [abs_neg, abs_of_pos pi_pos] at this; linarith [hP.hi_lt_pi]
    rw [hmod]; simp [hnot, hnot2]
  · have hmod : toIocMod Real.two_pi_pos (-π) y = y :=
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hy1, by linarith [hy.2]⟩
    rw [hmod, WaveZ1.torusP_eq_p_on_Icc hP hy]

lemma torusExt_c1 {P : Profile} (hP : P.IsTorus) {A : ℝ → ℝ} (hA : ContDiffOn ℝ 1 A P.E) :
    ContDiff ℝ 1 (torusExt P A) := by
  have h2pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have htp_sm : ContDiff ℝ ∞ (WaveZ1.torusP P) := by
    have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
    rw [heq]
    have hd : ContDiff ℝ ∞ (deriv P.b) := by
      have hbs := hP.b_smooth
      rw [contDiff_infty] at hbs ⊢
      intro n
      have h1 := hbs (n + 1)
      exact (contDiff_succ_iff_deriv.mp h1).2.2
    exact hd.neg
  -- `WaveZ1.torusP P` and its derivative vanish on `Icc (-π) π \ (Ioo P.lo P.hi ∪ Ioo (-P.hi) (-P.lo))`!
  have htp_zero_out : ∀ y ∈ Icc (-π) π, |y| ∉ Ioo P.lo P.hi →
      WaveZ1.torusP P y = 0 ∧ deriv (WaveZ1.torusP P) y = 0 := fun y hy hnot => by
    have hφ0 : P.φ y = 0 := by
      rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hnot; exact hP.φ_zero y ⟨h0, hy.2⟩ hnot
      · rw [abs_of_neg h0] at hnot; rw [← hP.φ_even]; exact hP.φ_zero (-y) ⟨by linarith, by linarith [hy.1]⟩ hnot
    have h1 : WaveZ1.torusP P y = 0 := by simp [WaveZ1.torusP, hφ0]
    have h2 : deriv (WaveZ1.torusP P) y = 0 := by
      have hφ_cd : ContDiff ℝ ∞ P.φ := hP.φ_smooth
      have hsq_der : HasDerivAt (fun t => P.φ t ^ 2) 0 y := by
        have hd : HasDerivAt (fun t => P.φ t * P.φ t) (deriv P.φ y * P.φ y + P.φ y * deriv P.φ y) y :=
          (hφ_cd.differentiable (by simp) y).hasDerivAt.mul (hφ_cd.differentiable (by simp) y).hasDerivAt
        have hsq_eq : (fun t => P.φ t ^ 2) = fun t => P.φ t * P.φ t := funext fun t => sq (P.φ t)
        rw [hsq_eq]
        simpa only [hφ0, zero_mul, mul_zero, add_zero] using hd
      have hlim : Tendsto (fun t => (WaveZ1.torusP P t - 0) / (t - y)) (𝓝[≠] y) (𝓝 0) := by
        have hlim0 : Tendsto (fun t => (P.φ t ^ 2 - 0) / (t - y)) (𝓝[≠] y) (𝓝 0) := by
          rw [hasDerivAt_iff_tendsto_slope] at hsq_der
          refine hsq_der.congr fun t => ?_
          simp only [slope_def_field, hφ0, zero_pow two_ne_zero]
        rw [tendsto_zero_iff_norm_tendsto_zero] at hlim0 ⊢
        refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hlim0
        simp only [sub_zero, Real.norm_eq_abs, abs_div, WaveZ1.torusP, abs_mul, abs_pow, abs_abs]
        have hsgn : |Real.sign (Real.sin t)| ≤ 1 := by
          rcases lt_trichotomy (Real.sin t) 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        have hle : |Real.sign (Real.sin t)| * |P.φ t| ^ 2 ≤ |P.φ t| ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hsgn
        exact div_le_div_of_nonneg_right hle (abs_nonneg _)
      have hslope : Tendsto (slope (WaveZ1.torusP P) y) (𝓝[≠] y) (𝓝 0) :=
        hlim.congr fun t => by simp only [slope_def_field, h1]
      exact (hasDerivAt_iff_tendsto_slope.mpr hslope).deriv
    exact ⟨h1, h2⟩
  -- Define the candidate continuous derivative `g`:
  let g : ℝ → ℝ := fun y =>
    if toIocMod Real.two_pi_pos (-π) y ∈ P.E then
      deriv (WaveZ1.torusP P) y * A (toIocMod Real.two_pi_pos (-π) y) +
      WaveZ1.torusP P y * derivWithin A P.E (toIocMod Real.two_pi_pos (-π) y)
    else 0
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have hA_cont : ContinuousOn A P.E := hA.continuousOn
  have hA'_cont : ContinuousOn (derivWithin A P.E) P.E := by
    have huniq : UniqueDiffOn ℝ P.E := by
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]
      intro x hx
      rcases hx with hx | hx
      · exact (uniqueDiffOn_Icc (by linarith [hP.lo_lt_hi]) x hx).mono Set.subset_union_left
      · exact (uniqueDiffOn_Icc hP.lo_lt_hi x hx).mono Set.subset_union_right
    have hfd : ContinuousOn (fderivWithin ℝ A P.E) P.E := hA.continuousOn_fderivWithin huniq (by norm_num)
    have heq : ∀ y ∈ P.E, derivWithin A P.E y = fderivWithin ℝ A P.E y 1 := fun y _ => rfl
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd).congr heq
  obtain ⟨MA, hMA⟩ := hE_comp.exists_bound_of_continuousOn hA_cont
  obtain ⟨MA', hMA'⟩ := hE_comp.exists_bound_of_continuousOn hA'_cont
  -- Show `HasDerivAt (torusExt P A) (g y) y` and `ContinuousAt g y` for every `y : ℝ`!
  have hper_g : Function.Periodic g (2 * π) := fun y => by
    dsimp only [g]
    rw [toIocMod_add_right, WaveZ1.torusP_periodic hP y]
    have hd_per : deriv (WaveZ1.torusP P) (y + 2 * π) = deriv (WaveZ1.torusP P) y := by
      have h1 : (fun t => WaveZ1.torusP P (t + 2 * π)) = WaveZ1.torusP P := funext (WaveZ1.torusP_periodic hP)
      have := congrArg (fun f => deriv f y) h1
      rwa [deriv_comp_add_const] at this
    rw [hd_per]
  have hderiv_and_cont : ∀ y : ℝ, HasDerivAt (torusExt P A) (g y) y ∧ ContinuousAt g y := by
    -- Reduce to `y ∈ Ioc (-π) π` by `2π`-periodicity!
    suffices hloc : ∀ y ∈ Ioc (-π) π, HasDerivAt (torusExt P A) (g y) y ∧ ContinuousAt g y by
      intro y
      let y' := toIocMod Real.two_pi_pos (-π) y
      let k : ℤ := toIocDiv Real.two_pi_pos (-π) y
      have hy'_mem : y' ∈ Ioc (-π) π := by
        simpa only [show -π + 2 * π = π by ring] using toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      have hshift : y = y' + (k : ℝ) * (2 * π) := by
        have h := toIocMod_sub_self Real.two_pi_pos (-π) y
        rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [y', k]; linarith
      obtain ⟨hd, hc⟩ := hloc y' hy'_mem
      have heq_f : torusExt P A = fun t => torusExt P A (t - (k : ℝ) * (2 * π)) := funext fun t => by
        have h1 := (torusExt_periodic hP A).int_mul k (t - (k : ℝ) * (2 * π))
        rw [show t - (k : ℝ) * (2 * π) + (k : ℝ) * (2 * π) = t by ring] at h1
        exact h1
      have heq_g : g = fun t => g (t - (k : ℝ) * (2 * π)) := funext fun t => by
        have h1 := hper_g.int_mul k (t - (k : ℝ) * (2 * π))
        rw [show t - (k : ℝ) * (2 * π) + (k : ℝ) * (2 * π) = t by ring] at h1
        exact h1
      have hgy : g y = g y' := by
        rw [hshift]; exact hper_g.int_mul k y'
      have hy_sub : y - (k : ℝ) * (2 * π) = y' := by linarith
      constructor
      · rw [heq_f, hgy]
        have hsub : HasDerivAt (fun t : ℝ => t - (k : ℝ) * (2 * π)) 1 y := by
          simpa only [sub_zero] using (hasDerivAt_id' y).sub_const ((k : ℝ) * (2 * π))
        have hd' : HasDerivAt (torusExt P A) (g y') (y - (k : ℝ) * (2 * π)) := by rwa [hy_sub]
        simpa only [Function.comp_def, mul_one] using hd'.comp y hsub
      · rw [heq_g]
        have hsub_cont : ContinuousAt (fun t : ℝ => t - (k : ℝ) * (2 * π)) y :=
          continuousAt_id.sub continuousAt_const
        have hc' : ContinuousAt g (y - (k : ℝ) * (2 * π)) := by rwa [hy_sub]
        exact hc'.comp (f := fun t => t - (k : ℝ) * (2 * π)) hsub_cont
    intro y hy
    have hmod_y : toIocMod h2pi (-π) y = y :=
      (toIocMod_eq_self h2pi).mpr ⟨hy.1, by linarith [hy.2]⟩
    -- Case 1: `|y| ∈ Ioo P.lo P.hi` (interior of `P.E`)
    by_cases hint : |y| ∈ Ioo P.lo P.hi
    · let U : Set ℝ := (Ioi (-π) ∩ Iio π) ∩ abs ⁻¹' Ioo P.lo P.hi
      have hopen : IsOpen U := (isOpen_Ioi.inter isOpen_Iio).inter (isOpen_Ioo.preimage continuous_abs)
      have hy_in : y ∈ U :=
        ⟨⟨hy.1, lt_of_le_of_lt (le_abs_self y) (lt_trans hint.2 hP.hi_lt_pi)⟩, hint⟩
      have hev_eq : torusExt P A =ᶠ[𝓝 y] fun t => WaveZ1.torusP P t * A t := by
        filter_upwards [hopen.mem_nhds hy_in] with t ht
        have ht1 : -π < t := ht.1.1
        have ht2 : t < π := ht.1.2
        have htE : t ∈ P.E := ⟨ht.2.1.le, ht.2.2.le⟩
        rw [torusExt_eq_on_Icc hP A ⟨ht1.le, ht2.le⟩, WaveZ1.torusP_eq_p_on_Icc hP ⟨ht1.le, ht2.le⟩]
        simp [htE]
      have hev_g : g =ᶠ[𝓝 y] fun t => deriv (WaveZ1.torusP P) t * A t + WaveZ1.torusP P t * derivWithin A P.E t := by
        filter_upwards [hopen.mem_nhds hy_in] with t ht
        have ht1 : -π < t := ht.1.1
        have ht2 : t < π := ht.1.2
        have htE : t ∈ P.E := ⟨ht.2.1.le, ht.2.2.le⟩
        have hm : toIocMod h2pi (-π) t = t := (toIocMod_eq_self h2pi).mpr ⟨ht1, by linarith⟩
        simp only [g, hm, htE, ite_true]
      have hE_nhds : P.E ∈ 𝓝 y := Filter.mem_of_superset (hopen.mem_nhds hy_in) fun t ht => ⟨ht.2.1.le, ht.2.2.le⟩
      have hA_der : HasDerivAt A (derivWithin A P.E y) y :=
        (hA.differentiableOn one_ne_zero y ⟨hint.1.le, hint.2.le⟩).hasDerivWithinAt.hasDerivAt hE_nhds
      have htp_der : HasDerivAt (WaveZ1.torusP P) (deriv (WaveZ1.torusP P) y) y :=
        (htp_sm.differentiable (by simp) y).hasDerivAt
      constructor
      · have hprod := htp_der.mul hA_der
        have hyE : y ∈ P.E := ⟨hint.1.le, hint.2.le⟩
        have hgy : g y = deriv (WaveZ1.torusP P) y * A y + WaveZ1.torusP P y * derivWithin A P.E y := by
          simp only [g, hmod_y, hyE, ite_true]
        rw [hgy]
        exact hprod.congr_of_eventuallyEq hev_eq
      · have hc_rhs : ContinuousAt (fun t => deriv (WaveZ1.torusP P) t * A t +
            WaveZ1.torusP P t * derivWithin A P.E t) y :=
          ((htp_sm.continuous_deriv (by simp)).continuousAt.mul (hA_cont.continuousAt hE_nhds)).add
            (htp_sm.continuous.continuousAt.mul (hA'_cont.continuousAt hE_nhds))
        exact hc_rhs.congr hev_g.symm
    · -- Case 2: `|y| ∉ Ioo P.lo P.hi`! Both `torusExt P A y = 0` and `g y = 0`!
      obtain ⟨htp0, htp'0⟩ := htp_zero_out y (Ioc_subset_Icc_self hy) hint
      have hf0 : torusExt P A y = 0 := by
        unfold torusExt; split_ifs <;> simp [htp0]
      have hg0 : g y = 0 := by
        dsimp only [g]; split_ifs <;> simp [htp0, htp'0]
      constructor
      · -- Show `(torusExt P A t - 0) / (t - y) → 0` as `t → y`!
        rw [hg0, hasDerivAt_iff_tendsto_slope]
        have hlim_tp : Tendsto (fun t => (WaveZ1.torusP P t - 0) / (t - y)) (𝓝[≠] y) (𝓝 0) := by
          have hd := (htp_sm.differentiable (by simp) y).hasDerivAt
          rw [htp'0, hasDerivAt_iff_tendsto_slope] at hd
          exact hd.congr fun t => by simp only [slope_def_field, htp0]
        have hlim_bd : Tendsto (fun t => (max MA 0) * |(WaveZ1.torusP P t - 0) / (t - y)|) (𝓝[≠] y) (𝓝 0) := by
          have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hlim_tp).const_mul (max MA 0)
          simpa only [Real.norm_eq_abs, mul_zero] using h1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hlim_bd
        simp only [slope_def_field, hf0, sub_zero, Real.norm_eq_abs, abs_div, abs_abs]
        unfold torusExt
        split_ifs with ht
        · rw [abs_mul, mul_comm |WaveZ1.torusP P t|, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right ((hMA _ ht).trans (le_max_left _ _)) (by positivity)
        · simp; positivity
      · -- Show `g t → 0 = g y` as `t → y`!
        rw [ContinuousAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
        have hlim_bd : Tendsto (fun t => max MA 0 * |deriv (WaveZ1.torusP P) t| +
            max MA' 0 * |WaveZ1.torusP P t|) (𝓝 y) (𝓝 0) := by
          have h1 : Tendsto (fun t => |deriv (WaveZ1.torusP P) t|) (𝓝 y) (𝓝 0) := by
            have hc := ((htp_sm.continuous_deriv (by simp)).continuousAt (x := y)).abs.tendsto
            simpa only [htp'0, abs_zero] using hc
          have h2 : Tendsto (fun t => |WaveZ1.torusP P t|) (𝓝 y) (𝓝 0) := by
            have hc := (htp_sm.continuous.continuousAt (x := y)).abs.tendsto
            simpa only [htp0, abs_zero] using hc
          simpa only [mul_zero, add_zero] using (h1.const_mul (max MA 0)).add (h2.const_mul (max MA' 0))
        refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hlim_bd
        dsimp only [g]
        split_ifs with ht
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
          calc |deriv (WaveZ1.torusP P) t * A (toIocMod Real.two_pi_pos (-π) t) +
                WaveZ1.torusP P t * derivWithin A P.E (toIocMod Real.two_pi_pos (-π) t)|
              ≤ |deriv (WaveZ1.torusP P) t * A (toIocMod Real.two_pi_pos (-π) t)| +
                |WaveZ1.torusP P t * derivWithin A P.E (toIocMod Real.two_pi_pos (-π) t)| := abs_add_le _ _
            _ = |deriv (WaveZ1.torusP P) t| * |A (toIocMod Real.two_pi_pos (-π) t)| +
                |WaveZ1.torusP P t| * |derivWithin A P.E (toIocMod Real.two_pi_pos (-π) t)| := by rw [abs_mul, abs_mul]
            _ ≤ max MA 0 * |deriv (WaveZ1.torusP P) t| + max MA' 0 * |WaveZ1.torusP P t| := by
                rw [mul_comm (max MA 0), mul_comm (max MA' 0)]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left ((hMA _ ht).trans (le_max_left _ _)) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left ((hMA' _ ht).trans (le_max_left _ _)) (abs_nonneg _))
        · simp; positivity
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hderiv_and_cont y).1.differentiableAt, ?_⟩
  have hdeq : deriv (torusExt P A) = g := funext fun y => (hderiv_and_cont y).1.deriv
  rw [hdeq]
  exact continuous_iff_continuousAt.mpr fun y => (hderiv_and_cont y).2

end TorusExt

/-- Linearized torus mode-`k` operator acting on `modeFun k A B`: matches `solve_mode_torus`
character-for-character (`j * μ * modeFun k A B - torusModeOp P k A B = modeFun k g₁ g₂`)! -/
def torusModeOp (P : Profile) (k : ℕ) (A B : ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  -(Real.cos ((k : ℝ) * a.1) * ((k : ℝ) * (torusU P a.2 * B a.2 -
      Real.sign a.2 * (torusShear P).God (k : ℝ) (fun t => P.φ t ^ 2 * B t) |a.2|))) +
  Real.sin ((k : ℝ) * a.1) * ((k : ℝ) * (-torusU P a.2 * A a.2 +
      (torusShear P).Gev (k : ℝ) (fun t => P.φ t ^ 2 * A t) |a.2|))

set_option maxHeartbeats 800000 in
/-- Exact algebraic identity linking the linearized torus near+far graph velocity operator
to `torusModeOp P k A B` for any `1 ≤ k` and `C¹` mode profiles `A` (odd) and `B` (even) on `P.E`. -/
theorem torus_mode_vel (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {k : ℕ} (hk : 1 ≤ k) {A B : ℝ → ℝ}
    (hA_odd : ∀ y ∈ P.E, A (-y) = -A y) (hB_even : ∀ y ∈ P.E, B (-y) = B y)
    (hA_cd : ContDiffOn ℝ 1 A P.E) (hB_cd : ContDiffOn ℝ 1 B P.E)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    torusModeOp P k A B a =
      Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => modeFun k A B (x, r.2)) r.1) a -
      (∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (modeFun k A B a - modeFun k A B (x', y')) * (Kfar ϱ d (a.1 - x', a.2 - y')).2) -
      torusU P a.2 * deriv (fun x => modeFun k A B (x, a.2)) a.1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  let fA : ℝ → ℝ := torusExt P A
  let fB : ℝ → ℝ := torusExt P B
  have hfA_c1 : ContDiff ℝ 1 fA := torusExt_c1 hP hA_cd
  have hfB_c1 : ContDiff ℝ 1 fB := torusExt_c1 hP hB_cd
  have hfA_per : Function.Periodic fA (2 * π) := torusExt_periodic hP A
  have hfB_per : Function.Periodic fB (2 * π) := torusExt_periodic hP B
  let f_lin : ℝ × ℝ → ℝ := fun q => -(Real.cos ((k : ℝ) * q.1) * fA q.2) + Real.sin ((k : ℝ) * q.1) * fB q.2
  have hf_c1 : ContDiff ℝ 1 f_lin := by
    have hcos : ContDiff ℝ 1 (fun q : ℝ × ℝ => Real.cos ((k : ℝ) * q.1)) :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).of_le le_top
    have hsin : ContDiff ℝ 1 (fun q : ℝ × ℝ => Real.sin ((k : ℝ) * q.1)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).of_le le_top
    exact (hcos.mul (hfA_c1.comp contDiff_snd)).neg.add (hsin.mul (hfB_c1.comp contDiff_snd))
  have hf_per : Periodic2 f_lin := fun x y => by
    constructor
    · simp only [f_lin, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · simp only [f_lin, hfA_per y, hfB_per y]
  -- Construct the exact SQG velocity `v_lin` of `f_lin` using `gkerTRawConv k`!
  let v_lin : ℝ × ℝ → ℝ × ℝ := fun q =>
    (Real.cos ((k : ℝ) * q.1) * WaveFourier.gkerTRawConv (k : ℝ) (deriv fA) q.2 -
     Real.sin ((k : ℝ) * q.1) * WaveFourier.gkerTRawConv (k : ℝ) (deriv fB) q.2,
     (k : ℝ) * Real.sin ((k : ℝ) * q.1) * WaveFourier.gkerTRawConv (k : ℝ) fA q.2 +
     (k : ℝ) * Real.cos ((k : ℝ) * q.1) * WaveFourier.gkerTRawConv (k : ℝ) fB q.2)
  have hmemLp_cont : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Icc (-π) π)) := fun g hg => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    exact (memLp_const (max M 0)).mono' hg.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => (hM t ht).trans (le_max_left _ _)))
  have hfA_memLp : MemLp fA 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont fA hfA_c1.continuous
  have hfB_memLp : MemLp fB 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont fB hfB_c1.continuous
  have hfA'_memLp : MemLp (deriv fA) 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont _ (hfA_c1.continuous_deriv le_rfl)
  have hfB'_memLp : MemLp (deriv fB) 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont _ (hfB_c1.continuous_deriv le_rfl)
  -- Helper: 2D `fourierCoeff` of `cos (k x) * g y` and `sin (k x) * g y`!
  have hfc_sep : ∀ (w : ℝ → ℂ) (g : ℝ → ℝ), Continuous w → Continuous g → Function.Periodic g (2 * π) →
      ∀ m : ℤ × ℤ,
        fourierCoeff (fun q => w q.1 * (g q.2 : ℂ)) m =
          (((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m.1 : ℂ) * x) * w x) *
          WaveFourier.fcoeff (fun y => (g y : ℂ)) m.2 := fun w g hw hg hgp m => by
    unfold fourierCoeff WaveFourier.fcoeff
    have hfact : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * (m.1 * x + m.2 * y)) * (w x * (g y : ℂ))) =
        (Complex.exp (-Complex.I * (m.1 : ℂ) * x) * w x) *
          ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ) := fun x => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have : Complex.exp (-Complex.I * ((m.1 : ℂ) * x + (m.2 : ℂ) * y)) =
          Complex.exp (-Complex.I * (m.1 : ℂ) * x) * Complex.exp (-Complex.I * (m.2 : ℂ) * y) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [this]; ring
    simp_rw [hfact, intervalIntegral.integral_mul_const]
    have hper_y : Function.Periodic (fun y : ℝ => Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ)) (2 * π) := fun y => by
      dsimp only
      rw [hgp y]; congr 1
      have : -Complex.I * (m.2 : ℂ) * ↑(y + 2 * π) =
          -Complex.I * (m.2 : ℂ) * y + ((-m.2 : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsh := hper_y.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hsh
    rw [← hsh]
    have hrew : (∫ y in (-π)..π, (g y : ℂ) * Complex.exp (-Complex.I * (m.2 : ℂ) * y)) =
        ∫ y in (-π)..π, Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ) :=
      intervalIntegral.integral_congr fun y _ => mul_comm _ _
    rw [hrew]
    have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [h2pi_ne]
  have hIcos : ∀ m1 : ℤ, ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.cos ((k : ℝ) * x) : ℂ) =
      if m1 = (k : ℤ) then (1 / 2 : ℂ) else if m1 = -(k : ℤ) then (1 / 2 : ℂ) else 0 := fun m1 => by
    have hint_exp : ∀ j : ℤ, ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (j : ℂ) * x) =
        if j = 0 then ((2 * π : ℝ) : ℂ) else 0 := fun j => by
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ite_false]
        have hc_ne : -Complex.I * (j : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hj)
        have hder : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
            HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (j : ℂ) * t) / (-Complex.I * (j : ℂ)))
              (Complex.exp (-Complex.I * (j : ℂ) * x)) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (j : ℂ) * (t : ℂ)) (-Complex.I * (j : ℂ)) x := by
            have := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (j : ℂ))
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
          exact (h1.cexp.div_const _).congr_deriv (by field_simp [hc_ne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hexp : Complex.exp (-Complex.I * (j : ℂ) * ↑(2 * π)) = 1 := by
          have : -Complex.I * (j : ℂ) * ↑(2 * π) = ((-j : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp]; simp
    have hpt : ∀ x : ℝ, Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.cos ((k : ℝ) * x) : ℂ) =
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((m1 - (k : ℤ) : ℤ) : ℂ) * x) +
        (1 / 2 : ℂ) * Complex.exp (-Complex.I * ((m1 + (k : ℤ) : ℤ) : ℂ) * x) := fun x => by
      have hcos : (Real.cos ((k : ℝ) * x) : ℂ) =
          (Complex.exp (Complex.I * (k : ℂ) * x) + Complex.exp (-Complex.I * (k : ℂ) * x)) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        congr 1; congr 1
        · congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rw [hcos, mul_div_assoc', mul_add, add_div, ← Complex.exp_add, ← Complex.exp_add]
      have ha1 : -Complex.I * (m1 : ℂ) * x + Complex.I * (k : ℂ) * x = -Complex.I * ((m1 - (k : ℤ) : ℤ) : ℂ) * x := by
        push_cast; ring
      have ha2 : -Complex.I * (m1 : ℂ) * x + -Complex.I * (k : ℂ) * x = -Complex.I * ((m1 + (k : ℤ) : ℤ) : ℂ) * x := by
        push_cast; ring
      rw [ha1, ha2]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_exp (m1 - (k : ℤ)), hint_exp (m1 + (k : ℤ))]
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    by_cases h1 : m1 = (k : ℤ)
    · subst h1
      have hne : (k : ℤ) + (k : ℤ) ≠ 0 := by omega
      simp only [sub_self, ite_true, hne, ite_false, mul_zero, add_zero]
      field_simp [h2pi_ne]
    · by_cases h2 : m1 = -(k : ℤ)
      · subst h2
        have hne : -(k : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp only [h1, ite_false, hne, neg_add_cancel, ite_true, mul_zero, zero_add]
        field_simp [h2pi_ne]
      · have h1' : m1 - (k : ℤ) ≠ 0 := sub_ne_zero.mpr h1
        have h2' : m1 + (k : ℤ) ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
        simp [h1, h2, h1', h2']
  have hIsin : ∀ m1 : ℤ, ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.sin ((k : ℝ) * x) : ℂ) =
      if m1 = (k : ℤ) then (-Complex.I / 2 : ℂ) else if m1 = -(k : ℤ) then (Complex.I / 2 : ℂ) else 0 := fun m1 => by
    have hint_exp : ∀ j : ℤ, ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (j : ℂ) * x) =
        if j = 0 then ((2 * π : ℝ) : ℂ) else 0 := fun j => by
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ite_false]
        have hc_ne : -Complex.I * (j : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hj)
        have hder : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
            HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (j : ℂ) * t) / (-Complex.I * (j : ℂ)))
              (Complex.exp (-Complex.I * (j : ℂ) * x)) x := fun x _ => by
          have h1 : HasDerivAt (fun t : ℝ => -Complex.I * (j : ℂ) * (t : ℂ)) (-Complex.I * (j : ℂ)) x := by
            have := (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (j : ℂ))
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
          exact (h1.cexp.div_const _).congr_deriv (by field_simp [hc_ne])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hexp : Complex.exp (-Complex.I * (j : ℂ) * ↑(2 * π)) = 1 := by
          have : -Complex.I * (j : ℂ) * ↑(2 * π) = ((-j : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp]; simp
    have hpt : ∀ x : ℝ, Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.sin ((k : ℝ) * x) : ℂ) =
        (-Complex.I / 2 : ℂ) * Complex.exp (-Complex.I * ((m1 - (k : ℤ) : ℤ) : ℂ) * x) +
        (Complex.I / 2 : ℂ) * Complex.exp (-Complex.I * ((m1 + (k : ℤ) : ℤ) : ℂ) * x) := fun x => by
      have hsin : (Real.sin ((k : ℝ) * x) : ℂ) =
          (-Complex.I / 2) * (Complex.exp (Complex.I * (k : ℂ) * x) - Complex.exp (-Complex.I * (k : ℂ) * x)) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : (((k : ℝ) * x : ℝ) : ℂ) * Complex.I = Complex.I * (k : ℂ) * x := by push_cast; ring
        have h2 : (-(((k : ℝ) * x : ℝ) : ℂ)) * Complex.I = -Complex.I * (k : ℂ) * x := by push_cast; ring
        rw [h1, h2]
        field_simp
        ring
      rw [hsin, mul_left_comm, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha1 : -Complex.I * (m1 : ℂ) * x + Complex.I * (k : ℂ) * x = -Complex.I * ((m1 - (k : ℤ) : ℤ) : ℂ) * x := by
        push_cast; ring
      have ha2 : -Complex.I * (m1 : ℂ) * x + -Complex.I * (k : ℂ) * x = -Complex.I * ((m1 + (k : ℤ) : ℤ) : ℂ) * x := by
        push_cast; ring
      rw [ha1, ha2]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_exp (m1 - (k : ℤ)), hint_exp (m1 + (k : ℤ))]
    have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    by_cases h1 : m1 = (k : ℤ)
    · subst h1
      have hne : (k : ℤ) + (k : ℤ) ≠ 0 := by omega
      simp only [sub_self, ite_true, hne, ite_false, mul_zero, add_zero]
      field_simp [h2pi_ne]
    · by_cases h2 : m1 = -(k : ℤ)
      · subst h2
        have hne : -(k : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp only [h1, ite_false, hne, neg_add_cancel, ite_true, mul_zero, zero_add]
        field_simp [h2pi_ne]
      · have h1' : m1 - (k : ℤ) ≠ 0 := sub_ne_zero.mpr h1
        have h2' : m1 + (k : ℤ) ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
        simp [h1, h2, h1', h2']
  have hfcoeff_deriv : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → Function.Periodic g (2 * π) → ∀ n : ℤ,
      WaveFourier.fcoeff (fun y => ((deriv g y : ℝ) : ℂ)) n =
        Complex.I * (n : ℂ) * WaveFourier.fcoeff (fun y => (g y : ℂ)) n := by
    intro g hg hgp n
    unfold WaveFourier.fcoeff
    have hder : ∀ y ∈ uIcc (-π) π,
        HasDerivAt (fun t : ℝ => (g t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * t))
          (((deriv g y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y) -
            Complex.I * (n : ℂ) * ((g y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y))) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((deriv g y : ℝ) : ℂ) y := by
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg.differentiable one_ne_zero y).hasDerivAt
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hc
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (n : ℂ) * t))
          ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * y)) y := by
        have ha : HasDerivAt (fun t : ℝ => -Complex.I * (n : ℂ) * (t : ℂ)) (-Complex.I * (n : ℂ)) y := by
          have := (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (n : ℂ))
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
        simpa only [mul_comm] using ha.cexp
      exact (h1.mul h2).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun y : ℝ => ((deriv g y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y)) volume (-π) π :=
      ((Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)).mul (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => Complex.I * (n : ℂ) * ((g y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y))) volume (-π) π :=
      (continuous_const.mul ((Complex.continuous_ofReal.comp hg.continuous).mul (by fun_prop))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have hbdy : (g π : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * ↑π) -
        (g (-π) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * ↑(-π)) = 0 := by
      have hg_eq : g π = g (-π) := by simpa only [show -π + 2 * π = π by ring] using hgp (-π)
      have hexp : Complex.exp (-Complex.I * (n : ℂ) * ↑π) = Complex.exp (-Complex.I * (n : ℂ) * ↑(-π)) := by
        have : -Complex.I * (n : ℂ) * ↑π = -Complex.I * (n : ℂ) * ↑(-π) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hg_eq, hexp, sub_self]
    rw [hbdy] at hftc
    have heq := sub_eq_zero.mp hftc
    rw [heq]; ring
  -- Linear splitting of `fourierCoeff` for sums/differences of continuous functions:
  have hfc_add : ∀ (g₁ g₂ : ℝ × ℝ → ℂ), Continuous g₁ → Continuous g₂ → ∀ m : ℤ × ℤ,
      fourierCoeff (fun q => g₁ q + g₂ q) m = fourierCoeff g₁ m + fourierCoeff g₂ m := fun g₁ g₂ h1 h2 m => by
    unfold fourierCoeff
    have hce : Continuous (fun p : ℝ × ℝ => Complex.exp (-Complex.I * ((m.1 : ℂ) * p.1 + (m.2 : ℂ) * p.2))) := by fun_prop
    have hc1 : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((m.1 : ℂ) * (x : ℂ) + (m.2 : ℂ) * (y : ℂ))) * g₁ (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hce.mul h1) 0 (2 * π)
    have hc2 : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((m.1 : ℂ) * (x : ℂ) + (m.2 : ℂ) * (y : ℂ))) * g₂ (x, y)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hce.mul h2) 0 (2 * π)
    rw [← mul_add, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
    have hi1 : IntervalIntegrable (fun y => Complex.exp (-Complex.I * (m.1 * x + m.2 * y)) * g₁ (x, y)) volume 0 (2 * π) :=
      ((hce.comp (continuous_const.prodMk continuous_id)).mul (h1.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => Complex.exp (-Complex.I * (m.1 * x + m.2 * y)) * g₂ (x, y)) volume 0 (2 * π) :=
      ((hce.comp (continuous_const.prodMk continuous_id)).mul (h2.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hfc_neg : ∀ (g : ℝ × ℝ → ℂ) (m : ℤ × ℤ), fourierCoeff (fun q => -g q) m = -fourierCoeff g m := fun g m => by
    unfold fourierCoeff
    simp only [mul_neg, intervalIntegral.integral_neg]
  have hfc_cmul : ∀ (c : ℂ) (g : ℝ × ℝ → ℂ) (m : ℤ × ℤ),
      fourierCoeff (fun q => c * g q) m = c * fourierCoeff g m := fun c g m => by
    unfold fourierCoeff
    have hpt : ∀ x y : ℝ, Complex.exp (-Complex.I * (m.1 * x + m.2 * y)) * (c * g (x, y)) =
        c * (Complex.exp (-Complex.I * (m.1 * x + m.2 * y)) * g (x, y)) := fun _ _ => by ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
  -- Verify `IsSQGVelocity f_lin v_lin`!
  have hv_sqg : IsSQGVelocity f_lin v_lin := by
    have hGA_c := WaveFourier.continuous_gkerTRawConv hk_pos hfA_memLp
    have hGB_c := WaveFourier.continuous_gkerTRawConv hk_pos hfB_memLp
    have hGA'_c := WaveFourier.continuous_gkerTRawConv hk_pos hfA'_memLp
    have hGB'_c := WaveFourier.continuous_gkerTRawConv hk_pos hfB'_memLp
    have hGA_p := WaveFourier.periodic_gkerTRawConv (k : ℝ) fA
    have hGB_p := WaveFourier.periodic_gkerTRawConv (k : ℝ) fB
    have hGA'_p := WaveFourier.periodic_gkerTRawConv (k : ℝ) (deriv fA)
    have hGB'_p := WaveFourier.periodic_gkerTRawConv (k : ℝ) (deriv fB)
    have hfc_f : ∀ m : ℤ × ℤ, fourierCoeff (fun q => (f_lin q : ℂ)) m =
        -(if m.1 = (k : ℤ) then (1 / 2 : ℂ) else if m.1 = -(k : ℤ) then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (fA y : ℂ)) m.2 +
        (if m.1 = (k : ℤ) then (-Complex.I / 2 : ℂ) else if m.1 = -(k : ℤ) then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2 := fun m => by
      have heq : (fun q => (f_lin q : ℂ)) =
          fun q => -((Real.cos ((k : ℝ) * q.1) : ℂ) * (fA q.2 : ℂ)) +
            (Real.sin ((k : ℝ) * q.1) : ℂ) * (fB q.2 : ℂ) := funext fun q => by simp [f_lin]
      rw [heq, hfc_add _ _ (by fun_prop) (by fun_prop), hfc_neg,
        hfc_sep (fun x => (Real.cos ((k : ℝ) * x) : ℂ)) fA (by fun_prop) hfA_c1.continuous hfA_per,
        hfc_sep (fun x => (Real.sin ((k : ℝ) * x) : ℂ)) fB (by fun_prop) hfB_c1.continuous hfB_per,
        hIcos m.1, hIsin m.1]
      ring
    have hfc_v1 : ∀ m : ℤ × ℤ, fourierCoeff (fun q => ((v_lin q).1 : ℂ)) m =
        (if m.1 = (k : ℤ) then (1 / 2 : ℂ) else if m.1 = -(k : ℤ) then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) (deriv fA) y : ℂ)) m.2 -
        (if m.1 = (k : ℤ) then (-Complex.I / 2 : ℂ) else if m.1 = -(k : ℤ) then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) (deriv fB) y : ℂ)) m.2 := fun m => by
      have heq : (fun q => ((v_lin q).1 : ℂ)) =
          fun q => (Real.cos ((k : ℝ) * q.1) : ℂ) * (WaveFourier.gkerTRawConv (k : ℝ) (deriv fA) q.2 : ℂ) +
            -((Real.sin ((k : ℝ) * q.1) : ℂ) * (WaveFourier.gkerTRawConv (k : ℝ) (deriv fB) q.2 : ℂ)) :=
        funext fun q => by simp [v_lin, sub_eq_add_neg]
      rw [heq, hfc_add _ _ (by fun_prop) (by fun_prop), hfc_neg,
        hfc_sep (fun x => (Real.cos ((k : ℝ) * x) : ℂ)) _ (by fun_prop) hGA'_c hGA'_p,
        hfc_sep (fun x => (Real.sin ((k : ℝ) * x) : ℂ)) _ (by fun_prop) hGB'_c hGB'_p,
        hIcos m.1, hIsin m.1, sub_eq_add_neg]
    have hfc_v2 : ∀ m : ℤ × ℤ, fourierCoeff (fun q => ((v_lin q).2 : ℂ)) m =
        (k : ℂ) * (if m.1 = (k : ℤ) then (-Complex.I / 2 : ℂ) else if m.1 = -(k : ℤ) then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) fA y : ℂ)) m.2 +
        (k : ℂ) * (if m.1 = (k : ℤ) then (1 / 2 : ℂ) else if m.1 = -(k : ℤ) then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv (k : ℝ) fB y : ℂ)) m.2 := fun m => by
      have heq : (fun q => ((v_lin q).2 : ℂ)) =
          fun q => (k : ℂ) * ((Real.sin ((k : ℝ) * q.1) : ℂ) * (WaveFourier.gkerTRawConv (k : ℝ) fA q.2 : ℂ)) +
            (k : ℂ) * ((Real.cos ((k : ℝ) * q.1) : ℂ) * (WaveFourier.gkerTRawConv (k : ℝ) fB q.2 : ℂ)) :=
        funext fun q => by simp [v_lin]; ring
      rw [heq, hfc_add _ _ (by fun_prop) (by fun_prop), hfc_cmul, hfc_cmul,
        hfc_sep (fun x => (Real.sin ((k : ℝ) * x) : ℂ)) _ (by fun_prop) hGA_c hGA_p,
        hfc_sep (fun x => (Real.cos ((k : ℝ) * x) : ℂ)) _ (by fun_prop) hGB_c hGB_p,
        hIsin m.1, hIcos m.1]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Continuous.prodMk ?_ ?_
      · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).mul (hGA'_c.comp continuous_snd)).sub
          ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul (hGB'_c.comp continuous_snd))
      · exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul (hGA_c.comp continuous_snd)).add
          ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul (hGB_c.comp continuous_snd))
    · intro x y; constructor
      · simp only [v_lin, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      · simp only [v_lin, hGA_p y, hGB_p y, hGA'_p y, hGB'_p y]
    · change fourierCoeff (fun q => ((v_lin q).1 : ℂ)) (0, 0) = 0
      rw [hfc_v1 (0, 0)]
      have hk_ne : (0 : ℤ) ≠ (k : ℤ) := by omega
      have hk_ne' : (0 : ℤ) ≠ -(k : ℤ) := by omega
      simp [hk_ne, hk_ne']
    · change fourierCoeff (fun q => ((v_lin q).2 : ℂ)) (0, 0) = 0
      rw [hfc_v2 (0, 0)]
      have hk_ne : (0 : ℤ) ≠ (k : ℤ) := by omega
      have hk_ne' : (0 : ℤ) ≠ -(k : ℤ) := by omega
      simp [hk_ne, hk_ne']
    · intro m _
      have hrpow_inv : (((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) =
          (√((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      rw [hfc_v1 m, hfc_v2 m, hfc_f m,
        WaveFourier.fcoeff_gkerTRawConv hk_pos hfA'_memLp m.2,
        WaveFourier.fcoeff_gkerTRawConv hk_pos hfB'_memLp m.2,
        WaveFourier.fcoeff_gkerTRawConv hk_pos hfA_memLp m.2,
        WaveFourier.fcoeff_gkerTRawConv hk_pos hfB_memLp m.2,
        hfcoeff_deriv fA hfA_c1 hfA_per m.2,
        hfcoeff_deriv fB hfB_c1 hfB_per m.2, hrpow_inv]
      by_cases hm1 : m.1 = (k : ℤ)
      · rw [hm1]
        have hsqrt : √(((k : ℤ) : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) = √((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) := by norm_cast
        rw [hsqrt]
        simp only [ite_true, Int.cast_natCast, Complex.ofReal_inv]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        constructor
        · ring
        · linear_combination (2⁻¹ * (k : ℂ) * (√((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) : ℂ)⁻¹ *
            WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2) * hI2
      · by_cases hm2 : m.1 = -(k : ℤ)
        · rw [hm2]
          have hsqrt : √(((-(k : ℤ)) : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) = √((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) := by
            push_cast; rw [neg_sq]
          rw [show √((( -(k : ℤ) : ℤ) : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) = √((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) from hsqrt]
          have hne : -(k : ℤ) ≠ (k : ℤ) := by omega
          simp only [hne, ite_false, ite_true, Int.cast_neg, Int.cast_natCast, Complex.ofReal_inv]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          constructor
          · ring
          · linear_combination (2⁻¹ * (k : ℂ) * (√((k : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) : ℂ)⁻¹ *
              WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2) * hI2
        · simp [hm1, hm2]
  -- Apply `far_repr_c1` to `(f_lin, v_lin)` at `a` and inspect the second component!
  have hfr := far_repr_c1 ϱ hd hd' hf_c1 hf_per hv_sqg a
  have hfr2 := congrArg Prod.snd hfr
  simp only [Prod.snd_sub] at hfr2
  -- 1. Identify `(v_lin a).2` using `integral_even_kernel_even_fun` & `integral_even_kernel_odd_fun`!
  have hv2_eq : (v_lin a).2 =
      (k : ℝ) * Real.sin ((k : ℝ) * a.1) * (torusShear P).Gev (k : ℝ) (fun t => P.φ t ^ 2 * A t) |a.2| +
      (k : ℝ) * Real.cos ((k : ℝ) * a.1) * Real.sign a.2 *
        (torusShear P).God (k : ℝ) (fun t => P.φ t ^ 2 * B t) |a.2| := by
    have hK_int : ∀ (g : ℝ → ℝ), Continuous g → ∀ y : ℝ,
        IntervalIntegrable (fun y' => WaveFourier.gkerTRaw (k : ℝ) (y - y') * g y') volume (-π) π := fun g hg y => by
      have hm1 : MemLp (fun y' => WaveFourier.gkerTRaw (k : ℝ) (y - y')) 2 (volume.restrict (Icc (-π) π)) := by
        have hC := WaveFourier.gkerTRaw_sub_memLp hk_pos y
        exact hC.mono ((Complex.reCLM.continuous.comp_aestronglyMeasurable hC.aestronglyMeasurable).congr
          (Eventually.of_forall fun _ => by simp)) (Eventually.of_forall fun _ => by simp)
      have hm2 : MemLp g 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont g hg
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
      have hi : IntegrableOn (fun y' => WaveFourier.gkerTRaw (k : ℝ) (y - y') * g y') (Icc (-π) π) :=
        hm1.integrable_mul hm2
      exact hi.mono_set Ioc_subset_Icc_self
    have hfA_even : ∀ y : ℝ, fA (-y) = fA y := fun y => by
      -- Reduce to `[-π, π]` via `2π`-periodicity!
      suffices hloc : ∀ z ∈ Icc (-π) π, fA (-z) = fA z by
        let z := toIocMod Real.two_pi_pos (-π) y
        let m : ℤ := toIocDiv Real.two_pi_pos (-π) y
        have hz_mem : z ∈ Icc (-π) π := by
          have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
          exact ⟨hm.1.le, by linarith [hm.2]⟩
        have hy_eq : y = z + (m : ℝ) * (2 * π) := by
          have h := toIocMod_sub_self Real.two_pi_pos (-π) y
          rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [z, m]; linarith
        have h1 : fA y = fA z := by rw [hy_eq]; exact hfA_per.int_mul m z
        have h2 : fA (-y) = fA (-z) := by
          rw [show -y = -z + ((-m : ℤ) : ℝ) * (2 * π) by push_cast; linarith]
          exact hfA_per.int_mul (-m) (-z)
        rw [h1, h2]; exact hloc z hz_mem
      intro z hz
      dsimp only [fA]
      rw [torusExt_eq_on_Icc hP A ⟨by linarith [hz.2], by linarith [hz.1]⟩, torusExt_eq_on_Icc hP A hz]
      have hEmem : -z ∈ P.E ↔ z ∈ P.E := by simp [Profile.E]
      by_cases hE : z ∈ P.E
      · simp only [hEmem.mpr hE, hE, ite_true, hA_odd z hE]
        unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
      · simp [hEmem, hE]
    have hfB_odd : ∀ y : ℝ, fB (-y) = -fB y := fun y => by
      suffices hloc : ∀ z ∈ Icc (-π) π, fB (-z) = -fB z by
        let z := toIocMod Real.two_pi_pos (-π) y
        let m : ℤ := toIocDiv Real.two_pi_pos (-π) y
        have hz_mem : z ∈ Icc (-π) π := by
          have hm := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
          exact ⟨hm.1.le, by linarith [hm.2]⟩
        have hy_eq : y = z + (m : ℝ) * (2 * π) := by
          have h := toIocMod_sub_self Real.two_pi_pos (-π) y
          rw [zsmul_eq_mul, Int.cast_neg] at h; dsimp only [z, m]; linarith
        have h1 : fB y = fB z := by rw [hy_eq]; exact hfB_per.int_mul m z
        have h2 : fB (-y) = fB (-z) := by
          rw [show -y = -z + ((-m : ℤ) : ℝ) * (2 * π) by push_cast; linarith]
          exact hfB_per.int_mul (-m) (-z)
        rw [h1, h2]; exact hloc z hz_mem
      intro z hz
      dsimp only [fB]
      rw [torusExt_eq_on_Icc hP B ⟨by linarith [hz.2], by linarith [hz.1]⟩, torusExt_eq_on_Icc hP B hz]
      have hEmem : -z ∈ P.E ↔ z ∈ P.E := by simp [Profile.E]
      by_cases hE : z ∈ P.E
      · simp only [hEmem.mpr hE, hE, ite_true, hB_even z hE]
        unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
      · simp [hEmem, hE]
    have hsupp_f : ∀ (g : ℝ → ℝ) (y : ℝ), y ∈ Icc (-π) π → y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi →
        torusExt P g y = 0 := fun g y hy h1 h2 => by
      rw [torusExt_eq_on_Icc hP g hy]
      have hnot : y ∉ P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact not_or.mpr ⟨h1, h2⟩
      simp [hnot]
    have hGA_fold : WaveFourier.gkerTRawConv (k : ℝ) fA a.2 =
        (torusShear P).Gev (k : ℝ) (fun t => P.φ t ^ 2 * A t) |a.2| := by
      unfold WaveFourier.gkerTRawConv
      rw [WaveZ1.integral_even_kernel_even_fun hP.lo_pos hP.lo_lt_hi.le hP.hi_lt_pi.le
        (WaveFourier.gkerTRaw_even (k : ℝ)) hfA_even (hsupp_f A) (hK_int fA hfA_c1.continuous) a.2]
      unfold Shear.Gev torusShear; dsimp only
      refine intervalIntegral.integral_congr fun y' hy' => ?_
      rw [uIcc_of_le hP.lo_lt_hi.le] at hy'
      have hy'_cc : y' ∈ Icc (-π) π := ⟨by linarith [hy'.1, hP.lo_pos, pi_pos], by linarith [hy'.2, hP.hi_lt_pi]⟩
      have hy'_E : y' ∈ P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact Or.inr hy'
      dsimp only [fA]
      rw [torusExt_eq_on_Icc hP A hy'_cc]; simp only [hy'_E, ite_true]
      unfold Profile.p
      rw [Real.sign_of_pos (lt_of_lt_of_le hP.lo_pos hy'.1), one_mul]
      rfl
    have hGB_fold : WaveFourier.gkerTRawConv (k : ℝ) fB a.2 =
        Real.sign a.2 * (torusShear P).God (k : ℝ) (fun t => P.φ t ^ 2 * B t) |a.2| := by
      unfold WaveFourier.gkerTRawConv
      rw [WaveZ1.integral_even_kernel_odd_fun hP.lo_pos hP.lo_lt_hi.le hP.hi_lt_pi.le
        (WaveFourier.gkerTRaw_even (k : ℝ)) hfB_odd (hsupp_f B) (hK_int fB hfB_c1.continuous) a.2]
      unfold Shear.God torusShear; dsimp only
      congr 1
      refine intervalIntegral.integral_congr fun y' hy' => ?_
      rw [uIcc_of_le hP.lo_lt_hi.le] at hy'
      have hy'_cc : y' ∈ Icc (-π) π := ⟨by linarith [hy'.1, hP.lo_pos, pi_pos], by linarith [hy'.2, hP.hi_lt_pi]⟩
      have hy'_E : y' ∈ P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact Or.inr hy'
      dsimp only [fB]
      rw [torusExt_eq_on_Icc hP B hy'_cc]; simp only [hy'_E, ite_true]
      unfold Profile.p
      rw [Real.sign_of_pos (lt_of_lt_of_le hP.lo_pos hy'.1), one_mul]
      rfl
    dsimp only [v_lin]
    rw [hGA_fold, hGB_fold]; ring
  -- 2. Identify `(Kd ϱ d f_lin a).2 = Tcut ϱ d 1 P 0 (fun r => P.p r.2 * ∂_x (modeFun k A B) r) a`!
  have hKd2_eq : (Kd ϱ d f_lin a).2 =
      Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => modeFun k A B (x, r.2)) r.1) a := by
    have hfd := (hasFDerivAt_nearPotential_c1 ϱ hd hd' hf_c1 hf_per a).fderiv
    change fderiv ℝ (nearPotential ϱ d f_lin) a (1, 0) = _
    rw [hfd]
    have hGint : IntegrableOn (Gcut ϱ d) cell := integrableOn_Gcut_cell ϱ (d := d)
    obtain ⟨Mf', _, hMf'⟩ := periodic2_continuous_bdd (hf_c1.continuous_fderiv one_ne_zero) (periodic2_fderiv hf_per)
    have hint_fd : IntegrableOn (fun y => Gcut ϱ d y • fderiv ℝ f_lin (a - y)) cell := by
      refine (hGint.norm.const_mul Mf').mono'
        (hGint.aestronglyMeasurable.smul ((hf_c1.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMf' _) (norm_nonneg _)
    have happ := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integral_comp_comm hint_fd
    simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at happ
    rw [← happ]
    -- `fderiv ℝ f_lin z (1, 0) = k * sin (k * z.1) * fA z.2 + k * cos (k * z.1) * fB z.2`!
    have hdx_f : ∀ z : ℝ × ℝ, fderiv ℝ f_lin z (1, 0) =
        (k : ℝ) * Real.sin ((k : ℝ) * z.1) * fA z.2 + (k : ℝ) * Real.cos ((k : ℝ) * z.1) * fB z.2 := fun z => by
      have hd_slice : HasDerivAt (fun x => f_lin (x, z.2))
          ((k : ℝ) * Real.sin ((k : ℝ) * z.1) * fA z.2 + (k : ℝ) * Real.cos ((k : ℝ) * z.1) * fB z.2) z.1 := by
        have h1 : HasDerivAt (fun x => Real.cos ((k : ℝ) * x)) (-(Real.sin ((k : ℝ) * z.1) * (k : ℝ))) z.1 := by
          have := ((hasDerivAt_id' z.1).const_mul (k : ℝ)).cos
          simpa only [mul_one, neg_mul] using this
        have h2 : HasDerivAt (fun x => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * z.1) * (k : ℝ)) z.1 := by
          have := ((hasDerivAt_id' z.1).const_mul (k : ℝ)).sin
          simpa only [mul_one] using this
        exact ((h1.mul_const (fA z.2)).neg.add (h2.mul_const (fB z.2))).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun x => f_lin (x, z.2)) (fderiv ℝ f_lin z (1, 0)) z.1 := by
        have hfd_z := (hf_c1.differentiable one_ne_zero z).hasFDerivAt
        have hline : HasDerivAt (fun x : ℝ => (x, z.2)) (1, 0) z.1 :=
          (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
        exact hfd_z.comp_hasDerivAt z.1 hline
      exact hcomp.unique hd_slice
    have hdx_mode : ∀ r : ℝ × ℝ, deriv (fun x => modeFun k A B (x, r.2)) r.1 =
        (k : ℝ) * Real.sin ((k : ℝ) * r.1) * A r.2 + (k : ℝ) * Real.cos ((k : ℝ) * r.1) * B r.2 := fun r => by
      have hd_slice : HasDerivAt (fun x => modeFun k A B (x, r.2))
          ((k : ℝ) * Real.sin ((k : ℝ) * r.1) * A r.2 + (k : ℝ) * Real.cos ((k : ℝ) * r.1) * B r.2) r.1 := by
        have h1 : HasDerivAt (fun x => Real.cos ((k : ℝ) * x)) (-(Real.sin ((k : ℝ) * r.1) * (k : ℝ))) r.1 := by
          have := ((hasDerivAt_id' r.1).const_mul (k : ℝ)).cos
          simpa only [mul_one, neg_mul] using this
        have h2 : HasDerivAt (fun x => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * r.1) * (k : ℝ)) r.1 := by
          have := ((hasDerivAt_id' r.1).const_mul (k : ℝ)).sin
          simpa only [mul_one] using this
        exact ((h1.mul_const (A r.2)).neg.add (h2.mul_const (B r.2))).congr_deriv (by ring)
      exact hd_slice.deriv
    -- Change `∫_{cell}` to `∫_{ℝ²}` (since `Gcut` vanishes outside `cell`) then `∫ x', ∫ y'` by Fubini!
    have hGsupp : ∀ y ∉ cell, Gcut ϱ d y = 0 := fun y hy => Gcut_zero_of_not_mem_cell ϱ hd hd' hy
    set F0 : ℝ × ℝ → ℝ := fun z => fderiv ℝ f_lin z (1, 0)
    have heq_univ : ∫ y in cell, Gcut ϱ d y * F0 (a - y) =
        ∫ y : ℝ × ℝ, Gcut ϱ d y * F0 (a - y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hGsupp y hy, zero_mul]
    rw [heq_univ]
    have hch := MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ d y * F0 (a - y)) volume a
    simp only [sub_sub_cancel] at hch
    rw [← hch]
    have hint_R2 : Integrable (fun r : ℝ × ℝ => Gcut ϱ d (a - r) * F0 r) volume := by
      have h1 : Integrable (fun y : ℝ × ℝ => Gcut ϱ d y * F0 (a - y)) volume := by
        have hi_cell : IntegrableOn (fun y : ℝ × ℝ => Gcut ϱ d y * F0 (a - y)) cell :=
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).integrable_comp hint_fd).congr
            (Eventually.of_forall fun y => by simp [F0, smul_eq_mul])
        have hi_ind : Integrable (Set.indicator cell (fun y : ℝ × ℝ => Gcut ϱ d y * F0 (a - y))) volume :=
          (integrable_indicator_iff Repr.measurableSet_cell).mpr hi_cell
        refine hi_ind.congr (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ cell
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, hGsupp y hy]
      simpa only [sub_sub_cancel] using h1.comp_sub_left a
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_R2]
    unfold Tcut
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    have hsupp_y : ∀ y' ∉ P.E, Gcut ϱ d (a - (x', y')) * F0 (x', y') = 0 := fun y' hy' => by
      obtain ⟨r, hr, hzero⟩ := ϱ.support
      by_cases hdy : d ≤ |a.2 - y'|
      · have hgt : r ≤ |(a.2 - y') / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hdy)
        simp [Gcut, hzero _ hgt]
      · push Not at hdy
        have hy'_pi : y' ∈ Icc (-π) π := by
          have ha2 := abs_le.mp ha.2
          have htri := abs_lt.mp hdy
          exact ⟨by linarith [hd_hi, hP.hi_lt_pi], by linarith [hd_hi, hP.hi_lt_pi]⟩
        simp only [F0]
        rw [hdx_f, show fA y' = torusExt P A y' from rfl, show fB y' = torusExt P B y' from rfl,
          torusExt_eq_on_Icc hP A hy'_pi, torusExt_eq_on_Icc hP B hy'_pi]
        simp [hy']
    dsimp only
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => ?_
    have hy'_pi : y' ∈ Icc (-π) π := ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
      by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩
    simp only [F0, Pi.zero_apply, add_zero, sub_zero, div_one]
    rw [hdx_f (x', y'), hdx_mode (x', y'), show fA y' = torusExt P A y' from rfl, show fB y' = torusExt P B y' from rfl,
      torusExt_eq_on_Icc hP A hy'_pi, torusExt_eq_on_Icc hP B hy'_pi]
    simp only [hy', ite_true]
    show Gcut ϱ d (a.1 - x', a.2 - y') * ((k : ℝ) * Real.sin ((k : ℝ) * x') * (P.p y' * A y') +
      (k : ℝ) * Real.cos ((k : ℝ) * x') * (P.p y' * B y')) = _
    ring
  -- 3. Identify `(∫ y in cell, f_lin (a - y) • farKernel ϱ d y).2`!
  have hfar2_eq : (∫ y in cell, f_lin (a - y) • farKernel ϱ d y).2 =
      -(∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (modeFun k A B a - modeFun k A B (x', y')) * (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
    obtain ⟨hK_cd, _⟩ := Kfar_contDiff_and_bound ϱ hd hd'
    have hi_cell : IntegrableOn (fun y => f_lin (a - y) • farKernel ϱ d y) cell := by
      have hc1 : ContinuousOn (fun y => f_lin (a - y) • Kfar ϱ d y) cell :=
        ((hf_c1.continuous.comp (continuous_const.sub continuous_id)).smul hK_cd.continuous).continuousOn
      exact (hc1.congr fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd hd' hy]).integrableOn_compact
        Repr.isCompact_cell
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi_cell
    simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] at hsnd
    rw [← hsnd]
    have hK_eq : ∫ y in cell, f_lin (a - y) * (farKernel ϱ d y).2 =
        ∫ y in cell, f_lin (a - y) * (Kfar ϱ d y).2 :=
      setIntegral_congr_fun Repr.measurableSet_cell fun y hy => by rw [Kfar_eq_farKernel_on_cell ϱ hd hd' hy]
    rw [hK_eq]
    -- Change to `∫ x' in (-π)..π, ∫ y' in (-π)..π, f_lin (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2`!
    have hcont : Continuous (fun y : ℝ × ℝ => f_lin (a - y) * (Kfar ϱ d y).2) :=
      (hf_c1.continuous.comp (continuous_const.sub continuous_id)).mul (continuous_snd.comp hK_cd.continuous)
    have hcell_eq : (∫ y in cell, f_lin (a - y) * (Kfar ϱ d y).2) =
        ∫ u in (-π)..π, ∫ v in (-π)..π, f_lin (a.1 - u, a.2 - v) * (Kfar ϱ d (u, v)).2 := by
      have hi : IntegrableOn (fun y : ℝ × ℝ => f_lin (a - y) * (Kfar ϱ d y).2) cell :=
        hcont.continuousOn.integrableOn_compact Repr.isCompact_cell
      rw [show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict])]
      simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      rfl
    rw [hcell_eq]
    let G : ℝ → ℝ → ℝ := fun x y => f_lin (x, y) * (Kfar ϱ d (a.1 - x, a.2 - y)).2
    have hG_p1 : ∀ x y, G (x + 2 * π) y = G x y := fun x y => by
      dsimp only [G]; rw [(hf_per x y).1]
      have h1 : Kfar ϱ d (a.1 - (x + 2 * π), a.2 - y) = Kfar ϱ d (a.1 - x, a.2 - y) := by
        rw [show a.1 - (x + 2 * π) = (a.1 - x) - 2 * π by ring]
        have h := (Kfar_periodic2 ϱ d ((a.1 - x) - 2 * π) (a.2 - y)).1
        rw [sub_add_cancel] at h; exact h.symm
      rw [h1]
    have hG_p2 : ∀ x y, G x (y + 2 * π) = G x y := fun x y => by
      dsimp only [G]; rw [(hf_per x y).2]
      have h1 : Kfar ϱ d (a.1 - x, a.2 - (y + 2 * π)) = Kfar ϱ d (a.1 - x, a.2 - y) := by
        rw [show a.2 - (y + 2 * π) = (a.2 - y) - 2 * π by ring]
        have h := (Kfar_periodic2 ϱ d (a.1 - x) ((a.2 - y) - 2 * π)).2
        rw [sub_add_cancel] at h; exact h.symm
      rw [h1]
    have hinner : ∀ u : ℝ, ∫ v in (-π)..π, f_lin (a.1 - u, a.2 - v) * (Kfar ϱ d (u, v)).2 =
        ∫ y' in (-π)..π, G (a.1 - u) y' := fun u => by
      have hrew : (fun v => f_lin (a.1 - u, a.2 - v) * (Kfar ϱ d (u, v)).2) = fun v => G (a.1 - u) (a.2 - v) :=
        funext fun v => by simp only [G, sub_sub_cancel]
      rw [hrew, intervalIntegral.integral_comp_sub_left (G (a.1 - u)) a.2]
      have hsh := (show Function.Periodic (G (a.1 - u)) (2 * π) from hG_p2 (a.1 - u)).intervalIntegral_add_eq (a.2 - π) (-π)
      simpa only [show a.2 - π + 2 * π = a.2 - -π by ring, show -π + 2 * π = π by ring] using hsh
    simp_rw [hinner]
    rw [intervalIntegral.integral_comp_sub_left (fun x' => ∫ y' in (-π)..π, G x' y') a.1]
    have hshx := (show Function.Periodic (fun x' => ∫ y' in (-π)..π, G x' y') (2 * π) from fun x' =>
      intervalIntegral.integral_congr fun y' _ => hG_p1 x' y').intervalIntegral_add_eq (a.1 - π) (-π)
    rw [show a.1 - π + 2 * π = a.1 - -π by ring, show -π + 2 * π = π by ring] at hshx
    rw [hshx]
    -- Restrict the inner `y'`-integral from `(-π)..π` to `P.E`!
    have hinner_E : ∀ x' : ℝ, ∫ y' in (-π)..π, G x' y' =
        ∫ y' in P.E, P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2 := fun x' => by
      rw [intervalIntegral.integral_of_le hpi_le]
      have hsub : P.E ⊆ Ioc (-π) π := fun y' hy' =>
        ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi], by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩
      have h1 : ∫ y' in Ioc (-π) π, G x' y' = ∫ y' in P.E, G x' y' := by
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (f := G x') measurableSet_Ioc.nullMeasurableSet hsub ?_
        refine Eventually.of_forall fun y' hy' => ?_
        have hy'_cc : y' ∈ Icc (-π) π := Ioc_subset_Icc_self hy'.1
        simp only [G, f_lin, fA, fB, torusExt_eq_on_Icc hP A hy'_cc, torusExt_eq_on_Icc hP B hy'_cc, hy'.2, ite_false]
        ring
      rw [h1]
      refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => ?_
      have hy'_cc : y' ∈ Icc (-π) π := Ioc_subset_Icc_self (hsub hy')
      simp only [G, f_lin, modeFun, fA, fB, torusExt_eq_on_Icc hP A hy'_cc, torusExt_eq_on_Icc hP B hy'_cc, hy', ite_true]
      ring
    simp_rw [hinner_E]
    -- Subtract the zero term `∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * modeFun k A B a * (Kfar (a.1 - x', a.2 - y')).2 = 0`!
    have hE_comp : IsCompact P.E := by
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
    have htp_cont : Continuous (WaveZ1.torusP P) := by
      have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
      rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
    have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y' hy' =>
      (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
        by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩).symm
    have hzero_const : ∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * modeFun k A B a * (Kfar ϱ d (a.1 - x', a.2 - y')).2 = 0 := by
      -- Swap integrals by Fubini on `Ioc (-π) π ×ˢ P.E` and use `∫_{-π}^π (Kfar (a.1 - x', a.2 - y')).2 dx' = 0`!
      rw [intervalIntegral.integral_of_le hpi_le]
      let μx : Measure ℝ := volume.restrict (Ioc (-π) π)
      let μy : Measure ℝ := volume.restrict P.E
      have hprod_int : Integrable (fun p : ℝ × ℝ => P.p p.2 * modeFun k A B a * (Kfar ϱ d (a.1 - p.1, a.2 - p.2)).2)
          (μx.prod μy) := by
        have hc : ContinuousOn (fun p : ℝ × ℝ => P.p p.2 * modeFun k A B a * (Kfar ϱ d (a.1 - p.1, a.2 - p.2)).2)
            (Icc (-π) π ×ˢ P.E) :=
          ((hc_p.comp continuousOn_snd (fun p (h : p ∈ Icc (-π) π ×ˢ P.E) => h.2)).mul continuousOn_const).mul
            ((continuous_snd.comp hK_cd.continuous).comp_continuousOn
              ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)))
        have hi : IntegrableOn (fun p : ℝ × ℝ => P.p p.2 * modeFun k A B a * (Kfar ϱ d (a.1 - p.1, a.2 - p.2)).2)
            (Icc (-π) π ×ˢ P.E) :=
          hc.integrableOn_compact (isCompact_Icc.prod hE_comp)
        have hi' := hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
        unfold IntegrableOn at hi'
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi'
      rw [← MeasureTheory.integral_prod _ hprod_int, MeasureTheory.integral_prod_symm _ hprod_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y' _ => ?_
      dsimp only
      rw [← intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_const_mul]
      have hKx0 : ∫ x' in (-π)..π, (Kfar ϱ d (a.1 - x', a.2 - y')).2 = 0 := by
        rw [intervalIntegral.integral_comp_sub_left (fun u => (Kfar ϱ d (u, a.2 - y')).2) a.1]
        have hsh := (show Function.Periodic (fun u => (Kfar ϱ d (u, a.2 - y')).2) (2 * π) from fun u =>
          congrArg Prod.snd (Kfar_periodic2 ϱ d u (a.2 - y')).1).intervalIntegral_add_eq (a.1 - π) (-π)
        rw [show a.1 - π + 2 * π = a.1 - -π by ring, show -π + 2 * π = π by ring] at hsh
        rw [hsh]
        have hneg := intervalIntegral.integral_comp_neg (fun u => (Kfar ϱ d (u, a.2 - y')).2) (a := -π) (b := π)
        simp only [neg_neg] at hneg
        have hodd : ∀ u : ℝ, (Kfar ϱ d (-u, a.2 - y')).2 = -(Kfar ϱ d (u, a.2 - y')).2 := fun u =>
          congrArg Prod.snd (Kfar_refl_fst ϱ hd hd' u (a.2 - y'))
        simp_rw [hodd, intervalIntegral.integral_neg] at hneg
        linarith
      rw [hKx0, mul_zero]
    have hi_term1 : IntervalIntegrable (fun x' => ∫ y' in P.E,
        P.p y' * modeFun k A B a * (Kfar ϱ d (a.1 - x', a.2 - y')).2) volume (-π) π := by
      have hc : Continuous (fun x' => ∫ y' in P.E, P.p y' * modeFun k A B a * (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
        obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn htp_cont.continuousOn
        obtain ⟨CK, hCK_nn, hCK⟩ := (Kfar_contDiff_and_bound ϱ hd hd').2 0
        refine continuous_of_dominated (bound := fun _ => max Mp 0 * |modeFun k A B a| * CK) ?_ ?_
          (integrableOn_const hE_comp.measure_lt_top.ne) ?_
        · intro x'
          exact ((hc_p.mul continuousOn_const).mul ((continuous_snd.comp hK_cd.continuous).comp
            (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn).aestronglyMeasurable
            (measurableSet_E hP.lo_pos)
        · intro x'
          refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hp : |P.p y'| ≤ max Mp 0 := by
            rw [← WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
              by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩]
            exact (hMp y' hy').trans (le_max_left _ _)
          have hK0 : |(Kfar ϱ d (a.1 - x', a.2 - y')).2| ≤ CK := by
            have := hCK 0 le_rfl (a.1 - x', a.2 - y'); rw [norm_iteratedFDeriv_zero] at this
            exact (norm_snd_le _).trans this
          exact mul_le_mul (mul_le_mul hp le_rfl (abs_nonneg _) (le_max_right _ _)) hK0 (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (abs_nonneg _))
        · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' _ => ?_)
          exact continuous_const.mul ((continuous_snd.comp hK_cd.continuous).comp
            ((continuous_const.fun_sub continuous_id).prodMk continuous_const))
      exact hc.intervalIntegrable _ _
    have hi_term2 : IntervalIntegrable (fun x' => ∫ y' in P.E,
        P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2) volume (-π) π := by
      have hc : Continuous (fun x' => ∫ y' in P.E, P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
        obtain ⟨Mf, hMf_nn, hMf⟩ := periodic2_continuous_bdd hf_c1.continuous hf_per
        obtain ⟨CK, hCK_nn, hCK⟩ := (Kfar_contDiff_and_bound ϱ hd hd').2 0
        have heq_f : ∀ x', ∀ y' ∈ P.E, P.p y' * modeFun k A B (x', y') = f_lin (x', y') := fun x' y' hy' => by
          have hy'_cc : y' ∈ Icc (-π) π := ⟨by linarith [(abs_le.mp hy'.2).1, hP.hi_lt_pi],
            by linarith [(abs_le.mp hy'.2).2, hP.hi_lt_pi]⟩
          simp only [f_lin, modeFun, fA, fB, torusExt_eq_on_Icc hP A hy'_cc, torusExt_eq_on_Icc hP B hy'_cc, hy', ite_true]
          ring
        have hrew : (fun x' => ∫ y' in P.E, P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2) =
            fun x' => ∫ y' in P.E, f_lin (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2 :=
          funext fun x' => setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' hy' => by rw [heq_f x' y' hy']
        rw [hrew]
        refine continuous_of_dominated (bound := fun _ => Mf * CK) ?_ ?_
          (integrableOn_const hE_comp.measure_lt_top.ne) ?_
        · intro x'
          exact ((hf_c1.continuous.comp (continuous_const.prodMk continuous_id)).mul
            ((continuous_snd.comp hK_cd.continuous).comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
        · intro x'
          refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' _ => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have hK0 : |(Kfar ϱ d (a.1 - x', a.2 - y')).2| ≤ CK := by
            have := hCK 0 le_rfl (a.1 - x', a.2 - y'); rw [norm_iteratedFDeriv_zero] at this
            exact (norm_snd_le _).trans this
          exact mul_le_mul (hMf _) hK0 (abs_nonneg _) hMf_nn
        · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' _ => ?_)
          exact (hf_c1.continuous.comp (continuous_id.prodMk continuous_const)).mul
            ((continuous_snd.comp hK_cd.continuous).comp ((continuous_const.fun_sub continuous_id).prodMk continuous_const))
      exact hc.intervalIntegrable _ _
    have hcomb : ∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (modeFun k A B a - modeFun k A B (x', y')) * (Kfar ϱ d (a.1 - x', a.2 - y')).2 =
        (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * modeFun k A B a * (Kfar ϱ d (a.1 - x', a.2 - y')).2) -
        (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
      rw [← intervalIntegral.integral_sub hi_term1 hi_term2]
      refine intervalIntegral.integral_congr fun x' _ => ?_
      have hi1 : IntegrableOn (fun y' => P.p y' * modeFun k A B a * (Kfar ϱ d (a.1 - x', a.2 - y')).2) P.E := by
        have hcK : ContinuousOn (fun y' => (Kfar ϱ d (a.1 - x', a.2 - y')).2) P.E :=
          (continuous_snd.comp hK_cd.continuous).comp_continuousOn
            (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        exact ((hc_p.mul continuousOn_const).mul hcK).integrableOn_compact hE_comp
      have hi2 : IntegrableOn (fun y' => P.p y' * modeFun k A B (x', y') * (Kfar ϱ d (a.1 - x', a.2 - y')).2) P.E := by
        have hc_m : ContinuousOn (fun y' => modeFun k A B (x', y')) P.E := by
          unfold modeFun
          have h1 : ContinuousOn (fun y' => Real.cos ((k : ℝ) * x') * A y') P.E :=
            continuousOn_const.mul hA_cd.continuousOn
          have h2 : ContinuousOn (fun y' => Real.sin ((k : ℝ) * x') * B y') P.E :=
            continuousOn_const.mul hB_cd.continuousOn
          exact h1.neg.add h2
        have hcK : ContinuousOn (fun y' => (Kfar ϱ d (a.1 - x', a.2 - y')).2) P.E :=
          (continuous_snd.comp hK_cd.continuous).comp_continuousOn
            (continuousOn_const.prodMk (continuousOn_const.sub continuousOn_id))
        exact ((hc_p.mul hc_m).mul hcK).integrableOn_compact hE_comp
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => by ring
    rw [hcomb, hzero_const, zero_sub, neg_neg]
  -- 4. Combine `hv2_eq`, `hKd2_eq`, `hfar2_eq`, and `hfr2`!
  have hdx_a : deriv (fun x => modeFun k A B (x, a.2)) a.1 =
      (k : ℝ) * Real.sin ((k : ℝ) * a.1) * A a.2 + (k : ℝ) * Real.cos ((k : ℝ) * a.1) * B a.2 := by
    have h1 : HasDerivAt (fun x => Real.cos ((k : ℝ) * x)) (-(Real.sin ((k : ℝ) * a.1) * (k : ℝ))) a.1 := by
      have := ((hasDerivAt_id' a.1).const_mul (k : ℝ)).cos; simpa only [mul_one, neg_mul] using this
    have h2 : HasDerivAt (fun x => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * a.1) * (k : ℝ)) a.1 := by
      have := ((hasDerivAt_id' a.1).const_mul (k : ℝ)).sin; simpa only [mul_one] using this
    exact (((h1.mul_const (A a.2)).neg.add (h2.mul_const (B a.2))).congr_deriv (by ring)).deriv
  rw [hv2_eq, hKd2_eq, hfar2_eq] at hfr2
  unfold torusModeOp
  rw [hdx_a]
  linarith

end SQG.WaveTorusVel
