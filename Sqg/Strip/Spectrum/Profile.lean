/-
Helper file for `Sqg/Strip/Spectrum.lean`: the profile (e:profile) and (e:flatvelocity),
`sqg.tex` lines 1159–1173.
-/
import Sqg.Strip.Graphs

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-- There is a smooth `ψ`, positive in `(0, 1)` and zero elsewhere, with `∫ ψ² = 1`
(line 1159: `ϕ = ψ²`). -/
theorem exists_bump_sqrt : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t) ∧
    (∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0) ∧ ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1 := by
  let f : ℝ → ℝ := fun t => expNegInvGlue t * expNegInvGlue (1 - t)
  have hf_smooth : ContDiff ℝ ∞ f :=
    expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hf_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t := fun t ht =>
    mul_pos (expNegInvGlue.pos_of_pos ht.1) (expNegInvGlue.pos_of_pos (by linarith [ht.2]))
  have hf_zero : ∀ t, t ∉ Ioo (0 : ℝ) 1 → f t = 0 := by
    intro t ht
    rcases le_or_gt t 0 with h | h
    · simp [f, expNegInvGlue.zero_of_nonpos h]
    · have h1 : 1 ≤ t := by
        by_contra hlt
        push Not at hlt
        exact ht ⟨h, hlt⟩
      simp [f, expNegInvGlue.zero_of_nonpos (by linarith : 1 - t ≤ 0)]
  set I : ℝ := ∫ t in (0 : ℝ)..1, f t ^ 2
  have hI_pos : 0 < I := by
    refine intervalIntegral.integral_pos zero_lt_one (hf_smooth.continuous.pow 2).continuousOn
      (fun t _ => sq_nonneg (f t)) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact sq_pos_of_pos (hf_pos (1 / 2) ⟨by norm_num, by norm_num⟩)
  refine ⟨fun t => f t / √I, hf_smooth.div_const _, ?_, ?_, ?_⟩
  · intro t ht
    exact div_pos (hf_pos t ht) (sqrt_pos.2 hI_pos)
  · intro t ht
    simp [hf_zero t ht]
  · have hsq : ∀ t, (f t / √I) ^ 2 = f t ^ 2 / I := fun t => by
      rw [div_pow, sq_sqrt hI_pos.le]
    simp_rw [hsq, intervalIntegral.integral_div]
    exact div_self hI_pos.ne'

/-- (e:profile) defines a profile in the sense of Section 6. -/
theorem isStrip_of_bump (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t) (hzero : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0)
    (hint : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1) (ε₀ : ℝ) (hε : 0 < ε₀) :
    (Profile.mk (fun y => ∫ z in |y|..(1 + ε₀), ψ ((z - 1) / ε₀) ^ 2 / ε₀)
      (fun y => ψ ((|y| - 1) / ε₀) / √ε₀) 1 (1 + ε₀)).IsStrip := by
  let P : Profile :=
    Profile.mk (fun y => ∫ z in |y|..(1 + ε₀), ψ ((z - 1) / ε₀) ^ 2 / ε₀)
      (fun y => ψ ((|y| - 1) / ε₀) / √ε₀) 1 (1 + ε₀)
  let g : ℝ → ℝ := fun z => ψ ((z - 1) / ε₀) ^ 2 / ε₀
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((hs.comp ((contDiff_id.sub contDiff_const).div_const ε₀)).pow 2).div_const ε₀
  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_zero : ∀ z, z ∉ Ioo 1 (1 + ε₀) → g z = 0 := by
    intro z hz
    have hnot : (z - 1) / ε₀ ∉ Ioo (0 : ℝ) 1 := by
      intro hmem
      apply hz
      constructor
      · have := (div_pos_iff_of_pos_right hε).1 hmem.1; linarith
      · have := (div_lt_one hε).1 hmem.2; linarith
    simp [g, hzero _ hnot]
  have hφ_zero : ∀ y, 0 ≤ y → y ∉ Ioo 1 (1 + ε₀) → P.φ y = 0 := by
    intro y hy hnot
    have hnot' : (|y| - 1) / ε₀ ∉ Ioo (0 : ℝ) 1 := by
      rw [abs_of_nonneg hy]
      intro hmem
      apply hnot
      exact ⟨by have := (div_pos_iff_of_pos_right hε).1 hmem.1; linarith,
             by have := (div_lt_one hε).1 hmem.2; linarith⟩
    simp [P, hzero _ hnot']
  have hφ_smooth : ContDiff ℝ ∞ P.φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h1 : ContDiffAt ℝ ∞ (fun x => ψ ((-x - 1) / ε₀) / √ε₀) y :=
        ((hs.comp ((contDiff_neg.sub contDiff_const).div_const ε₀)).div_const _).contDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy] with x hx
      simp [P, abs_of_neg hx]
    · have h1 : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) 0 := contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
      have hlt : |x| < 1 := abs_lt.2 hx
      have hnot : (|x| - 1) / ε₀ ∉ Ioo (0 : ℝ) 1 := by
        intro hmem
        have := (div_pos_iff_of_pos_right hε).1 hmem.1
        linarith
      simp [P, hzero _ hnot]
    · have h1 : ContDiffAt ℝ ∞ (fun x => ψ ((x - 1) / ε₀) / √ε₀) y :=
        ((hs.comp ((contDiff_id.sub contDiff_const).div_const ε₀)).div_const _).contDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with x hx
      simp [P, abs_of_pos hx]
  have hint_full : ∫ z in (1 : ℝ)..(1 + ε₀), g z = 1 := by
    have h1 : ∫ z in (1 : ℝ)..(1 + ε₀), ψ ((z - 1) / ε₀) ^ 2 / ε₀ =
        ε₀⁻¹ * ∫ z in (1 : ℝ)..(1 + ε₀), ψ ((z - 1) / ε₀) ^ 2 := by
      simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
    rw [show g = fun z => ψ ((z - 1) / ε₀) ^ 2 / ε₀ from rfl, h1]
    have h2 : ∫ z in (1 : ℝ)..(1 + ε₀), ψ ((z - 1) / ε₀) ^ 2 =
        ε₀ * ∫ t in (0 : ℝ)..1, ψ t ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_right (fun x => ψ (x / ε₀) ^ 2) (1 : ℝ)
        (a := (1 : ℝ)) (b := 1 + ε₀)
      have hdiv := intervalIntegral.integral_comp_div (fun t => ψ t ^ 2) hε.ne'
        (a := (1 : ℝ) - 1) (b := (1 + ε₀) - 1)
      rw [smul_eq_mul] at hdiv
      have ha : ((1 : ℝ) - 1) / ε₀ = 0 := by simp
      have hb : ((1 + ε₀) - 1) / ε₀ = 1 := by
        rw [show (1 + ε₀) - 1 = ε₀ by ring, div_self hε.ne']
      rw [hsub, hdiv, ha, hb]
    rw [h2, hint, mul_one, inv_mul_cancel₀ hε.ne']
  have hb_on_Ioo : ∀ x, |x| ≤ 1 → P.b x = 1 := by
    intro x hx
    change ∫ z in |x|..(1 + ε₀), g z = 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable |x| 1) (hg_cont.intervalIntegrable 1 (1 + ε₀))]
    have hzero_int : ∫ z in |x|..(1 : ℝ), g z = 0 := by
      rw [← intervalIntegral.integral_zero (a := |x|) (b := (1 : ℝ)) (μ := volume)]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hx] at hz
      exact hg_zero z (fun h => not_lt.2 hz.2 h.1)
    rw [hzero_int, zero_add]
    exact hint_full
  have hb_hasDeriv : ∀ y, HasDerivAt P.b (-P.p y) y := by
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · -- `y < 0`: near `y`, `P.b x = ∫ z in (-x)..(1 + ε₀), g z`
      have hF : HasDerivAt (fun u => ∫ z in u..(1 + ε₀), g z) (-g (-y)) (-y) :=
        intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable _ _)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      have hcomp : HasDerivAt (fun x => ∫ z in (-x)..(1 + ε₀), g z) (-g (-y) * (-1)) y :=
        hF.comp y (hasDerivAt_neg y)
      have hval : -g (-y) * (-1) = -P.p y := by
        simp only [P, Profile.p, g, Real.sign_of_neg hy, abs_of_neg hy, div_pow, sq_sqrt hε.le]
        ring
      rw [hval] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy] with x hx
      simp [P, g, abs_of_neg hx]
    · -- `y = 0`: `P.b` is constant `1` on `(-1, 1)`
      have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (-P.p 0) 0 := by
        simpa [P, Profile.p] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      refine hconst.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
      exact hb_on_Ioo x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
    · -- `y > 0`: near `y`, `P.b x = ∫ z in x..(1 + ε₀), g z`
      have hF : HasDerivAt (fun x => ∫ z in x..(1 + ε₀), g z) (-g y) y :=
        intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable _ _)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
      have hval : -g y = -P.p y := by
        simp only [P, Profile.p, g, Real.sign_of_pos hy, abs_of_pos hy, div_pow, sq_sqrt hε.le]
        ring
      rw [hval] at hF
      refine hF.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with x hx
      simp [P, g, abs_of_pos hx]
  have hp_smooth : ContDiff ℝ ∞ P.p := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have h1 : ContDiffAt ℝ ∞ (fun x => -(P.φ x ^ 2)) y := (hφ_smooth.pow 2).neg.contDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hy] with x hx
      simp [Profile.p, Real.sign_of_neg hx]
    · have h1 : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) 0 := contDiffAt_const
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
      have hlt : |x| < 1 := abs_lt.2 hx
      have hnot : (|x| - 1) / ε₀ ∉ Ioo (0 : ℝ) 1 := by
        intro hmem
        have := (div_pos_iff_of_pos_right hε).1 hmem.1
        linarith
      simp [P, Profile.p, hzero _ hnot]
    · have h1 : ContDiffAt ℝ ∞ (fun x => P.φ x ^ 2) y := (hφ_smooth.pow 2).contDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hy] with x hx
      simp [Profile.p, Real.sign_of_pos hx]
  have hb_smooth : ContDiff ℝ ∞ P.b := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y => (hb_hasDeriv y).differentiableAt, ?_⟩
    have hdeq : deriv P.b = fun y => -P.p y := funext fun y => (hb_hasDeriv y).deriv
    rw [hdeq]
    exact hp_smooth.neg
  refine ⟨by norm_num, by linarith, hb_smooth, hφ_smooth, ?_, ?_, hφ_zero, ?_, ?_, ?_⟩
  · intro y; simp
  · intro y hy
    have hmem : (|y| - 1) / ε₀ ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_of_pos (by linarith [hy.1])]
      exact ⟨div_pos (by linarith [hy.1]) hε, (div_lt_one hε).2 (by linarith [hy.2])⟩
    exact div_pos (hpos _ hmem) (sqrt_pos.2 hε)
  · intro y; exact (hb_hasDeriv y).deriv
  · intro y hy
    change ∫ z in |y|..(1 + ε₀), g z = 0
    have hy' : 1 + ε₀ ≤ |y| := by rw [abs_of_nonneg (by linarith)]; exact hy
    rw [← intervalIntegral.integral_zero (a := |y|) (b := 1 + ε₀) (μ := volume)]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_ge hy'] at hz
    exact hg_zero z (fun h => not_lt.2 hz.1 h.2)
  · exact hb_on_Ioo 0 (by norm_num)

/-- (e:flatvelocity): `U'(0) = π^{-1} ∫ p(z)/z dz > 0`, and `U` is odd. -/
theorem flat_velocity_deriv_aux (P : Profile) (hP : P.IsStrip) :
    HasDerivAt (stripU P) ((1 / π) * ∫ z, P.p z / z) 0 ∧ 0 < (1 / π) * ∫ z, P.p z / z ∧
      ∀ y, stripU P (-y) = -stripU P y := by
  have hp_odd : ∀ z, P.p (-z) = -P.p z := fun z => by
    simp [Profile.p, Real.sign_neg, hP.φ_even]
  have hp_zero_of_abs : ∀ z, |z| ∉ Ioo P.lo P.hi → P.p z = 0 := by
    intro z hz
    have hφz : P.φ z = 0 := by
      rcases le_or_gt 0 z with h | h
      · exact hP.φ_zero z h (by rwa [abs_of_nonneg h] at hz)
      · rw [← hP.φ_even z]
        exact hP.φ_zero (-z) (by linarith) (by rwa [abs_of_neg h] at hz)
    simp [Profile.p, hφz]
  have hp_cont : Continuous P.p := by
    have hdeq : P.p = fun y => -deriv P.b y := funext fun y => by linarith [hP.b_deriv y]
    rw [hdeq]
    exact (hP.b_smooth.continuous_deriv (by simp)).neg
  have hp_supp : HasCompactSupport P.p := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -P.hi) (b := P.hi)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    have hmem : |z| ∈ Ioo P.lo P.hi := by
      by_contra hnot
      exact hz (hp_zero_of_abs z hnot)
    exact abs_le.1 hmem.2.le
  -- Oddness of `stripU P`
  have hodd : ∀ y, stripU P (-y) = -stripU P y := by
    intro y
    unfold stripU
    have hsub : ∫ z, log |-y - z| * P.p z = ∫ z, log |-y - (-z)| * P.p (-z) :=
      (MeasureTheory.integral_neg_eq_self (fun z => log |-y - z| * P.p z) _).symm
    have hsimp : (fun z => log |-y - (-z)| * P.p (-z)) = fun z => -(log |y - z| * P.p z) := by
      ext z
      have habs : |-y - -z| = |y - z| := by
        rw [show -y - -z = -(y - z) by ring, abs_neg]
      rw [habs, hp_odd z]
      ring
    rw [hsub, hsimp, integral_neg]
    ring
  -- Positivity of `(1 / π) * ∫ z, P.p z / z`
  have hdiv_cont : Continuous (fun z => P.p z / z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have h1 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
      refine h1.congr ?_
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hP.lo_pos) hP.lo_pos] with x hx
      have hlt : |x| < P.lo := abs_lt.2 hx
      have hnot : |x| ∉ Ioo P.lo P.hi := fun h => not_lt.2 hlt.le h.1
      simp [hp_zero_of_abs x hnot]
    · exact hp_cont.continuousAt.div continuousAt_id hz
  have hdiv_supp : HasCompactSupport (fun z => P.p z / z) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -P.hi) (b := P.hi)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    have hmem : |z| ∈ Ioo P.lo P.hi := by
      by_contra hnot
      exact hz (by rw [hp_zero_of_abs z hnot, zero_div])
    exact abs_le.1 hmem.2.le
  have hdiv_int : Integrable (fun z => P.p z / z) :=
    hdiv_cont.integrable_of_hasCompactSupport hdiv_supp
  have hdiv_nonneg : ∀ z, 0 ≤ P.p z / z := by
    intro z
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [Profile.p, Real.sign_of_neg hz]
      have : -1 * P.φ z ^ 2 / z = P.φ z ^ 2 / (-z) := by ring
      rw [this]
      exact div_nonneg (sq_nonneg _) (by linarith)
    · simp
    · rw [Profile.p, Real.sign_of_pos hz]
      exact div_nonneg (by positivity) hz.le
  have hpos_int : 0 < ∫ z, P.p z / z := by
    set mid := (P.lo + P.hi) / 2
    have hmid_mem : mid ∈ Ioo P.lo P.hi := ⟨by dsimp only [mid]; linarith [hP.lo_lt_hi],
      by dsimp only [mid]; linarith [hP.lo_lt_hi]⟩
    have hmid_pos : 0 < P.p mid / mid := by
      have hmid0 : 0 < mid := lt_trans hP.lo_pos hmid_mem.1
      rw [Profile.p, Real.sign_of_pos hmid0, one_mul]
      exact div_pos (sq_pos_of_pos (hP.φ_pos mid hmid_mem)) hmid0
    exact integral_pos_of_integrable_nonneg_ne_zero hdiv_cont hdiv_int hdiv_nonneg hmid_pos.ne'
  have hpos : 0 < (1 / π) * ∫ z, P.p z / z := mul_pos (by positivity) hpos_int
  -- Derivative at `0` via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  have hderiv : HasDerivAt (stripU P) ((1 / π) * ∫ z, P.p z / z) 0 := by
    let s := Ioo (-P.lo / 2) (P.lo / 2)
    have hs : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [hP.lo_pos]) (by linarith [hP.lo_pos])
    let F : ℝ → ℝ → ℝ := fun y z => log |y - z| * P.p z
    let F' : ℝ → ℝ → ℝ := fun y z => (y - z)⁻¹ * P.p z
    let bound : ℝ → ℝ := fun z => (2 / P.lo) * |P.p z|
    have hF_cont : ∀ y ∈ s, Continuous (F y) := by
      intro y hy
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : |z| < P.lo
      · have h1 : ContinuousAt (fun _ : ℝ => (0 : ℝ)) z := continuousAt_const
        refine h1.congr ?_
        have hopen : IsOpen {w : ℝ | |w| < P.lo} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds hz] with w hw
        have hnot : |w| ∉ Ioo P.lo P.hi := fun h => not_lt.2 hw.le h.1
        simp [F, hp_zero_of_abs w hnot]
      · push Not at hz
        have hne : y - z ≠ 0 := by
          intro heq
          have hyz : |y| = |z| := by rw [sub_eq_zero.1 heq]
          have : |y| < P.lo / 2 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
          linarith [hP.lo_pos]
        exact ((continuousAt_const.sub continuousAt_id).abs.log (abs_ne_zero.2 hne)).mul
          hp_cont.continuousAt
    have hF_meas : ∀ᶠ y in 𝓝 (0 : ℝ), AEStronglyMeasurable (F y) volume := by
      filter_upwards [hs] with y hy
      exact (hF_cont y hy).aestronglyMeasurable
    have hF_supp : HasCompactSupport (F 0) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -P.hi) (b := P.hi)) ?_
      intro z hz
      rw [Function.mem_support] at hz
      have hmem : |z| ∈ Ioo P.lo P.hi := by
        by_contra hnot
        exact hz (by dsimp only [F]; rw [hp_zero_of_abs z hnot, mul_zero])
      exact abs_le.1 hmem.2.le
    have hF_int : Integrable (F 0) volume :=
      (hF_cont 0 ⟨by linarith [hP.lo_pos], by linarith [hP.lo_pos]⟩).integrable_of_hasCompactSupport
        hF_supp
    have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
      have heq : F' 0 = fun z => -(P.p z / z) := by
        ext z; dsimp only [F']; rw [zero_sub, inv_neg, div_eq_mul_inv]; ring
      rw [heq]
      exact hdiv_cont.neg.aestronglyMeasurable
    have h_bound : ∀ᵐ z ∂volume, ∀ y ∈ s, ‖F' y z‖ ≤ bound z := by
      filter_upwards with z y hy
      rw [Real.norm_eq_abs]
      by_cases hz : |z| < P.lo
      · have hnot : |z| ∉ Ioo P.lo P.hi := fun h => not_lt.2 hz.le h.1
        simp [F', bound, hp_zero_of_abs z hnot]
      · push Not at hz
        have hy_lt : |y| < P.lo / 2 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hge : P.lo / 2 ≤ |y - z| := by
          have := abs_sub_abs_le_abs_sub z y
          rw [abs_sub_comm] at this
          linarith
        have hpos_lo : 0 < P.lo / 2 := half_pos hP.lo_pos
        have hinv : |y - z|⁻¹ ≤ 2 / P.lo := by
          rw [show (2 : ℝ) / P.lo = (P.lo / 2)⁻¹ by field_simp [hP.lo_pos.ne']]
          exact inv_anti₀ hpos_lo hge
        simp only [F', bound, abs_mul, abs_inv]
        exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
    have bound_int : Integrable bound volume :=
      (hp_cont.abs.integrable_of_hasCompactSupport hp_supp.abs).const_mul (2 / P.lo)
    have h_diff : ∀ᵐ z ∂volume, ∀ y ∈ s, HasDerivAt (F · z) (F' y z) y := by
      filter_upwards with z y hy
      by_cases hz : |z| < P.lo
      · have hnot : |z| ∉ Ioo P.lo P.hi := fun h => not_lt.2 hz.le h.1
        have hpz : P.p z = 0 := hp_zero_of_abs z hnot
        simp only [F, F', hpz, mul_zero]
        exact hasDerivAt_const y 0
      · push Not at hz
        have hy_lt : |y| < P.lo / 2 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hne : y - z ≠ 0 := by
          intro heq
          have : |y| = |z| := by rw [sub_eq_zero.1 heq]
          linarith [hP.lo_pos]
        have hsub : HasDerivAt (fun x => x - z) 1 y := (hasDerivAt_id y).sub_const z
        have hlog : HasDerivAt (fun x => log |x - z|) (1 / (y - z)) y := by
          have h1 : HasDerivAt (fun x => log (x - z)) (1 / (y - z)) y := by
            simpa [div_eq_mul_inv] using hsub.log hne
          have h2 : (fun x => log |x - z|) = fun x => log (x - z) := by
            ext x; exact log_abs (x - z)
          rwa [h2]
        simpa [F, F', one_div] using hlog.mul_const (P.p z)
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound bound_int h_diff).2
    have hmul := hmain.const_mul (-(1 / π))
    have hval : -(1 / π) * ∫ z, F' 0 z = (1 / π) * ∫ z, P.p z / z := by
      have heq : (fun z => F' 0 z) = fun z => -(P.p z / z) := by
        ext z; dsimp only [F']; rw [zero_sub, inv_neg, div_eq_mul_inv]; ring
      rw [heq, integral_neg]
      ring
    rw [hval] at hmul
    exact hmul
  exact ⟨hderiv, hpos, hodd⟩

end SQG
