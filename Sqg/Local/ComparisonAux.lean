/-
Auxiliary lemmas for Lemma 4.3 (`l:comparison`, `sqg.tex` lines 705–800):
1. General `C¹` material-derivative integral identity (`integral_material_deriv`) on `[a, b] × cell`.
2. Continuous nonnegative `L¹` approximation of the drift function `f` (`exists_cont_drift_approx`)
   and moving vertical cutoff `vertCutoff` (`β_i`) calculus & material-derivative bound.
3. Exact velocity-difference identity `uDiffXY_eq` on `sqr (2 * lv.Rb)`, smooth `P_in_sm` / `P_ann`
   bounds via `old_mass_proof` and `h.mass`, and `nearPotential` / `Kd` localization (`Kd_local_eq`,
   `Kd_sub_local`, `Kd_L2_local_bound`, `Kd_Lp_local_bound`).
4. Unified bound on the horizontal/vertical rectangle cutoff integral
   `∫_{cell} ((∂_t + D.u · ∇_z) α_i) * g dz` (`cutoff_alpha_material_bound`).
-/
import Sqg.Local.FarStrip

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

lemma measurableSet_OmegaPhys (lv : Level) (F : ℝ → Mat2) (t ξ : ℝ) :
    MeasurableSet (lv.OmegaPhys F t ξ) :=
  (measurableSet_OmegaXY lv F ξ t).preimage (chartInvCLM lv F t).continuous.measurable

/-! ### 1. General `C¹` material-derivative integral identity on `[a, b] × cell` -/

/-- For any `C¹` function `H` on `[a, b] × cell` that vanishes on `∂ cell`, and any smooth
divergence-free velocity `u` on `[0, T]`,
`∫_{cell} H(b, z) dz - ∫_{cell} H(a, z) dz = ∫_a^b ∫_{cell} (∂_t H + D_z H · u) dz dt`.
Proved in 10 lines from `transport_test_integral` with the constant scalar `g ≡ 1`. -/
lemma integral_material_deriv {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_div : ∀ t ∈ Icc 0 T, ∀ z, (fderiv ℝ (u t) z (1, 0)).1 + (fderiv ℝ (u t) z (0, 1)).2 = 0)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b)
    {H Ht : ℝ → ℝ × ℝ → ℝ}
    (hH_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) (Icc a b ×ˢ cell))
    (hHt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Ht p.1 p.2) (Icc a b ×ˢ cell))
    (hH_sp : ∀ t ∈ Icc a b, ContDiff ℝ 1 (H t))
    (hH_fderiv_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (H p.1) p.2) (Icc a b ×ˢ cell))
    (hH_dt : ∀ t ∈ Ioo a b, ∀ z ∈ cell, HasDerivAt (fun s => H s z) (Ht t z) t)
    (hbdy1 : ∀ t ∈ Ioo a b, ∀ y ∈ Icc (-π) π, H t (π, y) = 0 ∧ H t (-π, y) = 0)
    (hbdy2 : ∀ t ∈ Ioo a b, ∀ x ∈ Icc (-π) π, H t (x, π) = 0 ∧ H t (x, -π) = 0) :
    (∫ z in cell, H b z) - (∫ z in cell, H a z) =
      ∫ t in a..b, ∫ z in cell, (Ht t z + fderiv ℝ (H t) z (u t z)) := by
  have hg : IsTransported T u (fun _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) :=
    { smooth := contDiffOn_const
      periodic := fun _ _ _ _ => ⟨rfl, rfl⟩
      init := rfl
      eqn := fun _ _ _ => by simp }
  have h := transport_test_integral hu_sm hu_div hg ha hb hab
    hH_cont hHt_cont hH_sp hH_fderiv_cont hH_dt
    (fun t ht y hy => by rw [(hbdy1 t ht y hy).1, (hbdy1 t ht y hy).2]; simp)
    (fun t ht x hx => by rw [(hbdy2 t ht x hx).1, (hbdy2 t ht x hx).2]; simp)
  simpa only [one_mul] using h

/-! ### 2. Continuous nonnegative `L¹` approximation of the drift and `vertCutoff` -/

/-- Any `IntervalIntegrable` nonnegative function `f` on `[0, T]` can be approximated in `L¹([0, T])`
by a continuous nonnegative function `fc : ℝ → ℝ` with `∫_0^T |f - fc| ≤ η` and
`∫_0^T fc ≤ ∫_0^T f + η`. -/
lemma exists_cont_drift_approx {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 T) (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t) :
    ∃ fc : ℝ → ℝ, Continuous fc ∧ (∀ t, 0 ≤ fc t) ∧
      (∫ t in (0 : ℝ)..T, |f t - fc t|) ≤ η ∧
      (∫ t in (0 : ℝ)..T, fc t) ≤ (∫ t in (0 : ℝ)..T, f t) + η := by
  have hf_on : IntegrableOn f (Icc 0 T) volume := by
    have h1 : IntegrableOn f (Ioc 0 T) volume := by
      simpa [Set.uIoc_of_le hT] using hf_int.1
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr h1
  have hfind : Integrable ((Icc 0 T).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf_on
  obtain ⟨g, _, hg_le, hg_cont, _⟩ := hfind.exists_hasCompactSupport_integral_sub_le hη
  let fc : ℝ → ℝ := fun t => max (g t) 0
  have hfc_cont : Continuous fc := hg_cont.max continuous_const
  have hfc_nn : ∀ t, 0 ≤ fc t := fun t => le_max_right _ _
  have hpt : ∀ t ∈ Icc 0 T, |f t - fc t| ≤ |(Icc 0 T).indicator f t - g t| := by
    intro t ht
    rw [Set.indicator_of_mem ht]
    have hft : 0 ≤ f t := hf_nn t ht
    dsimp only [fc]
    by_cases hgt : 0 ≤ g t
    · rw [max_eq_left hgt]
    · push Not at hgt
      rw [max_eq_right hgt.le, sub_zero, abs_of_nonneg hft, abs_of_nonneg (by linarith)]
      linarith
  have hsub_int : IntegrableOn (fun t => |f t - fc t|) (Icc 0 T) volume :=
    (hf_on.sub (hfc_cont.continuousOn.integrableOn_Icc)).norm
  have hnorm_int : Integrable (fun t => ‖(Icc 0 T).indicator f t - g t‖) volume :=
    (hfind.sub (hg_cont.integrable_of_hasCompactSupport (by assumption))).norm
  have hL1 : (∫ t in (0 : ℝ)..T, |f t - fc t|) ≤ η := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    calc ∫ t in Icc 0 T, |f t - fc t|
        ≤ ∫ t in Icc 0 T, ‖(Icc 0 T).indicator f t - g t‖ :=
          setIntegral_mono_on hsub_int hnorm_int.integrableOn measurableSet_Icc hpt
      _ ≤ ∫ t, ‖(Icc 0 T).indicator f t - g t‖ :=
          setIntegral_le_integral hnorm_int (ae_of_all _ fun _ => norm_nonneg _)
      _ ≤ η := hg_le
  have hfc_int_iv : IntervalIntegrable fc volume 0 T := hfc_cont.intervalIntegrable 0 T
  have hsum : (∫ t in (0 : ℝ)..T, fc t) ≤ (∫ t in (0 : ℝ)..T, f t) + η := by
    have hpt2 : ∀ t ∈ Icc 0 T, fc t ≤ f t + |f t - fc t| := fun t _ => by
      have := neg_abs_le (f t - fc t); linarith
    have habs_iv : IntervalIntegrable (fun t => |f t - fc t|) volume 0 T :=
      (hf_int.sub hfc_int_iv).abs
    have hmono := intervalIntegral.integral_mono_on hT hfc_int_iv (hf_int.add habs_iv) hpt2
    rw [intervalIntegral.integral_add hf_int habs_iv] at hmono
    linarith
  exact ⟨fc, hfc_cont, hfc_nn, hL1, hsum⟩

/-- Moving vertical cutoff `β(t, z) = 1 - symStep (y t) b_y (chartInv F t z).2`:
equals `0` when `|Y| ≤ y t - b_y` and `1` when `|Y| ≥ y t`. -/
def vertCutoff (lv : Level) (F : ℝ → Mat2) (y : ℝ → ℝ) (by_ : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 - symStep (y t) by_ (lv.chartInv F t z).2

lemma vertCutoff_range (lv : Level) (F : ℝ → Mat2) (y : ℝ → ℝ) (by_ t : ℝ) (z : ℝ × ℝ) :
    0 ≤ vertCutoff lv F y by_ t z ∧ vertCutoff lv F y by_ t z ≤ 1 := by
  unfold vertCutoff symStep
  have h := monoStep_range ((|(lv.chartInv F t z).2| - (y t - by_)) / by_)
  exact ⟨by linarith, by linarith⟩

lemma vertCutoff_eq_zero_of_le (lv : Level) (F : ℝ → Mat2) (y : ℝ → ℝ) {by_ t : ℝ} (hby : 0 < by_)
    {z : ℝ × ℝ} (hY : |(lv.chartInv F t z).2| ≤ y t - by_) :
    vertCutoff lv F y by_ t z = 0 := by
  unfold vertCutoff symStep
  rw [monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hby.le), sub_self]

lemma vertCutoff_eq_one_of_ge (lv : Level) (F : ℝ → Mat2) (y : ℝ → ℝ) {by_ t : ℝ} (hby : 0 < by_)
    {z : ℝ × ℝ} (hY : y t ≤ |(lv.chartInv F t z).2|) :
    vertCutoff lv F y by_ t z = 1 := by
  unfold vertCutoff symStep
  have h1 : 1 ≤ (|(lv.chartInv F t z).2| - (y t - by_)) / by_ := by
    rw [one_le_div hby]; linarith
  rw [monoStep_of_one_le h1, sub_zero]

lemma vertCutoff_contDiff_space (lv : Level) (F : ℝ → Mat2) (y : ℝ → ℝ) {by_ t : ℝ}
    (hby : 0 < by_) (hy : by_ < y t) :
    ContDiff ℝ ∞ (vertCutoff lv F y by_ t) := by
  have heq : vertCutoff lv F y by_ t = fun z =>
      1 - symStep (y t) by_ (chartInvCLM lv F t z).2 := by
    funext z; simp [vertCutoff, chartInvCLM_apply]
  rw [heq]
  exact contDiff_const.sub ((contDiff_symStep hby hy).comp (contDiff_snd.comp (chartInvCLM lv F t).contDiff))

/-- Calculus and material derivative of `vertCutoff` along ANY velocity `u` when `y' = fc`. -/
lemma vertCutoff_calculus {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (h : OldHyp K τ lv M F b0) (hw : 0 < lv.w)
    {y fc : ℝ → ℝ} {by_ : ℝ} (hby : 0 < by_)
    (hy_lo : ∀ t ∈ Icc 0 lv.T, 2 * by_ ≤ y t)
    (hfc_cont : ContinuousOn fc (Icc 0 lv.T))
    (hy_cont : ContinuousOn y (Icc 0 lv.T))
    (hy_deriv : ∀ t ∈ Ioo 0 lv.T, HasDerivAt y (fc t) t) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => vertCutoff lv F y by_ p.1 p.2) (Icc 0 lv.T ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (vertCutoff lv F y by_ p.1) p.2) (Icc 0 lv.T ×ˢ univ) ∧
    ∃ dt : ℝ → ℝ × ℝ → ℝ,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dt p.1 p.2) (Icc 0 lv.T ×ˢ univ) ∧
      (∀ t ∈ Ioo 0 lv.T, ∀ z, HasDerivAt (fun s => vertCutoff lv F y by_ s z) (dt t z) t) ∧
      (∀ t ∈ Icc 0 lv.T, ∀ z (v : ℝ × ℝ),
        let Y := (lv.chartInv F t z).2
        let s := (|Y| - (y t - by_)) / by_
        dt t z + fderiv ℝ (vertCutoff lv F y by_ t) z v =
          (-(deriv monoStep s) / by_) *
            ((if 0 < Y then (1 : ℝ) else -1) * (lv.chartInv F t (v - mulP (M t) z)).2 - fc t)) := by
  have hF00 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 0 0).continuousWithinAt
  have hF10 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) :=
    fun t ht => (h.flow.entry ht 1 0).continuousWithinAt
  have hfst : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) (Icc 0 lv.T) :=
    fun p hp => hp.1
  have hY_eq : ∀ t ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ,
      (lv.chartInv F t z).2 = (-F t 1 0 * z.1 + F t 0 0 * z.2) / lv.w :=
    fun t ht z => by rw [chartInv_eq lv (lv_pos h ht) z]
  have hY_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (lv.chartInv F p.1 p.2).2)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr ?_ (fun p hp => hY_eq p.1 hp.1 p.2)
    have c0 := hF00.comp continuousOn_fst hfst
    have c1 := hF10.comp continuousOn_fst hfst
    have hz1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).comp continuous_snd).continuousOn
    have hz2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
      ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).comp continuous_snd).continuousOn
    exact ((c1.neg.mul hz1).add (c0.mul hz2)).div_const lv.w
  have hs_cont : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) => (|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_)
      (Icc 0 lv.T ×ˢ univ) :=
    ((continuous_abs.comp_continuousOn hY_cont).sub
      ((hy_cont.comp continuousOn_fst hfst).sub continuousOn_const)).div_const by_
  have hβ_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => vertCutoff lv F y by_ p.1 p.2)
      (Icc 0 lv.T ×ˢ univ) :=
    continuousOn_const.sub (contDiff_monoStep.continuous.comp_continuousOn hs_cont)
  -- Spatial `fderiv` formula:
  let e1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let e2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L2 : ℝ → ℝ × ℝ →L[ℝ] ℝ := fun t => e2.comp (chartInvCLM lv F t)
  have hL2_cont : ContinuousOn L2 (Icc 0 lv.T) := by
    refine ContinuousOn.congr (f := fun t => (-F t 1 0 / lv.w) • e1 + (F t 0 0 / lv.w) • e2) ?_ ?_
    · exact ((hF10.neg.div_const lv.w).smul continuousOn_const).add
        ((hF00.div_const lv.w).smul continuousOn_const)
    · intro t ht
      refine ContinuousLinearMap.ext fun z => ?_
      simp only [L2, e1, e2, smul_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', chartInvCLM_apply,
        chartInv_eq lv (lv_pos h ht), smul_eq_mul]
      field_simp
  have hsp_fderiv : ∀ t ∈ Icc 0 lv.T, ∀ z,
      fderiv ℝ (vertCutoff lv F y by_ t) z =
        (-(deriv (symStep (y t) by_) (lv.chartInv F t z).2)) • L2 t := by
    intro t ht z
    have hyt : by_ < y t := by linarith [hy_lo t ht]
    have h1 : HasFDerivAt (fun w => symStep (y t) by_ (L2 t w))
        (deriv (symStep (y t) by_) (L2 t z) • L2 t) z :=
      ((contDiff_symStep hby hyt).differentiable (by simp) (L2 t z)).hasDerivAt.comp_hasFDerivAt z
        (L2 t).hasFDerivAt
    have heq : vertCutoff lv F y by_ t = fun w => 1 - symStep (y t) by_ (L2 t w) := by
      funext w; simp [vertCutoff, L2, e2, chartInvCLM_apply]
    rw [heq]
    have h2 : HasFDerivAt (fun w => 1 - symStep (y t) by_ (L2 t w))
        (-(deriv (symStep (y t) by_) (L2 t z) • L2 t)) z :=
      (hasFDerivAt_const (1 : ℝ) z).sub h1 |>.congr_fderiv (by simp)
    rw [h2.fderiv]
    exact ContinuousLinearMap.ext fun v => by simp [L2, e2, chartInvCLM_apply]
  have hdsym_eq : ∀ t ∈ Icc 0 lv.T, ∀ r : ℝ,
      deriv (symStep (y t) by_) r =
        (if 0 < r then (1 : ℝ) else -1) * deriv monoStep ((|r| - (y t - by_)) / by_) / by_ := by
    intro t ht r
    have hyt : by_ < y t := by linarith [hy_lo t ht]
    rw [(hasDerivAt_symStep hby hyt r).deriv]
    by_cases hr0 : r = 0
    · subst hr0
      have hle : (|(0 : ℝ)| - (y t - by_)) / by_ < 0 := by
        rw [abs_zero]; exact div_neg_of_neg_of_pos (by linarith [hy_lo t ht]) hby
      have hdm0 : deriv monoStep ((|(0 : ℝ)| - (y t - by_)) / by_) = 0 := by
        have hev : monoStep =ᶠ[𝓝 ((|(0 : ℝ)| - (y t - by_)) / by_)] fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hle] with x hx
          exact monoStep_of_nonpos (le_of_lt hx)
        rw [hev.deriv_eq, deriv_const]
      rw [hdm0]; simp
    · simp [hr0]
  -- Continuity of `fun p => -(deriv (symStep (y p.1) by_) (chartInv F p.1 p.2).2)` on `Icc 0 T × univ`:
  have hdm_cont : Continuous (deriv monoStep) :=
    (contDiff_infty_iff_deriv.mp contDiff_monoStep).2.continuous
  have hcoeff_cont : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) =>
        -((if 0 < (lv.chartInv F p.1 p.2).2 then (1 : ℝ) else -1) *
          deriv monoStep ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_) / by_))
      (Icc 0 lv.T ×ˢ univ) := by
    intro p hp
    have hY := hY_cont p hp
    have hs := hs_cont p hp
    have hdm := hdm_cont.continuousAt.comp_continuousWithinAt hs
    by_cases hY0 : (lv.chartInv F p.1 p.2).2 = 0
    · -- Near `Y = 0`, `s < 0`, so `deriv monoStep s = 0` identically on a neighborhood!
      have hs_neg : (|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_ < 0 := by
        rw [hY0, abs_zero]; exact div_neg_of_neg_of_pos (by linarith [hy_lo p.1 hp.1]) hby
      have hev_neg : ∀ᶠ q in 𝓝[Icc 0 lv.T ×ˢ univ] p,
          (|(lv.chartInv F q.1 q.2).2| - (y q.1 - by_)) / by_ < 0 :=
        hs.eventually (Iio_mem_nhds hs_neg)
      have hev0 : (fun q : ℝ × (ℝ × ℝ) =>
          -((if 0 < (lv.chartInv F q.1 q.2).2 then (1 : ℝ) else -1) *
            deriv monoStep ((|(lv.chartInv F q.1 q.2).2| - (y q.1 - by_)) / by_) / by_))
          =ᶠ[𝓝[Icc 0 lv.T ×ˢ univ] p] fun _ => (0 : ℝ) := by
        filter_upwards [hev_neg] with q hq
        have hdmq : deriv monoStep ((|(lv.chartInv F q.1 q.2).2| - (y q.1 - by_)) / by_) = 0 := by
          have hev : monoStep =ᶠ[𝓝 ((|(lv.chartInv F q.1 q.2).2| - (y q.1 - by_)) / by_)]
              fun _ => (1 : ℝ) := by
            filter_upwards [Iio_mem_nhds hq] with x hx; exact monoStep_of_nonpos hx.le
          rw [hev.deriv_eq, deriv_const]
        simp [hdmq]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev0 (by
        have hdm0 : deriv monoStep ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_) = 0 := by
          have hev : monoStep =ᶠ[𝓝 ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_)]
              fun _ => (1 : ℝ) := by
            filter_upwards [Iio_mem_nhds hs_neg] with x hx; exact monoStep_of_nonpos hx.le
          rw [hev.deriv_eq, deriv_const]
        simp [hdm0])
    · rcases lt_or_gt_of_ne hY0 with hlt | hgt
      · have hev_lt : ∀ᶠ q in 𝓝[Icc 0 lv.T ×ˢ univ] p, (lv.chartInv F q.1 q.2).2 < 0 :=
          hY.eventually (Iio_mem_nhds hlt)
        refine (((continuousWithinAt_const (b := (-1 : ℝ)).mul hdm).div_const by_).neg).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev_lt] with q hq
          simp [not_lt.mpr hq.le]
        · simp [not_lt.mpr hlt.le]
      · have hev_gt : ∀ᶠ q in 𝓝[Icc 0 lv.T ×ˢ univ] p, 0 < (lv.chartInv F q.1 q.2).2 :=
          hY.eventually (Ioi_mem_nhds hgt)
        refine (((continuousWithinAt_const (b := (1 : ℝ)).mul hdm).div_const by_).neg).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev_gt] with q hq
          simp [hq]
        · simp [hgt]
  have hfderiv_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (vertCutoff lv F y by_ p.1) p.2)
      (Icc 0 lv.T ×ˢ univ) := by
    refine ContinuousOn.congr (f := fun p : ℝ × (ℝ × ℝ) =>
        (-((if 0 < (lv.chartInv F p.1 p.2).2 then (1 : ℝ) else -1) *
          deriv monoStep ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_) / by_)) • L2 p.1)
      (hcoeff_cont.smul (hL2_cont.comp continuousOn_fst hfst)) ?_
    intro p hp
    dsimp only
    rw [hsp_fderiv p.1 hp.1 p.2, hdsym_eq p.1 hp.1]
  -- Time derivative `dt t z`:
  -- `d/dt (chartInv F t z).2 = -(chartInv F t (mulP (M t) z)).2`!
  let dY : ℝ → ℝ × ℝ → ℝ := fun t z => -(lv.chartInv F t (mulP (M t) z)).2
  let dt : ℝ → ℝ × ℝ → ℝ := fun t z =>
    -(deriv monoStep ((|(lv.chartInv F t z).2| - (y t - by_)) / by_) / by_) *
      ((if 0 < (lv.chartInv F t z).2 then (1 : ℝ) else -1) * dY t z - fc t)
  have hdY_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dY p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have hM_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => mulP (M p.1) p.2) (Icc 0 lv.T ×ˢ univ) := by
      have hM00 := (h.cont.comp continuousOn_fst hfst)
      have h00 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 0 0) (Icc 0 lv.T ×ˢ univ) :=
        (((continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2)) :
          Continuous fun A : Mat2 => A 0 0)).comp_continuousOn hM00
      have h01 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 0 1) (Icc 0 lv.T ×ˢ univ) :=
        (((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2)) :
          Continuous fun A : Mat2 => A 0 1)).comp_continuousOn hM00
      have h10 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 1 0) (Icc 0 lv.T ×ˢ univ) :=
        (((continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2)) :
          Continuous fun A : Mat2 => A 1 0)).comp_continuousOn hM00
      have h11 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => M p.1 1 1) (Icc 0 lv.T ×ˢ univ) :=
        (((continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2)) :
          Continuous fun A : Mat2 => A 1 1)).comp_continuousOn hM00
      have hz1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc 0 lv.T ×ˢ univ) :=
        ((continuous_fst : Continuous fun z : ℝ × ℝ => z.1).comp continuous_snd).continuousOn
      have hz2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc 0 lv.T ×ˢ univ) :=
        ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).comp continuous_snd).continuousOn
      exact ((h00.mul hz1).add (h01.mul hz2)).prodMk ((h10.mul hz1).add (h11.mul hz2))
    exact (hY_cont.comp (continuousOn_fst.prodMk hM_cont) fun p hp => ⟨hp.1, mem_univ _⟩).neg
  have hdt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dt p.1 p.2) (Icc 0 lv.T ×ˢ univ) := by
    have heq_dt : EqOn (fun p : ℝ × (ℝ × ℝ) => dt p.1 p.2)
        (fun p : ℝ × (ℝ × ℝ) =>
          (-((if 0 < (lv.chartInv F p.1 p.2).2 then (1 : ℝ) else -1) *
            deriv monoStep ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_) / by_)) * dY p.1 p.2 +
          (deriv monoStep ((|(lv.chartInv F p.1 p.2).2| - (y p.1 - by_)) / by_) / by_) * fc p.1)
        (Icc 0 lv.T ×ˢ univ) := fun p _ => by dsimp only [dt]; ring
    refine ContinuousOn.congr ?_ heq_dt
    exact (hcoeff_cont.mul hdY_cont).add
      (((hdm_cont.comp_continuousOn hs_cont).div_const by_).mul (hfc_cont.comp continuousOn_fst hfst))
  have hdt_hasDeriv : ∀ t ∈ Ioo 0 lv.T, ∀ z,
      HasDerivAt (fun s => vertCutoff lv F y by_ s z) (dt t z) t := by
    intro t ht z
    have hY_d : HasDerivAt (fun s => (lv.chartInv F s z).2) (dY t z) t := by
      have hc := hasDerivWithinAt_chartInv_comp lv h.flow h.trace hw.ne'
        (s := Icc 0 lv.T) Subset.rfl (Ioo_subset_Icc_self ht)
        (γ := fun _ => z) (r := -mulP (M t) z)
        (by rw [add_neg_cancel]; exact hasDerivWithinAt_const t (Icc 0 lv.T) z)
      have hcomp := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt t hc
      have hnhds : Icc 0 lv.T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hda := hcomp.hasDerivAt hnhds
      have hda' : HasDerivAt (fun s => (lv.chartInv F s z).2) (lv.chartInv F t (-mulP (M t) z)).2 t := hda
      convert hda' using 1
      simp only [dY, Level.chartInv, mulP_neg, smul_neg, Prod.snd_neg]
    by_cases hY0 : (lv.chartInv F t z).2 = 0
    · -- Near `t`, `s < 0`, so `vertCutoff` is identically `0` near `t`!
      have hs_neg : (|(lv.chartInv F t z).2| - (y t - by_)) / by_ < 0 := by
        rw [hY0, abs_zero]; exact div_neg_of_neg_of_pos (by linarith [hy_lo t (Ioo_subset_Icc_self ht)]) hby
      have hsc_t : ContinuousAt (fun s => (|(lv.chartInv F s z).2| - (y s - by_)) / by_) t :=
        ((continuous_abs.continuousAt.comp hY_d.continuousAt).sub
          ((hy_deriv t ht).continuousAt.sub continuousAt_const)).div_const by_
      have hev0 : (fun s => vertCutoff lv F y by_ s z) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hsc_t.eventually (Iio_mem_nhds hs_neg)] with s hs
        unfold vertCutoff symStep
        rw [monoStep_of_nonpos hs.le, sub_self]
      have hdm0 : deriv monoStep ((|(lv.chartInv F t z).2| - (y t - by_)) / by_) = 0 := by
        have hev : monoStep =ᶠ[𝓝 ((|(lv.chartInv F t z).2| - (y t - by_)) / by_)]
            fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds hs_neg] with x hx; exact monoStep_of_nonpos hx.le
        rw [hev.deriv_eq, deriv_const]
      have hdt0 : dt t z = 0 := by dsimp only [dt]; rw [hdm0]; ring
      rw [hdt0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev0
    · have habs_d : HasDerivAt (fun s => |(lv.chartInv F s z).2|)
          ((if 0 < (lv.chartInv F t z).2 then (1 : ℝ) else -1) * dY t z) t := by
        rcases lt_or_gt_of_ne hY0 with hlt | hgt
        · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt.le)), neg_one_mul]
          have hev : (fun s => |(lv.chartInv F s z).2|) =ᶠ[𝓝 t] fun s => -(lv.chartInv F s z).2 := by
            filter_upwards [hY_d.continuousAt.eventually (Iio_mem_nhds hlt)] with s hs
            exact abs_of_neg hs
          exact hY_d.neg.congr_of_eventuallyEq hev
        · rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), one_mul]
          have hev : (fun s => |(lv.chartInv F s z).2|) =ᶠ[𝓝 t] fun s => (lv.chartInv F s z).2 := by
            filter_upwards [hY_d.continuousAt.eventually (Ioi_mem_nhds hgt)] with s hs
            exact abs_of_pos hs
          exact hY_d.congr_of_eventuallyEq hev
      have harg_d : HasDerivAt (fun s => (|(lv.chartInv F s z).2| - (y s - by_)) / by_)
          (((if 0 < (lv.chartInv F t z).2 then (1 : ℝ) else -1) * dY t z - fc t) / by_) t := by
        have h1 := habs_d.sub ((hy_deriv t ht).sub (hasDerivAt_const t by_))
        simpa [sub_zero] using h1.div_const by_
      have hmono_d := ((contDiff_monoStep.differentiable (by simp) _).hasDerivAt).comp t harg_d
      have hfinal : HasDerivAt (fun s => vertCutoff lv F y by_ s z)
          (0 - deriv monoStep ((|(lv.chartInv F t z).2| - (y t - by_)) / by_) *
            (((if 0 < (lv.chartInv F t z).2 then (1 : ℝ) else -1) * dY t z - fc t) / by_)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hmono_d
      convert hfinal using 1
      dsimp only [dt]; ring
  have hmat : ∀ t ∈ Icc 0 lv.T, ∀ z (v : ℝ × ℝ),
      let Y := (lv.chartInv F t z).2
      let s := (|Y| - (y t - by_)) / by_
      dt t z + fderiv ℝ (vertCutoff lv F y by_ t) z v =
        (-(deriv monoStep s) / by_) *
          ((if 0 < Y then (1 : ℝ) else -1) * (lv.chartInv F t (v - mulP (M t) z)).2 - fc t) := by
    intro t ht z v
    rw [hsp_fderiv t ht z, hdsym_eq t ht]
    have hL2v : L2 t v = (lv.chartInv F t v).2 := by simp [L2, e2, chartInvCLM_apply]
    have hsub : (lv.chartInv F t (v - mulP (M t) z)).2 =
        (lv.chartInv F t v).2 + dY t z := by
      simp only [dY, Level.chartInv, mulP_sub, smul_sub, Prod.snd_sub]
      ring
    simp only [dt, smul_apply, hL2v, hsub, smul_eq_mul]
    ring
  exact ⟨hβ_cont, hfderiv_cont, dt, hdt_cont, hdt_hasDeriv, hmat⟩

/-! ### 3. Exact velocity difference `uDiffXY`, `P_in` / `P_ann` bounds, and `Kd` localization -/

/-- Exact relation `lv.amp F / lv.delta F t = lv.nu F t`. -/
lemma amp_div_delta_eq_nu (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (hw : lv.w ≠ 0) (hg : Frame.g F t ≠ 0) :
    lv.amp F / lv.delta F t = lv.nu F t := by
  unfold Level.amp Level.delta Level.nu
  field_simp [hw, hg]

/-- Exact `(X, Y)`-coordinate velocity difference `uDiffXY`:
`δ⁻¹ Oᵀ (u(t, chart p) - M t (chart p)) - stripVelocity ϱ lv hi o t p`. -/
def uDiffXY (ϱ : GevreyBump) (lv : Level) (D : ThreeData) (hi : StripInput) (o : StripOutput)
    (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  lv.chartInv D.F t (D.u t (lv.chart D.F t p) - mulP (D.M t) (lv.chart D.F t p)) -
    stripVelocity ϱ lv hi o t p

/-- Exact algebraic identity `(e:veldiff)` in `(X, Y)` coordinates on `sqr (2 * lv.Rb)`. -/
lemma uDiffXY_eq {ϱ : GevreyBump} {W : WaveConsts} {K : OldConsts} {τ cε Cp : ℝ}
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ W.gamma cε Cp lv D)
    {hi : StripInput} {o : StripOutput}
    (hw : 0 < lv.w)
    (hF : hi.F = D.F)
    (hV0 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V0 t p = lv.V0sharp ϱ D.M D.F t (D.Pf t) (lv.amp D.F) (D.q t) p)
    (hV1 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V1 t p = lv.V1sharp ϱ D.F t W.gamma (D.tail t) p)
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) {p : ℝ × ℝ} (hp : p ∈ sqr (2 * lv.Rb)) :
    uDiffXY ϱ lv D hi o t p =
      lv.chartInv D.F t (velOf (D.Pf t) (lv.chart D.F t p) -
        lv.oldFar D.F t (D.Pf t) (lv.chart D.F t p)) +
      lv.nu D.F t • (Kd ϱ lv.d (fun p' => D.q t (lv.chart D.F t p')) p - Kd ϱ lv.d (o.W t) p) +
      (lv.delta D.F t)⁻¹ • Kd ϱ (W.gamma / 4) (fun p' => D.tail t (lv.chart D.F t p')) p := by
  have hg : 0 < Frame.g D.F t := lv_g_pos h.old ht
  have hP_sm : ContDiff ℝ ∞ (D.Pf t) := contDiffOn_univ.mp
    (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hq_sm : ContDiff ℝ ∞ (D.q t) := contDiffOn_univ.mp
    (h.tq.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have htl_sm : ContDiff ℝ ∞ (D.tail t) := contDiffOn_univ.mp
    (h.ttail.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hP_per := h.tP.periodic t ht
  have hq_per := h.tq.periodic t ht
  have htl_per := h.ttail.periodic t ht
  obtain ⟨c₀, hc₀⟩ := h.decomp
  have hu_eq : ∀ z, D.u t z = velOf (D.Pf t) z + lv.amp D.F • velOf (D.q t) z + velOf (D.tail t) z := by
    intro z
    have hvel := velOf_eq (h.sol.vel t ht)
    have hθ_eq : D.θ t = fun w => ((c₀ + D.Pf t w) + lv.amp D.F * D.q t w) + D.tail t w := by
      funext w; exact hc₀ t ht w
    have h1 : ContDiff ℝ ∞ (fun w => c₀ + D.Pf t w) := contDiff_const.add hP_sm
    have h1p : Periodic2 (fun w => c₀ + D.Pf t w) := fun x y => by
      have hp := hP_per x y; exact ⟨by simp [hp.1], by simp [hp.2]⟩
    have h2 : ContDiff ℝ ∞ (fun w => lv.amp D.F * D.q t w) := contDiff_const.mul hq_sm
    have h2p : Periodic2 (fun w => lv.amp D.F * D.q t w) := fun x y => by
      have hp := hq_per x y; exact ⟨by simp [hp.1], by simp [hp.2]⟩
    have h3 : ContDiff ℝ ∞ (fun w => (c₀ + D.Pf t w) + lv.amp D.F * D.q t w) := h1.add h2
    have h3p : Periodic2 (fun w => (c₀ + D.Pf t w) + lv.amp D.F * D.q t w) := fun x y => by
      exact ⟨by simp [(h1p x y).1, (h2p x y).1], by simp [(h1p x y).2, (h2p x y).2]⟩
    rw [← hvel, hθ_eq, velOf_add h3 h3p htl_sm htl_per, velOf_add h1 h1p h2 h2p,
      velOf_add contDiff_const (fun _ _ => ⟨rfl, rfl⟩) hP_sm hP_per, velOf_const c₀,
      velOf_smul (lv.amp D.F) hq_sm hq_per]
    simp
  unfold uDiffXY stripVelocity
  rw [hF, hV0 t ht p hp, hV1 t ht p hp]
  unfold Level.V0sharp Level.V1sharp Level.farXY Level.frameV Level.chartInv
  rw [hu_eq (lv.chart D.F t p), amp_div_delta_eq_nu lv hw.ne' hg.ne']
  set O := Frame.O D.F t
  set δ := lv.delta D.F t
  set z := lv.chart D.F t p
  have h1 : mulP O.transpose (velOf (D.Pf t) z + lv.amp D.F • velOf (D.q t) z +
      velOf (D.tail t) z - mulP (D.M t) z) =
      mulP O.transpose (velOf (D.Pf t) z) + lv.amp D.F • mulP O.transpose (velOf (D.q t) z) +
      mulP O.transpose (velOf (D.tail t) z) - mulP O.transpose (mulP (D.M t) z) := by
    rw [mulP_sub, mulP_add, mulP_add, mulP_smul]
  have h2 : mulP O.transpose (lv.oldFar D.F t (D.Pf t) z - mulP (D.M t) z) =
      mulP O.transpose (lv.oldFar D.F t (D.Pf t) z) - mulP O.transpose (mulP (D.M t) z) :=
    mulP_sub _ _ _
  have h3 : mulP O.transpose (velOf (D.Pf t) z - lv.oldFar D.F t (D.Pf t) z) =
      mulP O.transpose (velOf (D.Pf t) z) - mulP O.transpose (lv.oldFar D.F t (D.Pf t) z) :=
    mulP_sub _ _ _
  rw [h1, h2, h3]
  have hnu : lv.nu D.F t = δ⁻¹ * lv.amp D.F := by
    rw [← amp_div_delta_eq_nu lv hw.ne' hg.ne', div_eq_inv_mul]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hnu, div_eq_inv_mul] <;> ring

/-- Smooth localized `P_in` inside `disk (δ * D_* / 2) ⊆ Ω_{D_*}`. -/
def PinSm (ϱ : GevreyBump) (lv : Level) (F : ℝ → Mat2) (Pf : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - cutoffAt ϱ (lv.delta F t * lv.Dstar / 2) z) * Pf t z

/-- `y ↦ velKernel (z - y)` is a.e. strongly measurable on `cell` (continuous off the countable lattice). -/
private lemma velKernel_sub_aestronglyMeasurable (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun y => velKernel (z - y)) (volume.restrict cell) := by
  let S : Set (ℝ × ℝ) := (fun y => z - y) ⁻¹' offLattice
  have hS_compl : Sᶜ ⊆ Set.range (fun m : ℤ × ℤ => z - latticePt m) := by
    intro y hy
    simp only [S, mem_compl_iff, mem_preimage, offLattice, mem_ofPred_eq, not_forall, not_ne_iff] at hy
    obtain ⟨m, hm⟩ := hy
    exact ⟨m, by dsimp only; rw [← hm]; abel⟩
  have hS_null : volume Sᶜ = 0 := measure_mono_null hS_compl ((Set.countable_range _).measure_zero volume)
  have hS_meas : MeasurableSet S := by
    rw [← compl_compl S]
    exact ((Set.countable_range _).mono hS_compl).measurableSet.compl
  have hcont : ContinuousOn (fun y => velKernel (z - y)) S :=
    velKernel_contDiffOn.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hy => hy)
  have hcongr : (S ∩ cell : Set (ℝ × ℝ)) =ᵐ[volume] cell :=
    MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right]; exact measure_empty,
       measure_mono_null (show cell \ (S ∩ cell) ⊆ Sᶜ from fun _ hy hS => hy.2 ⟨hS, hy.1⟩) hS_null⟩
  rw [← Measure.restrict_congr_set hcongr]
  exact (hcont.aestronglyMeasurable hS_meas).mono_measure
    (Measure.restrict_mono Set.inter_subset_left le_rfl)

set_option maxHeartbeats 600000 in
/-- Pointwise bound on `velOf (P_ann t)` and `L²` bound on `velOf (D.Pf t) - oldFar (D.Pf t)`
over `Ω_{2D}(t)` using `OldMassBound` and `h.mass`. -/
lemma Pin_and_Pann_bounds {ϱ : GevreyBump} {W : WaveConsts} {K : OldConsts} {τ cε Cp : ℝ}
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ W.gamma cε Cp lv D)
    (hs : BasicScales K lv)
    (hOM : OldMassBound lv D)
    {Ck : ℝ} (hCk : 1 ≤ Ck) (hvk : ∀ z ∈ cell, z ≠ 0 → ‖velKernel z‖ ≤ Ck / ‖z‖ ^ 2)
    {M Ds : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    (h2D_in : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      elen z ≤ lv.delta D.F t * Ds / 8)
    (hrin_le : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds / 2 ≤ 1 / 2)
    (hOmegaDs_cell : ∀ t ∈ Icc 0 lv.T, lv.OmegaPhys D.F t Ds ⊆ cell)
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    let P_in := PinSm ϱ lv D.F D.Pf t
    let P_ann := fun z => (1 - cutoffAt ϱ (D.rstar t) z) * D.Pf t z - P_in z
    -- (1) `P_in` and `P_ann` are smooth periodic:
    ContDiff ℝ ∞ P_in ∧ Periodic2 P_in ∧ ContDiff ℝ ∞ P_ann ∧ Periodic2 P_ann ∧
    -- (2) `L²(cell)` bound on `velOf P_in`:
    (∫ z in cell, ‖velOf P_in z‖ ^ 2 ≤ max Cp 0 * exp (-M ^ 2)) ∧
    -- (3) Pointwise bound on `velOf (D.Pf t) z - oldFar (D.Pf t) z - velOf P_in z` on `Ω_{2D}(t)`:
    (∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      ‖(velOf (D.Pf t) z - lv.oldFar D.F t (D.Pf t) z) - velOf P_in z‖ ≤
        Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2)) ∧
    -- (4) Pointwise bound on `velOf P_ann` on `Ω_{2D}(t)`:
    (∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      ‖velOf P_ann z‖ ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) := by
  intro P_in P_ann
  let r_in := lv.delta D.F t * Ds / 2
  have hpos := lv_pos h.old ht
  have hδ := lv_delta_pos h.old hs.w_pos ht
  have hDs_pos : 0 < Ds := by
    have hD_pos : 0 < lv.D := by linarith [hs.D_ge_two]
    rw [hDs_eq]; unfold Level.Dstar
    generalize (100 : ℕ) = N
    exact pow_pos hD_pos N
  have hrin_pos : 0 < r_in := by dsimp only [r_in]; positivity
  have hrin_le1 : r_in ≤ 1 := (hrin_le t ht).trans (by norm_num)
  have hrstar_pos : 0 < D.rstar t := lt_of_lt_of_le
    (mul_pos (by rw [← hDs_eq]; exact pow_pos hDs_pos 2) hδ) (h.rstar_ge t ht)
  have hrstar_le1 : D.rstar t ≤ 1 := h.rstar_le t ht
  have hP_sm : ContDiff ℝ ∞ (D.Pf t) := contDiffOn_univ.mp
    (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hP_per := h.tP.periodic t ht
  have hcut_in : IsCutoffAtZero (cutoffAt ϱ r_in) := cutoffAt_isCutoff ϱ hrin_pos hrin_le1
  have hcut_rs : IsCutoffAtZero (cutoffAt ϱ (D.rstar t)) := cutoffAt_isCutoff ϱ hrstar_pos hrstar_le1
  have hPin_eq : P_in = fun z => (1 - cutoffAt ϱ r_in z) * D.Pf t z := by
    funext z; simp [P_in, PinSm, r_in, hDs_eq]
  have hPin_sm : ContDiff ℝ ∞ P_in := by
    rw [hPin_eq]; exact (contDiff_const.sub hcut_in.smooth).mul hP_sm
  have hPin_per : Periodic2 P_in := fun x y => by
    rw [hPin_eq]
    have h1 := hcut_in.periodic x y; have h2 := hP_per x y
    exact ⟨by simp [h1.1, h2.1], by simp [h1.2, h2.2]⟩
  have hPann_sm : ContDiff ℝ ∞ P_ann :=
    ((contDiff_const.sub hcut_rs.smooth).mul hP_sm).sub hPin_sm
  have hPann_per : Periodic2 P_ann := fun x y => by
    have h1 := hcut_rs.periodic x y; have h2 := hP_per x y; have h3 := hPin_per x y
    exact ⟨by dsimp only [P_ann]; rw [h1.1, h2.1, h3.1],
           by dsimp only [P_ann]; rw [h1.2, h2.2, h3.2]⟩
  -- `disk r_in ⊆ Ω_{D_*}(t)` (since `B_* ≥ 1`, `|X| ≤ elen p < Ds / 2 < Ds ≤ Ds * B_*`):
  have hB1 : 1 ≤ lv.Bstar D.F t := (delta_bounds_of_scales h.old hs ht).2.2.2.1
  have hdisk_sub_Om : disk r_in ⊆ lv.OmegaPhys D.F t Ds := by
    intro y hy
    have hel : elen (lv.chartInv D.F t y) < Ds / 2 := by
      rw [elen_chartInv lv hpos hδ, inv_mul_lt_iff₀ hδ]
      have : r_in = lv.delta D.F t * (Ds / 2) := by dsimp only [r_in]; ring
      rwa [← this]
    have h1 : |(lv.chartInv D.F t y).1| ≤ elen (lv.chartInv D.F t y) := by
      rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (lv.chartInv D.F t y).1, sq_nonneg (lv.chartInv D.F t y).2])
    have h2 : |(lv.chartInv D.F t y).2| ≤ elen (lv.chartInv D.F t y) := by
      rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (lv.chartInv D.F t y).2, sq_nonneg (lv.chartInv D.F t y).1])
    exact ⟨by nlinarith, by linarith⟩
  have hOM_phys : ∫ z in lv.OmegaPhys D.F t Ds, |D.Pf t z| ≤ exp (-M ^ 2) := by
    have hcov := integral_OmegaPhys_eq lv hpos hδ Ds (fun z => |D.Pf t z|)
    rw [hcov, hDs_eq, hM_eq]
    exact hOM t ht
  -- (2) `L²(cell)` bound on `velOf P_in`:
  have hPin_L2 : ∫ z in cell, ‖velOf P_in z‖ ^ 2 ≤ max Cp 0 * exp (-M ^ 2) := by
    have hvel2 := velOf_L2_le hPin_sm hPin_per
    refine hvel2.trans ?_
    have hOm_meas : MeasurableSet (lv.OmegaPhys D.F t Ds) := measurableSet_OmegaPhys lv D.F t Ds
    have hPin_zero_out : ∀ z ∈ cell, z ∉ lv.OmegaPhys D.F t Ds → P_in z = 0 := by
      intro z hz hout
      have hnd : z ∉ disk r_in := fun hd => hout (hdisk_sub_Om hd)
      rw [hPin_eq]; dsimp only
      rw [cutoffAt_one_of_not_mem_disk ϱ hrin_pos hrin_le1 hz hnd]; simp
    have hsq_le : ∀ z ∈ cell, (P_in z) ^ 2 ≤ max Cp 0 * (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) z := by
      intro z hz
      by_cases hmem : z ∈ lv.OmegaPhys D.F t Ds
      · rw [Set.indicator_of_mem hmem, hPin_eq]; dsimp only
        have hr := cutoffAt_range ϱ r_in z
        have hP_rng := h.rangeP t ht z
        have hP_abs : |D.Pf t z| ≤ max Cp 0 := by
          rw [abs_of_nonpos hP_rng.2]; linarith [le_max_left Cp 0]
        have h1 : |1 - cutoffAt ϱ r_in z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |((1 - cutoffAt ϱ r_in z) * D.Pf t z)| ≤ |D.Pf t z| := by
          rw [abs_mul]; nlinarith [abs_nonneg (D.Pf t z)]
        calc ((1 - cutoffAt ϱ r_in z) * D.Pf t z) ^ 2
            = |(1 - cutoffAt ϱ r_in z) * D.Pf t z| ^ 2 := (sq_abs _).symm
          _ ≤ |D.Pf t z| ^ 2 := sq_le_sq' (by linarith [abs_nonneg ((1 - cutoffAt ϱ r_in z) * D.Pf t z), abs_nonneg (D.Pf t z)]) h2
          _ = |D.Pf t z| * |D.Pf t z| := sq _
          _ ≤ max Cp 0 * |D.Pf t z| := mul_le_mul_of_nonneg_right hP_abs (abs_nonneg _)
      · rw [Set.indicator_of_notMem hmem, mul_zero, hPin_zero_out z hz hmem, sq, mul_zero]
    have hInt_L : IntegrableOn (fun z => (P_in z) ^ 2) cell :=
      (hPin_sm.continuous.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell
    have hInt_R : IntegrableOn (fun z => max Cp 0 * (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) z) cell :=
      ((hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).indicator hOm_meas).const_mul _
    calc ∫ z in cell, (P_in z) ^ 2
        ≤ ∫ z in cell, max Cp 0 * (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) z :=
          setIntegral_mono_on hInt_L hInt_R Repr.measurableSet_cell hsq_le
      _ = max Cp 0 * ∫ z in cell, (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) z :=
          integral_const_mul _ _
      _ = max Cp 0 * ∫ z in lv.OmegaPhys D.F t Ds, |D.Pf t z| := by
          rw [setIntegral_indicator hOm_meas, Set.inter_eq_right.mpr (hOmegaDs_cell t ht)]
      _ ≤ max Cp 0 * exp (-M ^ 2) := mul_le_mul_of_nonneg_left hOM_phys (le_max_right _ _)
  -- Helper: centered representation reduces to `∫ y in cell, g y • velKernel (z - y)` when `g = 0` on `disk (r_in / 2)`!
  have hvel_far_eq : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ ∞ g → Periodic2 g →
      (∀ y ∈ cell, elen y ≤ r_in / 2 → g y = 0) →
      ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
        velOf g z = ∫ y in cell, g y • velKernel (z - y) := by
    intro g hg_sm hg_per hg_zero z hz
    have hz_el : elen z ≤ r_in / 4 := by
      have := h2D_in t ht z hz; dsimp only [r_in]; linarith
    have hz_cell : z ∈ cell := by
      have h1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1, sq_nonneg z.2])
      have h2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2, sq_nonneg z.1])
      have ha1 := abs_le.mp (h1.trans (hz_el.trans (show r_in / 4 ≤ 1 by linarith [hrin_le1])))
      have ha2 := abs_le.mp (h2.trans (hz_el.trans (show r_in / 4 ≤ 1 by linarith [hrin_le1])))
      exact ⟨⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩,
             ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩⟩
    have hgz0 : g z = 0 := hg_zero z hz_cell (by linarith)
    obtain ⟨hIc, hrepr⟩ := Repr.velKernel_repr_centered hg_sm hg_per (velOf_spec hg_sm hg_per) z
    rw [hrepr]
    -- Change `y ↦ z + y` using periodicity of `g (z + y) • velKernel (-y)`:
    have hper_f : Periodic2 (fun w => g w • velKernel (z - w)) := fun x y => by
      have hgp := hg_per x y
      have hv1 : velKernel (z - (x + 2 * π, y)) = velKernel (z - (x, y)) := by
        have h := (velKernel_periodic (z.1 - (x + 2 * π)) (z.2 - y)).1
        have heq : (z.1 - (x + 2 * π) + 2 * π, z.2 - y) = (z.1 - x, z.2 - y) := by ext <;> ring
        exact (show velKernel (z - (x + 2 * π, y)) = velKernel (z.1 - (x + 2 * π), z.2 - y) from rfl).trans
          (h.symm.trans (by rw [heq]; rfl))
      have hv2 : velKernel (z - (x, y + 2 * π)) = velKernel (z - (x, y)) := by
        have h := (velKernel_periodic (z.1 - x) (z.2 - (y + 2 * π))).2
        have heq : (z.1 - x, z.2 - (y + 2 * π) + 2 * π) = (z.1 - x, z.2 - y) := by ext <;> ring
        exact (show velKernel (z - (x, y + 2 * π)) = velKernel (z.1 - x, z.2 - (y + 2 * π)) from rfl).trans
          (h.symm.trans (by rw [heq]; rfl))
      exact ⟨by dsimp only; rw [hgp.1, hv1], by dsimp only; rw [hgp.2, hv2]⟩
    have hI_shift : IntegrableOn (fun y => g (z + y) • velKernel (z - (z + y))) cell := by
      refine hIc.congr (ae_of_all _ fun y => ?_)
      simp [hgz0]
    have hshift := (Repr.integral_cell_shift hper_f z hI_shift).2
    have hcongr : ∫ y in cell, (g (z + y) - g z) • velKernel (-y) =
        ∫ y in cell, g (z + y) • velKernel (z - (z + y)) :=
      setIntegral_congr_fun Repr.measurableSet_cell fun y _ => by simp [hgz0]
    exact hcongr.trans hshift.symm
  -- Helper: bound `‖velKernel (z - y)‖ ≤ Ck * (16 / (δ Ds))^2` for `z ∈ Ω_{2D}`, `y ∈ cell`, `elen y > r_in / 2`:
  have hvk_sep : ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D), ∀ y ∈ cell, r_in / 2 < elen y →
      ‖velKernel (z - y)‖ ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 := by
    intro z hz y hy hy_gt
    have hz_el : elen z ≤ r_in / 4 := by
      have := h2D_in t ht z hz; dsimp only [r_in]; linarith
    -- Wrap `z - y` into `cell` via `w := (wrap (z.1 - y.1), wrap (z.2 - y.2))`:
    let w : ℝ × ℝ := (wrap (z.1 - y.1), wrap (z.2 - y.2))
    have hw_cell : w ∈ cell := ⟨abs_le.mp (abs_wrap_le_pi _), abs_le.mp (abs_wrap_le_pi _)⟩
    have hper_w : velKernel (z - y) = velKernel w := by
      have hshift := velKernel_periodic.add_int
        (round ((z.1 - y.1) / (2 * π))) (round ((z.2 - y.2) / (2 * π))) w
      have heq : w + ((round ((z.1 - y.1) / (2 * π)) : ℝ) * (2 * π),
          (round ((z.2 - y.2) / (2 * π)) : ℝ) * (2 * π)) = z - y := by
        ext <;> simp only [w, wrap, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [heq] at hshift
      exact hshift
    -- Show `‖w‖ ≥ r_in / 8 = δ Ds / 16`!
    have hw_ge : r_in / 8 ≤ ‖w‖ := by
      -- If `elen y ≥ 1`, since `elen z ≤ 1/8`, `|z.1 - y.1| ≤ π + 1/8` and `|w|` is at least `1/2 ≥ r_in / 8`:
      by_cases hy1 : elen y ≤ 1
      · have h1 : |z.1 - y.1| < π := by
          have hz1 : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1, sq_nonneg z.2])
          have hy1' : |y.1| ≤ elen y := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs y.1, sq_nonneg y.2])
          exact (abs_sub _ _).trans_lt (by linarith [pi_gt_three])
        have h2 : |z.2 - y.2| < π := by
          have hz2 : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2, sq_nonneg z.1])
          have hy2' : |y.2| ≤ elen y := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs y.2, sq_nonneg y.1])
          exact (abs_sub _ _).trans_lt (by linarith [pi_gt_three])
        have hw_eq : w = z - y := by ext <;> simp [w, wrap_eq_self h1, wrap_eq_self h2]
        rw [hw_eq]
        have hel_sub : r_in / 4 ≤ elen (z - y) := by
          have htri : elen y ≤ elen z + elen (y - z) := by
            have hsq : y.1 ^ 2 + y.2 ^ 2 ≤ (elen z + elen (y - z)) ^ 2 := by
              have hcs : (z.1 * (y.1 - z.1) + z.2 * (y.2 - z.2)) ^ 2 ≤
                  (z.1 ^ 2 + z.2 ^ 2) * ((y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2) := by
                nlinarith [sq_nonneg (z.1 * (y.2 - z.2) - z.2 * (y.1 - z.1))]
              have hcs' : z.1 * (y.1 - z.1) + z.2 * (y.2 - z.2) ≤ elen z * elen (y - z) := by
                rw [elen, elen, ← Real.sqrt_mul (by positivity)]
                exact Real.le_sqrt_of_sq_le hcs
              have h1 : elen z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
              have h2 : elen (y - z) ^ 2 = (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 := Real.sq_sqrt (by positivity)
              nlinarith
            exact Real.sqrt_le_iff.mpr ⟨by linarith [elen_nonneg z, elen_nonneg (y - z)], hsq⟩
          have hsym : elen (y - z) = elen (z - y) := by
            simp only [elen, Prod.fst_sub, Prod.snd_sub]; congr 1; ring
          linarith
        have hle : elen (z - y) ≤ 2 * ‖z - y‖ := by
          rw [elen, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          have a1 : |(z - y).1| ≤ max |(z - y).1| |(z - y).2| := le_max_left _ _
          have a2 : |(z - y).2| ≤ max |(z - y).1| |(z - y).2| := le_max_right _ _
          have hmax_nn : 0 ≤ max |(z - y).1| |(z - y).2| := le_trans (abs_nonneg _) a1
          have hsq : (z - y).1 ^ 2 + (z - y).2 ^ 2 ≤ (2 * max |(z - y).1| |(z - y).2|) ^ 2 := by
            have s1 : (z - y).1 ^ 2 ≤ (max |(z - y).1| |(z - y).2|) ^ 2 := by
              nlinarith [sq_abs (z - y).1, abs_nonneg (z - y).1]
            have s2 : (z - y).2 ^ 2 ≤ (max |(z - y).1| |(z - y).2|) ^ 2 := by
              nlinarith [sq_abs (z - y).2, abs_nonneg (z - y).2]
            nlinarith
          exact Real.sqrt_le_iff.mpr ⟨by linarith only [hmax_nn], hsq⟩
        linarith
      · push Not at hy1
        -- `elen y > 1`, so `max |y.1| |y.2| ≥ 1/2`, while `|z.1|, |z.2| ≤ 1/8`.
        -- For any `a ∈ [-π, π]` with `|a| ≥ 1/2` and `|b| ≤ 1/8`, `|wrap (b - a)| ≥ 1/4 ≥ r_in / 8`!
        have hwrap_ge : ∀ a b : ℝ, |a| ≤ π → 1 / 2 ≤ |a| → |b| ≤ 1 / 8 → 1 / 4 ≤ |wrap (b - a)| := by
          intro a b ha_pi ha_lo hb_hi
          by_contra hlt
          push Not at hlt
          have hwk : wrap (b - a) = (b - a) - 2 * π * (round ((b - a) / (2 * π)) : ℝ) := rfl
          generalize round ((b - a) / (2 * π)) = k at hwk
          rw [hwk] at hlt
          have hba : |b - a| ≤ π + 1 / 8 := (abs_sub _ _).trans (by linarith)
          have hba_lo : 3 / 8 ≤ |b - a| := by
            have := abs_sub_abs_le_abs_sub a b
            rw [abs_sub_comm] at this; linarith
          have hk_le1 : |k| ≤ 1 := by
            by_contra hk2
            push Not at hk2
            have h2 : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (show (2 : ℤ) ≤ |k| by omega)
            have h4pi : 4 * π ≤ |2 * π * (k : ℝ)| := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [pi_pos]
            have htri : |2 * π * (k : ℝ)| - |b - a| ≤ |(b - a) - 2 * π * (k : ℝ)| := by
              rw [abs_sub_comm (b - a) (2 * π * (k : ℝ))]
              exact abs_sub_abs_le_abs_sub (2 * π * (k : ℝ)) (b - a)
            linarith [pi_gt_three, hba, h4pi, hlt, htri]
          have hk_bnd := abs_le.mp hk_le1
          have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
          rcases hcases with rfl | rfl | rfl
          · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] at hlt
            have : |b - a + 2 * π| ≥ 2 * π - (π + 1 / 8) := by
              have h1 := abs_sub_abs_le_abs_sub (2 * π) (-(b - a))
              rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), sub_neg_eq_add, add_comm] at h1
              linarith only [h1, hba]
            linarith [pi_gt_three]
          · simp only [Int.cast_zero, mul_zero, sub_zero] at hlt
            linarith
          · simp only [Int.cast_one, mul_one] at hlt
            have : |b - a - 2 * π| ≥ 2 * π - (π + 1 / 8) := by
              have h1 : |2 * π| - |b - a| ≤ |b - a - 2 * π| := by
                rw [abs_sub_comm (b - a) (2 * π)]
                exact abs_sub_abs_le_abs_sub (2 * π) (b - a)
              rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
              linarith only [h1, hba]
            linarith [pi_gt_three]
        have hrin_half : r_in ≤ 1 / 2 := hrin_le t ht
        have hz1 : |z.1| ≤ 1 / 8 := by
          have : |z.1| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.1, sq_nonneg z.2])
          linarith only [this, hz_el, hrin_half]
        have hz2 : |z.2| ≤ 1 / 8 := by
          have : |z.2| ≤ elen z := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs z.2, sq_nonneg z.1])
          linarith only [this, hz_el, hrin_half]
        have hbig : 1 / 2 ≤ |y.1| ∨ 1 / 2 ≤ |y.2| := by
          by_contra hcon; push Not at hcon
          have : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := by
            have s1 : y.1 ^ 2 ≤ 1 / 4 := by nlinarith only [sq_abs y.1, abs_nonneg y.1, hcon.1]
            have s2 : y.2 ^ 2 ≤ 1 / 4 := by nlinarith only [sq_abs y.2, abs_nonneg y.2, hcon.2]
            linarith only [s1, s2]
          have : elen y ≤ 1 := by rw [elen]; exact Real.sqrt_le_one.mpr this
          linarith only [this, hy1]
        have hw_ge4 : 1 / 4 ≤ ‖w‖ := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          rcases hbig with h1 | h2
          · exact (hwrap_ge y.1 z.1 (abs_le.mpr hy.1) h1 hz1).trans (le_max_left _ _)
          · exact (hwrap_ge y.2 z.2 (abs_le.mpr hy.2) h2 hz2).trans (le_max_right _ _)
        linarith only [hw_ge4, hrin_half]
    have hw_ne0 : w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw_ge; linarith
    rw [hper_w]
    have hbd := hvk w hw_cell hw_ne0
    have hden_eq : r_in / 8 = lv.delta D.F t * Ds / 16 := by dsimp only [r_in]; ring
    rw [hden_eq] at hw_ge
    calc ‖velKernel w‖ ≤ Ck / ‖w‖ ^ 2 := hbd
      _ ≤ Ck / (lv.delta D.F t * Ds / 16) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (sq_le_sq' (by linarith [norm_nonneg w]) hw_ge)
      _ = Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 := by field_simp
  have hCk_nn : 0 ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 :=
    mul_nonneg (by linarith only [hCk]) (sq_nonneg _)
  -- (3) Pointwise bound on `(velOf (D.Pf t) z - oldFar (D.Pf t) z) - velOf P_in z` on `Ω_{2D}(t)`:
  have hrem_bd : ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      ‖(velOf (D.Pf t) z - lv.oldFar D.F t (D.Pf t) z) - velOf P_in z‖ ≤
        Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2) := by
    intro z hz
    let g : ℝ × ℝ → ℝ := fun y => cutoffAt ϱ r_in y * D.Pf t y
    have hg_eq : g = fun y => cutoffAt ϱ r_in y * D.Pf t y := rfl
    have hg_sm : ContDiff ℝ ∞ g := hcut_in.smooth.mul hP_sm
    have hg_per : Periodic2 g := fun x y => by
      have h1 := hcut_in.periodic x y; have h2 := hP_per x y
      exact ⟨by dsimp only [g]; rw [h1.1, h2.1], by dsimp only [g]; rw [h1.2, h2.2]⟩
    have hg_zero : ∀ y ∈ cell, elen y ≤ r_in / 2 → g y = 0 := fun y _ hy => by
      dsimp only [g]
      rw [cutoffAt_zero_of_elen_le ϱ hrin_pos hrin_le1 hy, zero_mul]
    have hsub_vel : velOf (D.Pf t) z - velOf P_in z = velOf g z := by
      have hsub_eq : (fun y => D.Pf t y - P_in y) = g := by
        funext y; rw [hPin_eq]; dsimp only [g]; ring
      have := velOf_sub hP_sm hP_per hPin_sm hPin_per
      rw [hsub_eq] at this
      exact (congrFun this z).symm
    have hdiff_eq : (velOf (D.Pf t) z - lv.oldFar D.F t (D.Pf t) z) - velOf P_in z =
        ∫ y in cell, (g y - (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y) • velKernel (z - y) := by
      have h1 : (velOf (D.Pf t) z - lv.oldFar D.F t (D.Pf t) z) - velOf P_in z =
          velOf g z - lv.oldFar D.F t (D.Pf t) z := by rw [← hsub_vel]; abel
      have holdFar_eq : lv.oldFar D.F t (D.Pf t) z =
          ∫ y in cell, (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y • velKernel (z - y) := by
        unfold Level.oldFar
        have hset : lv.OmegaPhys D.F t lv.Dstar = lv.OmegaPhys D.F t Ds := congrArg (lv.OmegaPhys D.F t) hDs_eq.symm
        rw [hset]
      rw [h1, hvel_far_eq g hg_sm hg_per hg_zero z hz, holdFar_eq]
      have hC_int : IntegrableOn (fun _ : ℝ × ℝ =>
          max Cp 0 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2)) cell :=
        integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne) (hC := eNorm_ne_top)
      have hI1 : IntegrableOn (fun y => g y • velKernel (z - y)) cell := by
        refine hC_int.mono' ?_ ?_
        · exact continuous_smul.comp_aestronglyMeasurable
            ((hg_sm.continuous.aestronglyMeasurable (μ := volume.restrict cell)).prodMk
              (velKernel_sub_aestronglyMeasurable z))
        · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
          by_cases hle : elen y ≤ r_in / 2
          · rw [hg_zero y hy hle, zero_smul, norm_zero]
            exact mul_nonneg (le_max_right _ _) hCk_nn
          · push Not at hle
            rw [norm_smul, Real.norm_eq_abs, hg_eq]; dsimp only
            rw [abs_mul]
            have hr := cutoffAt_range ϱ r_in y
            have hPa : |D.Pf t y| ≤ max Cp 0 := by
              rw [abs_of_nonpos (h.rangeP t ht y).2]; linarith only [(h.rangeP t ht y).1, le_max_left Cp 0]
            have hga : |cutoffAt ϱ r_in y| * |D.Pf t y| ≤ max Cp 0 := by
              rw [abs_of_nonneg hr.1]; nlinarith only [hr.1, hr.2, hPa, abs_nonneg (D.Pf t y)]
            exact mul_le_mul hga (hvk_sep z hz y hy hle) (norm_nonneg _) (le_max_right _ _)
      have hI2 : IntegrableOn (fun y => (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y • velKernel (z - y)) cell := by
        refine hC_int.mono' ?_ ?_
        · exact continuous_smul.comp_aestronglyMeasurable
            (((hP_sm.continuous.measurable.indicator (measurableSet_OmegaPhys lv D.F t Ds).compl).aestronglyMeasurable
              (μ := volume.restrict cell)).prodMk (velKernel_sub_aestronglyMeasurable z))
        · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
          by_cases hmem : y ∈ (lv.OmegaPhys D.F t Ds)ᶜ
          · rw [Set.indicator_of_mem hmem, norm_smul, Real.norm_eq_abs]
            have hPa : |D.Pf t y| ≤ max Cp 0 := by
              rw [abs_of_nonpos (h.rangeP t ht y).2]; linarith only [(h.rangeP t ht y).1, le_max_left Cp 0]
            have hgt : r_in / 2 < elen y := by
              by_contra hle; push Not at hle
              exact hmem (hdisk_sub_Om (show elen y < r_in by linarith only [hle, hrin_pos]))
            exact mul_le_mul hPa (hvk_sep z hz y hy hgt) (norm_nonneg _) (le_max_right _ _)
          · rw [Set.indicator_of_notMem hmem, zero_smul, norm_zero]
            exact mul_nonneg (le_max_right _ _) hCk_nn
      rw [← integral_sub hI1 hI2]
      exact setIntegral_congr_fun Repr.measurableSet_cell fun y _ => (sub_smul _ _ _).symm
    rw [hdiff_eq]
    have hpt_bd : ∀ y ∈ cell,
        ‖(g y - (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y) • velKernel (z - y)‖ ≤
          (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) * (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) y := by
      intro y hy
      by_cases hOm : y ∈ lv.OmegaPhys D.F t Ds
      · rw [Set.indicator_of_mem hOm, Set.indicator_of_notMem (by simp [hOm]), sub_zero]
        by_cases hle : elen y ≤ r_in / 2
        · rw [hg_zero y hy hle, zero_smul, norm_zero]
          exact mul_nonneg hCk_nn (abs_nonneg _)
        · push Not at hle
          rw [norm_smul, Real.norm_eq_abs, hg_eq]; dsimp only
          rw [abs_mul, abs_of_nonneg (cutoffAt_range ϱ r_in y).1]
          have h1 : cutoffAt ϱ r_in y * |D.Pf t y| ≤ |D.Pf t y| := by
            nlinarith only [(cutoffAt_range ϱ r_in y).2, abs_nonneg (D.Pf t y)]
          rw [mul_comm (cutoffAt ϱ r_in y * |D.Pf t y|)]
          exact mul_le_mul (hvk_sep z hz y hy hle) h1
            (mul_nonneg (cutoffAt_range ϱ r_in y).1 (abs_nonneg _)) hCk_nn
      · rw [Set.indicator_of_notMem hOm, Set.indicator_of_mem hOm, mul_zero]
        have hnd : y ∉ disk r_in := fun hd => hOm (hdisk_sub_Om hd)
        rw [hg_eq]; dsimp only
        rw [cutoffAt_one_of_not_mem_disk ϱ hrin_pos hrin_le1 hy hnd, one_mul, sub_self,
          zero_smul, norm_zero]
    have hI_rhs : IntegrableOn (fun y => (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) *
        (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) y) cell :=
      ((hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).indicator
        (measurableSet_OmegaPhys lv D.F t Ds)).const_mul _
    calc ‖∫ y in cell, (g y - (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y) • velKernel (z - y)‖
        ≤ ∫ y in cell, ‖(g y - (lv.OmegaPhys D.F t Ds)ᶜ.indicator (D.Pf t) y) • velKernel (z - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in cell, (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) *
            (lv.OmegaPhys D.F t Ds).indicator (fun w => |D.Pf t w|) y :=
          setIntegral_mono_on
            (by
              refine hI_rhs.mono' ?_ ?_
              · exact (continuous_smul.comp_aestronglyMeasurable
                  (((hg_sm.continuous.measurable.sub (hP_sm.continuous.measurable.indicator
                    (measurableSet_OmegaPhys lv D.F t Ds).compl)).aestronglyMeasurable
                    (μ := volume.restrict cell)).prodMk (velKernel_sub_aestronglyMeasurable z))).norm
              · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact hpt_bd y hy)
            hI_rhs Repr.measurableSet_cell hpt_bd
      _ = Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * ∫ y in lv.OmegaPhys D.F t Ds, |D.Pf t y| := by
          rw [integral_const_mul, setIntegral_indicator (measurableSet_OmegaPhys lv D.F t Ds),
            Set.inter_eq_right.mpr (hOmegaDs_cell t ht)]
      _ ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2) :=
          mul_le_mul_of_nonneg_left hOM_phys hCk_nn
  -- (4) Pointwise bound on `velOf P_ann` on `Ω_{2D}(t)`:
  have hPann_bd : ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      ‖velOf P_ann z‖ ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M) := by
    intro z hz
    have hPann_eq : ∀ y, P_ann y = (cutoffAt ϱ r_in y - cutoffAt ϱ (D.rstar t) y) * D.Pf t y := by
      intro y; dsimp only [P_ann]; rw [hPin_eq]; ring
    have hrin_le_rs : r_in ≤ D.rstar t := by
      have hge := h.rstar_ge t ht
      have hDs1 : 1 ≤ Ds := by
        have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
        rw [hDs_eq]; unfold Level.Dstar
        generalize (100 : ℕ) = N
        exact one_le_pow₀ hD1
      have hDs_le : Ds ≤ Ds ^ 2 := by nlinarith only [hDs1]
      rw [← hDs_eq] at hge
      dsimp only [r_in]; nlinarith only [hge, hDs_le, hδ]
    have hPann_zero : ∀ y ∈ cell, elen y ≤ r_in / 2 → P_ann y = 0 := fun y _ hy => by
      rw [hPann_eq y, cutoffAt_zero_of_elen_le ϱ hrin_pos hrin_le1 hy,
        cutoffAt_zero_of_elen_le ϱ hrstar_pos hrstar_le1 (hy.trans (by linarith only [hrin_le_rs])), sub_self, zero_mul]
    rw [hvel_far_eq P_ann hPann_sm hPann_per hPann_zero z hz]
    have hdisk_meas : MeasurableSet (disk (D.rstar t)) :=
      isOpen_lt (by unfold elen; fun_prop) continuous_const |>.measurableSet
    have hdisk_cell : disk (D.rstar t) ⊆ cell := fun y hy => by
      have h1 : |y.1| ≤ elen y := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs y.1, sq_nonneg y.2])
      have h2 : |y.2| ≤ elen y := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs y.2, sq_nonneg y.1])
      have ha1 := abs_le.mp (h1.trans (hy.le.trans hrstar_le1))
      have ha2 := abs_le.mp (h2.trans (hy.le.trans hrstar_le1))
      exact ⟨⟨by linarith only [ha1.1, pi_gt_three], by linarith only [ha1.2, pi_gt_three]⟩,
             ⟨by linarith only [ha2.1, pi_gt_three], by linarith only [ha2.2, pi_gt_three]⟩⟩
    have hpt_bd : ∀ y ∈ cell,
        ‖P_ann y • velKernel (z - y)‖ ≤
          (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) * (disk (D.rstar t)).indicator (fun w => |D.Pf t w|) y := by
      intro y hy
      by_cases hd : y ∈ disk (D.rstar t)
      · rw [Set.indicator_of_mem hd]
        by_cases hle : elen y ≤ r_in / 2
        · rw [hPann_zero y hy hle, zero_smul, norm_zero]
          exact mul_nonneg hCk_nn (abs_nonneg _)
        · push Not at hle
          rw [norm_smul, Real.norm_eq_abs, hPann_eq y, abs_mul]
          have hr1 := cutoffAt_range ϱ r_in y
          have hr2 := cutoffAt_range ϱ (D.rstar t) y
          have hdiff1 : |cutoffAt ϱ r_in y - cutoffAt ϱ (D.rstar t) y| ≤ 1 :=
            abs_le.mpr ⟨by linarith only [hr1.1, hr2.2], by linarith only [hr1.2, hr2.1]⟩
          have h1 : |cutoffAt ϱ r_in y - cutoffAt ϱ (D.rstar t) y| * |D.Pf t y| ≤ |D.Pf t y| := by
            nlinarith only [hdiff1, abs_nonneg (D.Pf t y)]
          rw [mul_comm (|cutoffAt ϱ r_in y - cutoffAt ϱ (D.rstar t) y| * |D.Pf t y|)]
          exact mul_le_mul (hvk_sep z hz y hy hle) h1
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCk_nn
      · rw [Set.indicator_of_notMem hd, mul_zero]
        have hnd_in : y ∉ disk r_in := fun h' => hd (lt_of_lt_of_le h' hrin_le_rs)
        rw [hPann_eq y, cutoffAt_one_of_not_mem_disk ϱ hrin_pos hrin_le1 hy hnd_in,
          cutoffAt_one_of_not_mem_disk ϱ hrstar_pos hrstar_le1 hy hd, sub_self, zero_mul,
          zero_smul, norm_zero]
    have hI_rhs : IntegrableOn (fun y => (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) *
        (disk (D.rstar t)).indicator (fun w => |D.Pf t w|) y) cell :=
      ((hP_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).indicator
        hdisk_meas).const_mul _
    calc ‖∫ y in cell, P_ann y • velKernel (z - y)‖
        ≤ ∫ y in cell, ‖P_ann y • velKernel (z - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in cell, (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2) *
            (disk (D.rstar t)).indicator (fun w => |D.Pf t w|) y :=
          setIntegral_mono_on
            (by
              refine hI_rhs.mono' ?_ ?_
              · exact (continuous_smul.comp_aestronglyMeasurable
                  ((hPann_sm.continuous.aestronglyMeasurable (μ := volume.restrict cell)).prodMk
                    (velKernel_sub_aestronglyMeasurable z))).norm
              · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                exact hpt_bd y hy)
            hI_rhs Repr.measurableSet_cell hpt_bd
      _ = Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * ∫ y in disk (D.rstar t), |D.Pf t y| := by
          rw [integral_const_mul, setIntegral_indicator hdisk_meas, Set.inter_eq_right.mpr hdisk_cell]
      _ ≤ Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M) := by
          rw [hM_eq]; exact mul_le_mul_of_nonneg_left (h.mass t ht) hCk_nn
  exact ⟨hPin_sm, hPin_per, hPann_sm, hPann_per, hPin_L2, hrem_bd, hPann_bd⟩

/-- Localization of `nearPotential`: if `f₁ = f₂` on `p + sqr (dd + ε)` (`ε > 0`), then
`nearPotential ϱ dd f₁ = nearPotential ϱ dd f₂` on `Metric.ball p ε`, hence `Kd ϱ dd f₁ p = Kd ϱ dd f₂ p`. -/
lemma nearPotential_eventuallyEq_of_eq_on {ϱ : GevreyBump} {dd ε : ℝ} (hdd : 0 < dd) (hε : 0 < ε)
    {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (heq : ∀ p', |p'.1 - p.1| < dd + ε → |p'.2 - p.2| < dd + ε → f₁ p' = f₂ p') :
    nearPotential ϱ dd f₁ =ᶠ[𝓝 p] nearPotential ϱ dd f₂ := by
  filter_upwards [Metric.ball_mem_nhds p hε] with q hq
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hq
  have hq1 : |q.1 - p.1| < ε := (le_max_left _ _).trans_lt hq
  have hq2 : |q.2 - p.2| < ε := (le_max_right _ _).trans_lt hq
  unfold nearPotential
  refine integral_congr_ae (ae_of_all _ fun p' => ?_)
  by_cases hmem : q - p' ∈ sqr dd
  · have h1 : |p'.1 - p.1| < dd + ε := by
      have hm1 : |q.1 - p'.1| ≤ dd := hmem.1
      have : p'.1 - p.1 = (q.1 - p.1) - (q.1 - p'.1) := by ring
      rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
    have h2 : |p'.2 - p.2| < dd + ε := by
      have hm2 : |q.2 - p'.2| ≤ dd := hmem.2
      have : p'.2 - p.2 = (q.2 - p.2) - (q.2 - p'.2) := by ring
      rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
    dsimp only
    rw [heq p' h1 h2]
  · dsimp only
    rw [Gcut_zero_of_not_mem_sqr ϱ hdd hmem, zero_mul, zero_mul]

lemma Kd_eq_of_eq_on {ϱ : GevreyBump} {dd ε : ℝ} (hdd : 0 < dd) (hε : 0 < ε)
    {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (heq : ∀ p', |p'.1 - p.1| < dd + ε → |p'.2 - p.2| < dd + ε → f₁ p' = f₂ p') :
    Kd ϱ dd f₁ p = Kd ϱ dd f₂ p := by
  have hev := nearPotential_eventuallyEq_of_eq_on (ϱ := ϱ) hdd hε heq
  unfold Kd
  rw [hev.fderiv_eq]

/-- `Gcut ϱ dd` is integrable on `ℝ × ℝ` (supported in `sqr dd` with `O(1/r)` singularity). -/
lemma integrable_Gcut (ϱ : GevreyBump) {dd : ℝ} (hdd : 0 < dd) :
    Integrable (Gcut ϱ dd) volume := by
  have hmeas : Measurable (Gcut ϱ dd) := by
    unfold Gcut
    exact (((ϱ.smooth.continuous.comp (continuous_fst.div_const dd)).mul
      (ϱ.smooth.continuous.comp (continuous_snd.div_const dd))).measurable).div
      ((continuous_const.mul (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).measurable)
  -- On `sqr dd`, `|Gcut ϱ dd z| ≤ 1 / (2 π * ‖z‖)`.
  -- Integrate `1 / ‖z‖` over `sqr dd` by splitting into `|z.1| ≥ |z.2|` and `|z.2| ≥ |z.1|`:
  let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.1| ≤ dd ∧ |z.2| ≤ |z.1|}
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | |z.2| ≤ dd ∧ |z.1| ≤ |z.2|}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) (continuous_abs.measurable.comp measurable_fst))
  have hB_meas : MeasurableSet B :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst) (continuous_abs.measurable.comp measurable_snd))
  have hsqr_sub : sqr dd ⊆ A ∪ B := fun z hz => by
    rcases le_total |z.2| |z.1| with h | h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨hz.2, h⟩
  have hA_int : IntegrableOn (fun z : ℝ × ℝ => (‖z‖)⁻¹) A volume := by
    have hAe : ∀ z ∈ A, (‖z‖)⁻¹ = (|z.1|)⁻¹ := fun z hz => by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left hz.2]
    refine ((integrable_indicator_iff hA_meas).mp ?_).congr_fun (fun z hz => (hAe z hz).symm) hA_meas
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · constructor
      · refine ae_of_all _ fun x => ?_
        by_cases hx : |x| ≤ dd
        · have hslice : (fun y => A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (x, y)) =
              (Icc (-|x|) |x|).indicator (fun _ => (|x|)⁻¹) := by
            funext y
            by_cases hy : |y| ≤ |x|
            · rw [Set.indicator_of_mem (show (x, y) ∈ A from ⟨hx, hy⟩),
                Set.indicator_of_mem (show y ∈ Icc (-|x|) |x| from abs_le.mp hy)]
            · rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hy h.2),
                Set.indicator_of_notMem (fun h => hy (abs_le.mpr h))]
          rw [hslice]
          exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        · have h0 : (fun y => A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (x, y)) = 0 :=
            funext fun y => Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hx h.1) _
          rw [h0]; exact integrable_zero _ _ _
      · have houter : (fun x => ∫ y, ‖A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (x, y)‖) =
            fun x => if x = 0 then 0 else (Icc (-dd) dd).indicator (fun _ => (2 : ℝ)) x := by
          funext x
          by_cases hx0 : x = 0
          · subst hx0; simp only [↓reduceIte]
            have h0 : ∀ y, y ≠ 0 → ‖A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (0, y)‖ = 0 := fun y hy => by
              rw [Set.indicator_of_notMem (fun (h : (0, y) ∈ A) => by
                have := h.2; simp at this; exact hy this), norm_zero]
            exact integral_eq_zero_of_ae (by
              filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
              exact h0 y hy)
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hx0)]
            by_cases hx : |x| ≤ dd
            · rw [Set.indicator_of_mem (show x ∈ Icc (-dd) dd from abs_le.mp hx)]
              have hslice : (fun y => ‖A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (x, y)‖) =
                  (Icc (-|x|) |x|).indicator (fun _ => (|x|)⁻¹) := by
                funext y
                by_cases hy : |y| ≤ |x|
                · rw [Set.indicator_of_mem (show (x, y) ∈ A from ⟨hx, hy⟩),
                    Set.indicator_of_mem (show y ∈ Icc (-|x|) |x| from abs_le.mp hy),
                    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (abs_nonneg x))]
                · rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hy h.2),
                    Set.indicator_of_notMem (fun h => hy (abs_le.mpr h)), norm_zero]
              rw [hslice, MeasureTheory.integral_indicator measurableSet_Icc, setIntegral_const,
                Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg x]),
                smul_eq_mul]
              have hxp : 0 < |x| := abs_pos.mpr hx0
              field_simp [hxp.ne']; ring
            · rw [Set.indicator_of_notMem (fun h => hx (abs_le.mpr h))]
              have h0 : ∀ y, ‖A.indicator (fun z : ℝ × ℝ => (|z.1|)⁻¹) (x, y)‖ = 0 := fun y => by
                rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ A) => hx h.1), norm_zero]
              simp [h0]
        rw [houter]
        refine ((integrableOn_const (C := (2 : ℝ)) (s := Icc (-dd) dd) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).congr ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Set.mem_compl_singleton_iff.mp hx))]
    · exact ((continuous_abs.measurable.comp measurable_fst).inv.indicator hA_meas).aestronglyMeasurable
  have hB_int : IntegrableOn (fun z : ℝ × ℝ => (‖z‖)⁻¹) B volume := by
    have hmp := Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    have hBA : Prod.swap ⁻¹' A = B := by ext ⟨x, y⟩; simp [A, B]
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (f := fun z : ℝ × ℝ => (‖z‖)⁻¹) (s := A)).mpr (by rwa [Measure.volume_eq_prod] at hA_int)
    rw [hBA, ← Measure.volume_eq_prod] at h1
    exact h1.congr_fun (fun z _ => by simp [Prod.norm_def, max_comm]) hB_meas
  have hdom : Integrable ((A ∪ B).indicator (fun z : ℝ × ℝ => (‖z‖)⁻¹)) volume :=
    (integrable_indicator_iff (hA_meas.union hB_meas)).mpr (hA_int.union hB_int)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hmem : z ∈ sqr dd
  · rw [Set.indicator_of_mem (hsqr_sub hmem), Real.norm_eq_abs]
    by_cases hz0 : z = 0
    · subst hz0; simp [Gcut]
    · unfold Gcut
      have hr1 := ϱ.range (z.1 / dd); have hr2 := ϱ.range (z.2 / dd)
      have hprod : 0 ≤ ϱ.toFun (z.1 / dd) * ϱ.toFun (z.2 / dd) ∧
          ϱ.toFun (z.1 / dd) * ϱ.toFun (z.2 / dd) ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      have hden_pos : 0 < 2 * π * √(z.1 ^ 2 + z.2 ^ 2) := by
        have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
          rcases not_and_or.mp (fun h => hz0 (Prod.ext h.1 h.2)) with h1 | h2
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
        exact mul_pos (by positivity) (Real.sqrt_pos.mpr hpos)
      rw [abs_of_nonneg (div_nonneg hprod.1 hden_pos.le)]
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hle_el : ‖z‖ ≤ √(z.1 ^ 2 + z.2 ^ 2) := KernelAux.norm_le_elen z
      calc ϱ.toFun (z.1 / dd) * ϱ.toFun (z.2 / dd) / (2 * π * √(z.1 ^ 2 + z.2 ^ 2))
          ≤ 1 / (2 * π * √(z.1 ^ 2 + z.2 ^ 2)) := div_le_div_of_nonneg_right hprod.2 hden_pos.le
        _ ≤ 1 / ‖z‖ := div_le_div_of_nonneg_left zero_le_one hnz (by nlinarith [pi_gt_three])
        _ = (‖z‖)⁻¹ := one_div _
  · rw [Gcut_zero_of_not_mem_sqr ϱ hdd hmem, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- For `h ∈ C¹_c(ℝ²)`, `nearPotential ϱ dd h` is differentiable everywhere on `ℝ²`. -/
lemma nearPotential_differentiableAt_of_c1c {ϱ : GevreyBump} {dd : ℝ} (hdd : 0 < dd)
    {h : ℝ × ℝ → ℝ} (hh_c1 : ContDiff ℝ 1 h) (hh_supp : HasCompactSupport h) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (nearPotential ϱ dd h) p := by
  -- Rewrite `nearPotential ϱ dd h q = ∫ u, Gcut ϱ dd u * h (q - u)`:
  have heq : nearPotential ϱ dd h = fun q => ∫ u, Gcut ϱ dd u * h (q - u) := by
    funext q
    unfold nearPotential
    have h1 := integral_sub_left_eq_self (fun z' => Gcut ϱ dd (q - z') * h z') volume q
    simpa [sub_sub_cancel] using h1.symm
  rw [heq]
  have hG_int := integrable_Gcut ϱ hdd
  obtain ⟨M0, hM0⟩ := hh_supp.exists_bound_of_continuous hh_c1.continuous
  obtain ⟨M1, hM1⟩ := (hh_supp.fderiv ℝ).exists_bound_of_continuous (hh_c1.continuous_fderiv one_ne_zero)
  have hF_deriv : ∀ q u, HasFDerivAt (fun w => Gcut ϱ dd u * h (w - u))
      (Gcut ϱ dd u • fderiv ℝ h (q - u)) q := fun q u => by
    have hd := (hh_c1.differentiable one_ne_zero (q - u)).hasFDerivAt.comp q
      ((hasFDerivAt_id q).sub_const u)
    have hconst := hd.const_mul (Gcut ϱ dd u)
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hconst
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun q u => Gcut ϱ dd u * h (q - u))
    (F' := fun q u => Gcut ϱ dd u • fderiv ℝ h (q - u))
    (x₀ := p) (s := Metric.ball p 1)
    (bound := fun u => ‖Gcut ϱ dd u‖ * max M1 0)
    (Metric.ball_mem_nhds p one_pos)
    (by
      filter_upwards with q
      exact (hG_int.aestronglyMeasurable.mul
        (hh_c1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (by
      refine (hG_int.norm.mul_const (max M0 0)).mono'
        (hG_int.aestronglyMeasurable.mul
          (hh_c1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun u => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM0 _).trans (le_max_left _ _)) (norm_nonneg _))
    (by
      exact (hG_int.aestronglyMeasurable.smul
        ((hh_c1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (ae_of_all _ fun u q _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hM1 _).trans (le_max_left _ _)) (norm_nonneg _))
    (hG_int.norm.mul_const (max M1 0))
    (ae_of_all _ fun u q _ => hF_deriv q u)
  exact hmain.differentiableAt

/-- Localized linearity of `Kd`: if `f₁, f₂` agree on `p + sqr (dd + ε)` with `C¹_c` functions `g₁, g₂`,
then `Kd ϱ dd f₁ p - Kd ϱ dd f₂ p = Kd ϱ dd (g₁ - g₂) p`. -/
lemma Kd_sub_local {ϱ : GevreyBump} {dd ε : ℝ} (hdd : 0 < dd) (hε : 0 < ε)
    {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg1_c1 : ContDiff ℝ 1 g₁) (hg1_supp : HasCompactSupport g₁)
    (hg2_c1 : ContDiff ℝ 1 g₂) (hg2_supp : HasCompactSupport g₂)
    (heq1 : ∀ p', |p'.1 - p.1| < dd + ε → |p'.2 - p.2| < dd + ε → f₁ p' = g₁ p')
    (heq2 : ∀ p', |p'.1 - p.1| < dd + ε → |p'.2 - p.2| < dd + ε → f₂ p' = g₂ p') :
    Kd ϱ dd f₁ p - Kd ϱ dd f₂ p = Kd ϱ dd (fun x => g₁ x - g₂ x) p := by
  rw [Kd_eq_of_eq_on hdd hε heq1, Kd_eq_of_eq_on hdd hε heq2]
  have hG_int := integrable_Gcut ϱ hdd
  obtain ⟨M1, hM1⟩ := hg1_supp.exists_bound_of_continuous hg1_c1.continuous
  obtain ⟨M2, hM2⟩ := hg2_supp.exists_bound_of_continuous hg2_c1.continuous
  have hsub_np : nearPotential ϱ dd (fun x => g₁ x - g₂ x) =
      fun q => nearPotential ϱ dd g₁ q - nearPotential ϱ dd g₂ q := by
    funext q
    unfold nearPotential
    have hI1 : Integrable (fun z' => Gcut ϱ dd (q - z') * g₁ z') volume := by
      have hGq : Integrable (fun z' => Gcut ϱ dd (q - z')) volume := by
        have h1 := hG_int.comp_sub_left q
        exact h1
      refine (hGq.norm.mul_const (max M1 0)).mono'
        (hGq.aestronglyMeasurable.mul hg1_c1.continuous.aestronglyMeasurable) (ae_of_all _ fun z' => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM1 z').trans (le_max_left _ _)) (norm_nonneg _)
    have hI2 : Integrable (fun z' => Gcut ϱ dd (q - z') * g₂ z') volume := by
      have hGq : Integrable (fun z' => Gcut ϱ dd (q - z')) volume := hG_int.comp_sub_left q
      refine (hGq.norm.mul_const (max M2 0)).mono'
        (hGq.aestronglyMeasurable.mul hg2_c1.continuous.aestronglyMeasurable) (ae_of_all _ fun z' => ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM2 z').trans (le_max_left _ _)) (norm_nonneg _)
    have hsplit : (fun z' => Gcut ϱ dd (q - z') * (g₁ z' - g₂ z')) =
        fun z' => Gcut ϱ dd (q - z') * g₁ z' - Gcut ϱ dd (q - z') * g₂ z' := funext fun z' => mul_sub _ _ _
    rw [hsplit, integral_sub hI1 hI2]
  unfold Kd
  rw [hsub_np]
  have hd1 := nearPotential_differentiableAt_of_c1c (ϱ := ϱ) hdd hg1_c1 hg1_supp p
  have hd2 := nearPotential_differentiableAt_of_c1c (ϱ := ϱ) hdd hg2_c1 hg2_supp p
  have hfd : fderiv ℝ (fun q => nearPotential ϱ dd g₁ q - nearPotential ϱ dd g₂ q) p =
      fderiv ℝ (nearPotential ϱ dd g₁) p - fderiv ℝ (nearPotential ϱ dd g₂) p :=
    fderiv_sub hd1 hd2
  rw [hfd]
  ext
  · simp; ring
  · simp

/-- Smooth compactly supported rectangle cutoff in `(X, Y)` coordinates:
equals `1` on `Ω_{ξ - b}(t)`, supported in `Ω_ξ(t)`. -/
def xyCutoff (B ξ b : ℝ) (p : ℝ × ℝ) : ℝ :=
  symStep ξ b (p.1 / B) * symStep ξ b p.2

lemma xyCutoff_props {B ξ b : ℝ} (hB : 0 < B) (hb : 0 < b) (hξ : b < ξ) :
    ContDiff ℝ ∞ (xyCutoff B ξ b) ∧
    HasCompactSupport (xyCutoff B ξ b) ∧
    (∀ p, 0 ≤ xyCutoff B ξ b p ∧ xyCutoff B ξ b p ≤ 1) ∧
    (∀ p, |p.1| ≤ (ξ - b) * B → |p.2| ≤ ξ - b → xyCutoff B ξ b p = 1) ∧
    (∀ p, ξ * B ≤ |p.1| ∨ ξ ≤ |p.2| → xyCutoff B ξ b p = 0) := by
  have hsm : ContDiff ℝ ∞ (xyCutoff B ξ b) :=
    ((contDiff_symStep hb hξ).comp (contDiff_fst.div_const B)).mul
      ((contDiff_symStep hb hξ).comp contDiff_snd)
  have hrng : ∀ p, 0 ≤ xyCutoff B ξ b p ∧ xyCutoff B ξ b p ≤ 1 := fun p => by
    unfold xyCutoff symStep
    have h1 := monoStep_range ((|p.1 / B| - (ξ - b)) / b)
    have h2 := monoStep_range ((|p.2| - (ξ - b)) / b)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  have hone : ∀ p, |p.1| ≤ (ξ - b) * B → |p.2| ≤ ξ - b → xyCutoff B ξ b p = 1 := fun p h1 h2 => by
    unfold xyCutoff symStep
    have ha : |p.1 / B| ≤ ξ - b := by
      rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]; exact h1
    rw [monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le),
      monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le), mul_one]
  have hzero : ∀ p, ξ * B ≤ |p.1| ∨ ξ ≤ |p.2| → xyCutoff B ξ b p = 0 := fun p h => by
    unfold xyCutoff symStep
    rcases h with h1 | h2
    · have ha : 1 ≤ (|p.1 / B| - (ξ - b)) / b := by
        rw [abs_div, abs_of_pos hB, one_le_div hb]
        have : ξ ≤ |p.1| / B := (le_div_iff₀ hB).mpr h1
        linarith
      rw [monoStep_of_one_le ha, zero_mul]
    · have ha : 1 ≤ (|p.2| - (ξ - b)) / b := by rw [one_le_div hb]; linarith
      rw [monoStep_of_one_le ha, mul_zero]
  have hsupp : HasCompactSupport (xyCutoff B ξ b) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -(ξ * B)) (b := ξ * B)).prod (isCompact_Icc (a := -ξ) (b := ξ))) fun p hp => ?_
    by_contra hnot
    have hout : ξ * B < |p.1| ∨ ξ < |p.2| := by
      rw [mem_prod, mem_Icc, mem_Icc] at hnot
      by_contra hle; push Not at hle
      exact hnot ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
    exact hp (hzero p (hout.imp le_of_lt le_of_lt))
  exact ⟨hsm, hsupp, hrng, hone, hzero⟩

/-! ### 4. Elementary power / Hölder inequalities and cutoff `(∂_t + u · ∇_z) α_i` bound -/

/-- For `x ≥ 0`, `M ≥ 2`, `p = M^2`: `x ^ (1 - 1 / p) ≤ 2 * x + 2 * exp (-M)`. -/
lemma rpow_one_sub_inv_le {x M : ℝ} (hx : 0 ≤ x) (hM : 2 ≤ M) :
    x ^ (1 - 1 / M ^ 2) ≤ 2 * x + 2 * exp (-M) := by
  have hM_pos : 0 < M := by linarith
  have hp_pos : 0 < M ^ 2 := by positivity
  have hexp_le2 : exp (1 / M) ≤ 2 := by
    have h1 : 1 / M ≤ 1 / 2 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hM
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← exp_natCast_mul]; norm_num
        have := Real.exp_one_lt_d9; linarith
      nlinarith [exp_pos (1 / 2 : ℝ)]
    exact (exp_le_exp.mpr h1).trans h2
  by_cases hsmall : x ≤ exp (-M)
  · have hpow_nn : 0 ≤ 1 - 1 / M ^ 2 := by
      have : 1 / M ^ 2 ≤ 1 := by rw [div_le_one hp_pos]; nlinarith
      linarith
    have h1 : x ^ (1 - 1 / M ^ 2) ≤ (exp (-M)) ^ (1 - 1 / M ^ 2) :=
      Real.rpow_le_rpow hx hsmall hpow_nn
    have h2 : (exp (-M)) ^ (1 - 1 / M ^ 2) = exp (-M) * exp (1 / M) := by
      rw [← Real.exp_mul, ← Real.exp_add]; congr 1; field_simp [hM_pos.ne']; ring
    have h3 : exp (-M) * exp (1 / M) ≤ 2 * exp (-M) := by
      nlinarith [exp_pos (-M)]
    linarith [h1, h2, h3]
  · push Not at hsmall
    have hx_pos : 0 < x := (exp_pos (-M)).trans hsmall
    have h1 : x ^ (1 - 1 / M ^ 2) = x * x ^ (-(1 / M ^ 2)) := by
      have hexp : 1 - 1 / M ^ 2 = 1 + -(1 / M ^ 2) := by ring
      rw [hexp, Real.rpow_one_add' hx_pos.le (by
        have : 1 / M ^ 2 ≤ 1 / 4 := by
          rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
        linarith)]
    have h2 : x ^ (-(1 / M ^ 2)) ≤ (exp (-M)) ^ (-(1 / M ^ 2)) :=
      Real.rpow_le_rpow_of_nonpos (exp_pos _) hsmall.le (neg_nonpos.mpr (by positivity))
    have h3 : (exp (-M)) ^ (-(1 / M ^ 2)) = exp (1 / M) := by
      rw [← Real.exp_mul]; congr 1; field_simp [hM_pos.ne']
    rw [h1]
    have h4 : x * x ^ (-(1 / M ^ 2)) ≤ x * 2 :=
      mul_le_mul_of_nonneg_left (h2.trans (h3.le.trans hexp_le2)) hx_pos.le
    linarith [exp_pos (-M)]

/-- Hölder inequality on `cell` for `∫_{cell} f * g` with `0 ≤ g ≤ 1` and `p ≥ 2`:
`∫_{cell} |f| * g ≤ (∫_{cell} g) ^ (1 - 1 / p) * (∫_{cell} |f| ^ p) ^ (1 / p)`. -/
lemma holder_cell_bound_unit {f g : ℝ × ℝ → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hf : ContinuousOn f cell) (hg_meas : Measurable g)
    (hg_rng : ∀ z ∈ cell, 0 ≤ g z ∧ g z ≤ 1) :
    ∫ z in cell, |f z| * g z ≤
      (∫ z in cell, g z) ^ (1 - 1 / p) * (∫ z in cell, |f z| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  have hq1 : 1 ≤ q := by rw [one_le_div (by linarith)]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp1, by dsimp only [q]; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]; ring⟩
  have h1q : 1 / q = 1 - 1 / p := by
    dsimp only [q]; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith)]
  have hA_int : IntegrableOn (fun z => |f z| ^ p) cell :=
    ((hf.abs.rpow_const (fun _ _ => Or.inr hp_pos.le))).integrableOn_compact Repr.isCompact_cell
  have hB_int : IntegrableOn g cell := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_rng z hz).1]
    exact (hg_rng z hz).2
  have hfg_int : IntegrableOn (fun z => |f z| * g z) cell := by
    obtain ⟨Mf, hMf⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hf.abs
    refine (integrableOn_const (C := max Mf 0) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      (hf.abs.aestronglyMeasurable Repr.measurableSet_cell |>.mul hg_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_rng z hz).1)]
    have h1 : |f z| ≤ max Mf 0 := by
      have := hMf z hz; rw [Real.norm_eq_abs, abs_abs] at this; exact this.trans (le_max_left _ _)
    calc |f z| * g z ≤ max Mf 0 * 1 := mul_le_mul h1 (hg_rng z hz).2 (hg_rng z hz).1 (le_max_right _ _)
      _ = max Mf 0 := mul_one _
  have hG_nn : 0 ≤ ∫ z in cell, g z :=
    setIntegral_nonneg Repr.measurableSet_cell fun z hz => (hg_rng z hz).1
  have hF_nn : 0 ≤ ∫ z in cell, |f z| ^ p :=
    setIntegral_nonneg Repr.measurableSet_cell fun z _ => Real.rpow_nonneg (abs_nonneg _) _
  by_cases hG0 : ∫ z in cell, g z = 0
  · have hae : ∀ᵐ z ∂(volume.restrict cell), g z = 0 := by
      have h := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz; exact (hg_rng z hz).1)
        hB_int).mp hG0
      exact h
    have hL0 : ∫ z in cell, |f z| * g z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz; simp [hz]
    rw [hL0, hG0]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hF_nn _)
  by_cases hF0 : ∫ z in cell, |f z| ^ p = 0
  · have hae : ∀ᵐ z ∂(volume.restrict cell), |f z| ^ p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) hA_int).mp hF0
    have hL0 : ∫ z in cell, |f z| * g z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have hfz0 : |f z| = 0 := by
        by_contra hne
        have : 0 < |f z| ^ p := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) p
        linarith
      simp [hfz0]
    rw [hL0, hF0]
    exact mul_nonneg (Real.rpow_nonneg hG_nn _) (Real.rpow_nonneg le_rfl _)
  have hG_pos : 0 < ∫ z in cell, g z := lt_of_le_of_ne hG_nn (Ne.symm hG0)
  have hF_pos : 0 < ∫ z in cell, |f z| ^ p := lt_of_le_of_ne hF_nn (Ne.symm hF0)
  set A : ℝ := (∫ z in cell, |f z| ^ p) ^ (1 / p)
  set B : ℝ := (∫ z in cell, g z) ^ (1 / q)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hF_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hG_pos _
  have hpt : ∀ z ∈ cell, |f z| * g z / (A * B) ≤ (|f z| / A) ^ p / p + (g z / B) ^ q / q := fun z hz => by
    have hy := Real.young_inequality_of_nonneg (div_nonneg (abs_nonneg (f z)) hA_pos.le)
      (div_nonneg (hg_rng z hz).1 hB_pos.le) hpq
    have heq : |f z| / A * (g z / B) = |f z| * g z / (A * B) := by ring
    rwa [heq] at hy
  have hpt2 : ∀ z ∈ cell, (g z / B) ^ q ≤ g z / B ^ q := fun z hz => by
    rw [Real.div_rpow (hg_rng z hz).1 hB_pos.le]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hB_pos.le _)
    exact Real.rpow_le_self_of_le_one (hg_rng z hz).1 (hg_rng z hz).2 hq1
  have hpt3 : ∀ z ∈ cell, |f z| * g z / (A * B) ≤ (|f z| ^ p / A ^ p) / p + (g z / B ^ q) / q := fun z hz => by
    have h1 := hpt z hz
    rw [Real.div_rpow (abs_nonneg _) hA_pos.le] at h1
    exact h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hpt2 z hz) hq_pos.le))
  have hI_l : IntegrableOn (fun z => |f z| * g z / (A * B)) cell := hfg_int.div_const _
  have hI_r1 : IntegrableOn (fun z => (|f z| ^ p / A ^ p) / p) cell := (hA_int.div_const _).div_const _
  have hI_r2 : IntegrableOn (fun z => (g z / B ^ q) / q) cell := (hB_int.div_const _).div_const _
  have hmono : ∫ z in cell, |f z| * g z / (A * B) ≤
      ∫ z in cell, ((|f z| ^ p / A ^ p) / p + (g z / B ^ q) / q) :=
    setIntegral_mono_on hI_l (hI_r1.add hI_r2) Repr.measurableSet_cell hpt3
  rw [integral_add hI_r1 hI_r2] at hmono
  simp_rw [integral_div] at hmono
  have hAp : A ^ p = ∫ z in cell, |f z| ^ p := by
    dsimp only [A]; rw [← Real.rpow_mul hF_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hBq : B ^ q = ∫ z in cell, g z := by
    dsimp only [B]; rw [← Real.rpow_mul hG_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  rw [hAp, hBq, div_self hF_pos.ne', div_self hG_pos.ne', one_div, one_div, hpq.inv_add_inv_eq_one] at hmono
  have hfin := (div_le_one (mul_pos hA_pos hB_pos)).mp hmono
  dsimp only [A, B] at hfin
  rw [mul_comm, h1q] at hfin
  exact hfin

/-- Cauchy–Schwarz on `cell` (`p = 2` special case of `holder_cell_bound_unit` or direct AM-GM):
`∫_{cell} |f| * |g| ≤ √(∫_{cell} f²) * √(∫_{cell} g²)`. -/
lemma cauchy_schwarz_set {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) {f g : ℝ × ℝ → ℝ}
    (hf : IntegrableOn (fun z => (f z) ^ 2) s) (hg : IntegrableOn (fun z => (g z) ^ 2) s)
    (hfg : IntegrableOn (fun z => |f z| * |g z|) s) :
    ∫ z in s, |f z| * |g z| ≤ √(∫ z in s, (f z) ^ 2) * √(∫ z in s, (g z) ^ 2) := by
  have hF_nn : 0 ≤ ∫ z in s, (f z) ^ 2 := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hG_nn : 0 ≤ ∫ z in s, (g z) ^ 2 := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  by_cases hF0 : ∫ z in s, (f z) ^ 2 = 0
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hf).mp hF0
    have hL0 : ∫ z in s, |f z| * |g z| = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have : f z = 0 := sq_eq_zero_iff.mp hz
      simp [this]
    rw [hL0, hF0, sqrt_zero, zero_mul]
  by_cases hG0 : ∫ z in s, (g z) ^ 2 = 0
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hg).mp hG0
    have hL0 : ∫ z in s, |f z| * |g z| = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with z hz
      have : g z = 0 := sq_eq_zero_iff.mp hz
      simp [this]
    rw [hL0, hG0, sqrt_zero, mul_zero]
  set A := √(∫ z in s, (f z) ^ 2)
  set B := √(∫ z in s, (g z) ^ 2)
  have hA : 0 < A := Real.sqrt_pos.mpr (lt_of_le_of_ne hF_nn (Ne.symm hF0))
  have hB : 0 < B := Real.sqrt_pos.mpr (lt_of_le_of_ne hG_nn (Ne.symm hG0))
  have hpt : ∀ z ∈ s, |f z| * |g z| / (A * B) ≤ (f z) ^ 2 / (2 * A ^ 2) + (g z) ^ 2 / (2 * B ^ 2) := fun z _ => by
    have hsq : 0 ≤ (|f z| / A - |g z| / B) ^ 2 := sq_nonneg _
    have hexp : (|f z| / A - |g z| / B) ^ 2 =
        (f z) ^ 2 / A ^ 2 - 2 * (|f z| * |g z| / (A * B)) + (g z) ^ 2 / B ^ 2 := by
      rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs]; ring
    have h2 : 0 ≤ (f z) ^ 2 / A ^ 2 - 2 * (|f z| * |g z| / (A * B)) + (g z) ^ 2 / B ^ 2 := by linarith
    have h3 : (f z) ^ 2 / (2 * A ^ 2) + (g z) ^ 2 / (2 * B ^ 2) =
        ((f z) ^ 2 / A ^ 2 + (g z) ^ 2 / B ^ 2) / 2 := by ring
    linarith
  have hmono : ∫ z in s, |f z| * |g z| / (A * B) ≤
      ∫ z in s, ((f z) ^ 2 / (2 * A ^ 2) + (g z) ^ 2 / (2 * B ^ 2)) :=
    setIntegral_mono_on (hfg.div_const _) ((hf.div_const _).add (hg.div_const _)) hs hpt
  rw [integral_add (hf.div_const _) (hg.div_const _), integral_div, integral_div, integral_div] at hmono
  have hA2 : A ^ 2 = ∫ z in s, (f z) ^ 2 := Real.sq_sqrt hF_nn
  have hB2 : B ^ 2 = ∫ z in s, (g z) ^ 2 := Real.sq_sqrt hG_nn
  rw [show (∫ z in s, (f z) ^ 2) / (2 * A ^ 2) = 1 / 2 by rw [← hA2]; field_simp [hA.ne'],
      show (∫ z in s, (g z) ^ 2) / (2 * B ^ 2) = 1 / 2 by rw [← hB2]; field_simp [hB.ne']] at hmono
  have h1 : (∫ z in s, |f z| * |g z|) / (A * B) ≤ 1 := by linarith
  exact (div_le_one (mul_pos hA hB)).mp h1

/-- Unified bound for the cutoff term `∫_{cell} ((∂_t + D.u · ∇_z) α) * g dz` in Lemma 4.3,
applicable to BOTH `g = (q - W)²` (energy `E_i`) and `g = β_i * v_eff` (mass `m_i`). -/
lemma cutoff_alpha_material_bound {ϱ : GevreyBump} {W : WaveConsts} {K : OldConsts} {τ cε Cp : ℝ}
    (hcε : 0 < cε)
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ W.gamma cε Cp lv D)
    (hs : BasicScales K lv) (hOM : OldMassBound lv D)
    {C1 Ck CCZ : ℝ} (hC1 : 0 < C1) (hCk : 1 ≤ Ck) (hCCZ : 1 ≤ CCZ)
    (hgrad_α : ∀ {ξ b t : ℝ}, 0 < b → b < ξ → 0 < D.F t 0 0 ^ 2 + D.F t 1 0 ^ 2 →
      0 < lv.delta D.F t → 1 ≤ lv.Bstar D.F t →
      ∀ z, ‖fderiv ℝ (rectCutoff lv D.F ξ b t) z‖ ≤ C1 / (lv.delta D.F t * b))
    (hvk : ∀ z ∈ cell, z ≠ 0 → ‖velKernel z‖ ≤ Ck / ‖z‖ ^ 2)
    (hCZ : ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (CCZ * p) ^ p * ∫ z in cell, |f z| ^ p)
    {M Ds : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    (h2D_in : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      elen z ≤ lv.delta D.F t * Ds / 8)
    (hrin_le : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds / 2 ≤ 1 / 2)
    (hOmegaDs_cell : ∀ t ∈ Icc 0 lv.T, lv.OmegaPhys D.F t Ds ⊆ cell)
    (h2D_taylor : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D),
      elen z ≤ lv.D ^ 150 * lv.delta D.F t)
    {ξ b t : ℝ} (ht : t ∈ Icc 0 lv.T) (hb : 0 < b) (hξ : 2 * b ≤ ξ) (hξ_le : ξ ≤ 2 * lv.D)
    -- Smallness hypotheses on the four numerical coefficients (proved once in `comparison_proof`):
    (hc1 : C1 / (b * Ds ^ 2) ≤ 1)
    (hc2 : C1 / (lv.delta D.F t * b) * √40 * √(max Cp 0 * exp (-M ^ 2)) ≤ exp (-M))
    (hc3 : C1 / (lv.delta D.F t * b) * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) ≤ 1)
    (hc4 : C1 / (lv.delta D.F t * b) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F)) ≤ 1)
    (hM_ge2 : 2 ≤ M)
    {dtα : ℝ × ℝ → ℝ}
    (hmat_α : ∀ z, dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (mulP (D.M t) z) ≤ 0)
    (hdtα_cont : ContinuousOn dtα cell)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hg_rng : ∀ z ∈ cell, 0 ≤ g z ∧ g z ≤ 1)
    {X : ℝ} (hg_int : ∫ z in lv.OmegaPhys D.F t ξ, g z ≤ X) :
    ∫ z in cell, (dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)) * g z ≤
      4 * X + 3 * exp (-M) := by
  have hpos := lv_pos h.old ht
  have hδ := lv_delta_pos h.old hs.w_pos ht
  have hB1 : 1 ≤ lv.Bstar D.F t := (delta_bounds_of_scales h.old hs ht).2.2.2.1
  have hBpos : 0 < lv.Bstar D.F t := zero_lt_one.trans_le hB1
  have hα_c1 : ContDiff ℝ 1 (rectCutoff lv D.F ξ b t) :=
    (rectCutoff_contDiff_space lv hb (by linarith) hBpos.le).of_le (by simp)
  have hα_g : ∀ z, ‖fderiv ℝ (rectCutoff lv D.F ξ b t) z‖ ≤ C1 / (lv.delta D.F t * b) :=
    hgrad_α hb (by linarith) hpos hδ hB1
  -- Decompose `D.u t z - mulP (D.M t) z`:
  obtain ⟨hPin_sm, hPin_per, hPann_sm, hPann_per, hPin_L2, _, hPann_bd⟩ :=
    Pin_and_Pann_bounds h hs hOM hCk hvk hM_eq hDs_eq h2D_in hrin_le hOmegaDs_cell ht
  let P_in := PinSm ϱ lv D.F D.Pf t
  let P_ann := fun z => (1 - cutoffAt ϱ (D.rstar t) z) * D.Pf t z - P_in z
  let P_far := fun z => cutoffAt ϱ (D.rstar t) z * D.Pf t z
  let q_tot := fun z => lv.amp D.F * D.q t z + D.tail t z
  have hP_sm : ContDiff ℝ ∞ (D.Pf t) := contDiffOn_univ.mp
    (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hP_per := h.tP.periodic t ht
  have hq_sm : ContDiff ℝ ∞ (D.q t) := contDiffOn_univ.mp
    (h.tq.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hq_per := h.tq.periodic t ht
  have htl_sm : ContDiff ℝ ∞ (D.tail t) := contDiffOn_univ.mp
    (h.ttail.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have htl_per := h.ttail.periodic t ht
  have hDs_pos : 0 < Ds := by
    have hD_pos : 0 < lv.D := by linarith [hs.D_ge_two]
    rw [hDs_eq]; unfold Level.Dstar
    generalize (100 : ℕ) = N
    exact pow_pos hD_pos N
  have hrstar_pos : 0 < D.rstar t := lt_of_lt_of_le
    (mul_pos (by rw [← hDs_eq]; exact pow_pos hDs_pos 2) hδ) (h.rstar_ge t ht)
  have hcut_rs : IsCutoffAtZero (cutoffAt ϱ (D.rstar t)) := cutoffAt_isCutoff ϱ hrstar_pos (h.rstar_le t ht)
  have hPfar_sm : ContDiff ℝ ∞ P_far := hcut_rs.smooth.mul hP_sm
  have hPfar_per : Periodic2 P_far := fun x y => by
    have h1 := hcut_rs.periodic x y; have h2 := hP_per x y
    exact ⟨by dsimp only [P_far]; rw [h1.1, h2.1], by dsimp only [P_far]; rw [h1.2, h2.2]⟩
  have hqtot_sm : ContDiff ℝ ∞ q_tot := (contDiff_const.mul hq_sm).add htl_sm
  have hqtot_per : Periodic2 q_tot := fun x y => by
    have h1 := hq_per x y; have h2 := htl_per x y
    exact ⟨by dsimp only [q_tot]; rw [h1.1, h2.1], by dsimp only [q_tot]; rw [h1.2, h2.2]⟩
  have hu_split : ∀ z, D.u t z - mulP (D.M t) z =
      (velOf P_far z - mulP (D.M t) z) + velOf P_in z + velOf P_ann z + velOf q_tot z := by
    intro z
    obtain ⟨c₀, hc₀⟩ := h.decomp
    have hvel := velOf_eq (h.sol.vel t ht)
    have hθ_eq : D.θ t = fun w => (c₀ + (P_far w + P_in w + P_ann w)) + q_tot w := by
      funext w; rw [hc₀ t ht w]; dsimp only [P_far, P_ann, q_tot]; ring
    have hP_sum : ContDiff ℝ ∞ (fun w => P_far w + P_in w + P_ann w) :=
      (hPfar_sm.add hPin_sm).add hPann_sm
    have hP_sump : Periodic2 (fun w => P_far w + P_in w + P_ann w) := fun x y => by
      have a := hPfar_per x y; have b := hPin_per x y; have c := hPann_per x y
      exact ⟨by dsimp only; exact congrArg₂ (· + ·) (congrArg₂ (· + ·) a.1 b.1) c.1,
             by dsimp only; exact congrArg₂ (· + ·) (congrArg₂ (· + ·) a.2 b.2) c.2⟩
    have hcP_sm : ContDiff ℝ ∞ (fun w => c₀ + (P_far w + P_in w + P_ann w)) :=
      contDiff_const.add hP_sum
    have hcP_per : Periodic2 (fun w => c₀ + (P_far w + P_in w + P_ann w)) := fun x y => by
      have a := hP_sump x y; exact ⟨by simp [a.1], by simp [a.2]⟩
    rw [← hvel, hθ_eq, velOf_add hcP_sm hcP_per hqtot_sm hqtot_per,
      velOf_add contDiff_const (fun _ _ => ⟨rfl, rfl⟩) hP_sum hP_sump, velOf_const c₀,
      velOf_add (hPfar_sm.add hPin_sm)
        (fun x y => ⟨by simp [(hPfar_per x y).1, (hPin_per x y).1], by simp [(hPfar_per x y).2, (hPin_per x y).2]⟩)
        hPann_sm hPann_per,
      velOf_add hPfar_sm hPfar_per hPin_sm hPin_per]
    ext <;> simp <;> ring
  -- Outside `Ω_ξ(t)`, `fderiv (rectCutoff lv D.F ξ b t) z = 0` and `dtα z + fderiv (M z) ≤ 0`!
  -- Wait: if `z ∉ Ω_ξ(t)`, `rectCutoff = 0` on `Ω_ξᶜ`, wait: on `∂ Ω_ξ`, `fderiv = 0` too because `deriv monoStep 1 = 0`!
  -- Even simpler: `fderiv (rectCutoff lv D.F ξ b t) z = 0` for ALL `z ∉ Ω_ξ(t)`!
  have hfderiv_zero_out : ∀ z, z ∉ lv.OmegaPhys D.F t ξ →
      fderiv ℝ (rectCutoff lv D.F ξ b t) z = 0 := by
    intro z hz
    rw [(rectCutoff_hasFDerivAt_space lv hb (by linarith) hBpos z).fderiv]
    have hout : ξ * lv.Bstar D.F t ≤ |(lv.chartInv D.F t z).1| ∨ ξ ≤ |(lv.chartInv D.F t z).2| := by
      by_contra hcon; push Not at hcon; exact hz hcon
    have hsym0 : ∀ r : ℝ, ξ ≤ |r| → symStep ξ b r = 0 ∧ deriv (symStep ξ b) r = 0 := fun r hr => by
      have hge : 1 ≤ (|r| - (ξ - b)) / b := by rw [one_le_div hb]; linarith
      constructor
      · exact monoStep_of_one_le hge
      · rw [(hasDerivAt_symStep hb (by linarith) r).deriv]
        have hr0 : r ≠ 0 := by intro h0; rw [h0, abs_zero] at hr; linarith
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr0)]
        have hdm0 : deriv monoStep ((|r| - (ξ - b)) / b) = 0 := by
          have h1 := monoStep_of_one_le hge
          have hright : HasDerivWithinAt monoStep 0 (Ici 1) ((|r| - (ξ - b)) / b) := by
            have heq : EqOn monoStep (fun _ => (0 : ℝ)) (Ici 1) := fun x hx => monoStep_of_one_le hx
            exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr heq h1
          have hda := (contDiff_monoStep.differentiable (by simp) ((|r| - (ξ - b)) / b)).hasDerivAt
          have hu := uniqueDiffOn_Ici (1 : ℝ) _ hge
          exact ((hda.hasDerivWithinAt (s := Ici 1)).derivWithin hu).symm.trans (hright.derivWithin hu)
        simp [hdm0]
    rcases hout with h1 | h2
    · have h1' : ξ ≤ |(lv.chartInv D.F t z).1 / lv.Bstar D.F t| := by
        rw [abs_div, abs_of_pos hBpos, le_div_iff₀ hBpos]; exact h1
      obtain ⟨hs0, hds0⟩ := hsym0 _ h1'
      simp [hs0, hds0]
    · obtain ⟨hs0, hds0⟩ := hsym0 _ h2
      simp [hs0, hds0]
  -- Pointwise bound on `cell`:
  let indξ : ℝ × ℝ → ℝ := (lv.OmegaPhys D.F t ξ).indicator g
  have hOmξ_meas : MeasurableSet (lv.OmegaPhys D.F t ξ) := measurableSet_OmegaPhys lv D.F t ξ
  have hOmξ_sub_2D : lv.OmegaPhys D.F t ξ ⊆ lv.OmegaPhys D.F t (2 * lv.D) := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 (mul_le_mul_of_nonneg_right hξ_le hBpos.le), lt_of_lt_of_le hz.2 hξ_le⟩
  have hOmξ_sub_cell : lv.OmegaPhys D.F t ξ ⊆ cell := fun z hz =>
    hOmegaDs_cell t ht (by
      have h2D_Ds : 2 * lv.D ≤ Ds := by
        rw [hDs_eq]; unfold Level.Dstar
        have hD2 := hs.D_ge_two
        have h2 : lv.D ^ 2 ≤ lv.D ^ 100 := by
          have hle : (2 : ℕ) ≤ 100 := by decide
          generalize (100 : ℕ) = N at hle ⊢
          exact pow_le_pow_right₀ (by linarith) hle
        nlinarith
      exact ⟨lt_of_lt_of_le hz.1 (mul_le_mul_of_nonneg_right (hξ_le.trans h2D_Ds) hBpos.le),
             lt_of_lt_of_le hz.2 (hξ_le.trans h2D_Ds)⟩)
  let Kα := C1 / (lv.delta D.F t * b)
  have hKα_nn : 0 ≤ Kα := by positivity
  have hpt : ∀ z ∈ cell,
      (dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)) * g z ≤
        (1 * indξ z) + (Kα * ‖velOf P_in z‖ * indξ z) + (1 * indξ z) + (Kα * ‖velOf q_tot z‖ * indξ z) := by
    intro z hz
    have hmat1 : dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z) ≤
        fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z - mulP (D.M t) z) := by
      have := hmat_α z
      rw [map_sub]; linarith
    have hg0 : 0 ≤ g z := (hg_rng z hz).1
    by_cases hmem : z ∈ lv.OmegaPhys D.F t ξ
    · have hind : indξ z = g z := Set.indicator_of_mem hmem g
      rw [hind]
      have hz2D : z ∈ lv.OmegaPhys D.F t (2 * lv.D) := hOmξ_sub_2D hmem
      have hfd_le : fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z - mulP (D.M t) z) ≤
          Kα * (‖velOf P_far z - mulP (D.M t) z‖ + ‖velOf P_in z‖ + ‖velOf P_ann z‖ + ‖velOf q_tot z‖) := by
        have h1 := le_abs_self (fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z - mulP (D.M t) z))
        have h2 := (fderiv ℝ (rectCutoff lv D.F ξ b t) z).le_opNorm (D.u t z - mulP (D.M t) z)
        rw [Real.norm_eq_abs] at h2
        have h3 : ‖D.u t z - mulP (D.M t) z‖ ≤
            ‖velOf P_far z - mulP (D.M t) z‖ + ‖velOf P_in z‖ + ‖velOf P_ann z‖ + ‖velOf q_tot z‖ := by
          rw [hu_split z]
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        exact h1.trans (h2.trans (mul_le_mul (hα_g z) h3 (norm_nonneg _) hKα_nn))
      have ht1 : Kα * ‖velOf P_far z - mulP (D.M t) z‖ ≤ 1 := by
        have htay := h.taylor t ht z (h2D_taylor t ht z hz2D)
        rw [← hDs_eq] at htay
        have h1 : Kα * ‖velOf P_far z - mulP (D.M t) z‖ ≤ Kα * (lv.delta D.F t / Ds ^ 2) :=
          mul_le_mul_of_nonneg_left htay hKα_nn
        have h2 : Kα * (lv.delta D.F t / Ds ^ 2) = C1 / (b * Ds ^ 2) := by
          dsimp only [Kα]; field_simp [hδ.ne']
        linarith
      have ht3 : Kα * ‖velOf P_ann z‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hPann_bd z hz2D) hKα_nn).trans hc3
      have htot : dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z) ≤
          1 + Kα * ‖velOf P_in z‖ + 1 + Kα * ‖velOf q_tot z‖ := by
        nlinarith [hmat1, hfd_le, ht1, ht3]
      nlinarith
    · have hind : indξ z = 0 := Set.indicator_of_notMem hmem g
      rw [hind]
      rw [hfderiv_zero_out z hmem] at hmat1 ⊢
      have hz1 : (0 : (ℝ × ℝ) →L[ℝ] ℝ) (D.u t z - mulP (D.M t) z) = 0 := rfl
      have hz2 : (0 : (ℝ × ℝ) →L[ℝ] ℝ) (D.u t z) = 0 := rfl
      rw [hz1, hz2, add_zero] at hmat1
      simp only [hz2, add_zero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hmat1 hg0
  -- Integrate each of the 4 terms over `cell`!
  have hu_cont : ContinuousOn (D.u t) cell := by
    obtain ⟨u', hu'_sm, hu'_vel⟩ := exists_velocity (h.sol.contDiff_slice ht) (h.sol.periodic t ht)
    have heq : D.u t = u' := (velOf_eq (h.sol.vel t ht)).symm.trans (velOf_eq hu'_vel)
    rw [heq]; exact hu'_sm.continuous.continuousOn
  have hL_cont : ContinuousOn (fun z => dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)) cell :=
    hdtα_cont.add ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
      ((hα_c1.continuous_fderiv one_ne_zero).continuousOn.prodMk hu_cont))
  have hPin_v_cont : Continuous (velOf P_in) := by
    obtain ⟨v, hv_sm, hv_spec⟩ := exists_velocity hPin_sm hPin_per
    rw [velOf_eq hv_spec]; exact hv_sm.continuous
  have hqtot_v_cont : Continuous (velOf q_tot) := by
    obtain ⟨v, hv_sm, hv_spec⟩ := exists_velocity hqtot_sm hqtot_per
    rw [velOf_eq hv_spec]; exact hv_sm.continuous
  have hind_rng : ∀ z ∈ cell, 0 ≤ indξ z ∧ indξ z ≤ 1 := fun z hz => by
    dsimp only [indξ]
    by_cases hmem : z ∈ lv.OmegaPhys D.F t ξ
    · rw [Set.indicator_of_mem hmem]; exact hg_rng z hz
    · rw [Set.indicator_of_notMem hmem]; exact ⟨le_rfl, zero_le_one⟩
  have hind_meas : Measurable indξ := hg_meas.indicator hOmξ_meas
  have hind_int : IntegrableOn indξ cell := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      hind_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hind_rng z hz).1]; exact (hind_rng z hz).2
  have hind_eq_X : ∫ z in cell, indξ z ≤ X := by
    rw [setIntegral_indicator hOmξ_meas, Set.inter_eq_right.mpr hOmξ_sub_cell]
    exact hg_int
  have hI_lhs : IntegrableOn (fun z => (dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)) * g z) cell := by
    obtain ⟨ML, hML⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hL_cont
    refine (integrableOn_const (C := max ML 0) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      ((hL_cont.aestronglyMeasurable Repr.measurableSet_cell).mul hg_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_rng z hz).1]
    have h1 : |dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)| ≤ max ML 0 := by
      have := hML z hz; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
    calc |dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)| * g z
        ≤ max ML 0 * 1 := mul_le_mul h1 (hg_rng z hz).2 (hg_rng z hz).1 (le_max_right _ _)
      _ = max ML 0 := mul_one _
  have hI_t2 : IntegrableOn (fun z => Kα * ‖velOf P_in z‖ * indξ z) cell := by
    obtain ⟨M2, hM2⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn (hPin_v_cont.norm.continuousOn)
    refine (integrableOn_const (C := Kα * max M2 0) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      ((continuous_const.mul hPin_v_cont.norm).aestronglyMeasurable.mul hind_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hKα_nn (norm_nonneg _)) (hind_rng z hz).1)]
    have h1 : ‖velOf P_in z‖ ≤ max M2 0 := by
      have := hM2 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    calc Kα * ‖velOf P_in z‖ * indξ z
        ≤ (Kα * max M2 0) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKα_nn) (hind_rng z hz).2 (hind_rng z hz).1
            (mul_nonneg hKα_nn (le_max_right _ _))
      _ = Kα * max M2 0 := mul_one _
  have hI_t4 : IntegrableOn (fun z => Kα * ‖velOf q_tot z‖ * indξ z) cell := by
    obtain ⟨M4, hM4⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn (hqtot_v_cont.norm.continuousOn)
    refine (integrableOn_const (C := Kα * max M4 0) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
      ((continuous_const.mul hqtot_v_cont.norm).aestronglyMeasurable.mul hind_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hKα_nn (norm_nonneg _)) (hind_rng z hz).1)]
    have h1 : ‖velOf q_tot z‖ ≤ max M4 0 := by
      have := hM4 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    calc Kα * ‖velOf q_tot z‖ * indξ z
        ≤ (Kα * max M4 0) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKα_nn) (hind_rng z hz).2 (hind_rng z hz).1
            (mul_nonneg hKα_nn (le_max_right _ _))
      _ = Kα * max M4 0 := mul_one _
  have hI_1 : IntegrableOn (fun z => 1 * indξ z) cell := hind_int.const_mul 1
  have hI_12 : IntegrableOn (fun z => 1 * indξ z + Kα * ‖velOf P_in z‖ * indξ z) cell := hI_1.add hI_t2
  have hI_123 : IntegrableOn (fun z => (1 * indξ z + Kα * ‖velOf P_in z‖ * indξ z) + 1 * indξ z) cell :=
    hI_12.add hI_1
  have hmono : ∫ z in cell, (dtα z + fderiv ℝ (rectCutoff lv D.F ξ b t) z (D.u t z)) * g z ≤
      ∫ z in cell, (((1 * indξ z + Kα * ‖velOf P_in z‖ * indξ z) + 1 * indξ z) + Kα * ‖velOf q_tot z‖ * indξ z) :=
    setIntegral_mono_on hI_lhs (hI_123.add hI_t4)
      Repr.measurableSet_cell hpt
  rw [integral_add hI_123 hI_t4, integral_add hI_12 hI_1, integral_add hI_1 hI_t2] at hmono
  have hvol_cell : volume.real cell ≤ 40 := by
    rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
      ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
    have := pi_lt_d2; nlinarith only [this, pi_pos]
  -- Bound Term 2 (`P_in` via Cauchy-Schwarz):
  have hT2 : ∫ z in cell, Kα * ‖velOf P_in z‖ * indξ z ≤ exp (-M) := by
    have hrew : (fun z => Kα * ‖velOf P_in z‖ * indξ z) =
        fun z => Kα * (|‖velOf P_in z‖| * |indξ z|) := by
      funext z; by_cases hmem : z ∈ lv.OmegaPhys D.F t ξ
      · rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by
          by_cases hc : z ∈ cell
          · exact (hind_rng z hc).1
          · exact absurd (hOmξ_sub_cell hmem) hc)]
        ring
      · simp [indξ, Set.indicator_of_notMem hmem]
    rw [hrew, integral_const_mul]
    have hcs := cauchy_schwarz_set Repr.measurableSet_cell
      ((hPin_v_cont.norm.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell)
      (by
        refine (integrableOn_const (C := (1 : ℝ)) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
          (hind_meas.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hind_rng z hz).1, (hind_rng z hz).2])
      (by
        obtain ⟨M2, hM2⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hPin_v_cont.norm.continuousOn
        refine (integrableOn_const (C := max M2 0) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
          (hPin_v_cont.norm.abs.aestronglyMeasurable.mul hind_meas.abs.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (hind_rng z hz).1]
        have h1 : ‖velOf P_in z‖ ≤ max M2 0 := by
          have := hM2 z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
          exact this.trans (le_max_left _ _)
        calc ‖velOf P_in z‖ * indξ z
            ≤ max M2 0 * 1 := mul_le_mul h1 (hind_rng z hz).2 (hind_rng z hz).1 (le_max_right _ _)
          _ = max M2 0 := mul_one _)
    have hind2_le : ∫ z in cell, (indξ z) ^ 2 ≤ 40 := by
      calc ∫ z in cell, (indξ z) ^ 2
          ≤ ∫ _ in cell, (1 : ℝ) :=
            setIntegral_mono_on
              (by
                refine (integrableOn_const (C := (1 : ℝ)) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
                  (hind_meas.pow_const 2).aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                nlinarith only [(hind_rng z hz).1, (hind_rng z hz).2])
              (integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne))
              Repr.measurableSet_cell fun z hz => by nlinarith only [(hind_rng z hz).1, (hind_rng z hz).2]
        _ = volume.real cell := by simp
        _ ≤ 40 := hvol_cell
    have hprod_le : √(∫ z in cell, ‖velOf P_in z‖ ^ 2) * √(∫ z in cell, (indξ z) ^ 2) ≤
        √(max Cp 0 * exp (-M ^ 2)) * √40 :=
      mul_le_mul (Real.sqrt_le_sqrt hPin_L2) (Real.sqrt_le_sqrt hind2_le) (sqrt_nonneg _) (sqrt_nonneg _)
    calc Kα * ∫ z in cell, |‖velOf P_in z‖| * |indξ z|
        ≤ Kα * (√(max Cp 0 * exp (-M ^ 2)) * √40) := mul_le_mul_of_nonneg_left (hcs.trans hprod_le) hKα_nn
      _ = Kα * √40 * √(max Cp 0 * exp (-M ^ 2)) := by ring
      _ ≤ exp (-M) := hc2
  -- Bound Term 4 (`q_tot` via `hCZ` with `p = M^2 ≥ 4 ≥ 3`):
  have hT4 : ∫ z in cell, Kα * ‖velOf q_tot z‖ * indξ z ≤ 2 * X + 2 * exp (-M) := by
    have hp3 : 3 ≤ M ^ 2 := by nlinarith only [hM_ge2]
    have hp2 : 2 ≤ M ^ 2 := by linarith only [hp3]
    have hp_pos : 0 < M ^ 2 := by linarith only [hp3]
    have hrew : (fun z => Kα * ‖velOf q_tot z‖ * indξ z) =
        fun z => Kα * (|‖velOf q_tot z‖| * indξ z) := funext fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]; ring
    rw [hrew, integral_const_mul]
    have hhol := holder_cell_bound_unit (f := fun z => ‖velOf q_tot z‖) (g := indξ) hp2
      hqtot_v_cont.norm.continuousOn hind_meas hind_rng
    have hCZ_q := hCZ (M ^ 2) hp3 q_tot (velOf q_tot) hqtot_sm hqtot_per (velOf_spec hqtot_sm hqtot_per)
    have ha_nn : 0 ≤ lv.amp D.F := by
      have h1 := (h.rangetail t ht (0, 0)).1; have h2 := (h.rangetail t ht (0, 0)).2
      have hep : 0 < exp (-cε * lv.L) := exp_pos _
      nlinarith only [h1, h2, hep]
    have hqtot_pt : ∀ z ∈ cell, |q_tot z| ≤ 2 * lv.amp D.F := fun z _ => by
      have hq_r := h.rangeq t ht z
      have htl_r := h.rangetail t ht z
      have heps : exp (-cε * lv.L) ≤ 1 := exp_le_one_iff.mpr (by
        have hL0 : 0 < lv.L := zero_lt_one.trans hs.L_gt_one
        nlinarith only [hL0, hcε])
      rw [abs_of_nonneg (add_nonneg (mul_nonneg ha_nn hq_r.1) htl_r.1)]
      nlinarith only [ha_nn, hq_r.1, hq_r.2, htl_r.1, htl_r.2, heps]
    have hLp_q : (∫ z in cell, |‖velOf q_tot z‖| ^ (M ^ 2)) ^ (1 / M ^ 2) ≤
        40 * CCZ * M ^ 2 * (2 * lv.amp D.F) := by
      have hcongr : ∫ z in cell, |‖velOf q_tot z‖| ^ (M ^ 2) = ∫ z in cell, ‖velOf q_tot z‖ ^ (M ^ 2) :=
        setIntegral_congr_fun Repr.measurableSet_cell fun z _ => by rw [abs_of_nonneg (norm_nonneg _)]
      rw [hcongr]
      have hq_int_le : ∫ z in cell, |q_tot z| ^ (M ^ 2) ≤ 40 * (2 * lv.amp D.F) ^ (M ^ 2) := by
        calc ∫ z in cell, |q_tot z| ^ (M ^ 2)
            ≤ ∫ _ in cell, (2 * lv.amp D.F) ^ (M ^ 2) :=
              setIntegral_mono_on
                ((hqtot_sm.continuous.abs.continuousOn.rpow_const fun _ _ => Or.inr hp_pos.le).integrableOn_compact
                  Repr.isCompact_cell)
                (integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne))
                Repr.measurableSet_cell fun z hz => Real.rpow_le_rpow (abs_nonneg _) (hqtot_pt z hz) hp_pos.le
          _ = volume.real cell * (2 * lv.amp D.F) ^ (M ^ 2) := by simp
          _ ≤ 40 * (2 * lv.amp D.F) ^ (M ^ 2) := mul_le_mul_of_nonneg_right hvol_cell (by positivity)
      have htot_p : ∫ z in cell, ‖velOf q_tot z‖ ^ (M ^ 2) ≤
          40 * (CCZ * M ^ 2 * (2 * lv.amp D.F)) ^ (M ^ 2) := by
        calc ∫ z in cell, ‖velOf q_tot z‖ ^ (M ^ 2)
            ≤ (CCZ * M ^ 2) ^ (M ^ 2) * ∫ z in cell, |q_tot z| ^ (M ^ 2) := hCZ_q
          _ ≤ (CCZ * M ^ 2) ^ (M ^ 2) * (40 * (2 * lv.amp D.F) ^ (M ^ 2)) :=
              mul_le_mul_of_nonneg_left hq_int_le (by positivity)
          _ = 40 * ((CCZ * M ^ 2) ^ (M ^ 2) * (2 * lv.amp D.F) ^ (M ^ 2)) := by ring
          _ = 40 * (CCZ * M ^ 2 * (2 * lv.amp D.F)) ^ (M ^ 2) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
      have h40_le : (40 : ℝ) ^ (1 / M ^ 2) ≤ 40 := by
        calc (40 : ℝ) ^ (1 / M ^ 2) ≤ (40 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp_pos]; linarith only [hp3])
          _ = 40 := Real.rpow_one 40
      calc (∫ z in cell, ‖velOf q_tot z‖ ^ (M ^ 2)) ^ (1 / M ^ 2)
          ≤ (40 * (CCZ * M ^ 2 * (2 * lv.amp D.F)) ^ (M ^ 2)) ^ (1 / M ^ 2) :=
            Real.rpow_le_rpow (setIntegral_nonneg Repr.measurableSet_cell fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
              htot_p (by positivity)
        _ = (40 : ℝ) ^ (1 / M ^ 2) * ((CCZ * M ^ 2 * (2 * lv.amp D.F)) ^ (M ^ 2)) ^ (1 / M ^ 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (40 : ℝ) ^ (1 / M ^ 2) * (CCZ * M ^ 2 * (2 * lv.amp D.F)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ 40 * (CCZ * M ^ 2 * (2 * lv.amp D.F)) := mul_le_mul_of_nonneg_right h40_le (by positivity)
        _ = 40 * CCZ * M ^ 2 * (2 * lv.amp D.F) := by ring
    have hind_nn : 0 ≤ ∫ z in cell, indξ z :=
      setIntegral_nonneg Repr.measurableSet_cell fun z hz => (hind_rng z hz).1
    have hX_nn : 0 ≤ X := hind_nn.trans hind_eq_X
    have hpow_le : (∫ z in cell, indξ z) ^ (1 - 1 / M ^ 2) ≤ 2 * X + 2 * exp (-M) :=
      (Real.rpow_le_rpow hind_nn hind_eq_X (by
        have : 1 / M ^ 2 ≤ 1 := by rw [div_le_one hp_pos]; linarith only [hp3]
        linarith only [this])).trans (rpow_one_sub_inv_le hX_nn hM_ge2)
    have hprod : Kα * ((∫ z in cell, indξ z) ^ (1 - 1 / M ^ 2) *
        (∫ z in cell, |‖velOf q_tot z‖| ^ (M ^ 2)) ^ (1 / M ^ 2)) ≤
        (Kα * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F))) * (2 * X + 2 * exp (-M)) := by
      calc Kα * ((∫ z in cell, indξ z) ^ (1 - 1 / M ^ 2) *
              (∫ z in cell, |‖velOf q_tot z‖| ^ (M ^ 2)) ^ (1 / M ^ 2))
          ≤ Kα * ((2 * X + 2 * exp (-M)) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow_le hLp_q (Real.rpow_nonneg (setIntegral_nonneg Repr.measurableSet_cell
                fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity)) hKα_nn
        _ = (Kα * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F))) * (2 * X + 2 * exp (-M)) := by ring
    exact (mul_le_mul_of_nonneg_left hhol hKα_nn).trans (hprod.trans (by
      have hpos_r : 0 ≤ 2 * X + 2 * exp (-M) :=
        add_nonneg (mul_nonneg (by norm_num) hX_nn) (mul_nonneg (by norm_num) (exp_pos _).le)
      calc (Kα * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F))) * (2 * X + 2 * exp (-M))
          ≤ 1 * (2 * X + 2 * exp (-M)) := mul_le_mul_of_nonneg_right hc4 hpos_r
        _ = 2 * X + 2 * exp (-M) := one_mul _))
  -- Combine all 4 terms!
  have hT1 : ∫ z in cell, 1 * indξ z ≤ X := by simpa only [one_mul] using hind_eq_X
  linarith only [hmono, hT1, hT2, hT4]

end Local

end SQG
