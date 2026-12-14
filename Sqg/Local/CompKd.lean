/-
Lemma 4.3 (`l:comparison`, `sqg.tex` l.705–800), part 1: localized `Kd` `L²` / `L^p` bounds.
-/
import Sqg.Local.ComparisonAux

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 1. Localized `Kd` `L²` and `L^p` bounds -/

/-- `osqr ρ` is open. -/
lemma isOpen_osqr (ρ : ℝ) : IsOpen (osqr ρ) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

lemma hasCompactSupport_sq {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun p => f p ^ 2) :=
  hf.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)

/-- Integrability is preserved by precomposition with `chartInv` (a linear isomorphism). -/
lemma integrable_comp_chartInv (lv : Level) {F : ℝ → Mat2} {t : ℝ}
    (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g) : Integrable (fun z => g (lv.chartInv F t z)) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := mulPCLM (lv.delta F t • Frame.O F t)
  have hL : ∀ p, L p = lv.chart F t p := fun p => by
    rw [mulPCLM_apply]
    ext <;> simp [Level.chart, mulP] <;> ring
  have hdet : L.toLinearMap.det = lv.delta F t ^ 2 := by
    rw [det_mulPCLM]
    have hd := det_O h
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination lv.delta F t ^ 2 * hd
  have hinj : InjOn (lv.chart F t) univ := fun p _ q _ hpq => by
    have := congrArg (lv.chartInv F t) hpq
    rwa [chartInv_chart lv h hδ.ne', chartInv_chart lv h hδ.ne'] at this
  have hf' : ∀ p ∈ (univ : Set (ℝ × ℝ)), HasFDerivWithinAt (lv.chart F t) L univ p := fun p _ => by
    have heq : lv.chart F t = L := funext fun q => (hL q).symm
    rw [heq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have himg : lv.chart F t '' univ = univ :=
    eq_univ_of_forall fun z => ⟨lv.chartInv F t z, trivial, chart_chartInv lv h hδ.ne' z⟩
  rw [← integrableOn_univ, ← himg,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ hf' hinj]
  refine (integrableOn_univ.mpr (hg.const_mul (lv.delta F t ^ 2))).congr_fun
    (fun x _ => ?_) MeasurableSet.univ
  change lv.delta F t ^ 2 * g x = |L.toLinearMap.det| • g (lv.chartInv F t (lv.chart F t x))
  rw [hdet, abs_of_pos (pow_pos hδ 2), chartInv_chart lv h hδ.ne', smul_eq_mul]

/-- Localized `L²` bound for `Kd ϱ lv.d (q ∘ chart) - Kd ϱ lv.d W` on `Ω_{ξ_c}(t)` in terms of
`∫_{Ω_{ξ_p}(t)} (q - W)² dz`. -/
lemma Kd_q_sub_W_L2_bound {ϱ : GevreyBump} {C_L2 : ℝ} (hCL2 : 0 ≤ C_L2)
    (hKdL2 : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C_L2 * ∫ z, f z ^ 2)
    {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (hB1 : 1 ≤ lv.Bstar F t)
    {dd : ℝ} (hdd : 0 < dd)
    {ξ_c ξ_p : ℝ} (hξ_pos : 0 < ξ_c) (hsep : ξ_c + dd < ξ_p)
    {q W : ℝ × ℝ → ℝ}
    (hq_sm : ContDiff ℝ ∞ q)
    (hW_c1 : ContDiffOn ℝ 1 W (osqr (lv.Rb / 10)))
    (_hOm_in_osqr : lv.OmegaXY F ξ_p t ⊆ osqr (lv.Rb / 10))
    (hOm_cl_in_osqr : {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} ⊆ osqr (lv.Rb / 10)) :
    let qW_diff := fun z =>
      Kd ϱ dd (fun p' => q (lv.chart F t p')) (lv.chartInv F t z) - Kd ϱ dd W (lv.chartInv F t z)
    IntegrableOn (fun z => ‖qW_diff z‖ ^ 2) (lv.OmegaPhys F t ξ_c) ∧
    ∫ z in lv.OmegaPhys F t ξ_c, ‖qW_diff z‖ ^ 2 ≤
      C_L2 * ∫ z in lv.OmegaPhys F t ξ_p, (q z - W (lv.chartInv F t z)) ^ 2 := by
  intro qW_diff
  have hB : 0 < lv.Bstar F t := zero_lt_one.trans_le hB1
  set gap := ξ_p - (ξ_c + dd)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set b_loc := gap / 4
  have hb_loc : 0 < b_loc := by positivity
  have hξ_p_gt : b_loc < ξ_p := by dsimp only [b_loc, gap]; linarith
  let χ := xyCutoff (lv.Bstar F t) ξ_p b_loc
  obtain ⟨hχ_sm, hχ_supp, hχ_rng, hχ_one, hχ_zero⟩ := xyCutoff_props hB hb_loc hξ_p_gt
  let g1 : ℝ × ℝ → ℝ := fun p => χ p * q (lv.chart F t p)
  let g2 : ℝ × ℝ → ℝ := fun p => χ p * W p
  let g : ℝ × ℝ → ℝ := fun p => g1 p - g2 p
  have hchart_sm : ContDiff ℝ ∞ (lv.chart F t) :=
    (mulPCLM (Frame.O F t)).contDiff.const_smul (lv.delta F t)
  have hg1_c1 : ContDiff ℝ 1 g1 := (hχ_sm.mul (hq_sm.comp hchart_sm)).of_le (by simp)
  have hg1_supp : HasCompactSupport g1 := hχ_supp.mul_right
  -- `g2 = χ * W` is `ContDiff ℝ 1` on ALL of `ℝ²` because `χ = 0` outside `closure(Ω_{ξ_p}) ⊆ osqr (Rb/10)`:
  have hg2_c1 : ContDiff ℝ 1 g2 := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ osqr (lv.Rb / 10)
    · exact (hχ_sm.of_le (by simp)).contDiffAt.mul (hW_c1.contDiffAt ((isOpen_osqr _).mem_nhds hp))
    · -- Since `p ∉ osqr (Rb/10)`, `p` is outside the compact rectangle `{|X| ≤ ξ_p B_*, |Y| ≤ ξ_p}`!
      have hK_cl : IsClosed {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} :=
        (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
          (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
      have hp_not : p ∉ {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} :=
        fun hmem => hp (hOm_cl_in_osqr hmem)
      have hev0 : g2 =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hK_cl.isOpen_compl.mem_nhds hp_not] with q hq
        have hout : ξ_p * lv.Bstar F t ≤ |q.1| ∨ ξ_p ≤ |q.2| := by
          by_contra hcon; push Not at hcon
          exact hq ⟨hcon.1.le, hcon.2.le⟩
        dsimp only [g2]
        rw [show χ q = 0 from hχ_zero q hout, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hg2_supp : HasCompactSupport g2 := hχ_supp.mul_right
  have hg_c1 : ContDiff ℝ 1 g := hg1_c1.sub hg2_c1
  have hg_supp : HasCompactSupport g := hg1_supp.sub hg2_supp
  -- For `p ∈ Ω_{ξ_c}(t)`, `q ∘ chart` agrees with `g1` and `W` agrees with `g2` on `p + sqr (dd + gap / 2)`:
  have hagree : ∀ p ∈ lv.OmegaXY F ξ_c t,
      qW_diff (lv.chart F t p) = Kd ϱ dd g p := by
    intro p hp
    dsimp only [qW_diff]
    rw [chartInv_chart lv hpos hδ.ne' p]
    have hmem_one : ∀ p', |p'.1 - p.1| < dd + gap / 4 → |p'.2 - p.2| < dd + gap / 4 → χ p' = 1 := by
      intro p' h1 h2
      have hx : |p'.1| ≤ (ξ_p - b_loc) * lv.Bstar F t := by
        have ht : |p'.1| ≤ |p.1| + |p'.1 - p.1| := by
          have := abs_add_le p.1 (p'.1 - p.1); simpa using this
        have hdd_B : dd + gap / 4 ≤ (dd + gap / 4) * lv.Bstar F t := by nlinarith
        have hξ_eq : ξ_c + (dd + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
        nlinarith [hp.1]
      have hy : |p'.2| ≤ ξ_p - b_loc := by
        have ht : |p'.2| ≤ |p.2| + |p'.2 - p.2| := by
          have := abs_add_le p.2 (p'.2 - p.2); simpa using this
        have hξ_eq : ξ_c + (dd + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
        linarith [hp.2]
      exact hχ_one p' hx hy
    exact Kd_sub_local hdd (by positivity : 0 < gap / 4) hg1_c1 hg1_supp hg2_c1 hg2_supp
      (fun p' h1 h2 => by dsimp only [g1]; rw [hmem_one p' h1 h2, one_mul])
      (fun p' h1 h2 => by dsimp only [g2]; rw [hmem_one p' h1 h2, one_mul])
  obtain ⟨hKd_int, hKd_le⟩ := hKdL2 dd hdd g hg_c1 hg_supp
  -- Change variables between `Ω_{ξ_c}` (physical) and `OmegaXY` via `integral_OmegaPhys_eq`:
  have hInt_XY : IntegrableOn (fun p => ‖qW_diff (lv.chart F t p)‖ ^ 2) (lv.OmegaXY F ξ_c t) := by
    refine (hKd_int.integrableOn).congr_fun (fun p hp => ?_) (measurableSet_OmegaXY lv F ξ_c t)
    rw [hagree p hp]
  have hInt_phys : IntegrableOn (fun z => ‖qW_diff z‖ ^ 2) (lv.OmegaPhys F t ξ_c) := by
    -- Pull back via `chart`: `lv.OmegaPhys F t ξ_c = lv.chart F t '' lv.OmegaXY F ξ_c t`
    have himg : lv.chart F t '' lv.OmegaXY F ξ_c t = lv.OmegaPhys F t ξ_c := by
      ext z; simp only [mem_image, Level.OmegaPhys, mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩; rwa [chartInv_chart lv hpos hδ.ne']
      · intro hz; exact ⟨lv.chartInv F t z, hz, chart_chartInv lv hpos hδ.ne' z⟩
    rw [← himg]
    -- Use `Measure.integrableOn_image_of_linearEquiv` or simply `hKd_int.comp_linearMap`:
    have hcomp : Integrable (fun z => ‖Kd ϱ dd g (lv.chartInv F t z)‖ ^ 2) volume :=
      integrable_comp_chartInv lv hpos hδ hKd_int
    rw [himg]
    refine hcomp.integrableOn.congr_fun (fun z hz => ?_) (measurableSet_OmegaPhys lv F t ξ_c)
    have hp : lv.chartInv F t z ∈ lv.OmegaXY F ξ_c t := hz
    have h1 := hagree (lv.chartInv F t z) hp
    rw [chart_chartInv lv hpos hδ.ne' z] at h1
    rw [h1]
  refine ⟨hInt_phys, ?_⟩
  rw [integral_OmegaPhys_eq lv hpos hδ ξ_c, integral_OmegaPhys_eq lv hpos hδ ξ_p, mul_left_comm C_L2]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : ∫ p in lv.OmegaXY F ξ_c t, ‖qW_diff (lv.chart F t p)‖ ^ 2 ≤ ∫ p, ‖Kd ϱ dd g p‖ ^ 2 := by
    rw [setIntegral_congr_fun (measurableSet_OmegaXY lv F ξ_c t) fun p hp => by rw [hagree p hp]]
    exact setIntegral_le_integral hKd_int (ae_of_all _ fun _ => sq_nonneg _)
  have h2 : ∫ p, g p ^ 2 ≤ ∫ p in lv.OmegaXY F ξ_p t, (q (lv.chart F t p) - W p) ^ 2 := by
    have hg_sq_int : Integrable (fun p => g p ^ 2) volume :=
      (hg_c1.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hg_supp)
    have hOm_meas := measurableSet_OmegaXY lv F ξ_p t
    have hzero_out : ∀ p, p ∉ lv.OmegaXY F ξ_p t → g p ^ 2 = 0 := fun p hout => by
      have h1 : ξ_p * lv.Bstar F t ≤ |p.1| ∨ ξ_p ≤ |p.2| := by
        by_contra hcon; push Not at hcon; exact hout hcon
      dsimp only [g, g1, g2]
      rw [show χ p = 0 from hχ_zero p h1, zero_mul, zero_mul, sub_zero, zero_pow two_ne_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hR_int : IntegrableOn (fun p => (q (lv.chart F t p) - W p) ^ 2) (lv.OmegaXY F ξ_p t) := by
      have hcl_comp : IsCompact {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} := by
        have heq : {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} =
            Icc (-(ξ_p * lv.Bstar F t)) (ξ_p * lv.Bstar F t) ×ˢ Icc (-ξ_p) ξ_p := by
          ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
        rw [heq]; exact isCompact_Icc.prod isCompact_Icc
      have hcont : ContinuousOn (fun p => (q (lv.chart F t p) - W p) ^ 2)
          {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} :=
        (((hq_sm.continuous.comp hchart_sm.continuous).continuousOn.sub
          (hW_c1.continuousOn.mono hOm_cl_in_osqr)).pow 2)
      exact (hcont.integrableOn_compact hcl_comp).mono_set fun p hp => ⟨hp.1.le, hp.2.le⟩
    refine setIntegral_mono_on hg_sq_int.integrableOn hR_int hOm_meas fun p _ => ?_
    have heq : g p = χ p * (q (lv.chart F t p) - W p) := by dsimp only [g, g1, g2]; ring
    rw [heq, mul_pow]
    have hχ2 : χ p ^ 2 ≤ 1 := by nlinarith [(hχ_rng p).1, (hχ_rng p).2]
    nlinarith [sq_nonneg (q (lv.chart F t p) - W p)]
  have hcongr_rhs : ∫ p in lv.OmegaXY F ξ_p t, (q (lv.chart F t p) - W (lv.chartInv F t (lv.chart F t p))) ^ 2 =
      ∫ p in lv.OmegaXY F ξ_p t, (q (lv.chart F t p) - W p) ^ 2 :=
    setIntegral_congr_fun (measurableSet_OmegaXY lv F ξ_p t) fun p _ => by
      rw [chartInv_chart lv hpos hδ.ne']
  rw [hcongr_rhs]
  exact h1.trans (hKd_le.trans (mul_le_mul_of_nonneg_left h2 hCL2))

/-- Localized `L²` bound for `Kd ϱ (γ / 4) (tail ∘ chart)` on `Ω_{ξ_c}(t) ∩ {|Y| ≥ 4 γ}` in terms of
`∫_{Ω_{ξ_p}(t) ∩ {|Y| ≥ y_prev}} v_eff dz`. -/
lemma Kd_tail_hi_L2_bound {ϱ : GevreyBump} {C_L2 : ℝ} (hCL2 : 0 ≤ C_L2)
    (hKdL2 : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C_L2 * ∫ z, f z ^ 2)
    {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (hB1 : 1 ≤ lv.Bstar F t)
    {γ y_prev M_tl : ℝ} (hγ : 0 < γ) (hy_lt : y_prev ≤ 2 * γ) (_hMtl_nn : 0 ≤ M_tl)
    {ξ_c ξ_p : ℝ} (hξ_pos : 0 < ξ_c) (hsep : ξ_c + γ / 4 < ξ_p)
    {tl : ℝ × ℝ → ℝ} (htl_sm : ContDiff ℝ ∞ tl)
    (htl_rng : ∀ z, 0 ≤ tl z ∧ tl z ≤ M_tl) :
    let S_c := lv.OmegaPhys F t ξ_c ∩ {z | 4 * γ ≤ |(lv.chartInv F t z).2|}
    let S_p := lv.OmegaPhys F t ξ_p ∩ {z | y_prev ≤ |(lv.chartInv F t z).2|}
    IntegrableOn (fun z => ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ 2) S_c ∧
    ∫ z in S_c, ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ 2 ≤
      C_L2 * M_tl * ∫ z in S_p, tl z := by
  intro S_c S_p
  have hB : 0 < lv.Bstar F t := zero_lt_one.trans_le hB1
  set gap := ξ_p - (ξ_c + γ / 4)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set b_loc := gap / 4
  have hb_loc : 0 < b_loc := by positivity
  have hξ_p_gt : b_loc < ξ_p := by dsimp only [b_loc, gap]; linarith
  let χ := xyCutoff (lv.Bstar F t) ξ_p b_loc
  obtain ⟨hχ_sm, hχ_supp, hχ_rng, hχ_one, hχ_zero⟩ := xyCutoff_props hB hb_loc hξ_p_gt
  let ψ : ℝ × ℝ → ℝ := fun p => 1 - symStep (3 * γ) (γ / 2) p.2
  have hψ_sm : ContDiff ℝ ∞ ψ :=
    contDiff_const.sub ((contDiff_symStep (by positivity) (by linarith)).comp contDiff_snd)
  have hψ_rng : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := fun p => by
    have h := monoStep_range ((|p.2| - (3 * γ - γ / 2)) / (γ / 2))
    dsimp only [ψ, symStep]; exact ⟨by linarith, by linarith⟩
  have hψ_one : ∀ p : ℝ × ℝ, 3 * γ ≤ |p.2| → ψ p = 1 := fun p hp => by
    dsimp only [ψ, symStep]
    rw [monoStep_of_one_le (by rw [one_le_div (by positivity)]; linarith), sub_zero]
  have hψ_zero : ∀ p : ℝ × ℝ, |p.2| ≤ 5 * γ / 2 → ψ p = 0 := fun p hp => by
    dsimp only [ψ, symStep]
    rw [monoStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_self]
  have hchart_sm : ContDiff ℝ ∞ (lv.chart F t) :=
    (mulPCLM (Frame.O F t)).contDiff.const_smul (lv.delta F t)
  let h_hi : ℝ × ℝ → ℝ := fun p => χ p * ψ p * tl (lv.chart F t p)
  have hh_c1 : ContDiff ℝ 1 h_hi := ((hχ_sm.mul hψ_sm).mul (htl_sm.comp hchart_sm)).of_le (by simp)
  have hh_supp : HasCompactSupport h_hi := (hχ_supp.mul_right).mul_right
  set ε_loc := min (gap / 4) (γ / 4)
  have hε_pos : 0 < ε_loc := lt_min (by positivity) (by positivity)
  have hagree : ∀ p ∈ lv.OmegaXY F ξ_c t, 4 * γ ≤ |p.2| →
      Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) p = Kd ϱ (γ / 4) h_hi p := by
    intro p hp hY4
    refine Kd_eq_of_eq_on (by positivity) hε_pos fun p' h1 h2 => ?_
    have h1' : |p'.1 - p.1| < γ / 4 + gap / 4 := h1.trans_le (add_le_add le_rfl (min_le_left _ _))
    have h2' : |p'.2 - p.2| < γ / 4 + gap / 4 := h2.trans_le (add_le_add le_rfl (min_le_left _ _))
    have h2γ : |p'.2 - p.2| < γ / 2 := by
      have := h2.trans_le (add_le_add le_rfl (min_le_right _ _)); linarith
    have hx : |p'.1| ≤ (ξ_p - b_loc) * lv.Bstar F t := by
      have ht : |p'.1| ≤ |p.1| + |p'.1 - p.1| := by
        have := abs_add_le p.1 (p'.1 - p.1); simpa using this
      have hdd_B : γ / 4 + gap / 4 ≤ (γ / 4 + gap / 4) * lv.Bstar F t := by nlinarith
      have hξ_eq : ξ_c + (γ / 4 + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
      nlinarith [hp.1]
    have hy : |p'.2| ≤ ξ_p - b_loc := by
      have ht : |p'.2| ≤ |p.2| + |p'.2 - p.2| := by
        have := abs_add_le p.2 (p'.2 - p.2); simpa using this
      have hξ_eq : ξ_c + (γ / 4 + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
      linarith [hp.2]
    have hY_ge3 : 3 * γ ≤ |p'.2| := by
      have := abs_sub_abs_le_abs_sub p.2 p'.2
      rw [abs_sub_comm] at this; linarith
    dsimp only [h_hi]
    rw [show χ p' = 1 from hχ_one p' hx hy, show ψ p' = 1 from hψ_one p' hY_ge3, one_mul, one_mul]
  obtain ⟨hKd_int, hKd_le⟩ := hKdL2 (γ / 4) (by positivity) h_hi hh_c1 hh_supp
  -- Pull back `hKd_int` along `chartInvCLM`:
  have hcomp : Integrable (fun z => ‖Kd ϱ (γ / 4) h_hi (lv.chartInv F t z)‖ ^ 2) volume :=
    integrable_comp_chartInv lv hpos hδ hKd_int
  have hSc_meas : MeasurableSet S_c :=
    (measurableSet_OmegaPhys lv F t ξ_c).inter
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv F t).continuous.measurable)))
  have hSp_meas : MeasurableSet S_p :=
    (measurableSet_OmegaPhys lv F t ξ_p).inter
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv F t).continuous.measurable)))
  have hInt_Sc : IntegrableOn (fun z => ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ 2) S_c := by
    refine hcomp.integrableOn.congr_fun (fun z hz => ?_) hSc_meas
    rw [hagree (lv.chartInv F t z) hz.1 hz.2]
  refine ⟨hInt_Sc, ?_⟩
  -- Change variables to `(X, Y)` on both sides using `integral_image_chart`:
  let XY_c := lv.OmegaXY F ξ_c t ∩ {p | 4 * γ ≤ |p.2|}
  let XY_p := lv.OmegaXY F ξ_p t ∩ {p | y_prev ≤ |p.2|}
  have hXYc_meas : MeasurableSet XY_c :=
    (measurableSet_OmegaXY lv F ξ_c t).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hXYp_meas : MeasurableSet XY_p :=
    (measurableSet_OmegaXY lv F ξ_p t).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have himg_c : lv.chart F t '' XY_c = S_c := by
    ext z; simp only [mem_image, XY_c, S_c, mem_inter_iff, Level.OmegaPhys, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; rw [chartInv_chart lv hpos hδ.ne']; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨lv.chartInv F t z, ⟨h1, h2⟩, chart_chartInv lv hpos hδ.ne' z⟩
  have himg_p : lv.chart F t '' XY_p = S_p := by
    ext z; simp only [mem_image, XY_p, S_p, mem_inter_iff, Level.OmegaPhys, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; rw [chartInv_chart lv hpos hδ.ne']; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨lv.chartInv F t z, ⟨h1, h2⟩, chart_chartInv lv hpos hδ.ne' z⟩
  rw [← himg_c, ← himg_p,
    integral_image_chart lv hpos hδ hXYc_meas, integral_image_chart lv hpos hδ hXYp_meas]
  simp only [smul_eq_mul]
  have hrearr : C_L2 * M_tl * (lv.delta F t ^ 2 * ∫ p in XY_p, tl (lv.chart F t p)) =
      lv.delta F t ^ 2 * (C_L2 * (M_tl * ∫ p in XY_p, tl (lv.chart F t p))) := by ring
  rw [hrearr]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h1 : ∫ p in XY_c, ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t (lv.chart F t p))‖ ^ 2 ≤
      ∫ p, ‖Kd ϱ (γ / 4) h_hi p‖ ^ 2 := by
    rw [setIntegral_congr_fun hXYc_meas fun p hp => by
      rw [chartInv_chart lv hpos hδ.ne', hagree p hp.1 hp.2]]
    exact setIntegral_le_integral hKd_int (ae_of_all _ fun _ => sq_nonneg _)
  have h2 : ∫ p, h_hi p ^ 2 ≤ M_tl * ∫ p in XY_p, tl (lv.chart F t p) := by
    have hh_sq_int : Integrable (fun p => h_hi p ^ 2) volume :=
      (hh_c1.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hh_supp)
    have hzero_out : ∀ p, p ∉ XY_p → h_hi p ^ 2 = 0 := fun p hout => by
      by_cases h1 : p ∈ lv.OmegaXY F ξ_p t
      · have h2 : |p.2| < y_prev := not_le.mp (fun hge => hout ⟨h1, hge⟩)
        have h3 : |p.2| ≤ 5 * γ / 2 := by linarith
        dsimp only [h_hi]; rw [show ψ p = 0 from hψ_zero p h3, mul_zero, zero_mul, zero_pow two_ne_zero]
      · have h1' : ξ_p * lv.Bstar F t ≤ |p.1| ∨ ξ_p ≤ |p.2| := by
          by_contra hcon; push Not at hcon; exact h1 hcon
        dsimp only [h_hi]; rw [show χ p = 0 from hχ_zero p h1', zero_mul, zero_mul, zero_pow two_ne_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out, ← integral_const_mul]
    have hR_int : IntegrableOn (fun p => M_tl * tl (lv.chart F t p)) XY_p := by
      have hcl_comp : IsCompact {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} := by
        have heq : {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar F t ∧ |p.2| ≤ ξ_p} =
            Icc (-(ξ_p * lv.Bstar F t)) (ξ_p * lv.Bstar F t) ×ˢ Icc (-ξ_p) ξ_p :=
          Set.ext fun ⟨x, y⟩ => by simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
        rw [heq]; exact isCompact_Icc.prod isCompact_Icc
      exact (((continuous_const.mul (htl_sm.continuous.comp hchart_sm.continuous)).continuousOn).integrableOn_compact
        hcl_comp).mono_set fun p hp => ⟨hp.1.1.le, hp.1.2.le⟩
    refine setIntegral_mono_on hh_sq_int.integrableOn hR_int hXYp_meas fun p _ => ?_
    have htl_r := htl_rng (lv.chart F t p)
    have hprod1 : 0 ≤ χ p * ψ p ∧ χ p * ψ p ≤ 1 := by
      have a := hχ_rng p; have b := hψ_rng p; exact ⟨by nlinarith, by nlinarith⟩
    have hle1 : h_hi p ≤ tl (lv.chart F t p) := by
      dsimp only [h_hi]; nlinarith
    have hnn : 0 ≤ h_hi p := by dsimp only [h_hi]; exact mul_nonneg hprod1.1 htl_r.1
    nlinarith
  exact h1.trans (hKd_le.trans (mul_le_mul_of_nonneg_left h2 hCL2))

/-- Localized `L^p` bound (`p ≥ 2`) for `Kd ϱ (γ / 4) (tail ∘ chart)` on `Ω_{ξ_c}(t)` via
`CZ_Kd_Lp_bound ϱ`. -/
lemma Kd_tail_Lp_bound {ϱ : GevreyBump} {C_Lp : ℝ} (hCLp : 0 ≤ C_Lp)
    (hKdLp : ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p → ∀ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (C_Lp * p) ^ p * ∫ z, |f z| ^ p)
    {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hpos : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (hδ : 0 < lv.delta F t) (hB1 : 1 ≤ lv.Bstar F t)
    {γ M_tl p : ℝ} (hγ : 0 < γ) (hMtl_nn : 0 ≤ M_tl) (hp : 2 ≤ p)
    {ξ_c ξ_p : ℝ} (hξ_pos : 0 < ξ_c) (hsep : ξ_c + γ / 4 < ξ_p)
    (hOm_cell : lv.OmegaPhys F t ξ_p ⊆ cell)
    {tl : ℝ × ℝ → ℝ} (htl_sm : ContDiff ℝ ∞ tl)
    (htl_rng : ∀ z, 0 ≤ tl z ∧ tl z ≤ M_tl) :
    IntegrableOn (fun z => ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ p)
      (lv.OmegaPhys F t ξ_c) ∧
    (∫ z in lv.OmegaPhys F t ξ_c,
      ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ p) ^ (1 / p) ≤
      40 * C_Lp * p * M_tl := by
  have hp_pos : 0 < p := by linarith
  have hB : 0 < lv.Bstar F t := zero_lt_one.trans_le hB1
  set gap := ξ_p - (ξ_c + γ / 4)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set b_loc := gap / 4
  have hb_loc : 0 < b_loc := by positivity
  have hξ_p_gt : b_loc < ξ_p := by dsimp only [b_loc, gap]; linarith
  let χ := xyCutoff (lv.Bstar F t) ξ_p b_loc
  obtain ⟨hχ_sm, hχ_supp, hχ_rng, hχ_one, hχ_zero⟩ := xyCutoff_props hB hb_loc hξ_p_gt
  have hchart_sm : ContDiff ℝ ∞ (lv.chart F t) :=
    (mulPCLM (Frame.O F t)).contDiff.const_smul (lv.delta F t)
  let h_all : ℝ × ℝ → ℝ := fun q => χ q * tl (lv.chart F t q)
  have hh_c1 : ContDiff ℝ 1 h_all := (hχ_sm.mul (htl_sm.comp hchart_sm)).of_le (by simp)
  have hh_supp : HasCompactSupport h_all := hχ_supp.mul_right
  have hagree : ∀ q ∈ lv.OmegaXY F ξ_c t,
      Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) q = Kd ϱ (γ / 4) h_all q := by
    intro q hq
    refine Kd_eq_of_eq_on (by positivity) (by positivity : 0 < gap / 4) fun p' h1 h2 => ?_
    have hx : |p'.1| ≤ (ξ_p - b_loc) * lv.Bstar F t := by
      have ht : |p'.1| ≤ |q.1| + |p'.1 - q.1| := by
        have := abs_add_le q.1 (p'.1 - q.1); simpa using this
      have hdd_B : γ / 4 + gap / 4 ≤ (γ / 4 + gap / 4) * lv.Bstar F t := by nlinarith
      have hξ_eq : ξ_c + (γ / 4 + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
      nlinarith [hq.1]
    have hy : |p'.2| ≤ ξ_p - b_loc := by
      have ht : |p'.2| ≤ |q.2| + |p'.2 - q.2| := by
        have := abs_add_le q.2 (p'.2 - q.2); simpa using this
      have hξ_eq : ξ_c + (γ / 4 + gap / 4) ≤ ξ_p - b_loc := by dsimp only [b_loc, gap]; linarith
      linarith [hq.2]
    dsimp only [h_all]; rw [show χ p' = 1 from hχ_one p' hx hy, one_mul]
  obtain ⟨hKd_int, hKd_le⟩ := hKdLp (γ / 4) (by positivity) p hp h_all hh_c1 hh_supp
  have hcomp : Integrable (fun z => ‖Kd ϱ (γ / 4) h_all (lv.chartInv F t z)‖ ^ p) volume :=
    integrable_comp_chartInv lv hpos hδ hKd_int
  have hInt_c : IntegrableOn
      (fun z => ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ p)
      (lv.OmegaPhys F t ξ_c) := by
    refine hcomp.integrableOn.congr_fun (fun z hz => ?_) (measurableSet_OmegaPhys lv F t ξ_c)
    rw [hagree (lv.chartInv F t z) hz]
  refine ⟨hInt_c, ?_⟩
  have hvol_p : lv.delta F t ^ 2 * volume.real (lv.OmegaXY F ξ_p t) ≤ 40 := by
    have hcov := integral_OmegaPhys_eq lv hpos hδ ξ_p (fun _ => (1 : ℝ))
    simp only [setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [← hcov]
    have hvol_cell : volume.real cell ≤ 40 := by
      rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
        ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
      have := pi_lt_d2; nlinarith only [this, pi_pos]
    exact (measureReal_mono hOm_cell Repr.isCompact_cell.measure_lt_top.ne).trans hvol_cell
  have hIp_bound : ∫ z in lv.OmegaPhys F t ξ_c,
      ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ p ≤
      40 * (C_Lp * p * M_tl) ^ p := by
    rw [integral_OmegaPhys_eq lv hpos hδ ξ_c]
    have h1 : ∫ q in lv.OmegaXY F ξ_c t,
        ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t (lv.chart F t q))‖ ^ p ≤
        ∫ q, ‖Kd ϱ (γ / 4) h_all q‖ ^ p := by
      rw [setIntegral_congr_fun (measurableSet_OmegaXY lv F ξ_c t) fun q hq => by
        rw [chartInv_chart lv hpos hδ.ne', hagree q hq]]
      exact setIntegral_le_integral hKd_int (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : ∫ q, |h_all q| ^ p ≤ volume.real (lv.OmegaXY F ξ_p t) * M_tl ^ p := by
      have hh_p_int : Integrable (fun q => |h_all q| ^ p) volume :=
        ((hh_c1.continuous.abs.rpow_const fun _ => Or.inr hp_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hh_supp fun q hq => by
            by_contra hnot
            have h0 : h_all q = 0 := Function.notMem_support.mp (fun hs => hnot (subset_tsupport _ hs))
            exact hq (by simp [h0, Real.zero_rpow hp_pos.ne'])))
      have hzero_out : ∀ q, q ∉ lv.OmegaXY F ξ_p t → |h_all q| ^ p = 0 := fun q hout => by
        have h1' : ξ_p * lv.Bstar F t ≤ |q.1| ∨ ξ_p ≤ |q.2| := by
          by_contra hcon; push Not at hcon; exact hout hcon
        dsimp only [h_all]; rw [show χ q = 0 from hχ_zero q h1', zero_mul, abs_zero, Real.zero_rpow hp_pos.ne']
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      have hOm_fin : volume (lv.OmegaXY F ξ_p t) < ⊤ := by
        have hsub : lv.OmegaXY F ξ_p t ⊆ Icc (-(ξ_p * lv.Bstar F t)) (ξ_p * lv.Bstar F t) ×ˢ Icc (-ξ_p) ξ_p :=
          fun q hq => ⟨abs_le.mp hq.1.le, abs_le.mp hq.2.le⟩
        exact lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      calc ∫ q in lv.OmegaXY F ξ_p t, |h_all q| ^ p
          ≤ ∫ _ in lv.OmegaXY F ξ_p t, M_tl ^ p :=
            setIntegral_mono_on hh_p_int.integrableOn (integrableOn_const (hs := hOm_fin.ne))
              (measurableSet_OmegaXY lv F ξ_p t) fun q _ => by
                have htl_r := htl_rng (lv.chart F t q)
                have habs : |h_all q| ≤ M_tl := by
                  dsimp only [h_all]
                  rw [abs_of_nonneg (mul_nonneg (hχ_rng q).1 htl_r.1)]
                  nlinarith [(hχ_rng q).1, (hχ_rng q).2]
                exact Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
        _ = volume.real (lv.OmegaXY F ξ_p t) * M_tl ^ p := by simp
    calc lv.delta F t ^ 2 * ∫ q in lv.OmegaXY F ξ_c t,
            ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t (lv.chart F t q))‖ ^ p
        ≤ lv.delta F t ^ 2 * ((C_Lp * p) ^ p * (volume.real (lv.OmegaXY F ξ_p t) * M_tl ^ p)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hKd_le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))))
            (sq_nonneg _)
      _ = (lv.delta F t ^ 2 * volume.real (lv.OmegaXY F ξ_p t)) * ((C_Lp * p) ^ p * M_tl ^ p) := by ring
      _ ≤ 40 * ((C_Lp * p) ^ p * M_tl ^ p) :=
          mul_le_mul_of_nonneg_right hvol_p (by positivity)
      _ = 40 * (C_Lp * p * M_tl) ^ p := by
          rw [← Real.mul_rpow (by positivity) hMtl_nn]
  have h40_le : (40 : ℝ) ^ (1 / p) ≤ 40 := by
    calc (40 : ℝ) ^ (1 / p) ≤ (40 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp_pos]; linarith)
      _ = 40 := Real.rpow_one 40
  calc (∫ z in lv.OmegaPhys F t ξ_c,
          ‖Kd ϱ (γ / 4) (fun p' => tl (lv.chart F t p')) (lv.chartInv F t z)‖ ^ p) ^ (1 / p)
      ≤ (40 * (C_Lp * p * M_tl) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_OmegaPhys lv F t ξ_c)
          fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hIp_bound (by positivity)
    _ = (40 : ℝ) ^ (1 / p) * ((C_Lp * p * M_tl) ^ p) ^ (1 / p) := Real.mul_rpow (by norm_num) (by positivity)
    _ = (40 : ℝ) ^ (1 / p) * (C_Lp * p * M_tl) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ 40 * (C_Lp * p * M_tl) := mul_le_mul_of_nonneg_right h40_le (by positivity)
    _ = 40 * C_Lp * p * M_tl := by ring


end Local

end SQG
