/-
Lemma 4.3 (`l:comparison`, `sqg.tex` l.705–800), part 3: the one-step mass inequality.
-/
import Sqg.Local.CompEnergy

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 3. One-step mass inequality `one_step_m_tilde` -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
set_option linter.constructorNameAsVariable false in
/-- One-step mass inequality (`(e:miteration)`):
for `1 ≤ i ≤ n`, `m_tilde_i(t) ≤ Q ^ 200 * ∫_0^t (m_prev(s) + n * √(E_prev(s) * m_prev(s))) ds + exp (-M / 2)`. -/
lemma one_step_m_tilde {ϱ : GevreyBump} {W : WaveConsts} {K : OldConsts} {τ cε Cp : ℝ}
    (hcε : 0 < cε)
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ W.gamma cε Cp lv D)
    (hs : BasicScales K lv) (hOM : OldMassBound lv D)
    {m_ord : ℕ} {Ci Bi : ℕ → ℝ} {lamf : ℝ} {hi : StripInput} {o : StripOutput}
    (hF_eq_hi : hi.F = D.F)
    (ho : o.Good ϱ W τ m_ord Ci Bi lamf lv hi)
    (hV0 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V0 t p = lv.V0sharp ϱ D.M D.F t (D.Pf t) (lv.amp D.F) (D.q t) p)
    (hV1 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V1 t p = lv.V1sharp ϱ D.F t W.gamma (D.tail t) p)
    -- Drift function `f` and its continuous nonnegative approximation `fc`:
    {f fc : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 lv.T)
    (hf_drift : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ lv.OmegaXY hi.F (3 * lv.D) t, |p.2| ≤ 3 * W.gamma →
      |(stripVelocity ϱ lv hi o t p).2| ≤ f t)
    (hfc_cont : Continuous fc) (hfc_nn : ∀ t, 0 ≤ fc t)
    {η : ℝ} (hη_L1 : (∫ s in (0 : ℝ)..lv.T, |f s - fc s|) ≤ η)
    -- External / classical constants & bounds:
    {C1 Ck CCZ C_L2 C_KdLp K1_mono : ℝ}
    (hC1 : 0 < C1) (hCk : 1 ≤ Ck) (hCCZ : 1 ≤ CCZ) (hCL2 : 0 ≤ C_L2) (hCKdLp : 0 ≤ C_KdLp)
    (hK1m : 0 < K1_mono) (hdm_bd : ∀ s, |deriv monoStep s| ≤ K1_mono)
    (hgrad_α : ∀ {ξ b t : ℝ}, 0 < b → b < ξ → 0 < D.F t 0 0 ^ 2 + D.F t 1 0 ^ 2 →
      0 < lv.delta D.F t → 1 ≤ lv.Bstar D.F t →
      ∀ z, ‖fderiv ℝ (rectCutoff lv D.F ξ b t) z‖ ≤ C1 / (lv.delta D.F t * b))
    (hvk : ∀ z ∈ cell, z ≠ 0 → ‖velKernel z‖ ≤ Ck / ‖z‖ ^ 2)
    (hCZ : ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (CCZ * p) ^ p * ∫ z in cell, |f z| ^ p)
    (hKdL2 : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C_L2 * ∫ z, f z ^ 2)
    (hKdLp : ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p → ∀ f : ℝ × ℝ → ℝ,
      ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (C_KdLp * p) ^ p * ∫ z, |f z| ^ p)
    -- Abstracted large scales & geometry:
    {M Ds dd Rb : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    (hdd_eq : dd = lv.d) (hRb_eq : Rb = lv.Rb) (hM_ge2 : 2 ≤ M)
    (h2D_in : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D), elen z ≤ lv.delta D.F t * Ds / 8)
    (hrin_le : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds / 2 ≤ 1 / 2)
    (hOmegaDs_cell : ∀ t ∈ Icc 0 lv.T, lv.OmegaPhys D.F t Ds ⊆ cell)
    (h2D_taylor : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D), elen z ≤ lv.D ^ 150 * lv.delta D.F t)
    (h2D_osqr : ∀ t ∈ Icc 0 lv.T, {p : ℝ × ℝ | |p.1| ≤ 2 * lv.D * lv.Bstar D.F t ∧ |p.2| ≤ 2 * lv.D} ⊆ osqr (lv.Rb / 10))
    (hRb_lt_2Rb : Rb / 10 ≤ 2 * Rb)
    (h2D_bdy_zero : ∀ t ∈ Icc 0 lv.T, ∀ z, (|z.1| = π ∨ |z.2| = π) → z ∉ lv.OmegaPhys D.F t (2 * lv.D))
    -- Current/previous rectangle & moving heights:
    {ξ_c ξ_p b : ℝ} (hb : 0 < b) (h2b : 2 * b ≤ ξ_c) (hξ_c_le : ξ_c ≤ 2 * lv.D) (hξ_p_le : ξ_p ≤ 2 * lv.D)
    (hsep_d : ξ_c + dd < ξ_p) (hsep_γ : ξ_c + W.gamma / 4 < ξ_p)
    {y_c y_prev : ℝ → ℝ} {by_ : ℝ} (hby : 0 < by_)
    (hy_lo : ∀ t ∈ Icc 0 lv.T, 2 * by_ ≤ y_c t)
    (hy_hi : ∀ t ∈ Icc 0 lv.T, y_c t ≤ 2 * W.gamma)
    (hy_step : ∀ t ∈ Icc 0 lv.T, y_prev t ≤ y_c t - by_)
    (hy_init : W.gamma < y_c 0 - by_)
    (hy_cont : ContinuousOn y_c (Icc 0 lv.T))
    (hy_deriv : ∀ t ∈ Ioo 0 lv.T, HasDerivAt y_c (fc t) t)
    {E_prev m_prev : ℝ → ℝ}
    (hE_prev_cont : ContinuousOn E_prev (Icc 0 lv.T))
    (hm_prev_cont : ContinuousOn m_prev (Icc 0 lv.T))
    (hE_prev_ge : ∀ t ∈ Icc 0 lv.T,
      ∫ z in lv.OmegaPhys D.F t ξ_p, (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 ≤ E_prev t)
    (hm_prev_ge : ∀ t ∈ Icc 0 lv.T,
      ∫ z in lv.OmegaPhys D.F t ξ_p ∩ {z | y_prev t ≤ |(lv.chartInv D.F t z).2|},
        D.tail t z / (lv.amp D.F * exp (-cε * lv.L)) ≤ m_prev t)
    (hamp_pos : 0 < lv.amp D.F)
    -- Numerical smallness bounds:
    {n_real : ℝ} (hn_pos : 0 < n_real)
    (hc1 : C1 / (b * Ds ^ 2) ≤ 1)
    (hc2 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * √40 * √(max Cp 0 * exp (-M ^ 2)) ≤ exp (-M))
    (hc3 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) ≤ 1)
    (hc4 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F)) ≤ 1)
    (hc_drift : 40 * (K1_mono / by_) * η ≤ exp (-M))
    (hc_Pin_m : ∀ t ∈ Icc 0 lv.T,
      (K1_mono / by_) * (2 / lv.delta D.F t) * √40 *
        (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))) ≤ exp (-M))
    (hc_KdLp_m : (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5 * exp (-cε * lv.L)) ≤ 1)
    (hc_coeff_m1 : 6 ≤ lv.Q ^ 200)
    (hc_coeff_m2 : (K1_mono / by_) * lv.Q ^ 5 * √C_L2 ≤ lv.Q ^ 200 * n_real)
    (hc_add_m : (6 * lv.T + 1) * exp (-M) ≤ exp (-M / 2))
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    ∫ z in cell, rectCutoff lv D.F ξ_c b t z * vertCutoff lv D.F y_c by_ t z *
        (D.tail t z / (lv.amp D.F * exp (-cε * lv.L))) ≤
      lv.Q ^ 200 * (∫ s in (0 : ℝ)..t, (m_prev s + n_real * √(E_prev s * m_prev s))) + exp (-M / 2) := by
  set eps := exp (-cε * lv.L)
  have heps_pos : 0 < eps := exp_pos _
  have hae_pos : 0 < lv.amp D.F * eps := mul_pos hamp_pos heps_pos
  have hQ1 : 1 ≤ lv.Q := by linarith [hs.Q_ge_two]
  have hB1 : ∀ s ∈ Icc 0 lv.T, 1 ≤ lv.Bstar D.F s := fun s hs' =>
    (delta_bounds_of_scales h.old hs hs').2.2.2.1
  have hBpos : ∀ s ∈ Icc 0 lv.T, 0 < lv.Bstar D.F s := fun s hs' =>
    zero_lt_one.trans_le (hB1 s hs')
  -- Smooth divergence-free velocity `D.u`:
  obtain ⟨u', hu'_sm, hu'_vel⟩ := exists_velocity_family h.sol.smooth h.sol.periodic
  have hu_eq : ∀ s ∈ Icc 0 lv.T, D.u s = u' s := fun s hs' =>
    (velOf_eq (h.sol.vel s hs')).symm.trans (velOf_eq (hu'_vel s hs'))
  have hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => D.u p.1 p.2) (Icc 0 lv.T ×ˢ univ) :=
    hu'_sm.congr fun p hp => hu_eq p.1 hp.1 ▸ rfl
  have hu_div : ∀ s ∈ Icc 0 lv.T, ∀ z,
      (fderiv ℝ (D.u s) z (1, 0)).1 + (fderiv ℝ (D.u s) z (0, 1)).2 = 0 := fun s hs' z => by
    have hsp : ContDiff ℝ 1 (D.u s) := contDiffOn_univ.mp
      ((hu_sm.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
    exact (h.sol.vel s hs').div_free hsp z
  -- `rectCutoff` and `vertCutoff` calculus:
  obtain ⟨hα_cont, dtα, hdtα_cont, hdtα_deriv, hα_mat⟩ :=
    rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hb h2b
  have hα_fderiv_cont := rectCutoff_fderiv_continuousOn (ξ := ξ_c) h.old hs.w_pos hQ1 (by
    have hQ10 : (0 : ℝ) < 1 + lv.Q ^ 10 := by positivity
    linarith only [hs.Hp_lt_Q10, hQ10]) hb (by linarith)
  obtain ⟨hβ_cont, hβ_fderiv_cont, dtβ, hdtβ_cont, hdtβ_deriv, hβ_mat⟩ :=
    vertCutoff_calculus h.old hs.w_pos hby hy_lo hfc_cont.continuousOn hy_cont hy_deriv
  -- Test `D.tail` against `φ := α * β` on `[0, t]` via `transport_test_integral`!
  let φ : ℝ → ℝ × ℝ → ℝ := fun s z => rectCutoff lv D.F ξ_c b s z * vertCutoff lv D.F y_c by_ s z
  let φt : ℝ → ℝ × ℝ → ℝ := fun s z =>
    dtα s z * vertCutoff lv D.F y_c by_ s z + rectCutoff lv D.F ξ_c b s z * dtβ s z
  have hsub_T : Icc 0 t ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht.2
  have hφ_sp : ∀ s ∈ Icc 0 t, ContDiff ℝ 1 (φ s) := fun s hs' =>
    (((rectCutoff_contDiff_space lv hb (by linarith) (hBpos s (hsub_T hs')).le).mul
      (vertCutoff_contDiff_space lv D.F y_c hby (by linarith [hy_lo s (hsub_T hs')]))).of_le (by simp))
  have hφ_fd : ∀ s ∈ Icc 0 lv.T, ∀ z,
      fderiv ℝ (φ s) z =
        vertCutoff lv D.F y_c by_ s z • fderiv ℝ (rectCutoff lv D.F ξ_c b s) z +
        rectCutoff lv D.F ξ_c b s z • fderiv ℝ (vertCutoff lv D.F y_c by_ s) z := fun s hs' z => by
    have h1 := ((rectCutoff_contDiff_space (ξ := ξ_c) lv hb (by linarith only [hb, h2b]) (hBpos s hs').le).differentiable (by simp) z).hasFDerivAt
    have h2 := ((vertCutoff_contDiff_space lv D.F y_c (t := s) hby (by linarith [hy_lo s hs'])).differentiable (by simp) z).hasFDerivAt
    have hφeq : φ s = rectCutoff lv D.F ξ_c b s * vertCutoff lv D.F y_c by_ s := rfl
    rw [hφeq, (h1.mul h2).fderiv, add_comm]
  have hφ_fd_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (φ p.1) p.2) (Icc 0 t ×ˢ cell) := by
    refine ContinuousOn.congr (f := fun p : ℝ × (ℝ × ℝ) =>
        vertCutoff lv D.F y_c by_ p.1 p.2 • fderiv ℝ (rectCutoff lv D.F ξ_c b p.1) p.2 +
        rectCutoff lv D.F ξ_c b p.1 p.2 • fderiv ℝ (vertCutoff lv D.F y_c by_ p.1) p.2) ?_ ?_
    · exact (((hβ_cont.smul hα_fderiv_cont).add (hα_cont.smul hβ_fderiv_cont)).mono
        (prod_mono hsub_T (subset_univ _)))
    · intro p hp; exact hφ_fd p.1 (hsub_T hp.1) p.2
  have hbdy : ∀ s ∈ Ioo 0 t, ∀ z, (|z.1| = π ∨ |z.2| = π) → φ s z = 0 := fun s hs_oo z hz => by
    have hsT := hsub_T (Ioo_subset_Icc_self hs_oo)
    have hnot : z ∉ lv.OmegaPhys D.F s ξ_c := fun hmem =>
      h2D_bdy_zero s hsT z hz ⟨hmem.1.trans_le (mul_le_mul_of_nonneg_right hξ_c_le (hBpos s hsT).le),
        hmem.2.trans_le hξ_c_le⟩
    simp [φ, rectCutoff_eq_zero lv hb (hBpos s hsT) hnot]
  have htrans := transport_test_integral hu_sm hu_div h.ttail
    ⟨le_rfl, hs.T_pos.le⟩ ht ht.1
    ((hα_cont.mul hβ_cont).mono (prod_mono hsub_T (subset_univ _)))
    (((hdtα_cont.mul hβ_cont).add (hα_cont.mul hdtβ_cont)).mono (prod_mono hsub_T (subset_univ _)))
    hφ_sp hφ_fd_cont
    (fun s hs_oo z _ => (hdtα_deriv s ⟨hs_oo.1, hs_oo.2.trans_le ht.2⟩ z).mul
      (hdtβ_deriv s ⟨hs_oo.1, hs_oo.2.trans_le ht.2⟩ z))
    (fun s hs_oo y _ => by
      rw [hbdy s hs_oo (π, y) (Or.inl (abs_of_pos pi_pos)),
        hbdy s hs_oo (-π, y) (Or.inl (by rw [abs_neg, abs_of_pos pi_pos]))]; simp)
    (fun s hs_oo x _ => by
      rw [hbdy s hs_oo (x, π) (Or.inr (abs_of_pos pi_pos)),
        hbdy s hs_oo (x, -π) (Or.inr (by rw [abs_neg, abs_of_pos pi_pos]))]; simp)
  -- Initial value at `t = 0` is `0` identically!
  have hinit0 : ∫ z in cell, D.tail 0 z * φ 0 z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    by_cases hY : |(lv.chartInv D.F 0 z).2| ≤ y_c 0 - by_
    · simp [φ, vertCutoff_eq_zero_of_le lv D.F y_c hby hY]
    · push Not at hY
      have hY_eq : (lv.chartInv D.F 0 z).2 = lv.w⁻¹ * z.2 := by
        rw [chartInv_zero_eq lv h.old.flow z]; simp
      rw [hY_eq, abs_mul, abs_of_pos (inv_pos.mpr hs.w_pos)] at hY
      have hz2 : W.gamma * lv.w ≤ |z.2| := by
        have h1 : W.gamma < lv.w⁻¹ * |z.2| := hy_init.trans hY
        have h2 := mul_lt_mul_of_pos_right h1 hs.w_pos
        rw [inv_mul_eq_div, div_mul_cancel₀ _ hs.w_pos.ne'] at h2
        exact h2.le
      rw [h.inittail z (abs_le.mpr hz.1) (abs_le.mpr hz.2) hz2, zero_mul]
  rw [hinit0, sub_zero] at htrans
  -- Divide by `lv.amp D.F * eps`:
  have hrew_lhs : ∫ z in cell, rectCutoff lv D.F ξ_c b t z * vertCutoff lv D.F y_c by_ t z *
        (D.tail t z / (lv.amp D.F * eps)) =
      (∫ z in cell, D.tail t z * φ t z) / (lv.amp D.F * eps) := by
    rw [← integral_div]
    exact setIntegral_congr_fun Repr.measurableSet_cell fun z _ => by dsimp only [φ]; ring
  rw [hrew_lhs, htrans, ← intervalIntegral.integral_div]
  -- Bound the spatial integral for each `s ∈ Ioo 0 t`:
  obtain ⟨t0, te, _, _, _, _, _, _, hW_pieces, _⟩ := ho.pieces
  have hW_c1_slice : ∀ s ∈ Icc 0 lv.T, ContDiffOn ℝ 1 (o.W s) (osqr (lv.Rb / 10)) := by
    intro s hs'
    by_cases h1 : s ≤ t0
    · exact (hW_pieces (Icc 0 t0) (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun p hp => ⟨⟨hs'.1, h1⟩, hp⟩
    · by_cases h2 : s ≤ te
      · exact (hW_pieces (Icc t0 te) (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun p hp => ⟨⟨le_of_not_ge h1, h2⟩, hp⟩
      · exact (hW_pieces (Icc te lv.T) (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun p hp => ⟨⟨le_of_not_ge h2, hs'.2⟩, hp⟩
  have hsp_bound : ∀ s ∈ Ioo 0 t,
      (∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z))) / (lv.amp D.F * eps) ≤
        lv.Q ^ 200 * (m_prev s + n_real * √(E_prev s * m_prev s)) +
          40 * (K1_mono / by_) * |f s - fc s| + 6 * exp (-M) := by
    intro s hs_oo
    have hsT : s ∈ Icc 0 lv.T := hsub_T (Ioo_subset_Icc_self hs_oo)
    have hpos := lv_pos h.old hsT
    have hδ := lv_delta_pos h.old hs.w_pos hsT
    have hB1s := hB1 s hsT
    have hBps := hBpos s hsT
    let v_eff : ℝ × ℝ → ℝ := fun z => D.tail s z / (lv.amp D.F * eps)
    have hveff_meas : Measurable v_eff := ((h.ttail.contDiff_slice hsT).continuous.measurable).div_const _
    have hveff_rng : ∀ z, 0 ≤ v_eff z ∧ v_eff z ≤ 1 := fun z => by
      have hr := h.rangetail s hsT z
      exact ⟨div_nonneg hr.1 hae_pos.le, (div_le_one hae_pos).mpr hr.2⟩
    -- Split `(φt + fderiv φ u) * v_eff` into `α`-piece and `β`-piece:
    have hrew_s : (∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z))) / (lv.amp D.F * eps) =
        (∫ z in cell, (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) *
          (vertCutoff lv D.F y_c by_ s z * v_eff z)) +
        ∫ z in lv.OmegaPhys D.F s ξ_c,
          rectCutoff lv D.F ξ_c b s z * v_eff z *
            (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z)) := by
      have hu_cont : ContinuousOn (D.u s) cell :=
        hu_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩
      have hI1 : IntegrableOn (fun z => (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) *
          (vertCutoff lv D.F y_c by_ s z * v_eff z)) cell := by
        have hc : ContinuousOn (fun z => (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) *
            (vertCutoff lv D.F y_c by_ s z * v_eff z)) cell :=
          ((hdtα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).add
            ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
              ((hα_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).prodMk hu_cont))).mul
          ((hβ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).mul
            (((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn))
        exact hc.integrableOn_compact Repr.isCompact_cell
      have hI2 : IntegrableOn (fun z => rectCutoff lv D.F ξ_c b s z * v_eff z *
          (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z))) cell := by
        have hc : ContinuousOn (fun z => rectCutoff lv D.F ξ_c b s z * v_eff z *
            (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z))) cell :=
          ((hα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).mul
            (((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn)).mul
          ((hdtβ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).add
            ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
              ((hβ_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).prodMk hu_cont)))
        exact hc.integrableOn_compact Repr.isCompact_cell
      have hOm_c_sub_cell : lv.OmegaPhys D.F s ξ_c ⊆ cell := fun z hz =>
        hOmegaDs_cell s hsT (by
          have h2D_Ds : 2 * lv.D ≤ Ds := by
            rw [hDs_eq]; unfold Level.Dstar
            have hD1 : 1 ≤ lv.D := by linarith [hs.D_ge_two]
            have h2 : lv.D ^ 2 ≤ lv.D ^ 100 := by
              have hle : (2 : ℕ) ≤ 100 := by decide
              generalize (100 : ℕ) = N at hle ⊢
              exact pow_le_pow_right₀ hD1 hle
            nlinarith [hs.D_ge_two]
          exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (hξ_c_le.trans h2D_Ds) hBps.le),
                 hz.2.trans_le (hξ_c_le.trans h2D_Ds)⟩)
      rw [← integral_div]
      have heq : ∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z)) / (lv.amp D.F * eps) =
          ∫ z in cell, ((dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) *
            (vertCutoff lv D.F y_c by_ s z * v_eff z) +
            rectCutoff lv D.F ξ_c b s z * v_eff z *
            (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z))) :=
        setIntegral_congr_fun Repr.measurableSet_cell fun z _ => by
          rw [hφ_fd s hsT z]; simp only [φt, v_eff, add_apply, smul_apply, smul_eq_mul]; ring
      rw [heq, integral_add hI1 hI2]
      congr 1
      conv_lhs => rw [← Set.union_sdiff_cancel hOm_c_sub_cell]
      rw [setIntegral_union disjoint_sdiff_self_right
        (Repr.measurableSet_cell.diff (measurableSet_OmegaPhys lv D.F s ξ_c))
        (hI2.mono_set hOm_c_sub_cell) (hI2.mono_set Set.sdiff_subset)]
      have h0_out : ∀ z ∈ cell \ lv.OmegaPhys D.F s ξ_c,
          rectCutoff lv D.F ξ_c b s z * v_eff z *
            (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z)) = 0 := fun z hz => by
        rw [rectCutoff_eq_zero lv hb hBps hz.2]; simp
      rw [setIntegral_eq_zero_of_forall_eq_zero h0_out, add_zero]
    rw [hrew_s]
    -- Piece A: `α`-cutoff term via `cutoff_alpha_material_bound` with `g := β * v_eff`:
    let gm : ℝ × ℝ → ℝ := fun z => vertCutoff lv D.F y_c by_ s z * v_eff z
    have hgm_meas : Measurable gm :=
      ((vertCutoff_contDiff_space lv D.F y_c hby (by linarith [hy_lo s hsT])).continuous.measurable).mul hveff_meas
    have hgm_rng : ∀ z ∈ cell, 0 ≤ gm z ∧ gm z ≤ 1 := fun z _ => by
      have a := vertCutoff_range lv D.F y_c by_ s z; have b' := hveff_rng z
      exact ⟨mul_nonneg a.1 b'.1, by nlinarith⟩
    have hOm_c_sub_p : lv.OmegaPhys D.F s ξ_c ⊆ lv.OmegaPhys D.F s ξ_p := fun z hz =>
      ⟨hz.1.trans (mul_lt_mul_of_pos_right (by linarith [W.gamma_pos]) hBps),
       hz.2.trans (by linarith [W.gamma_pos])⟩
    have hOm_p_sub_cell : lv.OmegaPhys D.F s ξ_p ⊆ cell := fun z hz =>
      hOmegaDs_cell s hsT (by
        have h2D_Ds : 2 * lv.D ≤ Ds := by
          rw [hDs_eq]; unfold Level.Dstar
          have hD1 : 1 ≤ lv.D := by linarith [hs.D_ge_two]
          have h2 : lv.D ^ 2 ≤ lv.D ^ 100 := by
            have hle : (2 : ℕ) ≤ 100 := by decide
            generalize (100 : ℕ) = N at hle ⊢
            exact pow_le_pow_right₀ hD1 hle
          nlinarith [hs.D_ge_two]
        exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (hξ_p_le.trans h2D_Ds) hBps.le),
               hz.2.trans_le (hξ_p_le.trans h2D_Ds)⟩)
    let S_p : Set (ℝ × ℝ) := lv.OmegaPhys D.F s ξ_p ∩ {z | y_prev s ≤ |(lv.chartInv D.F s z).2|}
    have hSp_meas : MeasurableSet S_p :=
      (measurableSet_OmegaPhys lv D.F s ξ_p).inter
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable)))
    have hgm_le_mprev : ∫ z in lv.OmegaPhys D.F s ξ_c, gm z ≤ m_prev s := by
      have hOm_c_meas := measurableSet_OmegaPhys lv D.F s ξ_c
      have hsub_Sp : ∀ z ∈ lv.OmegaPhys D.F s ξ_c, gm z ≤ S_p.indicator v_eff z := fun z hz => by
        by_cases hY : |(lv.chartInv D.F s z).2| ≤ y_c s - by_
        · dsimp only [gm]
          rw [vertCutoff_eq_zero_of_le lv D.F y_c hby hY, zero_mul]
          exact Set.indicator_nonneg (fun w _ => (hveff_rng w).1) z
        · push Not at hY
          have hz_Sp : z ∈ S_p := ⟨hOm_c_sub_p hz, (hy_step s hsT).trans hY.le⟩
          rw [Set.indicator_of_mem hz_Sp]
          dsimp only [gm]; nlinarith [(vertCutoff_range lv D.F y_c by_ s z).2, (hveff_rng z).1]
      have hI_gm : IntegrableOn gm (lv.OmegaPhys D.F s ξ_c) := by
        have hcell : IntegrableOn gm cell := by
          refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
            hgm_meas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (hgm_rng z hz).1]; exact (hgm_rng z hz).2
        exact hcell.mono_set (hOm_c_sub_p.trans hOm_p_sub_cell)
      have hI_ind : IntegrableOn (S_p.indicator v_eff) (lv.OmegaPhys D.F s ξ_c) :=
        (((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn.integrableOn_compact
          Repr.isCompact_cell |>.indicator hSp_meas).mono_set (hOm_c_sub_p.trans hOm_p_sub_cell)
      calc ∫ z in lv.OmegaPhys D.F s ξ_c, gm z
          ≤ ∫ z in lv.OmegaPhys D.F s ξ_c, S_p.indicator v_eff z :=
            setIntegral_mono_on hI_gm hI_ind hOm_c_meas hsub_Sp
        _ = ∫ z in lv.OmegaPhys D.F s ξ_c ∩ S_p, v_eff z := by
            rw [setIntegral_indicator hSp_meas, Set.inter_comm]
        _ ≤ ∫ z in S_p, v_eff z :=
            setIntegral_mono_set
              ((((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn.integrableOn_compact
                Repr.isCompact_cell).mono_set (Set.inter_subset_left.trans hOm_p_sub_cell))
              (ae_of_all _ fun z => (hveff_rng z).1)
              (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_right]; simp))
        _ ≤ m_prev s := hm_prev_ge s hsT
    have hPieceA := cutoff_alpha_material_bound hcε h hs hOM hC1 hCk hCCZ hgrad_α hvk hCZ
      hM_eq hDs_eq h2D_in hrin_le hOmegaDs_cell h2D_taylor hsT hb h2b hξ_c_le
      hc1 (hc2 s hsT) (hc3 s hsT) (hc4 s hsT) hM_ge2 (hα_mat s hsT)
      (hdtα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩)
      hgm_meas hgm_rng hgm_le_mprev
    -- Piece B: `β`-material-derivative term on `Ω_{ξ_c}(s)`:
    obtain ⟨hPin_sm, hPin_per, _, _, hPin_L2, hrem_bd, _⟩ :=
      Pin_and_Pann_bounds h hs hOM hCk hvk hM_eq hDs_eq h2D_in hrin_le hOmegaDs_cell hsT
    let P_in := PinSm ϱ lv D.F D.Pf s
    have hPin_v_cont : Continuous (velOf P_in) := by
      obtain ⟨v, hv_sm, hv_spec⟩ := exists_velocity hPin_sm hPin_per
      rw [velOf_eq hv_spec]; exact hv_sm.continuous
    have hOm_p_cl_osqr : {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar D.F s ∧ |p.2| ≤ ξ_p} ⊆ osqr (lv.Rb / 10) :=
      fun p hp => h2D_osqr s hsT ⟨hp.1.trans (mul_le_mul_of_nonneg_right hξ_p_le hBps.le), hp.2.trans hξ_p_le⟩
    have hOm_p_osqr : lv.OmegaXY D.F ξ_p s ⊆ osqr (lv.Rb / 10) :=
      fun p hp => hOm_p_cl_osqr ⟨hp.1.le, hp.2.le⟩
    have hdd_pos : 0 < dd := by
      rw [hdd_eq]; unfold Level.d; rw [← hM_eq]
      exact div_pos (by linarith only [hs.D_ge_two]) (mul_pos (by norm_num) (by linarith only [hM_ge2]))
    obtain ⟨hKd_qW_int, hKd_qW_le⟩ := Kd_q_sub_W_L2_bound (dd := dd) hCL2 hKdL2 hpos hδ hB1s hdd_pos
      (by linarith only [hb, h2b]) hsep_d (h.tq.contDiff_slice hsT) (hW_c1_slice s hsT) hOm_p_osqr hOm_p_cl_osqr
    rw [hdd_eq] at hKd_qW_int hKd_qW_le
    have hp2 : 2 ≤ M ^ 2 := by nlinarith only [hM_ge2]
    obtain ⟨hKd_tl_Lp_int, hKd_tl_Lp_le⟩ := Kd_tail_Lp_bound hCKdLp hKdLp hpos hδ hB1s
      W.gamma_pos (mul_nonneg hamp_pos.le heps_pos.le) hp2 (by linarith) hsep_γ hOm_p_sub_cell
      (h.ttail.contDiff_slice hsT) (h.rangetail s hsT)
    let qW_diff : ℝ × ℝ → ℝ × ℝ := fun z =>
      Kd ϱ lv.d (fun p' => D.q s (lv.chart D.F s p')) (lv.chartInv D.F s z) -
      Kd ϱ lv.d (o.W s) (lv.chartInv D.F s z)
    let tl_Kd : ℝ × ℝ → ℝ × ℝ := fun z =>
      Kd ϱ (W.gamma / 4) (fun p' => D.tail s (lv.chart D.F s p')) (lv.chartInv D.F s z)
    let S_tr : Set (ℝ × ℝ) := lv.OmegaPhys D.F s ξ_c ∩ {z | y_prev s ≤ |(lv.chartInv D.F s z).2|}
    have hStr_meas : MeasurableSet S_tr :=
      (measurableSet_OmegaPhys lv D.F s ξ_c).inter
        (measurableSet_le measurable_const
          (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable)))
    -- Pointwise bound on `α * v_eff * (dtβ + fderiv β u)` on `Ω_{ξ_c}(s)`:
    have hβ_pt : ∀ z ∈ lv.OmegaPhys D.F s ξ_c,
        rectCutoff lv D.F ξ_c b s z * v_eff z *
          (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z)) ≤
        (K1_mono / by_) * |f s - fc s| +
        (K1_mono / by_) * (2 / lv.delta D.F s) *
          (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
        (K1_mono / by_) * lv.nu D.F s * (S_tr.indicator v_eff z * ‖qW_diff z‖) +
        (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (S_tr.indicator v_eff z * ‖tl_Kd z‖) := by
      intro z hz
      set p := lv.chartInv D.F s z
      set Y := p.2
      set arg := (|Y| - (y_c s - by_)) / by_
      have hmat_z := hβ_mat s hsT z (D.u s z)
      dsimp only at hmat_z
      rw [hmat_z]
      have hrc_r := rectCutoff_range lv D.F ξ_c b s z
      have hv_r := hveff_rng z
      have hcoeff_nn : 0 ≤ rectCutoff lv D.F ξ_c b s z * v_eff z := mul_nonneg hrc_r.1 hv_r.1
      have hcoeff_le1 : rectCutoff lv D.F ξ_c b s z * v_eff z ≤ 1 := by nlinarith
      -- If `arg ≤ 0` or `1 ≤ arg`, `deriv monoStep arg = 0`!
      by_cases htr : 0 < arg ∧ arg < 1
      · have hY_lo : y_c s - by_ < |Y| := by
          have : 0 < (|Y| - (y_c s - by_)) / by_ := htr.1
          rw [lt_div_iff₀ hby, zero_mul] at this; linarith
        have hY_hi : |Y| < y_c s := by
          have : (|Y| - (y_c s - by_)) / by_ < 1 := htr.2
          rw [div_lt_one hby] at this; linarith
        have hz_Str : z ∈ S_tr := ⟨hz, (hy_step s hsT).trans hY_lo.le⟩
        have hY_le3γ : |Y| ≤ 3 * W.gamma := by linarith [hy_hi s hsT, W.gamma_pos]
        have hp_osqr : p ∈ osqr (lv.Rb / 10) :=
          h2D_osqr s hsT ⟨hz.1.le.trans (mul_le_mul_of_nonneg_right hξ_c_le hBps.le), hz.2.le.trans hξ_c_le⟩
        have hp_2Rb : p ∈ sqr (2 * lv.Rb) := by
          have hp_osqr' : p ∈ osqr (Rb / 10) := by rw [hRb_eq]; exact hp_osqr
          rw [← hRb_eq]
          exact ⟨hp_osqr'.1.le.trans hRb_lt_2Rb, hp_osqr'.2.le.trans hRb_lt_2Rb⟩
        have hp_3D : p ∈ lv.OmegaXY hi.F (3 * lv.D) s := by
          rw [hF_eq_hi]
          exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (by linarith [hs.D_ge_two]) hBps.le),
            hz.2.trans_le (by linarith [hs.D_ge_two])⟩
        -- Express `(lv.chartInv D.F s (D.u s z - mulP (D.M s) z)).2 = (stripVelocity s p).2 + (uDiffXY s p).2`:
        have hvel_split : (lv.chartInv D.F s (D.u s z - mulP (D.M s) z)).2 =
            (stripVelocity ϱ lv hi o s p).2 + (uDiffXY ϱ lv D hi o s p).2 := by
          unfold uDiffXY
          rw [chart_chartInv lv hpos hδ.ne' z]
          simp [Prod.snd_sub]
        have hdrift_z : |(stripVelocity ϱ lv hi o s p).2| ≤ f s := hf_drift s hsT p hp_3D hY_le3γ
        have hsign_abs : |(if 0 < Y then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        have hterm_inner :
            (if 0 < Y then (1 : ℝ) else -1) * (lv.chartInv D.F s (D.u s z - mulP (D.M s) z)).2 - fc s ≤
            |f s - fc s| + ‖uDiffXY ϱ lv D hi o s p‖ := by
          rw [hvel_split, mul_add]
          have h1 : (if 0 < Y then (1 : ℝ) else -1) * (stripVelocity ϱ lv hi o s p).2 ≤ f s := by
            have := le_abs_self ((if 0 < Y then (1 : ℝ) else -1) * (stripVelocity ϱ lv hi o s p).2)
            rw [abs_mul, hsign_abs, one_mul] at this
            exact this.trans hdrift_z
          have h2 : (if 0 < Y then (1 : ℝ) else -1) * (uDiffXY ϱ lv D hi o s p).2 ≤
              ‖uDiffXY ϱ lv D hi o s p‖ := by
            have := le_abs_self ((if 0 < Y then (1 : ℝ) else -1) * (uDiffXY ϱ lv D hi o s p).2)
            rw [abs_mul, hsign_abs, one_mul] at this
            exact this.trans (by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _)
          have h3 : f s - fc s ≤ |f s - fc s| := le_abs_self _
          linarith only [h1, h2, h3]
        have hdm_nn : 0 ≤ -(deriv monoStep arg) := neg_nonneg.mpr (deriv_monoStep_nonpos arg)
        have hdm_le : -(deriv monoStep arg) ≤ K1_mono := by
          have := hdm_bd arg; rw [abs_le] at this; linarith only [this.1]
        have hfac_le : -(deriv monoStep arg) / by_ ≤ K1_mono / by_ :=
          div_le_div_of_nonneg_right hdm_le hby.le
        -- Bound `‖uDiffXY ϱ lv D hi o s p‖`:
        have hudiff := uDiffXY_eq (o := o) h hs.w_pos hF_eq_hi hV0 hV1 hsT hp_2Rb
        rw [chart_chartInv lv hpos hδ.ne' z] at hudiff
        have hPin_tot : ‖lv.chartInv D.F s (velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z)‖ ≤
            (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) := by
          rw [← chartInvCLM_apply]
          have hc1' := (chartInvCLM lv D.F s).le_opNorm (velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z)
          have hc2' := norm_chartInvCLM_le hpos hδ
          have hz2D : z ∈ lv.OmegaPhys D.F s (2 * lv.D) :=
            ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right hξ_c_le hBps.le), hz.2.trans_le hξ_c_le⟩
          have hc3' : ‖velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z‖ ≤
              ‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2) := by
            have htr' : velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z =
                velOf P_in z + ((velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z) - velOf P_in z) := by abel
            rw [htr']
            exact (norm_add_le _ _).trans (add_le_add le_rfl (hrem_bd z hz2D))
          exact hc1'.trans (mul_le_mul hc2' hc3' (norm_nonneg _) (by positivity))
        have hnu_nn : 0 ≤ lv.nu D.F s := by
          rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne']
          exact div_nonneg hamp_pos.le hδ.le
        have hu_n : ‖uDiffXY ϱ lv D hi o s p‖ ≤
            (2 / lv.delta D.F s) * (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
            lv.nu D.F s * ‖qW_diff z‖ + (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖ := by
          rw [hudiff]
          have hn1 := norm_add_le
            (lv.chartInv D.F s (velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z) + lv.nu D.F s • qW_diff z)
            ((lv.delta D.F s)⁻¹ • tl_Kd z)
          have hn2 := norm_add_le
            (lv.chartInv D.F s (velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z))
            (lv.nu D.F s • qW_diff z)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnu_nn] at hn2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)] at hn1
          linarith only [hn1, hn2, hPin_tot]
        rw [Set.indicator_of_mem hz_Str]
        have hcomb1 : (-(deriv monoStep arg) / by_) *
            ((if 0 < Y then (1 : ℝ) else -1) * (lv.chartInv D.F s (D.u s z - mulP (D.M s) z)).2 - fc s) ≤
            (K1_mono / by_) * (|f s - fc s| +
              (2 / lv.delta D.F s) * (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
              lv.nu D.F s * ‖qW_diff z‖ + (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖) := by
          have hbig_nn : 0 ≤ |f s - fc s| +
              (2 / lv.delta D.F s) * (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
              lv.nu D.F s * ‖qW_diff z‖ + (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖ := by
            have a1 : 0 ≤ |f s - fc s| := abs_nonneg _
            have a2 : 0 ≤ (2 / lv.delta D.F s) *
                (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
              mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (by positivity))
            have a3 : 0 ≤ lv.nu D.F s * ‖qW_diff z‖ := mul_nonneg hnu_nn (norm_nonneg _)
            have a4 : 0 ≤ (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖ := mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)
            linarith only [a1, a2, a3, a4]
          calc (-(deriv monoStep arg) / by_) *
                ((if 0 < Y then (1 : ℝ) else -1) * (lv.chartInv D.F s (D.u s z - mulP (D.M s) z)).2 - fc s)
              ≤ (-(deriv monoStep arg) / by_) * (|f s - fc s| +
                  (2 / lv.delta D.F s) * (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
                  lv.nu D.F s * ‖qW_diff z‖ + (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖) :=
                mul_le_mul_of_nonneg_left (by linarith only [hterm_inner, hu_n]) (div_nonneg hdm_nn hby.le)
            _ ≤ (K1_mono / by_) * _ := mul_le_mul_of_nonneg_right hfac_le hbig_nn
        have hmul_c := mul_le_mul_of_nonneg_left hcomb1 hcoeff_nn
        have ht1 : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * |f s - fc s|) ≤
            (K1_mono / by_) * |f s - fc s| := by
          have hnn : 0 ≤ (K1_mono / by_) * |f s - fc s| := mul_nonneg (div_nonneg hK1m.le hby.le) (abs_nonneg _)
          nlinarith only [hcoeff_le1, hnn]
        have ht2 : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * ((2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)))) ≤
            (K1_mono / by_) * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) := by
          have hnn : 0 ≤ (K1_mono / by_) * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
            mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) (by positivity))
              (add_nonneg (norm_nonneg _) (by positivity))
          have heq' : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * ((2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)))) =
              (rectCutoff lv D.F ξ_c b s z * v_eff z) * ((K1_mono / by_) * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by ring
          rw [heq']; nlinarith only [hcoeff_le1, hnn]
        have ht3 : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * (lv.nu D.F s * ‖qW_diff z‖)) ≤
            (K1_mono / by_) * lv.nu D.F s * (v_eff z * ‖qW_diff z‖) := by
          have hnn : 0 ≤ (K1_mono / by_) * lv.nu D.F s * (v_eff z * ‖qW_diff z‖) :=
            mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) hnu_nn) (mul_nonneg hv_r.1 (norm_nonneg _))
          have heq' : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * (lv.nu D.F s * ‖qW_diff z‖)) =
              rectCutoff lv D.F ξ_c b s z * ((K1_mono / by_) * lv.nu D.F s * (v_eff z * ‖qW_diff z‖)) := by ring
          rw [heq']; nlinarith only [hrc_r.2, hnn]
        have ht4 : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * ((lv.delta D.F s)⁻¹ * ‖tl_Kd z‖)) ≤
            (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (v_eff z * ‖tl_Kd z‖) := by
          have hnn : 0 ≤ (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (v_eff z * ‖tl_Kd z‖) :=
            mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) (inv_nonneg.mpr hδ.le))
              (mul_nonneg hv_r.1 (norm_nonneg _))
          have heq' : rectCutoff lv D.F ξ_c b s z * v_eff z * ((K1_mono / by_) * ((lv.delta D.F s)⁻¹ * ‖tl_Kd z‖)) =
              rectCutoff lv D.F ξ_c b s z * ((K1_mono / by_) * (lv.delta D.F s)⁻¹ * (v_eff z * ‖tl_Kd z‖)) := by ring
          rw [heq']; nlinarith only [hrc_r.2, hnn]
        linarith only [hmul_c, ht1, ht2, ht3, ht4]
      · -- Outside `(0, 1)`, `deriv monoStep arg = 0`!
        have hdm0 : deriv monoStep arg = 0 := by
          rw [not_and_or, not_lt, not_lt] at htr
          rcases htr with hle0 | hge1
          · have hleft : HasDerivWithinAt monoStep 0 (Iic 0) arg := by
              have heq : EqOn monoStep (fun _ => (1 : ℝ)) (Iic 0) := fun x hx => monoStep_of_nonpos hx
              exact (hasDerivWithinAt_const _ _ (1 : ℝ)).congr heq (monoStep_of_nonpos hle0)
            have hda := (contDiff_monoStep.differentiable (by simp) arg).hasDerivAt
            have hu := uniqueDiffOn_Iic (0 : ℝ) _ hle0
            exact ((hda.hasDerivWithinAt (s := Iic 0)).derivWithin hu).symm.trans (hleft.derivWithin hu)
          · have hright : HasDerivWithinAt monoStep 0 (Ici 1) arg := by
              have heq : EqOn monoStep (fun _ => (0 : ℝ)) (Ici 1) := fun x hx => monoStep_of_one_le hx
              exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr heq (monoStep_of_one_le hge1)
            have hda := (contDiff_monoStep.differentiable (by simp) arg).hasDerivAt
            have hu := uniqueDiffOn_Ici (1 : ℝ) _ hge1
            exact ((hda.hasDerivWithinAt (s := Ici 1)).derivWithin hu).symm.trans (hright.derivWithin hu)
        rw [hdm0, neg_zero, zero_div, zero_mul, mul_zero]
        have hnu_nn : 0 ≤ lv.nu D.F s := by
          rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne']
          exact div_nonneg hamp_pos.le hδ.le
        have hind_nn : 0 ≤ S_tr.indicator v_eff z := Set.indicator_nonneg (fun w _ => (hveff_rng w).1) z
        have a1 : 0 ≤ (K1_mono / by_) * |f s - fc s| := mul_nonneg (div_nonneg hK1m.le hby.le) (abs_nonneg _)
        have a2 : 0 ≤ (K1_mono / by_) * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
          mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) (by positivity))
            (add_nonneg (norm_nonneg _) (by positivity))
        have a3 : 0 ≤ (K1_mono / by_) * lv.nu D.F s * (S_tr.indicator v_eff z * ‖qW_diff z‖) :=
          mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) hnu_nn) (mul_nonneg hind_nn (norm_nonneg _))
        have a4 : 0 ≤ (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (S_tr.indicator v_eff z * ‖tl_Kd z‖) :=
          mul_nonneg (mul_nonneg (div_nonneg hK1m.le hby.le) (inv_nonneg.mpr hδ.le))
            (mul_nonneg hind_nn (norm_nonneg _))
        linarith only [a1, a2, a3, a4]
    -- Integrate the 4 terms over `Ω_{ξ_c}(s)`:
    have hOm_c_meas := measurableSet_OmegaPhys lv D.F s ξ_c
    have hOm_c_sub_cell : lv.OmegaPhys D.F s ξ_c ⊆ cell := hOm_c_sub_p.trans hOm_p_sub_cell
    have hOm_c_fin : volume (lv.OmegaPhys D.F s ξ_c) < ⊤ :=
      lt_of_le_of_lt (measure_mono hOm_c_sub_cell) Repr.isCompact_cell.measure_lt_top
    have hvol_c : volume.real (lv.OmegaPhys D.F s ξ_c) ≤ 40 := by
      have hvol_cell : volume.real cell ≤ 40 := by
        rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
          ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
        have := pi_lt_d2; nlinarith only [this, pi_pos]
      exact (measureReal_mono hOm_c_sub_cell Repr.isCompact_cell.measure_lt_top.ne).trans hvol_cell
    have hStr_ind_rng : ∀ z, 0 ≤ S_tr.indicator v_eff z ∧ S_tr.indicator v_eff z ≤ 1 := fun z => by
      by_cases hz : z ∈ S_tr
      · rw [Set.indicator_of_mem hz]; exact hveff_rng z
      · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩
    have hStr_ind_le_mprev : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z ≤ m_prev s := by
      rw [setIntegral_indicator hStr_meas, Set.inter_eq_right.mpr Set.inter_subset_left]
      exact (setIntegral_mono_set
        ((((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn.integrableOn_compact
          Repr.isCompact_cell).mono_set (Set.inter_subset_left.trans hOm_p_sub_cell))
        (ae_of_all _ fun z => (hveff_rng z).1)
        (MeasureTheory.ae_subset.mpr (by
          have hsub : S_tr ⊆ S_p := fun z hz => ⟨hOm_c_sub_p hz.1, hz.2⟩
          rw [Set.sdiff_eq_empty.mpr hsub]; simp))).trans (hm_prev_ge s hsT)
    have hStr_sq_int : IntegrableOn (fun z => (S_tr.indicator v_eff z) ^ 2) (lv.OmegaPhys D.F s ξ_c) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := hOm_c_fin.ne)).mono'
        ((hveff_meas.indicator hStr_meas).pow_const 2).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [(hStr_ind_rng z).1, (hStr_ind_rng z).2]
    have hStr_sq_le_mprev : ∫ z in lv.OmegaPhys D.F s ξ_c, (S_tr.indicator v_eff z) ^ 2 ≤ m_prev s := by
      refine (setIntegral_mono_on hStr_sq_int
        ((integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := hOm_c_fin.ne)).mono'
          (hveff_meas.indicator hStr_meas).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hStr_ind_rng z).1]; exact (hStr_ind_rng z).2))
        hOm_c_meas fun z _ => by nlinarith only [(hStr_ind_rng z).1, (hStr_ind_rng z).2]).trans
        hStr_ind_le_mprev
    have hI_lhs_β : IntegrableOn (fun z => rectCutoff lv D.F ξ_c b s z * v_eff z *
        (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z))) (lv.OmegaPhys D.F s ξ_c) := by
      have hu_cont : ContinuousOn (D.u s) cell :=
        hu_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩
      have hc : ContinuousOn (fun z => rectCutoff lv D.F ξ_c b s z * v_eff z *
          (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z))) cell :=
        ((hα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).mul
          (((h.ttail.contDiff_slice hsT).continuous.div_const _).continuousOn)).mul
        ((hdtβ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).add
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
            ((hβ_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).prodMk hu_cont)))
      exact (hc.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell
    have hI_b1 : IntegrableOn (fun _ => (K1_mono / by_) * |f s - fc s|) (lv.OmegaPhys D.F s ξ_c) :=
      integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne)
    have hI_b2 : IntegrableOn (fun z => (K1_mono / by_) * (2 / lv.delta D.F s) *
        (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) (lv.OmegaPhys D.F s ξ_c) :=
      (((hPin_v_cont.norm.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell).add
        (integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne))).const_mul _
    have hI_prod3 : IntegrableOn (fun z => S_tr.indicator v_eff z * ‖qW_diff z‖) (lv.OmegaPhys D.F s ξ_c) := by
      refine ((hStr_sq_int.add hKd_qW_int).const_mul (1 / 2)).mono' ?_ ?_
      · have h2 : AEStronglyMeasurable (fun z => ‖qW_diff z‖) (volume.restrict (lv.OmegaPhys D.F s ξ_c)) :=
          (Real.continuous_sqrt.comp_aestronglyMeasurable hKd_qW_int.aestronglyMeasurable).congr
            (ae_of_all _ fun z => Real.sqrt_sq (norm_nonneg _))
        exact (hveff_meas.indicator hStr_meas).aestronglyMeasurable.mul h2
      · filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hStr_ind_rng z).1 (norm_nonneg _))]
        dsimp only [Pi.add_apply, qW_diff]
        nlinarith only [sq_nonneg (S_tr.indicator v_eff z - ‖qW_diff z‖)]
    have hI_b3 := hI_prod3.const_mul ((K1_mono / by_) * lv.nu D.F s)
    have hI_prod4 : IntegrableOn (fun z => S_tr.indicator v_eff z * ‖tl_Kd z‖) (lv.OmegaPhys D.F s ξ_c) := by
      have hp_pos : 0 < M ^ 2 := by positivity
      have htl_int1 : IntegrableOn (fun z => ‖tl_Kd z‖) (lv.OmegaPhys D.F s ξ_c) := by
        refine (hKd_tl_Lp_int.add (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := hOm_c_fin.ne))).mono' ?_ ?_
        · have h1 := (continuous_id.rpow_const (p := 1 / M ^ 2) fun _ => Or.inr (by positivity)).comp_aestronglyMeasurable
            hKd_tl_Lp_int.aestronglyMeasurable
          refine h1.congr (ae_of_all _ fun z => ?_)
          dsimp only [id, tl_Kd]
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        · filter_upwards with z
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          dsimp only [Pi.add_apply, tl_Kd]
          by_cases h1 : ‖tl_Kd z‖ ≤ 1
          · linarith only [h1, Real.rpow_nonneg (norm_nonneg (tl_Kd z)) (M ^ 2)]
          · push Not at h1
            have h2 : ‖tl_Kd z‖ ^ (1 : ℝ) ≤ ‖tl_Kd z‖ ^ (M ^ 2) :=
              Real.rpow_le_rpow_of_exponent_le h1.le (by linarith only [hp2])
            rw [Real.rpow_one] at h2; linarith only [h2]
      refine htl_int1.mono' ?_ ?_
      · exact (hveff_meas.indicator hStr_meas).aestronglyMeasurable.mul htl_int1.aestronglyMeasurable
      · filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hStr_ind_rng z).1 (norm_nonneg _))]
        nlinarith only [(hStr_ind_rng z).2, norm_nonneg (tl_Kd z)]
    have hI_b4 := hI_prod4.const_mul ((K1_mono / by_) * (lv.delta D.F s)⁻¹)
    have hI12 : IntegrableOn (fun z => (K1_mono / by_) * |f s - fc s| +
        (K1_mono / by_) * (2 / lv.delta D.F s) *
          (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) (lv.OmegaPhys D.F s ξ_c) :=
      hI_b1.add hI_b2
    have hI123 : IntegrableOn (fun z => ((K1_mono / by_) * |f s - fc s| +
        (K1_mono / by_) * (2 / lv.delta D.F s) *
          (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) +
        (K1_mono / by_) * lv.nu D.F s * (S_tr.indicator v_eff z * ‖qW_diff z‖)) (lv.OmegaPhys D.F s ξ_c) :=
      hI12.add hI_b3
    have hmono_β : ∫ z in lv.OmegaPhys D.F s ξ_c, rectCutoff lv D.F ξ_c b s z * v_eff z *
        (dtβ s z + fderiv ℝ (vertCutoff lv D.F y_c by_ s) z (D.u s z)) ≤
        (∫ _ in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * |f s - fc s|) +
        (∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * (2 / lv.delta D.F s) *
          (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) +
        (∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * lv.nu D.F s * (S_tr.indicator v_eff z * ‖qW_diff z‖)) +
        (∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (S_tr.indicator v_eff z * ‖tl_Kd z‖)) := by
      have hI1234 : IntegrableOn (fun z => ((K1_mono / by_) * |f s - fc s| +
          (K1_mono / by_) * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
          (K1_mono / by_) * lv.nu D.F s * (S_tr.indicator v_eff z * ‖qW_diff z‖)) +
          (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (S_tr.indicator v_eff z * ‖tl_Kd z‖))
          (lv.OmegaPhys D.F s ξ_c) := hI123.add hI_b4
      have h1 := setIntegral_mono_on hI_lhs_β hI1234 hOm_c_meas hβ_pt
      rw [integral_add hI123 hI_b4, integral_add hI12 hI_b3, integral_add hI_b1 hI_b2] at h1
      exact h1
    -- Bound each of the 4 integrals:
    have hB_1 : ∫ _ in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * |f s - fc s| ≤
        40 * (K1_mono / by_) * |f s - fc s| := by
      rw [setIntegral_const, smul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hvol_c (mul_nonneg (div_nonneg hK1m.le hby.le) (abs_nonneg _))
    have hB_2 : ∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * (2 / lv.delta D.F s) *
        (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) ≤ exp (-M) := by
      rw [integral_const_mul, integral_add
        ((hPin_v_cont.norm.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell)
        (integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne))]
      have hPin_L1 : ∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖ ≤ √40 * √(max Cp 0 * exp (-M ^ 2)) := by
        have hrew : ∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖ =
            ∫ z in lv.OmegaPhys D.F s ξ_c, |(1 : ℝ)| * |‖velOf P_in z‖| :=
          setIntegral_congr_fun hOm_c_meas fun z _ => by rw [abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]
        rw [hrew]
        have hcs := cauchy_schwarz_set hOm_c_meas
          (integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne))
          (((hPin_v_cont.norm.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell)
          (((hPin_v_cont.norm.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell).congr_fun
            (fun z _ => by rw [abs_one, one_mul, abs_of_nonneg (norm_nonneg _)]) hOm_c_meas)
        have h1 : ∫ _ in lv.OmegaPhys D.F s ξ_c, (1 : ℝ) ^ 2 ≤ 40 := by
          simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]; exact hvol_c
        have h2 : ∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖ ^ 2 ≤ max Cp 0 * exp (-M ^ 2) :=
          (setIntegral_mono_set ((hPin_v_cont.norm.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell)
            (ae_of_all _ fun _ => sq_nonneg _)
            (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hOm_c_sub_cell]; simp))).trans hPin_L2
        exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (sqrt_nonneg _) (sqrt_nonneg _))
      have hrem_int : ∫ _ in lv.OmegaPhys D.F s ξ_c, Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2) ≤
          √40 * (√40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by
        rw [setIntegral_const, smul_eq_mul]
        calc volume.real (lv.OmegaPhys D.F s ξ_c) * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))
            ≤ 40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
              mul_le_mul_of_nonneg_right hvol_c (by positivity)
          _ = √40 * (√40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by
              rw [← mul_assoc (√40), Real.mul_self_sqrt (by norm_num)]
      have hcomb : (∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖) +
          ∫ _ in lv.OmegaPhys D.F s ξ_c, Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2) ≤
          √40 * (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by
        linarith only [hPin_L1, hrem_int]
      have hfac_nn : 0 ≤ (K1_mono / by_) * (2 / lv.delta D.F s) := by positivity
      calc (K1_mono / by_) * (2 / lv.delta D.F s) *
            ((∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖) +
              ∫ _ in lv.OmegaPhys D.F s ξ_c, Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))
          ≤ (K1_mono / by_) * (2 / lv.delta D.F s) *
            (√40 * (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)))) :=
            mul_le_mul_of_nonneg_left hcomb hfac_nn
        _ = (K1_mono / by_) * (2 / lv.delta D.F s) * √40 *
            (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by ring
        _ ≤ exp (-M) := hc_Pin_m s hsT
    have hEprev_nn : 0 ≤ E_prev s :=
      (setIntegral_nonneg (measurableSet_OmegaPhys lv D.F s ξ_p) fun _ _ => sq_nonneg _).trans (hE_prev_ge s hsT)
    have hmprev_nn : 0 ≤ m_prev s :=
      (setIntegral_nonneg hSp_meas fun z _ => (hveff_rng z).1).trans (hm_prev_ge s hsT)
    have hnu_le : lv.nu D.F s ≤ lv.Q ^ 5 := (delta_bounds_of_scales h.old hs hsT).2.2.2.2.2
    have hnu_nn : 0 ≤ lv.nu D.F s := by
      rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne']
      exact div_nonneg hamp_pos.le hδ.le
    have hB_3 : ∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * lv.nu D.F s *
        (S_tr.indicator v_eff z * ‖qW_diff z‖) ≤
        lv.Q ^ 200 * (n_real * √(E_prev s * m_prev s)) := by
      rw [integral_const_mul]
      have hrew : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z * ‖qW_diff z‖ =
          ∫ z in lv.OmegaPhys D.F s ξ_c, |S_tr.indicator v_eff z| * |‖qW_diff z‖| :=
        setIntegral_congr_fun hOm_c_meas fun z _ => by
          rw [abs_of_nonneg (hStr_ind_rng z).1, abs_of_nonneg (norm_nonneg _)]
      rw [hrew]
      have hcs := cauchy_schwarz_set hOm_c_meas hStr_sq_int hKd_qW_int
        (hI_prod3.congr_fun (fun z _ => by
          rw [abs_of_nonneg (hStr_ind_rng z).1, abs_of_nonneg (norm_nonneg _)]) hOm_c_meas)
      have h1 : √(∫ z in lv.OmegaPhys D.F s ξ_c, (S_tr.indicator v_eff z) ^ 2) ≤ √(m_prev s) :=
        Real.sqrt_le_sqrt hStr_sq_le_mprev
      have h2 : √(∫ z in lv.OmegaPhys D.F s ξ_c, ‖qW_diff z‖ ^ 2) ≤ √C_L2 * √(E_prev s) := by
        rw [← Real.sqrt_mul hCL2]
        exact Real.sqrt_le_sqrt (hKd_qW_le.trans (mul_le_mul_of_nonneg_left (hE_prev_ge s hsT) hCL2))
      have hprod : ∫ z in lv.OmegaPhys D.F s ξ_c, |S_tr.indicator v_eff z| * |‖qW_diff z‖| ≤
          √C_L2 * √(E_prev s * m_prev s) := by
        calc _ ≤ √(m_prev s) * (√C_L2 * √(E_prev s)) :=
              hcs.trans (mul_le_mul h1 h2 (sqrt_nonneg _) (sqrt_nonneg _))
          _ = √C_L2 * (√(E_prev s) * √(m_prev s)) := by ring
          _ = √C_L2 * √(E_prev s * m_prev s) := by rw [← Real.sqrt_mul hEprev_nn]
      calc (K1_mono / by_) * lv.nu D.F s *
            ∫ z in lv.OmegaPhys D.F s ξ_c, |S_tr.indicator v_eff z| * |‖qW_diff z‖|
          ≤ ((K1_mono / by_) * lv.Q ^ 5) * (√C_L2 * √(E_prev s * m_prev s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnu_le (by positivity)) hprod
              (setIntegral_nonneg hOm_c_meas fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (by positivity)
        _ = ((K1_mono / by_) * lv.Q ^ 5 * √C_L2) * √(E_prev s * m_prev s) := by ring
        _ ≤ (lv.Q ^ 200 * n_real) * √(E_prev s * m_prev s) :=
            mul_le_mul_of_nonneg_right hc_coeff_m2 (sqrt_nonneg _)
        _ = lv.Q ^ 200 * (n_real * √(E_prev s * m_prev s)) := by ring
    -- Term 4 (`Kd_tail_Lp_bound` with Hölder `(p = M^2, q)` on `Ω_{ξ_c}`):
    have hB_4 : ∫ z in lv.OmegaPhys D.F s ξ_c, (K1_mono / by_) * (lv.delta D.F s)⁻¹ *
        (S_tr.indicator v_eff z * ‖tl_Kd z‖) ≤ 2 * m_prev s + 2 * exp (-M) := by
      rw [integral_const_mul]
      have hp_pos : 0 < M ^ 2 := by positivity
      have hp1 : 1 < M ^ 2 := by linarith only [hp2]
      set p := M ^ 2
      set q := p / (p - 1)
      have hq_pos : 0 < q := div_pos hp_pos (by linarith only [hp2])
      have hq1 : 1 ≤ q := by rw [one_le_div (by linarith only [hp2])]; linarith only [hp2]
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        exact ⟨hp1, by dsimp only [q]; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith only [hp2])]; ring⟩
      have h1q : 1 / q = 1 - 1 / p := by
        dsimp only [q]; field_simp [hp_pos.ne', (show p - 1 ≠ 0 by linarith only [hp2])]
      -- Hölder on `Ω_{ξ_c}(s)`: `∫ g * ‖tl_Kd‖ ≤ (∫ g)^(1 - 1/p) * (∫ ‖tl_Kd‖^p)^(1/p)`:
      have hhol_Om : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z * ‖tl_Kd z‖ ≤
          (∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z) ^ (1 - 1 / p) *
          (∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p) ^ (1 / p) := by
        have hG_nn : 0 ≤ ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z :=
          setIntegral_nonneg hOm_c_meas fun z _ => (hStr_ind_rng z).1
        have hF_nn : 0 ≤ ∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p :=
          setIntegral_nonneg hOm_c_meas fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
        have hG_int : IntegrableOn (S_tr.indicator v_eff) (lv.OmegaPhys D.F s ξ_c) :=
          (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := hOm_c_fin.ne)).mono'
            (hveff_meas.indicator hStr_meas).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hStr_ind_rng z).1]; exact (hStr_ind_rng z).2)
        by_cases hG0 : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z = 0
        · have hae := (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun z => (hStr_ind_rng z).1) hG_int).mp hG0
          have hL0 : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z * ‖tl_Kd z‖ = 0 :=
            integral_eq_zero_of_ae (hae.mono fun z hz => by simp [hz])
          rw [hL0, hG0]; exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hF_nn _)
        by_cases hF0 : ∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p = 0
        · have hae := (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _) hKd_tl_Lp_int).mp hF0
          have hL0 : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z * ‖tl_Kd z‖ = 0 :=
            integral_eq_zero_of_ae (hae.mono fun z hz => by
              have hn0 : ‖tl_Kd z‖ = 0 := by
                by_contra hne
                have hpos' := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg (tl_Kd z)) (Ne.symm hne)) p
                dsimp only [tl_Kd] at hpos'
                exact absurd hz hpos'.ne'
              simp [hn0])
          rw [hL0, hF0]; exact mul_nonneg (Real.rpow_nonneg hG_nn _) (Real.rpow_nonneg le_rfl _)
        set A := (∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p) ^ (1 / p)
        set B := (∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z) ^ (1 / q)
        have hF_pos : 0 < ∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p := lt_of_le_of_ne hF_nn (Ne.symm hF0)
        have hG_pos : 0 < ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z := lt_of_le_of_ne hG_nn (Ne.symm hG0)
        have hA_pos : 0 < A := Real.rpow_pos_of_pos hF_pos _
        have hB_pos : 0 < B := Real.rpow_pos_of_pos hG_pos _
        have hpt : ∀ z ∈ lv.OmegaPhys D.F s ξ_c,
            S_tr.indicator v_eff z * ‖tl_Kd z‖ / (A * B) ≤
            (‖tl_Kd z‖ ^ p / A ^ p) / p + (S_tr.indicator v_eff z / B ^ q) / q := fun z _ => by
          have hy := Real.young_inequality_of_nonneg (div_nonneg (norm_nonneg (tl_Kd z)) hA_pos.le)
            (div_nonneg (hStr_ind_rng z).1 hB_pos.le) hpq
          have heq : ‖tl_Kd z‖ / A * (S_tr.indicator v_eff z / B) =
              S_tr.indicator v_eff z * ‖tl_Kd z‖ / (A * B) := by ring
          rw [heq, Real.div_rpow (norm_nonneg _) hA_pos.le, Real.div_rpow (hStr_ind_rng z).1 hB_pos.le] at hy
          have hq_le : (S_tr.indicator v_eff z) ^ q ≤ S_tr.indicator v_eff z :=
            Real.rpow_le_self_of_le_one (hStr_ind_rng z).1 (hStr_ind_rng z).2 hq1
          exact hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hq_le (Real.rpow_nonneg hB_pos.le _)) hq_pos.le))
        have hsum_int : IntegrableOn (fun z => (‖tl_Kd z‖ ^ p / A ^ p) / p + (S_tr.indicator v_eff z / B ^ q) / q)
            (lv.OmegaPhys D.F s ξ_c) :=
          ((hKd_tl_Lp_int.div_const _).div_const _).add ((hG_int.div_const _).div_const _)
        have hmono : ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z * ‖tl_Kd z‖ / (A * B) ≤
            ∫ z in lv.OmegaPhys D.F s ξ_c, ((‖tl_Kd z‖ ^ p / A ^ p) / p + (S_tr.indicator v_eff z / B ^ q) / q) :=
          setIntegral_mono_on (hI_prod4.div_const _) hsum_int hOm_c_meas hpt
        rw [integral_add ((hKd_tl_Lp_int.div_const _).div_const _) ((hG_int.div_const _).div_const _)] at hmono
        simp_rw [integral_div] at hmono
        have hAp : A ^ p = ∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p := by
          dsimp only [A]; rw [← Real.rpow_mul hF_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hBq : B ^ q = ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z := by
          dsimp only [B]; rw [← Real.rpow_mul hG_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        rw [hAp, hBq, div_self hF_pos.ne', div_self hG_pos.ne', one_div, one_div, hpq.inv_add_inv_eq_one] at hmono
        have hfin := (div_le_one (mul_pos hA_pos hB_pos)).mp hmono
        dsimp only [A, B] at hfin
        rw [mul_comm, h1q] at hfin
        exact hfin
      have hG_nn : 0 ≤ ∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z :=
        setIntegral_nonneg hOm_c_meas fun z _ => (hStr_ind_rng z).1
      have hpow_le : (∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z) ^ (1 - 1 / p) ≤
          2 * m_prev s + 2 * exp (-M) :=
        (Real.rpow_le_rpow hG_nn hStr_ind_le_mprev (by
          have : 1 / p ≤ 1 := by rw [div_le_one hp_pos]; linarith only [hp2]
          linarith only [this])).trans (rpow_one_sub_inv_le hmprev_nn hM_ge2)
      have hnu_eq : (lv.delta D.F s)⁻¹ * lv.amp D.F = lv.nu D.F s := by
        rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne', div_eq_inv_mul, mul_comm]
      have hcoeff_small : (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (40 * C_KdLp * p * (lv.amp D.F * eps)) ≤ 1 := by
        calc (K1_mono / by_) * (lv.delta D.F s)⁻¹ * (40 * C_KdLp * p * (lv.amp D.F * eps))
            = (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * ((lv.delta D.F s)⁻¹ * lv.amp D.F) * eps) := by ring
          _ = (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.nu D.F s * eps) := by rw [hnu_eq]
          _ ≤ (K1_mono / by_) * (40 * C_KdLp * M ^ 2 * lv.Q ^ 5 * eps) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu_le (by positivity)) heps_pos.le
          _ ≤ 1 := hc_KdLp_m
      have hprod : (K1_mono / by_) * (lv.delta D.F s)⁻¹ *
          ((∫ z in lv.OmegaPhys D.F s ξ_c, S_tr.indicator v_eff z) ^ (1 - 1 / p) *
            (∫ z in lv.OmegaPhys D.F s ξ_c, ‖tl_Kd z‖ ^ p) ^ (1 / p)) ≤
          ((K1_mono / by_) * (lv.delta D.F s)⁻¹ * (40 * C_KdLp * p * (lv.amp D.F * eps))) *
            (2 * m_prev s + 2 * exp (-M)) := by
        calc _ ≤ (K1_mono / by_) * (lv.delta D.F s)⁻¹ *
                ((2 * m_prev s + 2 * exp (-M)) * (40 * C_KdLp * p * (lv.amp D.F * eps))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hpow_le hKd_tl_Lp_le
                  (Real.rpow_nonneg (setIntegral_nonneg hOm_c_meas fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
                  (by positivity))
                (by positivity)
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left hhol_Om (by positivity)).trans (hprod.trans (by
        have hpos_r : 0 ≤ 2 * m_prev s + 2 * exp (-M) := by positivity
        nlinarith only [hcoeff_small, hpos_r]))
    -- Combine `hPieceA` + `hB_1..hB_4`!
    have h6m : 6 * m_prev s ≤ lv.Q ^ 200 * m_prev s := mul_le_mul_of_nonneg_right hc_coeff_m1 hmprev_nn
    linarith only [hPieceA, hmono_β, hB_1, hB_2, hB_3, hB_4, h6m]
  -- Integrate `s` over `0..t`:
  have hL_iv : IntervalIntegrable
      (fun s => (∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z))) / (lv.amp D.F * eps))
      volume 0 t := by
    have happ : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (φ p.1) p.2 (D.u p.1 p.2))
        (Icc 0 t ×ˢ cell) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
        (hφ_fd_cont.prodMk (hu_sm.continuousOn.mono (prod_mono hsub_T (subset_univ _))))
    have hcomb := ((h.ttail.smooth.continuousOn.mono (prod_mono hsub_T (subset_univ _))).mul
      (((hdtα_cont.mul hβ_cont).add (hα_cont.mul hdtβ_cont)).mono (prod_mono hsub_T (subset_univ _)) |>.add happ))
    have hK : IsCompact (Icc 0 t ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
    obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hcomb
    have hc : ContinuousOn (fun s => ∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z))) (Icc 0 t) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine MeasureTheory.continuous_of_dominated
        (F := fun (s : Icc 0 t) (z : ℝ × ℝ) => D.tail s.1 z * (φt s.1 z + fderiv ℝ (φ s.1) z (D.u s.1 z)))
        (μ := volume.restrict cell) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
      · intro s
        exact (hcomb.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨s.2, hz⟩).aestronglyMeasurable Repr.measurableSet_cell
      · intro s
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact (hMb (s.1, z) ⟨s.2, hz⟩).trans (le_max_left _ _)
      · exact integrableOn_const (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)
      · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        exact continuousOn_iff_continuous_domRestrict.mp
          (hcomb.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
    exact (hc.div_const _).intervalIntegrable_of_Icc ht.1
  have hR1_iv : IntervalIntegrable
      (fun s => lv.Q ^ 200 * (m_prev s + n_real * √(E_prev s * m_prev s))) volume 0 t :=
    (continuousOn_const.mul ((hm_prev_cont.mono hsub_T).add
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        ((hE_prev_cont.mono hsub_T).mul (hm_prev_cont.mono hsub_T)))))).intervalIntegrable_of_Icc ht.1
  have hR2_iv : IntervalIntegrable (fun s => 40 * (K1_mono / by_) * |f s - fc s|) volume 0 t :=
    (((hf_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hs.T_pos.le]; exact ht))).sub
      (hfc_cont.intervalIntegrable 0 t)).abs).const_mul _
  have hmono_int : ∫ s in (0 : ℝ)..t,
        (∫ z in cell, D.tail s z * (φt s z + fderiv ℝ (φ s) z (D.u s z))) / (lv.amp D.F * eps) ≤
      ∫ s in (0 : ℝ)..t,
        (lv.Q ^ 200 * (m_prev s + n_real * √(E_prev s * m_prev s)) +
          40 * (K1_mono / by_) * |f s - fc s| + 6 * exp (-M)) := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hL_iv ((hR1_iv.add hR2_iv).add intervalIntegrable_const) ?_
    change ∀ᵐ s ∂volume.restrict (Icc 0 t), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Filter.inter_mem (compl_mem_ae_iff.mpr (measure_singleton 0))
      (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs_ne hs_icc
    exact hsp_bound s ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm (Set.mem_compl_singleton_iff.mp hs_ne.1)),
      lt_of_le_of_ne hs_icc.2 (Set.mem_compl_singleton_iff.mp hs_ne.2)⟩
  rw [intervalIntegral.integral_add (hR1_iv.add hR2_iv) intervalIntegrable_const,
      intervalIntegral.integral_add hR1_iv hR2_iv,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono_int
  have hdrift_int : 40 * (K1_mono / by_) * ∫ s in (0 : ℝ)..t, |f s - fc s| ≤ exp (-M) := by
    have hle_T : ∫ s in (0 : ℝ)..t, |f s - fc s| ≤ ∫ s in (0 : ℝ)..lv.T, |f s - fc s| := by
      have habs_int : IntervalIntegrable (fun s => |f s - fc s|) volume 0 lv.T :=
        (hf_int.sub (hfc_cont.intervalIntegrable 0 lv.T)).abs
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (habs_int.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hs.T_pos.le]; exact ht)))
        (habs_int.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hs.T_pos.le]; exact ht)))
      have hnn : 0 ≤ ∫ s in t..lv.T, |f s - fc s| :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
      linarith only [hadd, hnn]
    exact (mul_le_mul_of_nonneg_left (hle_T.trans hη_L1) (by positivity)).trans hc_drift
  have h6t : t * (6 * exp (-M)) + exp (-M) ≤ exp (-M / 2) := by
    have : t * (6 * exp (-M)) + exp (-M) ≤ (6 * lv.T + 1) * exp (-M) := by
      nlinarith only [ht.2, exp_pos (-M)]
    exact this.trans hc_add_m
  linarith only [hmono_int, hdrift_int, h6t]


end Local

end SQG
