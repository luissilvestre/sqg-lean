/-
Lemma 4.3 (`l:comparison`, `sqg.tex` l.705–800), part 2: material derivative of `W` and the one-step energy inequality.
-/
import Sqg.Local.CompKd

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace Local

/-! ### 2. `W` material derivative & one-step energy inequality `one_step_E_tilde` -/

/-- Continuity of `χ = e · M e` on `[0, T]` (explicit rational formula in the entries). -/
lemma frame_chi_continuousOn {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (h : OldHyp K τ lv M F b0) : ContinuousOn (Frame.chi M F) (Icc 0 lv.T) := by
  have hF00 : ContinuousOn (fun s => F s 0 0) (Icc 0 lv.T) :=
    fun s hs' => (h.flow.entry hs' 0 0).continuousWithinAt
  have hF10 : ContinuousOn (fun s => F s 1 0) (Icc 0 lv.T) :=
    fun s hs' => (h.flow.entry hs' 1 0).continuousWithinAt
  have hMe : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 lv.T) :=
    fun i j => continuousOn_entry h.cont i j
  have hc : ContinuousOn (fun t =>
      (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * (F t 0 0 * F t 1 0) + M t 1 1 * F t 1 0 ^ 2) /
        (F t 0 0 ^ 2 + F t 1 0 ^ 2)) (Icc 0 lv.T) :=
    (((hMe 0 0).mul (hF00.pow 2)).add
      (((hMe 0 1).add (hMe 1 0)).mul (hF00.mul hF10)) |>.add
      ((hMe 1 1).mul (hF10.pow 2))).div
      ((hF00.pow 2).add (hF10.pow 2)) (fun t ht => (lv_pos h ht).ne')
  refine hc.congr fun t ht => ?_
  unfold Frame.chi Frame.e
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hg0 : Frame.g F t ≠ 0 := (lv_g_pos h ht).ne'
  have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := (lv_pos h ht).ne'
  have hg2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
  field_simp
  linear_combination (M t 0 0 * F t 0 0 ^ 2 + (M t 0 1 + M t 1 0) * F t 0 0 * F t 1 0 +
    M t 1 1 * F t 1 0 ^ 2) * hg2.symm

/-- Continuity of `b_* = e⊥ · M e + e · M e⊥` on `[0, T]`. -/
lemma frame_bStar_continuousOn {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (h : OldHyp K τ lv M F b0) : ContinuousOn (Frame.bStar M F) (Icc 0 lv.T) := by
  have hF00 : ContinuousOn (fun s => F s 0 0) (Icc 0 lv.T) :=
    fun s hs' => (h.flow.entry hs' 0 0).continuousWithinAt
  have hF10 : ContinuousOn (fun s => F s 1 0) (Icc 0 lv.T) :=
    fun s hs' => (h.flow.entry hs' 1 0).continuousWithinAt
  have hMe : ∀ i j, ContinuousOn (fun t => M t i j) (Icc 0 lv.T) :=
    fun i j => continuousOn_entry h.cont i j
  have hc : ContinuousOn (fun t =>
      (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
        (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) / (F t 0 0 ^ 2 + F t 1 0 ^ 2))
      (Icc 0 lv.T) :=
    ((((continuousOn_const.mul ((hMe 1 1).sub (hMe 0 0))).mul hF00).mul hF10).add
      (((hMe 0 1).add (hMe 1 0)).mul ((hF00.pow 2).sub (hF10.pow 2)))).div
      ((hF00.pow 2).add (hF10.pow 2)) (fun t ht => (lv_pos h ht).ne')
  refine hc.congr fun t ht => ?_
  unfold Frame.bStar Frame.ePerp Frame.e
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hg0 : Frame.g F t ≠ 0 := (lv_g_pos h ht).ne'
  have hden : F t 0 0 ^ 2 + F t 1 0 ^ 2 ≠ 0 := (lv_pos h ht).ne'
  have hg2 : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Frame.g_sq F t
  field_simp
  linear_combination (2 * (M t 1 1 - M t 0 0) * F t 0 0 * F t 1 0 +
    (M t 0 1 + M t 1 0) * (F t 0 0 ^ 2 - F t 1 0 ^ 2)) * hg2.symm


/-- Exact material derivative of `W_phys(s, z) = o.W s (chartInv F s z)` along `D.u` at any
interior time `t ∈ Ioo a b` and point `z` with `chartInv F t z ∈ osqr (Rb / 10)`. -/
lemma W_phys_material_deriv {ϱ : GevreyBump} {K : OldConsts} {τ : ℝ} {lv : Level}
    {D : ThreeData} {hi : StripInput} {o : StripOutput}
    (hold : OldHyp K τ lv D.M D.F D.b0) (hw : 0 < lv.w)
    (hM : hi.M = D.M) (hF : hi.F = D.F)
    {a b : ℝ} (ha : a ∈ Icc 0 lv.T) (hb : b ∈ Icc 0 lv.T)
    (hW_c1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b ×ˢ osqr (lv.Rb / 10)))
    {t : ℝ} (ht : t ∈ Ioo a b) {z : ℝ × ℝ} (hp : lv.chartInv D.F t z ∈ osqr (lv.Rb / 10)) :
    let p := lv.chartInv D.F t z
    HasDerivAt (fun s => o.W s (lv.chartInv D.F s z))
      (deriv (fun s => o.W s p) t +
        fderiv ℝ (o.W t) p ((2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
          lv.chartInv D.F t (mulP (D.M t) z))) t ∧
    HasFDerivAt (fun w => o.W t (lv.chartInv D.F t w))
      ((fderiv ℝ (o.W t) p).comp (chartInvCLM lv D.F t)) z ∧
    (deriv (fun s => o.W s p) t +
        fderiv ℝ (o.W t) p ((2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
          lv.chartInv D.F t (mulP (D.M t) z)) +
        ((fderiv ℝ (o.W t) p).comp (chartInvCLM lv D.F t)) (D.u t z) =
      stripResidual ϱ lv hi o t p + fderiv ℝ (o.W t) p (uDiffXY ϱ lv D hi o t p)) := by
  intro p
  have htI : t ∈ Icc 0 lv.T := ⟨ha.1.trans ht.1.le, ht.2.le.trans hb.2⟩
  have hpos := lv_pos hold htI
  have hδ := lv_delta_pos hold hw htI
  have hnhds : Icc a b ×ˢ osqr (lv.Rb / 10) ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) ((isOpen_osqr _).mem_nhds hp)
  have hW_at : ContDiffAt ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (t, p) :=
    hW_c1.contDiffAt hnhds
  set L := fderiv ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (t, p)
  have hL : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) L (t, p) :=
    (hW_at.differentiableAt one_ne_zero).hasFDerivAt
  -- Identify `L (1, 0) = deriv (fun s => o.W s p) t` and `L (0, v) = fderiv ℝ (o.W t) p v`:
  have hL_time : L (1, (0, 0)) = deriv (fun s => o.W s p) t := by
    have h0 := hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    have h1 : HasDerivAt (fun s => o.W s p) (L (1, (0, 0))) t := h0
    exact h1.deriv.symm
  have hL_space : ∀ v : ℝ × ℝ, L (0, v) = fderiv ℝ (o.W t) p v := by
    intro v
    have h1 : HasFDerivAt (o.W t) (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p := by
      have hinj : HasFDerivAt (fun w : ℝ × ℝ => (t, w)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p :=
        (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
      exact hL.comp p hinj
    rw [h1.fderiv]; rfl
  -- Derivative of `s ↦ lv.chartInv D.F s z` at `t`:
  have hci_d : HasDerivAt (fun s => lv.chartInv D.F s z)
      ((2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
        lv.chartInv D.F t (mulP (D.M t) z)) t := by
    have hc := hasDerivWithinAt_chartInv_comp lv hold.flow hold.trace hw.ne'
      (s := Icc 0 lv.T) Subset.rfl htI (γ := fun _ => z) (r := -mulP (D.M t) z)
      (by rw [add_neg_cancel]; exact hasDerivWithinAt_const t (Icc 0 lv.T) z)
    have hda := hc.hasDerivAt (Icc_mem_nhds (ha.1.trans_lt ht.1) (ht.2.trans_le hb.2))
    convert hda using 1
    ext <;> simp only [p, Level.chartInv, mulP_neg, smul_neg, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg] <;> ring
  have hdt : HasDerivAt (fun s => o.W s (lv.chartInv D.F s z))
      (deriv (fun s => o.W s p) t +
        fderiv ℝ (o.W t) p ((2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
          lv.chartInv D.F t (mulP (D.M t) z))) t := by
    have hc0 := hL.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hci_d)
    have hc : HasDerivAt (fun s => o.W s (lv.chartInv D.F s z))
        (L (1, (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
          lv.chartInv D.F t (mulP (D.M t) z))) t := hc0
    have hsplit : (1, (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
          lv.chartInv D.F t (mulP (D.M t) z)) =
        ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          ((0 : ℝ), (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
            lv.chartInv D.F t (mulP (D.M t) z)) := by ext <;> simp
    rw [hsplit, map_add, hL_time, hL_space] at hc
    exact hc
  have hsp : HasFDerivAt (fun w => o.W t (lv.chartInv D.F t w))
      ((fderiv ℝ (o.W t) p).comp (chartInvCLM lv D.F t)) z := by
    have hWt_at : HasFDerivAt (o.W t) (fderiv ℝ (o.W t) p) p := by
      have h1 : HasFDerivAt (o.W t) (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
        hL.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
      rw [h1.fderiv]; exact h1
    exact hWt_at.comp z (chartInv_hasFDerivAt lv D.F t z)
  have hsum : deriv (fun s => o.W s p) t +
      fderiv ℝ (o.W t) p ((2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, 0) -
        lv.chartInv D.F t (mulP (D.M t) z)) +
      ((fderiv ℝ (o.W t) p).comp (chartInvCLM lv D.F t)) (D.u t z) =
    stripResidual ϱ lv hi o t p + fderiv ℝ (o.W t) p (uDiffXY ϱ lv D hi o t p) := by
    unfold stripResidual uDiffXY
    rw [hM, hF]
    have hcz : lv.chart D.F t p = z := chart_chartInv lv hpos hδ.ne' z
    rw [hcz]
    have hvec1 : (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, (0 : ℝ)) =
        (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2) • ((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    have hvec2 : lv.chartInv D.F t (D.u t z) - lv.chartInv D.F t (mulP (D.M t) z) =
        lv.chartInv D.F t (D.u t z - mulP (D.M t) z) := by
      simp only [Level.chartInv, mulP_sub, smul_sub]
    simp only [ContinuousLinearMap.comp_apply, chartInvCLM_apply]
    have hlin1 := map_sub (fderiv ℝ (o.W t) p)
      (2 * Frame.chi D.M D.F t * p.1 + Frame.bStar D.M D.F t * p.2, (0 : ℝ))
      (lv.chartInv D.F t (mulP (D.M t) z))
    have hlin2 := map_sub (fderiv ℝ (o.W t) p)
      (lv.chartInv D.F t (D.u t z - mulP (D.M t) z)) (stripVelocity ϱ lv hi o t p)
    have hlin3 := map_sub (fderiv ℝ (o.W t) p)
      (lv.chartInv D.F t (D.u t z)) (lv.chartInv D.F t (mulP (D.M t) z))
    rw [hvec2] at hlin3
    rw [hlin1, hlin2, hvec1, map_smul, smul_eq_mul, hlin3]
    ring
  exact ⟨hdt, hsp, hsum⟩

/-- Where `fderiv ℝ (o.W t) p ≠ 0` (on `osqr (Rb / 10)`), we must have `4 * W.gamma ≤ |p.2|`. -/
lemma abs_snd_ge_four_gamma_of_fderiv_W_ne_zero {ϱ : GevreyBump} {W : WaveConsts} {τ : ℝ}
    {m : ℕ} {Ci Bi : ℕ → ℝ} {lamf : ℝ} {lv : Level} {hi : StripInput} {o : StripOutput}
    (ho : o.Good ϱ W τ m Ci Bi lamf lv hi) {t : ℝ} (ht : t ∈ Icc 0 lv.T)
    {p : ℝ × ℝ} (hp : p ∈ osqr (lv.Rb / 10)) (hne : fderiv ℝ (o.W t) p ≠ 0) :
    4 * W.gamma ≤ |p.2| := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (osqr (lv.Rb / 10) ∩ {q : ℝ × ℝ | |q.2| < 4 * W.gamma}) :=
    (isOpen_osqr _).inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hev : o.W t =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds ⟨hp, hlt⟩] with q hq
    exact ho.plateau t ht q hq.1 hq.2.le
  exact hne (by rw [hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) p).fderiv])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
set_option linter.constructorNameAsVariable false in
/-- One-step energy inequality (`(e:Eiteration)`):
for `1 ≤ i ≤ n`, `E_tilde_i(t) ≤ Q ^ 200 * ∫_0^t (E_prev(s) + eps^2 * m_prev(s)) ds + exp (-M / 2)`. -/
lemma one_step_E_tilde {ϱ : GevreyBump} {W : WaveConsts} {K : OldConsts} {τ cε Cp : ℝ}
    (hcε : 0 < cε)
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ W.gamma cε Cp lv D)
    (hs : BasicScales K lv) (hOM : OldMassBound lv D)
    {m_ord : ℕ} {Ci Bi : ℕ → ℝ} {lamf : ℝ} {hi : StripInput} {o : StripOutput}
    (hM_eq_hi : hi.M = D.M) (hF_eq_hi : hi.F = D.F)
    (ho : o.Good ϱ W τ m_ord Ci Bi lamf lv hi)
    (hV0 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V0 t p = lv.V0sharp ϱ D.M D.F t (D.Pf t) (lv.amp D.F) (D.q t) p)
    (hV1 : ∀ t ∈ Icc 0 lv.T, ∀ p ∈ sqr (2 * lv.Rb),
      hi.V1 t p = lv.V1sharp ϱ D.F t W.gamma (D.tail t) p)
    (hq0 : D.q 0 = periodize o.q0)
    -- External / classical constants & bounds:
    {C1 Ck CCZ C_L2 : ℝ} (hC1 : 0 < C1) (hCk : 1 ≤ Ck) (hCCZ : 1 ≤ CCZ) (hCL2 : 0 ≤ C_L2)
    (hgrad_α : ∀ {ξ b t : ℝ}, 0 < b → b < ξ → 0 < D.F t 0 0 ^ 2 + D.F t 1 0 ^ 2 →
      0 < lv.delta D.F t → 1 ≤ lv.Bstar D.F t →
      ∀ z, ‖fderiv ℝ (rectCutoff lv D.F ξ b t) z‖ ≤ C1 / (lv.delta D.F t * b))
    (hvk : ∀ z ∈ cell, z ≠ 0 → ‖velKernel z‖ ≤ Ck / ‖z‖ ^ 2)
    (hCZ : ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in cell, ‖u z‖ ^ p ≤ (CCZ * p) ^ p * ∫ z in cell, |f z| ^ p)
    (hKdL2 : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C_L2 * ∫ z, f z ^ 2)
    -- Abstracted large scales & geometry:
    {M Ds dd Rb : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    (hdd_eq : dd = lv.d) (hRb_eq : Rb = lv.Rb) (hM_ge2 : 2 ≤ M)
    (h2D_in : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D), elen z ≤ lv.delta D.F t * Ds / 8)
    (hrin_le : ∀ t ∈ Icc 0 lv.T, lv.delta D.F t * Ds / 2 ≤ 1 / 2)
    (hOmegaDs_cell : ∀ t ∈ Icc 0 lv.T, lv.OmegaPhys D.F t Ds ⊆ cell)
    (h2D_taylor : ∀ t ∈ Icc 0 lv.T, ∀ z ∈ lv.OmegaPhys D.F t (2 * lv.D), elen z ≤ lv.D ^ 150 * lv.delta D.F t)
    (h2D_osqr : ∀ t ∈ Icc 0 lv.T, {p : ℝ × ℝ | |p.1| ≤ 2 * lv.D * lv.Bstar D.F t ∧ |p.2| ≤ 2 * lv.D} ⊆ osqr (lv.Rb / 10))
    (hRb_lt_2Rb : Rb / 10 ≤ 2 * Rb)
    (h2D_zero_pi : ∀ p ∈ lv.OmegaXY D.F (2 * lv.D) 0, |lv.w * p.1| < π ∧ |lv.w * p.2| < π)
    (h2D_bdy_zero : ∀ t ∈ Icc 0 lv.T, ∀ z, (|z.1| = π ∨ |z.2| = π) → z ∉ lv.OmegaPhys D.F t (2 * lv.D))
    -- Current/previous rectangle & height:
    {ξ_c ξ_p b : ℝ} (hb : 0 < b) (h2b : 2 * b ≤ ξ_c) (hξ_c_le : ξ_c ≤ 2 * lv.D) (hξ_p_le : ξ_p ≤ 2 * lv.D)
    (hsep_d : ξ_c + dd < ξ_p) (hsep_γ : ξ_c + W.gamma / 4 < ξ_p)
    {y_prev : ℝ → ℝ} (hy_prev_le : ∀ t ∈ Icc 0 lv.T, y_prev t ≤ 2 * W.gamma)
    {E_prev m_prev : ℝ → ℝ}
    (hE_prev_cont : ContinuousOn E_prev (Icc 0 lv.T))
    (hm_prev_cont : ContinuousOn m_prev (Icc 0 lv.T))
    (hE_prev_ge : ∀ t ∈ Icc 0 lv.T,
      ∫ z in lv.OmegaPhys D.F t ξ_p, (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 ≤ E_prev t)
    (hm_prev_ge : ∀ t ∈ Icc 0 lv.T,
      ∫ z in lv.OmegaPhys D.F t ξ_p ∩ {z | y_prev t ≤ |(lv.chartInv D.F t z).2|},
        D.tail t z / (lv.amp D.F * exp (-cε * lv.L)) ≤ m_prev t)
    (hamp_pos : 0 < lv.amp D.F)
    -- Numerical smallness bounds (proved once in `comparison_scales`):
    (hc1 : C1 / (b * Ds ^ 2) ≤ 1)
    (hc2 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * √40 * √(max Cp 0 * exp (-M ^ 2)) ≤ exp (-M))
    (hc3 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-√M)) ≤ 1)
    (hc4 : ∀ t ∈ Icc 0 lv.T, C1 / (lv.delta D.F t * b) * (40 * CCZ * M ^ 2 * (2 * lv.amp D.F)) ≤ 1)
    (hc_Pin_E : ∀ t ∈ Icc 0 lv.T,
      2 * lv.Q ^ 100 * (2 / lv.delta D.F t) * √40 *
        (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F t * Ds)) ^ 2 * exp (-M ^ 2))) ≤ exp (-M))
    (hc_res_E : 80 * exp (-2 * M) ≤ exp (-M))
    (hc_init_E : 40 * exp (-4 * M) ≤ exp (-M))
    (hc_coeff_E : 4 + 3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 ≤ lv.Q ^ 200)
    (hc_add_E : (6 * lv.T + 1) * exp (-M) ≤ exp (-M / 2))
    {t : ℝ} (ht : t ∈ Icc 0 lv.T) :
    ∫ z in cell, rectCutoff lv D.F ξ_c b t z * (D.q t z - o.W t (lv.chartInv D.F t z)) ^ 2 ≤
      lv.Q ^ 200 * (∫ s in (0 : ℝ)..t, (E_prev s + exp (-cε * lv.L) ^ 2 * m_prev s)) + exp (-M / 2) := by
  set eps := exp (-cε * lv.L)
  have heps_pos : 0 < eps := exp_pos _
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
  -- `rectCutoff` calculus:
  obtain ⟨hα_cont, dtα, hdtα_cont, hdtα_deriv, hα_mat⟩ :=
    rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hb h2b
  have hα_fderiv_cont := rectCutoff_fderiv_continuousOn (ξ := ξ_c) h.old hs.w_pos hQ1 (by
    have hQ10 : (0 : ℝ) < 1 + lv.Q ^ 10 := by positivity
    linarith only [hs.Hp_lt_Q10, hQ10]) hb (by linarith)
  -- Helper: `rectCutoff lv D.F ξ_c b s z` vanishes on an open neighborhood of `(s, z)` whenever `z ∉ closure(Ω_{ξ_c}(s))`:
  let H : ℝ → ℝ × ℝ → ℝ := fun s z =>
    rectCutoff lv D.F ξ_c b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2
  -- Extract the 3 smooth pieces of `o.W` from `ho.pieces`:
  obtain ⟨t0, te, ht0_pos, ht0_lt_te, hte_lt_T, _, _, _, hW_pieces, hres_bd⟩ := ho.pieces
  -- Core subinterval bound: for any `[a, b_end]` inside one of `Icc 0 t0`, `Icc t0 te`, `Icc te lv.T`:
  have hsub_bound : ∀ {a b_end : ℝ} (ha : a ∈ Icc 0 lv.T) (hb_end : b_end ∈ Icc 0 lv.T) (hab : a ≤ b_end)
      (hpiece : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10)))
      (hno_join : ∀ s ∈ Ioo a b_end, s ≠ t0 ∧ s ≠ te),
      (∫ z in cell, H b_end z) - (∫ z in cell, H a z) ≤
        ∫ s in a..b_end, (lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M)) := by
    intro a b_end ha hb_end hab hpiece hno_join
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hsub_T : Icc a b_end ⊆ Icc 0 lv.T := Icc_subset_Icc ha.1 hb_end.2
    -- Continuity of `(s, z) ↦ lv.chartInv D.F s z` on `Icc 0 T × univ`:
    have hF00 : ContinuousOn (fun s => D.F s 0 0) (Icc 0 lv.T) :=
      fun s hs' => (h.old.flow.entry hs' 0 0).continuousWithinAt
    have hF10 : ContinuousOn (fun s => D.F s 1 0) (Icc 0 lv.T) :=
      fun s hs' => (h.old.flow.entry hs' 1 0).continuousWithinAt
    have hB_cont : ContinuousOn (lv.Bstar D.F) (Icc 0 lv.T) :=
      fun s hs' => (lv_Bstar_hasDerivWithinAt h.old hs').continuousWithinAt
    have hfst : MapsTo (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc a b_end ×ˢ (univ : Set (ℝ × ℝ))) (Icc 0 lv.T) :=
      fun p hp => hsub_T hp.1
    have hci_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => lv.chartInv D.F p.1 p.2) (Icc a b_end ×ˢ univ) := by
      refine ContinuousOn.congr (f := fun p : ℝ × (ℝ × ℝ) =>
          ((D.F p.1 0 0 * p.2.1 + D.F p.1 1 0 * p.2.2) / lv.w,
           (-D.F p.1 1 0 * p.2.1 + D.F p.1 0 0 * p.2.2) / lv.w)) ?_ ?_
      · have f0 := hF00.comp continuousOn_fst hfst
        have f1 := hF10.comp continuousOn_fst hfst
        have z1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc a b_end ×ˢ univ) :=
          (continuous_fst.comp continuous_snd).continuousOn
        have z2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc a b_end ×ˢ univ) :=
          (continuous_snd.comp continuous_snd).continuousOn
        exact (((f0.mul z1).add (f1.mul z2)).div_const lv.w).prodMk
          (((f1.neg.mul z1).add (f0.mul z2)).div_const lv.w)
      · intro p hp; exact chartInv_eq lv (lv_pos h.old (hsub_T hp.1)) p.2
    -- Open neighborhood `U_open` of `{(s, z) | s ∈ Icc a b_end, chartInv D.F s z ∈ osqr (Rb/10)}`:
    -- On `Icc a b_end × cell`, `H` is `C¹` because `rectCutoff = 0` outside `{|X| ≤ ξ_c B_*, |Y| ≤ ξ_c} ⊆ osqr (Rb/10)`!
    let V_open : Set (ℝ × (ℝ × ℝ)) := {p | lv.chartInv D.F p.1 p.2 ∈ osqr (lv.Rb / 10)}
    have hK_cl_sub : ∀ s ∈ Icc a b_end, ∀ z,
        (|(lv.chartInv D.F s z).1| ≤ ξ_c * lv.Bstar D.F s ∧ |(lv.chartInv D.F s z).2| ≤ ξ_c) →
        lv.chartInv D.F s z ∈ osqr (lv.Rb / 10) := fun s hs' z hz =>
      h2D_osqr s (hsub_T hs') ⟨hz.1.trans (mul_le_mul_of_nonneg_right hξ_c_le (hBpos s (hsub_T hs')).le),
        hz.2.trans hξ_c_le⟩
    -- Define `Ht` using `fderivWithin` of `o.W` on `Icc a b_end × osqr (Rb/10)` (and `0` outside `V_open`):
    have hU_W : UniqueDiffOn ℝ (Icc a b_end ×ˢ osqr (lv.Rb / 10)) :=
      (uniqueDiffOn_Icc hlt).prod (isOpen_osqr _).uniqueDiffOn
    have hW_fd_cont : ContinuousOn
        (fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10)))
        (Icc a b_end ×ˢ osqr (lv.Rb / 10)) :=
      hpiece.continuousOn_fderivWithin hU_W le_rfl
    have hq_c1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => D.q x.1 x.2) (Icc 0 lv.T ×ˢ univ) :=
      h.tq.smooth.of_le (by simp)
    have hU_q : UniqueDiffOn ℝ (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) :=
      (uniqueDiffOn_Icc hs.T_pos).prod uniqueDiffOn_univ
    have hq_fd_cont : ContinuousOn
        (fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => D.q x.1 x.2) (Icc 0 lv.T ×ˢ univ))
        (Icc 0 lv.T ×ˢ univ) :=
      hq_c1.continuousOn_fderivWithin hU_q le_rfl
    -- Time derivative of `s ↦ chartInv D.F s z` (continuous on `Icc a b_end × univ`):
    let dci : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z =>
      ((2 * Frame.chi D.M D.F s * (lv.chartInv D.F s z).1 +
          Frame.bStar D.M D.F s * (lv.chartInv D.F s z).2, 0) -
        lv.chartInv D.F s (mulP (D.M s) z))
    have hdci_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => dci p.1 p.2) (Icc a b_end ×ˢ univ) := by
      have hM_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => mulP (D.M p.1) p.2) (Icc a b_end ×ˢ univ) := by
        have hM00 := h.old.cont.comp continuousOn_fst hfst
        have h00 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.M p.1 0 0) (Icc a b_end ×ˢ univ) :=
          (((continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2)) :
            Continuous fun A : Mat2 => A 0 0)).comp_continuousOn hM00
        have h01 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.M p.1 0 1) (Icc a b_end ×ˢ univ) :=
          (((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2)) :
            Continuous fun A : Mat2 => A 0 1)).comp_continuousOn hM00
        have h10 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.M p.1 1 0) (Icc a b_end ×ˢ univ) :=
          (((continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2)) :
            Continuous fun A : Mat2 => A 1 0)).comp_continuousOn hM00
        have h11 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => D.M p.1 1 1) (Icc a b_end ×ˢ univ) :=
          (((continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2)) :
            Continuous fun A : Mat2 => A 1 1)).comp_continuousOn hM00
        have z1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1) (Icc a b_end ×ˢ univ) :=
          (continuous_fst.comp continuous_snd).continuousOn
        have z2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.2) (Icc a b_end ×ˢ univ) :=
          (continuous_snd.comp continuous_snd).continuousOn
        exact ((h00.mul z1).add (h01.mul z2)).prodMk ((h10.mul z1).add (h11.mul z2))
      have hchi_cont : ContinuousOn (Frame.chi D.M D.F) (Icc 0 lv.T) :=
        frame_chi_continuousOn h.old
      have hbStar_cont : ContinuousOn (Frame.bStar D.M D.F) (Icc 0 lv.T) :=
        frame_bStar_continuousOn h.old
      have h1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
          2 * Frame.chi D.M D.F p.1 * (lv.chartInv D.F p.1 p.2).1 +
          Frame.bStar D.M D.F p.1 * (lv.chartInv D.F p.1 p.2).2) (Icc a b_end ×ˢ univ) :=
        ((continuousOn_const.mul (hchi_cont.comp continuousOn_fst hfst)).mul
          (continuous_fst.comp_continuousOn hci_cont)).add
        ((hbStar_cont.comp continuousOn_fst hfst).mul (continuous_snd.comp_continuousOn hci_cont))
      have h2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => lv.chartInv D.F p.1 (mulP (D.M p.1) p.2))
          (Icc a b_end ×ˢ univ) := by
        have h2' : ContinuousOn ((fun p : ℝ × (ℝ × ℝ) => lv.chartInv D.F p.1 p.2) ∘
            (fun p : ℝ × (ℝ × ℝ) => (p.1, mulP (D.M p.1) p.2))) (Icc a b_end ×ˢ univ) :=
          hci_cont.comp (continuousOn_fst.prodMk hM_cont) (fun _ hp => ⟨hp.1, mem_univ _⟩)
        exact h2'
      have h3 := (h1.prodMk (continuousOn_const (c := (0 : ℝ)))).sub h2
      exact h3
    -- `Ht`: exact time derivative of `H` on `Icc a b_end × cell`:
    let qt : ℝ → ℝ × ℝ → ℝ := fun s z =>
      fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => D.q x.1 x.2) (Icc 0 lv.T ×ˢ univ) (s, z) (1, (0, 0))
    let Wt : ℝ → ℝ × ℝ → ℝ := fun s z =>
      fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10))
        (s, lv.chartInv D.F s z) (1, dci s z)
    let Ht : ℝ → ℝ × ℝ → ℝ := fun s z =>
      dtα s z * (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 +
      rectCutoff lv D.F ξ_c b s z * (2 * (D.q s z - o.W s (lv.chartInv D.F s z)) * (qt s z - Wt s z))
    -- Helper: if `z` is outside `{|X| ≤ ξ_c B_*, |Y| ≤ ξ_c}`, then `rectCutoff = 0` and `dtα = 0` on a neighborhood in `Icc a b_end × cell`!
    have hzero_nbhd : ∀ p : ℝ × (ℝ × ℝ), p ∈ Icc a b_end ×ˢ cell →
        ¬(|(lv.chartInv D.F p.1 p.2).1| ≤ ξ_c * lv.Bstar D.F p.1 ∧ |(lv.chartInv D.F p.1 p.2).2| ≤ ξ_c) →
        ∀ᶠ q in 𝓝[Icc a b_end ×ˢ cell] p,
          rectCutoff lv D.F ξ_c b q.1 q.2 = 0 ∧ dtα q.1 q.2 = 0 ∧
          fderiv ℝ (rectCutoff lv D.F ξ_c b q.1) q.2 = 0 := by
      intro p hp hnot
      have hgt : ξ_c * lv.Bstar D.F p.1 < |(lv.chartInv D.F p.1 p.2).1| ∨
          ξ_c < |(lv.chartInv D.F p.1 p.2).2| := by
        by_contra hle; push Not at hle; exact hnot hle
      have hev_out : ∀ᶠ q in 𝓝[Icc a b_end ×ˢ cell] p,
          ξ_c * lv.Bstar D.F q.1 < |(lv.chartInv D.F q.1 q.2).1| ∨
          ξ_c < |(lv.chartInv D.F q.1 q.2).2| := by
        have hcX : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) =>
            |(lv.chartInv D.F q.1 q.2).1| - ξ_c * lv.Bstar D.F q.1) (Icc a b_end ×ˢ cell) p :=
          ((continuous_abs.comp continuous_fst).comp_continuousOn hci_cont |>.sub
            (continuousOn_const.mul (hB_cont.comp continuousOn_fst hfst))) p ⟨hp.1, mem_univ _⟩ |>.mono
            (prod_mono Subset.rfl (subset_univ _))
        have hcY : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => |(lv.chartInv D.F q.1 q.2).2|)
            (Icc a b_end ×ˢ cell) p :=
          ((continuous_abs.comp continuous_snd).comp_continuousOn hci_cont) p ⟨hp.1, mem_univ _⟩ |>.mono
            (prod_mono Subset.rfl (subset_univ _))
        rcases hgt with h1 | h2
        · filter_upwards [hcX.eventually (Ioi_mem_nhds (show 0 < _ by linarith))] with q hq
          exact Or.inl (by linarith)
        · filter_upwards [hcY.eventually (Ioi_mem_nhds h2)] with q hq
          exact Or.inr hq
      -- On an open set where `|X| > ξ_c B_*` or `|Y| > ξ_c`, `rectCutoff = 0` identically, so its spatial `fderiv` and time `dtα` are 0!
      filter_upwards [hev_out, self_mem_nhdsWithin] with q hq hq_mem
      have hqT : q.1 ∈ Icc 0 lv.T := hsub_T hq_mem.1
      have hqB : 0 < lv.Bstar D.F q.1 := hBpos q.1 hqT
      have hrc0 : rectCutoff lv D.F ξ_c b q.1 q.2 = 0 :=
        rectCutoff_eq_zero lv hb hqB (fun hmem => by
          rcases hq with h1 | h2
          · exact absurd hmem.1 (not_lt.mpr h1.le)
          · exact absurd hmem.2 (not_lt.mpr h2.le))
      have hsp0 : fderiv ℝ (rectCutoff lv D.F ξ_c b q.1) q.2 = 0 := by
        have hopen_sp : IsOpen {w : ℝ × ℝ |
            ξ_c * lv.Bstar D.F q.1 < |(lv.chartInv D.F q.1 w).1| ∨ ξ_c < |(lv.chartInv D.F q.1 w).2|} :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp (chartInvCLM lv D.F q.1).continuous))).union
            (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp (chartInvCLM lv D.F q.1).continuous)))
        have hev_sp : rectCutoff lv D.F ξ_c b q.1 =ᶠ[𝓝 q.2] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_sp.mem_nhds hq] with w hw
          exact rectCutoff_eq_zero lv hb hqB (fun hmem => by
            rcases hw with h1 | h2
            · exact absurd hmem.1 (not_lt.mpr h1.le)
            · exact absurd hmem.2 (not_lt.mpr h2.le))
        rw [hev_sp.fderiv_eq, (hasFDerivAt_const (0 : ℝ) q.2).fderiv]
      have hdt0 : dtα q.1 q.2 = 0 := by
        -- For `s ∈ Ioo 0 lv.T` near `q.1`, `rectCutoff s q.2 = 0`, so `dtα s q.2 = 0`; by continuity of `dtα`, `dtα q.1 q.2 = 0`!
        have hcont_t : ContinuousOn (fun s => dtα s q.2) (Icc 0 lv.T) :=
          hdtα_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', mem_univ _⟩
        have hcX_t : ContinuousOn (fun s => |(lv.chartInv D.F s q.2).1| - ξ_c * lv.Bstar D.F s) (Icc 0 lv.T) := by
          have hci_t : ContinuousOn (fun s => lv.chartInv D.F s q.2) (Icc 0 lv.T) := by
            refine ContinuousOn.congr (f := fun s =>
              ((D.F s 0 0 * q.2.1 + D.F s 1 0 * q.2.2) / lv.w,
               (-D.F s 1 0 * q.2.1 + D.F s 0 0 * q.2.2) / lv.w)) ?_ ?_
            · exact (((hF00.mul continuousOn_const).add (hF10.mul continuousOn_const)).div_const lv.w).prodMk
                (((hF10.neg.mul continuousOn_const).add (hF00.mul continuousOn_const)).div_const lv.w)
            · intro s hs'; exact chartInv_eq lv (lv_pos h.old hs') q.2
          exact ((continuous_abs.comp continuous_fst).comp_continuousOn hci_t).sub (continuousOn_const.mul hB_cont)
        have hcY_t : ContinuousOn (fun s => |(lv.chartInv D.F s q.2).2|) (Icc 0 lv.T) := by
          have hci_t : ContinuousOn (fun s => lv.chartInv D.F s q.2) (Icc 0 lv.T) := by
            refine ContinuousOn.congr (f := fun s =>
              ((D.F s 0 0 * q.2.1 + D.F s 1 0 * q.2.2) / lv.w,
               (-D.F s 1 0 * q.2.1 + D.F s 0 0 * q.2.2) / lv.w)) ?_ ?_
            · exact (((hF00.mul continuousOn_const).add (hF10.mul continuousOn_const)).div_const lv.w).prodMk
                (((hF10.neg.mul continuousOn_const).add (hF00.mul continuousOn_const)).div_const lv.w)
            · intro s hs'; exact chartInv_eq lv (lv_pos h.old hs') q.2
          exact (continuous_abs.comp continuous_snd).comp_continuousOn hci_t
        have hev_t : ∀ᶠ s in 𝓝[Icc 0 lv.T] q.1,
            ξ_c * lv.Bstar D.F s < |(lv.chartInv D.F s q.2).1| ∨ ξ_c < |(lv.chartInv D.F s q.2).2| := by
          rcases hq with h1 | h2
          · filter_upwards [(hcX_t q.1 hqT).eventually (Ioi_mem_nhds (show 0 < _ by linarith))] with s hs'
            exact Or.inl (by linarith)
          · filter_upwards [(hcY_t q.1 hqT).eventually (Ioi_mem_nhds h2)] with s hs'
            exact Or.inr hs'
        rw [eventually_nhdsWithin_iff] at hev_t
        obtain ⟨δt, hδt_pos, hδt⟩ := Metric.eventually_nhds_iff.mp hev_t
        -- Pick a sequence in `Ioo 0 lv.T` converging to `q.1`:
        have hzero_Ioo : ∀ s ∈ Ioo 0 lv.T, dist s q.1 < δt → dtα s q.2 = 0 := by
          intro s hs_oo hs_dist
          have hev_s : (fun r => rectCutoff lv D.F ξ_c b r q.2) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [Filter.inter_mem (Ioo_mem_nhds hs_oo.1 hs_oo.2)
              (Metric.isOpen_ball.mem_nhds hs_dist)] with r hr
            have hout := hδt hr.2 (Ioo_subset_Icc_self hr.1)
            exact rectCutoff_eq_zero lv hb (hBpos r (Ioo_subset_Icc_self hr.1)) (fun hmem => by
              rcases hout with h1 | h2
              · exact absurd hmem.1 (not_lt.mpr h1.le)
              · exact absurd hmem.2 (not_lt.mpr h2.le))
          have hd0 : HasDerivAt (fun r => rectCutoff lv D.F ξ_c b r q.2) 0 s :=
            (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_s
          exact (hdtα_deriv s hs_oo q.2).unique hd0
        -- Take limit along `s ∈ Ioo 0 T` approaching `q.1`:
        have hmem_cl : q.1 ∈ closure (Ioo 0 lv.T ∩ Metric.ball q.1 δt) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          let η := min (ε / 2) (min (δt / 2) (lv.T / 4))
          have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by linarith [hs.T_pos]))
          by_cases hmid : q.1 < lv.T / 2
          · refine ⟨q.1 + η, ⟨⟨by linarith [hqT.1], by
                have : η ≤ lv.T / 4 := (min_le_right _ _).trans (min_le_right _ _)
                linarith⟩, by
                rw [Metric.mem_ball, Real.dist_eq, show q.1 + η - q.1 = η by ring, abs_of_pos hη]
                exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)⟩, by
              rw [Real.dist_eq, show q.1 - (q.1 + η) = -η by ring, abs_neg, abs_of_pos hη]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
          · push Not at hmid
            refine ⟨q.1 - η, ⟨⟨by
                have : η ≤ lv.T / 4 := (min_le_right _ _).trans (min_le_right _ _)
                linarith, by linarith [hqT.2]⟩, by
                rw [Metric.mem_ball, Real.dist_eq, show q.1 - η - q.1 = -η by ring, abs_neg, abs_of_pos hη]
                exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)⟩, by
              rw [Real.dist_eq, show q.1 - (q.1 - η) = η by ring, abs_of_pos hη]
              exact lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
        have htend : Tendsto (fun s => dtα s q.2) (𝓝[Ioo 0 lv.T ∩ Metric.ball q.1 δt] q.1) (𝓝 (dtα q.1 q.2)) :=
          (hcont_t q.1 hqT).mono (fun s hs' => Ioo_subset_Icc_self hs'.1)
        have htend0 : Tendsto (fun s => dtα s q.2) (𝓝[Ioo 0 lv.T ∩ Metric.ball q.1 δt] q.1) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs'
            exact (hzero_Ioo s hs'.1 hs'.2).symm)
        have : (𝓝[Ioo 0 lv.T ∩ Metric.ball q.1 δt] q.1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        exact tendsto_nhds_unique htend htend0
      exact ⟨hrc0, hdt0, hsp0⟩
    -- Check the 7 hypotheses of `integral_material_deriv` for `H` on `Icc a b_end × cell`:
    have hH_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) (Icc a b_end ×ˢ cell) := by
      intro p hp
      by_cases hcl : |(lv.chartInv D.F p.1 p.2).1| ≤ ξ_c * lv.Bstar D.F p.1 ∧ |(lv.chartInv D.F p.1 p.2).2| ≤ ξ_c
      · have hW_in : lv.chartInv D.F p.1 p.2 ∈ osqr (lv.Rb / 10) := hK_cl_sub p.1 hp.1 p.2 hcl
        have hW_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => o.W q.1 (lv.chartInv D.F q.1 q.2))
            (Icc a b_end ×ˢ cell) p := by
          have h1 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => (q.1, lv.chartInv D.F q.1 q.2))
              (Icc a b_end ×ˢ cell) p :=
            continuousWithinAt_fst.prodMk ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _)))
          have h2 : ContinuousWithinAt (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2)
              (Icc a b_end ×ˢ osqr (lv.Rb / 10)) (p.1, lv.chartInv D.F p.1 p.2) :=
            hpiece.continuousOn (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩
          have hmap : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q.1, lv.chartInv D.F q.1 q.2))
              (𝓝[Icc a b_end ×ˢ cell] p) (𝓝[Icc a b_end ×ˢ osqr (lv.Rb / 10)] (p.1, lv.chartInv D.F p.1 p.2)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨h1, ?_⟩
            have h1_osqr := ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))).eventually
              ((isOpen_osqr _).mem_nhds hW_in)
            filter_upwards [self_mem_nhdsWithin, h1_osqr] with q hq1 hq2
            exact ⟨hq1.1, hq2⟩
          exact Filter.Tendsto.comp h2 hmap
        have hq_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => D.q q.1 q.2) (Icc a b_end ×ˢ cell) p :=
          (h.tq.smooth.continuousOn p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        have hα_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => rectCutoff lv D.F ξ_c b q.1 q.2)
            (Icc a b_end ×ˢ cell) p :=
          (hα_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        exact hα_c.mul ((hq_c.sub hW_c).pow 2)
      · have hev := hzero_nbhd p hp hcl
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev] with q hq; simp [H, hq.1]
        · have h0 := (hev.self_of_nhdsWithin hp).1; simp [H, h0]
    have hHt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Ht p.1 p.2) (Icc a b_end ×ˢ cell) := by
      intro p hp
      by_cases hcl : |(lv.chartInv D.F p.1 p.2).1| ≤ ξ_c * lv.Bstar D.F p.1 ∧ |(lv.chartInv D.F p.1 p.2).2| ≤ ξ_c
      · have hW_in : lv.chartInv D.F p.1 p.2 ∈ osqr (lv.Rb / 10) := hK_cl_sub p.1 hp.1 p.2 hcl
        have hmap : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q.1, lv.chartInv D.F q.1 q.2))
            (𝓝[Icc a b_end ×ˢ cell] p) (𝓝[Icc a b_end ×ˢ osqr (lv.Rb / 10)] (p.1, lv.chartInv D.F p.1 p.2)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨continuousWithinAt_fst.prodMk
            ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _))), ?_⟩
          have h1_osqr := ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))).eventually
            ((isOpen_osqr _).mem_nhds hW_in)
          filter_upwards [self_mem_nhdsWithin, h1_osqr] with q hq1 hq2
          exact ⟨hq1.1, hq2⟩
        have hW_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => o.W q.1 (lv.chartInv D.F q.1 q.2))
            (Icc a b_end ×ˢ cell) p :=
          Filter.Tendsto.comp (hpiece.continuousOn (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩) hmap
        have hWt_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => Wt q.1 q.2) (Icc a b_end ×ˢ cell) p := by
          have hf1 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) =>
              fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10))
                (q.1, lv.chartInv D.F q.1 q.2)) (Icc a b_end ×ˢ cell) p :=
            Filter.Tendsto.comp (hW_fd_cont (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩) hmap
          have hv1 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => ((1 : ℝ), dci q.1 q.2))
              (Icc a b_end ×ˢ cell) p :=
            continuousWithinAt_const.prodMk ((hdci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _)))
          exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × (ℝ × ℝ)) (F := ℝ)).continuous.continuousAt.comp_continuousWithinAt
            (hf1.prodMk hv1)
        have hq_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => D.q q.1 q.2) (Icc a b_end ×ˢ cell) p :=
          (h.tq.smooth.continuousOn p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        have hqt_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => qt q.1 q.2) (Icc a b_end ×ˢ cell) p :=
          (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hq_fd_cont)
            p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        have hα_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => rectCutoff lv D.F ξ_c b q.1 q.2)
            (Icc a b_end ×ˢ cell) p :=
          (hα_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        have hdtα_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => dtα q.1 q.2) (Icc a b_end ×ˢ cell) p :=
          (hdtα_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ _))
        exact (hdtα_c.mul ((hq_c.sub hW_c).pow 2)).add
          (hα_c.mul ((continuousWithinAt_const.mul (hq_c.sub hW_c)).mul (hqt_c.sub hWt_c)))
      · have hev := hzero_nbhd p hp hcl
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev] with q hq; simp [Ht, hq.1, hq.2.1]
        · have h0 := hev.self_of_nhdsWithin hp; simp [Ht, h0.1, h0.2.1]
    have hH_sp : ∀ s ∈ Icc a b_end, ContDiff ℝ 1 (H s) := by
      intro s hs'
      have hsT := hsub_T hs'
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hcl : |(lv.chartInv D.F s z).1| ≤ ξ_c * lv.Bstar D.F s ∧ |(lv.chartInv D.F s z).2| ≤ ξ_c
      · have hW_in : lv.chartInv D.F s z ∈ osqr (lv.Rb / 10) := hK_cl_sub s hs' z hcl
        have hWs_c1 : ContDiffOn ℝ 1 (o.W s) (osqr (lv.Rb / 10)) :=
          hpiece.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hs', hp⟩
        have hW_at : ContDiffAt ℝ 1 (fun w => o.W s (lv.chartInv D.F s w)) z :=
          (hWs_c1.contDiffAt ((isOpen_osqr _).mem_nhds hW_in)).comp z (chartInvCLM lv D.F s).contDiff.contDiffAt
        have hq_at : ContDiffAt ℝ 1 (D.q s) z := ((h.tq.contDiff_slice hsT).of_le (by simp)).contDiffAt
        have hα_at : ContDiffAt ℝ 1 (rectCutoff lv D.F ξ_c b s) z :=
          ((rectCutoff_contDiff_space lv hb (by linarith) (hBpos s hsT).le).of_le (by simp)).contDiffAt
        exact hα_at.mul ((hq_at.sub hW_at).pow 2)
      · have hgt : ξ_c * lv.Bstar D.F s < |(lv.chartInv D.F s z).1| ∨ ξ_c < |(lv.chartInv D.F s z).2| := by
          by_contra hle; push Not at hle; exact hcl hle
        have hopen_sp : IsOpen {w : ℝ × ℝ |
            ξ_c * lv.Bstar D.F s < |(lv.chartInv D.F s w).1| ∨ ξ_c < |(lv.chartInv D.F s w).2|} :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp (chartInvCLM lv D.F s).continuous))).union
            (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp (chartInvCLM lv D.F s).continuous)))
        have hev0 : H s =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_sp.mem_nhds hgt] with w hw
          have h0 := rectCutoff_eq_zero lv hb (hBpos s hsT) (fun hmem => by
            rcases hw with h1 | h2
            · exact absurd hmem.1 (not_lt.mpr h1.le)
            · exact absurd hmem.2 (not_lt.mpr h2.le))
          simp [H, h0]
        exact contDiffAt_const.congr_of_eventuallyEq hev0
    have hH_fd_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (H p.1) p.2) (Icc a b_end ×ˢ cell) := by
      -- On `Icc a b_end × cell`, `fderiv ℝ (H s) z` equals the product-rule formula whenever `chartInv ∈ osqr (Rb/10)` and `0` outside!
      let e11 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      let e12 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      let e21 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      let e22 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hci_clm_cont : ContinuousOn (chartInvCLM lv D.F) (Icc 0 lv.T) := by
        -- `chartInvCLM` is a linear combination of `e11, e12, e21, e22` with continuous coefficients:
        refine ContinuousOn.congr (f := fun s =>
            ((D.F s 0 0 / lv.w) • e11 + (D.F s 1 0 / lv.w) • e12) +
            ((-D.F s 1 0 / lv.w) • e21 + (D.F s 0 0 / lv.w) • e22)) ?_ ?_
        · exact (((hF00.div_const lv.w).smul continuousOn_const).add
            ((hF10.div_const lv.w).smul continuousOn_const)).add
            (((hF10.neg.div_const lv.w).smul continuousOn_const).add
              ((hF00.div_const lv.w).smul continuousOn_const))
        · intro s hs'
          refine ContinuousLinearMap.ext fun z => ?_
          ext <;> simp [chartInvCLM_apply, chartInv_eq lv (lv_pos h.old hs') z, e11, e12, e21, e22] <;> ring
      intro p hp
      by_cases hcl : |(lv.chartInv D.F p.1 p.2).1| ≤ ξ_c * lv.Bstar D.F p.1 ∧ |(lv.chartInv D.F p.1 p.2).2| ≤ ξ_c
      · have hW_in : lv.chartInv D.F p.1 p.2 ∈ osqr (lv.Rb / 10) := hK_cl_sub p.1 hp.1 p.2 hcl
        have h1_osqr := ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ cell))).eventually
          ((isOpen_osqr _).mem_nhds hW_in)
        have hmap : Tendsto (fun q : ℝ × (ℝ × ℝ) => (q.1, lv.chartInv D.F q.1 q.2))
            (𝓝[Icc a b_end ×ˢ cell] p) (𝓝[Icc a b_end ×ˢ osqr (lv.Rb / 10)] (p.1, lv.chartInv D.F p.1 p.2)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨continuousWithinAt_fst.prodMk
            ((hci_cont p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _))), ?_⟩
          filter_upwards [self_mem_nhdsWithin, h1_osqr] with q hq1 hq2; exact ⟨hq1.1, hq2⟩
        let fW_sp : ℝ × (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ) := fun q =>
          ((fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10))
            (q.1, lv.chartInv D.F q.1 q.2)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).comp
            (chartInvCLM lv D.F q.1)
        let fq_sp : ℝ × (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ) := fun q =>
          (fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => D.q x.1 x.2) (Icc 0 lv.T ×ˢ univ) q).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
        have heq_fd : ∀ q ∈ Icc a b_end ×ˢ cell, lv.chartInv D.F q.1 q.2 ∈ osqr (lv.Rb / 10) →
            fderiv ℝ (H q.1) q.2 =
              ((D.q q.1 q.2 - o.W q.1 (lv.chartInv D.F q.1 q.2)) ^ 2) •
                fderiv ℝ (rectCutoff lv D.F ξ_c b q.1) q.2 +
              (rectCutoff lv D.F ξ_c b q.1 q.2 * (2 * (D.q q.1 q.2 - o.W q.1 (lv.chartInv D.F q.1 q.2)))) •
                (fq_sp q - fW_sp q) := by
          intro q hq hqin
          have hqT := hsub_T hq.1
          have hα_d : HasFDerivAt (rectCutoff lv D.F ξ_c b q.1) (fderiv ℝ (rectCutoff lv D.F ξ_c b q.1) q.2) q.2 :=
            ((rectCutoff_contDiff_space (ξ := ξ_c) lv hb (by linarith only [hb, h2b]) (hBpos q.1 hqT).le).differentiable (by simp) q.2).hasFDerivAt
          have hq_d : HasFDerivAt (D.q q.1) (fq_sp q) q.2 := by
            have h1 := (hq_c1.differentiableOn one_ne_zero q ⟨hqT, mem_univ _⟩).hasFDerivWithinAt
            have hinj : HasFDerivWithinAt (fun w : ℝ × ℝ => (q.1, w)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
                univ q.2 := ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt
            have hcomp := h1.comp q.2 hinj (show MapsTo (fun w : ℝ × ℝ => (q.1, w)) univ (Icc 0 lv.T ×ˢ univ) from fun w _ => ⟨hqT, mem_univ w⟩)
            exact hcomp.hasFDerivAt Filter.univ_mem
          have hW_d : HasFDerivAt (fun w => o.W q.1 (lv.chartInv D.F q.1 w)) (fW_sp q) q.2 := by
            have h1 := (hpiece.differentiableOn one_ne_zero (q.1, lv.chartInv D.F q.1 q.2) ⟨hq.1, hqin⟩).hasFDerivWithinAt
            have hopen : IsOpen (lv.chartInv D.F q.1 ⁻¹' osqr (lv.Rb / 10)) :=
              (isOpen_osqr _).preimage (chartInvCLM lv D.F q.1).continuous
            have hinj : HasFDerivWithinAt (fun w : ℝ × ℝ => (q.1, lv.chartInv D.F q.1 w))
                ((ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (chartInvCLM lv D.F q.1))
                (lv.chartInv D.F q.1 ⁻¹' osqr (lv.Rb / 10)) q.2 :=
              (((hasFDerivAt_const q.1 (lv.chartInv D.F q.1 q.2)).prodMk (hasFDerivAt_id _)).comp q.2
                (chartInv_hasFDerivAt lv D.F q.1 q.2)).hasFDerivWithinAt
            have hcomp := h1.comp q.2 hinj
              (show MapsTo (fun w : ℝ × ℝ => (q.1, lv.chartInv D.F q.1 w))
                (lv.chartInv D.F q.1 ⁻¹' osqr (lv.Rb / 10)) (Icc a b_end ×ˢ osqr (lv.Rb / 10)) from fun w hw => ⟨hq.1, hw⟩)
            have hcomp' := hcomp.hasFDerivAt (hopen.mem_nhds hqin)
            have hcomp'' : HasFDerivAt (fun w => o.W q.1 (lv.chartInv D.F q.1 w)) _ q.2 := hcomp'
            convert hcomp'' using 1
            exact ContinuousLinearMap.ext fun v => by simp [fW_sp]
          have hsq_d : HasFDerivAt (fun w => (D.q q.1 w - o.W q.1 (lv.chartInv D.F q.1 w)) ^ 2)
              ((2 * (D.q q.1 q.2 - o.W q.1 (lv.chartInv D.F q.1 q.2))) • (fq_sp q - fW_sp q)) q.2 := by
            have hsub := hq_d.sub hW_d
            have hpow := hsub.pow 2
            convert hpow using 1
            exact ContinuousLinearMap.ext fun v => by simp
          have hmul := hα_d.mul hsq_d
          have hHeq : H q.1 = (rectCutoff lv D.F ξ_c b q.1 * fun w => (D.q q.1 w - o.W q.1 (lv.chartInv D.F q.1 w)) ^ 2) := rfl
          rw [hHeq, hmul.fderiv]
          exact ContinuousLinearMap.ext fun v => by simp; ring
        -- RHS is continuous at `p` within `Icc a b_end × cell`:
        have hW_c : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => o.W q.1 (lv.chartInv D.F q.1 q.2))
            (Icc a b_end ×ˢ cell) p :=
          Filter.Tendsto.comp (hpiece.continuousOn (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩) hmap
        have hq_c := (h.tq.smooth.continuousOn p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ cell))
        have hα_c := (hα_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ cell))
        have hαfd_c := (hα_fderiv_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ cell))
        have hfq_c : ContinuousWithinAt fq_sp (Icc a b_end ×ˢ cell) p := by
          have h1 := (hq_fd_cont p ⟨hsub_T hp.1, mem_univ _⟩).mono (prod_mono hsub_T (subset_univ cell))
          exact (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ |>.flip
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.continuousAt.comp_continuousWithinAt h1
        have hfW_c : ContinuousWithinAt fW_sp (Icc a b_end ×ˢ cell) p := by
          have h1 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) =>
              fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10))
                (q.1, lv.chartInv D.F q.1 q.2)) (Icc a b_end ×ˢ cell) p :=
            Filter.Tendsto.comp (hW_fd_cont (p.1, lv.chartInv D.F p.1 p.2) ⟨hp.1, hW_in⟩) hmap
          have h2 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) =>
              (fderivWithin ℝ (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc a b_end ×ˢ osqr (lv.Rb / 10))
                (q.1, lv.chartInv D.F q.1 q.2)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
              (Icc a b_end ×ˢ cell) p :=
            (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ |>.flip
              (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.continuousAt.comp_continuousWithinAt h1
          have h3 : ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) => chartInvCLM lv D.F q.1) (Icc a b_end ×ˢ cell) p :=
            (hci_clm_cont.comp continuousOn_fst hfst p ⟨hp.1, mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _))
          exact h2.clm_comp h3
        have hrhs_c := (((hq_c.sub hW_c).pow 2).smul hαfd_c).add
          ((hα_c.mul ((continuousWithinAt_const (b := (2 : ℝ))).mul (hq_c.sub hW_c))).smul (hfq_c.sub hfW_c))
        refine hrhs_c.congr_of_eventuallyEq ?_ (heq_fd p hp hW_in)
        filter_upwards [self_mem_nhdsWithin, h1_osqr] with q hq1 hq2
        exact heq_fd q hq1 hq2
      · have hev := hzero_nbhd p hp hcl
        refine (continuousWithinAt_const (b := (0 : (ℝ × ℝ) →L[ℝ] ℝ))).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hev, self_mem_nhdsWithin] with q hq hq_mem
          have hqT := hsub_T hq_mem.1
          have hnot_in : ¬(|(lv.chartInv D.F q.1 q.2).1| ≤ ξ_c * lv.Bstar D.F q.1 ∧ |(lv.chartInv D.F q.1 q.2).2| ≤ ξ_c) →
              fderiv ℝ (H q.1) q.2 = 0 := fun hnotq => by
            have hgt : ξ_c * lv.Bstar D.F q.1 < |(lv.chartInv D.F q.1 q.2).1| ∨
                ξ_c < |(lv.chartInv D.F q.1 q.2).2| := by
              by_contra hle; push Not at hle; exact hnotq hle
            have hopen_sp : IsOpen {w : ℝ × ℝ |
                ξ_c * lv.Bstar D.F q.1 < |(lv.chartInv D.F q.1 w).1| ∨ ξ_c < |(lv.chartInv D.F q.1 w).2|} :=
              (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp (chartInvCLM lv D.F q.1).continuous))).union
                (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp (chartInvCLM lv D.F q.1).continuous)))
            have hev0 : H q.1 =ᶠ[𝓝 q.2] fun _ => (0 : ℝ) := by
              filter_upwards [hopen_sp.mem_nhds hgt] with w hw
              have h0 := rectCutoff_eq_zero lv hb (hBpos q.1 hqT) (fun hmem => by
                rcases hw with h1 | h2
                · exact absurd hmem.1 (not_lt.mpr h1.le)
                · exact absurd hmem.2 (not_lt.mpr h2.le))
              simp [H, h0]
            rw [hev0.fderiv_eq, (hasFDerivAt_const (0 : ℝ) q.2).fderiv]
          -- Wait: `hev` already guarantees `rectCutoff = 0` on a neighborhood in `Icc a b_end × cell` — even better,
          -- just use the same `hev_out` open condition directly:
          by_cases hclq : |(lv.chartInv D.F q.1 q.2).1| ≤ ξ_c * lv.Bstar D.F q.1 ∧ |(lv.chartInv D.F q.1 q.2).2| ≤ ξ_c
          · -- Cannot happen on a smaller neighborhood, OR simply use `hq.1` & `hq.2.2`!
            have hq_in : lv.chartInv D.F q.1 q.2 ∈ osqr (lv.Rb / 10) := hK_cl_sub q.1 hq_mem.1 q.2 hclq
            have hWs_c1 : ContDiffOn ℝ 1 (o.W q.1) (osqr (lv.Rb / 10)) :=
              hpiece.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨hq_mem.1, hx⟩
            have hW_at : DifferentiableAt ℝ (fun w => o.W q.1 (lv.chartInv D.F q.1 w)) q.2 :=
              ((hWs_c1.contDiffAt ((isOpen_osqr _).mem_nhds hq_in)).comp q.2
                (chartInvCLM lv D.F q.1).contDiff.contDiffAt).differentiableAt one_ne_zero
            have hq_at : DifferentiableAt ℝ (D.q q.1) q.2 := (h.tq.contDiff_slice hqT).differentiable (by simp) q.2
            have hα_at : DifferentiableAt ℝ (rectCutoff lv D.F ξ_c b q.1) q.2 :=
              (rectCutoff_contDiff_space (ξ := ξ_c) lv hb (by linarith only [hb, h2b]) (hBpos q.1 hqT).le).differentiable (by simp) q.2
            have hmul := hα_at.hasFDerivAt.mul ((hq_at.sub hW_at).pow 2).hasFDerivAt
            have hHeq : H q.1 = (rectCutoff lv D.F ξ_c b q.1 * (D.q q.1 - fun w => o.W q.1 (lv.chartInv D.F q.1 w)) ^ 2) := rfl
            rw [hHeq, hmul.fderiv, hq.1, hq.2.2]
            simp
          · exact hnot_in hclq
        · have hgt : ξ_c * lv.Bstar D.F p.1 < |(lv.chartInv D.F p.1 p.2).1| ∨
              ξ_c < |(lv.chartInv D.F p.1 p.2).2| := by
            by_contra hle; push Not at hle; exact hcl hle
          have hopen_sp : IsOpen {w : ℝ × ℝ |
              ξ_c * lv.Bstar D.F p.1 < |(lv.chartInv D.F p.1 w).1| ∨ ξ_c < |(lv.chartInv D.F p.1 w).2|} :=
            (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp (chartInvCLM lv D.F p.1).continuous))).union
              (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp (chartInvCLM lv D.F p.1).continuous)))
          have hev0 : H p.1 =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_sp.mem_nhds hgt] with w hw
            have h0 := rectCutoff_eq_zero lv hb (hBpos p.1 (hsub_T hp.1)) (fun hmem => by
              rcases hw with h1 | h2
              · exact absurd hmem.1 (not_lt.mpr h1.le)
              · exact absurd hmem.2 (not_lt.mpr h2.le))
            simp [H, h0]
          rw [hev0.fderiv_eq, (hasFDerivAt_const (0 : ℝ) p.2).fderiv]
    have hH_dt : ∀ s ∈ Ioo a b_end, ∀ z ∈ cell, HasDerivAt (fun r => H r z) (Ht s z) s := by
      intro s hs_oo z hz
      have hsI : s ∈ Icc a b_end := Ioo_subset_Icc_self hs_oo
      have hsT : s ∈ Icc 0 lv.T := hsub_T hsI
      have hsT_oo : s ∈ Ioo 0 lv.T := ⟨ha.1.trans_lt hs_oo.1, hs_oo.2.trans_le hb_end.2⟩
      by_cases hcl : |(lv.chartInv D.F s z).1| ≤ ξ_c * lv.Bstar D.F s ∧ |(lv.chartInv D.F s z).2| ≤ ξ_c
      · have hW_in : lv.chartInv D.F s z ∈ osqr (lv.Rb / 10) := hK_cl_sub s hsI z hcl
        have hα_d := hdtα_deriv s hsT_oo z
        have hq_d : HasDerivAt (fun r => D.q r z) (qt s z) s := by
          have h1 := (hq_c1.differentiableOn one_ne_zero (s, z) ⟨hsT, mem_univ _⟩).hasFDerivWithinAt
          have h1' := h1.hasFDerivAt (prod_mem_nhds (Icc_mem_nhds hsT_oo.1 hsT_oo.2) Filter.univ_mem)
          exact h1'.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
        have hW_d : HasDerivAt (fun r => o.W r (lv.chartInv D.F r z)) (Wt s z) s := by
          have hnhds : Icc a b_end ×ˢ osqr (lv.Rb / 10) ∈ 𝓝 (s, lv.chartInv D.F s z) :=
            prod_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2) ((isOpen_osqr _).mem_nhds hW_in)
          have h1 := ((hpiece.differentiableOn one_ne_zero (s, lv.chartInv D.F s z)
            ⟨hsI, hW_in⟩).hasFDerivWithinAt).hasFDerivAt hnhds
          have hci_d : HasDerivAt (fun r => lv.chartInv D.F r z) (dci s z) s := by
            have hc := hasDerivWithinAt_chartInv_comp lv h.old.flow h.old.trace hs.w_pos.ne'
              (s := Icc 0 lv.T) Subset.rfl hsT (γ := fun _ => z) (r := -mulP (D.M s) z)
              (by rw [add_neg_cancel]; exact hasDerivWithinAt_const s (Icc 0 lv.T) z)
            have hda := hc.hasDerivAt (Icc_mem_nhds hsT_oo.1 hsT_oo.2)
            convert hda using 1
            ext <;> simp only [dci, Level.chartInv, mulP_neg, smul_neg, Prod.fst_sub, Prod.snd_sub,
              Prod.fst_neg, Prod.snd_neg] <;> ring
          have hW_d0 := h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hci_d)
          exact hW_d0
        have hsq_d : HasDerivAt (fun r => (D.q r z - o.W r (lv.chartInv D.F r z)) ^ 2)
            (2 * (D.q s z - o.W s (lv.chartInv D.F s z)) * (qt s z - Wt s z)) s := by
          have h1 := (hq_d.sub hW_d).pow 2
          convert h1 using 1; simp only [Pi.sub_apply]; ring
        have hmul := hα_d.mul hsq_d
        have hmul_eq : dtα s z * (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 +
            rectCutoff lv D.F ξ_c b s z * (2 * (D.q s z - o.W s (lv.chartInv D.F s z)) * (qt s z - Wt s z)) =
            Ht s z := rfl
        rw [← hmul_eq]
        exact hmul
      · have hev := hzero_nbhd (s, z) ⟨hsI, hz⟩ hcl
        have h0 := hev.self_of_nhdsWithin ⟨hsI, hz⟩
        have hev_t : (fun r => H r z) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          have hmap : Tendsto (fun r => (r, z)) (𝓝 s) (𝓝[Icc a b_end ×ˢ cell] (s, z)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨(continuous_id.prodMk continuous_const).continuousAt, ?_⟩
            filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with r hr; exact ⟨Ioo_subset_Icc_self hr, hz⟩
          filter_upwards [hmap.eventually hev] with r hr; simp [H, hr.1]
        have hHt0 : Ht s z = 0 := by simp [Ht, h0.1, h0.2.1]
        rw [hHt0]
        exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_t
    have hbdy : ∀ s ∈ Ioo a b_end, ∀ z, (|z.1| = π ∨ |z.2| = π) → H s z = 0 := fun s hs_oo z hz => by
      have hsT := hsub_T (Ioo_subset_Icc_self hs_oo)
      have hnot : z ∉ lv.OmegaPhys D.F s ξ_c := fun hmem =>
        h2D_bdy_zero s hsT z hz ⟨hmem.1.trans_le (mul_le_mul_of_nonneg_right hξ_c_le (hBpos s hsT).le),
          hmem.2.trans_le hξ_c_le⟩
      simp [H, rectCutoff_eq_zero lv hb (hBpos s hsT) hnot]
    have hid := integral_material_deriv hu_sm hu_div ha hb_end hab
      hH_cont hHt_cont hH_sp hH_fd_cont hH_dt
      (fun s hs_oo y _ => ⟨hbdy s hs_oo (π, y) (Or.inl (abs_of_pos pi_pos)),
        hbdy s hs_oo (-π, y) (Or.inl (by rw [abs_neg, abs_of_pos pi_pos]))⟩)
      (fun s hs_oo x _ => ⟨hbdy s hs_oo (x, π) (Or.inr (abs_of_pos pi_pos)),
        hbdy s hs_oo (x, -π) (Or.inr (by rw [abs_neg, abs_of_pos pi_pos]))⟩)
    rw [hid]
    -- Bound the spatial integral for each `s ∈ Ioo a b_end`!
    have hsp_bound : ∀ s ∈ Ioo a b_end,
        ∫ z in cell, (Ht s z + fderiv ℝ (H s) z (D.u s z)) ≤
          lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M) := by
      intro s hs_oo
      have hsI : s ∈ Icc a b_end := Ioo_subset_Icc_self hs_oo
      have hsT : s ∈ Icc 0 lv.T := hsub_T hsI
      have hsT_oo : s ∈ Ioo 0 lv.T := ⟨ha.1.trans_lt hs_oo.1, hs_oo.2.trans_le hb_end.2⟩
      have hpos := lv_pos h.old hsT
      have hδ := lv_delta_pos h.old hs.w_pos hsT
      have hB1s := hB1 s hsT
      have hBps := hBpos s hsT
      -- Compute `Ht s z + fderiv (H s) z (D.u s z)` pointwise on `cell`:
      have hmat_pt : ∀ z ∈ cell,
          Ht s z + fderiv ℝ (H s) z (D.u s z) =
            (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) *
              (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2 -
            2 * rectCutoff lv D.F ξ_c b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) *
              (stripResidual ϱ lv hi o s (lv.chartInv D.F s z) +
                fderiv ℝ (o.W s) (lv.chartInv D.F s z) (uDiffXY ϱ lv D hi o s (lv.chartInv D.F s z))) := by
        intro z hz
        by_cases hcl : |(lv.chartInv D.F s z).1| ≤ ξ_c * lv.Bstar D.F s ∧ |(lv.chartInv D.F s z).2| ≤ ξ_c
        · have hW_in : lv.chartInv D.F s z ∈ osqr (lv.Rb / 10) := hK_cl_sub s hsI z hcl
          obtain ⟨hW_dt, hW_sp, hW_sum⟩ := W_phys_material_deriv (ϱ := ϱ) h.old hs.w_pos
            hM_eq_hi hF_eq_hi ha hb_end hpiece hs_oo hW_in
          have hWt_eq : Wt s z = deriv (fun r => o.W r (lv.chartInv D.F s z)) s +
              fderiv ℝ (o.W s) (lv.chartInv D.F s z)
                ((2 * Frame.chi D.M D.F s * (lv.chartInv D.F s z).1 +
                  Frame.bStar D.M D.F s * (lv.chartInv D.F s z).2, 0) -
                  lv.chartInv D.F s (mulP (D.M s) z)) := by
            have hnhds : Icc a b_end ×ˢ osqr (lv.Rb / 10) ∈ 𝓝 (s, lv.chartInv D.F s z) :=
              prod_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2) ((isOpen_osqr _).mem_nhds hW_in)
            have h1 := ((hpiece.differentiableOn one_ne_zero (s, lv.chartInv D.F s z)
              ⟨hsI, hW_in⟩).hasFDerivWithinAt).hasFDerivAt hnhds
            have hci_d : HasDerivAt (fun r => lv.chartInv D.F r z) (dci s z) s := by
              have hc := hasDerivWithinAt_chartInv_comp lv h.old.flow h.old.trace hs.w_pos.ne'
                (s := Icc 0 lv.T) Subset.rfl hsT (γ := fun _ => z) (r := -mulP (D.M s) z)
                (by rw [add_neg_cancel]; exact hasDerivWithinAt_const s (Icc 0 lv.T) z)
              have hda := hc.hasDerivAt (Icc_mem_nhds hsT_oo.1 hsT_oo.2)
              convert hda using 1
              ext <;> simp only [dci, Level.chartInv, mulP_neg, smul_neg, Prod.fst_sub, Prod.snd_sub,
                Prod.fst_neg, Prod.snd_neg] <;> ring
            have hcomp0 := h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hci_d)
            have hcomp : HasDerivAt (fun r => o.W r (lv.chartInv D.F r z)) (Wt s z) s := hcomp0
            exact hcomp.unique hW_dt
          have hqt_eq : qt s z = deriv (fun r => D.q r z) s := by
            have h1 := ((hq_c1.differentiableOn one_ne_zero (s, z) ⟨hsT, mem_univ _⟩).hasFDerivWithinAt).hasFDerivAt
              (prod_mem_nhds (Icc_mem_nhds hsT_oo.1 hsT_oo.2) Filter.univ_mem)
            have hcomp0 := h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))
            have hcomp : HasDerivAt (fun r => D.q r z) (qt s z) s := hcomp0
            exact hcomp.deriv.symm
          have hq_eqn : qt s z + fderiv ℝ (D.q s) z (D.u s z) = 0 := by
            rw [hqt_eq]; exact h.tq.eqn s hsT_oo z
          have hα_d := ((rectCutoff_contDiff_space (ξ := ξ_c) lv hb (by linarith only [hb, h2b]) hBps.le).differentiable (by simp) z).hasFDerivAt
          have hq_sp := ((h.tq.contDiff_slice hsT).differentiable (by simp) z).hasFDerivAt
          have hH_fd : fderiv ℝ (H s) z =
              ((D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) • fderiv ℝ (rectCutoff lv D.F ξ_c b s) z +
              (rectCutoff lv D.F ξ_c b s z * (2 * (D.q s z - o.W s (lv.chartInv D.F s z)))) •
                (fderiv ℝ (D.q s) z - (fderiv ℝ (o.W s) (lv.chartInv D.F s z)).comp (chartInvCLM lv D.F s)) := by
            have hsq := (hq_sp.sub hW_sp).pow 2
            have hmul := hα_d.mul hsq
            have hHeq : H s = (rectCutoff lv D.F ξ_c b s * fun x => (D.q s - fun w => o.W s (lv.chartInv D.F s w)) x ^ 2) := rfl
            rw [hHeq, hmul.fderiv]
            exact ContinuousLinearMap.ext fun v => by simp; ring
          rw [hH_fd]
          simp only [Ht, add_apply, smul_apply, sub_apply, smul_eq_mul]
          rw [hWt_eq]
          linear_combination 2 * rectCutoff lv D.F ξ_c b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) * hq_eqn -
            2 * rectCutoff lv D.F ξ_c b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) * hW_sum
        · have h0 := (hzero_nbhd (s, z) ⟨hsI, hz⟩ hcl).self_of_nhdsWithin ⟨hsI, hz⟩
          have hfdH0 : fderiv ℝ (H s) z = 0 := by
            have hgt : ξ_c * lv.Bstar D.F s < |(lv.chartInv D.F s z).1| ∨ ξ_c < |(lv.chartInv D.F s z).2| := by
              by_contra hle; push Not at hle; exact hcl hle
            have hopen_sp : IsOpen {w : ℝ × ℝ |
                ξ_c * lv.Bstar D.F s < |(lv.chartInv D.F s w).1| ∨ ξ_c < |(lv.chartInv D.F s w).2|} :=
              (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.comp (chartInvCLM lv D.F s).continuous))).union
                (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.comp (chartInvCLM lv D.F s).continuous)))
            have hev0 : H s =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
              filter_upwards [hopen_sp.mem_nhds hgt] with w hw
              have h0' := rectCutoff_eq_zero lv hb hBps (fun hmem => by
                rcases hw with h1 | h2
                · exact absurd hmem.1 (not_lt.mpr h1.le)
                · exact absurd hmem.2 (not_lt.mpr h2.le))
              simp [H, h0']
            rw [hev0.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]
          rw [hfdH0]
          have hz0 : (0 : (ℝ × ℝ) →L[ℝ] ℝ) (D.u s z) = 0 := rfl
          rw [hz0]; simp [Ht, h0.1, h0.2.1, h0.2.2]
      -- Bound the two pieces: cutoff piece + interior piece!
      -- Piece A: cutoff term via `cutoff_alpha_material_bound` with `g z := (D.q s z - o.W s (chartInv F s z))^2`!
      let gE : ℝ × ℝ → ℝ := fun z => (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2
      have hgE_meas : Measurable gE :=
        ((h.tq.contDiff_slice hsT).continuous.measurable.sub
          ((ho.meas s hsT).comp (chartInvCLM lv D.F s).continuous.measurable)).pow_const 2
      have hgE_rng : ∀ z ∈ cell, 0 ≤ gE z ∧ gE z ≤ 1 := fun z _ => by
        have h1 := h.rangeq s hsT z; have h2 := ho.range_all s hsT (lv.chartInv D.F s z)
        have hd : |D.q s z - o.W s (lv.chartInv D.F s z)| ≤ 1 := abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
        dsimp only [gE]
        exact ⟨sq_nonneg _, by rw [← sq_abs]; nlinarith only [hd, abs_nonneg (D.q s z - o.W s (lv.chartInv D.F s z))]⟩
      have hdd_pos : 0 < dd := by
        rw [hdd_eq]; unfold Level.d; rw [← hM_eq]
        exact div_pos (by linarith only [hs.D_ge_two]) (mul_pos (by norm_num) (by linarith only [hM_ge2]))
      have hξ_lt : ξ_c < ξ_p := by linarith only [hsep_γ, W.gamma_pos]
      have hOm_c_sub_p : lv.OmegaPhys D.F s ξ_c ⊆ lv.OmegaPhys D.F s ξ_p := fun z hz =>
        ⟨hz.1.trans (mul_lt_mul_of_pos_right hξ_lt hBps), hz.2.trans hξ_lt⟩
      have hOm_p_sub_cell : lv.OmegaPhys D.F s ξ_p ⊆ cell := fun z hz =>
        hOmegaDs_cell s hsT (by
          have h2D_Ds : 2 * lv.D ≤ Ds := by
            rw [hDs_eq]; unfold Level.Dstar
            have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
            have h2 : lv.D ^ 2 ≤ lv.D ^ 100 := by
              have hle : (2 : ℕ) ≤ 100 := by decide
              generalize (100 : ℕ) = N at hle ⊢
              exact pow_le_pow_right₀ hD1 hle
            nlinarith only [hs.D_ge_two, h2]
          exact ⟨hz.1.trans_le (mul_le_mul_of_nonneg_right (hξ_p_le.trans h2D_Ds) hBps.le),
                 hz.2.trans_le (hξ_p_le.trans h2D_Ds)⟩)
      have hgE_int_p : IntegrableOn gE (lv.OmegaPhys D.F s ξ_p) := by
        have hcell : IntegrableOn gE cell := by
          refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top)
            (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono' hgE_meas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (hgE_rng z hz).1]; exact (hgE_rng z hz).2
        exact hcell.mono_set hOm_p_sub_cell
      have hgE_le_Eprev : ∫ z in lv.OmegaPhys D.F s ξ_c, gE z ≤ E_prev s :=
        (setIntegral_mono_set hgE_int_p (ae_of_all _ fun _ => sq_nonneg _)
          (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hOm_c_sub_p]; simp))).trans
          (hE_prev_ge s hsT)
      have hPieceA := cutoff_alpha_material_bound hcε h hs hOM hC1 hCk hCCZ hgrad_α hvk hCZ
        hM_eq hDs_eq h2D_in hrin_le hOmegaDs_cell h2D_taylor hsT hb h2b hξ_c_le
        hc1 (hc2 s hsT) (hc3 s hsT) (hc4 s hsT) hM_ge2 (hα_mat s hsT)
        (hdtα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩)
        hgE_meas hgE_rng hgE_le_Eprev
      -- Piece B: interior residual + `uDiffXY` term on `Ω_{ξ_c}(s)`:
      let I_res : ℝ × ℝ → ℝ := fun z =>
        -2 * rectCutoff lv D.F ξ_c b s z * (D.q s z - o.W s (lv.chartInv D.F s z)) *
          (stripResidual ϱ lv hi o s (lv.chartInv D.F s z) +
            fderiv ℝ (o.W s) (lv.chartInv D.F s z) (uDiffXY ϱ lv D hi o s (lv.chartInv D.F s z)))
      -- First show `∫_cell (Ht + fderiv H u) = ∫_cell (cutoff term) + ∫_{Ω_{ξ_c}} I_res`:
      have hOm_c_sub_cell : lv.OmegaPhys D.F s ξ_c ⊆ cell := hOm_c_sub_p.trans hOm_p_sub_cell
      have hI_tot_int : IntegrableOn (fun z => Ht s z + fderiv ℝ (H s) z (D.u s z)) cell := by
        have h1 := (hHt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hsI, hz⟩)
        have h2 := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
          ((hH_fd_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨hsI, hz⟩).prodMk
            (hu_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩)))
        exact (h1.add h2).integrableOn_compact Repr.isCompact_cell
      have hI_cut_int : IntegrableOn (fun z => (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) * gE z) cell := by
        have hL_cont : ContinuousOn (fun z => dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) cell :=
          (hdtα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).add
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
            ((hα_fderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩).prodMk
              (hu_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun z _ => ⟨hsT, mem_univ z⟩)))
        obtain ⟨ML, hML⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn hL_cont
        refine (integrableOn_const (C := max ML 0) (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
          ((hL_cont.aestronglyMeasurable Repr.measurableSet_cell).mul hgE_meas.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hgE_rng z hz).1]
        have h1 : |dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)| ≤ max ML 0 := by
          have := hML z hz; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
        calc |dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)| * gE z
            ≤ max ML 0 * 1 := mul_le_mul h1 (hgE_rng z hz).2 (hgE_rng z hz).1 (le_max_right _ _)
          _ = max ML 0 := mul_one _
      have hI_res_int_cell : IntegrableOn I_res cell := by
        have heq : EqOn I_res (fun z => (Ht s z + fderiv ℝ (H s) z (D.u s z)) -
            (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) * gE z) cell := fun z hz => by
          have hm := hmat_pt z hz; dsimp only [I_res, gE]; linarith only [hm]
        exact (hI_tot_int.sub hI_cut_int).congr_fun heq.symm Repr.measurableSet_cell
      have hsplit_int : ∫ z in cell, (Ht s z + fderiv ℝ (H s) z (D.u s z)) =
          (∫ z in cell, (dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) * gE z) +
          ∫ z in lv.OmegaPhys D.F s ξ_c, I_res z := by
        have heq1 : ∫ z in cell, (Ht s z + fderiv ℝ (H s) z (D.u s z)) =
            ∫ z in cell, ((dtα s z + fderiv ℝ (rectCutoff lv D.F ξ_c b s) z (D.u s z)) * gE z + I_res z) :=
          setIntegral_congr_fun Repr.measurableSet_cell fun z hz => by
            have hm := hmat_pt z hz; dsimp only [I_res, gE]; linarith only [hm]
        rw [heq1, integral_add hI_cut_int hI_res_int_cell]
        refine congrArg (_ + ·) ?_
        conv_lhs => rw [← Set.union_sdiff_cancel hOm_c_sub_cell]
        rw [setIntegral_union disjoint_sdiff_self_right
          (Repr.measurableSet_cell.diff (measurableSet_OmegaPhys lv D.F s ξ_c))
          (hI_res_int_cell.mono_set hOm_c_sub_cell) (hI_res_int_cell.mono_set Set.sdiff_subset)]
        have h0_out : ∀ z ∈ cell \ lv.OmegaPhys D.F s ξ_c, I_res z = 0 := fun z hz => by
          dsimp only [I_res]
          rw [rectCutoff_eq_zero lv hb hBps hz.2]; simp
        rw [setIntegral_eq_zero_of_forall_eq_zero h0_out, add_zero]
      -- Bound `∫_{Ω_{ξ_c}} I_res z`:
      -- Split `uDiffXY` on `Ω_{ξ_c}(s)` using `uDiffXY_eq`!
      obtain ⟨hPin_sm, hPin_per, _, _, hPin_L2, hrem_bd, _⟩ :=
        Pin_and_Pann_bounds h hs hOM hCk hvk hM_eq hDs_eq h2D_in hrin_le hOmegaDs_cell hsT
      let P_in := PinSm ϱ lv D.F D.Pf s
      have hPin_v_cont : Continuous (velOf P_in) := by
        obtain ⟨v, hv_sm, hv_spec⟩ := exists_velocity hPin_sm hPin_per
        rw [velOf_eq hv_spec]; exact hv_sm.continuous
      have hWs_c1 : ContDiffOn ℝ 1 (o.W s) (osqr (lv.Rb / 10)) :=
        hpiece.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp => ⟨hsI, hp⟩
      have hOm_p_cl_osqr : {p : ℝ × ℝ | |p.1| ≤ ξ_p * lv.Bstar D.F s ∧ |p.2| ≤ ξ_p} ⊆ osqr (lv.Rb / 10) :=
        fun p hp => h2D_osqr s hsT ⟨hp.1.trans (mul_le_mul_of_nonneg_right hξ_p_le hBps.le), hp.2.trans hξ_p_le⟩
      have hOm_p_osqr : lv.OmegaXY D.F ξ_p s ⊆ osqr (lv.Rb / 10) :=
        fun p hp => hOm_p_cl_osqr ⟨hp.1.le, hp.2.le⟩
      obtain ⟨hKd_qW_int, hKd_qW_le⟩ := Kd_q_sub_W_L2_bound (dd := dd) hCL2 hKdL2 hpos hδ hB1s hdd_pos
        (by linarith only [hb, h2b]) hsep_d (h.tq.contDiff_slice hsT) hWs_c1 hOm_p_osqr hOm_p_cl_osqr
      rw [hdd_eq] at hKd_qW_int hKd_qW_le
      obtain ⟨hKd_tl_int, hKd_tl_le⟩ := Kd_tail_hi_L2_bound hCL2 hKdL2 hpos hδ hB1s
        W.gamma_pos (hy_prev_le s hsT) (mul_nonneg hamp_pos.le heps_pos.le)
        (by linarith only [hb, h2b]) hsep_γ (h.ttail.contDiff_slice hsT) (h.rangetail s hsT)
      -- Pointwise bound on `I_res z` for `z ∈ Ω_{ξ_c}(s)`:
      let qW_diff : ℝ × ℝ → ℝ × ℝ := fun z =>
        Kd ϱ lv.d (fun p' => D.q s (lv.chart D.F s p')) (lv.chartInv D.F s z) -
        Kd ϱ lv.d (o.W s) (lv.chartInv D.F s z)
      let tl_Kd : ℝ × ℝ → ℝ × ℝ := fun z =>
        Kd ϱ (W.gamma / 4) (fun p' => D.tail s (lv.chart D.F s p')) (lv.chartInv D.F s z)
      let S_hi : Set (ℝ × ℝ) := lv.OmegaPhys D.F s ξ_c ∩ {z | 4 * W.gamma ≤ |(lv.chartInv D.F s z).2|}
      have hShi_meas : MeasurableSet S_hi :=
        (measurableSet_OmegaPhys lv D.F s ξ_c).inter
          (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable)))
      have hIres_pt : ∀ z ∈ lv.OmegaPhys D.F s ξ_c,
          I_res z ≤
            2 * exp (-2 * M) +
            2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
            2 * lv.Q ^ 100 * lv.nu D.F s * (|D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖) +
            2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
              (|D.q s z - o.W s (lv.chartInv D.F s z)| * S_hi.indicator (fun w => ‖tl_Kd w‖) z) := by
        intro z hz
        set p := lv.chartInv D.F s z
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
        have hrc_r := rectCutoff_range lv D.F ξ_c b s z
        have hqW_abs : |D.q s z - o.W s p| ≤ 1 := by
          have a := h.rangeq s hsT z; have b' := ho.range_all s hsT p
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hres1 : |stripResidual ϱ lv hi o s p| ≤ exp (-2 * M) := by
          rw [hM_eq]; exact hres_bd s hsT_oo (hno_join s hs_oo).1 (hno_join s hs_oo).2 p hp_3D
        have hgradW : ‖fderiv ℝ (o.W s) p‖ ≤ lv.Q ^ 100 := ho.grad s hsT p hp_3D
        have hudiff := uDiffXY_eq (o := o) h hs.w_pos hF_eq_hi hV0 hV1 hsT hp_2Rb
        rw [chart_chartInv lv hpos hδ.ne' z] at hudiff
        -- Bound `|fderiv (o.W s) p (uDiffXY ...)|`:
        have hfd_u : |fderiv ℝ (o.W s) p (uDiffXY ϱ lv D hi o s p)| ≤
            lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
            lv.Q ^ 100 * lv.nu D.F s * ‖qW_diff z‖ +
            lv.Q ^ 100 * (lv.delta D.F s)⁻¹ * S_hi.indicator (fun w => ‖tl_Kd w‖) z := by
          by_cases hfd0 : fderiv ℝ (o.W s) p = 0
          · rw [hfd0]; change |(0 : ℝ)| ≤ _; rw [abs_zero]
            have hnu_nn : 0 ≤ lv.nu D.F s := by
              rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne']
              exact div_nonneg hamp_pos.le hδ.le
            have hind_nn : 0 ≤ S_hi.indicator (fun w => ‖tl_Kd w‖) z :=
              Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
            have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (zero_le_one.trans hQ1) 100
            have h1 : 0 ≤ lv.Q ^ 100 * (2 / lv.delta D.F s) *
                (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
              mul_nonneg (mul_nonneg hQ100_nn (by positivity))
                (add_nonneg (norm_nonneg _) (by positivity))
            have h2 : 0 ≤ lv.Q ^ 100 * lv.nu D.F s * ‖qW_diff z‖ :=
              mul_nonneg (mul_nonneg hQ100_nn hnu_nn) (norm_nonneg _)
            have h3 : 0 ≤ lv.Q ^ 100 * (lv.delta D.F s)⁻¹ * S_hi.indicator (fun w => ‖tl_Kd w‖) z :=
              mul_nonneg (mul_nonneg hQ100_nn (inv_nonneg.mpr hδ.le)) hind_nn
            linarith only [h1, h2, h3]
          · have hY4 : 4 * W.gamma ≤ |p.2| := abs_snd_ge_four_gamma_of_fderiv_W_ne_zero ho hsT hp_osqr hfd0
            have hz_Shi : z ∈ S_hi := ⟨hz, hY4⟩
            rw [Set.indicator_of_mem hz_Shi]
            have h1 := (fderiv ℝ (o.W s) p).le_opNorm (uDiffXY ϱ lv D hi o s p)
            rw [Real.norm_eq_abs] at h1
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
                have htr : velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z =
                    velOf P_in z + ((velOf (D.Pf s) z - lv.oldFar D.F s (D.Pf s) z) - velOf P_in z) := by abel
                rw [htr]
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
            have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (zero_le_one.trans hQ1) 100
            calc |fderiv ℝ (o.W s) p (uDiffXY ϱ lv D hi o s p)|
                ≤ ‖fderiv ℝ (o.W s) p‖ * ‖uDiffXY ϱ lv D hi o s p‖ := h1
              _ ≤ lv.Q ^ 100 * ((2 / lv.delta D.F s) *
                    (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
                  lv.nu D.F s * ‖qW_diff z‖ + (lv.delta D.F s)⁻¹ * ‖tl_Kd z‖) :=
                mul_le_mul hgradW hu_n (norm_nonneg _) hQ100_nn
              _ = _ := by ring
        -- Now bound `I_res z ≤ 2 * |D.q s z - o.W s p| * (|stripResidual| + |fderiv W uDiffXY|)`:
        have hI_abs : I_res z ≤ 2 * |D.q s z - o.W s p| *
            (|stripResidual ϱ lv hi o s p| + |fderiv ℝ (o.W s) p (uDiffXY ϱ lv D hi o s p)|) := by
          have h1 := le_abs_self (I_res z)
          dsimp only [I_res] at h1
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hrc_r.1] at h1
          have h2 : 2 * rectCutoff lv D.F ξ_c b s z * |D.q s z - o.W s p| ≤
              2 * |D.q s z - o.W s p| := by nlinarith [hrc_r.2, abs_nonneg (D.q s z - o.W s p)]
          exact h1.trans (mul_le_mul h2 (abs_add_le _ _) (abs_nonneg _) (by positivity))
        have hstep1 : 2 * |D.q s z - o.W s p| * |stripResidual ϱ lv hi o s p| ≤ 2 * exp (-2 * M) := by
          have := mul_le_mul hqW_abs hres1 (abs_nonneg _) zero_le_one; linarith only [this]
        have hPin_nn : 0 ≤ lv.Q ^ 100 * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) :=
          mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hQ1) 100) (by positivity))
            (add_nonneg (norm_nonneg _) (by positivity))
        have hstep2 : 2 * |D.q s z - o.W s p| *
            (lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) ≤
            2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) := by
          have := mul_le_mul_of_nonneg_right hqW_abs hPin_nn; linarith only [this]
        have hmul_fd := mul_le_mul_of_nonneg_left hfd_u (show 0 ≤ 2 * |D.q s z - o.W s p| by positivity)
        linarith only [hI_abs, hstep1, hstep2, hmul_fd]
      -- Integrate the 4 RHS terms over `Ω_{ξ_c}(s)`:
      have hOm_c_meas := measurableSet_OmegaPhys lv D.F s ξ_c
      have hOm_c_fin : volume (lv.OmegaPhys D.F s ξ_c) < ⊤ :=
        lt_of_le_of_lt (measure_mono hOm_c_sub_cell) Repr.isCompact_cell.measure_lt_top
      have hvol_c : volume.real (lv.OmegaPhys D.F s ξ_c) ≤ 40 := by
        have hvol_cell : volume.real cell ≤ 40 := by
          rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
            ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
          have := pi_lt_d2; nlinarith only [this, pi_pos]
        exact (measureReal_mono hOm_c_sub_cell Repr.isCompact_cell.measure_lt_top.ne).trans hvol_cell
      have hInt_c1 : IntegrableOn (fun _ => 2 * exp (-2 * M)) (lv.OmegaPhys D.F s ξ_c) :=
        integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne)
      have hInt_c2 : IntegrableOn (fun z => 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
          (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) (lv.OmegaPhys D.F s ξ_c) :=
        (((hPin_v_cont.norm.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell).add
          (integrableOn_const (hC := eNorm_ne_top) (hs := hOm_c_fin.ne))).const_mul _
      have hqW_sq_int : IntegrableOn (fun z => (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) (lv.OmegaPhys D.F s ξ_c) :=
        hgE_int_p.mono_set hOm_c_sub_p
      have hInt_prod3 : IntegrableOn (fun z => |D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖)
          (lv.OmegaPhys D.F s ξ_c) := by
        refine ((hqW_sq_int.add hKd_qW_int).const_mul (1 / 2)).mono' ?_ ?_
        · have h1 : AEStronglyMeasurable (fun z => |D.q s z - o.W s (lv.chartInv D.F s z)|)
              (volume.restrict (lv.OmegaPhys D.F s ξ_c)) :=
            ((h.tq.contDiff_slice hsT).continuous.measurable.sub
              ((ho.meas s hsT).comp (chartInvCLM lv D.F s).continuous.measurable)).abs.aestronglyMeasurable
          have h2 : AEStronglyMeasurable (fun z => ‖qW_diff z‖) (volume.restrict (lv.OmegaPhys D.F s ξ_c)) :=
            (Real.continuous_sqrt.comp_aestronglyMeasurable hKd_qW_int.aestronglyMeasurable).congr
              (ae_of_all _ fun z => Real.sqrt_sq (norm_nonneg _))
          exact h1.mul h2
        · filter_upwards with z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
          dsimp only [Pi.add_apply, qW_diff]
          nlinarith only [sq_nonneg (|D.q s z - o.W s (lv.chartInv D.F s z)| - ‖qW_diff z‖),
            sq_abs (D.q s z - o.W s (lv.chartInv D.F s z))]
      have hInt_c3 := hInt_prod3.const_mul (2 * lv.Q ^ 100 * lv.nu D.F s)
      have hShi_sq_int : IntegrableOn (fun z => (S_hi.indicator (fun w => ‖tl_Kd w‖) z) ^ 2) (lv.OmegaPhys D.F s ξ_c) := by
        have h1 : (fun z => (S_hi.indicator (fun w => ‖tl_Kd w‖) z) ^ 2) =
            S_hi.indicator (fun w => ‖tl_Kd w‖ ^ 2) := by
          funext z; by_cases hz : z ∈ S_hi <;> simp [hz]
        rw [h1]
        have h2 : IntegrableOn (S_hi.indicator (fun w => ‖tl_Kd w‖ ^ 2)) (lv.OmegaPhys D.F s ξ_c) := by
          rw [IntegrableOn, integrable_indicator_iff hShi_meas, IntegrableOn, Measure.restrict_restrict hShi_meas,
            Set.inter_eq_left.mpr Set.inter_subset_left]
          exact hKd_tl_int
        exact h2
      have hInt_prod4 : IntegrableOn (fun z => |D.q s z - o.W s (lv.chartInv D.F s z)| *
          S_hi.indicator (fun w => ‖tl_Kd w‖) z) (lv.OmegaPhys D.F s ξ_c) := by
        refine ((hqW_sq_int.add hShi_sq_int).const_mul (1 / 2)).mono' ?_ ?_
        · have h1 : AEStronglyMeasurable (fun z => |D.q s z - o.W s (lv.chartInv D.F s z)|)
              (volume.restrict (lv.OmegaPhys D.F s ξ_c)) :=
            ((h.tq.contDiff_slice hsT).continuous.measurable.sub
              ((ho.meas s hsT).comp (chartInvCLM lv D.F s).continuous.measurable)).abs.aestronglyMeasurable
          have h2 : AEStronglyMeasurable (S_hi.indicator (fun w => ‖tl_Kd w‖))
              (volume.restrict (lv.OmegaPhys D.F s ξ_c)) :=
            (Real.continuous_sqrt.comp_aestronglyMeasurable hShi_sq_int.aestronglyMeasurable).congr
              (ae_of_all _ fun z =>
                Real.sqrt_sq (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z))
          exact h1.mul h2
        · filter_upwards with z
          have hind_nn : 0 ≤ S_hi.indicator (fun w => ‖tl_Kd w‖) z :=
            Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hind_nn)]
          dsimp only [Pi.add_apply]
          nlinarith only [sq_nonneg (|D.q s z - o.W s (lv.chartInv D.F s z)| - S_hi.indicator (fun w => ‖tl_Kd w‖) z),
            sq_abs (D.q s z - o.W s (lv.chartInv D.F s z))]
      have hInt_c4 := hInt_prod4.const_mul (2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹)
      have hI12 : IntegrableOn (fun z => 2 * exp (-2 * M) +
          2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) (lv.OmegaPhys D.F s ξ_c) :=
        hInt_c1.add hInt_c2
      have hI123 : IntegrableOn (fun z => (2 * exp (-2 * M) +
          2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) +
          2 * lv.Q ^ 100 * lv.nu D.F s * (|D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖))
          (lv.OmegaPhys D.F s ξ_c) := hI12.add hInt_c3
      have hmono_res : ∫ z in lv.OmegaPhys D.F s ξ_c, I_res z ≤
          (∫ _ in lv.OmegaPhys D.F s ξ_c, 2 * exp (-2 * M)) +
          (∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
            (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) +
          (∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * lv.nu D.F s *
            (|D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖)) +
          (∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
            (|D.q s z - o.W s (lv.chartInv D.F s z)| * S_hi.indicator (fun w => ‖tl_Kd w‖) z)) := by
        have hI1234 : IntegrableOn (fun z => (2 * exp (-2 * M) +
            2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (‖velOf P_in z‖ + Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)) +
            2 * lv.Q ^ 100 * lv.nu D.F s * (|D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖)) +
            2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
              (|D.q s z - o.W s (lv.chartInv D.F s z)| * S_hi.indicator (fun w => ‖tl_Kd w‖) z))
            (lv.OmegaPhys D.F s ξ_c) := hI123.add hInt_c4
        have h1 := setIntegral_mono_on (hI_res_int_cell.mono_set hOm_c_sub_cell) hI1234 hOm_c_meas hIres_pt
        rw [integral_add hI123 hInt_c4, integral_add hI12 hInt_c3, integral_add hInt_c1 hInt_c2] at h1
        exact h1
      -- Bound each of the 4 integrals:
      have hB_1 : ∫ _ in lv.OmegaPhys D.F s ξ_c, 2 * exp (-2 * M) ≤ exp (-M) := by
        rw [setIntegral_const, smul_eq_mul]
        calc volume.real (lv.OmegaPhys D.F s ξ_c) * (2 * exp (-2 * M))
            ≤ 40 * (2 * exp (-2 * M)) := mul_le_mul_of_nonneg_right hvol_c (by positivity)
          _ = 80 * exp (-2 * M) := by ring
          _ ≤ exp (-M) := hc_res_E
      have hB_2 : ∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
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
            (by
              refine ((hPin_v_cont.norm.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_c_sub_cell).congr_fun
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
        have hfac_nn : 0 ≤ 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) :=
          mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans hQ1) 100)) (by positivity)
        calc 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
              ((∫ z in lv.OmegaPhys D.F s ξ_c, ‖velOf P_in z‖) +
                ∫ _ in lv.OmegaPhys D.F s ξ_c, Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))
            ≤ 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) *
              (√40 * (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2)))) :=
              mul_le_mul_of_nonneg_left hcomb hfac_nn
          _ = 2 * lv.Q ^ 100 * (2 / lv.delta D.F s) * √40 *
              (√(max Cp 0 * exp (-M ^ 2)) + √40 * (Ck * (16 / (lv.delta D.F s * Ds)) ^ 2 * exp (-M ^ 2))) := by ring
          _ ≤ exp (-M) := hc_Pin_E s hsT
      have hEprev_nn : 0 ≤ E_prev s :=
        (setIntegral_nonneg (measurableSet_OmegaPhys lv D.F s ξ_p) fun _ _ => sq_nonneg _).trans (hE_prev_ge s hsT)
      have hmprev_nn : 0 ≤ m_prev s :=
        (setIntegral_nonneg ((measurableSet_OmegaPhys lv D.F s ξ_p).inter
          (measurableSet_le measurable_const (continuous_abs.measurable.comp
            (continuous_snd.measurable.comp (chartInvCLM lv D.F s).continuous.measurable))))
          fun z _ => div_nonneg (h.rangetail s hsT z).1 (mul_nonneg hamp_pos.le heps_pos.le)).trans
          (hm_prev_ge s hsT)
      have hnu_le : lv.nu D.F s ≤ lv.Q ^ 5 := (delta_bounds_of_scales h.old hs hsT).2.2.2.2.2
      have hnu_nn : 0 ≤ lv.nu D.F s := by
        rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne']
        exact div_nonneg hamp_pos.le hδ.le
      have hB_3 : ∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * lv.nu D.F s *
          (|D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖) ≤
          2 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * E_prev s := by
        rw [integral_const_mul]
        have hcs := cauchy_schwarz_set hOm_c_meas hqW_sq_int hKd_qW_int (by
          refine hInt_prod3.congr_fun (fun z _ => by rw [abs_of_nonneg (norm_nonneg _)]) hOm_c_meas)
        have hrew : ∫ z in lv.OmegaPhys D.F s ξ_c, |D.q s z - o.W s (lv.chartInv D.F s z)| * ‖qW_diff z‖ =
            ∫ z in lv.OmegaPhys D.F s ξ_c, |D.q s z - o.W s (lv.chartInv D.F s z)| * |‖qW_diff z‖| :=
          setIntegral_congr_fun hOm_c_meas fun z _ => by rw [abs_of_nonneg (norm_nonneg _)]
        rw [hrew]
        have h1 : √(∫ z in lv.OmegaPhys D.F s ξ_c, (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) ≤ √(E_prev s) :=
          Real.sqrt_le_sqrt hgE_le_Eprev
        have h2 : √(∫ z in lv.OmegaPhys D.F s ξ_c, ‖qW_diff z‖ ^ 2) ≤ √C_L2 * √(E_prev s) := by
          rw [← Real.sqrt_mul hCL2]
          exact Real.sqrt_le_sqrt (hKd_qW_le.trans (mul_le_mul_of_nonneg_left (hE_prev_ge s hsT) hCL2))
        have h3 : ∫ z in lv.OmegaPhys D.F s ξ_c, |D.q s z - o.W s (lv.chartInv D.F s z)| * |‖qW_diff z‖| ≤
            √C_L2 * E_prev s := by
          calc _ ≤ √(E_prev s) * (√C_L2 * √(E_prev s)) :=
                hcs.trans (mul_le_mul h1 h2 (sqrt_nonneg _) (sqrt_nonneg _))
            _ = √C_L2 * (√(E_prev s) * √(E_prev s)) := by ring
            _ = √C_L2 * E_prev s := by rw [Real.mul_self_sqrt hEprev_nn]
        have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (zero_le_one.trans hQ1) 100
        calc 2 * lv.Q ^ 100 * lv.nu D.F s *
              ∫ z in lv.OmegaPhys D.F s ξ_c, |D.q s z - o.W s (lv.chartInv D.F s z)| * |‖qW_diff z‖|
            ≤ (2 * lv.Q ^ 100 * lv.Q ^ 5) * (√C_L2 * E_prev s) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnu_le (by positivity)) h3
                (setIntegral_nonneg hOm_c_meas fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (by positivity)
          _ = 2 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * E_prev s := by ring
      have hB_4 : ∫ z in lv.OmegaPhys D.F s ξ_c, 2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
          (|D.q s z - o.W s (lv.chartInv D.F s z)| * S_hi.indicator (fun w => ‖tl_Kd w‖) z) ≤
          lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * (E_prev s + eps ^ 2 * m_prev s) := by
        rw [integral_const_mul]
        have hcs := cauchy_schwarz_set hOm_c_meas hqW_sq_int hShi_sq_int (by
          refine hInt_prod4.congr_fun (fun z _ => by
            rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z)]) hOm_c_meas)
        have hrew : ∫ z in lv.OmegaPhys D.F s ξ_c,
              |D.q s z - o.W s (lv.chartInv D.F s z)| * S_hi.indicator (fun w => ‖tl_Kd w‖) z =
            ∫ z in lv.OmegaPhys D.F s ξ_c,
              |D.q s z - o.W s (lv.chartInv D.F s z)| * |S_hi.indicator (fun w => ‖tl_Kd w‖) z| :=
          setIntegral_congr_fun hOm_c_meas fun z _ => by
            rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) z)]
        rw [hrew]
        have hShi_int_eq : ∫ z in lv.OmegaPhys D.F s ξ_c, (S_hi.indicator (fun w => ‖tl_Kd w‖) z) ^ 2 =
            ∫ z in S_hi, ‖tl_Kd z‖ ^ 2 := by
          have h1 : (fun z => (S_hi.indicator (fun w => ‖tl_Kd w‖) z) ^ 2) =
              S_hi.indicator (fun w => ‖tl_Kd w‖ ^ 2) := by
            funext z; by_cases hz : z ∈ S_hi <;> simp [hz]
          rw [h1, setIntegral_indicator hShi_meas, Set.inter_eq_right.mpr Set.inter_subset_left]
        have htl_int_le : ∫ z in lv.OmegaPhys D.F s ξ_p ∩ {z | y_prev s ≤ |(lv.chartInv D.F s z).2|},
            D.tail s z ≤ lv.amp D.F * eps * m_prev s := by
          have h1 := hm_prev_ge s hsT
          rw [integral_div] at h1
          exact (div_le_iff₀ (mul_pos hamp_pos heps_pos)).mp h1 |>.trans_eq (mul_comm _ _)
        have h2 : √(∫ z in lv.OmegaPhys D.F s ξ_c, (S_hi.indicator (fun w => ‖tl_Kd w‖) z) ^ 2) ≤
            √C_L2 * (lv.amp D.F * eps) * √(m_prev s) := by
          rw [hShi_int_eq]
          have hsq_le : ∫ z in S_hi, ‖tl_Kd z‖ ^ 2 ≤ C_L2 * (lv.amp D.F * eps) ^ 2 * m_prev s := by
            calc ∫ z in S_hi, ‖tl_Kd z‖ ^ 2
                ≤ C_L2 * (lv.amp D.F * eps) *
                    ∫ z in lv.OmegaPhys D.F s ξ_p ∩ {z | y_prev s ≤ |(lv.chartInv D.F s z).2|}, D.tail s z :=
                  hKd_tl_le
              _ ≤ C_L2 * (lv.amp D.F * eps) * (lv.amp D.F * eps * m_prev s) :=
                  mul_le_mul_of_nonneg_left htl_int_le (by positivity)
              _ = C_L2 * (lv.amp D.F * eps) ^ 2 * m_prev s := by ring
          have hrhs_eq : √C_L2 * (lv.amp D.F * eps) * √(m_prev s) =
              √(C_L2 * (lv.amp D.F * eps) ^ 2 * m_prev s) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCL2,
              Real.sqrt_sq (mul_nonneg hamp_pos.le heps_pos.le)]
          rw [hrhs_eq]; exact Real.sqrt_le_sqrt hsq_le
        have h1 : √(∫ z in lv.OmegaPhys D.F s ξ_c, (D.q s z - o.W s (lv.chartInv D.F s z)) ^ 2) ≤ √(E_prev s) :=
          Real.sqrt_le_sqrt hgE_le_Eprev
        have hamgm : 2 * (√(E_prev s) * (eps * √(m_prev s))) ≤ E_prev s + eps ^ 2 * m_prev s := by
          have hsq : 0 ≤ (√(E_prev s) - eps * √(m_prev s)) ^ 2 := sq_nonneg _
          have hexp : (√(E_prev s) - eps * √(m_prev s)) ^ 2 =
              E_prev s - 2 * (√(E_prev s) * (eps * √(m_prev s))) + eps ^ 2 * m_prev s := by
            rw [sub_sq, Real.sq_sqrt hEprev_nn, mul_pow, Real.sq_sqrt hmprev_nn]; ring
          linarith only [hsq, hexp]
        have hnu_eq : (lv.delta D.F s)⁻¹ * lv.amp D.F = lv.nu D.F s := by
          rw [← amp_div_delta_eq_nu lv hs.w_pos.ne' (lv_g_pos h.old hsT).ne', div_eq_inv_mul, mul_comm]
        have hQ100_nn : 0 ≤ lv.Q ^ 100 := pow_nonneg (zero_le_one.trans hQ1) 100
        calc 2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
              ∫ z in lv.OmegaPhys D.F s ξ_c,
                |D.q s z - o.W s (lv.chartInv D.F s z)| * |S_hi.indicator (fun w => ‖tl_Kd w‖) z|
            ≤ 2 * lv.Q ^ 100 * (lv.delta D.F s)⁻¹ *
              (√(E_prev s) * (√C_L2 * (lv.amp D.F * eps) * √(m_prev s))) :=
              mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul h1 h2 (sqrt_nonneg _) (sqrt_nonneg _)))
                (by positivity)
          _ = lv.Q ^ 100 * ((lv.delta D.F s)⁻¹ * lv.amp D.F) * √C_L2 *
              (2 * (√(E_prev s) * (eps * √(m_prev s)))) := by ring
          _ = lv.Q ^ 100 * lv.nu D.F s * √C_L2 * (2 * (√(E_prev s) * (eps * √(m_prev s)))) := by
              rw [hnu_eq]
          _ ≤ lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * (E_prev s + eps ^ 2 * m_prev s) := by
              refine mul_le_mul ?_ hamgm (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnu_le hQ100_nn) (sqrt_nonneg _)
      -- Combine `hPieceA` + `hB_1..hB_4`!
      have htot_res : ∫ z in lv.OmegaPhys D.F s ξ_c, I_res z ≤
          3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * (E_prev s + eps ^ 2 * m_prev s) + 2 * exp (-M) := by
        have h3_le : 2 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * E_prev s ≤
            2 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 * (E_prev s + eps ^ 2 * m_prev s) := by
          have hnn : 0 ≤ 2 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2 :=
            mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans hQ1) 100))
              (pow_nonneg (zero_le_one.trans hQ1) 5)) (sqrt_nonneg _)
          have h2 : 0 ≤ eps ^ 2 * m_prev s := mul_nonneg (sq_nonneg _) hmprev_nn
          nlinarith only [hnn, h2]
        linarith only [hmono_res, hB_1, hB_2, hB_3, hB_4, h3_le]
      have hA_le : 4 * E_prev s ≤ 4 * (E_prev s + eps ^ 2 * m_prev s) := by
        have : 0 ≤ eps ^ 2 * m_prev s := mul_nonneg (sq_nonneg _) hmprev_nn
        linarith only [this]
      have hcomb_coeff : (4 + 3 * lv.Q ^ 100 * lv.Q ^ 5 * √C_L2) * (E_prev s + eps ^ 2 * m_prev s) ≤
          lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) :=
        mul_le_mul_of_nonneg_right hc_coeff_E (add_nonneg hEprev_nn (mul_nonneg (sq_nonneg _) hmprev_nn))
      linarith only [hsplit_int, hPieceA, htot_res, hA_le, hcomb_coeff, exp_pos (-M)]
    -- Integrate `s` over `a..b_end`:
    have hL_iv : IntervalIntegrable (fun s => ∫ z in cell, (Ht s z + fderiv ℝ (H s) z (D.u s z)))
        volume a b_end := by
      have happ : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (H p.1) p.2 (D.u p.1 p.2))
          (Icc a b_end ×ˢ cell) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)).continuous.comp_continuousOn
          (hH_fd_cont.prodMk (hu_sm.continuousOn.mono (prod_mono hsub_T (subset_univ _))))
      have hK : IsCompact (Icc a b_end ×ˢ cell) := isCompact_Icc.prod Repr.isCompact_cell
      obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn (hHt_cont.add happ)
      have hc : ContinuousOn (fun s => ∫ z in cell, (Ht s z + fderiv ℝ (H s) z (D.u s z))) (Icc a b_end) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine MeasureTheory.continuous_of_dominated
          (F := fun (s : Icc a b_end) (z : ℝ × ℝ) => Ht s.1 z + fderiv ℝ (H s.1) z (D.u s.1 z))
          (μ := volume.restrict cell) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
        · intro s
          exact ((hHt_cont.add happ).comp (continuousOn_const.prodMk continuousOn_id)
            fun z hz => ⟨s.2, hz⟩).aestronglyMeasurable Repr.measurableSet_cell
        · intro s
          filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
          exact (hMb (s.1, z) ⟨s.2, hz⟩).trans (le_max_left _ _)
        · exact integrableOn_const (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)
        · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with z hz
          exact continuousOn_iff_continuous_domRestrict.mp
            ((hHt_cont.add happ).comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
      exact hc.intervalIntegrable_of_Icc hab
    have hR_iv : IntervalIntegrable (fun s => lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M))
        volume a b_end :=
      (((continuousOn_const.mul ((hE_prev_cont.mono hsub_T).add
        (continuousOn_const.mul (hm_prev_cont.mono hsub_T)))).add continuousOn_const).intervalIntegrable_of_Icc hab)
    refine intervalIntegral.integral_mono_ae_restrict hab hL_iv hR_iv ?_
    change ∀ᵐ s ∂volume.restrict (Icc a b_end), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Filter.inter_mem (compl_mem_ae_iff.mpr (measure_singleton a))
      (compl_mem_ae_iff.mpr (measure_singleton b_end))] with s hs_ne hs_icc
    exact hsp_bound s ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm (Set.mem_compl_singleton_iff.mp hs_ne.1)),
      lt_of_le_of_ne hs_icc.2 (Set.mem_compl_singleton_iff.mp hs_ne.2)⟩
  -- Telescope across `[0, t]` using the 3 pieces `[0, t0]`, `[t0, te]`, `[te, T]`:
  have hp1 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc 0 t0 ×ˢ osqr (lv.Rb / 10)) :=
    hW_pieces (Icc 0 t0) (by simp)
  have hp2 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc t0 te ×ˢ osqr (lv.Rb / 10)) :=
    hW_pieces (Icc t0 te) (by simp)
  have hp3 : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => o.W x.1 x.2) (Icc te lv.T ×ˢ osqr (lv.Rb / 10)) :=
    hW_pieces (Icc te lv.T) (by simp)
  have hRHS_iv : ∀ u v, u ∈ Icc 0 lv.T → v ∈ Icc 0 lv.T → u ≤ v →
      IntervalIntegrable (fun s => lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M)) volume u v :=
    fun u v hu hv huv =>
      (((continuousOn_const.mul ((hE_prev_cont.mono (Icc_subset_Icc hu.1 hv.2)).add
        (continuousOn_const.mul (hm_prev_cont.mono (Icc_subset_Icc hu.1 hv.2))))).add
          continuousOn_const).intervalIntegrable_of_Icc huv)
  have hdiff_0t : (∫ z in cell, H t z) - (∫ z in cell, H 0 z) ≤
      ∫ s in (0 : ℝ)..t, (lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M)) := by
    by_cases ht1 : t ≤ t0
    · exact hsub_bound ⟨le_rfl, hs.T_pos.le⟩ ht ht.1
        (hp1.mono (prod_mono (Icc_subset_Icc_right ht1) Subset.rfl))
        (fun s hs' => ⟨(hs'.2.trans_le ht1).ne, (hs'.2.trans_le (ht1.trans ht0_lt_te.le)).ne⟩)
    · push Not at ht1
      have h1 := hsub_bound ⟨le_rfl, hs.T_pos.le⟩ ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ht0_pos.le hp1
        (fun s hs' => ⟨hs'.2.ne, (hs'.2.trans ht0_lt_te).ne⟩)
      by_cases ht2 : t ≤ te
      · have h2 := hsub_bound ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ht ht1.le
          (hp2.mono (prod_mono (Icc_subset_Icc_right ht2) Subset.rfl))
          (fun s hs' => ⟨hs'.1.ne', (hs'.2.trans_le ht2).ne⟩)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hRHS_iv 0 t0 ⟨le_rfl, hs.T_pos.le⟩ ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ht0_pos.le)
          (hRHS_iv t0 t ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ht ht1.le)
        linarith only [h1, h2, hadd]
      · push Not at ht2
        have h2 := hsub_bound ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ⟨ht0_pos.le.trans ht0_lt_te.le, hte_lt_T.le⟩
          ht0_lt_te.le hp2 (fun s hs' => ⟨hs'.1.ne', hs'.2.ne⟩)
        have h3 := hsub_bound ⟨ht0_pos.le.trans ht0_lt_te.le, hte_lt_T.le⟩ ht ht2.le
          (hp3.mono (prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
          (fun s hs' => ⟨(ht0_lt_te.trans hs'.1).ne', hs'.1.ne'⟩)
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals
          (hRHS_iv 0 t0 ⟨le_rfl, hs.T_pos.le⟩ ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ht0_pos.le)
          (hRHS_iv t0 te ⟨ht0_pos.le, ht0_lt_te.le.trans hte_lt_T.le⟩ ⟨ht0_pos.le.trans ht0_lt_te.le, hte_lt_T.le⟩ ht0_lt_te.le)
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hRHS_iv 0 te ⟨le_rfl, hs.T_pos.le⟩ ⟨ht0_pos.le.trans ht0_lt_te.le, hte_lt_T.le⟩ (ht0_pos.le.trans ht0_lt_te.le))
          (hRHS_iv te t ⟨ht0_pos.le.trans ht0_lt_te.le, hte_lt_T.le⟩ ht ht2.le)
        linarith only [h1, h2, h3, hadd1, hadd2]
  -- Initial bound at `t = 0`:
  have hinit0 : ∫ z in cell, H 0 z ≤ exp (-M) := by
    have h0T : (0 : ℝ) ∈ Icc 0 lv.T := ⟨le_rfl, hs.T_pos.le⟩
    have hpt0 : ∀ z ∈ cell, H 0 z ≤ exp (-4 * M) := by
      intro z _
      by_cases hmem : z ∈ lv.OmegaPhys D.F 0 ξ_c
      · set p := lv.chartInv D.F 0 z
        have hp2D : p ∈ lv.OmegaXY hi.F (2 * lv.D) 0 := by
          rw [hF_eq_hi]
          exact ⟨hmem.1.trans_le (mul_le_mul_of_nonneg_right hξ_c_le (hBpos 0 h0T).le), hmem.2.trans_le hξ_c_le⟩
        have hz_eq : z = lv.w • p := by
          have := chartInv_zero_eq lv h.old.flow z
          change p = lv.w⁻¹ • z at this
          rw [this, smul_smul, mul_inv_cancel₀ hs.w_pos.ne', one_smul]
        have hpi := h2D_zero_pi p (by rwa [hF_eq_hi] at hp2D)
        have hper : periodize o.q0 z = o.q0 (lv.w • p) := by
          rw [hz_eq]; unfold periodize
          rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
            wrap_eq_self hpi.1, wrap_eq_self hpi.2]; rfl
        have hmatch : |D.q 0 z - o.W 0 p| ≤ exp (-2 * M) := by
          rw [hq0, hper, hM_eq]; exact ho.q0_match p hp2D
        have hrc := rectCutoff_range lv D.F ξ_c b 0 z
        have hsq : (D.q 0 z - o.W 0 p) ^ 2 ≤ exp (-4 * M) := by
          calc (D.q 0 z - o.W 0 p) ^ 2 = |D.q 0 z - o.W 0 p| ^ 2 := (sq_abs _).symm
            _ ≤ exp (-2 * M) ^ 2 := sq_le_sq' (by linarith only [abs_nonneg (D.q 0 z - o.W 0 p), exp_pos (-2 * M)]) hmatch
            _ = exp (-4 * M) := by rw [sq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
        dsimp only [H]; nlinarith only [hrc.1, hrc.2, hsq, sq_nonneg (D.q 0 z - o.W 0 p)]
      · dsimp only [H]
        rw [rectCutoff_eq_zero lv hb (hBpos 0 h0T) hmem, zero_mul]
        exact (exp_pos _).le
    have hH0_int : IntegrableOn (H 0) cell := by
      have h1 : IntegrableOn (fun z => (D.q 0 z - o.W 0 (lv.chartInv D.F 0 z)) ^ 2) cell := by
        refine (integrableOn_const (C := (1 : ℝ)) (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne)).mono'
          (((h.tq.contDiff_slice h0T).continuous.measurable.sub
            ((ho.meas 0 h0T).comp (chartInvCLM lv D.F 0).continuous.measurable)).pow_const 2).aestronglyMeasurable ?_
        filter_upwards with z
        have a := h.rangeq 0 h0T z; have b' := ho.range_all 0 h0T (lv.chartInv D.F 0 z)
        have hd : |D.q 0 z - o.W 0 (lv.chartInv D.F 0 z)| ≤ 1 := abs_le.mpr ⟨by linarith only [a.1, b'.2], by linarith only [a.2, b'.1]⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith only [hd, abs_nonneg (D.q 0 z - o.W 0 (lv.chartInv D.F 0 z))]
      refine h1.mono'
        (((rectCutoff_contDiff_space (ξ := ξ_c) lv hb (by linarith only [hb, h2b]) (hBpos 0 h0T).le).continuous.aestronglyMeasurable).mul
          (((h.tq.contDiff_slice h0T).continuous.measurable.sub
            ((ho.meas 0 h0T).comp (chartInvCLM lv D.F 0).continuous.measurable)).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards with z
      have hrc := rectCutoff_range lv D.F ξ_c b 0 z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrc.1 (sq_nonneg _))]
      nlinarith only [hrc.1, hrc.2, sq_nonneg (D.q 0 z - o.W 0 (lv.chartInv D.F 0 z))]
    have hvol_cell : volume.real cell ≤ 40 := by
      rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith only [pi_pos]),
        ENNReal.toReal_ofReal (by nlinarith only [pi_pos])]
      have := pi_lt_d2; nlinarith only [this, pi_pos]
    calc ∫ z in cell, H 0 z
        ≤ ∫ _ in cell, exp (-4 * M) :=
          setIntegral_mono_on hH0_int (integrableOn_const (hC := eNorm_ne_top) (hs := Repr.isCompact_cell.measure_lt_top.ne))
            Repr.measurableSet_cell hpt0
      _ = volume.real cell * exp (-4 * M) := by simp
      _ ≤ 40 * exp (-4 * M) := mul_le_mul_of_nonneg_right hvol_cell (exp_pos _).le
      _ ≤ exp (-M) := hc_init_E
  -- Simplify RHS integral and conclude!
  have hsplit_rhs : ∫ s in (0 : ℝ)..t, (lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s) + 6 * exp (-M)) =
      lv.Q ^ 200 * (∫ s in (0 : ℝ)..t, (E_prev s + eps ^ 2 * m_prev s)) + t * (6 * exp (-M)) := by
    have h1 : IntervalIntegrable (fun s => lv.Q ^ 200 * (E_prev s + eps ^ 2 * m_prev s)) volume 0 t :=
      (continuousOn_const.mul ((hE_prev_cont.mono (Icc_subset_Icc_right ht.2)).add
        (continuousOn_const.mul (hm_prev_cont.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hsplit_rhs] at hdiff_0t
  have h6t : t * (6 * exp (-M)) + exp (-M) ≤ exp (-M / 2) := by
    have h1 : t * (6 * exp (-M)) + exp (-M) ≤ (6 * lv.T + 1) * exp (-M) := by
      have : t ≤ lv.T := ht.2
      nlinarith only [this, exp_pos (-M)]
    exact h1.trans hc_add_E
  change ∫ z in cell, H t z ≤ lv.Q ^ 200 * (∫ s in (0 : ℝ)..t, (E_prev s + eps ^ 2 * m_prev s)) + exp (-M / 2)
  linarith only [hdiff_0t, hinit0, h6t]


end Local

end SQG
