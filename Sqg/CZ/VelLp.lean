/-
Category B2b (`SQG.CZ_velocity_Lp_bound`): Periodic Riesz transform `L^p(𝕋²)` bound with explicit
`O(p)` constant over `3 ≤ p < ∞` (`sqg.tex` §2.1, eq. `(e:riesz)`, second inequality).

Strategy (deduced directly from `Kd_Lp_bound_proved` + `Sqg.Torus.KernelRepr`, zero circularity
with `Sqg.ExternalResults` or `Sqg.Choice.Kernel`):
1. Fix a Gevrey bump `ϱ` (`exists_gevreyBump`) and radius `d = 1` (note `1 < π`).
2. Define `nearK1 ϱ w = (-k1 ϱ (w.2, w.1), k1 ϱ w)` and `farK1 ϱ w = velKernel w - nearK1 ϱ w`.
   Show `farK1 ϱ` is odd, agrees with `kernelTail` on `{‖w‖ < 1/2}`, is continuous and uniformly
   bounded on `cell = [-π, π]²`, and satisfies `∫ y in cell, farK1 ϱ y = 0`.
3. For any smooth `2π`-periodic `f` with SQG velocity `u`, localize `f` via
   `χ(z) = ϱ(z.1 / (4π)) ϱ(z.2 / (4π))` (`1` on `[-2π, 2π]²`, `0` outside `[-4π, 4π]²`).
   For every `z ∈ cell`, prove by 1D integration by parts on `[-π, π]` and
   `Repr.velKernel_repr_centered` that
   `u z = Kd ϱ 1 (χ * f) z + ∫ y in cell, f (z - y) • farK1 ϱ y`.
4. Bound the near term by `Kd_Lp_bound_proved ϱ 1 zero_lt_one p (by linarith)` together with
   `∫ |χ * f|^p ≤ 25 ∫_{cell} |f|^p` (covering `[-4π, 4π]²` by 25 lattice translates of `cell`),
   and bound the far term by Hölder on `cell` + periodicity `Repr.iterated_cell_shift`.
-/
import Sqg.CZ.KdLp
import Sqg.Torus.KernelRepr

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.CZ

/-! ### 1. Near/far kernel split at `d = 1` on `cell = [-π, π]²` -/

/-- Explicit near kernel `J∇(Gcut ϱ 1)` off the origin, set to `0` at `0`. -/
def nearK1 (ϱ : GevreyBump) (w : ℝ × ℝ) : ℝ × ℝ :=
  (-k1 ϱ (w.2, w.1), k1 ϱ w)

/-- Far kernel `velKernel - nearK1 ϱ` on the torus. -/
def farK1 (ϱ : GevreyBump) (w : ℝ × ℝ) : ℝ × ℝ :=
  velKernel w - nearK1 ϱ w

lemma deriv_bump_neg (ϱ : GevreyBump) (t : ℝ) : deriv ϱ.toFun (-t) = -deriv ϱ.toFun t := by
  have h : HasDerivAt (fun s : ℝ => ϱ.toFun (-s)) (-deriv ϱ.toFun (-t)) t := by
    have h1 := ((ϱ.smooth.differentiable (by simp) (-t)).hasDerivAt).comp t (hasDerivAt_id t).neg
    exact h1.congr_deriv (by ring)
  have heq : (fun s : ℝ => ϱ.toFun (-s)) = ϱ.toFun := funext ϱ.even
  rw [heq] at h
  linarith [h.deriv]

lemma k1_neg (ϱ : GevreyBump) (w : ℝ × ℝ) : k1 ϱ (-w) = -k1 ϱ w := by
  by_cases hw : w = 0
  · subst hw; simp [k1]
  · have hne : -w ≠ 0 := neg_ne_zero.2 hw
    simp only [k1, hw, hne, ↓reduceIte, Prod.fst_neg, Prod.snd_neg, deriv_bump_neg, ϱ.even,
      neg_sq]
    ring

lemma nearK1_neg (ϱ : GevreyBump) (w : ℝ × ℝ) : nearK1 ϱ (-w) = -nearK1 ϱ w := by
  ext
  · simp only [nearK1, Prod.fst_neg, Prod.snd_neg]
    have : (-w.2, -w.1) = -(w.2, w.1) := rfl
    rw [this, k1_neg]
  · simp only [nearK1, Prod.snd_neg, k1_neg]

lemma farK1_neg (ϱ : GevreyBump) (w : ℝ × ℝ) : farK1 ϱ (-w) = -farK1 ϱ w := by
  simp only [farK1, velKernel_odd, nearK1_neg, neg_sub, sub_neg_eq_add]
  abel

lemma nearK1_eq_euclidKernel_of_lt_half (ϱ : GevreyBump) {w : ℝ × ℝ} (hw : ‖w‖ < 1 / 2) :
    nearK1 ϱ w = euclidKernel w := by
  by_cases h0 : w = 0
  · subst h0; simp [nearK1, k1, euclidKernel]
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hw
    have h1 : ϱ.toFun w.1 = 1 := ϱ.one w.1 hw.1.le
    have h2 : ϱ.toFun w.2 = 1 := ϱ.one w.2 hw.2.le
    have hd : ∀ t : ℝ, |t| < 1 / 2 → deriv ϱ.toFun t = 0 := fun t ht => by
      have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        have hopen : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_lt continuous_abs continuous_const
        filter_upwards [hopen.mem_nhds ht] with s hs using ϱ.one s hs.le
      rw [hev.deriv_eq, deriv_const]
    have hne_sw : (w.2, w.1) ≠ (0 : ℝ × ℝ) := fun h =>
      h0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    ext
    · simp only [nearK1, k1, hne_sw, ↓reduceIte, hd w.2 hw.2, h1, h2, euclidKernel, elen]
      have hsq : w.2 ^ 2 + w.1 ^ 2 = w.1 ^ 2 + w.2 ^ 2 := add_comm _ _
      rw [hsq]; ring
    · simp only [nearK1, k1, h0, ↓reduceIte, hd w.1 hw.1, h1, h2, euclidKernel, elen]
      ring

lemma continuousOn_farK1_cell (ϱ : GevreyBump) : ContinuousOn (farK1 ϱ) cell := by
  intro w hw
  by_cases hsmall : ‖w‖ < 1 / 2
  · have hc : ContinuousAt kernelTail w :=
      (KernelAux.kernelTail_contDiffAt (by linarith [pi_gt_three])).continuousAt
    have hev : farK1 ϱ =ᶠ[𝓝 w] kernelTail := by
      have hopen : IsOpen {z : ℝ × ℝ | ‖z‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hsmall] with z hz
      simp only [farK1, nearK1_eq_euclidKernel_of_lt_half ϱ hz, KernelAux.velKernel_eq_add,
        Pi.add_apply, add_sub_cancel_left]
    exact (hc.congr hev.symm).continuousWithinAt
  · push Not at hsmall
    have hne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hsmall; linarith
    have hoff : w ∈ offLattice := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact hne (hn.trans (by simp [latticePt]))
      · have hnorm_ge : 2 * π ≤ ‖latticePt n‖ := by
          simp only [latticePt, Prod.norm_def, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos pi_pos]
          rcases not_and_or.mp (fun ⟨h1, h2⟩ => hn0 (Prod.ext h1 h2)) with h1 | h2
          · have hge1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
            exact le_trans (by nlinarith [pi_pos]) (le_max_left _ _)
          · have hge1 : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
            exact le_trans (by nlinarith [pi_pos]) (le_max_right _ _)
        have hw_le : ‖w‖ ≤ π := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (abs_le.2 hw.1) (abs_le.2 hw.2)
        rw [hn] at hw_le
        linarith [pi_pos]
    have hc_vel : ContinuousAt velKernel w := by
      have hnhds : offLattice ∈ 𝓝 w := by
        refine Filter.mem_of_superset (ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 4)) fun z hz => ?_
        rw [mem_ball, dist_eq_norm] at hz
        intro n hn
        rcases eq_or_ne n 0 with rfl | hn0
        · have hz0 : z = 0 := hn.trans (by simp [latticePt])
          rw [hz0, zero_sub, norm_neg] at hz; linarith
        · have hnorm_ge : 2 * π ≤ ‖latticePt n‖ := by
            simp only [latticePt, Prod.norm_def, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos pi_pos]
            rcases not_and_or.mp (fun ⟨h1, h2⟩ => hn0 (Prod.ext h1 h2)) with h1 | h2
            · have hge1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
              exact le_trans (by nlinarith [pi_pos]) (le_max_left _ _)
            · have hge1 : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
              exact le_trans (by nlinarith [pi_pos]) (le_max_right _ _)
          have hw_le : ‖w‖ ≤ π := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            exact max_le (abs_le.2 hw.1) (abs_le.2 hw.2)
          have hz_le : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - w) w
          rw [hn] at hz hz_le
          linarith [pi_gt_three]
      exact (velKernel_contDiffOn w hoff).continuousWithinAt.continuousAt hnhds
    have hne_sw : (w.2, w.1) ≠ (0 : ℝ × ℝ) := fun h =>
      hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hc_k1 : ContinuousAt (k1 ϱ) w :=
      (continuousOn_k1_compl_zero ϱ w hne).continuousAt (isOpen_compl_singleton.mem_nhds hne)
    have hc_k1_sw : ContinuousAt (fun z : ℝ × ℝ => k1 ϱ (z.2, z.1)) w :=
      ContinuousAt.comp (g := k1 ϱ) (f := Prod.swap)
        ((continuousOn_k1_compl_zero ϱ (w.2, w.1) hne_sw).continuousAt
          (isOpen_compl_singleton.mem_nhds hne_sw))
        continuous_swap.continuousAt
    have hc_near : ContinuousAt (nearK1 ϱ) w := hc_k1_sw.neg.prodMk hc_k1
    exact (hc_vel.sub hc_near).continuousWithinAt

lemma integral_cell_farK1_eq_zero (ϱ : GevreyBump) : ∫ y in cell, farK1 ϱ y = 0 := by
  have hcell_neg : ∀ y : ℝ × ℝ, -y ∈ cell ↔ y ∈ cell := fun ⟨x, y⟩ => by
    simp only [cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [← integral_indicator Repr.measurableSet_cell]
  have hneg := integral_neg_eq_self (Set.indicator cell (farK1 ϱ)) (volume : Measure (ℝ × ℝ))
  have h1 : ∫ y : ℝ × ℝ, Set.indicator cell (farK1 ϱ) (-y) =
      -(∫ y : ℝ × ℝ, Set.indicator cell (farK1 ϱ) y) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ cell
    · rw [Set.indicator_of_mem ((hcell_neg y).2 hy), Set.indicator_of_mem hy, farK1_neg]
    · rw [Set.indicator_of_notMem (mt (hcell_neg y).1 hy), Set.indicator_of_notMem hy, neg_zero]
  have h2 : ∫ y : ℝ × ℝ, Set.indicator cell (farK1 ϱ) y =
      -(∫ y : ℝ × ℝ, Set.indicator cell (farK1 ϱ) y) :=
    hneg.symm.trans h1
  have h3 : (2 : ℝ) • (∫ y : ℝ × ℝ, Set.indicator cell (farK1 ϱ) y) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h2
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

lemma exists_norm_nearK1_le (ϱ : GevreyBump) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ w : ℝ × ℝ, w ≠ 0 → ‖nearK1 ϱ w‖ ≤ C_k * (‖w‖ ^ (2 : ℕ))⁻¹ := by
  obtain ⟨B, hB1, _, hB1', _⟩ := bump_deriv_bounds ϱ
  refine ⟨B + 1, by positivity, fun w hw => ?_⟩
  have hk1_bd : ∀ z : ℝ × ℝ, z ≠ 0 → |k1 ϱ z| ≤ (B + 1) * (‖z‖ ^ (2 : ℕ))⁻¹ := fun z hz => by
    by_cases hz1 : 1 < ‖z‖
    · rw [k1_eq_zero_of_gt_one ϱ hz1, abs_zero]; positivity
    · push Not at hz1
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hsq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        rcases not_and_or.mp (fun ⟨h1, h2⟩ => hz (Prod.ext h1 h2)) with h1 | h2
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg z.2]
        · linarith [sq_pos_of_ne_zero h2, sq_nonneg z.1]
      set s : ℝ := √(z.1 ^ 2 + z.2 ^ 2)
      have hnorm_le_s : ‖z‖ ≤ s := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        refine max_le ?_ ?_
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
      have hs_pos : 0 < s := hnorm_pos.trans_le hnorm_le_s
      have hz1_le : |z.1| ≤ s := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have h1_inv : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hnorm_pos).2 hz1
      have hinv12 : ‖z‖⁻¹ ≤ (‖z‖ ^ 2)⁻¹ := by
        calc ‖z‖⁻¹ = ‖z‖⁻¹ * 1 := (mul_one _).symm
          _ ≤ ‖z‖⁻¹ * ‖z‖⁻¹ := by gcongr
          _ = (‖z‖ ^ 2)⁻¹ := by field_simp
      have hs_inv1 : (2 * π * s)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ := by
        calc (2 * π * s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs_pos (by nlinarith [pi_gt_three])
          _ ≤ ‖z‖⁻¹ := inv_anti₀ hnorm_pos hnorm_le_s
          _ ≤ (‖z‖ ^ 2)⁻¹ := hinv12
      have hs_inv2 : |z.1| / (2 * π * s ^ 3) ≤ (‖z‖ ^ 2)⁻¹ := by
        calc |z.1| / (2 * π * s ^ 3) ≤ s / (2 * π * s ^ 3) := by gcongr
          _ = (2 * π * s ^ 2)⁻¹ := by field_simp
          _ ≤ (s ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith [pi_gt_three, sq_pos_of_pos hs_pos])
          _ ≤ (‖z‖ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hnorm_pos) (pow_le_pow_left₀ hnorm_pos.le hnorm_le_s 2)
      simp only [k1, hz, ↓reduceIte]
      have hϱ1 : |ϱ.toFun z.1| ≤ 1 := by have r := ϱ.range z.1; rw [abs_of_nonneg r.1]; exact r.2
      have hϱ2 : |ϱ.toFun z.2| ≤ 1 := by have r := ϱ.range z.2; rw [abs_of_nonneg r.1]; exact r.2
      have ht1 : |(deriv ϱ.toFun z.1 * ϱ.toFun z.2) / (2 * π * s)| ≤ B * (‖z‖ ^ 2)⁻¹ := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * s), div_eq_mul_inv]
        have h12 : |deriv ϱ.toFun z.1| * |ϱ.toFun z.2| ≤ B := by
          have := mul_le_mul (hB1' z.1) hϱ2 (abs_nonneg _) (by positivity)
          linarith
        exact mul_le_mul h12 hs_inv1 (by positivity) (by positivity)
      have ht2 : |(ϱ.toFun z.1 * ϱ.toFun z.2 * z.1) / (2 * π * s ^ 3)| ≤ (‖z‖ ^ 2)⁻¹ := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * s ^ 3), mul_div_assoc]
        have h12 : |ϱ.toFun z.1| * |ϱ.toFun z.2| ≤ 1 :=
          (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul h12 hs_inv2 (by positivity) zero_le_one).trans_eq (one_mul _)
      have htri := abs_sub ((deriv ϱ.toFun z.1 * ϱ.toFun z.2) / (2 * π * s))
        ((ϱ.toFun z.1 * ϱ.toFun z.2 * z.1) / (2 * π * s ^ 3))
      linarith
  have hne_sw : (w.2, w.1) ≠ (0 : ℝ × ℝ) := fun h =>
    hw (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  have hnorm_sw : ‖(w.2, w.1)‖ = ‖w‖ := by
    rw [Prod.norm_def, Prod.norm_def, max_comm]
  rw [nearK1, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  exact max_le (by rw [← hnorm_sw]; exact hk1_bd (w.2, w.1) hne_sw) (hk1_bd w hw)

/-! ### 2. Localization cutoff `χ` and near/far decomposition on `cell` -/

/-- Smooth cutoff equal to `1` on `[-2π, 2π]²` and vanishing outside `[-4π, 4π]²`. -/
def cellCutoff (ϱ : GevreyBump) (z : ℝ × ℝ) : ℝ :=
  ϱ.toFun (z.1 / (4 * π)) * ϱ.toFun (z.2 / (4 * π))

lemma cellCutoff_one_of_le_two_pi (ϱ : GevreyBump) {z : ℝ × ℝ} (hz : ‖z‖ ≤ 2 * π) :
    cellCutoff ϱ z = 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  have h1 : |z.1 / (4 * π)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), div_le_iff₀ (by positivity)]; linarith [hz.1]
  have h2 : |z.2 / (4 * π)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), div_le_iff₀ (by positivity)]; linarith [hz.2]
  simp [cellCutoff, ϱ.one _ h1, ϱ.one _ h2]

lemma cellCutoff_zero_of_gt_four_pi (ϱ : GevreyBump) {z : ℝ × ℝ} (hz : 4 * π < ‖z‖) :
    cellCutoff ϱ z = 0 := by
  obtain ⟨r₀, hr₀, hsupp⟩ := ϱ.support
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hz
  rcases hz with h1 | h2
  · have hge : r₀ ≤ |z.1 / (4 * π)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), le_div_iff₀ (by positivity)]
      nlinarith [pi_pos]
    simp [cellCutoff, hsupp _ hge]
  · have hge : r₀ ≤ |z.2 / (4 * π)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), le_div_iff₀ (by positivity)]
      nlinarith [pi_pos]
    simp [cellCutoff, hsupp _ hge]

lemma cellCutoff_range (ϱ : GevreyBump) (z : ℝ × ℝ) :
    0 ≤ cellCutoff ϱ z ∧ cellCutoff ϱ z ≤ 1 := by
  have h1 := ϱ.range (z.1 / (4 * π))
  have h2 := ϱ.range (z.2 / (4 * π))
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)⟩

lemma cellCutoff_mul_cc1 (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (fun z => cellCutoff ϱ z * f z) ∧
    HasCompactSupport (fun z => cellCutoff ϱ z * f z) := by
  have hχ : ContDiff ℝ ∞ (cellCutoff ϱ) :=
    (ϱ.smooth.comp (contDiff_fst.div_const (4 * π))).mul
      (ϱ.smooth.comp (contDiff_snd.div_const (4 * π)))
  refine ⟨(hχ.mul hf).of_le (by simp), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (4 * π)) ?_
  intro z hz
  by_contra hnot
  rw [mem_closedBall, dist_zero_right] at hnot; push Not at hnot
  exact hz (by simp [cellCutoff_zero_of_gt_four_pi ϱ hnot])

set_option maxHeartbeats 400000 in
/-- 1D IBP on `cell`: for `z ∈ cell`, `Kd ϱ 1 (χ * f) z = ∫ y in cell, (f (z - y) - f z) • nearK1 ϱ y`. -/
lemma Kd_one_cutoff_eq_nearK1_cell (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (_hper : Periodic2 f) {z : ℝ × ℝ} (hz : z ∈ cell) :
    IntegrableOn (fun y => (f (z - y) - f z) • nearK1 ϱ y) cell ∧
    Kd ϱ 1 (fun w => cellCutoff ϱ w * f w) z = ∫ y in cell, (f (z - y) - f z) • nearK1 ϱ y := by
  set fχ : ℝ × ℝ → ℝ := fun w => cellCutoff ϱ w * f w
  obtain ⟨hfχ_cd, hfχ_supp⟩ := cellCutoff_mul_cc1 ϱ hf
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_norm_nearK1_le ϱ
  -- Lipschitz bound on `f (z - y) - f z` for `y ∈ cell`
  have hlip : ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ y ∈ cell, |f (z - y) - f z| ≤ Lf * ‖y‖ := by
    have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    obtain ⟨M, hM⟩ := (isCompact_closedBall z π).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have hyn : ‖y‖ ≤ π := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.2 hy.1) (abs_le.2 hy.2)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := closedBall z π) (f := f)
      (C := max M 0) (fun w _ => (hf.differentiable (by simp)).differentiableAt)
      (fun w hw => (hM w hw).trans (le_max_left _ _)) (convex_closedBall z π)
      (mem_closedBall_self pi_pos.le)
      (show z - y ∈ closedBall z π by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hyn)
    rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs] at h
    exact h
  obtain ⟨Lf, hLf0, hLf⟩ := hlip
  have hI_near : IntegrableOn (fun y => (f (z - y) - f z) • nearK1 ϱ y) cell := by
    have hmeas : AEStronglyMeasurable (fun y => (f (z - y) - f z) • nearK1 ϱ y) (volume.restrict cell) := by
      have h1 : Continuous fun y : ℝ × ℝ => f (z - y) - f z :=
        (hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
      have h2 : Measurable (nearK1 ϱ) :=
        ((measurable_k1 ϱ).comp measurable_swap).neg.prodMk (measurable_k1 ϱ)
      exact (h1.measurable.smul h2).aestronglyMeasurable
    refine (Repr.integrableOn_inv_norm_cell.const_mul (Lf * Ck)).mono' hmeas ?_
    have hae : ∀ᵐ y ∂(volume.restrict cell), y ∈ cell ∧ y ≠ 0 := by
      have h1 : ∀ᵐ y ∂(volume.restrict cell), y ∈ cell := ae_restrict_mem Repr.measurableSet_cell
      have h2 : ∀ᵐ y ∂(volume.restrict cell), y ≠ 0 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
      filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
    filter_upwards [hae] with y ⟨hyc, hy0⟩
    rw [norm_smul, Real.norm_eq_abs]
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    calc |f (z - y) - f z| * ‖nearK1 ϱ y‖
        ≤ (Lf * ‖y‖) * (Ck * (‖y‖ ^ 2)⁻¹) := mul_le_mul (hLf y hyc) (hCk y hy0) (norm_nonneg _) (by positivity)
      _ = Lf * Ck * ‖y‖⁻¹ := by field_simp
  refine ⟨hI_near, ?_⟩
  -- For `y ∈ cell` with `‖y‖ ≤ 1`, `‖z - y‖ ≤ π + 1 < 2π`, so `fderiv ℝ fχ (z - y) = fderiv ℝ f (z - y)`
  have hfχ_fderiv : ∀ y : ℝ × ℝ, ‖y‖ ≤ 1 → fderiv ℝ fχ (z - y) = fderiv ℝ f (z - y) := by
    intro y hy
    have hz_le : ‖z‖ ≤ π := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.2 hz.1) (abs_le.2 hz.2)
    have hzy : ‖z - y‖ < 2 * π := by
      calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
        _ ≤ π + 1 := add_le_add hz_le hy
        _ < 2 * π := by linarith [pi_gt_three]
    have hev : fχ =ᶠ[𝓝 (z - y)] f := by
      have hopen : IsOpen {w : ℝ × ℝ | ‖w‖ < 2 * π} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hzy] with w hw
      simp only [fχ, cellCutoff_one_of_le_two_pi ϱ hw.le, one_mul]
    exact hev.fderiv_eq
  -- First prove the horizontal IBP identity for `v = (1, 0)` (and identically for `v = (0, 1)`)
  have hibp_fst : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ fχ (z - y) (1, 0) =
      ∫ y in cell, (f (z - y) - f z) * k1 ϱ y := by
    have h1 : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ fχ (z - y) (1, 0) =
        ∫ y in cell, Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0) := by
      rw [← integral_indicator Repr.measurableSet_cell]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy1 : ‖y‖ ≤ 1
      · have hyc : y ∈ cell := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy1
          exact ⟨abs_le.1 (hy1.1.trans (by linarith [pi_gt_three])),
            abs_le.1 (hy1.2.trans (by linarith [pi_gt_three]))⟩
        rw [Set.indicator_of_mem hyc, hfχ_fderiv y hy1]
      · push Not at hy1
        rw [Gcut_one_eq_zero_of_gt_one ϱ hy1, zero_mul]
        by_cases hyc : y ∈ cell
        · rw [Set.indicator_of_mem hyc, Gcut_one_eq_zero_of_gt_one ϱ hy1, zero_mul]
        · rw [Set.indicator_of_notMem hyc]
    rw [h1]
    have hI1 : IntegrableOn (fun y => Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0)) cell := by
      have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall z π).exists_bound_of_continuousOn hcont.continuousOn
      refine ((integrable_Gcut_one ϱ).integrableOn.norm.const_mul (max M1 0)).mono' ?_ ?_
      · have h2 : Continuous fun y : ℝ × ℝ => fderiv ℝ f (z - y) (1, 0) :=
          (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
            (hcont.comp (continuous_const.sub continuous_id))
        exact ((measurable_Gcut ϱ 1).mul h2.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        have hyn : ‖y‖ ≤ π := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (abs_le.2 hy.1) (abs_le.2 hy.2)
        have hzy : z - y ∈ closedBall z π := by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hyn
        have hle : |fderiv ℝ f (z - y) (1, 0)| ≤ max M1 0 := by
          have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f (z - y)) (1, 0)
          have hnorm : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
          rw [hnorm, mul_one, Real.norm_eq_abs] at h
          exact h.trans ((hM1 _ hzy).trans (le_max_left _ _))
        calc |Gcut ϱ 1 y| * |fderiv ℝ f (z - y) (1, 0)|
            ≤ |Gcut ϱ 1 y| * max M1 0 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = max M1 0 * ‖Gcut ϱ 1 y‖ := by rw [Real.norm_eq_abs]; ring
    have hI2 : IntegrableOn (fun y => (f (z - y) - f z) * k1 ϱ y) cell := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hI_near
      exact h.congr (Eventually.of_forall fun y => by simp [nearK1, smul_eq_mul])
    have hI1p : Integrable (fun y => Gcut ϱ 1 y * fderiv ℝ f (z - y) (1, 0))
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hI2p : Integrable (fun y => (f (z - y) - f z) * k1 ϱ y)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [cell, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_symm _ hI1p, integral_prod_symm _ hI2p]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hae : ∀ᵐ y2 : ℝ, y2 ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
    filter_upwards [hae] with y2 hy2 _
    have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
    rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hu : ∀ x ∈ uIcc (-π) π,
        HasDerivAt (fun t => Gcut ϱ 1 (t, y2)) (k1 ϱ (x, y2)) x := fun x _ =>
      hasDerivAt_Gcut_one_fst ϱ (w := (x, y2)) (fun h => hy2 (congrArg Prod.snd h))
    have hv : ∀ x ∈ uIcc (-π) π,
        HasDerivAt (fun t => f (z - (t, y2)) - f z) (-fderiv ℝ f (z - (x, y2)) (1, 0)) x := by
      intro x _
      have hline : HasDerivAt (fun t : ℝ => z - (t, y2)) (-((1 : ℝ), (0 : ℝ))) x := by
        have h1 : HasDerivAt (fun t : ℝ => z.1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub z.1
        have h2 : HasDerivAt (fun _ : ℝ => z.2 - y2) 0 x := hasDerivAt_const x _
        have heq : (fun t : ℝ => z - (t, y2)) = fun t : ℝ => (z.1 - t, z.2 - y2) := by funext t; ext <;> rfl
        rw [heq]; simpa using h1.prodMk h2
      have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hline).sub_const (f z)
      rw [map_neg] at hc; exact hc
    have hu'_cont : ContinuousOn (fun x => k1 ϱ (x, y2)) (uIcc (-π) π) := by
      refine (continuousOn_k1_compl_zero ϱ).comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro x _; exact fun h => hy2 (congrArg Prod.snd h)
    have hv'_cont : ContinuousOn (fun x => -fderiv ℝ f (z - (x, y2)) (1, 0)) (uIcc (-π) π) := by
      have : Continuous fun x : ℝ => -fderiv ℝ f (z - (x, y2)) (1, 0) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
          ((hf.continuous_fderiv (by simp)).comp
            (continuous_const.sub (continuous_id.prodMk continuous_const)))).neg
      exact this.continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
    have hbdy_pos : Gcut ϱ 1 (π, y2) = 0 :=
      Gcut_one_eq_zero_of_gt_one ϱ (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]
        exact lt_of_lt_of_le (by linarith [pi_gt_three]) (le_max_left _ _))
    have hbdy_neg : Gcut ϱ 1 (-π, y2) = 0 :=
      Gcut_one_eq_zero_of_gt_one ϱ (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos pi_pos]
        exact lt_of_lt_of_le (by linarith [pi_gt_three]) (le_max_left _ _))
    rw [hbdy_pos, hbdy_neg] at hibp
    simp only [zero_mul, sub_zero, zero_sub, mul_neg, intervalIntegral.integral_neg] at hibp
    have hibp' : ∫ x in (-π)..π, Gcut ϱ 1 (x, y2) * fderiv ℝ f (z - (x, y2)) (1, 0) =
        ∫ x in (-π)..π, k1 ϱ (x, y2) * (f (z - (x, y2)) - f z) := neg_inj.mp hibp
    rw [hibp']
    exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
  -- Second prove the vertical IBP identity for `v = (0, 1)` by coordinate-swap symmetry
  have hibp_snd : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ fχ (z - y) (0, 1) =
      ∫ y in cell, (f (z - y) - f z) * k1 ϱ (y.2, y.1) := by
    have h1 : ∫ y : ℝ × ℝ, Gcut ϱ 1 y * fderiv ℝ fχ (z - y) (0, 1) =
        ∫ y in cell, Gcut ϱ 1 y * fderiv ℝ f (z - y) (0, 1) := by
      rw [← integral_indicator Repr.measurableSet_cell]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy1 : ‖y‖ ≤ 1
      · have hyc : y ∈ cell := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy1
          exact ⟨abs_le.1 (hy1.1.trans (by linarith [pi_gt_three])),
            abs_le.1 (hy1.2.trans (by linarith [pi_gt_three]))⟩
        rw [Set.indicator_of_mem hyc, hfχ_fderiv y hy1]
      · push Not at hy1
        rw [Gcut_one_eq_zero_of_gt_one ϱ hy1, zero_mul]
        by_cases hyc : y ∈ cell
        · rw [Set.indicator_of_mem hyc, Gcut_one_eq_zero_of_gt_one ϱ hy1, zero_mul]
        · rw [Set.indicator_of_notMem hyc]
    rw [h1]
    have hI1 : IntegrableOn (fun y => Gcut ϱ 1 y * fderiv ℝ f (z - y) (0, 1)) cell := by
      have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall z π).exists_bound_of_continuousOn hcont.continuousOn
      refine ((integrable_Gcut_one ϱ).integrableOn.norm.const_mul (max M1 0)).mono' ?_ ?_
      · have h2 : Continuous fun y : ℝ × ℝ => fderiv ℝ f (z - y) (0, 1) :=
          (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
            (hcont.comp (continuous_const.sub continuous_id))
        exact ((measurable_Gcut ϱ 1).mul h2.measurable).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem Repr.measurableSet_cell] with y hy
        rw [Real.norm_eq_abs, abs_mul]
        have hyn : ‖y‖ ≤ π := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (abs_le.2 hy.1) (abs_le.2 hy.2)
        have hzy : z - y ∈ closedBall z π := by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hyn
        have hle : |fderiv ℝ f (z - y) (0, 1)| ≤ max M1 0 := by
          have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f (z - y)) (0, 1)
          have hnorm : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
          rw [hnorm, mul_one, Real.norm_eq_abs] at h
          exact h.trans ((hM1 _ hzy).trans (le_max_left _ _))
        calc |Gcut ϱ 1 y| * |fderiv ℝ f (z - y) (0, 1)|
            ≤ |Gcut ϱ 1 y| * max M1 0 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = max M1 0 * ‖Gcut ϱ 1 y‖ := by rw [Real.norm_eq_abs]; ring
    have hI2 : IntegrableOn (fun y => (f (z - y) - f z) * k1 ϱ (y.2, y.1)) cell := by
      have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hI_near).neg
      exact h.congr (Eventually.of_forall fun y => by simp [nearK1, smul_eq_mul, mul_neg])
    rw [cell, Measure.volume_eq_prod, setIntegral_prod _ hI1, setIntegral_prod _ hI2]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hae : ∀ᵐ y1 : ℝ, y1 ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
    filter_upwards [hae] with y1 hy1 _
    have hle : (-π : ℝ) ≤ π := by linarith [pi_pos]
    rw [← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
    have hG_symm : (fun t : ℝ => Gcut ϱ 1 (y1, t)) = fun t : ℝ => Gcut ϱ 1 (t, y1) :=
      funext fun t => by simp only [Gcut]; ring_nf
    have hu : ∀ y ∈ uIcc (-π) π,
        HasDerivAt (fun t => Gcut ϱ 1 (y1, t)) (k1 ϱ (y, y1)) y := fun y _ => by
      rw [hG_symm]
      exact hasDerivAt_Gcut_one_fst ϱ (w := (y, y1)) (fun h => hy1 (congrArg Prod.snd h))
    have hv : ∀ y ∈ uIcc (-π) π,
        HasDerivAt (fun t => f (z - (y1, t)) - f z) (-fderiv ℝ f (z - (y1, y)) (0, 1)) y := by
      intro y _
      have hline : HasDerivAt (fun t : ℝ => z - (y1, t)) (-((0 : ℝ), (1 : ℝ))) y := by
        have h1 : HasDerivAt (fun _ : ℝ => z.1 - y1) 0 y := hasDerivAt_const y _
        have h2 : HasDerivAt (fun t : ℝ => z.2 - t) (-1) y := by simpa using (hasDerivAt_id y).const_sub z.2
        have heq : (fun t : ℝ => z - (y1, t)) = fun t : ℝ => (z.1 - y1, z.2 - t) := by funext t; ext <;> rfl
        rw [heq]; simpa using h1.prodMk h2
      have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hline).sub_const (f z)
      rw [map_neg] at hc; exact hc
    have hu'_cont : ContinuousOn (fun y => k1 ϱ (y, y1)) (uIcc (-π) π) := by
      refine (continuousOn_k1_compl_zero ϱ).comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro y _; exact fun h => hy1 (congrArg Prod.snd h)
    have hv'_cont : ContinuousOn (fun y => -fderiv ℝ f (z - (y1, y)) (0, 1)) (uIcc (-π) π) := by
      have : Continuous fun y : ℝ => -fderiv ℝ f (z - (y1, y)) (0, 1) :=
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
          ((hf.continuous_fderiv (by simp)).comp
            (continuous_const.sub (continuous_const.prodMk continuous_id)))).neg
      exact this.continuousOn
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
    have hbdy_pos : Gcut ϱ 1 (y1, π) = 0 :=
      Gcut_one_eq_zero_of_gt_one ϱ (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pi_pos]
        exact lt_of_lt_of_le (by linarith [pi_gt_three]) (le_max_right _ _))
    have hbdy_neg : Gcut ϱ 1 (y1, -π) = 0 :=
      Gcut_one_eq_zero_of_gt_one ϱ (by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos pi_pos]
        exact lt_of_lt_of_le (by linarith [pi_gt_three]) (le_max_right _ _))
    rw [hbdy_pos, hbdy_neg] at hibp
    simp only [zero_mul, sub_zero, zero_sub, mul_neg, intervalIntegral.integral_neg] at hibp
    have hibp' : ∫ y in (-π)..π, Gcut ϱ 1 (y1, y) * fderiv ℝ f (z - (y1, y)) (0, 1) =
        ∫ y in (-π)..π, k1 ϱ (y, y1) * (f (z - (y1, y)) - f z) := neg_inj.mp hibp
    rw [hibp']
    exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
  -- Combine both components
  rw [Kd_one_apply ϱ hfχ_cd hfχ_supp z, hibp_fst, hibp_snd]
  refine Prod.ext ?_ ?_
  · have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hI_near
    rw [show (∫ y in cell, (f (z - y) - f z) • nearK1 ϱ y).1 =
        ∫ y in cell, ((f (z - y) - f z) • nearK1 ϱ y).1 from hfst.symm]
    simp only [nearK1, Prod.smul_fst, smul_eq_mul, mul_neg, integral_neg]
  · have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hI_near
    rw [show (∫ y in cell, (f (z - y) - f z) • nearK1 ϱ y).2 =
        ∫ y in cell, ((f (z - y) - f z) • nearK1 ϱ y).2 from hsnd.symm]
    simp only [nearK1, Prod.smul_snd, smul_eq_mul]

/-- Exact near + far decomposition on `cell`:
`u z = Kd ϱ 1 (χ * f) z + ∫ y in cell, f (z - y) • farK1 ϱ y`. -/
lemma vel_decomp_cell (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (hu : IsSQGVelocity f u)
    {z : ℝ × ℝ} (hz : z ∈ cell) :
    u z = Kd ϱ 1 (fun w => cellCutoff ϱ w * f w) z + ∫ y in cell, f (z - y) • farK1 ϱ y := by
  obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hf hper hu z
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hIv : IntegrableOn (fun y => (f (z - y) - f z) • velKernel y) cell := by
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => (f (z + y) - f z) • velKernel (-y)) (s := cell)).mpr hIv_c
    rw [hcell_neg] at h1
    exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.measurableSet_cell
  have huv : u z = ∫ y in cell, (f (z - y) - f z) • velKernel y := by
    rw [huv_c]
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => (f (z + y) - f z) • velKernel (-y)) cell
    rw [hcell_neg] at h1
    simpa [sub_eq_add_neg] using h1.symm
  obtain ⟨hIk, hKd⟩ := Kd_one_cutoff_eq_nearK1_cell ϱ hf hper hz
  have hdiff : u z - Kd ϱ 1 (fun w => cellCutoff ϱ w * f w) z =
      ∫ y in cell, f (z - y) • farK1 ϱ y := by
    rw [huv, hKd, ← integral_sub hIv hIk]
    have hsub : (fun y => (f (z - y) - f z) • velKernel y - (f (z - y) - f z) • nearK1 ϱ y) =
        fun y => f (z - y) • farK1 ϱ y - f z • farK1 ϱ y := by
      funext y; rw [← smul_sub, ← farK1, sub_smul]
    rw [hsub]
    have hfk_cont := continuousOn_farK1_cell ϱ
    have h1 : IntegrableOn (fun y => f (z - y) • farK1 ϱ y) cell :=
      ((hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul
        hfk_cont).integrableOn_compact Repr.isCompact_cell
    have h2 : IntegrableOn (fun y => f z • farK1 ϱ y) cell :=
      (hfk_cont.integrableOn_compact Repr.isCompact_cell).smul (f z)
    rw [integral_sub h1 h2, integral_smul, integral_cell_farK1_eq_zero ϱ, smul_zero, sub_zero]
  exact eq_add_of_sub_eq' hdiff

/-! ### 3. `L^p(cell)` bounds for the localized input and far convolution, and closure of B2b -/

/-- Covering `[-4π, 4π]²` by 25 lattice translates of `cell` gives
`∫ |χ * f|^p ≤ 25 * ∫_{cell} |f|^p` for any `2π`-periodic continuous `f`. -/
lemma integral_cutoff_rpow_le (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hper : Periodic2 f) {p : ℝ} (hp : 0 < p) :
    ∫ z : ℝ × ℝ, |cellCutoff ϱ z * f z| ^ p ≤ 25 * ∫ z in cell, |f z| ^ p := by
  have hfp_cont : Continuous fun z : ℝ × ℝ => |f z| ^ p :=
    hf.abs.rpow_const fun _ => Or.inr hp.le
  have hfp_per : Periodic2 (fun z : ℝ × ℝ => |f z| ^ p) :=
    fun x y => ⟨by dsimp only; rw [(hper x y).1], by dsimp only; rw [(hper x y).2]⟩
  set B5 : Set (ℝ × ℝ) := Icc (-5 * π) (5 * π) ×ˢ Icc (-5 * π) (5 * π)
  have hB5_meas : MeasurableSet B5 := measurableSet_Icc.prod measurableSet_Icc
  have hB5_comp : IsCompact B5 := isCompact_Icc.prod isCompact_Icc
  have h1 : ∫ z : ℝ × ℝ, |cellCutoff ϱ z * f z| ^ p ≤ ∫ z in B5, |f z| ^ p := by
    rw [← integral_indicator hB5_meas]
    have hχ_cd : Continuous (cellCutoff ϱ) :=
      (ϱ.smooth.continuous.comp (continuous_fst.div_const _)).mul
        (ϱ.smooth.continuous.comp (continuous_snd.div_const _))
    have hsupp : HasCompactSupport (fun z : ℝ × ℝ => |cellCutoff ϱ z * f z| ^ p) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (4 * π)) fun z hz => ?_
      by_contra hnot
      rw [mem_closedBall, dist_zero_right] at hnot; push Not at hnot
      exact hz (by simp [cellCutoff_zero_of_gt_four_pi ϱ hnot, Real.zero_rpow hp.ne'])
    have hint_l : Integrable (fun z : ℝ × ℝ => |cellCutoff ϱ z * f z| ^ p) :=
      ((hχ_cd.mul hf).abs.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport hsupp
    have hint_r : Integrable (Set.indicator B5 fun z : ℝ × ℝ => |f z| ^ p) :=
      (integrable_indicator_iff hB5_meas).2 (hfp_cont.continuousOn.integrableOn_compact hB5_comp)
    refine integral_mono hint_l hint_r fun z => ?_
    by_cases hz : z ∈ B5
    · rw [Set.indicator_of_mem hz, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hχ := cellCutoff_range ϱ z
      have hle1 : |cellCutoff ϱ z| ^ p ≤ 1 := by
        rw [abs_of_nonneg hχ.1]
        exact Real.rpow_le_one hχ.1 hχ.2 hp.le
      exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hle1
    · rw [Set.indicator_of_notMem hz]
      have hgt : 4 * π < ‖z‖ := by
        by_contra hle; push Not at hle
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hle
        exact hz ⟨⟨by linarith [(abs_le.1 hle.1).1, pi_pos], by linarith [(abs_le.1 hle.1).2, pi_pos]⟩,
          ⟨by linarith [(abs_le.1 hle.2).1, pi_pos], by linarith [(abs_le.1 hle.2).2, pi_pos]⟩⟩
      rw [cellCutoff_zero_of_gt_four_pi ϱ hgt, zero_mul, abs_zero, Real.zero_rpow hp.ne']
  -- Cover `B5 = [-5π, 5π]²` by `⋃_{n ∈ [-2..2]²} (cell + latticePt n)`
  set idx : Finset (ℤ × ℤ) := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2
  have hcard : (idx.card : ℝ) = 25 := by norm_num [idx]
  have hcover : B5 ⊆ ⋃ n ∈ idx, (fun w : ℝ × ℝ => w + latticePt n) '' cell := by
    intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have h1d : ∀ t : ℝ, -5 * π ≤ t → t ≤ 5 * π →
        ∃ k ∈ Finset.Icc (-2 : ℤ) 2, t - 2 * π * k ∈ Icc (-π) π := fun t ht1 ht2 => by
      by_cases h1 : t ≤ -3 * π
      · exact ⟨-2, by simp, by constructor <;> (push_cast; linarith)⟩
      · by_cases h2 : t ≤ -π
        · exact ⟨-1, by simp, by constructor <;> (push_cast; linarith)⟩
        · by_cases h3 : t ≤ π
          · exact ⟨0, by simp, by constructor <;> (push_cast; linarith)⟩
          · by_cases h4 : t ≤ 3 * π
            · exact ⟨1, by simp, by constructor <;> (push_cast; linarith)⟩
            · exact ⟨2, by simp, by constructor <;> (push_cast; linarith)⟩
    obtain ⟨k1, hk1, hx'⟩ := h1d x hx1 hx2
    obtain ⟨k2, hk2, hy'⟩ := h1d y hy1 hy2
    rw [mem_iUnion₂]
    refine ⟨(k1, k2), Finset.mem_product.2 ⟨hk1, hk2⟩, (x - 2 * π * k1, y - 2 * π * k2), ⟨hx', hy'⟩, ?_⟩
    ext <;> simp [latticePt]
  have hB5_le : ∫ z in B5, |f z| ^ p ≤ ∑ n ∈ idx, ∫ z in (fun w => w + latticePt n) '' cell, |f z| ^ p := by
    have hmeas_n : ∀ n : ℤ × ℤ, MeasurableSet ((fun w : ℝ × ℝ => w + latticePt n) '' cell) := fun n =>
      (MeasurableEquiv.addRight (latticePt n)).measurableSet_image.2 Repr.measurableSet_cell
    have hint_n : ∀ n ∈ idx, Integrable (Set.indicator ((fun w => w + latticePt n) '' cell)
        fun z : ℝ × ℝ => |f z| ^ p) := fun n _ =>
      (integrable_indicator_iff (hmeas_n n)).2
        (hfp_cont.continuousOn.integrableOn_compact
          (Repr.isCompact_cell.image (continuous_id.add continuous_const)))
    have hint_B5 : Integrable (Set.indicator B5 fun z : ℝ × ℝ => |f z| ^ p) :=
      (integrable_indicator_iff hB5_meas).2 (hfp_cont.continuousOn.integrableOn_compact hB5_comp)
    rw [← integral_indicator hB5_meas]
    simp_rw [← integral_indicator (hmeas_n _)]
    have hsum_int : ∀ (s : Finset (ℤ × ℤ)),
        (∀ n ∈ s, Integrable (Set.indicator ((fun w => w + latticePt n) '' cell)
          fun z : ℝ × ℝ => |f z| ^ p)) →
        Integrable (fun z : ℝ × ℝ => ∑ n ∈ s, Set.indicator ((fun w => w + latticePt n) '' cell)
          (fun z : ℝ × ℝ => |f z| ^ p) z) ∧
        ∫ z : ℝ × ℝ, (∑ n ∈ s, Set.indicator ((fun w => w + latticePt n) '' cell)
          (fun z : ℝ × ℝ => |f z| ^ p) z) =
        ∑ n ∈ s, ∫ z : ℝ × ℝ, Set.indicator ((fun w => w + latticePt n) '' cell)
          (fun z : ℝ × ℝ => |f z| ^ p) z := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | cons a s ha ih =>
        intro hs
        obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hs n (Finset.mem_cons_of_mem hn)
        have hi_a := hs a (Finset.mem_cons_self a s)
        refine ⟨?_, ?_⟩
        · exact (hi_a.add hi_s).congr (Eventually.of_forall fun z => by simp only [Finset.sum_cons, Pi.add_apply])
        · simp only [Finset.sum_cons]
          rw [integral_add hi_a hi_s, heq_s]
    obtain ⟨hsum_integrable, hsum_eq⟩ := hsum_int idx hint_n
    rw [← hsum_eq]
    refine integral_mono hint_B5 hsum_integrable fun z => ?_
    by_cases hz : z ∈ B5
    · rw [Set.indicator_of_mem hz]
      obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hcover hz)
      calc |f z| ^ p
          = Set.indicator ((fun w => w + latticePt n) '' cell) (fun z => |f z| ^ p) z :=
            (Set.indicator_of_mem hzn (fun z => |f z| ^ p)).symm
        _ ≤ ∑ m ∈ idx, Set.indicator ((fun w => w + latticePt m) '' cell) (fun z => |f z| ^ p) z :=
            Finset.single_le_sum (fun m _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) z) hn
    · rw [Set.indicator_of_notMem hz]
      exact Finset.sum_nonneg fun m _ => Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) z
  have hshift : ∀ n : ℤ × ℤ,
      ∫ z in (fun w => w + latticePt n) '' cell, |f z| ^ p = ∫ w in cell, |f w| ^ p := by
    intro n
    have hmp := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (latticePt n)
    have hpre : (fun w : ℝ × ℝ => w + latticePt n) ⁻¹' ((fun w => w + latticePt n) '' cell) = cell :=
      Set.preimage_image_eq cell (add_left_injective (latticePt n))
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight (latticePt n)).measurableEmbedding
      (fun z : ℝ × ℝ => |f z| ^ p) ((fun w => w + latticePt n) '' cell)
    rw [hpre] at h
    rw [← h]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun w _ => ?_
    have hper_lat : ∀ (a : ℝ × ℝ) (m : ℤ × ℤ), |f (a + latticePt m)| ^ p = |f a| ^ p := by
      intro a ⟨m1, m2⟩
      have h1 : ∀ k : ℤ, ∀ b : ℝ × ℝ, |f (b.1 + 2 * π * k, b.2)| ^ p = |f b| ^ p := fun k => by
        induction k using Int.induction_on with
        | zero => intro b; simp
        | succ n ih =>
          intro b
          have : (b.1 + 2 * π * ↑((n : ℤ) + 1), b.2) = ((b.1 + 2 * π * (n : ℤ)) + 2 * π, b.2) := by
            push_cast; ring_nf
          rw [this, (hper _ _).1, ih]
        | pred n ih =>
          intro b
          have hstep : f (b.1 + 2 * π * ↑(-(n : ℤ) - 1), b.2) =
              f ((b.1 + 2 * π * ↑(-(n : ℤ) - 1)) + 2 * π, b.2) := ((hper _ _).1).symm
          rw [hstep]
          have : ((b.1 + 2 * π * ↑(-(n : ℤ) - 1)) + 2 * π, b.2) = (b.1 + 2 * π * ↑(-(n : ℤ)), b.2) := by
            push_cast; ring_nf
          rw [this]; exact ih b
      have h2 : ∀ k : ℤ, ∀ b : ℝ × ℝ, |f (b.1, b.2 + 2 * π * k)| ^ p = |f b| ^ p := fun k => by
        induction k using Int.induction_on with
        | zero => intro b; simp
        | succ n ih =>
          intro b
          have : (b.1, b.2 + 2 * π * ↑((n : ℤ) + 1)) = (b.1, (b.2 + 2 * π * (n : ℤ)) + 2 * π) := by
            push_cast; ring_nf
          rw [this, (hper _ _).2, ih]
        | pred n ih =>
          intro b
          have hstep : f (b.1, b.2 + 2 * π * ↑(-(n : ℤ) - 1)) =
              f (b.1, (b.2 + 2 * π * ↑(-(n : ℤ) - 1)) + 2 * π) := ((hper _ _).2).symm
          rw [hstep]
          have : (b.1, (b.2 + 2 * π * ↑(-(n : ℤ) - 1)) + 2 * π) = (b.1, b.2 + 2 * π * ↑(-(n : ℤ))) := by
            push_cast; ring_nf
          rw [this]; exact ih b
      change |f (a.1 + 2 * π * m1, a.2 + 2 * π * m2)| ^ p = |f a| ^ p
      rw [h2 m2 (a.1 + 2 * π * m1, a.2), h1 m1 a]
    exact hper_lat w n
  calc ∫ z : ℝ × ℝ, |cellCutoff ϱ z * f z| ^ p
      ≤ ∫ z in B5, |f z| ^ p := h1
    _ ≤ ∑ n ∈ idx, ∫ z in (fun w => w + latticePt n) '' cell, |f z| ^ p := hB5_le
    _ = ∑ _n ∈ idx, ∫ w in cell, |f w| ^ p := Finset.sum_congr rfl fun n _ => hshift n
    _ = 25 * ∫ w in cell, |f w| ^ p := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Periodicity of `∫_{cell} |f (z - y)|^p dy = ∫_{cell} |f w|^p dw`. -/
lemma setIntegral_cell_sub_rpow_eq {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hper : Periodic2 f)
    {p : ℝ} (hp : 0 < p) (z : ℝ × ℝ) :
    ∫ y in cell, |f (z - y)| ^ p = ∫ w in cell, |f w| ^ p := by
  have hfp_cont : Continuous fun w : ℝ × ℝ => |f w| ^ p :=
    hf.abs.rpow_const fun _ => Or.inr hp.le
  have hfp_per : Periodic2 (fun w : ℝ × ℝ => |f w| ^ p) :=
    fun x y => ⟨by dsimp only; rw [(hper x y).1], by dsimp only; rw [(hper x y).2]⟩
  -- Substitute `y ↦ -y`
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hneg := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    (fun y : ℝ × ℝ => |f (z - y)| ^ p) cell
  rw [hcell_neg] at hneg
  rw [← hneg]
  have hadd : (fun y : ℝ × ℝ => |f (z - -y)| ^ p) = fun y => |f (z + y)| ^ p := by
    funext y; simp [sub_neg_eq_add]
  rw [hadd]
  have hint1 : IntegrableOn (fun y : ℝ × ℝ => |f (z + y)| ^ p) cell :=
    (hfp_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hint2 : IntegrableOn (fun w : ℝ × ℝ => |f w| ^ p) cell :=
    hfp_cont.continuousOn.integrableOn_compact Repr.isCompact_cell
  rw [Repr.setIntegral_cell_eq_iterated hint1, Repr.setIntegral_cell_eq_iterated hint2]
  exact Repr.iterated_cell_shift hfp_per z

/-- **Category B2b (`CZ_velocity_Lp_bound`):** Periodic Riesz transform `L^p(𝕋²)` bound with
explicit `O(p)` constant over all `3 ≤ p < ∞`, proved unconditionally with zero `sorry` and
strictly standard Lean axioms. -/
theorem velocity_Lp_bound_proved :
    ∃ C : ℝ, ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in Icc (-π) π ×ˢ Icc (-π) π, ‖u z‖ ^ p ≤
        (C * p) ^ p * ∫ z in Icc (-π) π ×ˢ Icc (-π) π, |f z| ^ p := by
  obtain ⟨ϱ⟩ := exists_gevreyBump
  obtain ⟨C_Kd, hKd⟩ := Kd_Lp_bound_proved ϱ
  obtain ⟨M₀, hM₀⟩ := Repr.isCompact_cell.exists_bound_of_continuousOn (continuousOn_farK1_cell ϱ)
  set M_far : ℝ := max M₀ 0
  have hM_far0 : 0 ≤ M_far := le_max_right _ _
  have hM_far : ∀ y ∈ cell, ‖farK1 ϱ y‖ ≤ M_far := fun y hy => (hM₀ y hy).trans (le_max_left _ _)
  set C_Kd' : ℝ := max |C_Kd| 1
  set C : ℝ := 4 * (25 * C_Kd' + 4 * π ^ 2 * M_far + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, fun p hp f u hf hper hu => ?_⟩
  change ∫ z in cell, ‖u z‖ ^ p ≤ (C * p) ^ p * ∫ z in cell, |f z| ^ p
  set fχ : ℝ × ℝ → ℝ := fun w => cellCutoff ϱ w * f w
  obtain ⟨hfχ_cd, hfχ_supp⟩ := cellCutoff_mul_cc1 ϱ hf
  obtain ⟨hi_Kd, hb_Kd⟩ := hKd 1 zero_lt_one p (by linarith) fχ hfχ_cd hfχ_supp
  -- Pointwise bound on `cell`
  have hfar_bd : ∀ z ∈ cell,
      ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ^ p ≤
        (4 * π ^ 2 * M_far) ^ p / (4 * π ^ 2) * ∫ w in cell, |f w| ^ p := by
    intro z _
    have hnorm_le : ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ≤ M_far * ∫ y in cell, |f (z - y)| := by
      calc ‖∫ y in cell, f (z - y) • farK1 ϱ y‖
          ≤ ∫ y in cell, ‖f (z - y) • farK1 ϱ y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in cell, M_far * |f (z - y)| := by
            have hi_l : IntegrableOn (fun y => ‖f (z - y) • farK1 ϱ y‖) cell :=
              (((hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul
                (continuousOn_farK1_cell ϱ)).integrableOn_compact Repr.isCompact_cell).norm
            have hi_r : IntegrableOn (fun y => M_far * |f (z - y)|) cell :=
              ((hf.continuous.comp (continuous_const.sub continuous_id)).abs.const_mul M_far).continuousOn.integrableOn_compact
                Repr.isCompact_cell
            refine setIntegral_mono_on hi_l hi_r Repr.measurableSet_cell fun y hy => ?_
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM_far y hy) (abs_nonneg _)
        _ = M_far * ∫ y in cell, |f (z - y)| := integral_const_mul _ _
    -- Jensen / Hölder on `cell`: `(∫_{cell} |g|)^p ≤ (4π²)^(p-1) ∫_{cell} |g|^p`
    have hvol : volume cell = ENNReal.ofReal (4 * π ^ 2) := by
      rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [pi_pos])]
      congr 1; ring
    have hjensen : (∫ y in cell, |f (z - y)|) ^ p ≤
        (4 * π ^ 2) ^ (p - 1) * ∫ y in cell, |f (z - y)| ^ p := by
      set μc : Measure (ℝ × ℝ) := (ENNReal.ofReal (4 * π ^ 2))⁻¹ • volume.restrict cell
      have hprob : IsProbabilityMeasure μc := by
        constructor
        simp only [μc, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, hvol, smul_eq_mul]
        exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => t ^ p) :=
        convexOn_rpow (by linarith)
      have hinv_ne : (ENNReal.ofReal (4 * π ^ 2))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hg_int : Integrable (fun y : ℝ × ℝ => |f (z - y)|) μc :=
        ((hf.continuous.comp (continuous_const.sub continuous_id)).abs.continuousOn.integrableOn_compact
          Repr.isCompact_cell).smul_measure hinv_ne
      have hgp_int : Integrable (fun y : ℝ × ℝ => |f (z - y)| ^ p) μc :=
        (((hf.continuous.comp (continuous_const.sub continuous_id)).abs.rpow_const
          fun _ => Or.inr (by linarith)).continuousOn.integrableOn_compact
          Repr.isCompact_cell).smul_measure hinv_ne
      have hj := hconv.map_integral_le
        ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).continuousOn) isClosed_Ici
        (Eventually.of_forall fun _ => mem_Ici.2 (abs_nonneg _)) hg_int hgp_int
      have hsmul_int : ∀ h : ℝ × ℝ → ℝ, ∫ y, h y ∂μc = (4 * π ^ 2)⁻¹ * ∫ y in cell, h y := fun h => by
        simp only [μc, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * π ^ 2),
          smul_eq_mul]
      rw [hsmul_int, hsmul_int, Real.mul_rpow (by positivity) (integral_nonneg fun _ => abs_nonneg _),
        Real.inv_rpow (by positivity)] at hj
      have h4p : (0 : ℝ) < (4 * π ^ 2) ^ p := by positivity
      have hmul := mul_le_mul_of_nonneg_left hj h4p.le
      rw [← mul_assoc, mul_inv_cancel₀ h4p.ne', one_mul] at hmul
      refine hmul.trans_eq ?_
      rw [← mul_assoc]
      congr 1
      rw [Real.rpow_sub (by positivity : 0 < 4 * π ^ 2), Real.rpow_one, div_eq_mul_inv]
    calc ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ^ p
        ≤ (M_far * ∫ y in cell, |f (z - y)|) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by linarith)
      _ = M_far ^ p * (∫ y in cell, |f (z - y)|) ^ p :=
          Real.mul_rpow hM_far0 (integral_nonneg fun _ => abs_nonneg _)
      _ ≤ M_far ^ p * ((4 * π ^ 2) ^ (p - 1) * ∫ y in cell, |f (z - y)| ^ p) :=
          mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hM_far0 _)
      _ = (4 * π ^ 2 * M_far) ^ p / (4 * π ^ 2) * ∫ w in cell, |f w| ^ p := by
          rw [setIntegral_cell_sub_rpow_eq hf.continuous hper (by linarith) z,
            Real.mul_rpow (by positivity) hM_far0, Real.rpow_sub (by positivity : 0 < 4 * π ^ 2),
            Real.rpow_one]
          ring
  -- Combine pointwise bound on `cell` and integrate
  set F_far : ℝ := (4 * π ^ 2 * M_far) ^ p / (4 * π ^ 2) * ∫ w in cell, |f w| ^ p
  have hpt : ∀ z ∈ cell, ‖u z‖ ^ p ≤ 2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + F_far) := fun z hz => by
    have h1 : ‖u z‖ ≤ ‖Kd ϱ 1 fχ z‖ + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ := by
      rw [vel_decomp_cell ϱ hf hper hu hz]; exact norm_add_le _ _
    have h2 : (‖Kd ϱ 1 fχ z‖ + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖) ^ p ≤
        2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ^ p) := by
      have hm : ‖Kd ϱ 1 fχ z‖ + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ≤
          2 * max ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ := by
        linarith [le_max_left ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖,
          le_max_right ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖]
      calc (‖Kd ϱ 1 fχ z‖ + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖) ^ p
          ≤ (2 * max ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖) ^ p :=
            Real.rpow_le_rpow (by positivity) hm (by linarith)
        _ = 2 ^ p * (max ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖) ^ p :=
            Real.mul_rpow zero_le_two (le_trans (norm_nonneg _) (le_max_left _ _))
        _ ≤ 2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ^ p) := by
            gcongr
            rcases le_total ‖Kd ϱ 1 fχ z‖ ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ with h | h
            · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg (Kd ϱ 1 fχ z)) p]
            · rw [max_eq_left h]; linarith [Real.rpow_nonneg (norm_nonneg (∫ y in cell, f (z - y) • farK1 ϱ y)) p]
    calc ‖u z‖ ^ p
        ≤ (‖Kd ϱ 1 fχ z‖ + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)
      _ ≤ 2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + ‖∫ y in cell, f (z - y) • farK1 ϱ y‖ ^ p) := h2
      _ ≤ 2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + F_far) := by gcongr; exact hfar_bd z hz
  have hi_u : IntegrableOn (fun z => ‖u z‖ ^ p) cell :=
    (hu.1.norm.rpow_const fun _ => Or.inr (by linarith)).continuousOn.integrableOn_compact Repr.isCompact_cell
  have hcell_ne_top : volume cell ≠ ⊤ := by
    rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hi_rhs : IntegrableOn (fun z => 2 ^ p * (‖Kd ϱ 1 fχ z‖ ^ p + F_far)) cell :=
    (hi_Kd.integrableOn.add (integrableOn_const hcell_ne_top)).const_mul _
  have hint_mono : ∫ z in cell, ‖u z‖ ^ p ≤
      2 ^ p * ((∫ z in cell, ‖Kd ϱ 1 fχ z‖ ^ p) + (4 * π ^ 2) * F_far) := by
    have h1 := setIntegral_mono_on hi_u hi_rhs Repr.measurableSet_cell hpt
    rw [integral_const_mul, integral_add hi_Kd.integrableOn (integrableOn_const hcell_ne_top),
      setIntegral_const] at h1
    have hvol : (volume.real cell) = 4 * π ^ 2 := by
      rw [Measure.real_def, cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [pi_pos]),
        ENNReal.toReal_ofReal (mul_nonneg (by linarith [pi_pos]) (by linarith [pi_pos]))]
      ring
    simpa only [hvol, smul_eq_mul] using h1
  have hC'0 : 0 ≤ C_Kd' := le_trans zero_le_one (le_max_right _ _)
  have hKd_cell : ∫ z in cell, ‖Kd ϱ 1 fχ z‖ ^ p ≤ 25 * (C_Kd' * p) ^ p * ∫ w in cell, |f w| ^ p := by
    have hsub : ∫ z in cell, ‖Kd ϱ 1 fχ z‖ ^ p ≤ ∫ z, ‖Kd ϱ 1 fχ z‖ ^ p :=
      setIntegral_le_integral hi_Kd (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hC_le : (C_Kd * p) ^ p ≤ (C_Kd' * p) ^ p := by
      have habs : (C_Kd * p) ^ p ≤ |C_Kd * p| ^ p := by
        rcases le_or_gt 0 (C_Kd * p) with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [Real.rpow_def_of_neg h0, Real.rpow_def_of_pos (abs_pos.2 h0.ne), Real.log_abs]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
      refine habs.trans ?_
      rw [abs_mul, abs_of_pos (by linarith : 0 < p)]
      exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (by linarith))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (by linarith)
    calc ∫ z in cell, ‖Kd ϱ 1 fχ z‖ ^ p
        ≤ ∫ z, ‖Kd ϱ 1 fχ z‖ ^ p := hsub
      _ ≤ (C_Kd * p) ^ p * ∫ z, |fχ z| ^ p := hb_Kd
      _ ≤ (C_Kd' * p) ^ p * ∫ z, |fχ z| ^ p :=
          mul_le_mul_of_nonneg_right hC_le (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ (C_Kd' * p) ^ p * (25 * ∫ w in cell, |f w| ^ p) :=
          mul_le_mul_of_nonneg_left (integral_cutoff_rpow_le ϱ hf.continuous hper (by linarith))
            (Real.rpow_nonneg (mul_nonneg hC'0 (by linarith)) _)
      _ = 25 * (C_Kd' * p) ^ p * ∫ w in cell, |f w| ^ p := by ring
  have hfar_term : (4 * π ^ 2) * F_far = (4 * π ^ 2 * M_far) ^ p * ∫ w in cell, |f w| ^ p := by
    dsimp only [F_far]
    have h4pi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hI_nn : 0 ≤ ∫ w in cell, |f w| ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have h25_le : (25 : ℝ) ≤ 25 ^ p := by
    calc (25 : ℝ) = 25 ^ (1 : ℝ) := (Real.rpow_one 25).symm
      _ ≤ 25 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2_le : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hA_le : 25 * (C_Kd' * p) ^ p ≤ (25 * C_Kd' * p) ^ p := by
    rw [show 25 * C_Kd' * p = 25 * (C_Kd' * p) by ring,
      Real.mul_rpow (x := 25) (y := C_Kd' * p) (by norm_num) (mul_nonneg hC'0 (by linarith))]
    exact mul_le_mul_of_nonneg_right h25_le (Real.rpow_nonneg (mul_nonneg hC'0 (by linarith)) _)
  have hB_le : (4 * π ^ 2 * M_far) ^ p ≤ (4 * π ^ 2 * M_far * p) ^ p := by
    have h0 : 0 ≤ 4 * π ^ 2 * M_far := by positivity
    refine Real.rpow_le_rpow h0 ?_ (by linarith)
    nlinarith
  have hsum_le : 2 ^ p * (25 * (C_Kd' * p) ^ p + (4 * π ^ 2 * M_far) ^ p) ≤ (C * p) ^ p := by
    have hC'0 : 0 ≤ C_Kd' := le_trans zero_le_one (le_max_right _ _)
    have hM0' : 0 ≤ 4 * π ^ 2 * M_far := by positivity
    have h1 : 25 * (C_Kd' * p) ^ p + (4 * π ^ 2 * M_far) ^ p ≤
        2 * ((25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p := by
      have ha : (25 * C_Kd' * p) ^ p ≤ ((25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      have hb : (4 * π ^ 2 * M_far * p) ^ p ≤ ((25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
      linarith
    calc 2 ^ p * (25 * (C_Kd' * p) ^ p + (4 * π ^ 2 * M_far) ^ p)
        ≤ 2 ^ p * (2 * ((25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 ^ p * (2 ^ p * ((25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p) := by gcongr
      _ = (4 * (25 * C_Kd' + 4 * π ^ 2 * M_far + 1) * p) ^ p := by
          rw [← mul_assoc, ← Real.mul_rpow zero_le_two zero_le_two,
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
      _ = (C * p) ^ p := by rfl
  calc ∫ z in cell, ‖u z‖ ^ p
      ≤ 2 ^ p * ((∫ z in cell, ‖Kd ϱ 1 fχ z‖ ^ p) + (4 * π ^ 2) * F_far) := hint_mono
    _ ≤ 2 ^ p * (25 * (C_Kd' * p) ^ p * (∫ w in cell, |f w| ^ p) +
          (4 * π ^ 2 * M_far) ^ p * ∫ w in cell, |f w| ^ p) := by
        rw [hfar_term]; gcongr
    _ = (2 ^ p * (25 * (C_Kd' * p) ^ p + (4 * π ^ 2 * M_far) ^ p)) * ∫ w in cell, |f w| ^ p := by ring
    _ ≤ (C * p) ^ p * ∫ w in cell, |f w| ^ p := mul_le_mul_of_nonneg_right hsum_le hI_nn

end SQG.CZ
