/-
Helper lemmas for Remark 4.4 (`first_compare` in `Sqg/Choice/Main.lean`, `sqg.tex` l.765–804):
* `vel_L2_cell_le_of_continuous`: Parseval `L²` bound `∫_{cell} ‖u‖² ≤ 2 ∫_{cell} f²` for ANY
  continuous periodic `f` with `IsSQGVelocity f u` (needed since `W₁` is only `C^1`, not `C^∞`);
* `integral_cell_grad_dot_div_free_eq_zero`: integration by parts `∫_{cell} (∇F · u) = 0` for
  `C^1` periodic `F` and `C^∞` periodic divergence-free `u`;
* `Kd_eq_of_eq_on_box` & `cellCutoff`: spatial localization of `Kd ϱ d` to `cell` and `{|z₂| ≥ 4γ}`
  for applying `CZ_Kd_L2_bound` and `CZ_Kd_Lp_bound`;
* `exists_continuous_nonneg_L1_approx`: `L¹` approximation of the integrable drift bound `f` by a
  continuous nonnegative `g₁`, giving a genuinely `C^1` cumulative drift `G(t) = ∫₀ᵗ g₁`;
* `monotoneBump` & `vertCutoff`: smooth periodic moving-height cutoffs `β_i(t, z)` with
  nonpositive material derivative along `a₁ u₁ + V`;
* `iter_integral_bound` & `first_compare_core`: the moving-height iteration proving
  `∫_{cell} (q₁ - W₁)² ≤ exp (-𝓜₁ / 8)`.
-/
import Sqg.Choice.LipStep
import Sqg.ExternalResults

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

open KernelAux _root_.SQG.Repr

/-! ### 1. Linearity of `IsSQGVelocity` and `L²` bound for continuous periodic scalars -/

lemma IsSQGVelocity.add_cont {f₁ f₂ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ × ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : IsSQGVelocity f₁ u₁) (h₂ : IsSQGVelocity f₂ u₂) :
    IsSQGVelocity (fun z => f₁ z + f₂ z) (fun z => u₁ z + u₂ z) := by
  have hc1 : Continuous (fun z => ((u₁ z).1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp h₁.1)
  have hc2 : Continuous (fun z => ((u₂ z).1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp h₂.1)
  have hd1 : Continuous (fun z => ((u₁ z).2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp h₁.1)
  have hd2 : Continuous (fun z => ((u₂ z).2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp h₂.1)
  have hfc1 : Continuous (fun z => (f₁ z : ℂ)) := Complex.continuous_ofReal.comp hf₁
  have hfc2 : Continuous (fun z => (f₂ z : ℂ)) := Complex.continuous_ofReal.comp hf₂
  refine ⟨h₁.1.add h₂.1, fun a b =>
    ⟨by simp only [(h₁.2.1 a b).1, (h₂.2.1 a b).1], by simp only [(h₁.2.1 a b).2, (h₂.2.1 a b).2]⟩,
    ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · have e : (fun x => (((u₁ x + u₂ x).1 : ℝ) : ℂ)) =
        fun x => ((u₁ x).1 : ℂ) + ((u₂ x).1 : ℂ) := by funext x; simp
    rw [e, fourierCoeff_add hc1 hc2, h₁.2.2.1, h₂.2.2.1, add_zero]
  · have e : (fun x => (((u₁ x + u₂ x).2 : ℝ) : ℂ)) =
        fun x => ((u₁ x).2 : ℂ) + ((u₂ x).2 : ℂ) := by funext x; simp
    rw [e, fourierCoeff_add hd1 hd2, h₁.2.2.2.1, h₂.2.2.2.1, add_zero]
  · have e1 : (fun x => (((u₁ x + u₂ x).1 : ℝ) : ℂ)) =
        fun x => ((u₁ x).1 : ℂ) + ((u₂ x).1 : ℂ) := by funext x; simp
    have e2 : (fun x => (((f₁ x + f₂ x : ℝ) : ℂ))) =
        fun x => (f₁ x : ℂ) + (f₂ x : ℂ) := by funext x; simp
    rw [e1, e2, fourierCoeff_add hc1 hc2, fourierCoeff_add hfc1 hfc2,
      (h₁.2.2.2.2 k hk).1, (h₂.2.2.2.2 k hk).1, mul_add]
  · have e1 : (fun x => (((u₁ x + u₂ x).2 : ℝ) : ℂ)) =
        fun x => ((u₁ x).2 : ℂ) + ((u₂ x).2 : ℂ) := by funext x; simp
    have e2 : (fun x => (((f₁ x + f₂ x : ℝ) : ℂ))) =
        fun x => (f₁ x : ℂ) + (f₂ x : ℂ) := by funext x; simp
    rw [e1, e2, fourierCoeff_add hd1 hd2, fourierCoeff_add hfc1 hfc2,
      (h₁.2.2.2.2 k hk).2, (h₂.2.2.2.2 k hk).2, mul_add]

lemma IsSQGVelocity.smul_cont (c : ℝ) {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (h : IsSQGVelocity f u) :
    IsSQGVelocity (fun z => c * f z) (fun z => c • u z) := by
  refine ⟨h.1.const_smul c, fun a b =>
    ⟨by simp only [(h.2.1 a b).1], by simp only [(h.2.1 a b).2]⟩,
    ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · have e : (fun x => (((c • u x).1 : ℝ) : ℂ)) =
        fun x => (c : ℂ) * ((u x).1 : ℂ) := by funext x; simp [Prod.smul_fst]
    rw [e, fourierCoeff_const_mul, h.2.2.1, mul_zero]
  · have e : (fun x => (((c • u x).2 : ℝ) : ℂ)) =
        fun x => (c : ℂ) * ((u x).2 : ℂ) := by funext x; simp [Prod.smul_snd]
    rw [e, fourierCoeff_const_mul, h.2.2.2.1, mul_zero]
  · have e1 : (fun x => (((c • u x).1 : ℝ) : ℂ)) =
        fun x => (c : ℂ) * ((u x).1 : ℂ) := by funext x; simp [Prod.smul_fst]
    have e2 : (fun x => (((c * f x : ℝ) : ℂ))) =
        fun x => (c : ℂ) * (f x : ℂ) := by funext x; simp
    rw [e1, e2, fourierCoeff_const_mul, fourierCoeff_const_mul, (h.2.2.2.2 k hk).1]; ring
  · have e1 : (fun x => (((c • u x).2 : ℝ) : ℂ)) =
        fun x => (c : ℂ) * ((u x).2 : ℂ) := by funext x; simp [Prod.smul_snd]
    have e2 : (fun x => (((c * f x : ℝ) : ℂ))) =
        fun x => (c : ℂ) * (f x : ℂ) := by funext x; simp
    rw [e1, e2, fourierCoeff_const_mul, fourierCoeff_const_mul, (h.2.2.2.2 k hk).2]; ring

lemma IsSQGVelocity.sub_cont {f₁ f₂ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ × ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h₁ : IsSQGVelocity f₁ u₁) (h₂ : IsSQGVelocity f₂ u₂) :
    IsSQGVelocity (fun z => f₁ z - f₂ z) (fun z => u₁ z - u₂ z) := by
  have hneg : IsSQGVelocity (fun z => (-1 : ℝ) * f₂ z) (fun z => (-1 : ℝ) • u₂ z) :=
    IsSQGVelocity.smul_cont (-1) h₂
  have hsum := IsSQGVelocity.add_cont hf₁ (continuous_const.mul hf₂) h₁ hneg
  convert hsum using 1 <;> funext z <;> simp [sub_eq_add_neg]

/-- Positive integral of a Gevrey bump over `[-1, 1]`. -/
lemma gevrBump_integral_pos (ϱ : GevreyBump) :
    0 < ∫ s in (-1 : ℝ)..1, ϱ.toFun s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint : IntegrableOn ϱ.toFun (Ioc (-1) 1) :=
    ϱ.smooth.continuous.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc (-(1 / 2) : ℝ) (1 / 2) ⊆ Ioc (-1) 1 :=
    Ioc_subset_Ioc (by norm_num) (by norm_num)
  have hmono : ∫ s in Ioc (-(1 / 2) : ℝ) (1 / 2), ϱ.toFun s ≤ ∫ s in Ioc (-1) 1, ϱ.toFun s :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun s => (ϱ.range s).1) (Eventually.of_forall hsub)
  have heq : ∫ s in Ioc (-(1 / 2) : ℝ) (1 / 2), ϱ.toFun s = 1 := by
    have hcon : EqOn ϱ.toFun (fun _ => (1 : ℝ)) (Ioc (-(1 / 2)) (1 / 2)) := fun s hs =>
      ϱ.one s (abs_le.2 ⟨hs.1.le, hs.2⟩)
    rw [setIntegral_congr_fun measurableSet_Ioc hcon, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  linarith

/-- Parseval lower bound for ANY continuous periodic `g : ℝ × ℝ → ℂ`, obtained by convolving
with a smooth periodic mollifier built from `ϱ`. -/
lemma parseval_le_of_continuous (ϱ : GevreyBump) {g : ℝ × ℝ → ℂ}
    (hg : Continuous g) (hgp : Periodic2 g) :
    ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖g z‖ ^ 2 ≤ ∑' k, ‖fourierCoeff g k‖ ^ 2 := by
  set I : ℝ := ∫ s in (-1 : ℝ)..1, ϱ.toFun s
  have hI_pos : 0 < I := gevrBump_integral_pos ϱ
  have h1pi : (1 : ℝ) < π := by linarith [pi_gt_three]
  suffices hδ_all : ∀ δ > 0,
      ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖g z‖ ^ 2 ≤ ∑' k, ‖fourierCoeff g k‖ ^ 2 + δ by
    by_contra hlt
    push Not at hlt
    have := hδ_all (((((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖g z‖ ^ 2) - ∑' k, ‖fourierCoeff g k‖ ^ 2) / 2)
      (by linarith)
    linarith
  intro δ hδ
  obtain ⟨M, hM⟩ := isCompact_Q.exists_bound_of_continuousOn hg.continuousOn
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  have hM_Q : ∀ z ∈ Q, ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans ((le_max_left _ _).trans (by linarith))
  set η : ℝ := min 1 (δ / (4 * B))
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  -- Uniform continuity of `g` on `[-1, 2π + 1]²`
  have hKbig : IsCompact (Icc (-1 : ℝ) (2 * π + 1) ×ˢ Icc (-1 : ℝ) (2 * π + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hKbig.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r, hr_pos, hr_uc⟩ := huc η hη_pos
  set ε : ℝ := min (1 / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Smooth compactly supported 2D mollifier `φ` and its periodization `Φ`
  let φ : ℝ × ℝ → ℝ := fun w =>
    ((ε * I)⁻¹ * ϱ.toFun (w.1 / ε)) * ((ε * I)⁻¹ * ϱ.toFun (w.2 / ε))
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (contDiff_const.mul (ϱ.smooth.comp (contDiff_fst.div_const ε))).mul
      (contDiff_const.mul (ϱ.smooth.comp (contDiff_snd.div_const ε)))
  have hφ_nn : ∀ w, 0 ≤ φ w := fun w =>
    mul_nonneg (mul_nonneg (inv_nonneg.2 (by positivity)) (ϱ.range _).1)
      (mul_nonneg (inv_nonneg.2 (by positivity)) (ϱ.range _).1)
  have hφ_supp_ε : ∀ w : ℝ × ℝ, ε ≤ |w.1| ∨ ε ≤ |w.2| → φ w = 0 := by
    obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
    intro w hw
    rcases hw with h1 | h2
    · have : rsupp ≤ |w.1 / ε| := by
        rw [abs_div, abs_of_pos hε_pos, le_div_iff₀ hε_pos]; nlinarith
      simp [φ, hsupp _ this]
    · have : rsupp ≤ |w.2 / ε| := by
        rw [abs_div, abs_of_pos hε_pos, le_div_iff₀ hε_pos]; nlinarith
      simp [φ, hsupp _ this]
  have hφ_supp : ∀ w : ℝ × ℝ, 1 < |w.1| ∨ 1 < |w.2| → φ w = 0 := fun w hw =>
    hφ_supp_ε w (hw.imp (fun h => by linarith) (fun h => by linarith))
  let Φ : ℝ × ℝ → ℝ := periodize φ
  have hΦ_sp : SP Φ := ⟨periodize_contDiff h1pi hφ_supp hφ_sm, periodize_periodic φ⟩
  have hΦ_nn : ∀ w, 0 ≤ Φ w := fun w => hφ_nn _
  have hφ_int_1d : ∫ s in (-π : ℝ)..π, (ε * I)⁻¹ * ϱ.toFun (s / ε) = 1 := by
    have h1 : ∫ s in (-π : ℝ)..π, ϱ.toFun (s / ε) = ε * ∫ u in (-π / ε)..(π / ε), ϱ.toFun u := by
      have hc := intervalIntegral.integral_comp_div (a := -π) (b := π) (c := ε) ϱ.toFun hε_pos.ne'
      simpa [smul_eq_mul] using hc
    have h2 : ∫ u in (-π / ε)..(π / ε), ϱ.toFun u = I := by
      obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
      have hlo : -π / ε ≤ -1 := by rw [div_le_iff₀ hε_pos]; linarith [pi_gt_three]
      have hhi : (1 : ℝ) ≤ π / ε := by rw [le_div_iff₀ hε_pos]; linarith [pi_gt_three]
      have hint_all : ∀ a b : ℝ, IntervalIntegrable ϱ.toFun volume a b := fun a b =>
        ϱ.smooth.continuous.intervalIntegrable a b
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-π / ε) (-1)) (hint_all (-1) (π / ε))).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all (-1) 1) (hint_all 1 (π / ε))).symm
      have hz1 : ∫ u in (-π / ε)..(-1), ϱ.toFun u = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hlo] at hu
        apply hsupp; rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]
      have hz2 : ∫ u in (1 : ℝ)..(π / ε), ϱ.toFun u = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hhi] at hu
        apply hsupp; rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]
      rw [hsplit1, hsplit2, hz1, hz2, zero_add, add_zero]
    rw [intervalIntegral.integral_const_mul, h1, h2]
    have hne : ε * I ≠ 0 := by positivity
    field_simp [hne]
  have hφ_int_cell : ∫ w in cell, φ w = 1 := by
    have h1 := setIntegral_prod_mul (μ := volume) (ν := volume)
      (s := Icc (-π) π) (t := Icc (-π) π)
      (f := fun x => (ε * I)⁻¹ * ϱ.toFun (x / ε))
      (g := fun y => (ε * I)⁻¹ * ϱ.toFun (y / ε))
    change ∫ w in Icc (-π) π ×ˢ Icc (-π) π,
      ((ε * I)⁻¹ * ϱ.toFun (w.1 / ε)) * ((ε * I)⁻¹ * ϱ.toFun (w.2 / ε)) = 1
    rw [Measure.volume_eq_prod, h1]
    have heq1 : ∫ x in Icc (-π) π, (ε * I)⁻¹ * ϱ.toFun (x / ε) = 1 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
      exact hφ_int_1d
    rw [heq1, mul_one]
  have hΦ_int_Q : ∫ w in Q, Φ w = 1 := by
    rw [← setIntegral_cell_eq_Q_real hΦ_sp.continuous hΦ_sp.per]
    have hcon : EqOn Φ φ cell := fun w hw =>
      periodize_eq_self_of_abs_le_pi h1pi hφ_supp (abs_le.2 hw.1) (abs_le.2 hw.2)
    rw [setIntegral_congr_fun measurableSet_cell hcon, hφ_int_cell]
  -- Define Fourier multiplier `a k = (2π)² * Φ̂(-k)` so `ker a z = (2π)² * Φ(z)`
  let a : ℤ × ℤ → ℂ := fun k => (((2 * π) ^ 2 : ℝ) : ℂ) * fourierCoeff (fun z => (Φ z : ℂ)) (-k)
  have ha_summ : Summable (fun k => ‖a k‖) := by
    have h1 := hΦ_sp.summable_fourierCoeff
    have h2 : Summable (fun k : ℤ × ℤ => ‖fourierCoeff (fun z => (Φ z : ℂ)) (-k)‖) :=
      (Equiv.neg (ℤ × ℤ)).summable_iff.2 h1
    have heq : (fun k => ‖a k‖) = fun k =>
        ‖(((2 * π) ^ 2 : ℝ) : ℂ)‖ * ‖fourierCoeff (fun z => (Φ z : ℂ)) (-k)‖ :=
      funext fun k => norm_mul _ _
    rw [heq]
    exact h2.mul_left _
  have hker_eq : ∀ z, ker a z = (((2 * π) ^ 2 : ℝ) : ℂ) * (Φ z : ℂ) := by
    intro z
    have hsum_Φ := hasSum_fourierCoeff_mul_ek hΦ_sp.continuous_ofReal hΦ_sp.per.ofReal
      hΦ_sp.summable_fourierCoeff z
    have hsum_neg : HasSum (fun k : ℤ × ℤ => fourierCoeff (fun w => (Φ w : ℂ)) (-k) * ek (-k) z) (Φ z : ℂ) :=
      (Equiv.neg (ℤ × ℤ)).hasSum_iff.2 hsum_Φ
    have hsum_a : HasSum (fun k => a k * ek (-k) z) ((((2 * π) ^ 2 : ℝ) : ℂ) * (Φ z : ℂ)) := by
      have hmul := hsum_neg.mul_left (((2 * π) ^ 2 : ℝ) : ℂ)
      convert hmul using 1; funext k; simp [a, mul_assoc]
    exact hsum_a.tsum_eq
  have ha_norm : ∀ k, ‖a k‖ ≤ 1 := by
    intro k
    simp only [a]
    rw [← integral_ek_neg_mul hΦ_sp.continuous_ofReal (-k)]
    have hle := norm_integral_le_integral_norm (f := fun z => ek (-(-k)) z * (Φ z : ℂ))
      (μ := volume.restrict Q)
    refine hle.trans ?_
    have heq : (fun z => ‖ek (-(-k)) z * (Φ z : ℂ)‖) = Φ := by
      funext z
      rw [norm_mul, norm_ek, one_mul, Complex.norm_real, Real.norm_of_nonneg (hΦ_nn z)]
    rw [heq, hΦ_int_Q]
  -- `gε := conv a g` has `‖gε x - g x‖ ≤ η` for all `x ∈ Q`
  let gε : ℝ × ℝ → ℂ := conv a g
  have hgε_eq : ∀ x, gε x = ∫ w in cell, (φ w : ℂ) * g (x + w) := by
    intro x
    have hπ : (((2 * π) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have h1 : gε x = ∫ z in Q, (Φ z : ℂ) * g (x + z) := by
      unfold gε conv
      simp_rw [hker_eq, mul_assoc]
      rw [integral_const_mul, ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hπ, one_mul]
    rw [h1]
    have hcont : Continuous (fun z => (Φ z : ℂ) * g (x + z)) :=
      hΦ_sp.continuous_ofReal.mul (hg.comp (continuous_const.add continuous_id))
    have hper : Periodic2 (fun z => (Φ z : ℂ) * g (x + z)) := fun u v =>
      ⟨by dsimp only; rw [(hΦ_sp.per u v).1, show x + (u + 2 * π, v) = ((x + (u, v)).1 + 2 * π, (x + (u, v)).2) by ext; simp; ring; simp, (hgp _ _).1],
       by dsimp only; rw [(hΦ_sp.per u v).2, show x + (u, v + 2 * π) = ((x + (u, v)).1, (x + (u, v)).2 + 2 * π) by ext; simp; simp; ring, (hgp _ _).2]⟩
    rw [← setIntegral_cell_eq_Q hcont hper]
    refine setIntegral_congr_fun measurableSet_cell fun w hw => ?_
    simp only [Φ]
    rw [periodize_eq_self_of_abs_le_pi h1pi hφ_supp (abs_le.2 hw.1) (abs_le.2 hw.2)]
  have hgε_approx : ∀ x ∈ Q, ‖gε x - g x‖ ≤ η := by
    intro x hx
    have h1 : g x = ∫ w in cell, (φ w : ℂ) * g x := by
      rw [integral_mul_const]
      have h2 : ∫ w in cell, (φ w : ℂ) = (1 : ℂ) := by
        have hcomp := Complex.ofRealCLM.integral_comp_comm
          (hφ_sm.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
        simpa [hφ_int_cell] using hcomp
      rw [h2, one_mul]
    have hI1 : IntegrableOn (fun w => (φ w : ℂ) * g (x + w)) cell :=
      ((Complex.continuous_ofReal.comp hφ_sm.continuous).mul
        (hg.comp (continuous_const.add continuous_id))).continuousOn.integrableOn_compact isCompact_cell
    have hI2 : IntegrableOn (fun w => (φ w : ℂ) * g x) cell :=
      ((Complex.continuous_ofReal.comp hφ_sm.continuous).mul continuous_const).continuousOn.integrableOn_compact isCompact_cell
    rw [hgε_eq x, h1, ← integral_sub hI1 hI2]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ w ∈ cell, ‖(φ w : ℂ) * g (x + w) - (φ w : ℂ) * g x‖ ≤ η * φ w := by
      intro w _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nn w)]
      by_cases hw : |w.1| < ε ∧ |w.2| < ε
      · have hdist : dist (x + w) x < r := by
          rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
          exact max_lt (hw.1.trans hε_lt_r) (hw.2.trans hε_lt_r)
        have hxw : x + w ∈ Icc (-1 : ℝ) (2 * π + 1) ×ˢ Icc (-1 : ℝ) (2 * π + 1) := by
          have hw1 := abs_lt.1 hw.1
          have hw2 := abs_lt.1 hw.2
          exact ⟨⟨by simp only [Prod.fst_add]; linarith [hx.1.1],
                  by simp only [Prod.fst_add]; linarith [hx.1.2]⟩,
                 ⟨by simp only [Prod.snd_add]; linarith [hx.2.1],
                  by simp only [Prod.snd_add]; linarith [hx.2.2]⟩⟩
        have hx' : x ∈ Icc (-1 : ℝ) (2 * π + 1) ×ˢ Icc (-1 : ℝ) (2 * π + 1) :=
          ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩
        have hgn : ‖g (x + w) - g x‖ ≤ η := by
          rw [← dist_eq_norm]; exact (hr_uc (x + w) hxw x hx' hdist).le
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hgn (hφ_nn w)
      · have hge : ε ≤ |w.1| ∨ ε ≤ |w.2| := by
          by_contra hcon; push Not at hcon; exact hw hcon
        rw [hφ_supp_ε w hge, zero_mul, mul_zero]
    have hint1 : IntegrableOn (fun w => ‖(φ w : ℂ) * g (x + w) - (φ w : ℂ) * g x‖) cell :=
      (((Complex.continuous_ofReal.comp hφ_sm.continuous).mul
        (hg.comp (continuous_const.add continuous_id))).sub
        ((Complex.continuous_ofReal.comp hφ_sm.continuous).mul continuous_const)).norm.continuousOn.integrableOn_compact isCompact_cell
    have hint2 : IntegrableOn (fun w => η * φ w) cell :=
      (continuous_const.mul hφ_sm.continuous).continuousOn.integrableOn_compact isCompact_cell
    calc ∫ w in cell, ‖(φ w : ℂ) * g (x + w) - (φ w : ℂ) * g x‖
        ≤ ∫ w in cell, η * φ w := setIntegral_mono_on hint1 hint2 measurableSet_cell hpt
      _ = η * ∫ w in cell, φ w := integral_const_mul _ _
      _ = η := by rw [hφ_int_cell, mul_one]
  -- Apply Parseval to `gε` and compare `‖g‖² ≤ ‖gε‖² + 4 B η` on `Q`
  have hgε_sum : Summable (fun k => ‖fourierCoeff gε k‖) := by
    have h1 := summable_norm_conv_coeff ha_summ hg hgp
    convert h1 using 1; funext k; rw [fourierCoeff_conv ha_summ hg hgp k]
  have hpar := parseval (continuous_conv ha_summ hg hgp) (periodic2_conv ha_summ hg hgp) hgε_sum
  have hsum_le : ∑' k, ‖fourierCoeff gε k‖ ^ 2 ≤ ∑' k, ‖fourierCoeff g k‖ ^ 2 := by
    refine hpar.summable.tsum_le_tsum (fun k => ?_) (summable_sq_fourierCoeff hg)
    rw [fourierCoeff_conv ha_summ hg hgp k, norm_mul, mul_pow]
    have ha1 : ‖a k‖ ^ 2 ≤ 1 := by
      have := ha_norm k; nlinarith [norm_nonneg (a k)]
    nlinarith [sq_nonneg ‖fourierCoeff g k‖]
  have hQ_sq : ∀ x ∈ Q, ‖g x‖ ^ 2 ≤ ‖gε x‖ ^ 2 + 4 * B * η := by
    intro x hx
    have hgx : ‖g x‖ ≤ B := hM_Q x hx
    have hd : ‖gε x - g x‖ ≤ η := hgε_approx x hx
    have htri : ‖g x‖ ≤ ‖gε x‖ + η := by
      calc ‖g x‖ = ‖gε x - (gε x - g x)‖ := by congr 1; ring
        _ ≤ ‖gε x‖ + ‖gε x - g x‖ := norm_sub_le _ _
        _ ≤ ‖gε x‖ + η := by linarith
    have hgε_le : ‖gε x‖ ≤ B + 1 := by
      calc ‖gε x‖ = ‖g x + (gε x - g x)‖ := by congr 1; ring
        _ ≤ ‖g x‖ + ‖gε x - g x‖ := norm_add_le _ _
        _ ≤ B + 1 := by linarith [min_le_left (1 : ℝ) (δ / (4 * B))]
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hB_ge1 : 1 ≤ B := by simp only [B]; linarith [le_max_right M 0]
    nlinarith [norm_nonneg (g x), norm_nonneg (gε x)]
  have hint_g : IntegrableOn (fun x => ‖g x‖ ^ 2) Q :=
    (hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Q
  have hint_gε : IntegrableOn (fun x => ‖gε x‖ ^ 2) Q :=
    ((continuous_conv ha_summ hg hgp).norm.pow 2).continuousOn.integrableOn_compact isCompact_Q
  have hvolQ : volume.real Q = (2 * π) ^ 2 := by
    rw [Q, Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos] : (0 : ℝ) ≤ 2 * π - 0)]
    ring
  have hint_c : IntegrableOn (fun _ : ℝ × ℝ => 4 * B * η) Q :=
    continuousOn_const.integrableOn_compact isCompact_Q
  have hint_rhs : IntegrableOn (fun x => ‖gε x‖ ^ 2 + 4 * B * η) Q :=
    (((continuous_conv ha_summ hg hgp).norm.pow 2).add continuous_const).continuousOn.integrableOn_compact isCompact_Q
  have hmono := setIntegral_mono_on hint_g hint_rhs
    (measurableSet_Icc.prod measurableSet_Icc) hQ_sq
  rw [integral_add hint_gε hint_c, setIntegral_const, smul_eq_mul, hvolQ] at hmono
  have hπ2 : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  have hdiv : ((2 * π) ^ 2 : ℝ)⁻¹ * (∫ x in Q, ‖g x‖ ^ 2) ≤
      ((2 * π) ^ 2 : ℝ)⁻¹ * (∫ x in Q, ‖gε x‖ ^ 2) + 4 * B * η := by
    have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hπ2.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hπ2.ne', one_mul] at this
    exact this
  have h4Bη : 4 * B * η ≤ δ := by
    have hη2 : η ≤ δ / (4 * B) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hη2 (by positivity : (0 : ℝ) ≤ 4 * B)
    rwa [mul_div_cancel₀ _ (by positivity : (4 * B : ℝ) ≠ 0)] at this
  rw [hpar.tsum_eq] at hsum_le
  linarith

/-- Parseval `L²` velocity bound `∫_{cell} ‖u‖² ≤ 2 ∫_{cell} f²` for ANY continuous periodic `f`
with `IsSQGVelocity f u` (no `C^∞` hypothesis required). -/
lemma vel_L2_cell_le_of_continuous (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hfp : Periodic2 f) (hu : IsSQGVelocity f u) :
    ∫ z in cell, ‖u z‖ ^ 2 ≤ 2 * ∫ z in cell, (f z) ^ 2 := by
  have hu1_c : Continuous (fun z => ((u z).1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp hu.1)
  have hu2_c : Continuous (fun z => ((u z).2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp hu.1)
  have hf_c : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hf
  have hu1_p : Periodic2 (fun z => ((u z).1 : ℂ)) := (hu.2.1.comp Prod.fst).ofReal
  have hu2_p : Periodic2 (fun z => ((u z).2 : ℂ)) := (hu.2.1.comp Prod.snd).ofReal
  have hπ2 : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  have hcomp : ∀ (g : ℝ × ℝ → ℝ), Continuous g → Periodic2 g →
      (∀ k, ‖fourierCoeff (fun z => (g z : ℂ)) k‖ ≤ ‖fourierCoeff (fun z => (f z : ℂ)) k‖) →
      ∫ z in cell, (g z) ^ 2 ≤ ∫ z in cell, (f z) ^ 2 := by
    intro g hg hgp hk_le
    have hgc : Continuous (fun z => (g z : ℂ)) := Complex.continuous_ofReal.comp hg
    have h1 := parseval_le_of_continuous ϱ hgc hgp.ofReal
    have h2 : ∑' k, ‖fourierCoeff (fun z => (g z : ℂ)) k‖ ^ 2 ≤
        ∑' k, ‖fourierCoeff (fun z => (f z : ℂ)) k‖ ^ 2 :=
      (summable_sq_fourierCoeff hgc).tsum_le_tsum
        (fun k => pow_le_pow_left₀ (norm_nonneg _) (hk_le k) 2) (summable_sq_fourierCoeff hf_c)
    have h3 := tsum_sq_fourierCoeff_le hf_c
    have hQ : ∫ z in Q, (g z) ^ 2 ≤ ∫ z in Q, (f z) ^ 2 := by
      have hcomb : ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖(g z : ℂ)‖ ^ 2 ≤
          ((2 * π) ^ 2 : ℝ)⁻¹ * ∫ z in Q, ‖(f z : ℂ)‖ ^ 2 := h1.trans (h2.trans h3)
      have hmul := mul_le_mul_of_nonneg_left hcomb hπ2.le
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hπ2.ne', one_mul, one_mul] at hmul
      simpa [Complex.norm_real, sq_abs] using hmul
    rw [setIntegral_cell_eq_Q_real (f := fun z => g z ^ 2) (hg.pow 2)
        (fun a b => ⟨by dsimp; rw [(hgp a b).1], by dsimp; rw [(hgp a b).2]⟩),
      setIntegral_cell_eq_Q_real (f := fun z => f z ^ 2) (hf.pow 2)
        (fun a b => ⟨by dsimp; rw [(hfp a b).1], by dsimp; rw [(hfp a b).2]⟩)]
    exact hQ
  have h1 := hcomp (fun z => (u z).1) (continuous_fst.comp hu.1) (hu.2.1.comp Prod.fst)
    hu.norm_fourierCoeff_fst_le
  have h2 := hcomp (fun z => (u z).2) (continuous_snd.comp hu.1) (hu.2.1.comp Prod.snd)
    hu.norm_fourierCoeff_snd_le
  have hpt : ∀ z ∈ cell, ‖u z‖ ^ 2 ≤ (u z).1 ^ 2 + (u z).2 ^ 2 := fun z _ => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |(u z).1| |(u z).2| with hle | hle
    · rw [max_eq_right hle, sq_abs]; nlinarith [sq_nonneg (u z).1]
    · rw [max_eq_left hle, sq_abs]; nlinarith [sq_nonneg (u z).2]
  have hint_lhs : IntegrableOn (fun z => ‖u z‖ ^ 2) cell :=
    (hu.1.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell
  have hint1 : IntegrableOn (fun z => (u z).1 ^ 2) cell :=
    ((continuous_fst.comp hu.1).pow 2).continuousOn.integrableOn_compact isCompact_cell
  have hint2 : IntegrableOn (fun z => (u z).2 ^ 2) cell :=
    ((continuous_snd.comp hu.1).pow 2).continuousOn.integrableOn_compact isCompact_cell
  have hint_rhs : IntegrableOn (fun z => (u z).1 ^ 2 + (u z).2 ^ 2) cell :=
    (((continuous_fst.comp hu.1).pow 2).add ((continuous_snd.comp hu.1).pow 2)).continuousOn.integrableOn_compact isCompact_cell
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_cell hpt
  rw [integral_add hint1 hint2] at hmono
  linarith

/-! ### 2. Integration by parts on `cell` for `C^1` periodic scalars -/

/-- For a `C^1` periodic `F` and a `C^∞` periodic divergence-free velocity `u`,
`∫_{cell} (∇F · u) = 0`. -/
lemma integral_cell_grad_dot_div_free_eq_zero {F : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hF_c1 : ContDiff ℝ 1 F) (hF_per : Periodic2 F)
    (hu_sm : ContDiff ℝ ∞ u) (hu_per : Periodic2 u)
    (hdiv : ∀ z, (fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2 = 0) :
    ∫ z in cell, fderiv ℝ F z (u z) = 0 := by
  have hu_c1 : ContDiff ℝ 1 u := hu_sm.of_le (by simp)
  have hG1 : ContDiff ℝ 1 (fun z => F z * (u z).1) := hF_c1.mul (contDiff_fst.comp hu_c1)
  have hG2 : ContDiff ℝ 1 (fun z => F z * (u z).2) := hF_c1.mul (contDiff_snd.comp hu_c1)
  have hG1_per : Periodic2 (fun z => F z * (u z).1) := fun a b =>
    ⟨by dsimp; rw [(hF_per a b).1, (hu_per a b).1], by dsimp; rw [(hF_per a b).2, (hu_per a b).2]⟩
  have hG2_per : Periodic2 (fun z => F z * (u z).2) := fun a b =>
    ⟨by dsimp; rw [(hF_per a b).1, (hu_per a b).1], by dsimp; rw [(hF_per a b).2, (hu_per a b).2]⟩
  have hpt : ∀ z, fderiv ℝ F z (u z) =
      fderiv ℝ (fun w => F w * (u w).1) z (1, 0) + fderiv ℝ (fun w => F w * (u w).2) z (0, 1) := by
    intro z
    have hdF := hF_c1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) z
    have hdu := hu_c1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) z
    have hdu1 : HasFDerivAt (fun w => (u w).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ u z)) z :=
      hdu.hasFDerivAt.fst
    have hdu2 : HasFDerivAt (fun w => (u w).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ u z)) z :=
      hdu.hasFDerivAt.snd
    have hm1 : fderiv ℝ (fun w => F w * (u w).1) z =
        F z • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ u z)) + (u z).1 • fderiv ℝ F z :=
      (hdF.hasFDerivAt.mul hdu1).fderiv
    have hm2 : fderiv ℝ (fun w => F w * (u w).2) z =
        F z • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ u z)) + (u z).2 • fderiv ℝ F z :=
      (hdF.hasFDerivAt.mul hdu2).fderiv
    have hdecomp : fderiv ℝ F z (u z) =
        (u z).1 * fderiv ℝ F z (1, 0) + (u z).2 * fderiv ℝ F z (0, 1) := by
      have hv : u z = (u z).1 • ((1, 0) : ℝ × ℝ) + (u z).2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hm1, hm2, hdecomp]
    change (u z).1 * fderiv ℝ F z (1, 0) + (u z).2 * fderiv ℝ F z (0, 1) =
      (F z * (fderiv ℝ u z (1, 0)).1 + (u z).1 * fderiv ℝ F z (1, 0)) +
      (F z * (fderiv ℝ u z (0, 1)).2 + (u z).2 * fderiv ℝ F z (0, 1))
    linear_combination -F z * hdiv z
  have hc1 : Continuous (fun z => fderiv ℝ (fun w => F w * (u w).1) z (1, 0)) :=
    (hG1.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  have hc2 : Continuous (fun z => fderiv ℝ (fun w => F w * (u w).2) z (0, 1)) :=
    (hG2.continuous_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  simp_rw [hpt]
  rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_cell)
    (hc2.continuousOn.integrableOn_compact isCompact_cell)]
  have hpi : (-π : ℝ) ≤ π := by linarith [pi_pos]
  -- First integral vanishes by FTC in `x`
  have hi1 : ∫ z in cell, fderiv ℝ (fun w => F w * (u w).1) z (1, 0) = 0 := by
    rw [cell, Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod]
    · simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
      have hinner : ∀ y : ℝ, ∫ x in (-π : ℝ)..π,
          fderiv ℝ (fun w => F w * (u w).1) (x, y) (1, 0) = 0 := by
        intro y
        have hd : ∀ x ∈ uIcc (-π) π, HasDerivAt (fun s => F (s, y) * (u (s, y)).1)
            (fderiv ℝ (fun w => F w * (u w).1) (x, y) (1, 0)) x := fun x _ => by
          have hcomp := (hG1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (x, y)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
          exact hcomp
        have hint : IntervalIntegrable
            (fun x => fderiv ℝ (fun w => F w * (u w).1) (x, y) (1, 0)) volume (-π) π :=
          (hc1.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hp : F (π, y) * (u (π, y)).1 = F (-π, y) * (u (-π, y)).1 := by
          have h1 := (hG1_per (-π) y).1
          dsimp only at h1
          have heq : (-π + 2 * π : ℝ) = π := by ring
          rwa [heq] at h1
        rw [hp, sub_self]
      simp only [Prod.swap_prod_mk]
      simp_rw [hinner]
      exact intervalIntegral.integral_zero
    · exact (hc1.comp continuous_swap).continuousOn.integrableOn_compact isCompact_cell
  -- Second integral vanishes by FTC in `y`
  have hi2 : ∫ z in cell, fderiv ℝ (fun w => F w * (u w).2) z (0, 1) = 0 := by
    rw [cell, Measure.volume_eq_prod, setIntegral_prod]
    · simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
      have hinner : ∀ x : ℝ, ∫ y in (-π : ℝ)..π,
          fderiv ℝ (fun w => F w * (u w).2) (x, y) (0, 1) = 0 := by
        intro x
        have hd : ∀ y ∈ uIcc (-π) π, HasDerivAt (fun s => F (x, s) * (u (x, s)).2)
            (fderiv ℝ (fun w => F w * (u w).2) (x, y) (0, 1)) y := fun y _ => by
          have hcomp := (hG2.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (x, y)).hasFDerivAt.comp_hasDerivAt y
            ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
          exact hcomp
        have hint : IntervalIntegrable
            (fun y => fderiv ℝ (fun w => F w * (u w).2) (x, y) (0, 1)) volume (-π) π :=
          (hc2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hp : F (x, π) * (u (x, π)).2 = F (x, -π) * (u (x, -π)).2 := by
          have h1 := (hG2_per x (-π)).2
          dsimp only at h1
          have heq : (-π + 2 * π : ℝ) = π := by ring
          rwa [heq] at h1
        rw [hp, sub_self]
      simp_rw [hinner]
      exact intervalIntegral.integral_zero
    · exact hc2.continuousOn.integrableOn_compact isCompact_cell
  rw [hi1, hi2, add_zero]

/-! ### 3. Spatial localization of `Kd` and cutoff `cellCutoff` -/

/-- `Kd ϱ d f z` depends only on the values of `f` in the box `|w₁ - z₁| ≤ 2d, |w₂ - z₂| ≤ 2d`. -/
lemma Kd_eq_of_eq_on_box (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {f g : ℝ × ℝ → ℝ}
    {z : ℝ × ℝ} (hfg : ∀ w : ℝ × ℝ, |w.1 - z.1| ≤ 2 * d → |w.2 - z.2| ≤ 2 * d → f w = g w) :
    Kd ϱ d f z = Kd ϱ d g z := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  have hloc : nearPotential ϱ d f =ᶠ[𝓝 z] nearPotential ϱ d g := by
    filter_upwards [Metric.ball_mem_nhds z hd] with w hw
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
    have hw1 : |w.1 - z.1| < d := (le_max_left _ _).trans_lt hw
    have hw2 : |w.2 - z.2| < d := (le_max_right _ _).trans_lt hw
    unfold nearPotential
    congr 1; funext z'
    by_cases h1 : d ≤ |w.1 - z'.1|
    · have : rsupp ≤ |(w.1 - z'.1) / d| := by
        rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
      simp [Gcut, hsupp _ this]
    · by_cases h2 : d ≤ |w.2 - z'.2|
      · have : rsupp ≤ |(w.2 - z'.2) / d| := by
          rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
        simp [Gcut, hsupp _ this]
      · push Not at h1 h2
        have hz1 : |z'.1 - z.1| ≤ 2 * d := by
          have : z'.1 - z.1 = (w.1 - z.1) - (w.1 - z'.1) := by ring
          rw [this]; exact (abs_sub _ _).trans (by linarith)
        have hz2 : |z'.2 - z.2| ≤ 2 * d := by
          have : z'.2 - z.2 = (w.2 - z.2) - (w.2 - z'.2) := by ring
          rw [this]; exact (abs_sub _ _).trans (by linarith)
        rw [hfg z' hz1 hz2]
  have hfderiv : fderiv ℝ (nearPotential ϱ d f) z = fderiv ℝ (nearPotential ϱ d g) z :=
    hloc.fderiv_eq
  unfold Kd
  rw [hfderiv]

/-- Smooth compactly supported cutoff `χ` equal to `1` on `[-π - 1, π + 1]²` and supported in
`[-3π, 3π]²`. -/
def cellCutoff (ϱ : GevreyBump) (w : ℝ × ℝ) : ℝ :=
  ϱ.toFun (w.1 / (2 * π + 2)) * ϱ.toFun (w.2 / (2 * π + 2))

lemma cellCutoff_contDiff (ϱ : GevreyBump) : ContDiff ℝ ∞ (cellCutoff ϱ) :=
  (ϱ.smooth.comp (contDiff_fst.div_const (2 * π + 2))).mul
    (ϱ.smooth.comp (contDiff_snd.div_const (2 * π + 2)))

lemma cellCutoff_range (ϱ : GevreyBump) (w : ℝ × ℝ) :
    0 ≤ cellCutoff ϱ w ∧ cellCutoff ϱ w ≤ 1 := by
  have h1 := ϱ.range (w.1 / (2 * π + 2))
  have h2 := ϱ.range (w.2 / (2 * π + 2))
  unfold cellCutoff
  exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

lemma cellCutoff_one (ϱ : GevreyBump) {w : ℝ × ℝ}
    (h1 : |w.1| ≤ π + 1) (h2 : |w.2| ≤ π + 1) : cellCutoff ϱ w = 1 := by
  have hden : (0 : ℝ) < 2 * π + 2 := by positivity
  have a1 : |w.1 / (2 * π + 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]; linarith
  have a2 : |w.2 / (2 * π + 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]; linarith
  simp [cellCutoff, ϱ.one _ a1, ϱ.one _ a2]

lemma cellCutoff_zero_outside (ϱ : GevreyBump) {w : ℝ × ℝ}
    (h : 3 * π ≤ |w.1| ∨ 3 * π ≤ |w.2|) : cellCutoff ϱ w = 0 := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  have hden : (0 : ℝ) < 2 * π + 2 := by positivity
  have h3pi : 2 * π + 2 ≤ 3 * π := by linarith [pi_gt_three]
  rcases h with h1 | h2
  · have : rsupp ≤ |w.1 / (2 * π + 2)| := by
      rw [abs_div, abs_of_pos hden, le_div_iff₀ hden]; nlinarith
    simp [cellCutoff, hsupp _ this]
  · have : rsupp ≤ |w.2 / (2 * π + 2)| := by
      rw [abs_div, abs_of_pos hden, le_div_iff₀ hden]; nlinarith
    simp [cellCutoff, hsupp _ this]

lemma cellCutoff_hasCompactSupport (ϱ : GevreyBump) : HasCompactSupport (cellCutoff ϱ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Icc (-(3 * π)) (3 * π) ×ˢ Icc (-(3 * π)) (3 * π)) (isCompact_Icc.prod isCompact_Icc) ?_
  intro w hw
  by_contra hnot
  have hor : 3 * π < |w.1| ∨ 3 * π < |w.2| := by
    by_contra hcon; push Not at hcon
    exact hnot ⟨abs_le.1 hcon.1, abs_le.1 hcon.2⟩
  exact hw (cellCutoff_zero_outside ϱ (hor.imp le_of_lt le_of_lt))

/-- For any continuous nonnegative `2π`-periodic `h`,
`∫_{ℝ²} cellCutoff ϱ w * h w ≤ 9 * ∫_{cell} h w`. -/
lemma integral_cellCutoff_mul_le (ϱ : GevreyBump) {h : ℝ × ℝ → ℝ}
    (hh_c : Continuous h) (hh_per : Periodic2 h) (hh_nn : ∀ w, 0 ≤ h w) :
    ∫ w, cellCutoff ϱ w * h w ≤ 9 * ∫ w in cell, h w := by
  set K3 : Set (ℝ × ℝ) := Icc (-(3 * π)) (3 * π) ×ˢ Icc (-(3 * π)) (3 * π)
  have hK3_meas : MeasurableSet K3 := measurableSet_Icc.prod measurableSet_Icc
  have hsupp : Function.support (fun w => cellCutoff ϱ w * h w) ⊆ K3 := by
    intro w hw
    by_contra hnot
    have hor : 3 * π < |w.1| ∨ 3 * π < |w.2| := by
      by_contra hcon; push Not at hcon
      exact hnot ⟨abs_le.1 hcon.1, abs_le.1 hcon.2⟩
    exact hw (by simp [cellCutoff_zero_outside ϱ (hor.imp le_of_lt le_of_lt)])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K3)
    fun w hw => by by_contra hne; exact hw (hsupp hne)]
  have hle_K3 : ∫ w in K3, cellCutoff ϱ w * h w ≤ ∫ w in K3, h w := by
    refine setIntegral_mono_on
      (((cellCutoff_contDiff ϱ).continuous.mul hh_c).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
      (hh_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hK3_meas
      fun w _ => ?_
    have := (cellCutoff_range ϱ w).2
    nlinarith [hh_nn w]
  refine hle_K3.trans ?_
  -- Express `∫_{K3} h = 9 * ∫_{cell} h` via 1D periodicity on `[-3π, 3π] = [-3π,-π] ∪ [-π,π] ∪ [π,3π]`
  have h1d : ∀ {g : ℝ → ℝ}, Continuous g → Function.Periodic g (2 * π) →
      ∫ s in (-(3 * π))..(3 * π), g s = 3 * ∫ s in (-π)..π, g s := by
    intro g hg hp
    have hint : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-(3 * π)) (-π)) (hint (-π) (3 * π)),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-π) π) (hint π (3 * π))]
    have hL : ∫ s in (-(3 * π))..(-π), g s = ∫ s in (-π)..π, g s := by
      have h1 := intervalIntegral.integral_comp_add_right g (2 * π) (a := -(3 * π)) (b := -π)
      have h2 : (fun s => g (s + 2 * π)) = g := funext hp
      rw [h2] at h1
      have ha : -(3 * π) + 2 * π = -π := by ring
      have hb : -π + 2 * π = π := by ring
      rw [ha, hb] at h1; exact h1
    have hR : ∫ s in π..(3 * π), g s = ∫ s in (-π)..π, g s := by
      have h1 := intervalIntegral.integral_comp_add_right g (2 * π) (a := -π) (b := π)
      have h2 : (fun s => g (s + 2 * π)) = g := funext hp
      rw [h2] at h1
      have ha : -π + 2 * π = π := by ring
      have hb : π + 2 * π = 3 * π := by ring
      rw [ha, hb] at h1; exact h1.symm
    rw [hL, hR]; ring
  have hpi3 : -(3 * π) ≤ 3 * π := by linarith [pi_pos]
  have hpi : -π ≤ π := by linarith [pi_pos]
  have hK3_eq : ∫ w in K3, h w = ∫ x in (-(3 * π))..(3 * π), ∫ y in (-(3 * π))..(3 * π), h (x, y) := by
    simp_rw [intervalIntegral.integral_of_le hpi3, ← integral_Icc_eq_integral_Ioc]
    show ∫ w in Icc (-(3 * π)) (3 * π) ×ˢ Icc (-(3 * π)) (3 * π), h w = _
    rw [Measure.volume_eq_prod, setIntegral_prod]
    exact hh_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hcell_eq : ∫ w in cell, h w = ∫ x in (-π)..π, ∫ y in (-π)..π, h (x, y) := by
    simp_rw [intervalIntegral.integral_of_le hpi, ← integral_Icc_eq_integral_Ioc]
    rw [cell, Measure.volume_eq_prod, setIntegral_prod]
    exact hh_c.continuousOn.integrableOn_compact isCompact_cell
  rw [hK3_eq, hcell_eq]
  have hinner : ∀ x, ∫ y in (-(3 * π))..(3 * π), h (x, y) = 3 * ∫ y in (-π)..π, h (x, y) :=
    fun x => h1d (hh_c.comp (continuous_const.prodMk continuous_id)) fun y => (hh_per x y).2
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have hcont_x : Continuous (fun x => ∫ y in (-π)..π, h (x, y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => h (x, y)) (by unfold Function.uncurry; exact hh_c) (-π) π
  have hper_x : Function.Periodic (fun x => ∫ y in (-π)..π, h (x, y)) (2 * π) := fun x =>
    intervalIntegral.integral_congr fun y _ => (hh_per x y).1
  rw [h1d hcont_x hper_x]; linarith

lemma integral_rpow_cellCutoff_mul_le (ϱ : GevreyBump) {f : ℝ × ℝ → ℝ}
    (hf_c : Continuous f) (hf_per : Periodic2 f) {p : ℝ} (hp : 1 ≤ p) :
    ∫ w, |cellCutoff ϱ w * f w| ^ p ≤ 9 * ∫ w in cell, |f w| ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ w, |cellCutoff ϱ w * f w| ^ p ≤ cellCutoff ϱ w * |f w| ^ p := by
    intro w
    have hχ := cellCutoff_range ϱ w
    rw [abs_mul, abs_of_nonneg hχ.1, mul_rpow hχ.1 (abs_nonneg _)]
    have hpow : cellCutoff ϱ w ^ p ≤ cellCutoff ϱ w := by
      rcases eq_or_lt_of_le hχ.1 with h0 | hpos
      · rw [← h0, zero_rpow hp0.ne']
      · calc cellCutoff ϱ w ^ p ≤ cellCutoff ϱ w ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hpos hχ.2 hp
          _ = cellCutoff ϱ w := rpow_one _
    exact mul_le_mul_of_nonneg_right hpow (rpow_nonneg (abs_nonneg _) _)
  have hint1 : Integrable (fun w => |cellCutoff ϱ w * f w| ^ p) := by
    have hc : Continuous (fun w => |cellCutoff ϱ w * f w| ^ p) :=
      (((cellCutoff_contDiff ϱ).continuous.mul hf_c).abs).rpow_const fun _ => Or.inr hp0.le
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.mono (cellCutoff_hasCompactSupport ϱ) fun w hw => ?_
    intro hne
    exact hw (by simp [hne, zero_rpow hp0.ne'])
  have hint2 : Integrable (fun w => cellCutoff ϱ w * |f w| ^ p) := by
    have hc : Continuous (fun w => cellCutoff ϱ w * |f w| ^ p) :=
      (cellCutoff_contDiff ϱ).continuous.mul (hf_c.abs.rpow_const fun _ => Or.inr hp0.le)
    refine hc.integrable_of_hasCompactSupport ?_
    exact (cellCutoff_hasCompactSupport ϱ).mul_right
  refine (integral_mono hint1 hint2 hpt).trans ?_
  refine integral_cellCutoff_mul_le ϱ (hf_c.abs.rpow_const fun _ => Or.inr hp0.le) ?_
    (fun w => rpow_nonneg (abs_nonneg _) _)
  intro a b
  exact ⟨by dsimp; rw [(hf_per a b).1], by dsimp; rw [(hf_per a b).2]⟩

/-! ### 4. `L¹` continuous nonnegative approximation of the drift bound `f` -/

lemma exists_continuous_nonneg_L1_approx {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 T) (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧
      ∫ s in (0 : ℝ)..T, |g s - f s| ≤ δ := by
  have hint_Icc : IntegrableOn f (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hf_int
  have hint_ind : Integrable ((Icc 0 T).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 hint_Icc
  have hmem : MemLp ((Icc 0 T).indicator f) 1 volume := memLp_one_iff_integrable.2 hint_ind
  obtain ⟨g₀, _, heLp, hg₀_c, hg₀_mem⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (ENNReal.ofReal_pos.2 hδ).ne'
  let g : ℝ → ℝ := fun s => max (g₀ s) 0
  refine ⟨g, hg₀_c.max continuous_const, fun s => le_max_right _ _, ?_⟩
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  have hpt : ∀ s ∈ Icc 0 T, |g s - f s| ≤ |((Icc 0 T).indicator f - g₀) s| := by
    intro s hs
    simp only [Pi.sub_apply, indicator_of_mem hs, g]
    have hfs : 0 ≤ f s := hf_nn s hs
    rcases le_total (g₀ s) 0 with hle | hge
    · rw [max_eq_right hle, zero_sub, abs_neg, abs_of_nonneg hfs]
      have : 0 ≤ f s - g₀ s := by linarith
      rw [abs_of_nonneg this]; linarith
    · rw [max_eq_left hge, abs_sub_comm]
  have hint_lhs : IntegrableOn (fun s => |g s - f s|) (Icc 0 T) :=
    (((hg₀_c.max continuous_const).continuousOn.integrableOn_Icc).sub hint_Icc).abs
  have hg₀_int : Integrable g₀ volume := memLp_one_iff_integrable.1 hg₀_mem
  have hint_rhs : Integrable (fun s => ‖((Icc 0 T).indicator f - g₀) s‖) volume :=
    (hint_ind.sub hg₀_int).norm
  have h1 : ∫ s in Icc 0 T, |g s - f s| ≤ ∫ s in Icc 0 T, ‖((Icc 0 T).indicator f - g₀) s‖ :=
    setIntegral_mono_on hint_lhs hint_rhs.integrableOn measurableSet_Icc fun s hs => by
      simpa [Real.norm_eq_abs] using hpt s hs
  have h2 : ∫ s in Icc 0 T, ‖((Icc 0 T).indicator f - g₀) s‖ ≤
      ∫ s, ‖((Icc 0 T).indicator f - g₀) s‖ :=
    setIntegral_le_integral hint_rhs (Eventually.of_forall fun _ => norm_nonneg _)
  have h3 : ∫ s, ‖((Icc 0 T).indicator f - g₀) s‖ ≤ δ := by
    have heq : ENNReal.ofReal (∫ s, ‖((Icc 0 T).indicator f - g₀) s‖) =
        eLpNorm ((Icc 0 T).indicator f - g₀) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hint_ind.sub hg₀_int).aestronglyMeasurable,
        ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall fun _ => norm_nonneg _)]
      congr 1; funext s
      exact (Real.eNorm_eq_ofReal (norm_nonneg _)).symm.trans (by simp)
    have hle' : ENNReal.ofReal (∫ s, ‖((Icc 0 T).indicator f - g₀) s‖) ≤ ENNReal.ofReal δ :=
      heq.le.trans heLp
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 hle'
  exact h1.trans (h2.trans h3)

/-! ### 5. Monotone smooth transition bump `σ` and periodic vertical cutoff `β` -/

/-- Smooth nondecreasing transition function `σ : ℝ → ℝ` built by integrating `ϱ`:
`σ(r) = 0` for `r ≤ 0`, `σ(r) = 1` for `r ≥ 1`, `0 ≤ σ'(r) ≤ 2 / I`. -/
def monotoneBump (ϱ : GevreyBump) (r : ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ∫ s in (-1 : ℝ)..(2 * r - 1), ϱ.toFun s

lemma monotoneBump_hasDerivAt (ϱ : GevreyBump) (r : ℝ) :
    HasDerivAt (monotoneBump ϱ)
      (2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * r - 1)) r := by
  have hd1 : HasDerivAt (fun x => ∫ s in (-1 : ℝ)..x, ϱ.toFun s) (ϱ.toFun (2 * r - 1)) (2 * r - 1) :=
    intervalIntegral.integral_hasDerivAt_right
      (ϱ.smooth.continuous.intervalIntegrable _ _)
      (ϱ.smooth.continuous.stronglyMeasurableAtFilter _ _)
      ϱ.smooth.continuous.continuousAt
  have hd2 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).sub_const 1
  have hcomp := (hd1.comp r hd2).const_mul (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹
  have heq : 2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * r - 1) =
      (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * (ϱ.toFun (2 * r - 1) * 2) := by ring
  rw [heq]; exact hcomp

lemma monotoneBump_contDiff (ϱ : GevreyBump) : ContDiff ℝ ∞ (monotoneBump ϱ) := by
  have hderiv : deriv (monotoneBump ϱ) =
      fun r => 2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * r - 1) :=
    funext fun r => (monotoneBump_hasDerivAt ϱ r).deriv
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (monotoneBump_hasDerivAt ϱ r).differentiableAt, ?_⟩
  rw [hderiv]
  exact contDiff_const.mul (ϱ.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma monotoneBump_zero_of_le (ϱ : GevreyBump) {r : ℝ} (hr : r ≤ 0) :
    monotoneBump ϱ r = 0 := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  unfold monotoneBump
  have hz : ∫ s in (-1 : ℝ)..(2 * r - 1), ϱ.toFun s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_ge (by linarith : 2 * r - 1 ≤ -1)] at hs
    apply hsupp; rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
  rw [hz, mul_zero]

lemma monotoneBump_one_of_ge (ϱ : GevreyBump) {r : ℝ} (hr : 1 ≤ r) :
    monotoneBump ϱ r = 1 := by
  obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
  have hI : 0 < ∫ s in (-1 : ℝ)..1, ϱ.toFun s := gevrBump_integral_pos ϱ
  unfold monotoneBump
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (ϱ.smooth.continuous.intervalIntegrable (μ := volume) (-1) 1)
    (ϱ.smooth.continuous.intervalIntegrable (μ := volume) 1 (2 * r - 1))).symm
  have hz : ∫ s in (1 : ℝ)..(2 * r - 1), ϱ.toFun s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ 2 * r - 1)] at hs
    apply hsupp; rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.1]
  rw [hsplit, hz, add_zero, inv_mul_cancel₀ hI.ne']

lemma monotoneBump_range (ϱ : GevreyBump) (r : ℝ) :
    0 ≤ monotoneBump ϱ r ∧ monotoneBump ϱ r ≤ 1 := by
  have hmono : Monotone (monotoneBump ϱ) := by
    refine monotone_of_deriv_nonneg (fun x => (monotoneBump_hasDerivAt ϱ x).differentiableAt)
      fun x => ?_
    rw [(monotoneBump_hasDerivAt ϱ x).deriv]
    have hI := gevrBump_integral_pos ϱ
    exact mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 hI.le)) (ϱ.range _).1
  rcases le_total r 0 with h0 | h0
  · rw [monotoneBump_zero_of_le ϱ h0]; exact ⟨le_rfl, zero_le_one⟩
  · rcases le_total 1 r with h1 | h1
    · rw [monotoneBump_one_of_ge ϱ h1]; exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by rw [← monotoneBump_zero_of_le ϱ le_rfl]; exact hmono h0,
             by rw [← monotoneBump_one_of_ge ϱ le_rfl]; exact hmono h1⟩

/-- Periodic smooth vertical cutoff `β(y, h, z) = σ((|wrap z.2| - y) / h)`:
equals `0` for `|wrap z.2| ≤ y`, equals `1` for `|wrap z.2| ≥ y + h`. -/
def vertCutoff (ϱ : GevreyBump) (y h : ℝ) (z : ℝ × ℝ) : ℝ :=
  monotoneBump ϱ ((|wrap z.2| - y) / h)

lemma vertCutoff_periodic (ϱ : GevreyBump) (y h : ℝ) : Periodic2 (vertCutoff ϱ y h) := fun a b =>
  ⟨rfl, by simp only [vertCutoff, wrap_add_two_pi]⟩

lemma vertCutoff_range (ϱ : GevreyBump) (y h : ℝ) (z : ℝ × ℝ) :
    0 ≤ vertCutoff ϱ y h z ∧ vertCutoff ϱ y h z ≤ 1 :=
  monotoneBump_range ϱ _

lemma vertCutoff_zero (ϱ : GevreyBump) {y h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hz : |wrap z.2| ≤ y) : vertCutoff ϱ y h z = 0 :=
  monotoneBump_zero_of_le ϱ (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)

lemma vertCutoff_one (ϱ : GevreyBump) {y h : ℝ} (hh : 0 < h) {z : ℝ × ℝ}
    (hz : y + h ≤ |wrap z.2|) : vertCutoff ϱ y h z = 1 :=
  monotoneBump_one_of_ge ϱ ((one_le_div hh).2 (by linarith))

/-- For `0 < y` and `y + h < 2` (well inside `(0, π)`), `z ↦ vertCutoff ϱ y h z` is `C^∞` on `ℝ²`,
and at any `z ∈ cell` its spatial Fréchet derivative equals `sign(z.2) * (σ' / h) * snd`. -/
lemma vertCutoff_contDiff_and_fderiv (ϱ : GevreyBump) {y h : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hyh : y + h < 2) :
    ContDiff ℝ ∞ (vertCutoff ϱ y h) ∧
    ∀ z ∈ cell, ∀ v : ℝ × ℝ,
      fderiv ℝ (vertCutoff ϱ y h) z v =
        (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) *
        (2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((|z.2| - y) / h) - 1) / h) * v.2 := by
  have h1 : ContDiff ℝ ∞ (vertCutoff ϱ y h) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hlow : |wrap z.2| < y / 2
    · -- Near `wrap z.2 = 0`: locally `0`
      have hδ : 0 < y / 2 := by positivity
      have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        have hlt_pi : |wrap z.2| < π := by linarith [pi_gt_three]
        have hrc := PeriodizeAux.round_const_near hlt_pi
        have hball : Metric.ball z.2 (y / 4) ∈ 𝓝 z.2 := Metric.ball_mem_nhds _ (by positivity)
        have hnhds : Prod.snd ⁻¹' (Metric.ball z.2 (y / 4) ∩ {s | wrap s = s - 2 * π * (round (z.2 / (2 * π)) : ℝ)}) ∈ 𝓝 z :=
          continuous_snd.continuousAt.preimage_mem_nhds (Filter.inter_mem hball hrc)
        filter_upwards [hnhds] with w hw
        have hwb : |w.2 - z.2| < y / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hw.1
        have hweq : wrap w.2 = w.2 - 2 * π * (round (z.2 / (2 * π)) : ℝ) := hw.2
        have hdiff : |wrap w.2 - wrap z.2| < y / 4 := by
          rw [hweq]; unfold wrap; simpa [sub_sub_sub_cancel_right] using hwb
        have hle : |wrap w.2| ≤ y := by
          have := abs_sub_abs_le_abs_sub (wrap w.2) (wrap z.2); linarith
        exact vertCutoff_zero ϱ hh hle
      exact contDiffAt_const.congr_of_eventuallyEq hloc
    · by_cases hhi : 5 / 2 < |wrap z.2|
      · -- Near `|wrap z.2| = π`: locally `1`
        have hstep : ∀ {x t : ℝ}, 5 / 2 < |wrap x| → |t - x| < 1 / 4 → 2 < |wrap t| := by
          intro x t hx ht
          by_contra hle; push Not at hle
          set m : ℤ := round (t / (2 * π))
          have htm : |t - 2 * π * m| ≤ 2 := hle
          have hxm : |x - 2 * π * m| < π := by
            have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
            rw [this]
            have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
            exact (abs_add_le _ _).trans_lt (by linarith [pi_gt_three])
          have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
          have : |x - 2 * π * m| < 9 / 4 := by
            have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
            rw [this]
            have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
            exact (abs_add_le _ _).trans_lt (by linarith)
          rw [hwx] at hx; linarith
        have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
          have hw2 : |w.2 - z.2| < 1 / 4 := (le_max_right _ _).trans_lt hw
          have hgt := hstep hhi hw2
          exact vertCutoff_one ϱ hh (by linarith)
        exact contDiffAt_const.congr_of_eventuallyEq hloc
      · -- Middle region: `y / 2 ≤ |wrap z.2| ≤ 5 / 2 < π`, so `wrap` is locally affine and nonzero!
        push Not at hlow hhi
        have hlt_pi : |wrap z.2| < π := by linarith [pi_gt_three]
        have hrc := PeriodizeAux.round_const_near hlt_pi
        set k : ℤ := round (z.2 / (2 * π))
        set s0 : ℝ := wrap z.2
        have hs0_ne : s0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlow; linarith
        have hball : Metric.ball z.2 (|s0| / 2) ∈ 𝓝 z.2 := Metric.ball_mem_nhds _ (by positivity)
        have hnhds : Prod.snd ⁻¹' (Metric.ball z.2 (|s0| / 2) ∩ {s | wrap s = s - 2 * π * k}) ∈ 𝓝 z :=
          continuous_snd.continuousAt.preimage_mem_nhds (Filter.inter_mem hball hrc)
        rcases lt_or_gt_of_ne hs0_ne with hneg | hpos
        · have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z]
              fun w => monotoneBump ϱ ((-(w.2 - 2 * π * k) - y) / h) := by
            filter_upwards [hnhds] with w hw
            have hwb : |w.2 - z.2| < |s0| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hw.1
            have hweq : wrap w.2 = w.2 - 2 * π * k := hw.2
            have hwneg : w.2 - 2 * π * k < 0 := by
              have : s0 = z.2 - 2 * π * k := rfl
              rw [abs_of_neg hneg] at hwb
              linarith [(abs_lt.1 hwb).2]
            simp only [vertCutoff, hweq, abs_of_neg hwneg]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
          exact ((monotoneBump_contDiff ϱ).comp
            ((((contDiff_snd.sub contDiff_const).neg).sub contDiff_const).div_const h)).contDiffAt
        · have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z]
              fun w => monotoneBump ϱ (((w.2 - 2 * π * k) - y) / h) := by
            filter_upwards [hnhds] with w hw
            have hwb : |w.2 - z.2| < |s0| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hw.1
            have hweq : wrap w.2 = w.2 - 2 * π * k := hw.2
            have hwpos : 0 < w.2 - 2 * π * k := by
              have : s0 = z.2 - 2 * π * k := rfl
              rw [abs_of_pos hpos] at hwb
              linarith [(abs_lt.1 hwb).1]
            simp only [vertCutoff, hweq, abs_of_pos hwpos]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
          exact ((monotoneBump_contDiff ϱ).comp
            (((contDiff_snd.sub contDiff_const).sub contDiff_const).div_const h)).contDiffAt
  refine ⟨h1, fun z hz v => ?_⟩
  have hz2_le : |z.2| ≤ π := abs_le.2 hz.2
  have habs_wrap : |wrap z.2| = |z.2| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi hz2_le
  by_cases hlow : |z.2| < y / 2
  · -- Locally constant `0`
    have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      have hlt_pi : |wrap z.2| < π := by rw [habs_wrap]; linarith [pi_gt_three]
      have hrc := PeriodizeAux.round_const_near hlt_pi
      have hball : Metric.ball z.2 (y / 4) ∈ 𝓝 z.2 := Metric.ball_mem_nhds _ (by positivity)
      have hnhds : Prod.snd ⁻¹' (Metric.ball z.2 (y / 4) ∩ {s | wrap s = s - 2 * π * (round (z.2 / (2 * π)) : ℝ)}) ∈ 𝓝 z :=
        continuous_snd.continuousAt.preimage_mem_nhds (Filter.inter_mem hball hrc)
      filter_upwards [hnhds] with w hw
      have hwb : |w.2 - z.2| < y / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hw.1
      have hdiff : |wrap w.2 - wrap z.2| < y / 4 := by
        rw [hw.2]; unfold wrap; simpa [sub_sub_sub_cancel_right] using hwb
      have hle : |wrap w.2| ≤ y := by
        have := abs_sub_abs_le_abs_sub (wrap w.2) (wrap z.2); linarith
      exact vertCutoff_zero ϱ hh hle
    rw [hloc.fderiv_eq, fderiv_const_apply]
    obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
    have harg : rsupp ≤ |2 * ((|z.2| - y) / h) - 1| := by
      have hneg : (|z.2| - y) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
      rw [abs_of_nonpos (by linarith)]; linarith
    simp [hsupp _ harg]
  · by_cases hhi : 5 / 2 < |z.2|
    · -- Locally constant `1`
      have hhi_w : 5 / 2 < |wrap z.2| := by rwa [habs_wrap]
      have hstep : ∀ {x t : ℝ}, 5 / 2 < |wrap x| → |t - x| < 1 / 4 → 2 < |wrap t| := by
        intro x t hx ht
        by_contra hle; push Not at hle
        set m : ℤ := round (t / (2 * π))
        have htm : |t - 2 * π * m| ≤ 2 := hle
        have hxm : |x - 2 * π * m| < π := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith [pi_gt_three])
        have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
        have : |x - 2 * π * m| < 9 / 4 := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith)
        rw [hwx] at hx; linarith
      have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw2 : |w.2 - z.2| < 1 / 4 := (le_max_right _ _).trans_lt hw
        exact vertCutoff_one ϱ hh (by linarith [hstep hhi_w hw2])
      rw [hloc.fderiv_eq, fderiv_const_apply]
      obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
      have harg : rsupp ≤ |2 * ((|z.2| - y) / h) - 1| := by
        have hge1 : 1 ≤ (|z.2| - y) / h := (one_le_div hh).2 (by linarith)
        rw [abs_of_nonneg (by linarith)]; linarith
      simp [hsupp _ harg]
    · -- `y / 2 ≤ |z.2| ≤ 5 / 2 < π`: `wrap w.2 = w.2` near `z`
      push Not at hlow hhi
      have hz2_ne : z.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlow; linarith
      have hball : Metric.ball z (min (|z.2| / 2) (1 / 4)) ∈ 𝓝 z :=
        Metric.ball_mem_nhds z (lt_min (by positivity) (by norm_num))
      rcases lt_or_gt_of_ne hz2_ne with hneg | hpos
      · have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun w => monotoneBump ϱ ((-w.2 - y) / h) := by
          filter_upwards [hball] with w hw
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
          have hw2 : |w.2 - z.2| < min (|z.2| / 2) (1 / 4) := (le_max_right _ _).trans_lt hw
          have hw2_a : |w.2 - z.2| < |z.2| / 2 := lt_of_lt_of_le hw2 (min_le_left _ _)
          have hw2_b : |w.2 - z.2| < 1 / 4 := lt_of_lt_of_le hw2 (min_le_right _ _)
          have hlt_pi : |w.2| < π := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; linarith [pi_gt_three]
          have hwneg : w.2 < 0 := by
            rw [abs_of_neg hneg] at hw2_a; linarith [(abs_lt.1 hw2_a).2]
          simp only [vertCutoff, wrap_eq_self hlt_pi, abs_of_neg hwneg]
        have hd_inner : HasFDerivAt (fun w : ℝ × ℝ => (-w.2 - y) / h)
            ((-h⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
          have h1 : HasFDerivAt (fun w : ℝ × ℝ => -w.2 - y)
              ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
            simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).neg.sub_const y
          simpa [div_eq_inv_mul, smul_smul] using h1.const_mul h⁻¹
        have hd := (monotoneBump_hasDerivAt ϱ ((-z.2 - y) / h)).comp_hasFDerivAt z hd_inner
        have hfd := hd.fderiv
        change fderiv ℝ (fun w : ℝ × ℝ => monotoneBump ϱ ((-w.2 - y) / h)) z = _ at hfd
        rw [hloc.fderiv_eq, hfd]
        have hnotpos : ¬ (0 < z.2) := not_lt.2 hneg.le
        simp only [hnotpos, hneg, ↓reduceIte, abs_of_neg hneg]
        change (2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((-z.2 - y) / h) - 1)) *
            ((-h⁻¹) * v.2) = _
        ring
      · have hloc : vertCutoff ϱ y h =ᶠ[𝓝 z] fun w => monotoneBump ϱ ((w.2 - y) / h) := by
          filter_upwards [hball] with w hw
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
          have hw2 : |w.2 - z.2| < min (|z.2| / 2) (1 / 4) := (le_max_right _ _).trans_lt hw
          have hw2_a : |w.2 - z.2| < |z.2| / 2 := lt_of_lt_of_le hw2 (min_le_left _ _)
          have hw2_b : |w.2 - z.2| < 1 / 4 := lt_of_lt_of_le hw2 (min_le_right _ _)
          have hlt_pi : |w.2| < π := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; linarith [pi_gt_three]
          have hwpos : 0 < w.2 := by
            rw [abs_of_pos hpos] at hw2_a; linarith [(abs_lt.1 hw2_a).1]
          simp only [vertCutoff, wrap_eq_self hlt_pi, abs_of_pos hwpos]
        have hd_inner : HasFDerivAt (fun w : ℝ × ℝ => (w.2 - y) / h)
            ((h⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
          have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.2 - y)
              (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
            (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const y
          simpa [div_eq_inv_mul] using h1.const_mul h⁻¹
        have hd := (monotoneBump_hasDerivAt ϱ ((z.2 - y) / h)).comp_hasFDerivAt z hd_inner
        have hfd := hd.fderiv
        change fderiv ℝ (fun w : ℝ × ℝ => monotoneBump ϱ ((w.2 - y) / h)) z = _ at hfd
        rw [hloc.fderiv_eq, hfd]
        simp only [hpos, ↓reduceIte, abs_of_pos hpos]
        change (2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((z.2 - y) / h) - 1)) *
            (h⁻¹ * v.2) = _
        ring

lemma vertCutoff_hasDerivAt_y (ϱ : GevreyBump) {h : ℝ} (_hh : 0 < h) (y : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s => vertCutoff ϱ s h z)
      (-(2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((|wrap z.2| - y) / h) - 1) / h)) y := by
  have hd_in : HasDerivAt (fun s => (|wrap z.2| - s) / h) (-h⁻¹) y := by
    have h1 : HasDerivAt (fun s => |wrap z.2| - s) (-1) y := (hasDerivAt_id y).const_sub |wrap z.2|
    have h2 := h1.div_const h
    rwa [show (-1 : ℝ) / h = -h⁻¹ by ring] at h2
  have hd := (monotoneBump_hasDerivAt ϱ ((|wrap z.2| - y) / h)).comp y hd_in
  have heq : -(2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((|wrap z.2| - y) / h) - 1) / h) =
      2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ * ϱ.toFun (2 * ((|wrap z.2| - y) / h) - 1) * -h⁻¹ := by ring
  rw [heq]; exact hd

/-! ### 6. Iterative integral inequality and Remark 4.4 core theorem -/

/-- If `A₀(t) ≤ M₀` and `A_{i+1}(t) ≤ K ∫₀ᵗ A_i(s) ds + B` on `[0, T]` for `i < N`, then
for all `m ≤ N`, `A_m(t) ≤ M₀ (K t)^m / m! + B ∑_{k < m} (K t)^k / k!`. -/
lemma iter_integral_bound {N : ℕ} {T K B M₀ : ℝ} (_hT : 0 ≤ T) (hK : 0 ≤ K) (_hB : 0 ≤ B)
    {A : ℕ → ℝ → ℝ} (hcont : ∀ i ≤ N, ContinuousOn (A i) (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, A 0 t ≤ M₀)
    (hstep : ∀ i < N, ∀ t ∈ Icc 0 T, A (i + 1) t ≤ K * (∫ s in (0 : ℝ)..t, A i s) + B) :
    ∀ m ≤ N, ∀ t ∈ Icc 0 T,
      A m t ≤ M₀ * (K * t) ^ m / (m.factorial : ℝ) +
        B * ∑ k ∈ Finset.range m, (K * t) ^ k / (k.factorial : ℝ) := by
  intro m hm
  induction m with
  | zero =>
    intro t ht
    simpa using h0 t ht
  | succ m ih =>
    intro t ht
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hint_A : IntervalIntegrable (A m) volume 0 t :=
      ((hcont m hm_lt.le).mono hsub).intervalIntegrable_of_Icc ht.1
    let rhs : ℝ → ℝ := fun s =>
      M₀ * (K * s) ^ m / (m.factorial : ℝ) +
        B * ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ)
    have hsum_c : Continuous (fun s => ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ)) := by
      classical
      induction (Finset.range m) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a S ha ihS =>
        have : (fun s => ∑ k ∈ insert a S, (K * s) ^ k / (k.factorial : ℝ)) =
            fun s => (K * s) ^ a / (a.factorial : ℝ) + ∑ k ∈ S, (K * s) ^ k / (k.factorial : ℝ) :=
          funext fun s => Finset.sum_insert ha
        rw [this]
        exact (((continuous_const.mul continuous_id).pow a).div_const _).add ihS
    have hrhs_c : Continuous rhs :=
      (((continuous_const.mul ((continuous_const.mul continuous_id).pow m)).div_const _).add
        (continuous_const.mul hsum_c))
    have hmono : ∫ s in (0 : ℝ)..t, A m s ≤ ∫ s in (0 : ℝ)..t, rhs s :=
      intervalIntegral.integral_mono_on ht.1 hint_A (hrhs_c.intervalIntegrable 0 t)
        fun s hs => ih hm_lt.le s (hsub hs)
    have hpow_int : ∀ k : ℕ, K * (∫ s in (0 : ℝ)..t, (K * s) ^ k / (k.factorial : ℝ)) =
        (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      intro k
      have h1 : (fun s => (K * s) ^ k / (k.factorial : ℝ)) =
          fun s => (K ^ k / (k.factorial : ℝ)) * s ^ k := by
        funext s; rw [mul_pow]; ring
      rw [h1, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero, mul_pow, Nat.factorial_succ]
      push_cast
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hk1]
      ring
    have hrhs_eval : K * (∫ s in (0 : ℝ)..t, rhs s) + B =
        M₀ * (K * t) ^ (m + 1) / ((m + 1).factorial : ℝ) +
          B * ∑ k ∈ Finset.range (m + 1), (K * t) ^ k / (k.factorial : ℝ) := by
      have hi1 : IntervalIntegrable (fun s => M₀ * (K * s) ^ m / (m.factorial : ℝ)) volume 0 t :=
        (((continuous_const.mul ((continuous_const.mul continuous_id).pow m)).div_const _).intervalIntegrable 0 t)
      have hi2 : IntervalIntegrable (fun s => B * ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ)) volume 0 t :=
        (continuous_const.mul hsum_c).intervalIntegrable 0 t
      have hadd_int : ∫ s in (0 : ℝ)..t, rhs s =
          (∫ s in (0 : ℝ)..t, M₀ * (K * s) ^ m / (m.factorial : ℝ)) +
          (∫ s in (0 : ℝ)..t, B * ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ)) :=
        intervalIntegral.integral_add hi1 hi2
      rw [hadd_int]
      have hterm1 : K * (∫ s in (0 : ℝ)..t, M₀ * (K * s) ^ m / (m.factorial : ℝ)) =
          M₀ * (K * t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        have e : (fun s => M₀ * (K * s) ^ m / (m.factorial : ℝ)) =
            fun s => M₀ * ((K * s) ^ m / (m.factorial : ℝ)) := by funext s; ring
        rw [e, intervalIntegral.integral_const_mul, mul_left_comm, hpow_int m]; ring
      have hterm2 : K * (∫ s in (0 : ℝ)..t, B * ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ)) + B =
          B * ∑ k ∈ Finset.range (m + 1), (K * t) ^ k / (k.factorial : ℝ) := by
        have hcS_all : ∀ S : Finset ℕ, Continuous (fun s => ∑ k ∈ S, (K * s) ^ k / (k.factorial : ℝ)) := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert b S' hb ihS' =>
            have : (fun s => ∑ k ∈ insert b S', (K * s) ^ k / (k.factorial : ℝ)) =
                fun s => (K * s) ^ b / (b.factorial : ℝ) + ∑ k ∈ S', (K * s) ^ k / (k.factorial : ℝ) :=
              funext fun s => Finset.sum_insert hb
            rw [this]
            exact (((continuous_const.mul continuous_id).pow b).div_const _).add ihS'
        have hint_sum : ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, (K * s) ^ k / (k.factorial : ℝ) =
            ∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..t, (K * s) ^ k / (k.factorial : ℝ) := by
          classical
          induction (Finset.range m) using Finset.induction_on with
          | empty => simp
          | @insert a S ha ihS =>
            have hfun : (fun s => ∑ k ∈ insert a S, (K * s) ^ k / (k.factorial : ℝ)) =
                fun s => (K * s) ^ a / (a.factorial : ℝ) + ∑ k ∈ S, (K * s) ^ k / (k.factorial : ℝ) :=
              funext fun s => Finset.sum_insert ha
            have ha_int : IntervalIntegrable (fun s => (K * s) ^ a / (a.factorial : ℝ)) volume 0 t :=
              (((continuous_const.mul continuous_id).pow a).div_const _).intervalIntegrable 0 t
            rw [hfun, intervalIntegral.integral_add ha_int ((hcS_all S).intervalIntegrable 0 t),
              ihS, Finset.sum_insert ha]
        rw [intervalIntegral.integral_const_mul, hint_sum, mul_left_comm, Finset.mul_sum]
        have hsum_eq : ∑ k ∈ Finset.range m, K * (∫ s in (0 : ℝ)..t, (K * s) ^ k / (k.factorial : ℝ)) =
            ∑ k ∈ Finset.range m, (K * t) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          Finset.sum_congr rfl fun k _ => hpow_int k
        rw [hsum_eq, Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        ring
      rw [mul_add]; linarith
    calc A (m + 1) t ≤ K * (∫ s in (0 : ℝ)..t, A m s) + B := hstep m hm_lt t ht
      _ ≤ K * (∫ s in (0 : ℝ)..t, rhs s) + B := add_le_add (mul_le_mul_of_nonneg_left hmono hK) le_rfl
      _ = M₀ * (K * t) ^ (m + 1) / ((m + 1).factorial : ℝ) +
          B * ∑ k ∈ Finset.range (m + 1), (K * t) ^ k / (k.factorial : ℝ) := hrhs_eval

/-- Algebraic helper for Hölder splitting: for `m ≥ 0`, `M ≥ 2`, `p = M²`,
`m ^ (1 - 1 / p) ≤ 2 * m + 2 * exp (-M)`. -/
lemma rpow_holder_split {m M : ℝ} (hm : 0 ≤ m) (hM : 2 ≤ M) :
    m ^ (1 - 1 / (M ^ 2)) ≤ 2 * m + 2 * exp (-M) := by
  have hp_pos : (0 : ℝ) < M ^ 2 := by positivity
  have h1p : 0 < 1 - 1 / (M ^ 2) := by
    have : 1 / (M ^ 2) ≤ 1 / 4 := by
      rw [one_div_le_one_div hp_pos (by norm_num)]; nlinarith
    linarith
  have he_le2 : exp (1 / M) ≤ 2 := by
    have hhalf : 1 / M ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hM
    have he12 : exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith [(abs_le.1 h).2]
    exact (exp_le_exp.2 hhalf).trans he12
  rcases le_or_gt m (exp (-M)) with hle | hgt
  · have h1 : m ^ (1 - 1 / (M ^ 2)) ≤ (exp (-M)) ^ (1 - 1 / (M ^ 2)) :=
      rpow_le_rpow hm hle h1p.le
    have h2 : (exp (-M)) ^ (1 - 1 / (M ^ 2)) = exp (-M) * exp (1 / M) := by
      rw [← exp_mul, ← exp_add]; congr 1
      have hM0 : M ≠ 0 := by linarith
      field_simp [hM0]; ring
    rw [h2] at h1
    have h3 : exp (-M) * exp (1 / M) ≤ 2 * exp (-M) := by
      nlinarith [exp_pos (-M)]
    linarith
  · have hm_pos : 0 < m := lt_trans (exp_pos (-M)) hgt
    have hinv : m ^ (-(1 / (M ^ 2))) ≤ exp (1 / M) := by
      have h1 : m ^ (-(1 / (M ^ 2))) ≤ (exp (-M)) ^ (-(1 / (M ^ 2))) :=
        rpow_le_rpow_of_nonpos (exp_pos (-M)) hgt.le (neg_nonpos.2 (by positivity))
      have h2 : (exp (-M)) ^ (-(1 / (M ^ 2))) = exp (1 / M) := by
        rw [← exp_mul]; congr 1
        have hM0 : M ≠ 0 := by linarith
        field_simp [hM0]
      rwa [h2] at h1
    have hsplit : m ^ (1 - 1 / (M ^ 2)) = m * m ^ (-(1 / (M ^ 2))) := by
      rw [sub_eq_add_neg, rpow_add hm_pos, rpow_one]
    rw [hsplit]
    have hmul : m * m ^ (-(1 / (M ^ 2))) ≤ 2 * m := by
      calc m * m ^ (-(1 / (M ^ 2))) ≤ m * exp (1 / M) := mul_le_mul_of_nonneg_left hinv hm_pos.le
        _ ≤ m * 2 := mul_le_mul_of_nonneg_left he_le2 hm_pos.le
        _ = 2 * m := by ring
    linarith [exp_pos (-M)]

/-! ### 7. Modular step bounds and Remark 4.4 core theorem -/

private lemma first_compare_E_deriv_ptwise (ϱ : GevreyBump) {γ a₁ Q₁ ε C2 y h T s : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 8) (ha1_nn : 0 ≤ a₁) (hQ1 : 1 ≤ Q₁)
    (hε_pos : 0 < ε) (hC2_ge1 : 1 ≤ C2)
    (hC2_bd : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C2 * ∫ z, f z ^ 2)
    (hh_pos : 0 < h) (hy_lo : γ / 2 ≤ y) (hy_hi : y + h ≤ 29 * γ / 16)
    (hT : 0 < T) (hs : s ∈ Ioo 0 T)
    {q v W1 : ℝ → ℝ × ℝ → ℝ} {u uW : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hq_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => q p.1 p.2) (Icc 0 T ×ˢ univ))
    (hq_per : ∀ t ∈ Icc 0 T, Periodic2 (q t))
    (hq_eqn : ∀ t ∈ Ioo 0 T, ∀ z, deriv (fun r => q r z) t + fderiv ℝ (q t) z (u t z) = 0)
    (hv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => v p.1 p.2) (Icc 0 T ×ˢ univ))
    (hv_per : ∀ t ∈ Icc 0 T, Periodic2 (v t))
    (hv_rng : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ v t z ∧ v t z ≤ ε)
    (hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ t ∈ Icc 0 T, Periodic2 (u t))
    (hu_vel : ∀ t ∈ Icc 0 T, IsSQGVelocity (fun z => a₁ * q t z + v t z) (u t))
    (hW_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => W1 p.1 p.2) (Icc 0 T ×ˢ univ))
    (hW_per : ∀ t ∈ Icc 0 T, Periodic2 (W1 t))
    (hW_vel : ∀ t ∈ Icc 0 T, IsSQGVelocity (W1 t) (uW t))
    (hW_eqn : ∀ t ∈ Ioo 0 T, ∀ z, deriv (fun r => W1 r z) t +
      fderiv ℝ (W1 t) z (a₁ • uW t z + (velOf (v t) z - Kd ϱ (γ / 4) (v t) z)) = 0)
    (hW_grad : ∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (W1 t) z‖ ≤ Q₁ ^ 100)
    (hW_plat : ∀ t ∈ Icc 0 T, ∀ z, |z.2| ≤ 4 * γ → W1 t z = 1)
    (hw_L2 : ∫ z in cell, ‖u s z - a₁ • uW s z - velOf (v s) z‖ ^ 2 ≤
      2 * a₁ ^ 2 * ∫ z in cell, (q s z - W1 s z) ^ 2) :
    ∫ z in cell, fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
      (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) ≤
      (4 * a₁ + 9 * C2 + 2) * Q₁ ^ 100 *
        ((∫ z in cell, (q s z - W1 s z) ^ 2) + ε * ∫ z in cell, v s z * vertCutoff ϱ y h z) := by
  have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  have hd_pos : 0 < γ / 4 := by positivity
  have hF_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2) (Icc 0 T ×ˢ univ) :=
    ((hq_sm.of_le (by simp)).sub hW_c1).pow 2
  have hq_sm_s : ContDiff ℝ ∞ (q s) := contDiffOn_univ.1
    (hq_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
  have hv_sm_s : ContDiff ℝ ∞ (v s) := contDiffOn_univ.1
    (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
  have hu_sm_s : ContDiff ℝ ∞ (u s) := contDiffOn_univ.1
    (hu_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
  have hW_c1_s : ContDiff ℝ 1 (W1 s) := contDiffOn_univ.1
    (hW_c1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
  set Es : ℝ := ∫ z in cell, (q s z - W1 s z) ^ 2
  set ms : ℝ := ∫ z in cell, v s z * vertCutoff ϱ y h z
  have hEs_nn : 0 ≤ Es := integral_nonneg fun _ => sq_nonneg _
  have hms_nn : 0 ≤ ms := setIntegral_nonneg measurableSet_cell fun z _ =>
    mul_nonneg (hv_rng s hs_cc z).1 (vertCutoff_range ϱ y h z).1
  -- Pointwise time derivative
  have hpt : ∀ z, fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
      (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) =
      -(fderiv ℝ (fun w => (q s w - W1 s w) ^ 2) z (u s z)) -
      2 * (q s z - W1 s z) *
        fderiv ℝ (W1 s) z ((u s z - a₁ • uW s z - velOf (v s) z) + Kd ϱ (γ / 4) (v s) z) := by
    intro z
    have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, z) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
    have hfd_eq : fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
        (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) =
        deriv (fun r => (q r z - W1 r z) ^ 2) s := by
      have hd1 := (hF_c1.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
        (s, z) ⟨hs_cc, mem_univ _⟩).hasFDerivWithinAt
      have hd2 := hd1.hasFDerivAt hnhds
      have hmap : HasDerivAt (fun r : ℝ => (r, z)) (1, (0, 0)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
      exact (hd2.comp_hasDerivAt s hmap).deriv.symm
    have hq_d : DifferentiableAt ℝ (fun r => q r z) s :=
      ((hq_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun r hr => ⟨hr, mem_univ _⟩).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
    have hW_d : DifferentiableAt ℝ (fun r => W1 r z) s :=
      ((hW_c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun r hr => ⟨hr, mem_univ _⟩).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hsq_d : HasDerivAt (fun r => (q r z - W1 r z) ^ 2)
        (2 * (q s z - W1 s z) * (deriv (fun r => q r z) s - deriv (fun r => W1 r z) s)) s := by
      have h1 := (hq_d.hasDerivAt.sub hW_d.hasDerivAt).pow 2
      have h2 : ((2 : ℕ) : ℝ) * (q s z - W1 s z) ^ (2 - 1) *
          (deriv (fun r => q r z) s - deriv (fun r => W1 r z) s) =
          2 * (q s z - W1 s z) * (deriv (fun r => q r z) s - deriv (fun r => W1 r z) s) := by
        simp
      change HasDerivAt (fun r => (q r z - W1 r z) ^ 2)
        (((2 : ℕ) : ℝ) * (q s z - W1 s z) ^ (2 - 1) *
          (deriv (fun r => q r z) s - deriv (fun r => W1 r z) s)) s at h1
      rwa [h2] at h1
    have hsp_d : HasFDerivAt (fun w => (q s w - W1 s w) ^ 2)
        ((2 * (q s z - W1 s z)) • (fderiv ℝ (q s) z - fderiv ℝ (W1 s) z)) z := by
      have h1 := ((hq_sm_s.differentiable (by simp) z).hasFDerivAt.sub
        (hW_c1_s.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0) z).hasFDerivAt).pow 2
      have h2 : (2 • (q s z - W1 s z) ^ (2 - 1)) • (fderiv ℝ (q s) z - fderiv ℝ (W1 s) z) =
          (2 * (q s z - W1 s z)) • (fderiv ℝ (q s) z - fderiv ℝ (W1 s) z) := by
        congr 1; simp [two_mul]
      change HasFDerivAt (fun w => (q s w - W1 s w) ^ 2)
        ((2 • (q s z - W1 s z) ^ (2 - 1)) • (fderiv ℝ (q s) z - fderiv ℝ (W1 s) z)) z at h1
      rwa [h2] at h1
    rw [hfd_eq, hsq_d.deriv, hsp_d.fderiv]
    have h_ev : ((2 * (q s z - W1 s z)) • (fderiv ℝ (q s) z - fderiv ℝ (W1 s) z)) (u s z) =
        2 * (q s z - W1 s z) * (fderiv ℝ (q s) z (u s z) - fderiv ℝ (W1 s) z (u s z)) := rfl
    rw [h_ev]
    have h1 := hq_eqn s hs z
    have h2 := hW_eqn s hs z
    have hlin : fderiv ℝ (W1 s) z ((u s z - a₁ • uW s z - velOf (v s) z) + Kd ϱ (γ / 4) (v s) z) =
        fderiv ℝ (W1 s) z (u s z) -
        fderiv ℝ (W1 s) z (a₁ • uW s z + (velOf (v s) z - Kd ϱ (γ / 4) (v s) z)) := by
      rw [← map_sub]; congr 1; abel
    rw [hlin]
    linear_combination 2 * (q s z - W1 s z) * h1 - 2 * (q s z - W1 s z) * h2
  -- Divergence-free IBP kills the first term
  have hdiv_s : ∀ z, (fderiv ℝ (u s) z (1, 0)).1 + (fderiv ℝ (u s) z (0, 1)).2 = 0 :=
    (hu_vel s hs_cc).div_free (hu_sm_s.of_le (by simp))
  have hsq_per : Periodic2 (fun w => (q s w - W1 s w) ^ 2) := fun a b =>
    ⟨by dsimp only; rw [(hq_per s hs_cc a b).1, (hW_per s hs_cc a b).1],
     by dsimp only; rw [(hq_per s hs_cc a b).2, (hW_per s hs_cc a b).2]⟩
  have hibp0 : ∫ z in cell, fderiv ℝ (fun w => (q s w - W1 s w) ^ 2) z (u s z) = 0 :=
    integral_cell_grad_dot_div_free_eq_zero (((hq_sm_s.of_le (by simp)).sub hW_c1_s).pow 2)
      hsq_per hu_sm_s (hu_per s hs_cc) hdiv_s
  -- Localize `Kd ϱ (γ/4) (v s)` to `v_loc := χ * β * v`
  have hβ_sm : ContDiff ℝ ∞ (vertCutoff ϱ y h) :=
    (vertCutoff_contDiff_and_fderiv ϱ (by linarith) hh_pos (by linarith)).1
  let v_loc : ℝ × ℝ → ℝ := fun w => cellCutoff ϱ w * (vertCutoff ϱ y h w * v s w)
  have hvloc_c1 : ContDiff ℝ 1 v_loc :=
    ((cellCutoff_contDiff ϱ).mul (hβ_sm.mul hv_sm_s)).of_le (by simp)
  have hvloc_supp : HasCompactSupport v_loc := (cellCutoff_hasCompactSupport ϱ).mul_right
  obtain ⟨hKd_int, hKd_L2⟩ := hC2_bd (γ / 4) hd_pos v_loc hvloc_c1 hvloc_supp
  have hKd_eq_grad : ∀ z ∈ cell,
      fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) (v s) z) = fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z) := by
    intro z hz
    by_cases h4 : |z.2| < 4 * γ
    · have hloc : W1 s =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds z (by linarith : 0 < 4 * γ - |z.2|)] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw2 : |w.2 - z.2| < 4 * γ - |z.2| := (le_max_right _ _).trans_lt hw
        have hle : |w.2| ≤ 4 * γ := by
          have := abs_sub_abs_le_abs_sub w.2 z.2; linarith
        exact hW_plat s hs_cc w hle
      rw [hloc.fderiv_eq, fderiv_const_apply]; simp
    · push Not at h4
      congr 1
      refine Kd_eq_of_eq_on_box ϱ hd_pos fun w hw1 hw2 => ?_
      have h1 : |w.1| ≤ π + 1 := by
        have := abs_sub_abs_le_abs_sub w.1 z.1
        have hz1 : |z.1| ≤ π := abs_le.2 hz.1; linarith
      have h2 : |w.2| ≤ π + 1 := by
        have := abs_sub_abs_le_abs_sub w.2 z.2
        have hz2 : |z.2| ≤ π := abs_le.2 hz.2; linarith
      have hχ1 : cellCutoff ϱ w = 1 := cellCutoff_one ϱ h1 h2
      have hwrap : y + h ≤ |wrap w.2| := by
        have hw_abs : 4 * γ - γ / 2 ≤ |w.2| := by
          have := abs_sub_abs_le_abs_sub z.2 w.2
          rw [abs_sub_comm] at this; linarith
        have hw_ub : |w.2| ≤ π + γ / 2 := by
          have := abs_sub_abs_le_abs_sub w.2 z.2
          have hz2 : |z.2| ≤ π := abs_le.2 hz.2; linarith
        by_cases hpi_le : |w.2| ≤ π
        · rw [PeriodizeAux.abs_wrap_eq_of_abs_le_pi hpi_le]; linarith
        · push Not at hpi_le
          rcases le_or_gt 0 w.2 with hw_nn | hw_neg
          · rw [abs_of_nonneg hw_nn] at hpi_le hw_ub
            have hwr : wrap w.2 = w.2 - 2 * π * (1 : ℤ) :=
              wrap_eq_sub_of_abs_sub_lt_pi (by push_cast; rw [abs_lt]; constructor <;> linarith [pi_gt_three])
            rw [hwr]; push_cast
            rw [abs_of_nonpos (by linarith [pi_gt_three])]; linarith [pi_gt_three]
          · rw [abs_of_neg hw_neg] at hpi_le hw_ub
            have hwr : wrap w.2 = w.2 - 2 * π * (-1 : ℤ) :=
              wrap_eq_sub_of_abs_sub_lt_pi (by push_cast; rw [abs_lt]; constructor <;> linarith [pi_gt_three])
            rw [hwr]; push_cast
            rw [abs_of_nonneg (by linarith [pi_gt_three])]; linarith [pi_gt_three]
      have hβ1 : vertCutoff ϱ y h w = 1 := vertCutoff_one ϱ hh_pos hwrap
      simp [v_loc, hχ1, hβ1]
  have hvloc_L2 : ∫ w, v_loc w ^ 2 ≤ 9 * ε * ms := by
    have h1 : ∫ w, v_loc w ^ 2 = ∫ w, |cellCutoff ϱ w * (vertCutoff ϱ y h w * v s w)| ^ (2 : ℝ) := by
      congr 1; funext w; rw [rpow_two, sq_abs]
    rw [h1]
    have hper_bv : Periodic2 (fun w => vertCutoff ϱ y h w * v s w) := fun a b =>
      ⟨by show vertCutoff ϱ y h (a + 2 * π, b) * v s (a + 2 * π, b) = _;
          rw [(vertCutoff_periodic ϱ y h a b).1, (hv_per s hs_cc a b).1],
       by show vertCutoff ϱ y h (a, b + 2 * π) * v s (a, b + 2 * π) = _;
          rw [(vertCutoff_periodic ϱ y h a b).2, (hv_per s hs_cc a b).2]⟩
    have h2 := integral_rpow_cellCutoff_mul_le ϱ (hβ_sm.continuous.mul hv_sm_s.continuous)
      hper_bv (by norm_num : (1 : ℝ) ≤ 2)
    refine h2.trans ?_
    have hpt2 : ∀ w ∈ cell, |vertCutoff ϱ y h w * v s w| ^ (2 : ℝ) ≤ ε * (v s w * vertCutoff ϱ y h w) := by
      intro w _
      rw [rpow_two, sq_abs]
      have hv := hv_rng s hs_cc w; have hβ := vertCutoff_range ϱ y h w
      have hprod_le : vertCutoff ϱ y h w * v s w ≤ ε := by nlinarith
      nlinarith [mul_nonneg hβ.1 hv.1]
    have hmono := setIntegral_mono_on
      (((hβ_sm.continuous.mul hv_sm_s.continuous).abs.rpow_const fun _ => Or.inr (by norm_num)).continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
      ((continuous_const.mul (hv_sm_s.continuous.mul hβ_sm.continuous)).continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
      measurableSet_cell hpt2
    simp only [Pi.mul_apply] at hmono ⊢
    rw [integral_const_mul] at hmono
    nlinarith
  let w_diff : ℝ × ℝ → ℝ × ℝ := fun z => u s z - a₁ • uW s z - velOf (v s) z
  have hw_c : Continuous w_diff :=
    (hu_sm_s.continuous.sub ((hW_vel s hs_cc).1.const_smul a₁)).sub
      ((velOf_spec hv_sm_s (hv_per s hs_cc)).1)
  have hKd_cell_int : IntegrableOn (fun z => ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2) cell := hKd_int.integrableOn
  have hint_E' : IntegrableOn (fun z => fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
      (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0))) cell := by
    have hfd := hF_c1.continuousOn_fderivWithin
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) le_rfl
    exact ((hfd.mono (prod_mono Subset.rfl (subset_univ _))).clm_apply continuousOn_const).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨hs_cc, hz⟩) |>.integrableOn_compact isCompact_cell
  have hint_ibp : IntegrableOn (fun z => fderiv ℝ (fun w => (q s w - W1 s w) ^ 2) z (u s z)) cell :=
    ((((hq_sm_s.of_le (by simp)).sub hW_c1_s |>.pow 2).continuous_fderiv
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).clm_apply hu_sm_s.continuous).continuousOn.integrableOn_compact isCompact_cell
  have hcon : EqOn (fun z => fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
        (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)))
      (fun z => -(fderiv ℝ (fun w => (q s w - W1 s w) ^ 2) z (u s z)) +
        (-(2 * (q s z - W1 s z) *
          (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z))))) cell := by
    intro z hz
    simp only [w_diff]
    rw [hpt z, map_add, hKd_eq_grad z hz]; ring
  have hint_rem : IntegrableOn (fun z => -(2 * (q s z - W1 s z) *
      (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z)))) cell := by
    refine (hint_E'.add hint_ibp).congr_fun (fun z hz => ?_) measurableSet_cell
    have hc := hcon hz; simp only [Pi.add_apply] at hc ⊢; linarith
  have hint_ibp_neg : IntegrableOn (fun z => -(fderiv ℝ (fun w => (q s w - W1 s w) ^ 2) z (u s z))) cell :=
    hint_ibp.neg
  have hE'_eq : ∫ z in cell, fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
        (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) =
      ∫ z in cell, (-(2 * (q s z - W1 s z) *
        (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z)))) := by
    rw [setIntegral_congr_fun measurableSet_cell hcon, integral_add hint_ibp_neg hint_rem,
      integral_neg, hibp0, neg_zero, zero_add]
  rw [hE'_eq]
  have hterm_pt : ∀ z ∈ cell,
      -(2 * (q s z - W1 s z) *
        (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z))) ≤
      2 * Q₁ ^ 100 * (|q s z - W1 s z| * ‖w_diff z‖) +
      Q₁ ^ 100 * ((q s z - W1 s z) ^ 2 + ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2) := by
    intro z _
    have h1 : |fderiv ℝ (W1 s) z (w_diff z)| ≤ Q₁ ^ 100 * ‖w_diff z‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hW_grad s hs_cc z) (norm_nonneg _))
    have h2 : |fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z)| ≤ Q₁ ^ 100 * ‖Kd ϱ (γ / 4) v_loc z‖ := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hW_grad s hs_cc z) (norm_nonneg _))
    have h3 : -(2 * (q s z - W1 s z) *
        (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z))) ≤
        2 * |q s z - W1 s z| * (|fderiv ℝ (W1 s) z (w_diff z)| + |fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z)|) := by
      have habs := le_abs_self (-(2 * (q s z - W1 s z) *
        (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z))))
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg zero_le_two] at habs
      exact habs.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    have hyoung : 2 * |q s z - W1 s z| * ‖Kd ϱ (γ / 4) v_loc z‖ ≤
        (q s z - W1 s z) ^ 2 + ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2 := by
      rw [← sq_abs (q s z - W1 s z)]
      nlinarith [sq_nonneg (|q s z - W1 s z| - ‖Kd ϱ (γ / 4) v_loc z‖)]
    have hQ100 : (0 : ℝ) ≤ Q₁ ^ 100 := by positivity
    nlinarith [abs_nonneg (q s z - W1 s z)]
  have hint_R1 : IntegrableOn (fun z => 2 * Q₁ ^ 100 * (|q s z - W1 s z| * ‖w_diff z‖)) cell :=
    (continuous_const.mul ((hq_sm_s.continuous.sub hW_c1_s.continuous).abs.mul hw_c.norm)).continuousOn.integrableOn_compact isCompact_cell
  have hint_sq : IntegrableOn (fun z => (q s z - W1 s z) ^ 2) cell :=
    ((hq_sm_s.continuous.sub hW_c1_s.continuous).pow 2).continuousOn.integrableOn_compact isCompact_cell
  have hint_R2 : IntegrableOn (fun z => Q₁ ^ 100 * ((q s z - W1 s z) ^ 2 + ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2)) cell :=
    (hint_sq.add hKd_cell_int).const_mul _
  have hmono_E : ∫ z in cell, (-(2 * (q s z - W1 s z) *
        (fderiv ℝ (W1 s) z (w_diff z) + fderiv ℝ (W1 s) z (Kd ϱ (γ / 4) v_loc z)))) ≤
      (∫ z in cell, 2 * Q₁ ^ 100 * (|q s z - W1 s z| * ‖w_diff z‖)) +
      (∫ z in cell, Q₁ ^ 100 * ((q s z - W1 s z) ^ 2 + ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2)) := by
    rw [← integral_add hint_R1 hint_R2]
    exact setIntegral_mono_on hint_rem (hint_R1.add hint_R2) measurableSet_cell hterm_pt
  rw [integral_const_mul, integral_const_mul, integral_add hint_sq hKd_cell_int] at hmono_E
  have hcs := cauchy_schwarz_mul_setIntegral (S := cell) measurableSet_cell
    (((hq_sm_s.continuous.sub hW_c1_s.continuous).abs.pow 2).continuousOn.integrableOn_compact isCompact_cell)
    ((hw_c.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell)
    (((hq_sm_s.continuous.sub hW_c1_s.continuous).abs.mul hw_c.norm).continuousOn.integrableOn_compact isCompact_cell)
  have hcs_bd : ∫ z in cell, |q s z - W1 s z| * ‖w_diff z‖ ≤ 2 * a₁ * Es := by
    have hsq1 : ∫ z in cell, |q s z - W1 s z| ^ 2 = Es := by
      congr 1; funext z; exact sq_abs _
    have hcs' : ∫ z in cell, |q s z - W1 s z| * ‖w_diff z‖ ≤
        √(∫ z in cell, |q s z - W1 s z| ^ 2) * √(∫ z in cell, ‖w_diff z‖ ^ 2) := hcs
    rw [hsq1] at hcs'
    have hsqrt : √(∫ z in cell, ‖w_diff z‖ ^ 2) ≤ 2 * a₁ * √Es := by
      calc √(∫ z in cell, ‖w_diff z‖ ^ 2) ≤ √(2 * a₁ ^ 2 * Es) := Real.sqrt_le_sqrt hw_L2
        _ = √(2 * a₁ ^ 2) * √Es := Real.sqrt_mul (by positivity) _
        _ ≤ (2 * a₁) * √Es := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc ∫ z in cell, |q s z - W1 s z| * ‖w_diff z‖
        ≤ √Es * √(∫ z in cell, ‖w_diff z‖ ^ 2) := hcs'
      _ ≤ √Es * (2 * a₁ * √Es) := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = 2 * a₁ * (√Es * √Es) := by ring
      _ = 2 * a₁ * Es := by rw [Real.mul_self_sqrt hEs_nn]
  have hKd_bd : ∫ z in cell, ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2 ≤ 9 * C2 * ε * ms := by
    have h1 : ∫ z in cell, ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2 ≤ ∫ z, ‖Kd ϱ (γ / 4) v_loc z‖ ^ 2 :=
      setIntegral_le_integral hKd_int (Eventually.of_forall fun _ => sq_nonneg _)
    have h2 : C2 * ∫ z, v_loc z ^ 2 ≤ C2 * (9 * ε * ms) :=
      mul_le_mul_of_nonneg_left hvloc_L2 (by linarith)
    linarith
  have hQ100 : (0 : ℝ) ≤ Q₁ ^ 100 := by positivity
  have hm_s_nn : 0 ≤ ε * ms := mul_nonneg hε_pos.le hms_nn
  have h1 := mul_le_mul_of_nonneg_left hcs_bd (by positivity : (0 : ℝ) ≤ 2 * Q₁ ^ 100)
  have h2 := mul_le_mul_of_nonneg_left hKd_bd hQ100
  have hstep1 : 2 * Q₁ ^ 100 * (2 * a₁ * Es) + Q₁ ^ 100 * (Es + 9 * C2 * ε * ms) ≤
      (4 * a₁ + 9 * C2 + 2) * Q₁ ^ 100 * (Es + ε * ms) := by
    nlinarith [mul_nonneg hQ100 hEs_nn, mul_nonneg hQ100 hm_s_nn]
  linarith

set_option maxHeartbeats 400000 in
private lemma first_compare_m_deriv_ptwise (ϱ : GevreyBump) {γ a₁ calM ε Cp y₀ h g_s f_s : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 8) (ha1_nn : 0 ≤ a₁) (hcalM : 16 ≤ calM)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hCp_ge1 : 1 ≤ Cp)
    (hCp_bd : ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (Cp * p) ^ p * ∫ z, |f z| ^ p)
    (hh_pos : 0 < h) (hy0_lo : γ / 2 ≤ y₀) (hy1_hi : y₀ + h + h ≤ 29 * γ / 16)
    (hpre1 : ε * ((2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ / h) * a₁) ≤ 1)
    (hpre2 : (2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹ / h) * (720 * Cp * (calM ^ 2) * ε) ≤ 1)
    {v : ℝ × ℝ → ℝ} {u uW : ℝ × ℝ → ℝ × ℝ} {Es : ℝ}
    (hEs_nn : 0 ≤ Es)
    (hv_sm : ContDiff ℝ ∞ v) (hv_per : Periodic2 v) (hv_rng : ∀ z, 0 ≤ v z ∧ v z ≤ ε)
    (hu_sm : ContDiff ℝ ∞ u) (huW_c : Continuous uW)
    (hf_bd : ∀ z, |z.2| ≤ 3 * γ → |(a₁ • uW z + (velOf v z - Kd ϱ (γ / 4) v z)).2| ≤ f_s)
    (hw_L2 : ∫ z in cell, ‖u z - a₁ • uW z - velOf v z‖ ^ 2 ≤ 2 * a₁ ^ 2 * Es) :
    let C_σ : ℝ := 2 * (∫ s in (-1 : ℝ)..1, ϱ.toFun s)⁻¹
    ε * ((∫ z in cell, v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - (y₀ + h)) / h) - 1) / h) * g_s)) +
        (∫ z in cell, v z * fderiv ℝ (vertCutoff ϱ (y₀ + h) h) z (u z))) ≤
      2 * (Es + ε * ∫ z in cell, v z * vertCutoff ϱ y₀ h z) + exp (-calM) +
        (40 * ε * (C_σ / h)) * |g_s - f_s| := by
  intro C_σ
  have hI_pos : 0 < ∫ s in (-1 : ℝ)..1, ϱ.toFun s := gevrBump_integral_pos ϱ
  have hCσ_pos : 0 < C_σ := by simp only [C_σ]; positivity
  have hd_pos : 0 < γ / 4 := by positivity
  set y₁ : ℝ := y₀ + h
  set ms : ℝ := ∫ z in cell, v z * vertCutoff ϱ y₀ h z
  have hms_nn : 0 ≤ ms := setIntegral_nonneg measurableSet_cell fun z _ =>
    mul_nonneg (hv_rng z).1 (vertCutoff_range ϱ y₀ h z).1
  have hvol_cell : volume.real cell = (2 * π) ^ 2 := by
    rw [cell, Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
    ring
  have h4pi2_le : (2 * π) ^ 2 ≤ 40 := by have hpi := pi_lt_d2; nlinarith [pi_pos]
  have ⟨hβ1_sm, hβ1_fd⟩ := vertCutoff_contDiff_and_fderiv ϱ (by linarith : 0 < y₁) hh_pos (by linarith)
  have hβ0_sm : ContDiff ℝ ∞ (vertCutoff ϱ y₀ h) :=
    (vertCutoff_contDiff_and_fderiv ϱ (by linarith) hh_pos (by linarith)).1
  let w_sharp : ℝ × ℝ → ℝ × ℝ := fun z => a₁ • uW z + (velOf v z - Kd ϱ (γ / 4) v z)
  let w_diff : ℝ × ℝ → ℝ × ℝ := fun z => u z - a₁ • uW z - velOf v z
  let v_cut : ℝ × ℝ → ℝ := fun w => cellCutoff ϱ w * v w
  have hvcut_c1 : ContDiff ℝ 1 v_cut := ((cellCutoff_contDiff ϱ).mul hv_sm).of_le (by simp)
  have hvcut_supp : HasCompactSupport v_cut := (cellCutoff_hasCompactSupport ϱ).mul_right
  have hw_c : Continuous w_diff :=
    (hu_sm.continuous.sub (huW_c.const_smul a₁)).sub ((velOf_spec hv_sm hv_per).1)
  have hKd_cell_eq : ∀ z ∈ cell, Kd ϱ (γ / 4) v z = Kd ϱ (γ / 4) v_cut z := by
    intro z hz
    refine Kd_eq_of_eq_on_box ϱ hd_pos fun w hw1 hw2 => ?_
    have h1 : |w.1| ≤ π + 1 := by
      have := abs_sub_abs_le_abs_sub w.1 z.1
      have hz1 : |z.1| ≤ π := abs_le.2 hz.1; linarith
    have h2 : |w.2| ≤ π + 1 := by
      have := abs_sub_abs_le_abs_sub w.2 z.2
      have hz2 : |z.2| ≤ π := abs_le.2 hz.2; linarith
    simp [v_cut, cellCutoff_one ϱ h1 h2]
  let grad_mag : ℝ × ℝ → ℝ := fun z => C_σ * ϱ.toFun (2 * ((|z.2| - y₁) / h) - 1) / h
  have hgm_nn : ∀ z, 0 ≤ grad_mag z := fun z =>
    div_nonneg (mul_nonneg hCσ_pos.le (ϱ.range _).1) hh_pos.le
  have hgm_le : ∀ z, grad_mag z ≤ C_σ / h := fun z => by
    refine div_le_div_of_nonneg_right ?_ hh_pos.le
    have := (ϱ.range (2 * ((|z.2| - y₁) / h) - 1)).2; nlinarith
  have hgm_supp : ∀ z ∈ cell, grad_mag z ≠ 0 → vertCutoff ϱ y₀ h z = 1 := by
    intro z hz hne
    obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
    have hlt : |2 * ((|z.2| - y₁) / h) - 1| < rsupp := by
      by_contra hge; push Not at hge; exact hne (by simp [grad_mag, hsupp _ hge])
    have hpos_arg : 0 ≤ (|z.2| - y₁) / h := by have := (abs_lt.1 hlt).1; linarith
    have hge_y : y₁ ≤ |z.2| := by
      have := (div_nonneg_iff.1 hpos_arg).resolve_right (fun hc => by linarith [hc.2])
      linarith [this.1]
    refine vertCutoff_one ϱ hh_pos ?_
    rw [PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hz.2)]
    exact hge_y
  -- Pointwise inequality on `cell`
  have hpt_m : ∀ z ∈ cell,
      v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y₁) / h) - 1) / h) * g_s) +
      v z * fderiv ℝ (vertCutoff ϱ y₁ h) z (u z) ≤
      (ε * (C_σ / h)) * |g_s - f_s| +
      (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖ +
      (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖ := by
    intro z hz
    rw [PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hz.2),
      show u z = w_sharp z + w_diff z + Kd ϱ (γ / 4) v z by simp [w_sharp, w_diff]; abel,
      map_add, map_add, hKd_cell_eq z hz]
    have hfd_w : ∀ v0 : ℝ × ℝ, fderiv ℝ (vertCutoff ϱ y₁ h) z v0 =
        (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * grad_mag z * v0.2 :=
      fun v0 => hβ1_fd z hz v0
    have hsgn : |if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0| ≤ 1 := by
      split_ifs <;> norm_num
    have hdrift_le : grad_mag z * (-f_s +
        (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * (w_sharp z).2) ≤ 0 := by
      by_cases hgm0 : grad_mag z = 0
      · rw [hgm0, zero_mul]
      · obtain ⟨rsupp, hrsupp, hsupp⟩ := ϱ.support
        have hlt : |2 * ((|z.2| - y₁) / h) - 1| < rsupp := by
          by_contra hge; push Not at hge; exact hgm0 (by simp [grad_mag, hsupp _ hge])
        have hle1 : (|z.2| - y₁) / h ≤ 1 := by have := (abs_lt.1 hlt).2; linarith
        have hz_strip : |z.2| ≤ 3 * γ := by
          have : |z.2| ≤ y₁ + h := by have := (div_le_one hh_pos).1 hle1; linarith
          linarith
        have hws : |(w_sharp z).2| ≤ f_s := hf_bd z hz_strip
        have hprod : (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * (w_sharp z).2 ≤ f_s := by
          have h1 := le_abs_self ((if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * (w_sharp z).2)
          rw [abs_mul] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans (by simpa using hws))
        exact mul_nonpos_of_nonneg_of_nonpos (hgm_nn z) (by linarith)
    have hv_nn := (hv_rng z).1
    have hv_le := (hv_rng z).2
    have herr : v z * (-(grad_mag z) * (g_s - f_s)) ≤ (ε * (C_σ / h)) * |g_s - f_s| := by
      have h1 : -(grad_mag z * (g_s - f_s)) ≤ (C_σ / h) * |g_s - f_s| := by
        have := le_abs_self (-(grad_mag z * (g_s - f_s)))
        rw [abs_neg, abs_mul, abs_of_nonneg (hgm_nn z)] at this
        exact this.trans (mul_le_mul_of_nonneg_right (hgm_le z) (abs_nonneg _))
      calc v z * (-(grad_mag z) * (g_s - f_s))
          ≤ v z * ((C_σ / h) * |g_s - f_s|) := mul_le_mul_of_nonneg_left (by linarith) hv_nn
        _ ≤ ε * ((C_σ / h) * |g_s - f_s|) := mul_le_mul_of_nonneg_right hv_le (by positivity)
        _ = (ε * (C_σ / h)) * |g_s - f_s| := by ring
    have hrem_bd : ∀ v0 : ℝ × ℝ,
        v z * fderiv ℝ (vertCutoff ϱ y₁ h) z v0 ≤
          (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖v0‖ := by
      intro v0
      rw [hfd_w v0]
      by_cases hgm0 : grad_mag z = 0
      · rw [hgm0, mul_zero, zero_mul, mul_zero]
        exact mul_nonneg (mul_nonneg (div_nonneg hCσ_pos.le hh_pos.le)
          (mul_nonneg (vertCutoff_range ϱ y₀ h z).1 hv_nn)) (norm_nonneg _)
      · have hβ1 : vertCutoff ϱ y₀ h z = 1 := hgm_supp z hz hgm0
        rw [hβ1, one_mul]
        have h1 := le_abs_self ((if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * grad_mag z * v0.2)
        rw [abs_mul, abs_mul, abs_of_nonneg (hgm_nn z)] at h1
        have hv02 : |v0.2| ≤ ‖v0‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
        have h2 : (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * grad_mag z * v0.2 ≤
            (C_σ / h) * ‖v0‖ := by
          calc _ ≤ |if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0| * grad_mag z * |v0.2| := h1
            _ ≤ 1 * (C_σ / h) * ‖v0‖ :=
                mul_le_mul (mul_le_mul hsgn (hgm_le z) (hgm_nn z) zero_le_one)
                  hv02 (abs_nonneg _) (by positivity)
            _ = (C_σ / h) * ‖v0‖ := by ring
        calc v z * ((if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * grad_mag z * v0.2)
            ≤ v z * ((C_σ / h) * ‖v0‖) := mul_le_mul_of_nonneg_left h2 hv_nn
          _ = (C_σ / h) * v z * ‖v0‖ := by ring
    have hws_eq : v z * (-(grad_mag z) * g_s) + v z * fderiv ℝ (vertCutoff ϱ y₁ h) z (w_sharp z) =
        v z * (grad_mag z * (-f_s + (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * (w_sharp z).2)) +
        v z * (-(grad_mag z) * (g_s - f_s)) := by
      rw [hfd_w (w_sharp z)]; ring
    have hdrift_term : v z * (grad_mag z * (-f_s +
        (if 0 < z.2 then (1 : ℝ) else if z.2 < 0 then -1 else 0) * (w_sharp z).2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hv_nn hdrift_le
    have hb1 := hrem_bd (w_diff z)
    have hb2 := hrem_bd (Kd ϱ (γ / 4) v_cut z)
    linarith
  -- `L^p` bound for `Kd v_cut` with `p = calM²`
  set p : ℝ := calM ^ 2
  have hp_ge2 : (2 : ℝ) ≤ p := by simp only [p]; nlinarith
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  obtain ⟨hKp_int, hKp_bd⟩ := hCp_bd (γ / 4) hd_pos p hp_ge2 v_cut hvcut_c1 hvcut_supp
  have hKp_mem : MemLp (fun z => ‖Kd ϱ (γ / 4) v_cut z‖) (ENNReal.ofReal p) (volume.restrict cell) := by
    have h1 : Integrable (fun z => ‖Kd ϱ (γ / 4) v_cut z‖ ^ p) (volume.restrict cell) :=
      hKp_int.integrableOn
    have hae : AEStronglyMeasurable (fun z => ‖Kd ϱ (γ / 4) v_cut z‖) (volume.restrict cell) := by
      have hinv : (fun z => ‖Kd ϱ (γ / 4) v_cut z‖) =
          fun z => (‖Kd ϱ (γ / 4) v_cut z‖ ^ p) ^ p⁻¹ := by
        funext z; rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', rpow_one]
      rw [hinv]
      exact (continuous_id.rpow_const fun _ => Or.inr (inv_nonneg.2 hp_pos.le)).comp_aestronglyMeasurable
        h1.aestronglyMeasurable
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top hae).2 ?_
    simp only [ENNReal.toReal_ofReal hp_pos.le]
    have hlt : ∫⁻ z in cell, ENNReal.ofReal (‖Kd ϱ (γ / 4) v_cut z‖ ^ p) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)).1
        h1.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hlt
    congr 1; funext z
    rw [Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hKd_norm_int : IntegrableOn (fun z => (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖) cell := by
    have : IsFiniteMeasure (volume.restrict cell) := ⟨by simp [isCompact_cell.measure_lt_top]⟩
    have hK1 : IntegrableOn (fun z => ‖Kd ϱ (γ / 4) v_cut z‖) cell :=
      memLp_one_iff_integrable.1 (hKp_mem.mono_exponent (ENNReal.one_le_ofReal.2 hp_gt1.le))
    have hbdd : Continuous (fun z => (C_σ / h) * (vertCutoff ϱ y₀ h z * v z)) :=
      continuous_const.mul (hβ0_sm.continuous.mul hv_sm.continuous)
    obtain ⟨M_c, hMc⟩ := isCompact_cell.exists_bound_of_continuousOn hbdd.continuousOn
    refine (hK1.const_mul (max M_c 0)).mono'
      (hbdd.aestronglyMeasurable.mul hK1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_cell] with z hz
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((hMc z hz).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_L1 : IntegrableOn (fun z => v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y₁) / h) - 1) / h) * g_s)) cell := by
    have heq : EqOn (fun z => v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y₁) / h) - 1) / h) * g_s))
        (fun z => v z * (-(C_σ * ϱ.toFun (2 * ((|z.2| - y₁) / h) - 1) / h) * g_s)) cell :=
      fun z hz => by simp [PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hz.2)]
    refine IntegrableOn.congr_fun ?_ heq.symm measurableSet_cell
    exact (hv_sm.continuous.mul (((continuous_const.mul (ϱ.smooth.continuous.comp
      ((continuous_const.mul (((continuous_snd.abs).sub continuous_const).div_const h)).sub continuous_const))).div_const h).neg.mul
      continuous_const)).continuousOn.integrableOn_compact isCompact_cell
  have hint_L2 : IntegrableOn (fun z => v z * fderiv ℝ (vertCutoff ϱ y₁ h) z (u z)) cell :=
    (hv_sm.continuous.mul ((hβ1_sm.continuous_fderiv (by simp)).clm_apply hu_sm.continuous)).continuousOn.integrableOn_compact isCompact_cell
  have hint_R1 : IntegrableOn (fun _ : ℝ × ℝ => (ε * (C_σ / h)) * |g_s - f_s|) cell :=
    continuousOn_const.integrableOn_compact isCompact_cell
  have hint_R2 : IntegrableOn (fun z => (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖) cell :=
    ((continuous_const.mul (hβ0_sm.continuous.mul hv_sm.continuous)).mul hw_c.norm).continuousOn.integrableOn_compact isCompact_cell
  have hmono_m :
      (∫ z in cell, v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y₁) / h) - 1) / h) * g_s)) +
      (∫ z in cell, v z * fderiv ℝ (vertCutoff ϱ y₁ h) z (u z)) ≤
      (40 * ε * (C_σ / h)) * |g_s - f_s| +
      (C_σ / h) * (∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖) +
      (C_σ / h) * (∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖) := by
    rw [← integral_add hint_L1 hint_L2]
    have hint_R12 : IntegrableOn (fun z => (ε * (C_σ / h)) * |g_s - f_s| +
        (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖) cell := hint_R1.add hint_R2
    have hm1 : ∫ z in cell, (v z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y₁) / h) - 1) / h) * g_s) +
          v z * fderiv ℝ (vertCutoff ϱ y₁ h) z (u z)) ≤
        ∫ z in cell, (((ε * (C_σ / h)) * |g_s - f_s| +
          (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖) +
          (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖) :=
      setIntegral_mono_on (hint_L1.add hint_L2) (hint_R12.add hKd_norm_int) measurableSet_cell hpt_m
    rw [integral_add hint_R12 hKd_norm_int, integral_add hint_R1 hint_R2,
      setIntegral_const, smul_eq_mul, hvol_cell] at hm1
    have heq2 : ∫ z in cell, (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖ =
        (C_σ / h) * ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖ := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    have heq3 : ∫ z in cell, (C_σ / h) * (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖ =
        (C_σ / h) * ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖ := by
      rw [← integral_const_mul]; congr 1; funext z; ring
    rw [heq2, heq3] at hm1
    have h40 : (2 * π) ^ 2 * (ε * (C_σ / h) * |g_s - f_s|) ≤
        40 * ε * (C_σ / h) * |g_s - f_s| := by
      calc (2 * π) ^ 2 * (ε * (C_σ / h) * |g_s - f_s|)
          ≤ 40 * (ε * (C_σ / h) * |g_s - f_s|) :=
            mul_le_mul_of_nonneg_right h4pi2_le (by positivity)
        _ = 40 * ε * (C_σ / h) * |g_s - f_s| := by ring
    linarith
  -- Term 2 via Cauchy–Schwarz
  have hterm2_bd : ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖ ≤ a₁ * (Es + ε * ms) := by
    have hcs := cauchy_schwarz_mul_setIntegral (S := cell)
      (f := fun z => vertCutoff ϱ y₀ h z * v z) (g := fun z => ‖w_diff z‖) measurableSet_cell
      (((hβ0_sm.continuous.mul hv_sm.continuous).pow 2).continuousOn.integrableOn_compact isCompact_cell)
      ((hw_c.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell)
      (((hβ0_sm.continuous.mul hv_sm.continuous).mul hw_c.norm).continuousOn.integrableOn_compact isCompact_cell)
    have hbv2 : ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ 2 ≤ ε * ms := by
      have h1 := setIntegral_mono_on
        (((hβ0_sm.continuous.mul hv_sm.continuous).pow 2).continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
        ((continuous_const.mul (hv_sm.continuous.mul hβ0_sm.continuous)).continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
        measurableSet_cell fun z _ => by
          show (vertCutoff ϱ y₀ h z * v z) ^ 2 ≤ ε * (v z * vertCutoff ϱ y₀ h z)
          have hv := hv_rng z; have hβ := vertCutoff_range ϱ y₀ h z
          have hprod : vertCutoff ϱ y₀ h z * v z ≤ ε := by nlinarith
          nlinarith [mul_nonneg hβ.1 hv.1]
      simp only [Pi.mul_apply] at h1
      rwa [integral_const_mul] at h1
    have hsq1 : √(∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ 2) ≤ √(ε * ms) := Real.sqrt_le_sqrt hbv2
    have hsq2 : √(∫ z in cell, ‖w_diff z‖ ^ 2) ≤ 2 * a₁ * √Es := by
      calc √(∫ z in cell, ‖w_diff z‖ ^ 2) ≤ √(2 * a₁ ^ 2 * Es) := Real.sqrt_le_sqrt hw_L2
        _ = √(2 * a₁ ^ 2) * √Es := Real.sqrt_mul (by positivity) _
        _ ≤ (2 * a₁) * √Es := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hprod := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hyoung : 2 * √(ε * ms) * √Es ≤ Es + ε * ms := by
      have h1 : 0 ≤ (√(ε * ms) - √Es) ^ 2 := sq_nonneg _
      have h2 := Real.sq_sqrt (mul_nonneg hε_pos.le hms_nn)
      have h3 := Real.sq_sqrt hEs_nn
      nlinarith
    calc ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖w_diff z‖
        ≤ √(ε * ms) * (2 * a₁ * √Es) := hcs.trans hprod
      _ = a₁ * (2 * √(ε * ms) * √Es) := by ring
      _ ≤ a₁ * (Es + ε * ms) := mul_le_mul_of_nonneg_left hyoung ha1_nn
  -- Term 3 via Hölder
  have hterm3_bd : ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖ ≤
      720 * Cp * p * ε * (ms + exp (-calM)) := by
    set q' : ℝ := p / (p - 1)
    have hq'_gt1 : 1 < q' := by rw [one_lt_div (by linarith)]; linarith
    have hq'_pos : 0 < q' := by linarith
    have hconj : p.HolderConjugate q' := by
      refine Real.holderConjugate_iff.2 ⟨hp_gt1, ?_⟩
      have hp0 : p ≠ 0 := hp_pos.ne'
      have hp1 : p - 1 ≠ 0 := by linarith
      simp only [q']; field_simp [hp0, hp1]; ring
    have hbv_mem : MemLp (fun z => vertCutoff ϱ y₀ h z * v z) (ENNReal.ofReal q') (volume.restrict cell) := by
      have hc : Continuous (fun z => vertCutoff ϱ y₀ h z * v z) := hβ0_sm.continuous.mul hv_sm.continuous
      have h1 : Integrable (fun z => (vertCutoff ϱ y₀ h z * v z) ^ q') (volume.restrict cell) :=
        (hc.rpow_const fun _ => Or.inr hq'_pos.le).continuousOn.integrableOn_compact isCompact_cell
      refine (memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hq'_pos).ne'
        ENNReal.ofReal_ne_top hc.aestronglyMeasurable).2 ?_
      simp only [ENNReal.toReal_ofReal hq'_pos.le]
      have hlt : ∫⁻ z in cell, ENNReal.ofReal ((vertCutoff ϱ y₀ h z * v z) ^ q') < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => rpow_nonneg
          (mul_nonneg (vertCutoff_range ϱ y₀ h z).1 (hv_rng z).1) _)).1 h1.hasFiniteIntegral
      refine lt_of_eq_of_lt ?_ hlt
      congr 1; funext z
      have hnn : 0 ≤ vertCutoff ϱ y₀ h z * v z := mul_nonneg (vertCutoff_range ϱ y₀ h z).1 (hv_rng z).1
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hq'_pos.le]
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
      (μ := volume.restrict cell)
      (Eventually.of_forall fun z => mul_nonneg (vertCutoff_range ϱ y₀ h z).1 (hv_rng z).1)
      (Eventually.of_forall fun _ => norm_nonneg _) hbv_mem hKp_mem
    have hK_Lp_bd : (∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p) ^ (1 / p) ≤ 360 * Cp * p * ε := by
      have h1 : ∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p ≤ ∫ z, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p :=
        setIntegral_le_integral hKp_int (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)
      have h3 : ∫ z, |v_cut z| ^ p ≤ 360 * ε ^ p := by
        have h3a := integral_rpow_cellCutoff_mul_le ϱ hv_sm.continuous hv_per hp_gt1.le
        have h3b : ∫ z in cell, |v z| ^ p ≤ 40 * ε ^ p := by
          have hmono := setIntegral_mono_on
            ((hv_sm.continuous.abs.rpow_const fun _ => Or.inr hp_pos.le).continuousOn.integrableOn_compact (μ := volume) isCompact_cell)
            (continuousOn_const.integrableOn_compact (μ := volume) isCompact_cell) measurableSet_cell
            fun z _ => by
              rw [abs_of_nonneg (hv_rng z).1]
              exact rpow_le_rpow (hv_rng z).1 (hv_rng z).2 hp_pos.le
          rw [setIntegral_const, smul_eq_mul, hvol_cell] at hmono
          exact hmono.trans (mul_le_mul_of_nonneg_right h4pi2_le (rpow_nonneg hε_pos.le _))
        linarith
      have h4 : ∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p ≤ 360 * (Cp * p * ε) ^ p := by
        calc ∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p
            ≤ (Cp * p) ^ p * (360 * ε ^ p) :=
              (h1.trans hKp_bd).trans (mul_le_mul_of_nonneg_left h3 (rpow_nonneg (by positivity) _))
          _ = 360 * ((Cp * p) ^ p * ε ^ p) := by ring
          _ = 360 * (Cp * p * ε) ^ p := by rw [mul_rpow (by positivity) hε_pos.le]
      calc (∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p) ^ (1 / p)
          ≤ (360 * (Cp * p * ε) ^ p) ^ (1 / p) :=
            rpow_le_rpow (setIntegral_nonneg measurableSet_cell fun _ _ => rpow_nonneg (norm_nonneg _) _)
              h4 (by positivity)
        _ = (360 : ℝ) ^ (1 / p) * ((Cp * p * ε) ^ p) ^ (1 / p) :=
            mul_rpow (by norm_num) (rpow_nonneg (by positivity) _)
        _ = (360 : ℝ) ^ (1 / p) * (Cp * p * ε) := by
            rw [← rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', rpow_one]
        _ ≤ 360 * (Cp * p * ε) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (360 : ℝ) ^ (1 / p) ≤ (360 : ℝ) ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hp_pos]; linarith)
              _ = 360 := rpow_one _
        _ = 360 * Cp * p * ε := by ring
    have hbv_Lq_bd : (∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ q') ^ (1 / q') ≤
        2 * (ms + exp (-calM)) := by
      have h1 : ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ q' ≤ ms := by
        refine setIntegral_mono_on
          (((hβ0_sm.continuous.mul hv_sm.continuous).rpow_const fun _ => Or.inr hq'_pos.le).continuousOn.integrableOn_compact isCompact_cell)
          ((hv_sm.continuous.mul hβ0_sm.continuous).continuousOn.integrableOn_compact isCompact_cell)
          measurableSet_cell fun z _ => ?_
        have hv := hv_rng z; have hβ := vertCutoff_range ϱ y₀ h z
        have hnn : 0 ≤ vertCutoff ϱ y₀ h z * v z := mul_nonneg hβ.1 hv.1
        have hle1 : vertCutoff ϱ y₀ h z * v z ≤ 1 := by nlinarith
        have hpow : (vertCutoff ϱ y₀ h z * v z) ^ q' ≤ vertCutoff ϱ y₀ h z * v z := by
          rcases eq_or_lt_of_le hnn with h0 | hpos
          · rw [← h0, zero_rpow hq'_pos.ne']
          · calc (vertCutoff ϱ y₀ h z * v z) ^ q' ≤ (vertCutoff ϱ y₀ h z * v z) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge hpos hle1 hq'_gt1.le
              _ = vertCutoff ϱ y₀ h z * v z := rpow_one _
        linarith
      have hinvq : 1 / q' = 1 - 1 / p := by
        have := hconj.inv_add_inv_eq_one
        rw [one_div, one_div]; linarith
      calc (∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ q') ^ (1 / q')
          ≤ ms ^ (1 / q') :=
            rpow_le_rpow (setIntegral_nonneg measurableSet_cell fun z _ =>
              rpow_nonneg (mul_nonneg (vertCutoff_range ϱ y₀ h z).1 (hv_rng z).1) _)
              h1 (by positivity)
        _ = ms ^ (1 - 1 / (calM ^ 2)) := by rw [hinvq]
        _ ≤ 2 * ms + 2 * exp (-calM) := rpow_holder_split hms_nn (by linarith)
        _ = 2 * (ms + exp (-calM)) := by ring
    calc ∫ z in cell, (vertCutoff ϱ y₀ h z * v z) * ‖Kd ϱ (γ / 4) v_cut z‖
        ≤ (∫ z in cell, (vertCutoff ϱ y₀ h z * v z) ^ q') ^ (1 / q') *
          (∫ z in cell, ‖Kd ϱ (γ / 4) v_cut z‖ ^ p) ^ (1 / p) := hholder
      _ ≤ (2 * (ms + exp (-calM))) * (360 * Cp * p * ε) :=
          mul_le_mul hbv_Lq_bd hK_Lp_bd
            (rpow_nonneg (setIntegral_nonneg measurableSet_cell fun _ _ => rpow_nonneg (norm_nonneg _) _) _)
            (by linarith [exp_pos (-calM)])
      _ = 720 * Cp * p * ε * (ms + exp (-calM)) := by ring
  -- Combine all 3 terms and multiply by `ε`
  have hcomb := mul_le_mul_of_nonneg_left hmono_m hε_pos.le
  have ht2 := mul_le_mul_of_nonneg_left hterm2_bd (show 0 ≤ ε * (C_σ / h) by positivity)
  have ht3 := mul_le_mul_of_nonneg_left hterm3_bd (show 0 ≤ ε * (C_σ / h) by positivity)
  have hAi_nn : 0 ≤ Es + ε * ms := add_nonneg hEs_nn (mul_nonneg hε_pos.le hms_nn)
  have h2_fin : ε * ((C_σ / h) * (a₁ * (Es + ε * ms))) ≤ Es + ε * ms := by
    have heq : ε * ((C_σ / h) * (a₁ * (Es + ε * ms))) = (ε * ((C_σ / h) * a₁)) * (Es + ε * ms) := by ring
    rw [heq]; nlinarith
  have h3_fin : ε * ((C_σ / h) * (720 * Cp * p * ε * (ms + exp (-calM)))) ≤
      (Es + ε * ms) + exp (-calM) := by
    have heq : ε * ((C_σ / h) * (720 * Cp * p * ε * (ms + exp (-calM)))) =
        ((C_σ / h) * (720 * Cp * p * ε)) * (ε * ms + ε * exp (-calM)) := by ring
    rw [heq]
    have hsum_le : ε * ms + ε * exp (-calM) ≤ (Es + ε * ms) + exp (-calM) := by
      have : ε * exp (-calM) ≤ exp (-calM) := by nlinarith [exp_pos (-calM)]
      linarith
    calc ((C_σ / h) * (720 * Cp * p * ε)) * (ε * ms + ε * exp (-calM))
        ≤ 1 * ((Es + ε * ms) + exp (-calM)) :=
          mul_le_mul hpre2 hsum_le (add_nonneg (mul_nonneg hε_pos.le hms_nn)
            (mul_nonneg hε_pos.le (exp_pos _).le)) zero_le_one
      _ = (Es + ε * ms) + exp (-calM) := one_mul _
  have herr_fin : ε * (40 * ε * (C_σ / h) * |g_s - f_s|) ≤ (40 * ε * (C_σ / h)) * |g_s - f_s| := by
    nlinarith [show 0 ≤ 40 * ε * (C_σ / h) * |g_s - f_s| by positivity]
  linarith

set_option maxHeartbeats 400000 in
/-- **Core Remark 4.4 comparison theorem** (`sqg.tex` l.765–804):
given the exact quantitative constants depending ONLY on `(ϱ, γ, a_max)`, proves
`∫_{cell} (q t z - W1 t z)² ≤ exp (-calM / 8)` for all `t ∈ [0, T]`. -/
theorem first_compare_core (ϱ : GevreyBump) {γ a_max : ℝ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 8) (ha_max : 0 ≤ a_max) :
    ∃ C_fc : ℝ, 1 ≤ C_fc ∧
      ∀ {T a₁ Q₁ calM ε : ℝ} {q v W1 : ℝ → ℝ × ℝ → ℝ} {u uW : ℝ → ℝ × ℝ → ℝ × ℝ},
      0 < T → 0 ≤ a₁ → a₁ ≤ a_max → 1 ≤ Q₁ → 16 ≤ calM → 0 < ε → ε ≤ 1 →
      C_fc * Q₁ ^ 100 ≤ Q₁ ^ 200 →
      C_fc * ((Nat.ceil calM + 1 : ℕ) : ℝ) * (calM ^ 2) * ε ≤ 1 →
      exp 2 * (Q₁ ^ 200 * T) ≤ calM →
      Q₁ ^ 200 * T + log (T + 2) + 5 ≤ calM / 2 →
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => q p.1 p.2) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, Periodic2 (q t)) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ q t z ∧ q t z ≤ 1) →
      (∀ t ∈ Ioo 0 T, ∀ z, deriv (fun s => q s z) t + fderiv ℝ (q t) z (u t z) = 0) →
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => v p.1 p.2) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, Periodic2 (v t)) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ v t z ∧ v t z ≤ ε) →
      (∀ t ∈ Ioo 0 T, ∀ z, deriv (fun s => v s z) t + fderiv ℝ (v t) z (u t z) = 0) →
      (∀ z ∈ cell, γ / 2 ≤ |z.2| → v 0 z = 0) →
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, Periodic2 (u t)) →
      (∀ t ∈ Icc 0 T, IsSQGVelocity (fun z => a₁ * q t z + v t z) (u t)) →
      ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => W1 p.1 p.2) (Icc 0 T ×ˢ univ) →
      (∀ t ∈ Icc 0 T, Periodic2 (W1 t)) →
      q 0 = W1 0 →
      (∀ t ∈ Icc 0 T, IsSQGVelocity (W1 t) (uW t)) →
      (∀ t ∈ Ioo 0 T, ∀ z, deriv (fun s => W1 s z) t +
        fderiv ℝ (W1 t) z (a₁ • uW t z + (velOf (v t) z - Kd ϱ (γ / 4) (v t) z)) = 0) →
      (∀ t ∈ Icc 0 T, ∀ z, ‖fderiv ℝ (W1 t) z‖ ≤ Q₁ ^ 100) →
      (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ W1 t z ∧ W1 t z ≤ 1) →
      (∀ t ∈ Icc 0 T, ∀ z, |z.2| ≤ 4 * γ → W1 t z = 1) →
      (∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 T ∧
        (∀ t ∈ Icc 0 T, ∀ z, |z.2| ≤ 3 * γ →
          |(a₁ • uW t z + (velOf (v t) z - Kd ϱ (γ / 4) (v t) z)).2| ≤ f t) ∧
        ∫ t in (0 : ℝ)..T, f t ≤ γ / 4) →
      ∀ t ∈ Icc 0 T, ∫ z in cell, (q t z - W1 t z) ^ 2 ≤ exp (-calM / 8) := by
  obtain ⟨C2_raw, hC2_raw⟩ := CZ_Kd_L2_bound ϱ
  obtain ⟨Cp_raw, hCp_raw⟩ := CZ_Kd_Lp_bound ϱ
  set C2 : ℝ := max C2_raw 1
  set Cp : ℝ := max |Cp_raw| 1
  have hC2_ge1 : 1 ≤ C2 := le_max_right _ _
  have hCp_ge1 : 1 ≤ Cp := le_max_right _ _
  have hC2_bd : ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C2 * ∫ z, f z ^ 2 := by
    intro d hd f hf hfs
    obtain ⟨hi, hb⟩ := hC2_raw d hd f hf hfs
    exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _))⟩
  have hCp_bd : ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧ ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (Cp * p) ^ p * ∫ z, |f z| ^ p := by
    intro d hd p hp f hf hfs
    obtain ⟨hi, hb⟩ := hCp_raw d hd p hp f hf hfs
    have hp_pos : 0 < p := by linarith
    have hrpow_le : (Cp_raw * p) ^ p ≤ (Cp * p) ^ p := by
      have habs_le : (Cp_raw * p) ^ p ≤ |Cp_raw * p| ^ p := by
        rcases le_or_gt 0 (Cp_raw * p) with hnn | hneg
        · rw [abs_of_nonneg hnn]
        · rw [Real.rpow_def_of_neg hneg, abs_of_neg hneg, Real.rpow_def_of_pos (neg_pos.2 hneg),
            Real.log_neg_eq_log]
          exact mul_le_of_le_one_right (exp_pos _).le (Real.cos_le_one _)
      have habs_Cp : |Cp_raw * p| ≤ Cp * p := by
        rw [abs_mul, abs_of_pos hp_pos]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le
      exact habs_le.trans (rpow_le_rpow (abs_nonneg _) habs_Cp hp_pos.le)
    exact ⟨hi, hb.trans (mul_le_mul_of_nonneg_right hrpow_le
      (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _))⟩
  set I_ϱ : ℝ := ∫ s in (-1 : ℝ)..1, ϱ.toFun s
  have hI_pos : 0 < I_ϱ := gevrBump_integral_pos ϱ
  set C_σ : ℝ := 2 * I_ϱ⁻¹
  have hCσ_pos : 0 < C_σ := by positivity
  set C_fc : ℝ := max (4 * a_max + 9 * C2 + 4) (1600 * C_σ * (a_max + Cp + 1) / γ + 1)
  have hCfc_ge1 : 1 ≤ C_fc := le_trans (by
    linarith [div_nonneg (show 0 ≤ 1600 * C_σ * (a_max + Cp + 1) by positivity) hγ_pos.le]) (le_max_right _ _)
  refine ⟨C_fc, hCfc_ge1, ?_⟩
  intro T a₁ Q₁ calM ε q v W1 u uW hT ha1_nn ha1_le hQ1 hcalM hε_pos hε_le1
    hK_ge hnpε hn_large hKT_small hq_sm hq_per hq_rng hq_eqn hv_sm hv_per hv_rng hv_eqn
    hv_init hu_sm hu_per hu_vel hW_c1 hW_per hW_init hW_vel hW_eqn hW_grad hW_rng
    hW_plat ⟨f_drift, hf_int, hf_bd, hf_le⟩
  have hT_nn : 0 ≤ T := hT.le
  set n : ℕ := Nat.ceil calM
  have hn_ge : calM ≤ (n : ℝ) := Nat.le_ceil calM
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  set h : ℝ := γ / (n + 1 : ℕ)
  have hh_pos : 0 < h := div_pos hγ_pos hn1_pos
  have hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f_drift t := fun t ht =>
    le_trans (abs_nonneg _) (hf_bd t ht (0, 0) (by simp; linarith))
  set C_err : ℝ := 40 * ε * (C_σ / h) + 1
  have hCerr_pos : 0 < C_err := by positivity
  set δ_apx : ℝ := min (γ / 16) (exp (-calM) / C_err)
  have hδ_pos : 0 < δ_apx := lt_min (by positivity) (div_pos (exp_pos _) hCerr_pos)
  obtain ⟨g_drift, hg_c, hg_nn, hg_L1⟩ :=
    exists_continuous_nonneg_L1_approx hT_nn hf_int hf_nn hδ_pos
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g_drift s
  have hG_deriv : ∀ t, HasDerivAt G (g_drift t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable 0 t)
      (hg_c.stronglyMeasurableAtFilter _ _) hg_c.continuousAt
  have hG_c1 : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hG_deriv t).differentiableAt, by
      have : deriv G = g_drift := funext fun t => (hG_deriv t).deriv
      rw [this]; exact hg_c⟩
  have hG_bounds : ∀ t ∈ Icc 0 T, 0 ≤ G t ∧ G t ≤ 5 * γ / 16 := by
    intro t ht
    constructor
    · exact intervalIntegral.integral_nonneg ht.1 fun s _ => hg_nn s
    · have h1 : G t ≤ ∫ s in (0 : ℝ)..T, g_drift s := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hg_c.intervalIntegrable (μ := volume) 0 t) (hg_c.intervalIntegrable (μ := volume) t T)
        have hrem : 0 ≤ ∫ s in t..T, g_drift s :=
          intervalIntegral.integral_nonneg ht.2 fun s _ => hg_nn s
        linarith
      have h2 : ∫ s in (0 : ℝ)..T, g_drift s ≤
          (∫ s in (0 : ℝ)..T, f_drift s) + (∫ s in (0 : ℝ)..T, |g_drift s - f_drift s|) := by
        have hfg_int : IntervalIntegrable (fun s => f_drift s + |g_drift s - f_drift s|) volume 0 T :=
          hf_int.add ((hg_c.intervalIntegrable 0 T).sub hf_int).abs
        rw [← intervalIntegral.integral_add hf_int ((hg_c.intervalIntegrable 0 T).sub hf_int).abs]
        exact intervalIntegral.integral_mono_on hT_nn (hg_c.intervalIntegrable 0 T) hfg_int
          fun s _ => by linarith [le_abs_self (g_drift s - f_drift s)]
      have h3 : ∫ s in (0 : ℝ)..T, |g_drift s - f_drift s| ≤ γ / 16 :=
        hg_L1.trans (min_le_left _ _)
      linarith
  let y_ht : ℕ → ℝ → ℝ := fun i t => γ / 2 + (i : ℝ) * h + G t
  have hy_bounds : ∀ i ≤ n, ∀ t ∈ Icc 0 T, γ / 2 ≤ y_ht i t ∧ y_ht i t + h ≤ 29 * γ / 16 := by
    intro i hi t ht
    have hGb := hG_bounds t ht
    have hi1 : ((i : ℝ) + 1) * h ≤ γ := by
      have : (i : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
      calc ((i : ℝ) + 1) * h ≤ ((n + 1 : ℕ) : ℝ) * (γ / (n + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right this hh_pos.le
        _ = γ := mul_div_cancel₀ γ hn1_pos.ne'
    constructor
    · simp only [y_ht]
      have : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh_pos.le
      linarith
    · simp only [y_ht]; linarith
  let β : ℕ → ℝ → ℝ × ℝ → ℝ := fun i t z => vertCutoff ϱ (y_ht i t) h z
  let E : ℝ → ℝ := fun t => ∫ z in cell, (q t z - W1 t z) ^ 2
  let m_fn : ℕ → ℝ → ℝ := fun i t => ∫ z in cell, v t z * β i t z
  let A : ℕ → ℝ → ℝ := fun i t => E t + ε * m_fn i t
  have hE_nn : ∀ t, 0 ≤ E t := fun t => integral_nonneg fun _ => sq_nonneg _
  have hm_nn : ∀ i t, t ∈ Icc 0 T → 0 ≤ m_fn i t := fun i t ht =>
    setIntegral_nonneg measurableSet_cell fun z _ =>
      mul_nonneg (hv_rng t ht z).1 (vertCutoff_range ϱ _ _ z).1
  have hE_zero : E 0 = 0 := by
    simp only [E, hW_init, sub_self, sq, mul_zero, integral_zero]
  have hm_zero : ∀ i ≤ n, m_fn i 0 = 0 := by
    intro i hi
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hz_w : |wrap z.2| = |z.2| := PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hz.2)
    rcases le_or_gt |z.2| (y_ht i 0) with hle | hgt
    · rw [show β i 0 z = 0 from vertCutoff_zero ϱ hh_pos (by rwa [hz_w]), mul_zero]
    · have hge : γ / 2 ≤ |z.2| := le_trans (hy_bounds i hi 0 (left_mem_Icc.2 hT_nn)).1 hgt.le
      rw [hv_init z hz hge, zero_mul]
  -- Differentiability of `E`
  have hF_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2) (Icc 0 T ×ˢ univ) :=
    ((hq_sm.of_le (by simp)).sub hW_c1).pow 2
  let E' : ℝ → ℝ := fun s =>
    ∫ z in cell, fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
      (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0))
  have hE'_c : ContinuousOn E' (Icc 0 T) := by
    have hfd := hF_c1.continuousOn_fderivWithin
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) le_rfl
    exact continuousOn_setIntegral isCompact_cell
      ((hfd.mono (prod_mono Subset.rfl (subset_univ _))).clm_apply continuousOn_const)
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t := by
    intro t ht
    let Φ : ℝ → ℝ × ℝ → ℝ := fun s z => (q s z - W1 s z) ^ 2
    let Φ' : ℝ → ℝ × ℝ → ℝ →L[ℝ] ℝ := fun s z =>
      (fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => (q p.1 p.2 - W1 p.1 p.2) ^ 2)
        (Icc 0 T ×ˢ univ) (s, z)).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))
    have hΦ_c : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ cell) :=
      hF_c1.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))
    have hΦ'_c : ContinuousOn (Function.uncurry Φ') (Icc 0 T ×ˢ cell) := by
      have hfd := hF_c1.continuousOn_fderivWithin
        ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) le_rfl
      exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × (ℝ × ℝ)) ℝ).flip
        (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))).continuous.comp_continuousOn
        (hfd.mono (prod_mono Subset.rfl (subset_univ _)))
    have hhd : ∀ s ∈ Icc 0 T, ∀ z ∈ cell, HasFDerivWithinAt (fun r => Φ r z) (Φ' s z) (Icc 0 T) s := by
      intro s hs z _
      have hdiff := hF_c1.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0) (s, z) ⟨hs, mem_univ _⟩
      have hmap : HasFDerivWithinAt (fun r : ℝ => (r, z)) (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) (Icc 0 T) s := by
        simpa [ContinuousLinearMap.inl] using
          (hasFDerivWithinAt_id s (Icc 0 T)).prodMk (hasFDerivWithinAt_const z s (Icc 0 T))
      exact hdiff.hasFDerivWithinAt.comp (t := Icc 0 T ×ˢ univ) s hmap fun r hr => ⟨hr, mem_univ _⟩
    have h1 := (hasFDerivWithinAt_setIntegral (μ := volume) (convex_Icc 0 T) isCompact_cell hΦ_c hhd hΦ'_c ht).hasDerivWithinAt
    have hint' : IntegrableOn (fun z => Φ' t z) cell := integrableOn_slice isCompact_cell hΦ'_c ht
    have hval : (∫ z in cell, Φ' t z) (1 : ℝ) = E' t := by
      rw [ContinuousLinearMap.integral_apply hint']; rfl
    rwa [hval] at h1
  have hE_cont : ContinuousOn E (Icc 0 T) := fun t ht => (hE_deriv t ht).continuousWithinAt
  -- Differentiability of `m_fn i`
  have hm_deriv_fn : ∀ i ≤ n, ∃ m' : ℝ → ℝ, ContinuousOn m' (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (m_fn i) (m' t) (Icc 0 T) t) ∧
      ∀ t ∈ Ioo 0 T, m' t =
        (∫ z in cell, v t z * (-(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y_ht i t) / h) - 1) / h) * g_drift t)) +
        (∫ z in cell, v t z * fderiv ℝ (β i t) z (u t z)) := by
    intro i hi
    let ψ_s : ℝ → ℝ × ℝ → ℝ := fun s z =>
      -(C_σ * ϱ.toFun (2 * ((|wrap z.2| - y_ht i s) / h) - 1) / h) * g_drift s
    let Φ : ℝ → ℝ × ℝ → ℝ := fun s z => v s z * β i s z
    have hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => v p.1 p.2) (Icc 0 T ×ˢ univ) :=
      hv_sm.of_le (by simp)
    have hvt_c : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
        fderivWithin ℝ (fun p' : ℝ × (ℝ × ℝ) => v p'.1 p'.2) (Icc 0 T ×ˢ univ) p (1, (0, 0)))
        (Icc 0 T ×ˢ cell) := by
      have hfd := hv_c1.continuousOn_fderivWithin
        ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) le_rfl
      exact (hfd.mono (prod_mono Subset.rfl (subset_univ _))).clm_apply continuousOn_const
    have hβ_c : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => β i p.1 p.2) (Icc 0 T ×ˢ cell) := by
      have heq : EqOn (fun p : ℝ × (ℝ × ℝ) => β i p.1 p.2)
          (fun p => monotoneBump ϱ ((|p.2.2| - y_ht i p.1) / h)) (Icc 0 T ×ˢ cell) := fun p hp => by
        simp only [β, vertCutoff, PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hp.2.2)]
      refine ContinuousOn.congr ?_ heq
      exact ((monotoneBump_contDiff ϱ).continuous.comp
        ((((continuous_snd.comp continuous_snd).abs).sub
          (continuous_const.add (hG_c1.continuous.comp continuous_fst))).div_const h)).continuousOn
    have hψ_c : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => ψ_s p.1 p.2) (Icc 0 T ×ˢ cell) := by
      have heq : EqOn (fun p : ℝ × (ℝ × ℝ) => ψ_s p.1 p.2)
          (fun p => -(C_σ * ϱ.toFun (2 * ((|p.2.2| - y_ht i p.1) / h) - 1) / h) * g_drift p.1)
          (Icc 0 T ×ˢ cell) := fun p hp => by
        simp only [ψ_s, PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hp.2.2)]
      refine ContinuousOn.congr ?_ heq
      have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) => 2 * ((|p.2.2| - y_ht i p.1) / h) - 1) :=
        (continuous_const.mul ((((continuous_snd.comp continuous_snd).abs).sub
          (continuous_const.add (hG_c1.continuous.comp continuous_fst))).div_const h)).sub continuous_const
      exact (((continuous_const.mul (ϱ.smooth.continuous.comp h1)).div_const h).neg.mul
        (hg_c.comp continuous_fst)).continuousOn
    let dΦ : ℝ → ℝ × ℝ → ℝ := fun s z =>
      fderivWithin ℝ (fun p' : ℝ × (ℝ × ℝ) => v p'.1 p'.2) (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) * β i s z +
      v s z * ψ_s s z
    have hdΦ_c : ContinuousOn (Function.uncurry dΦ) (Icc 0 T ×ˢ cell) :=
      (hvt_c.mul hβ_c).add
        ((hv_sm.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).mul hψ_c)
    let Φ' : ℝ → ℝ × ℝ → ℝ →L[ℝ] ℝ := fun s z => (dΦ s z) • ContinuousLinearMap.id ℝ ℝ
    have hΦ_c : ContinuousOn (Function.uncurry Φ) (Icc 0 T ×ˢ cell) :=
      (hv_sm.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))).mul hβ_c
    have hΦ'_c : ContinuousOn (Function.uncurry Φ') (Icc 0 T ×ˢ cell) :=
      hdΦ_c.smul continuousOn_const
    have hhd : ∀ s ∈ Icc 0 T, ∀ z ∈ cell, HasFDerivWithinAt (fun r => Φ r z) (Φ' s z) (Icc 0 T) s := by
      intro s hs z _
      have hv_d : HasDerivWithinAt (fun r => v r z)
          (fderivWithin ℝ (fun p' : ℝ × (ℝ × ℝ) => v p'.1 p'.2) (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)))
          (Icc 0 T) s := by
        have hdiff := hv_c1.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
          (s, z) ⟨hs, mem_univ _⟩
        have hmap : HasFDerivWithinAt (fun r : ℝ => (r, z)) (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)) (Icc 0 T) s := by
          simpa [ContinuousLinearMap.inl] using
            (hasFDerivWithinAt_id s (Icc 0 T)).prodMk (hasFDerivWithinAt_const z s (Icc 0 T))
        exact (hdiff.hasFDerivWithinAt.comp (t := Icc 0 T ×ˢ univ) s hmap fun r hr => ⟨hr, mem_univ _⟩).hasDerivWithinAt
      have hβ_d : HasDerivAt (fun r => β i r z) (ψ_s s z) s := by
        have hy_d : HasDerivAt (y_ht i) (g_drift s) s := (hG_deriv s).const_add (γ / 2 + (i : ℝ) * h)
        exact (vertCutoff_hasDerivAt_y ϱ hh_pos (y_ht i s) z).comp s hy_d
      have hmul := (hv_d.mul hβ_d.hasDerivWithinAt).hasFDerivWithinAt
      have heq_clm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dΦ s z) = Φ' s z := by
        ext; simp [Φ']
      rw [← heq_clm]; exact hmul
    refine ⟨fun s => ∫ z in cell, dΦ s z, continuousOn_setIntegral isCompact_cell hdΦ_c, fun s hs => ?_, fun s hs => ?_⟩
    · have h1 := (hasFDerivWithinAt_setIntegral (μ := volume) (convex_Icc 0 T) isCompact_cell hΦ_c hhd hΦ'_c hs).hasDerivWithinAt
      have hint' : IntegrableOn (fun z => Φ' s z) cell := integrableOn_slice isCompact_cell hΦ'_c hs
      have hval : (∫ z in cell, Φ' s z) (1 : ℝ) = ∫ z in cell, dΦ s z := by
        rw [ContinuousLinearMap.integral_apply hint']; simp [Φ']
      rwa [hval] at h1
    · have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      have hvt_eq : ∀ z, fderivWithin ℝ (fun p' : ℝ × (ℝ × ℝ) => v p'.1 p'.2)
          (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) = -(fderiv ℝ (v s) z (u s z)) := by
        intro z
        have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, z) :=
          prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem
        have hfd_eq : fderivWithin ℝ (fun p' : ℝ × (ℝ × ℝ) => v p'.1 p'.2)
            (Icc 0 T ×ˢ univ) (s, z) (1, (0, 0)) = deriv (fun r => v r z) s := by
          have hd1 := (hv_c1.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
            (s, z) ⟨hs_cc, mem_univ _⟩).hasFDerivWithinAt
          have hd2 := hd1.hasFDerivAt hnhds
          have hmap : HasDerivAt (fun r : ℝ => (r, z)) (1, (0, 0)) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
          exact (hd2.comp_hasDerivAt s hmap).deriv.symm
        rw [hfd_eq]; linarith [hv_eqn s hs z]
      have hyb := hy_bounds i hi s hs_cc
      have hβ_sm : ContDiff ℝ ∞ (β i s) :=
        (vertCutoff_contDiff_and_fderiv ϱ (by linarith : 0 < y_ht i s) hh_pos (by linarith)).1
      have hv_sm_s : ContDiff ℝ ∞ (v s) := contDiffOn_univ.1
        (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
      have hu_sm_s : ContDiff ℝ ∞ (u s) := contDiffOn_univ.1
        (hu_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
      have hdiv_s : ∀ z, (fderiv ℝ (u s) z (1, 0)).1 + (fderiv ℝ (u s) z (0, 1)).2 = 0 :=
        (hu_vel s hs_cc).div_free (hu_sm_s.of_le (by simp))
      have hibp := integral_cell_ibp_div_free ⟨hβ_sm, vertCutoff_periodic ϱ _ _⟩
        ⟨hv_sm_s, hv_per s hs_cc⟩ hu_sm_s (hu_per s hs_cc) hdiv_s
      have hint1 : IntegrableOn (fun z => β i s z * (-(fderiv ℝ (v s) z (u s z)))) cell :=
        ((hβ_sm.continuous.mul ((hv_sm_s.continuous_fderiv (by simp)).clm_apply
          hu_sm_s.continuous).neg)).continuousOn.integrableOn_compact isCompact_cell
      have hint2 : IntegrableOn (fun z => v s z * ψ_s s z) cell :=
        ((hv_sm_s.continuous.continuousOn.mono (subset_univ _)).mul
          (hψ_c.comp (continuous_const.prodMk continuous_id).continuousOn
            fun z hz => ⟨hs_cc, hz⟩)).integrableOn_compact isCompact_cell
      have hcon : EqOn (dΦ s) (fun z => β i s z * (-(fderiv ℝ (v s) z (u s z))) + v s z * ψ_s s z) cell :=
        fun z _ => by simp only [dΦ, hvt_eq z]; ring
      dsimp only
      rw [setIntegral_congr_fun measurableSet_cell hcon, integral_add hint1 hint2, hibp, add_comm]
      have hcomm : ∫ z in cell, fderiv ℝ (β i s) z (u s z) * v s z =
          ∫ z in cell, v s z * fderiv ℝ (β i s) z (u s z) := by
        congr 1; funext z; ring
      rw [hcomm]
  have hm_cont : ∀ i ≤ n, ContinuousOn (m_fn i) (Icc 0 T) := fun i hi => by
    obtain ⟨_, _, hd, _⟩ := hm_deriv_fn i hi
    exact fun t ht => (hd t ht).continuousWithinAt
  have hA_cont : ∀ i ≤ n, ContinuousOn (A i) (Icc 0 T) := fun i hi =>
    hE_cont.add (continuousOn_const.mul (hm_cont i hi))
  -- Initial bound `A 0 t ≤ 80`
  have hvol_cell : volume.real cell = (2 * π) ^ 2 := by
    rw [cell, Measure.volume_eq_prod, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]
    ring
  have h4pi2_le : (2 * π) ^ 2 ≤ 40 := by have hpi := pi_lt_d2; nlinarith [pi_pos]
  have hA0_le : ∀ t ∈ Icc 0 T, A 0 t ≤ 80 := by
    intro t ht
    have hE_le : E t ≤ 40 := by
      have hpt : ∀ z ∈ cell, (q t z - W1 t z) ^ 2 ≤ (1 : ℝ) := fun z _ => by
        have hq := hq_rng t ht z; have hW := hW_rng t ht z
        have : |q t z - W1 t z| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        rw [← sq_abs]; nlinarith [abs_nonneg (q t z - W1 t z)]
      have hint : IntegrableOn (fun z => (q t z - W1 t z) ^ 2) cell :=
        (hF_c1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun z _ => ⟨ht, mem_univ _⟩).integrableOn_compact isCompact_cell
      have h1 := setIntegral_mono_on hint (continuousOn_const.integrableOn_compact isCompact_cell)
        measurableSet_cell hpt
      rw [setIntegral_const, smul_eq_mul, mul_one, hvol_cell] at h1; linarith
    have hm_le : m_fn 0 t ≤ 40 := by
      have hpt : ∀ z ∈ cell, v t z * β 0 t z ≤ (1 : ℝ) := fun z _ => by
        have hv := hv_rng t ht z; have hβ := vertCutoff_range ϱ (y_ht 0 t) h z; nlinarith
      have hint : IntegrableOn (fun z => v t z * β 0 t z) cell := by
        have hv_s : Continuous (v t) := continuousOn_univ.1
          (hv_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            fun z _ => ⟨ht, mem_univ _⟩)
        have hyb := hy_bounds 0 (Nat.zero_le n) t ht
        have hβ_s : Continuous (β 0 t) :=
          (vertCutoff_contDiff_and_fderiv ϱ (by linarith) hh_pos (by linarith)).1.continuous
        exact (hv_s.mul hβ_s).continuousOn.integrableOn_compact isCompact_cell
      have h1 := setIntegral_mono_on hint (continuousOn_const.integrableOn_compact isCompact_cell)
        measurableSet_cell hpt
      rw [setIntegral_const, smul_eq_mul, mul_one, hvol_cell] at h1; linarith
    simp only [A]; nlinarith [hm_nn 0 t ht]
  -- Velocity `L²` bound on `cell`
  have hw_L2 : ∀ t ∈ Icc 0 T,
      ∫ z in cell, ‖u t z - a₁ • uW t z - velOf (v t) z‖ ^ 2 ≤ 2 * a₁ ^ 2 * E t := by
    intro t ht
    have hq_sm_t : ContDiff ℝ ∞ (q t) := contDiffOn_univ.1
      (hq_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨ht, mem_univ _⟩)
    have hv_sm_t : ContDiff ℝ ∞ (v t) := contDiffOn_univ.1
      (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨ht, mem_univ _⟩)
    have hW_c1_t : ContDiff ℝ 1 (W1 t) := contDiffOn_univ.1
      (hW_c1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨ht, mem_univ _⟩)
    have hvel_v : IsSQGVelocity (v t) (velOf (v t)) := velOf_spec hv_sm_t (hv_per t ht)
    have hsub1 : IsSQGVelocity (fun z => (a₁ * q t z + v t z) - a₁ * W1 t z)
        (fun z => u t z - a₁ • uW t z) :=
      IsSQGVelocity.sub_cont ((continuous_const.mul hq_sm_t.continuous).add hv_sm_t.continuous)
        (continuous_const.mul hW_c1_t.continuous) (hu_vel t ht)
        (IsSQGVelocity.smul_cont a₁ (hW_vel t ht))
    have hsub2 : IsSQGVelocity (fun z => ((a₁ * q t z + v t z) - a₁ * W1 t z) - v t z)
        (fun z => (u t z - a₁ • uW t z) - velOf (v t) z) :=
      IsSQGVelocity.sub_cont (((continuous_const.mul hq_sm_t.continuous).add hv_sm_t.continuous).sub
        (continuous_const.mul hW_c1_t.continuous)) hv_sm_t.continuous hsub1 hvel_v
    have hsc_eq : (fun z => ((a₁ * q t z + v t z) - a₁ * W1 t z) - v t z) =
        fun z => a₁ * (q t z - W1 t z) := by funext z; ring
    rw [hsc_eq] at hsub2
    have hper_diff : Periodic2 (fun z => a₁ * (q t z - W1 t z)) := fun a b =>
      ⟨by dsimp only; rw [(hq_per t ht a b).1, (hW_per t ht a b).1],
       by dsimp only; rw [(hq_per t ht a b).2, (hW_per t ht a b).2]⟩
    have hL2 := vel_L2_cell_le_of_continuous ϱ
      (continuous_const.mul (hq_sm_t.continuous.sub hW_c1_t.continuous)) hper_diff hsub2
    refine hL2.trans_eq ?_
    have heq : (fun z => (a₁ * (q t z - W1 t z)) ^ 2) = fun z => a₁ ^ 2 * (q t z - W1 t z) ^ 2 := by
      funext z; ring
    simp only [E, Pi.mul_apply, Pi.sub_apply]; rw [heq, integral_const_mul]; ring
  -- Prefactor bounds for `first_compare_m_deriv_ptwise`
  have hpre1 : ε * ((C_σ / h) * a₁) ≤ 1 := by
    have hch : C_σ / h = (C_σ / γ) * ((n + 1 : ℕ) : ℝ) := by
      simp only [h]; field_simp [hγ_pos.ne', hn1_pos.ne']
    have h2 : (C_σ / γ) * a₁ ≤ C_fc := by
      refine le_trans ?_ (le_max_right _ _)
      calc (C_σ / γ) * a₁ = C_σ * a₁ / γ := by ring
        _ ≤ 1600 * C_σ * (a_max + Cp + 1) / γ := div_le_div_of_nonneg_right (by nlinarith) hγ_pos.le
        _ ≤ 1600 * C_σ * (a_max + Cp + 1) / γ + 1 := by linarith
    rw [hch]
    have hcalM2 : 1 ≤ calM ^ 2 := by nlinarith
    calc ε * ((C_σ / γ) * ((n + 1 : ℕ) : ℝ) * a₁)
        = ((C_σ / γ) * a₁) * ((n + 1 : ℕ) : ℝ) * 1 * ε := by ring
      _ ≤ C_fc * ((n + 1 : ℕ) : ℝ) * calM ^ 2 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hcalM2
            zero_le_one (by positivity)
      _ ≤ 1 := hnpε
  have hpre2 : (C_σ / h) * (720 * Cp * (calM ^ 2) * ε) ≤ 1 := by
    have hch : C_σ / h = (C_σ / γ) * ((n + 1 : ℕ) : ℝ) := by
      simp only [h]; field_simp [hγ_pos.ne', hn1_pos.ne']
    have h2 : (C_σ / γ) * (720 * Cp) ≤ C_fc := by
      refine le_trans ?_ (le_max_right _ _)
      calc (C_σ / γ) * (720 * Cp) = 720 * C_σ * Cp / γ := by ring
        _ ≤ 1600 * C_σ * (a_max + Cp + 1) / γ := div_le_div_of_nonneg_right (by nlinarith) hγ_pos.le
        _ ≤ 1600 * C_σ * (a_max + Cp + 1) / γ + 1 := by linarith
    rw [hch]
    calc (C_σ / γ) * ((n + 1 : ℕ) : ℝ) * (720 * Cp * calM ^ 2 * ε)
        = ((C_σ / γ) * (720 * Cp)) * ((n + 1 : ℕ) : ℝ) * calM ^ 2 * ε := by ring
      _ ≤ C_fc * ((n + 1 : ℕ) : ℝ) * calM ^ 2 * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)) hε_pos.le
      _ ≤ 1 := hnpε
  set Q100 : ℝ := Q₁ ^ 100
  set Q200 : ℝ := Q₁ ^ 200
  have hQ100_ge1 : 1 ≤ Q100 := one_le_pow₀ hQ1
  have hQ200_nn : 0 ≤ Q200 := by positivity
  -- Step inequality `A (i + 1) t ≤ Q200 * (∫₀ᵗ A i s) + (T + 1) * exp (-calM)`
  have hA_step : ∀ i < n, ∀ t ∈ Icc 0 T,
      A (i + 1) t ≤ Q200 * (∫ s in (0 : ℝ)..t, A i s) + (T + 1) * exp (-calM) := by
    intro i hi t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hE_ftc : E t = ∫ s in (0 : ℝ)..t, E' s := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hE_cont.mono hsub)
        (fun s hs => (hE_deriv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        ((hE'_c.mono hsub).intervalIntegrable_of_Icc ht.1)
      linarith [hE_zero]
    have hE_int_le : E t ≤ (4 * a₁ + 9 * C2 + 2) * Q100 * (∫ s in (0 : ℝ)..t, A i s) := by
      rw [hE_ftc, ← intervalIntegral.integral_const_mul]
      have hi_L : IntervalIntegrable E' volume 0 t := (hE'_c.mono hsub).intervalIntegrable_of_Icc ht.1
      have hi_R : IntervalIntegrable (fun s => (4 * a₁ + 9 * C2 + 2) * Q100 * A i s) volume 0 t :=
        ((continuousOn_const.mul ((hA_cont i hi.le).mono hsub)).intervalIntegrable_of_Icc ht.1)
      have hmono_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          E' s ≤ (4 * a₁ + 9 * C2 + 2) * Q100 * A i s := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnot0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
        have hnotT : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
        filter_upwards [hnot0, hnotT] with s hs_ne0 hs_neT hs_mem
        have hs_oo : s ∈ Ioo 0 T :=
          ⟨lt_of_le_of_ne hs_mem.1 hs_ne0.symm, lt_of_le_of_ne (hs_mem.2.trans ht.2) hs_neT⟩
        have hyb := hy_bounds i hi.le s (Ioo_subset_Icc_self hs_oo)
        exact first_compare_E_deriv_ptwise ϱ hγ_pos hγ_le ha1_nn hQ1 hε_pos hC2_ge1 hC2_bd
          hh_pos hyb.1 hyb.2 hT hs_oo hq_sm hq_per hq_eqn hv_sm hv_per hv_rng hu_sm hu_per
          hu_vel hW_c1 hW_per hW_vel hW_eqn hW_grad hW_plat (hw_L2 s (Ioo_subset_Icc_self hs_oo))
      exact intervalIntegral.integral_mono_ae_restrict ht.1 hi_L hi_R hmono_ae
    obtain ⟨m', hm'_c, hm'_d, hm'_eq⟩ := hm_deriv_fn (i + 1) (Nat.succ_le_of_lt hi)
    have hm_ftc : m_fn (i + 1) t = ∫ s in (0 : ℝ)..t, m' s := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hm_cont (i + 1) (Nat.succ_le_of_lt hi)).mono hsub)
        (fun s hs => (hm'_d s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        ((hm'_c.mono hsub).intervalIntegrable_of_Icc ht.1)
      linarith [hm_zero (i + 1) (Nat.succ_le_of_lt hi)]
    have ht_uIcc : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT_nn]
    have hm_int_le : ε * m_fn (i + 1) t ≤
        2 * (∫ s in (0 : ℝ)..t, A i s) + (T + 1) * exp (-calM) := by
      rw [hm_ftc, ← intervalIntegral.integral_const_mul]
      have hi_L : IntervalIntegrable (fun s => ε * m' s) volume 0 t :=
        ((continuousOn_const.mul (hm'_c.mono hsub)).intervalIntegrable_of_Icc ht.1)
      have hi_R1 : IntervalIntegrable (fun s => 2 * A i s + exp (-calM)) volume 0 t :=
        ((continuousOn_const.mul ((hA_cont i hi.le).mono hsub)).add continuousOn_const).intervalIntegrable_of_Icc ht.1
      have hi_R2 : IntervalIntegrable (fun s => (40 * ε * (C_σ / h)) * |g_drift s - f_drift s|) volume 0 t :=
        (((hg_c.intervalIntegrable 0 t).sub (hf_int.mono_set (uIcc_subset_uIcc_left ht_uIcc))).abs).const_mul _
      have hi_R12 : IntervalIntegrable (fun s => (2 * A i s + exp (-calM)) +
          (40 * ε * (C_σ / h)) * |g_drift s - f_drift s|) volume 0 t := hi_R1.add hi_R2
      have hmono_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t),
          ε * m' s ≤ (2 * A i s + exp (-calM)) + (40 * ε * (C_σ / h)) * |g_drift s - f_drift s| := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hnot0 : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by rw [ae_iff]; simp
        have hnotT : ∀ᵐ s ∂volume, s ≠ T := by rw [ae_iff]; simp
        filter_upwards [hnot0, hnotT] with s hs_ne0 hs_neT hs_mem
        have hs_oo : s ∈ Ioo 0 T :=
          ⟨lt_of_le_of_ne hs_mem.1 hs_ne0.symm, lt_of_le_of_ne (hs_mem.2.trans ht.2) hs_neT⟩
        have hs_cc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_oo
        have hyb0 := hy_bounds i hi.le s hs_cc
        have hyb1 := hy_bounds (i + 1) (Nat.succ_le_of_lt hi) s hs_cc
        have hy_eq : y_ht (i + 1) s = y_ht i s + h := by
          simp only [y_ht, Nat.cast_add, Nat.cast_one]; ring
        have hv_sm_s : ContDiff ℝ ∞ (v s) := contDiffOn_univ.1
          (hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
        have hu_sm_s : ContDiff ℝ ∞ (u s) := contDiffOn_univ.1
          (hu_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ => ⟨hs_cc, mem_univ _⟩)
        have hpt_m := first_compare_m_deriv_ptwise ϱ hγ_pos hγ_le ha1_nn hcalM hε_pos hε_le1
          hCp_ge1 hCp_bd hh_pos hyb0.1 (by rw [← hy_eq]; exact hyb1.2) hpre1 hpre2 (hE_nn s)
          (g_s := g_drift s)
          hv_sm_s (hv_per s hs_cc) (hv_rng s hs_cc) hu_sm_s (hW_vel s hs_cc).1
          (hf_bd s hs_cc) (hw_L2 s hs_cc)
        rw [hm'_eq s hs_oo]
        simpa only [β, hy_eq, A, m_fn] using hpt_m
      have hi_R1a : IntervalIntegrable (fun s => 2 * A i s) volume 0 t :=
        ((continuousOn_const.mul ((hA_cont i hi.le).mono hsub)).intervalIntegrable_of_Icc ht.1)
      have h1 : ∫ s in (0 : ℝ)..t, ε * m' s ≤
          (2 * (∫ s in (0 : ℝ)..t, A i s) + t * exp (-calM)) +
          (40 * ε * (C_σ / h)) * (∫ s in (0 : ℝ)..t, |g_drift s - f_drift s|) := by
        have h10 := intervalIntegral.integral_mono_ae_restrict ht.1 hi_L hi_R12 hmono_ae
        rw [intervalIntegral.integral_add hi_R1 hi_R2,
          intervalIntegral.integral_add hi_R1a (continuous_const.intervalIntegrable 0 t),
          intervalIntegral.integral_const_mul (2 : ℝ), intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul (40 * ε * (C_σ / h))] at h10
        exact h10
      have herr_int : (40 * ε * (C_σ / h)) * (∫ s in (0 : ℝ)..t, |g_drift s - f_drift s|) ≤ exp (-calM) := by
        have hleT : ∫ s in (0 : ℝ)..t, |g_drift s - f_drift s| ≤ ∫ s in (0 : ℝ)..T, |g_drift s - f_drift s| := by
          have hsp := intervalIntegral.integral_add_adjacent_intervals
            ((hg_c.intervalIntegrable (μ := volume) 0 t).sub (hf_int.mono_set (uIcc_subset_uIcc_left ht_uIcc))).abs
            ((hg_c.intervalIntegrable (μ := volume) t T).sub (hf_int.mono_set (uIcc_subset_uIcc_right ht_uIcc))).abs
          have hrem : 0 ≤ ∫ s in t..T, |g_drift s - f_drift s| :=
            intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
          linarith
        have hδ2 : ∫ s in (0 : ℝ)..T, |g_drift s - f_drift s| ≤ exp (-calM) / C_err :=
          hg_L1.trans (min_le_right _ _)
        calc (40 * ε * (C_σ / h)) * (∫ s in (0 : ℝ)..t, |g_drift s - f_drift s|)
            ≤ C_err * (exp (-calM) / C_err) :=
              mul_le_mul (by simp only [C_err]; linarith) (hleT.trans hδ2)
                (intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _) hCerr_pos.le
          _ = exp (-calM) := mul_div_cancel₀ _ hCerr_pos.ne'
      have ht_exp : t * exp (-calM) ≤ T * exp (-calM) :=
        mul_le_mul_of_nonneg_right ht.2 (exp_pos _).le
      linarith
    have hcoeff_le : (4 * a₁ + 9 * C2 + 2) * Q100 + 2 ≤ Q200 := by
      have h1 : 4 * a₁ + 9 * C2 + 4 ≤ C_fc := le_trans (by linarith) (le_max_left _ _)
      calc (4 * a₁ + 9 * C2 + 2) * Q100 + 2
          ≤ (4 * a₁ + 9 * C2 + 4) * Q100 := by linarith
        _ ≤ C_fc * Q100 := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ Q200 := hK_ge
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, A i s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs =>
        add_nonneg (hE_nn s) (mul_nonneg hε_pos.le (hm_nn i s ⟨hs.1, hs.2.trans ht.2⟩))
    simp only [A]
    have hsum := add_le_add hE_int_le hm_int_le
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff_le hint_nn
    linarith
  -- Iterate `n` times and conclude `E t ≤ exp (-calM / 8)`
  have hiter := iter_integral_bound (N := n) hT_nn hQ200_nn
    (by positivity : (0 : ℝ) ≤ (T + 1) * exp (-calM)) hA_cont hA0_le hA_step n le_rfl
  intro t ht
  have hAn := hiter t ht
  have hE_le_An : E t ≤ A n t := by
    simp only [A]; linarith [mul_nonneg hε_pos.le (hm_nn n t ht)]
  have hKT_nn : 0 ≤ Q200 * T := mul_nonneg hQ200_nn hT_nn
  have hKt_nn : 0 ≤ Q200 * t := mul_nonneg hQ200_nn ht.1
  have hKt_le : Q200 * t ≤ Q200 * T := mul_le_mul_of_nonneg_left ht.2 hQ200_nn
  have hpow_fac : (Q200 * t) ^ n / (n.factorial : ℝ) ≤ exp (-calM) := by
    have hnn_fac : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
      have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
      exact (Finset.single_le_sum (fun k _ => div_nonneg (pow_nonneg (Nat.cast_nonneg n) k)
        (Nat.cast_nonneg _)) hmem).trans hsum
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have hinv_fac : (1 : ℝ) / (n.factorial : ℝ) ≤ exp (n : ℝ) / (n : ℝ) ^ n := by
      rw [div_le_div_iff₀ hfac_pos (pow_pos hn_pos n)]
      have := (div_le_iff₀ hfac_pos).1 hnn_fac; linarith
    have hratio : exp 1 * (Q200 * T) / (n : ℝ) ≤ exp (-1) := by
      rw [div_le_iff₀ hn_pos]
      have h1 : exp 1 * (Q200 * T) = exp (-1) * (exp 2 * (Q200 * T)) := by
        rw [← mul_assoc (exp (-1)), ← exp_add]; congr 1; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hn_large.trans hn_ge) (exp_pos _).le
    calc (Q200 * t) ^ n / (n.factorial : ℝ)
        ≤ (Q200 * T) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hKt_nn hKt_le n) hfac_pos.le
      _ = (Q200 * T) ^ n * (1 / (n.factorial : ℝ)) := by ring
      _ ≤ (Q200 * T) ^ n * (exp (n : ℝ) / (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hinv_fac (pow_nonneg hKT_nn n)
      _ = (exp 1 * (Q200 * T) / (n : ℝ)) ^ n := by
          rw [div_pow, mul_pow (exp 1), ← exp_natCast_mul, mul_one, mul_div_assoc,
            mul_comm ((Q200 * T) ^ n), div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ (exp (-1)) ^ n := pow_le_pow_left₀ (div_nonneg (mul_nonneg (exp_pos _).le hKT_nn) hn_pos.le) hratio n
      _ = exp (-(n : ℝ)) := by rw [← exp_natCast_mul]; congr 1; ring
      _ ≤ exp (-calM) := exp_le_exp.2 (by linarith)
  have hsum_exp : ∑ k ∈ Finset.range n, (Q200 * t) ^ k / (k.factorial : ℝ) ≤ exp (Q200 * T) :=
    (Real.sum_le_exp_of_nonneg hKt_nn n).trans (exp_le_exp.2 hKt_le)
  have h80_le : (80 : ℝ) ≤ exp 5 := by
    have h2 : (2.5 : ℝ) ≤ exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith
    calc (80 : ℝ) ≤ (2.5 : ℝ) ^ 5 := by norm_num
      _ ≤ (exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
      _ = exp 5 := by rw [← exp_natCast_mul]; norm_num
  have htermA : 80 * ((Q200 * t) ^ n / (n.factorial : ℝ)) ≤ exp (-calM / 2) := by
    have hlogT : 0 ≤ log (T + 2) := Real.log_nonneg (by linarith)
    calc 80 * ((Q200 * t) ^ n / (n.factorial : ℝ))
        ≤ exp 5 * exp (-calM) :=
          mul_le_mul h80_le hpow_fac (div_nonneg (pow_nonneg hKt_nn n) (Nat.cast_nonneg _)) (exp_pos _).le
      _ = exp (5 - calM) := by rw [← exp_add, sub_eq_add_neg]
      _ ≤ exp (-calM / 2) := exp_le_exp.2 (by linarith)
  have htermB : (T + 1) * exp (-calM) *
      ∑ k ∈ Finset.range n, (Q200 * t) ^ k / (k.factorial : ℝ) ≤ exp (-calM / 2) := by
    have hT1 : T + 1 ≤ exp (log (T + 2)) := by rw [exp_log (by linarith)]; linarith
    calc (T + 1) * exp (-calM) *
          ∑ k ∈ Finset.range n, (Q200 * t) ^ k / (k.factorial : ℝ)
        ≤ exp (log (T + 2)) * exp (-calM) * exp (Q200 * T) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hT1 (exp_pos _).le) hsum_exp
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg hKt_nn _) (Nat.cast_nonneg _))
            (mul_nonneg (exp_pos _).le (exp_pos _).le)
      _ = exp (Q200 * T + log (T + 2) - calM) := by
          rw [← exp_add, ← exp_add]
          exact congrArg exp (by rw [sub_eq_add_neg, add_comm (log (T + 2) + -calM), ← add_assoc])
      _ ≤ exp (-calM / 2) := exp_le_exp.2 (by linarith)
  have h2_le : (2 : ℝ) * exp (-calM / 2) ≤ exp (-calM / 8) := by
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    calc 2 * exp (-calM / 2) ≤ exp 1 * exp (-calM / 2) :=
          mul_le_mul_of_nonneg_right h2e (exp_pos _).le
      _ = exp (1 - calM / 2) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (-calM / 8) := exp_le_exp.2 (by linarith)
  have hrearr : 80 * (Q200 * t) ^ n / (n.factorial : ℝ) =
      80 * ((Q200 * t) ^ n / (n.factorial : ℝ)) := by ring
  linarith

end ChoiceAux

end SQG
