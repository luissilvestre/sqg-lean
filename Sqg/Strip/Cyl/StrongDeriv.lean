/-
Strong `L²(cylMeas)` weak derivatives `HasWeakDxy` on the cylinder `ℝ / (2πNℤ) × symE lo hi`:
1. `weakL2Raw_le_of_hasWeakDxy`: converse Cauchy-Schwarz bound `weakL2Raw i j f ≤ ofReal ‖w‖`.
2. `exists_hasWeakDxy_of_weakL2Raw`: unconditional Hahn-Banach + Riesz representation giving
   `w : Lp ℝ 2 (cylMeas N lo hi)` with `‖w‖ ≤ A` and `HasWeakDxy N lo hi i j f w` for ANY
   `f` integrable on `Ioc 0 (2πN) ×ˢ symE lo hi` with `weakL2Raw N lo hi i j f ≤ ofReal A`.
3. `hasWeakDxy_of_contDiffOn`: classical integration by parts identifying the strong weak
   derivative of any `PerXRaw N` `ContDiffOn ℝ (i + j)` function on `univ ×ˢ symE lo hi` with
   its classical mixed partial derivative `dxyWithinRaw lo hi i j f`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.Proj` only).
-/
import Sqg.Strip.Cyl.Proj
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical Pointwise

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. `HasWeakDxy` definition, test-function algebra, and converse bound -/

/-- `w ∈ L²(cylMeas N lo hi)` is a strong weak `(i, j)`-derivative of `f` on the cylinder. -/
def HasWeakDxy (N lo hi : ℝ) (i j : ℕ) (f : ℝ × ℝ → ℝ)
    (w : Lp ℝ 2 (cylMeas N lo hi)) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
    ∫ q, f q * dxyRaw i j ψ q ∂(cylMeas N lo hi) =
      (-1 : ℝ) ^ (i + j) * ∫ q, (w : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)

lemma isCylTest_zero (N lo hi : ℝ) : IsCylTest N lo hi (fun _ => 0) :=
  ⟨contDiff_const, fun _ => rfl, ⟨1, zero_lt_one, fun _ _ => rfl⟩⟩

lemma isCylTest_add {N lo hi : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : IsCylTest N lo hi φ) (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => φ q + ψ q) := by
  refine ⟨hφ.1.add hψ.1, fun q => by simp [hφ.2.1 q, hψ.2.1 q], ?_⟩
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hφ.2.2
  obtain ⟨δ₂, hδ₂, hs₂⟩ := hψ.2.2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
  have h1 : |q.2| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |q.2| := hq.elim
    (fun h => Or.inl (by linarith [min_le_left δ₁ δ₂]))
    (fun h => Or.inr (by linarith [min_le_left δ₁ δ₂]))
  have h2 : |q.2| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |q.2| := hq.elim
    (fun h => Or.inl (by linarith [min_le_right δ₁ δ₂]))
    (fun h => Or.inr (by linarith [min_le_right δ₁ δ₂]))
  dsimp only; rw [hs₁ q h1, hs₂ q h2, add_zero]

lemma isCylTest_smul {N lo hi : ℝ} (c : ℝ) {ψ : ℝ × ℝ → ℝ}
    (hψ : IsCylTest N lo hi ψ) : IsCylTest N lo hi (fun q => c * ψ q) := by
  refine ⟨contDiff_const.mul hψ.1, fun q => by simp [hψ.2.1 q], ?_⟩
  obtain ⟨δ, hδ, hs⟩ := hψ.2.2
  exact ⟨δ, hδ, fun q hq => by dsimp only; rw [hs q hq, mul_zero]⟩

lemma isCylTest_sub {N lo hi : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : IsCylTest N lo hi φ) (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => φ q - ψ q) := by
  have h := isCylTest_add hφ (isCylTest_smul (-1) hψ)
  simpa [sub_eq_add_neg] using h

lemma isCylTest_memLp {N lo hi : ℝ} (hlo : 0 < lo) {ψ : ℝ × ℝ → ℝ}
    (hψ : IsCylTest N lo hi ψ) : MemLp ψ 2 (cylMeas N lo hi) := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hmeas_eq]
  refine (memLp_two_iff_integrable_sq hψ.1.continuous.aestronglyMeasurable).2 ?_
  by_cases hN : 0 ≤ 2 * π * N
  · exact ((hψ.1.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  · push Not at hN
    have hemp : Ioc (0 : ℝ) (2 * π * N) = ∅ := Ioc_eq_empty (not_lt.2 hN.le)
    rw [hemp, empty_prod]; exact integrableOn_empty

private lemma norm_toLp_sq_eq_integral {μ : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ q, g q ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with q hq
  change ⟪(hg.toLp g : ℝ × ℝ → ℝ) q, (hg.toLp g : ℝ × ℝ → ℝ) q⟫ = g q ^ 2
  rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma inner_L2_eq_integral {μ : Measure (ℝ × ℝ)} (w : Lp ℝ 2 μ) {g : ℝ × ℝ → ℝ}
    (hg : MemLp g 2 μ) :
    ⟪w, hg.toLp g⟫ = ∫ q, (w : ℝ × ℝ → ℝ) q * g q ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with q hq
  change ⟪(w : ℝ × ℝ → ℝ) q, (hg.toLp g : ℝ × ℝ → ℝ) q⟫ = (w : ℝ × ℝ → ℝ) q * g q
  rw [hq, real_inner_eq_re_inner]; simp [mul_comm]

/-- Converse bound: if `HasWeakDxy N lo hi i j f w`, then `weakL2Raw N lo hi i j f ≤ ofReal ‖w‖`. -/
theorem weakL2Raw_le_of_hasWeakDxy {N lo hi : ℝ} (hlo : 0 < lo) {i j : ℕ}
    {f : ℝ × ℝ → ℝ} {w : Lp ℝ 2 (cylMeas N lo hi)} (hw : HasWeakDxy N lo hi i j f w) :
    weakL2Raw N lo hi i j f ≤ ENNReal.ofReal ‖w‖ := by
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  rw [hw ψ hψ_test, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hψ_lp := isCylTest_memLp hlo hψ_test
  rw [← inner_L2_eq_integral w hψ_lp]
  have hnorm_ψ : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
    have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by rw [norm_toLp_sq_eq_integral hψ_lp]; simpa using hψ_L2
    nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
  calc |⟪w, hψ_lp.toLp ψ⟫| = ‖⟪w, hψ_lp.toLp ψ⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖w‖ * ‖hψ_lp.toLp ψ‖ := abs_real_inner_le_norm w (hψ_lp.toLp ψ)
    _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hnorm_ψ (norm_nonneg w)
    _ = ‖w‖ := mul_one _

/-! ### 2. Unconditional existence of strong weak derivatives via Hahn-Banach + Riesz -/

/-- For ANY `f` integrable on `Ioc 0 (2πN) ×ˢ symE lo hi` with `weakL2Raw N lo hi i j f ≤ ofReal A`
(`0 ≤ A`, `0 < N`), there exists `w : Lp ℝ 2 (cylMeas N lo hi)` with `‖w‖ ≤ A` and
`HasWeakDxy N lo hi i j f w`. -/
theorem exists_hasWeakDxy_of_weakL2Raw {N lo hi : ℝ} (hlo : 0 < lo) {i j : ℕ}
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hweak : weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A) :
    ∃ w : Lp ℝ 2 (cylMeas N lo hi), ‖w‖ ≤ A ∧ HasWeakDxy N lo hi i j f w := by
  set μ := cylMeas N lo hi
  have hmeas_eq : μ = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    dsimp only [μ]; rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_μ : Integrable f μ := by rw [hmeas_eq]; exact hf_int
  have hf_mul_int : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
      Integrable (fun q => f q * dxyRaw i j ψ q) μ := fun ψ hψ => by
    have hc : Continuous (dxyRaw i j ψ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
        (fun k => if k.1 < i then (1, 0) else (0, 1))).continuous.comp
        (hψ.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    refine (hf_μ.norm.const_mul (max M 0)).mono' (hf_μ.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
    have hbd : |dxyRaw i j ψ q| ≤ max M 0 := by
      have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have hdxy_smul : ∀ (c : ℝ) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ → ∀ q,
      dxyRaw i j (fun p => c * ψ p) q = c * dxyRaw i j ψ q := fun c ψ hψ q => by
    unfold dxyRaw
    have h1 : (fun p => c * ψ p) = fun p => c • ψ p := funext fun _ => rfl
    rw [h1, iteratedFDeriv_const_smul_apply' (hψ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt]
    simp [smul_eq_mul]
  -- Step 1: Bound `|∫ f * dxyRaw i j ψ dμ| ≤ A * ‖toLp ψ‖` for EVERY `ψ : IsCylTest N lo hi`!
  have hpair_bd : ∀ ψ : ℝ × ℝ → ℝ, (hψ : IsCylTest N lo hi ψ) →
      |∫ q, f q * dxyRaw i j ψ q ∂μ| ≤ A * ‖(isCylTest_memLp hlo hψ).toLp ψ‖ := by
    intro ψ hψ
    have hψ_lp := isCylTest_memLp hlo hψ
    set r := ‖hψ_lp.toLp ψ‖
    have hr_nn : 0 ≤ r := norm_nonneg _
    have hweak_one : ∀ φ : ℝ × ℝ → ℝ, IsCylTest N lo hi φ → (∫ q, φ q ^ 2 ∂μ) ≤ 1 →
        |∫ q, f q * dxyRaw i j φ q ∂μ| ≤ A := fun φ hφ hφ1 => by
      have h1 : ENNReal.ofReal |∫ q, f q * dxyRaw i j φ q ∂μ| ≤ weakL2Raw N lo hi i j f :=
        le_iSup (fun x : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂μ ≤ 1} =>
          ENNReal.ofReal |∫ q, f q * dxyRaw i j x.1 q ∂μ|) ⟨φ, hφ, hφ1⟩
      exact (ENNReal.ofReal_le_ofReal_iff hA).1 (h1.trans hweak)
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · have hψ0 : ∫ q, ψ q ^ 2 ∂μ = 0 := by
        rw [← norm_toLp_sq_eq_integral hψ_lp]
        change r ^ 2 = 0
        rw [← hr0]; ring
      rw [← hr0, mul_zero]
      by_contra hgt; push Not at hgt
      set I := |∫ q, f q * dxyRaw i j ψ q ∂μ|
      set t := (A + 1) / I
      have ht_pos : 0 < t := div_pos (by linarith) hgt
      have hscale : (∫ q, (t * ψ q) ^ 2 ∂μ) ≤ 1 := by
        have hrew : (fun q => (t * ψ q) ^ 2) = fun q => t ^ 2 * ψ q ^ 2 := funext fun _ => by ring
        rw [hrew, integral_const_mul, hψ0, mul_zero]; exact zero_le_one
      have hbd := hweak_one (fun q => t * ψ q) (isCylTest_smul t hψ) hscale
      have hdxy_t : (fun q => f q * dxyRaw i j (fun p => t * ψ p) q) =
          fun q => t * (f q * dxyRaw i j ψ q) := funext fun q => by rw [hdxy_smul t ψ hψ.1 q]; ring
      rw [hdxy_t, integral_const_mul, abs_mul, abs_of_pos ht_pos] at hbd
      have hcalc : t * I = A + 1 := div_mul_cancel₀ (A + 1) hgt.ne'
      linarith
    · have hnorm1 : (∫ q, (r⁻¹ * ψ q) ^ 2 ∂μ) ≤ 1 := by
        have hrew : (fun q => (r⁻¹ * ψ q) ^ 2) = fun q => (r ^ 2)⁻¹ * ψ q ^ 2 := funext fun _ => by ring
        rw [hrew, integral_const_mul, ← norm_toLp_sq_eq_integral hψ_lp]
        change (r ^ 2)⁻¹ * r ^ 2 ≤ 1
        rw [inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      have hbd := hweak_one (fun q => r⁻¹ * ψ q) (isCylTest_smul r⁻¹ hψ) hnorm1
      have hdxy_r : (fun q => f q * dxyRaw i j (fun p => r⁻¹ * ψ p) q) =
          fun q => r⁻¹ * (f q * dxyRaw i j ψ q) := funext fun q => by rw [hdxy_smul r⁻¹ ψ hψ.1 q]; ring
      rw [hdxy_r, integral_const_mul, abs_mul, abs_of_pos (inv_pos.2 hr_pos)] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd hr_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, mul_comm] at hmul
  -- Step 2: Submodule `V ⊆ Lp ℝ 2 μ` of `IsCylTest` functions and bounded linear functional `Λ : V →L[ℝ] ℝ`
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {g : Lp ℝ 2 μ | ∃ ψ : ℝ × ℝ → ℝ, ∃ hψ : IsCylTest N lo hi ψ, g = (isCylTest_memLp hlo hψ).toLp ψ}
      zero_mem' := ⟨fun _ => 0, isCylTest_zero N lo hi, by
        ext1; filter_upwards [Lp.coeFn_zero ℝ 2 μ, (isCylTest_memLp hlo (isCylTest_zero N lo hi)).coeFn_toLp] with q h1 h2
        rw [h1, h2]; rfl⟩
      add_mem' := by
        rintro g₁ g₂ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, rfl⟩
        refine ⟨fun q => ψ₁ q + ψ₂ q, isCylTest_add hψ₁ hψ₂, ?_⟩
        ext1
        filter_upwards [Lp.coeFn_add ((isCylTest_memLp hlo hψ₁).toLp ψ₁) ((isCylTest_memLp hlo hψ₂).toLp ψ₂),
          (isCylTest_memLp hlo hψ₁).coeFn_toLp,
          (isCylTest_memLp hlo hψ₂).coeFn_toLp, (isCylTest_memLp hlo (isCylTest_add hψ₁ hψ₂)).coeFn_toLp] with q ha h1 h2 h3
        rw [ha, Pi.add_apply, h1, h2, h3]
      smul_mem' := by
        rintro c g ⟨ψ, hψ, rfl⟩
        refine ⟨fun q => c * ψ q, isCylTest_smul c hψ, ?_⟩
        ext1
        filter_upwards [Lp.coeFn_smul c ((isCylTest_memLp hlo hψ).toLp ψ), (isCylTest_memLp hlo hψ).coeFn_toLp,
          (isCylTest_memLp hlo (isCylTest_smul c hψ)).coeFn_toLp] with q hs h1 h2
        rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2] }
  -- Well-definedness: if `toLp ψ₁ = toLp ψ₂`, their integrals against `f` agree!
  have hwell : ∀ (ψ₁ ψ₂ : ℝ × ℝ → ℝ) (hψ₁ : IsCylTest N lo hi ψ₁) (hψ₂ : IsCylTest N lo hi ψ₂),
      (isCylTest_memLp hlo hψ₁).toLp ψ₁ = (isCylTest_memLp hlo hψ₂).toLp ψ₂ →
      ∫ q, f q * dxyRaw i j ψ₁ q ∂μ = ∫ q, f q * dxyRaw i j ψ₂ q ∂μ := by
    intro ψ₁ ψ₂ hψ₁ hψ₂ heq
    have hsub_lp : (isCylTest_memLp hlo (isCylTest_sub hψ₁ hψ₂)).toLp (fun q => ψ₁ q - ψ₂ q) = 0 := by
      ext1
      filter_upwards [(isCylTest_memLp hlo (isCylTest_sub hψ₁ hψ₂)).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 μ, (isCylTest_memLp hlo hψ₁).coeFn_toLp, (isCylTest_memLp hlo hψ₂).coeFn_toLp,
        (Lp.ext_iff.1 heq)] with q hs h0 h1 h2 h12
      rw [hs, h0, Pi.zero_apply, ← h1, ← h2, h12, sub_self]
    have hbd := hpair_bd (fun q => ψ₁ q - ψ₂ q) (isCylTest_sub hψ₁ hψ₂)
    rw [hsub_lp, norm_zero, mul_zero] at hbd
    have h0 : ∫ q, f q * dxyRaw i j (fun p => ψ₁ p - ψ₂ p) q ∂μ = 0 :=
      abs_nonpos_iff.1 hbd
    have hlin : (fun q => f q * dxyRaw i j (fun p => ψ₁ p - ψ₂ p) q) =
        fun q => f q * dxyRaw i j ψ₁ q - f q * dxyRaw i j ψ₂ q := funext fun q => by
      have hsub_eq : (fun p => ψ₁ p - ψ₂ p) = fun p => ψ₁ p + (-1 : ℝ) * ψ₂ p := funext fun _ => by ring
      rw [hsub_eq, dxyRaw_add i j hψ₁.1 (contDiff_const.mul hψ₂.1) q, hdxy_smul (-1) ψ₂ hψ₂.1 q]; ring
    rw [hlin, integral_sub (hf_mul_int ψ₁ hψ₁) (hf_mul_int ψ₂ hψ₂)] at h0
    linarith
  let Λfun : V → ℝ := fun g =>
    (-1 : ℝ) ^ (i + j) * ∫ q, f q * dxyRaw i j g.2.choose q ∂μ
  have hΛ_eval : ∀ (ψ : ℝ × ℝ → ℝ) (hψ : IsCylTest N lo hi ψ),
      Λfun ⟨(isCylTest_memLp hlo hψ).toLp ψ, ⟨ψ, hψ, rfl⟩⟩ =
        (-1 : ℝ) ^ (i + j) * ∫ q, f q * dxyRaw i j ψ q ∂μ := fun ψ hψ => by
    dsimp only [Λfun]
    congr 1
    exact hwell _ ψ (Exists.choose_spec (⟨ψ, hψ, rfl⟩ : ∃ φ, ∃ hφ : IsCylTest N lo hi φ,
      (isCylTest_memLp hlo hψ).toLp ψ = (isCylTest_memLp hlo hφ).toLp φ)).choose
      hψ (Exists.choose_spec (⟨ψ, hψ, rfl⟩ : ∃ φ, ∃ hφ : IsCylTest N lo hi φ,
      (isCylTest_memLp hlo hψ).toLp ψ = (isCylTest_memLp hlo hφ).toLp φ)).choose_spec.symm
  let Λlin : V →ₗ[ℝ] ℝ :=
    { toFun := Λfun
      map_add' := by
        rintro ⟨g₁, ⟨ψ₁, hψ₁, rfl⟩⟩ ⟨g₂, ⟨ψ₂, hψ₂, rfl⟩⟩
        have hsum_eq : (⟨(isCylTest_memLp hlo hψ₁).toLp ψ₁, ⟨ψ₁, hψ₁, rfl⟩⟩ : V) +
            ⟨(isCylTest_memLp hlo hψ₂).toLp ψ₂, ⟨ψ₂, hψ₂, rfl⟩⟩ =
            ⟨(isCylTest_memLp hlo (isCylTest_add hψ₁ hψ₂)).toLp (fun q => ψ₁ q + ψ₂ q),
              ⟨_, isCylTest_add hψ₁ hψ₂, rfl⟩⟩ := by
          apply Subtype.ext; ext1
          filter_upwards [Lp.coeFn_add ((isCylTest_memLp hlo hψ₁).toLp ψ₁) ((isCylTest_memLp hlo hψ₂).toLp ψ₂),
            (isCylTest_memLp hlo hψ₁).coeFn_toLp, (isCylTest_memLp hlo hψ₂).coeFn_toLp,
            (isCylTest_memLp hlo (isCylTest_add hψ₁ hψ₂)).coeFn_toLp] with q ha h1 h2 h3
          change ((↑((isCylTest_memLp hlo hψ₁).toLp ψ₁ + (isCylTest_memLp hlo hψ₂).toLp ψ₂) : ℝ × ℝ → ℝ) q) = _
          rw [ha, Pi.add_apply, h1, h2, h3]
        rw [hsum_eq, hΛ_eval _ (isCylTest_add hψ₁ hψ₂), hΛ_eval ψ₁ hψ₁, hΛ_eval ψ₂ hψ₂]
        have hrew : (fun q => f q * dxyRaw i j (fun p => ψ₁ p + ψ₂ p) q) =
            fun q => f q * dxyRaw i j ψ₁ q + f q * dxyRaw i j ψ₂ q := funext fun q => by
          rw [dxyRaw_add i j hψ₁.1 hψ₂.1 q]; ring
        rw [hrew, integral_add (hf_mul_int ψ₁ hψ₁) (hf_mul_int ψ₂ hψ₂)]; ring
      map_smul' := by
        rintro c ⟨g, ⟨ψ, hψ, rfl⟩⟩
        have hsm_eq : c • (⟨(isCylTest_memLp hlo hψ).toLp ψ, ⟨ψ, hψ, rfl⟩⟩ : V) =
            ⟨(isCylTest_memLp hlo (isCylTest_smul c hψ)).toLp (fun q => c * ψ q),
              ⟨_, isCylTest_smul c hψ, rfl⟩⟩ := by
          apply Subtype.ext; ext1
          filter_upwards [Lp.coeFn_smul c ((isCylTest_memLp hlo hψ).toLp ψ),
            (isCylTest_memLp hlo hψ).coeFn_toLp,
            (isCylTest_memLp hlo (isCylTest_smul c hψ)).coeFn_toLp] with q hs h1 h2
          change ((↑(c • (isCylTest_memLp hlo hψ).toLp ψ) : ℝ × ℝ → ℝ) q) = _
          rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2]
        rw [hsm_eq, hΛ_eval _ (isCylTest_smul c hψ), hΛ_eval ψ hψ]
        have hrew : (fun q => f q * dxyRaw i j (fun p => c * ψ p) q) =
            fun q => c * (f q * dxyRaw i j ψ q) := funext fun q => by rw [hdxy_smul c ψ hψ.1 q]; ring
        rw [hrew, integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
  let Λ : V →L[ℝ] ℝ := Λlin.mkContinuous A fun g => by
    rcases g with ⟨g, ⟨ψ, hψ, rfl⟩⟩
    change |Λfun ⟨(isCylTest_memLp hlo hψ).toLp ψ, ⟨ψ, hψ, rfl⟩⟩| ≤ A * ‖(isCylTest_memLp hlo hψ).toLp ψ‖
    rw [hΛ_eval ψ hψ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hpair_bd ψ hψ
  -- Step 3: Hahn-Banach extension + Riesz representation on `Lp ℝ 2 μ`!
  obtain ⟨Λext, hΛext_eq, hΛext_norm⟩ := exists_extension_norm_eq V Λ
  have hΛ_norm_le : ‖Λ‖ ≤ A := LinearMap.mkContinuous_norm_le Λlin hA _
  let w : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm Λext
  refine ⟨w, ?_, ?_⟩
  · have hwn : ‖w‖ = ‖Λext‖ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm.norm_map Λext
    rw [hwn, hΛext_norm]; exact hΛ_norm_le
  · intro ψ hψ
    have hψ_lp := isCylTest_memLp hlo hψ
    have h1 : ⟪w, hψ_lp.toLp ψ⟫ = Λext (hψ_lp.toLp ψ) := by
      dsimp only [w]
      exact congrArg (fun L : Lp ℝ 2 μ →L[ℝ] ℝ => L (hψ_lp.toLp ψ))
        ((InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).apply_symm_apply Λext)
    have h2 : Λext (hψ_lp.toLp ψ) = Λ ⟨hψ_lp.toLp ψ, ⟨ψ, hψ, rfl⟩⟩ := hΛext_eq ⟨hψ_lp.toLp ψ, ⟨ψ, hψ, rfl⟩⟩
    rw [← inner_L2_eq_integral w hψ_lp, h1, h2]
    change _ = (-1 : ℝ) ^ (i + j) * Λfun ⟨hψ_lp.toLp ψ, ⟨ψ, hψ, rfl⟩⟩
    rw [hΛ_eval ψ hψ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-! ### 3. Classical mixed derivatives of `ContDiffOn` functions give `HasWeakDxy` -/

/-- Classical mixed partial derivative `∂_x^i ∂_y^j f` on `univ ×ˢ symE lo hi`.
Note: places `j` copies of `(0, 1)` before `i` copies of `(1, 0)` so that both `∂_y`
(for all `i, j`) and `∂_x` (at `j = 0`) match `iteratedFDerivWithin_succ_apply_left` directly. -/
def dxyWithinRaw (lo hi : ℝ) (i j : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi) q
    (fun k : Fin (i + j) => if k.1 < j then (0, 1) else (1, 0))

private lemma uniqueDiffOn_univ_prod_symE {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
  rw [symE_eq_union hlo]
  exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right))

lemma continuousOn_dxyWithinRaw {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i + j : ℕ) f (univ ×ˢ symE lo hi)) :
    ContinuousOn (dxyWithinRaw lo hi i j f) (univ ×ˢ symE lo hi) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
    (fun k => if k.1 < j then (0, 1) else (1, 0))).continuous.comp_continuousOn
    (hf.continuousOn_iteratedFDerivWithin le_rfl (uniqueDiffOn_univ_prod_symE hlo hlt))

lemma abs_dxyWithinRaw_le_norm_iteratedFDerivWithin (lo hi : ℝ) (i j : ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    |dxyWithinRaw lo hi i j f q| ≤ ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi) q‖ := by
  rw [← Real.norm_eq_abs, dxyWithinRaw]
  calc ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi) q
        (fun k => if k.1 < j then ((0 : ℝ), (1 : ℝ)) else (1, 0))‖
      ≤ ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi) q‖ *
          ∏ k : Fin (i + j), ‖if k.1 < j then ((0 : ℝ), (1 : ℝ)) else (1, 0)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi) q‖ := by
        have h1 : ∀ k : Fin (i + j), ‖if k.1 < j then ((0 : ℝ), (1 : ℝ)) else (1, 0)‖ = 1 := fun k => by
          split_ifs <;> simp [Prod.norm_def]
        simp [h1]

lemma dxyWithinRaw_perX {N lo hi : ℝ} {i j : ℕ}
    {f : ℝ × ℝ → ℝ} (hper : PerXRaw N f) :
    PerXRaw N (dxyWithinRaw lo hi i j f) := by
  intro q
  dsimp only [dxyWithinRaw]
  have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := i + j) (f := f)
    (s := (univ : Set ℝ) ×ˢ symE lo hi) (a := (2 * π * N, (0 : ℝ))) (x := q)
  have hset : ((2 * π * N, (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ symE lo hi)) = (univ : Set ℝ) ×ˢ symE lo hi := by
    ext w; constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact ⟨mem_univ _, by simpa using hv⟩
    · rintro ⟨_, hw⟩; exact ⟨(w.1 - 2 * π * N, w.2), ⟨mem_univ _, hw⟩, by ext <;> simp⟩
  have hfn : (fun w : ℝ × ℝ => f (w + (2 * π * N, (0 : ℝ)))) = f := funext fun w => by
    change f (w.1 + 2 * π * N, w.2 + 0) = f w; rw [add_zero]; exact hper w
  rw [hset, hfn] at hcomp
  have hpt : q + (2 * π * N, (0 : ℝ)) = (q.1 + 2 * π * N, q.2) := by ext <;> simp
  rw [hpt] at hcomp
  rw [hcomp]

/-- One-step vertical derivative identity for `dxyWithinRaw`. -/
private lemma hasDerivWithinAt_dxyWithinRaw_y {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i + (j + 1) : ℕ) f (univ ×ˢ symE lo hi))
    (x : ℝ) :
    (∀ y ∈ Icc lo hi, HasDerivWithinAt (fun t => dxyWithinRaw lo hi i j f (x, t))
      (dxyWithinRaw lo hi i (j + 1) f (x, y)) (Icc lo hi) y) ∧
    (∀ y ∈ Icc (-hi) (-lo), HasDerivWithinAt (fun t => dxyWithinRaw lo hi i j f (x, t))
      (dxyWithinRaw lo hi i (j + 1) f (x, y)) (Icc (-hi) (-lo)) y) := by
  have huE := uniqueDiffOn_univ_prod_symE hlo hlt
  have hdiff_n : DifferentiableOn ℝ (iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi))
      (univ ×ˢ symE lo hi) :=
    hf.differentiableOn_iteratedFDerivWithin (by norm_cast; omega) huE
  have hstep : ∀ (I : Set ℝ), I ⊆ symE lo hi → ∀ y ∈ I,
      HasDerivWithinAt (fun t => dxyWithinRaw lo hi i j f (x, t))
        (dxyWithinRaw lo hi i (j + 1) f (x, y)) I y := fun I hI y hy => by
    let v : Fin (i + j) → ℝ × ℝ := fun k => if k.1 < j then (0, 1) else (1, 0)
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ v
    have hfd : HasFDerivWithinAt (dxyWithinRaw lo hi i j f)
        (L.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi))
          (univ ×ˢ symE lo hi) (x, y))) (univ ×ˢ symE lo hi) (x, y) :=
      L.hasFDerivAt.comp_hasFDerivWithinAt (x, y) (hdiff_n (x, y) ⟨mem_univ _, hI hy⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) I y :=
      (hasDerivWithinAt_const y I x).prodMk (hasDerivWithinAt_id y I)
    have hcomp := hfd.comp_hasDerivWithinAt y hline fun t ht => ⟨mem_univ _, hI ht⟩
    have hval : (L.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi))
        (univ ×ˢ symE lo hi) (x, y))) ((0 : ℝ), (1 : ℝ)) = dxyWithinRaw lo hi i (j + 1) f (x, y) := by
      change (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ symE lo hi))
        (univ ×ˢ symE lo hi) (x, y) ((0 : ℝ), (1 : ℝ))) v = _
      have hsucc := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (n := i + j) (f := f)
        (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := (x, y))
        (fun k : Fin (i + j + 1) => if k.1 < j + 1 then ((0 : ℝ), (1 : ℝ)) else (1, 0))
      have h0 : (if (0 : Fin (i + j + 1)).1 < j + 1 then ((0 : ℝ), (1 : ℝ)) else (1, 0)) = (0, 1) := by
        simp
      have htail : Fin.tail (fun k : Fin (i + j + 1) => if k.1 < j + 1 then ((0 : ℝ), (1 : ℝ)) else (1, 0)) = v := by
        ext k <;> simp [Fin.tail, v]
      rw [h0, htail] at hsucc
      exact hsucc.symm
    rwa [hval] at hcomp
  exact ⟨hstep (Icc lo hi) (fun y hy => by rw [symE_eq_union hlo]; exact Or.inr hy),
    hstep (Icc (-hi) (-lo)) (fun y hy => by rw [symE_eq_union hlo]; exact Or.inl hy)⟩

/-- One-step horizontal derivative identity for `dxyWithinRaw` (at `j = 0`). -/
private lemma hasDerivAt_dxyWithinRaw_x {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {i : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i + 1 : ℕ) f (univ ×ˢ symE lo hi))
    {y : ℝ} (hy : y ∈ symE lo hi) (x : ℝ) :
    HasDerivAt (fun t => dxyWithinRaw lo hi i 0 f (t, y))
      (dxyWithinRaw lo hi (i + 1) 0 f (x, y)) x := by
  have huE := uniqueDiffOn_univ_prod_symE hlo hlt
  have hdiff_n : DifferentiableOn ℝ (iteratedFDerivWithin ℝ (i + 0) f (univ ×ˢ symE lo hi))
      (univ ×ˢ symE lo hi) :=
    hf.differentiableOn_iteratedFDerivWithin (by norm_cast; omega) huE
  let v : Fin (i + 0) → ℝ × ℝ := fun k => if k.1 < 0 then (0, 1) else (1, 0)
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + 0) => ℝ × ℝ) ℝ v
  have hfd : HasFDerivWithinAt (dxyWithinRaw lo hi i 0 f)
      (L.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + 0) f (univ ×ˢ symE lo hi))
        (univ ×ˢ symE lo hi) (x, y))) (univ ×ˢ symE lo hi) (x, y) :=
    L.hasFDerivAt.comp_hasFDerivWithinAt (x, y) (hdiff_n (x, y) ⟨mem_univ _, hy⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) univ x :=
    (hasDerivWithinAt_id x univ).prodMk (hasDerivWithinAt_const x univ y)
  have hcomp : HasDerivWithinAt (fun t => dxyWithinRaw lo hi i 0 f (t, y))
      ((L.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + 0) f (univ ×ˢ symE lo hi))
        (univ ×ˢ symE lo hi) (x, y))) ((1 : ℝ), (0 : ℝ))) univ x := by
    simpa [Function.comp_def] using
      HasFDerivWithinAt.comp_hasDerivWithinAt x hfd hline (fun t _ => Set.mk_mem_prod (mem_univ t) hy)
  have hcomp' := hcomp.hasDerivAt Filter.univ_mem
  have hval : (L.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ (i + 0) f (univ ×ˢ symE lo hi))
      (univ ×ˢ symE lo hi) (x, y))) ((1 : ℝ), (0 : ℝ)) = dxyWithinRaw lo hi (i + 1) 0 f (x, y) := by
    change (fderivWithin ℝ (iteratedFDerivWithin ℝ i f (univ ×ˢ symE lo hi))
      (univ ×ˢ symE lo hi) (x, y) ((1 : ℝ), (0 : ℝ))) v = _
    have hsucc := iteratedFDerivWithin_succ_apply_left (𝕜 := ℝ) (n := i) (f := f)
      (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := (x, y))
      (fun k : Fin (i + 1) => if k.1 < 0 then ((0 : ℝ), (1 : ℝ)) else (1, 0))
    have h0 : (if (0 : Fin (i + 1)).1 < 0 then ((0 : ℝ), (1 : ℝ)) else (1, 0)) = (1, 0) := by
      simp
    have htail : Fin.tail (fun k : Fin (i + 1) => if k.1 < 0 then ((0 : ℝ), (1 : ℝ)) else (1, 0)) = v := by
      ext k <;> simp [Fin.tail, v]
    rw [h0, htail] at hsucc
    exact hsucc.symm
  rwa [hval] at hcomp'

/-- Classical IBP on `ℝ / (2πNℤ) × symE lo hi`: any `PerXRaw N` function `ContDiffOn ℝ (i + j)`
on `univ ×ˢ symE lo hi` has strong weak derivative `dxyWithinRaw lo hi i j f`. -/
theorem hasWeakDxy_of_contDiffOn {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {f : ℝ × ℝ → ℝ} (hper : PerXRaw N f) :
    ∀ (i j : ℕ), ContDiffOn ℝ (i + j : ℕ) f (univ ×ˢ symE lo hi) →
      ∃ hmem : MemLp (dxyWithinRaw lo hi i j f) 2 (cylMeas N lo hi),
        HasWeakDxy N lo hi i j f (hmem.toLp _) := by
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hmem_of_cont : ∀ {g : ℝ × ℝ → ℝ}, ContinuousOn g (univ ×ˢ symE lo hi) →
      MemLp g 2 (cylMeas N lo hi) := fun {g} hg => by
    have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas_eq]
    refine (memLp_two_iff_integrable_sq ((hg.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo)))).2 ?_
    exact (((hg.pow 2).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  -- First prove the `j = 0` case by induction on `i`
  have hbase : ∀ i : ℕ, ContDiffOn ℝ (i + 0 : ℕ) f (univ ×ˢ symE lo hi) →
      ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
        ∫ q, f q * dxyRaw i 0 ψ q ∂(cylMeas N lo hi) =
          (-1 : ℝ) ^ i * ∫ q, dxyWithinRaw lo hi i 0 f q * ψ q ∂(cylMeas N lo hi) := by
    intro i
    induction i with
    | zero =>
      intro _ ψ _
      simp only [pow_zero, one_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp [dxyRaw_zero_zero, dxyWithinRaw]
    | succ i ih =>
      intro hf ψ hψ
      have hfi : ContDiffOn ℝ (i + 0 : ℕ) f (univ ×ˢ symE lo hi) :=
        hf.of_le (by norm_cast; omega)
      have hψx := isCylTest_deriv_x hψ
      have hstep_ψ : ∀ q, dxyRaw (i + 1) 0 ψ q = dxyRaw i 0 (fun p => deriv (fun t => ψ (t, p.2)) p.1) q :=
        fun q => dxyRaw_succ_x i hψ.1 q
      simp_rw [hstep_ψ]
      rw [ih hfi _ hψx]
      have hcont_i := continuousOn_dxyWithinRaw hlo hlt hfi
      have hcont_s := continuousOn_dxyWithinRaw hlo hlt hf
      have hint_l : Integrable (fun q => dxyWithinRaw lo hi i 0 f q * deriv (fun t => ψ (t, q.2)) q.1) (cylMeas N lo hi) := by
        rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (((hcont_i.mono (prod_mono (subset_univ _) subset_rfl)).mul hψx.1.continuous.continuousOn).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint_r : Integrable (fun q => dxyWithinRaw lo hi (i + 1) 0 f q * ψ q) (cylMeas N lo hi) := by
        rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (((hcont_s.mono (prod_mono (subset_univ _) subset_rfl)).mul hψ.1.continuous.continuousOn).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [cylMeas, integral_prod_symm _ hint_l, integral_prod_symm _ hint_r]
      have hx_ibp : ∀ y ∈ symE lo hi,
          (∫ x in Ioc (0 : ℝ) (2 * π * N), dxyWithinRaw lo hi i 0 f (x, y) * deriv (fun t => ψ (t, y)) x) =
          -(∫ x in Ioc (0 : ℝ) (2 * π * N), dxyWithinRaw lo hi (i + 1) 0 f (x, y) * ψ (x, y)) := fun y hy => by
        rw [← intervalIntegral.integral_of_le h2πN, ← intervalIntegral.integral_of_le h2πN]
        have hper_i := dxyWithinRaw_perX (lo := lo) (hi := hi) (i := i) (j := 0) hper (0, y)
        rw [zero_add] at hper_i
        exact ibp_per_one (N := N) (u := fun x => dxyWithinRaw lo hi i 0 f (x, y))
          (u' := fun x => dxyWithinRaw lo hi (i + 1) 0 f (x, y)) (φ := fun x => ψ (x, y))
          (fun x => hasDerivAt_dxyWithinRaw_x hlo hlt hf hy x)
          (hcont_s.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hy⟩)
          hper_i (hψ.1.comp (contDiff_id.prodMk contDiff_const)) (by simpa using hψ.2.1 (0, y))
      rw [setIntegral_congr_fun (measurableSet_symE hlo) hx_ibp, integral_neg]
      rw [pow_succ]; ring
  -- Now prove for general `(i, j)` by induction on `j`!
  intro i j
  induction j with
  | zero =>
    intro hf
    refine ⟨hmem_of_cont (continuousOn_dxyWithinRaw hlo hlt hf), fun ψ hψ => ?_⟩
    rw [hbase i hf ψ hψ, add_zero]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [(hmem_of_cont (continuousOn_dxyWithinRaw hlo hlt hf)).coeFn_toLp] with q hq
    rw [hq]
  | succ j ih =>
    intro hf
    have hfj : ContDiffOn ℝ (i + j : ℕ) f (univ ×ˢ symE lo hi) :=
      hf.of_le (by norm_cast; omega)
    obtain ⟨hmem_j, hw_j⟩ := ih hfj
    have hmem_s := hmem_of_cont (continuousOn_dxyWithinRaw hlo hlt hf)
    refine ⟨hmem_s, fun ψ hψ => ?_⟩
    have hψy := isCylTest_deriv_y hψ
    have hstep_ψ : ∀ q, dxyRaw i (j + 1) ψ q = dxyRaw i j (fun p => deriv (fun t => ψ (p.1, t)) p.2) q :=
      fun q => dxyRaw_succ_y i j hψ.1 q
    simp_rw [hstep_ψ]
    rw [hw_j _ hψy]
    have hcont_j := continuousOn_dxyWithinRaw hlo hlt hfj
    have hcont_s := continuousOn_dxyWithinRaw hlo hlt hf
    have heq_l : (∫ q, (hmem_j.toLp _ : ℝ × ℝ → ℝ) q * deriv (fun t => ψ (q.1, t)) q.2 ∂(cylMeas N lo hi)) =
        ∫ q, dxyWithinRaw lo hi i j f q * deriv (fun t => ψ (q.1, t)) q.2 ∂(cylMeas N lo hi) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_j.coeFn_toLp] with q hq; rw [hq]
    have heq_r : (∫ q, (hmem_s.toLp _ : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        ∫ q, dxyWithinRaw lo hi i (j + 1) f q * ψ q ∂(cylMeas N lo hi) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem_s.coeFn_toLp] with q hq; rw [hq]
    rw [heq_l, heq_r]
    have hint_l : Integrable (fun q => dxyWithinRaw lo hi i j f q * deriv (fun t => ψ (q.1, t)) q.2) (cylMeas N lo hi) := by
      rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (((hcont_j.mono (prod_mono (subset_univ _) subset_rfl)).mul hψy.1.continuous.continuousOn).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hint_r : Integrable (fun q => dxyWithinRaw lo hi i (j + 1) f q * ψ q) (cylMeas N lo hi) := by
      rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (((hcont_s.mono (prod_mono (subset_univ _) subset_rfl)).mul hψ.1.continuous.continuousOn).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    rw [cylMeas, integral_prod _ hint_l, integral_prod _ hint_r]
    -- Vertical 1D IBP on `symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi` using `ψ = 0` at `±lo, ±hi`!
    have hy_ibp : ∀ x : ℝ,
        (∫ y in symE lo hi, dxyWithinRaw lo hi i j f (x, y) * deriv (fun t => ψ (x, t)) y) =
        -(∫ y in symE lo hi, dxyWithinRaw lo hi i (j + 1) f (x, y) * ψ (x, y)) := fun x => by
      obtain ⟨δ, hδ, hsupp⟩ := hψ.2.2
      have hψ_end : ψ (x, lo) = 0 ∧ ψ (x, hi) = 0 ∧ ψ (x, -lo) = 0 ∧ ψ (x, -hi) = 0 := by
        refine ⟨hsupp (x, lo) (Or.inl (by rw [abs_of_pos hlo]; linarith)),
          hsupp (x, hi) (Or.inr (by rw [abs_of_pos (hlo.trans hlt)]; linarith)),
          hsupp (x, -lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]; linarith)),
          hsupp (x, -hi) (Or.inr (by rw [abs_neg, abs_of_pos (hlo.trans hlt)]; linarith))⟩
      have hbranch : ∀ a b : ℝ, a < b → Icc a b ⊆ symE lo hi → ψ (x, a) = 0 → ψ (x, b) = 0 →
          (∀ y ∈ Icc a b, HasDerivWithinAt (fun t => dxyWithinRaw lo hi i j f (x, t))
            (dxyWithinRaw lo hi i (j + 1) f (x, y)) (Icc a b) y) →
          (∫ y in Icc a b, dxyWithinRaw lo hi i j f (x, y) * deriv (fun t => ψ (x, t)) y) =
          -(∫ y in Icc a b, dxyWithinRaw lo hi i (j + 1) f (x, y) * ψ (x, y)) := by
        intro a b hab hsub hψa hψb hder
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
        have hu' : ContinuousOn (fun y => dxyWithinRaw lo hi i (j + 1) f (x, y)) (Icc a b) :=
          hcont_s.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨mem_univ _, hsub hy⟩
        have hv' : ContinuousOn (fun y => deriv (fun t => ψ (x, t)) y) (Icc a b) :=
          (hψy.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        have hftc := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
          (u := fun y => dxyWithinRaw lo hi i j f (x, y))
          (u' := fun y => dxyWithinRaw lo hi i (j + 1) f (x, y))
          (v := fun y => ψ (x, y))
          (v' := fun y => deriv (fun t => ψ (x, t)) y)
          (by rw [uIcc_of_le hab.le]; exact hder)
          (fun y _ => ((hψ.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt.hasDerivWithinAt)
          (hu'.intervalIntegrable_of_Icc hab.le) (hv'.intervalIntegrable_of_Icc hab.le)
        rw [hψa, hψb, mul_zero, mul_zero, sub_self] at hftc
        linarith
      have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
        Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
      have hd_both := hasDerivWithinAt_dxyWithinRaw_y hlo hlt hf x
      have hint1 : IntegrableOn (fun y => dxyWithinRaw lo hi i j f (x, y) * deriv (fun t => ψ (x, t)) y)
          (Icc (-hi) (-lo)) volume :=
        ((hcont_j.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
            ⟨mem_univ _, by rw [symE_eq_union hlo]; exact Or.inl hy⟩).mul
          (hψy.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
      have hint2 : IntegrableOn (fun y => dxyWithinRaw lo hi i j f (x, y) * deriv (fun t => ψ (x, t)) y)
          (Icc lo hi) volume :=
        ((hcont_j.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
            ⟨mem_univ _, by rw [symE_eq_union hlo]; exact Or.inr hy⟩).mul
          (hψy.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
      have hint3 : IntegrableOn (fun y => dxyWithinRaw lo hi i (j + 1) f (x, y) * ψ (x, y))
          (Icc (-hi) (-lo)) volume :=
        ((hcont_s.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
            ⟨mem_univ _, by rw [symE_eq_union hlo]; exact Or.inl hy⟩).mul
          (hψ.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
      have hint4 : IntegrableOn (fun y => dxyWithinRaw lo hi i (j + 1) f (x, y) * ψ (x, y))
          (Icc lo hi) volume :=
        ((hcont_s.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
            ⟨mem_univ _, by rw [symE_eq_union hlo]; exact Or.inr hy⟩).mul
          (hψ.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
      rw [symE_eq_union hlo, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
        setIntegral_union hdisj measurableSet_Icc hint3 hint4,
        hbranch (-hi) (-lo) (by linarith) (fun y hy => by rw [symE_eq_union hlo]; exact Or.inl hy) hψ_end.2.2.2 hψ_end.2.2.1 hd_both.2,
        hbranch lo hi hlt (fun y hy => by rw [symE_eq_union hlo]; exact Or.inr hy) hψ_end.1 hψ_end.2.1 hd_both.1]
      ring
    simp_rw [hy_ibp]
    rw [integral_neg, show i + (j + 1) = (i + j) + 1 by omega, pow_succ]; ring

end SQG.Cyl
