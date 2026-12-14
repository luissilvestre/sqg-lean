/-
Complete Banach space `CylHmSub N P m` for `H^m` on the `2π N`-periodic strip cylinder,
together with discrete-domain sup-norm Banach spaces `Disc α →ᵇ E` (`ℓ^∞(α, E)`).

All results here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`),
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.

Key exports:
1. `Disc α` (`DiscreteTopology`): turns Mathlib's `BoundedContinuousFunction (Disc α) E` into the
   complete Banach space `ℓ^∞(α, E)` of all bounded functions `α → E` with sup-norm.
2. `ae_eq_zero_of_integral_mul_isCylTest_eq_zero`: density of `IsCylTest` in `L¹` duality.
3. `CylHmSub N P m`: closed linear subspace of `PiLp 2 (fun _ : DIdx m => Lp ℝ 2 (cylMeas N P.lo P.hi))`
   carrying exact `H^m` isometric norm (`HmLe N P m (w_0) A ↔ ‖w‖ ≤ A`), `CompleteSpace`,
   canonical `ofFn` / `rep` maps, closedness of higher-order `H^{m'}` balls, and closedness of `OddGraph`.
-/
import Sqg.Strip.NonlinClose.SobolevRep
import Sqg.Strip.Cyl.StrongDeriv
import Sqg.Strip.Nonlinear.HmCalc
import Mathlib.Topology.ContinuousMap.Bounded.Normed

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. Discrete-domain sup-norm Banach space `Disc α →ᵇ E` (`ℓ^∞(α, E)`) -/

/-- Wrapper equipping any type `α` with the discrete topology, so `Disc α →ᵇ E` is the
complete Banach space `ℓ^∞(α, E)` of all bounded maps `α → E` with the supremum norm. -/
structure Disc (α : Type*) where
  val : α

instance {α : Type*} : TopologicalSpace (Disc α) := ⊥

instance {α : Type*} : DiscreteTopology (Disc α) := ⟨rfl⟩

/-- Construct an element of `Disc α →ᵇ E` from any bounded map `f : α → E`. -/
def discMk {α E : Type*} [NormedAddCommGroup E] (f : α → E) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C) :
    BoundedContinuousFunction (Disc α) E :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => f x.val, continuous_of_discreteTopology⟩ (2 * C)
    fun x y => by
      calc dist (f x.val) (f y.val) ≤ ‖f x.val‖ + ‖f y.val‖ := by
            rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ C + C := add_le_add (hC x.val) (hC y.val)
        _ = 2 * C := by ring

lemma discMk_apply {α E : Type*} [NormedAddCommGroup E] (f : α → E) (C : ℝ) (hC : ∀ a, ‖f a‖ ≤ C)
    (a : α) : discMk f C hC ⟨a⟩ = f a := rfl

lemma disc_norm_le_iff {α E : Type*} [NormedAddCommGroup E]
    (F : BoundedContinuousFunction (Disc α) E) {C : ℝ} (hC : 0 ≤ C) :
    ‖F‖ ≤ C ↔ ∀ a : α, ‖F ⟨a⟩‖ ≤ C := by
  rw [BoundedContinuousFunction.norm_le hC]
  exact ⟨fun h a => h ⟨a⟩, fun h ⟨a⟩ => h a⟩

lemma disc_tendsto_iff {α E : Type*} [NormedAddCommGroup E]
    {Fn : ℕ → BoundedContinuousFunction (Disc α) E}
    {F : BoundedContinuousFunction (Disc α) E} :
    Tendsto Fn atTop (𝓝 F) ↔ ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ a : α, ‖Fn n ⟨a⟩ - F ⟨a⟩‖ ≤ ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, fun n hn a => ?_⟩
    have hlt := hn₀ n hn
    rw [dist_eq_norm] at hlt
    exact (BoundedContinuousFunction.norm_coe_le_norm (Fn n - F) ⟨a⟩).trans hlt.le
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h (ε / 2) (by linarith)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖Fn n - F‖ ≤ ε / 2 := (disc_norm_le_iff (Fn n - F) (by linarith)).2 (hn₀ n hn)
    linarith

/-! ### 2. Density of `IsCylTest` in `L¹` duality -/

/-- If `h ∈ L¹(cylMeas N lo hi)` satisfies `∫ h * ψ = 0` for every cylinder test function `ψ`,
then `h =ᵐ[cylMeas N lo hi] 0`. -/
theorem ae_eq_zero_of_integral_mul_isCylTest_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {h : ℝ × ℝ → ℝ}
    (hh_int : Integrable h (cylMeas (N : ℝ) lo hi))
    (horth : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest (N : ℝ) lo hi ψ →
      ∫ q, h q * ψ q ∂(cylMeas (N : ℝ) lo hi) = 0) :
    h =ᵐ[cylMeas (N : ℝ) lo hi] 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  -- Open vertical interior `V = (-hi, -lo) ∪ (lo, hi)` has the same Lebesgue measure as `symE lo hi`.
  let V : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
  have hV_open : IsOpen V := isOpen_Ioo.union isOpen_Ioo
  have hE_ae_V : (symE lo hi : Set ℝ) =ᵐ[volume] V := by
    have hE : symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := symE_eq_union hlo
    rw [hE]
    exact Ioo_ae_eq_Icc.symm.union Ioo_ae_eq_Icc.symm
  -- Helper: any smooth compactly supported `χ` with `tsupport χ ⊆ V` yields an `IsCylTest` function
  -- `ψ(x, y) = w(x) * χ(y)` for every smooth `2πN`-periodic `w`.
  have htest_sep : ∀ (w χ : ℝ → ℝ), ContDiff ℝ ∞ w → (∀ x, w (x + 2 * π * N) = w x) →
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
      IsCylTest (N : ℝ) lo hi (fun q => w q.1 * χ q.2) := fun w χ hw_cd hw_per hχ_cd hχ_comp hχ_sub => by
    refine ⟨(hw_cd.comp contDiff_fst).mul (hχ_cd.comp contDiff_snd),
      fun q => by dsimp only; rw [hw_per q.1], ?_⟩
    -- Compact `tsupport χ ⊆ V` stays bounded away from `±lo` and `±hi`.
    by_cases hemp : (tsupport χ).Nonempty
    · have hcont_dist : Continuous (fun y : ℝ => min (|y| - lo) (hi - |y|)) :=
        (continuous_abs.sub continuous_const).min (continuous_const.sub continuous_abs)
      obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hχ_comp.exists_isMinOn hemp hcont_dist.continuousOn
      have hy₀_pos : 0 < min (|y₀| - lo) (hi - |y₀|) := by
        rcases hχ_sub hy₀_mem with h1 | h2
        · have habs : |y₀| = -y₀ := abs_of_neg (by linarith [h1.2])
          rw [habs]; exact lt_min (by linarith [h1.2]) (by linarith [h1.1])
        · have habs : |y₀| = y₀ := abs_of_pos (by linarith [h2.1])
          rw [habs]; exact lt_min (by linarith [h2.1]) (by linarith [h2.2])
      refine ⟨min (|y₀| - lo) (hi - |y₀|) / 2, by linarith, fun q hq => ?_⟩
      have hχ0 : χ q.2 = 0 := by
        by_contra hne
        have hmem : q.2 ∈ tsupport χ := subset_tsupport χ hne
        have hle : min (|y₀| - lo) (hi - |y₀|) ≤ min (|q.2| - lo) (hi - |q.2|) := hy₀_min hmem
        rcases hq with h1 | h2
        · have : min (|q.2| - lo) (hi - |q.2|) ≤ |q.2| - lo := min_le_left _ _
          linarith
        · have : min (|q.2| - lo) (hi - |q.2|) ≤ hi - |q.2| := min_le_right _ _
          linarith
      simp [hχ0]
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine ⟨1, zero_lt_one, fun q _ => ?_⟩
      have hχ0 : χ q.2 = 0 := by
        by_contra hne; have : q.2 ∈ tsupport χ := subset_tsupport χ hne; rw [hemp] at this; exact this
      simp [hχ0]
  -- Helper: if `∫ y in symE lo hi, χ y * (∫ x in 0..2πN, h(x, y) * w(x)) = 0` for all smooth compactly
  -- supported `χ` with `tsupport χ ⊆ V`, then `g =ᵐ[volume.restrict (symE lo hi)] 0`.
  have hmode_zero : ∀ (w : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ w → (∀ x, w (x + 2 * π * N) = w x) →
      (fun y => c * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * w x) =ᵐ[volume.restrict (symE lo hi)] 0 := by
    intro w c hw_cd hw_per
    let g : ℝ → ℝ := fun y => c * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * w x
    have hw_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |w x| ≤ M := by
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h2πN.le) hw_cd.continuous.abs.continuousOn
      refine ⟨max 0 |w x₀|, le_max_left _ _, fun x => ?_⟩
      let x' := toIocMod h2πN 0 x
      have hx'_mem : x' ∈ Icc (0 : ℝ) (2 * π * N) :=
        Ioc_subset_Icc_self (by simpa using toIocMod_mem_Ioc h2πN 0 x)
      have hwx : w x = w x' := by
        have hp : Function.Periodic w (2 * π * N) := hw_per
        have hmod := toIocMod_add_toIocDiv_zsmul h2πN 0 x
        rw [zsmul_eq_mul] at hmod
        have heq : x' = x + ((-toIocDiv h2πN 0 x : ℤ) : ℝ) * (2 * π * N) := by
          dsimp only [x']; push_cast; linarith
        rw [heq, hp.int_mul]
      rw [hwx]; exact (hx₀ hx'_mem).trans (le_max_right _ _)
    obtain ⟨Mw, hMw_nn, hMw⟩ := hw_bdd
    have hhw_int : Integrable (fun q : ℝ × ℝ => h q * w q.1) (cylMeas (N : ℝ) lo hi) := by
      refine (hh_int.norm.mul_const Mw).mono'
        (hh_int.aestronglyMeasurable.mul (hw_cd.continuous.comp continuous_fst).aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hMw q.1) (abs_nonneg _)
    have hg_intE : IntegrableOn g (symE lo hi) volume := by
      have h1 : Integrable (fun y => ∫ x in Ioc (0 : ℝ) (2 * π * N), h (x, y) * w x)
          (volume.restrict (symE lo hi)) := hhw_int.integral_prod_right
      have h2 := h1.const_mul c
      refine h2.congr (Eventually.of_forall fun y => ?_)
      dsimp only [g]; rw [intervalIntegral.integral_of_le h2πN.le]
    have hg_intV : IntegrableOn g V volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set hE_ae_V]; exact hg_intE
    have hg_aeV : g =ᵐ[volume.restrict V] 0 := by
      refine (ae_restrict_iff' hV_open.measurableSet).2 ?_
      refine hV_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hg_intV.locallyIntegrableOn ?_
      intro χ hχ_cd hχ_comp hχ_sub
      have hψ_test := htest_sep w χ hw_cd hw_per hχ_cd hχ_comp hχ_sub
      have hψ_0 : ∫ q, h q * (w q.1 * χ q.2) ∂(cylMeas (N : ℝ) lo hi) = 0 := horth _ hψ_test
      have hχ_bdd : ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ y, |χ y| ≤ Mχ := by
        obtain ⟨M, hM⟩ := hχ_cd.continuous.bounded_above_of_compact_support hχ_comp
        exact ⟨max 0 M, le_max_left _ _, fun y => (Real.norm_eq_abs _ ▸ hM y).trans (le_max_right _ _)⟩
      obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hχ_bdd
      have hprod_int : Integrable (fun q : ℝ × ℝ => h q * (w q.1 * χ q.2)) (cylMeas (N : ℝ) lo hi) := by
        refine (hhw_int.norm.mul_const Mχ).mono'
          (hh_int.aestronglyMeasurable.mul
            ((hw_cd.continuous.comp continuous_fst).mul (hχ_cd.continuous.comp continuous_snd)).aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMχ q.2) (abs_nonneg _)
      have hfub : ∫ q, h q * (w q.1 * χ q.2) ∂(cylMeas (N : ℝ) lo hi) =
          ∫ y in symE lo hi, χ y * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * w x := by
        rw [cylMeas, integral_prod_symm _ hprod_int]
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
        rw [intervalIntegral.integral_of_le h2πN.le, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
      rw [hfub] at hψ_0
      have hres : ∫ y in V, χ y • g y = 0 := by
        rw [← Measure.restrict_congr_set hE_ae_V]
        have heq : (fun y => χ y • g y) = fun y => c * (χ y * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * w x) := by
          ext y; dsimp only [g, smul_eq_mul]; ring
        rw [heq, integral_const_mul, hψ_0, mul_zero]
      -- `∫ y, χ y • g y = ∫ y in V, χ y • g y = 0` since `tsupport χ ⊆ V`
      have hzero_out : ∀ y, y ∉ V → χ y • g y = 0 := fun y hy => by
        have hχ0 : χ y = 0 := by by_contra hne; exact hy (hχ_sub (subset_tsupport χ hne))
        simp [hχ0]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
      exact hres
    rwa [Measure.restrict_congr_set hE_ae_V]
  -- Apply `ae_eq_zero_of_cylModes_ae_zero`!
  refine ae_eq_zero_of_cylModes_ae_zero hN hlo hlt hh_int ?_ ?_
  · have h0 := hmode_zero (fun _ => 1) (2 * π * (N : ℝ))⁻¹ contDiff_const (fun _ => rfl)
    refine h0.mono fun y hy => ?_
    change (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) = 0
    simpa only [mul_one, Pi.zero_apply] using hy
  · intro n _
    refine ⟨?_, ?_⟩
    · exact hmode_zero (fun x => cos ((n : ℝ) * x / N)) (π * (N : ℝ))⁻¹
        (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _))
        (fun x => by
          have : (n : ℝ) * (x + 2 * π * N) / N = (n : ℝ) * x / N + ((n : ℤ) : ℝ) * (2 * π) := by
            push_cast; field_simp [hNpos.ne']
          rw [this, Real.cos_add_int_mul_two_pi])
    · exact hmode_zero (fun x => sin ((n : ℝ) * x / N)) (π * (N : ℝ))⁻¹
        (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _))
        (fun x => by
          have : (n : ℝ) * (x + 2 * π * N) / N = (n : ℝ) * x / N + ((n : ℤ) : ℝ) * (2 * π) := by
            push_cast; field_simp [hNpos.ne']
          rw [this, Real.sin_add_int_mul_two_pi])

/-- Uniqueness of weak derivatives in `Lp ℝ 2 (cylMeas N lo hi)`. -/
lemma hasWeakDxy_unique {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f : ℝ × ℝ → ℝ} {w₁ w₂ : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)}
    (hw₁ : HasWeakDxy (N : ℝ) lo hi i j f w₁) (hw₂ : HasWeakDxy (N : ℝ) lo hi i j f w₂) :
    w₁ = w₂ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hfin : cylMeas (N : ℝ) lo hi univ < ⊤ := by
    rw [cylMeas, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_symE hlo).measure_lt_top
  have : IsFiniteMeasure (cylMeas (N : ℝ) lo hi) := ⟨hfin⟩
  have hint : Integrable (fun q => (w₁ : ℝ × ℝ → ℝ) q - (w₂ : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) :=
    (Lp.memLp w₁).integrable one_le_two |>.sub ((Lp.memLp w₂).integrable one_le_two)
  have horth : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest (N : ℝ) lo hi ψ →
      ∫ q, ((w₁ : ℝ × ℝ → ℝ) q - (w₂ : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas (N : ℝ) lo hi) = 0 := fun ψ hψ => by
    have hψ_lp := isCylTest_memLp hlo hψ
    have hi1 : Integrable (fun q => (w₁ : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) lo hi) :=
      (Lp.memLp w₁).integrable_mul hψ_lp
    have hi2 : Integrable (fun q => (w₂ : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) lo hi) :=
      (Lp.memLp w₂).integrable_mul hψ_lp
    have hsub : (fun q => ((w₁ : ℝ × ℝ → ℝ) q - (w₂ : ℝ × ℝ → ℝ) q) * ψ q) =
        fun q => (w₁ : ℝ × ℝ → ℝ) q * ψ q - (w₂ : ℝ × ℝ → ℝ) q * ψ q := funext fun _ => sub_mul _ _ _
    rw [hsub, integral_sub hi1 hi2]
    have heq := (hw₁ ψ hψ).symm.trans (hw₂ ψ hψ)
    have hsign : (-1 : ℝ) ^ (i + j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := mul_left_cancel₀ hsign heq
    linarith
  have hae := ae_eq_zero_of_integral_mul_isCylTest_eq_zero hN hlo hlt hint horth
  exact Lp.ext (hae.mono fun q hq => sub_eq_zero.1 hq)

/-! ### 3. Complete Banach space `CylHmSub N P m` -/

private lemma memLp_cylMeas_of_continuous (N : ℕ) (P : Profile) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (cylMeas (N : ℝ) P.lo P.hi) := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-max P.hi 0) (max P.hi 0)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hsub : Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi ⊆
      Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-max P.hi 0) (max P.hi 0) := fun q hq =>
    ⟨Ioc_subset_Icc_self hq.1, abs_le.1 (hq.2.2.trans (le_max_left _ _))⟩
  have hmeq : cylMeas (N : ℝ) P.lo P.hi =
      volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hE_meas : MeasurableSet (symE P.lo P.hi) :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hfin : cylMeas (N : ℝ) P.lo P.hi univ < ⊤ := by
    rw [hmeq, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := ⟨hfin⟩
  refine MemLp.of_bound hg.aestronglyMeasurable (max M 0) ?_
  rw [hmeq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with q hq
  exact (hM q (hsub hq)).trans (le_max_left _ _)

private lemma continuous_dxyRaw (a b : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (dxyRaw a b ψ) := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ
      (fun l : Fin (a + b) => if (l : ℕ) < a then (1, 0) else (0, 1))
  exact ev.continuous.comp (hψ.continuous_iteratedFDeriv (m := a + b) (by simp))

/-- Index set of partial derivatives `(a, b)` of total order `a + b ≤ m` (automatically `Fintype`). -/
abbrev DIdx (m : ℕ) := {p : Fin (m + 1) × Fin (m + 1) // (p.1 : ℕ) + (p.2 : ℕ) ≤ m}

/-- The zero-order derivative index `(0, 0) ∈ DIdx m`. -/
def DIdx.zero (m : ℕ) : DIdx m := ⟨(⟨0, Nat.zero_lt_succ m⟩, ⟨0, Nat.zero_lt_succ m⟩), Nat.zero_le m⟩

/-- Ambient Hilbert product `∏_{a+b ≤ m} L²(cylMeas N P.lo P.hi)` with the `ℓ²` norm. -/
abbrev CylProd (N : ℕ) (P : Profile) (m : ℕ) :=
  PiLp 2 (fun _ : DIdx m => Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi))

/-- The Sobolev subspace `H^m` inside `CylProd N P m`: tuples `(w_p)_{a+b ≤ m}` where each `w_p`
is the weak `∂_x^a ∂_y^b` derivative of `w_{0,0}`. -/
def cylHmSubmodule (N : ℕ) (P : Profile) (m : ℕ) : Submodule ℝ (CylProd N P m) where
  carrier := {w | ∀ p : DIdx m, HasWeakDxy (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) (w (DIdx.zero m)) (w p)}
  zero_mem' := fun p ψ _ => by
    have h0 : (0 : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] 0 := Lp.coeFn_zero _ _ _
    have h1 : (∫ q, ((0 : CylProd N P m) (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
        ∂(cylMeas (N : ℝ) P.lo P.hi)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with q hq; change ((0 : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * _ = 0; rw [hq, Pi.zero_apply, zero_mul]
    have h2 : (∫ q, ((0 : CylProd N P m) p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with q hq; change ((0 : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * _ = 0; rw [hq, Pi.zero_apply, zero_mul]
    rw [h1, h2, mul_zero]
  add_mem' := fun {u v} hu hv p ψ hψ => by
    have hψ_lp := memLp_cylMeas_of_continuous N P hψ.1.continuous
    have hdψ_lp := memLp_cylMeas_of_continuous N P (continuous_dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) hψ.1)
    have hadd0 := Lp.coeFn_add (u (DIdx.zero m)) (v (DIdx.zero m))
    have haddp := Lp.coeFn_add (u p) (v p)
    have h0_eq : (u + v) (DIdx.zero m) = u (DIdx.zero m) + v (DIdx.zero m) := rfl
    have hp_eq : (u + v) p = u p + v p := rfl
    have hlhs : (∫ q, (((u + v) (DIdx.zero m) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
        ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        (∫ q, (u (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) +
        (∫ q, (v (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) := by
      rw [h0_eq]
      have hcongr : (∫ q, ((u (DIdx.zero m) + v (DIdx.zero m) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
          ∂(cylMeas (N : ℝ) P.lo P.hi)) =
          ∫ q, ((u (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q +
            (v (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q) ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hadd0] with q hq
        rw [hq, Pi.add_apply, add_mul]
      rw [hcongr]
      exact integral_add ((Lp.memLp (u (DIdx.zero m))).integrable_mul hdψ_lp)
        ((Lp.memLp (v (DIdx.zero m))).integrable_mul hdψ_lp)
    have hrhs : (∫ q, (((u + v) p : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        (∫ q, (u p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) +
        (∫ q, (v p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) := by
      rw [hp_eq]
      have hcongr : (∫ q, ((u p + v p : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
          ∫ q, ((u p : ℝ × ℝ → ℝ) q * ψ q + (v p : ℝ × ℝ → ℝ) q * ψ q) ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        refine integral_congr_ae ?_
        filter_upwards [haddp] with q hq
        rw [hq, Pi.add_apply, add_mul]
      rw [hcongr]
      exact integral_add ((Lp.memLp (u p)).integrable_mul hψ_lp) ((Lp.memLp (v p)).integrable_mul hψ_lp)
    rw [hlhs, hrhs, hu p ψ hψ, hv p ψ hψ]; ring
  smul_mem' := fun c {u} hu p ψ hψ => by
    have hsm0 := Lp.coeFn_smul c (u (DIdx.zero m))
    have hsmp := Lp.coeFn_smul c (u p)
    have hlhs : (∫ q, (((c • u) (DIdx.zero m) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
        ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        c * ∫ q, (u (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsm0] with q hq
      change ((c • u (DIdx.zero m) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * _ = _
      rw [hq, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hrhs : (∫ q, (((c • u) p : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        c * ∫ q, (u p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hsmp] with q hq
      change ((c • u p : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q * _ = _
      rw [hq, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hlhs, hrhs, hu p ψ hψ]; ring

/-- The Banach space `H^m` on the `2π N`-periodic cylinder of `P`. -/
abbrev CylHmSub (N : ℕ) (P : Profile) (m : ℕ) := cylHmSubmodule N P m

lemma isClosed_cylHmSubmodule (N : ℕ) (P : Profile) (m : ℕ) :
    IsClosed (cylHmSubmodule N P m : Set (CylProd N P m)) := by
  have hset : (cylHmSubmodule N P m : Set (CylProd N P m)) =
      ⋂ (p : DIdx m) (ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest (N : ℝ) P.lo P.hi ψ}),
        {w : CylProd N P m |
          ∫ q, (w (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi) =
          (-1 : ℝ) ^ ((p.1.1 : ℕ) + (p.1.2 : ℕ)) *
            ∫ q, (w p : ℝ × ℝ → ℝ) q * ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)} := by
    ext w; simp [cylHmSubmodule, HasWeakDxy]
  rw [hset]
  refine isClosed_iInter fun p => isClosed_iInter fun ⟨ψ, hψ⟩ => ?_
  have hψ_lp := memLp_cylMeas_of_continuous N P hψ.1.continuous
  have hdψ_lp := memLp_cylMeas_of_continuous N P (continuous_dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) hψ.1)
  have heq_inner : ∀ (u : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)) (g : ℝ × ℝ → ℝ) (hg : MemLp g 2 (cylMeas (N : ℝ) P.lo P.hi)),
      (∫ q, (u : ℝ × ℝ → ℝ) q * g q ∂(cylMeas (N : ℝ) P.lo P.hi)) = inner ℝ u (hg.toLp g) := fun u g hg => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with q hq
    rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]
  have hc1 : Continuous (fun w : CylProd N P m =>
      ∫ q, (w (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) := by
    have heq : (fun w : CylProd N P m =>
        ∫ q, (w (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        fun w => inner ℝ (w (DIdx.zero m)) (hdψ_lp.toLp (dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ)) :=
      funext fun w => heq_inner (w (DIdx.zero m)) _ hdψ_lp
    rw [heq]
    exact Continuous.inner (PiLp.continuous_apply 2 _ (DIdx.zero m)) continuous_const
  have hc2 : Continuous (fun w : CylProd N P m =>
      (-1 : ℝ) ^ ((p.1.1 : ℕ) + (p.1.2 : ℕ)) *
        ∫ q, (w p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) := by
    have heq : (fun w : CylProd N P m =>
        (-1 : ℝ) ^ ((p.1.1 : ℕ) + (p.1.2 : ℕ)) *
          ∫ q, (w p : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        fun w => (-1 : ℝ) ^ ((p.1.1 : ℕ) + (p.1.2 : ℕ)) * inner ℝ (w p) (hψ_lp.toLp ψ) :=
      funext fun w => by rw [heq_inner (w p) _ hψ_lp]
    rw [heq]
    have hc_in : Continuous (fun w : CylProd N P m => inner ℝ (w p) (hψ_lp.toLp ψ)) :=
      Continuous.inner (PiLp.continuous_apply 2 _ p) continuous_const
    exact continuous_const.mul hc_in
  exact isClosed_eq hc1 hc2

instance instCompleteSpaceCylHmSub (N : ℕ) (P : Profile) (m : ℕ) :
    CompleteSpace (CylHmSub N P m) :=
  (isClosed_cylHmSubmodule N P m).completeSpace_coe

/-! ### 4. Isometric bridge between `CylHmSub N P m` and `HmLe N P m` -/

/-- The `ℓ²` norm squared of `w : CylHmSub N P m` is `∑ p : DIdx m, ‖w.val p‖ ^ 2`. -/
lemma cylHmSub_norm_sq {N : ℕ} {P : Profile} {m : ℕ} (w : CylHmSub N P m) :
    ‖w‖ ^ 2 = ∑ p : DIdx m, ‖w.val p‖ ^ 2 := by
  change ‖w.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]

/-- Sum over `DIdx m` equals the nested `Finset.range` sum used in `hmSq`. -/
lemma sum_didx_eq_nested {α : Type*} [AddCommMonoid α] (m : ℕ) (F : ℕ → ℕ → α) :
    (∑ p : DIdx m, F (p.1.1 : ℕ) (p.1.2 : ℕ)) =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (min m (m - a) + 1), F a b := by
  have hmin : ∀ a ∈ Finset.range (m + 1), min m (m - a) = m - a := fun a _ =>
    min_eq_right (Nat.sub_le m a)
  conv_rhs =>
    rw [Finset.sum_congr rfl fun a ha => by rw [hmin a ha]]
    rw [Finset.sum_sigma']
  refine Finset.sum_nbij (fun p : DIdx m => (⟨(p.1.1 : ℕ), (p.1.2 : ℕ)⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨p.1.1.2, by omega⟩
  · intro p₁ _ p₂ _ h
    rcases p₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, _⟩
    dsimp only at h
    injection h with h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · intro ab hab
    rcases ab with ⟨a, b⟩
    have hab' := Finset.mem_sigma.1 hab
    have ha : a < m + 1 := Finset.mem_range.1 hab'.1
    have hb : b < m - a + 1 := Finset.mem_range.1 hab'.2
    exact ⟨⟨(⟨a, ha⟩, ⟨b, by omega⟩), show a + b ≤ m by omega⟩, Finset.mem_univ _, rfl⟩
  · intro p _; rfl

/-- Every `w : CylHmSub N P m` satisfies `HmLe N P m (w.val (DIdx.zero m)) ‖w‖` with exact constant `1`. -/
theorem hmLe_of_cylHmSub {N : ℕ} {P : Profile} (hP : P.IsStrip) {m : ℕ} (w : CylHmSub N P m) :
    HmLe (N : ℝ) P m (w.val (DIdx.zero m)) ‖w‖ := by
  rw [hmLe_eq_raw]
  have hfin : cylMeas (N : ℝ) P.lo P.hi univ < ⊤ := by
    rw [cylMeas, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_symE hP.lo_pos).measure_lt_top
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := ⟨hfin⟩
  refine ⟨(Lp.memLp (w.val (DIdx.zero m))).integrable one_le_two, ?_⟩
  unfold hmSqRaw
  rw [← sum_didx_eq_nested m (fun a b => weakL2Raw (N : ℝ) P.lo P.hi a b (w.val (DIdx.zero m)) ^ 2)]
  calc (∑ p : DIdx m, weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) (w.val (DIdx.zero m)) ^ 2)
      ≤ ∑ p : DIdx m, ENNReal.ofReal (‖w.val p‖ ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hwl := weakL2Raw_le_of_hasWeakDxy hP.lo_pos (w.2 p)
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
        exact pow_le_pow_left₀ (by simp) hwl 2
    _ = ENNReal.ofReal (∑ p : DIdx m, ‖w.val p‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun p _ => sq_nonneg _).symm
    _ = ENNReal.ofReal (‖w‖ ^ 2) := by rw [cylHmSub_norm_sq]

private lemma isCylTest_bdd {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (hlo : 0 < lo)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest (N : ℝ) lo hi ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q, |ψ q| ≤ M := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
    isCompact_Icc.prod (isCompact_symE hlo)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun q => ?_⟩
  by_cases hqE : q.2 ∈ symE lo hi
  · let x' := toIocMod h2πN 0 q.1
    have hx'_mem : x' ∈ Icc (0 : ℝ) (2 * π * N) :=
      Ioc_subset_Icc_self (by simpa using toIocMod_mem_Ioc h2πN 0 q.1)
    have hψ_eq : ψ q = ψ (x', q.2) := by
      have hp : Function.Periodic (fun t => ψ (t, q.2)) (2 * π * N) := fun t => hψ.2.1 (t, q.2)
      have hmod := toIocMod_add_toIocDiv_zsmul h2πN 0 q.1
      rw [zsmul_eq_mul] at hmod
      have heq : x' = q.1 + ((-toIocDiv h2πN 0 q.1 : ℤ) : ℝ) * (2 * π * N) := by
        dsimp only [x']; push_cast; linarith
      rw [heq]; exact (hp.int_mul (-toIocDiv h2πN 0 q.1) q.1).symm
    rw [hψ_eq]
    have hbd := hM (x', q.2) ⟨hx'_mem, hqE⟩
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_right _ _)
  · obtain ⟨δ, hδ, hzero⟩ := hψ.2.2
    have hq0 : ψ q = 0 := hzero q (by
      by_contra hnot; push Not at hnot
      exact hqE ⟨by linarith, by linarith⟩)
    rw [hq0, abs_zero]; exact le_max_left _ _

/-- Conversely, every function `f` with `HmLe N P m f A` (`0 ≤ A`, `1 ≤ N`) lifts to a unique
`w : CylHmSub N P m` with `w.val (DIdx.zero m) =ᵐ f` and `‖w‖ ≤ A` (exact constant `1`!). -/
theorem exists_cylHmSub_of_hmLe {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P m f A) :
    ∃ w : CylHmSub N P m,
      (w.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f ∧ ‖w‖ ≤ A := by
  rw [hmLe_eq_raw] at hf
  have hmeq : cylMeas (N : ℝ) P.lo P.hi =
      volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hf_intOn : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    unfold IntegrableOn; rw [← hmeq]; exact hf.1
  have hsum_le : (∑ p : DIdx m, weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f ^ 2) ≤ ENNReal.ofReal (A ^ 2) := by
    rw [sum_didx_eq_nested m (fun a b => weakL2Raw (N : ℝ) P.lo P.hi a b f ^ 2)]; exact hf.2
  have hfin_p : ∀ p : DIdx m, weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f ≠ ⊤ := fun p htop => by
    have hle := (Finset.single_le_sum (f := fun q : DIdx m => weakL2Raw (N : ℝ) P.lo P.hi (q.1.1 : ℕ) (q.1.2 : ℕ) f ^ 2)
      (fun _ _ => by simp) (Finset.mem_univ p)).trans hsum_le
    rw [htop, ENNReal.top_pow (by norm_num : 2 ≠ 0)] at hle
    exact ENNReal.ofReal_ne_top (top_unique hle)
  have hex_p : ∀ p : DIdx m, ∃ u : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi),
      ‖u‖ ≤ (weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f).toReal ∧
      HasWeakDxy (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f u := fun p =>
    exists_hasWeakDxy_of_weakL2Raw hP.lo_pos ENNReal.toReal_nonneg hf_intOn
      (by rw [ENNReal.ofReal_toReal (hfin_p p)])
  choose u hu_norm hu_weak using hex_p
  -- Identify `u (DIdx.zero m) =ᵐ f` via `IsCylTest` density!
  have hfin : cylMeas (N : ℝ) P.lo P.hi univ < ⊤ := by
    rw [cylMeas, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_symE hP.lo_pos).measure_lt_top
  have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := ⟨hfin⟩
  let u0 : Lp ℝ 2 (cylMeas (N : ℝ) P.lo P.hi) := u (DIdx.zero m)
  have hu0_ae : (u0 : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f := by
    have hint_diff : Integrable (fun q => (u0 : ℝ × ℝ → ℝ) q - f q)
        (cylMeas (N : ℝ) P.lo P.hi) :=
      ((Lp.memLp u0).integrable one_le_two).sub hf.1
    have horth : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest (N : ℝ) P.lo P.hi ψ →
        ∫ q, ((u0 : ℝ × ℝ → ℝ) q - f q) * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) = 0 := fun ψ hψ => by
      have hψ_lp := isCylTest_memLp hP.lo_pos hψ
      obtain ⟨Mψ, _, hMψ⟩ := isCylTest_bdd hN hP.lo_pos hψ
      have hi1 : Integrable (fun q => (u0 : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) P.lo P.hi) :=
        (Lp.memLp u0).integrable_mul hψ_lp
      have hi2 : Integrable (fun q => f q * ψ q) (cylMeas (N : ℝ) P.lo P.hi) := by
        refine (hf.1.norm.mul_const Mψ).mono'
          (hf.1.aestronglyMeasurable.mul hψ.1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hMψ q) (abs_nonneg _))
      have hsub : (fun q => ((u0 : ℝ × ℝ → ℝ) q - f q) * ψ q) =
          fun q => (u0 : ℝ × ℝ → ℝ) q * ψ q - f q * ψ q := funext fun _ => sub_mul _ _ _
      rw [hsub, integral_sub hi1 hi2]
      have h0 := hu_weak (DIdx.zero m) ψ hψ
      have hd0 : ∀ q, dxyRaw 0 0 ψ q = ψ q := fun q => by
        rw [← dxy_eq_dxyRaw]; exact Nonlinear.dxy_zero_zero ψ q
      have h0' : (∫ q, f q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
          ∫ q, (u0 : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        have hrew : (∫ q, f q * dxyRaw 0 0 ψ q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
            (-1 : ℝ) ^ (0 + 0) * ∫ q, (u0 : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := h0
        simpa only [hd0, Nat.add_zero, pow_zero, one_mul] using hrew
      linarith
    have hae := ae_eq_zero_of_integral_mul_isCylTest_eq_zero hN hP.lo_pos hP.lo_lt_hi hint_diff horth
    exact hae.mono fun q hq => sub_eq_zero.1 hq
  -- Assemble `w ∈ CylHmSub N P m`!
  let wval : CylProd N P m := WithLp.toLp 2 u
  have hw_mem : wval ∈ cylHmSubmodule N P m := fun p ψ hψ => by
    have hcongr : (∫ q, (wval (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
        ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ∫ q, f q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q ∂(cylMeas (N : ℝ) P.lo P.hi) := by
      refine integral_congr_ae ?_
      filter_upwards [hu0_ae] with q hq
      change (u (DIdx.zero m) : ℝ × ℝ → ℝ) q * _ = _
      rw [hq]
    rw [hcongr]
    exact hu_weak p ψ hψ
  let w : CylHmSub N P m := ⟨wval, hw_mem⟩
  refine ⟨w, hu0_ae, ?_⟩
  have hsq : ‖w‖ ^ 2 ≤ A ^ 2 := by
    rw [cylHmSub_norm_sq]
    calc (∑ p : DIdx m, ‖w.val p‖ ^ 2)
        ≤ ∑ p : DIdx m, (weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f).toReal ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hu_norm p) 2
      _ = (∑ p : DIdx m, weakL2Raw (N : ℝ) P.lo P.hi (p.1.1 : ℕ) (p.1.2 : ℕ) f ^ 2).toReal := by
          rw [ENNReal.toReal_sum fun p _ => ENNReal.pow_ne_top (hfin_p p)]
          refine Finset.sum_congr rfl fun p _ => (ENNReal.toReal_pow _ 2).symm
      _ ≤ (ENNReal.ofReal (A ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
      _ = A ^ 2 := ENNReal.toReal_ofReal (sq_nonneg A)
  nlinarith [norm_nonneg w]

/-- If two elements of `CylHmSub N P m` have a.e.-equal `0`-th components, they are equal! -/
lemma cylHmSub_ext_ae {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {w₁ w₂ : CylHmSub N P m}
    (h0 : (w₁.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
      (w₂.val (DIdx.zero m) : ℝ × ℝ → ℝ)) :
    w₁ = w₂ := by
  refine Subtype.ext (PiLp.ext fun p => ?_)
  refine hasWeakDxy_unique hN hP.lo_pos hP.lo_lt_hi (w₁.2 p) (fun ψ hψ => ?_)
  have hcongr : (∫ q, (w₁.val (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
      ∂(cylMeas (N : ℝ) P.lo P.hi)) =
      ∫ q, (w₂.val (DIdx.zero m) : ℝ × ℝ → ℝ) q * dxyRaw (p.1.1 : ℕ) (p.1.2 : ℕ) ψ q
        ∂(cylMeas (N : ℝ) P.lo P.hi) := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with q hq; rw [hq]
  rw [hcongr]; exact w₂.2 p ψ hψ

/-- Exact isometric norm bound: if `w : CylHmSub N P m` satisfies `HmLe N P m (w.val 0) A` (`0 ≤ A`),
then `‖w‖ ≤ A`. -/
lemma cylHmSub_norm_le_of_hmLe {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {w : CylHmSub N P m} {A : ℝ} (hA : 0 ≤ A) (hw : HmLe (N : ℝ) P m (w.val (DIdx.zero m)) A) :
    ‖w‖ ≤ A := by
  obtain ⟨w', hw'_ae, hw'_norm⟩ := exists_cylHmSub_of_hmLe hN hP hA hw
  have heq : w = w' := cylHmSub_ext_ae hN hP hw'_ae.symm
  rwa [heq]

/-! ### 5. Canonical `ofFn` and `rep` maps, higher-order closedness, and oddness closedness -/

/-- Canonical map sending a function `f` to its unique element in `CylHmSub N P m` (or `0` if none). -/
def cylHmOfFn (N : ℕ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) : CylHmSub N P m :=
  if h : ∃ w : CylHmSub N P m, (w.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f
  then Classical.choose h
  else 0

/-- Canonical smooth/continuous `PerX N` representative of `w : CylHmSub N P m` (via `sobolevRep`). -/
def cylHmRep {N : ℕ} {P : Profile} {m : ℕ} (w : CylHmSub N P m) : ℝ × ℝ → ℝ :=
  sobolevRep N P (w.val (DIdx.zero m))

lemma cylHmOfFn_spec {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P m f A) :
    ((cylHmOfFn N P m f).val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f ∧
    ‖cylHmOfFn N P m f‖ ≤ A := by
  obtain ⟨w, hw_ae, hw_norm⟩ := exists_cylHmSub_of_hmLe hN hP hA hf
  have hex : ∃ w : CylHmSub N P m, (w.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f :=
    ⟨w, hw_ae⟩
  have hdef : cylHmOfFn N P m f = Classical.choose hex := by simp [cylHmOfFn, hex]
  have hch_ae := Classical.choose_spec hex
  have heq : Classical.choose hex = w := cylHmSub_ext_ae hN hP (hch_ae.trans hw_ae.symm)
  rw [hdef, heq]
  exact ⟨hw_ae, hw_norm⟩

lemma cylHmOfFn_eq_of_ae {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f : ℝ × ℝ → ℝ} {w : CylHmSub N P m}
    (hae : (w.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f) :
    cylHmOfFn N P m f = w := by
  have hex : ∃ w' : CylHmSub N P m, (w'.val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) P.lo P.hi] f :=
    ⟨w, hae⟩
  have hdef : cylHmOfFn N P m f = Classical.choose hex := by simp [cylHmOfFn, hex]
  rw [hdef]
  exact cylHmSub_ext_ae hN hP ((Classical.choose_spec hex).trans hae.symm)

lemma cylHmOfFn_zero {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} :
    cylHmOfFn N P m (fun _ => 0) = 0 :=
  cylHmOfFn_eq_of_ae hN hP (Lp.coeFn_zero _ _ _)

lemma cylHmOfFn_add {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf : HmLe (N : ℝ) P m f Af) (hg : HmLe (N : ℝ) P m g Ag) :
    cylHmOfFn N P m (fun q => f q + g q) = cylHmOfFn N P m f + cylHmOfFn N P m g := by
  have h1 := (cylHmOfFn_spec hN hP hAf hf).1
  have h2 := (cylHmOfFn_spec hN hP hAg hg).1
  refine cylHmOfFn_eq_of_ae hN hP ?_
  filter_upwards [Lp.coeFn_add ((cylHmOfFn N P m f).val (DIdx.zero m))
    ((cylHmOfFn N P m g).val (DIdx.zero m)), h1, h2] with q hq hq1 hq2
  change ((cylHmOfFn N P m f).val (DIdx.zero m) + (cylHmOfFn N P m g).val (DIdx.zero m) :
    Lp ℝ 2 _) q = f q + g q
  rw [hq, Pi.add_apply, hq1, hq2]

lemma cylHmOfFn_sub {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hf : HmLe (N : ℝ) P m f Af) (hg : HmLe (N : ℝ) P m g Ag) :
    cylHmOfFn N P m (fun q => f q - g q) = cylHmOfFn N P m f - cylHmOfFn N P m g := by
  have h1 := (cylHmOfFn_spec hN hP hAf hf).1
  have h2 := (cylHmOfFn_spec hN hP hAg hg).1
  refine cylHmOfFn_eq_of_ae hN hP ?_
  filter_upwards [Lp.coeFn_sub ((cylHmOfFn N P m f).val (DIdx.zero m))
    ((cylHmOfFn N P m g).val (DIdx.zero m)), h1, h2] with q hq hq1 hq2
  change ((cylHmOfFn N P m f).val (DIdx.zero m) - (cylHmOfFn N P m g).val (DIdx.zero m) :
    Lp ℝ 2 _) q = f q - g q
  rw [hq, Pi.sub_apply, hq1, hq2]

lemma cylHmOfFn_smul {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    (c : ℝ) {f : ℝ × ℝ → ℝ} {Af : ℝ} (hAf : 0 ≤ Af) (hf : HmLe (N : ℝ) P m f Af) :
    cylHmOfFn N P m (fun q => c * f q) = c • cylHmOfFn N P m f := by
  have h1 := (cylHmOfFn_spec hN hP hAf hf).1
  refine cylHmOfFn_eq_of_ae hN hP ?_
  filter_upwards [Lp.coeFn_smul c ((cylHmOfFn N P m f).val (DIdx.zero m)), h1] with q hq hq1
  change (c • (cylHmOfFn N P m f).val (DIdx.zero m) : Lp ℝ 2 _) q = c * f q
  rw [hq, Pi.smul_apply, smul_eq_mul, hq1]

lemma cylHmOfFn_norm_sub_le {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {Af Ag B : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag) (hB : 0 ≤ B)
    (hf : HmLe (N : ℝ) P m f Af) (hg : HmLe (N : ℝ) P m g Ag)
    (hdiff : HmLe (N : ℝ) P m (fun q => f q - g q) B) :
    ‖cylHmOfFn N P m f - cylHmOfFn N P m g‖ ≤ B := by
  rw [← cylHmOfFn_sub hN hP hAf hAg hf hg]
  exact (cylHmOfFn_spec hN hP hB hdiff).2

lemma cylHmRep_spec {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m)
    (w : CylHmSub N P m) :
    PerX (N : ℝ) (cylHmRep w) ∧
    ContinuousOn (cylHmRep w) (univ ×ˢ P.E) ∧
    (∀ q : ℝ × ℝ, q.2 ∉ P.E → cylHmRep w q = 0) ∧
    cylHmRep w =ᵐ[cylMeasure (N : ℝ) P] (w.val (DIdx.zero m) : ℝ × ℝ → ℝ) ∧
    HmLe (N : ℝ) P m (cylHmRep w) ‖w‖ := by
  have hw_hm := hmLe_of_cylHmSub hP w
  have hw_hm2 := Nonlinear.HmLe_mono_m hm hw_hm
  have hs := sobolevRep_spec hN hP (norm_nonneg w) hw_hm2
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, sobolevRep_hmLe hN hP hm (norm_nonneg w) hw_hm⟩

lemma cylHmOfFn_rep {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m)
    (w : CylHmSub N P m) : cylHmOfFn N P m (cylHmRep w) = w := by
  have hae := (cylHmRep_spec hN hP hm w).2.2.2.1
  rw [cylMeasure_eq_cylMeas] at hae
  exact cylHmOfFn_eq_of_ae hN hP hae.symm

lemma cylHmRep_ofFn_eq_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 2 ≤ m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerX (N : ℝ) f) (hcont : ContinuousOn f (univ ×ˢ P.E)) (hf : HmLe (N : ℝ) P m f A) :
    EqOn (cylHmRep (cylHmOfFn N P m f)) f (univ ×ˢ P.E) := by
  have h1 := cylHmRep_spec hN hP hm (cylHmOfFn N P m f)
  have h2 : ((cylHmOfFn N P m f).val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeasure (N : ℝ) P] f := by
    rw [cylMeasure_eq_cylMeas]; exact (cylHmOfFn_spec hN hP hA hf).1
  have hae : cylHmRep (cylHmOfFn N P m f) =ᵐ[cylMeasure (N : ℝ) P] f := h1.2.2.2.1.trans h2
  exact eqOn_of_perX_continuousOn_ae_eq (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    hP h1.1 hper h1.2.1 hcont hae

lemma cylHmRep_sub {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m)
    (u v : CylHmSub N P m) :
    cylHmRep (u - v) = fun q => cylHmRep u q - cylHmRep v q := by
  have hu2 := Nonlinear.HmLe_mono_m hm (hmLe_of_cylHmSub hP u)
  have hv2 := Nonlinear.HmLe_mono_m hm (hmLe_of_cylHmSub hP v)
  have hnv2 : HmLe (N : ℝ) P 2 (fun q => (-1 : ℝ) * (v.val (DIdx.zero m) : ℝ × ℝ → ℝ) q) (|-1| * ‖v‖) :=
    Nonlinear.HmLe_smul (-1) hv2
  have hadd := sobolevRep_add hN hP (norm_nonneg u) (by positivity) hu2 hnv2
  have hsm := sobolevRep_smul hN hP (-1) (norm_nonneg v) hv2
  have hae_sub : ((u - v).val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeasure (N : ℝ) P]
      fun q => (u.val (DIdx.zero m) : ℝ × ℝ → ℝ) q + (-1 : ℝ) * (v.val (DIdx.zero m) : ℝ × ℝ → ℝ) q := by
    rw [cylMeasure_eq_cylMeas]
    filter_upwards [Lp.coeFn_sub (u.val (DIdx.zero m)) (v.val (DIdx.zero m))] with q hq
    change ((u.val (DIdx.zero m) - v.val (DIdx.zero m) : Lp ℝ 2 _) : ℝ × ℝ → ℝ) q = _
    rw [hq, Pi.sub_apply]; ring
  have h1 := cylHmRep_spec hN hP hm (u - v)
  have h2 := sobolevRep_spec hN hP (add_nonneg (norm_nonneg u) (by positivity))
    (Nonlinear.HmLe_add (norm_nonneg u) (by positivity) hu2 hnv2)
  have hae_rep : cylHmRep (u - v) =ᵐ[cylMeasure (N : ℝ) P]
      sobolevRep N P (fun q => (u.val (DIdx.zero m) : ℝ × ℝ → ℝ) q + (-1 : ℝ) * (v.val (DIdx.zero m) : ℝ × ℝ → ℝ) q) :=
    h1.2.2.2.1.trans (hae_sub.trans h2.2.2.2.symm)
  have heqE := eqOn_of_perX_continuousOn_ae_eq
    (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hP h1.1 h2.1 h1.2.1 h2.2.1 hae_rep
  ext q
  by_cases hqE : q.2 ∈ P.E
  · have hq := heqE ⟨trivial, hqE⟩
    rw [hadd, hsm] at hq
    dsimp only [cylHmRep] at hq ⊢; linarith
  · rw [h1.2.2.1 q hqE, (cylHmRep_spec hN hP hm u).2.2.1 q hqE,
      (cylHmRep_spec hN hP hm v).2.2.1 q hqE, sub_self]

lemma cylHmRep_hmLe_sub {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m)
    (u v : CylHmSub N P m) :
    HmLe (N : ℝ) P m (fun q => cylHmRep u q - cylHmRep v q) ‖u - v‖ := by
  rw [← cylHmRep_sub hN hP hm u v]
  exact (cylHmRep_spec hN hP hm (u - v)).2.2.2.2

/-- Higher-order `H^{m'}` balls are closed in `CylHmSub N P m` (weak lower semicontinuity). -/
theorem isClosed_cylHmSub_hmLe {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m m' : ℕ} (hm : 2 ≤ m) {B : ℝ} :
    IsClosed {w : CylHmSub N P m | HmLe (N : ℝ) P m' (cylHmRep w) B} := by
  refine isClosed_iff_forall_filter.2 fun w l hne hl hlim => ?_
  have : NeBot l := hne
  rw [Filter.le_principal_iff] at hl
  have hseq : ∃ wn : ℕ → CylHmSub N P m, (∀ n, HmLe (N : ℝ) P m' (cylHmRep (wn n)) B) ∧
      Tendsto wn atTop (𝓝 w) := by
    have hball : ∀ n : ℕ, ∃ u : CylHmSub N P m, HmLe (N : ℝ) P m' (cylHmRep u) B ∧ dist u w < ((n : ℝ) + 1)⁻¹ := fun n => by
      have hmem : {u : CylHmSub N P m | dist u w < ((n : ℝ) + 1)⁻¹} ∈ l :=
        hlim (Metric.ball_mem_nhds w (by positivity))
      obtain ⟨u, hu1, hu2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hl hmem)
      exact ⟨u, hu1, hu2⟩
    choose wn hwn_bd hwn_dist using hball
    refine ⟨wn, hwn_bd, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (ε⁻¹)
    refine ⟨n₀, fun n hn => (hwn_dist n).trans ?_⟩
    rw [inv_lt_comm₀ (by positivity) hε]
    have h1 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨wn, hwn_bd, hwn_lim⟩ := hseq
  have hw_int : Integrable (cylHmRep w) (cylMeasure (N : ℝ) P) :=
    (cylHmRep_spec hN hP hm w).2.2.2.2.1
  have hε_lim : Tendsto (fun n => ‖wn n - w‖) atTop (𝓝 0) := by
    simpa only [← dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hwn_lim
  exact Nonlinear.HmLe_of_HmLe0_tendsto hw_int hwn_bd (fun n => norm_nonneg _) hε_lim fun n =>
    Nonlinear.HmLe_mono_m (Nat.zero_le m) (cylHmRep_hmLe_sub hN hP hm (wn n) w)

/-- Pointwise oddness `OddGraph (cylHmRep w)` is a closed condition in `CylHmSub N P m` (`2 ≤ m`). -/
theorem isClosed_cylHmSub_oddGraph {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 2 ≤ m) :
    IsClosed {w : CylHmSub N P m | OddGraph (cylHmRep w)} := by
  obtain ⟨C₀, hC₀_pos, hSob0⟩ := sobolevRep_cmLe hP 0
  have heval_cont : ∀ q : ℝ × ℝ, Continuous (fun w : CylHmSub N P m => cylHmRep w q) := fun q => by
    by_cases hqE : q.2 ∈ P.E
    · rw [Metric.continuous_iff]
      intro w ε hε
      refine ⟨ε / (C₀ + 1), by positivity, fun u hu => ?_⟩
      rw [Real.dist_eq]
      have hsub := cylHmRep_sub hN hP hm u w
      have hhm2 : HmLe (N : ℝ) P 2 (cylHmRep (u - w)) ‖u - w‖ :=
        Nonlinear.HmLe_mono_m hm (cylHmRep_spec hN hP hm (u - w)).2.2.2.2
      have hcm := hSob0 N (cylHmRep (u - w)) ‖u - w‖ hN (norm_nonneg _) hhm2
      have hrep_eq : sobolevRep N P (cylHmRep (u - w)) q = cylHmRep (u - w) q :=
        sobolevRep_eq_of_continuousOn hN hP (norm_nonneg _)
          (cylHmRep_spec hN hP hm (u - w)).1 (cylHmRep_spec hN hP hm (u - w)).2.1 hhm2 ⟨trivial, hqE⟩
      have h0 := hcm.2 0 le_rfl q ⟨trivial, hqE⟩
      rw [norm_iteratedFDerivWithin_zero, hrep_eq, hsub, Real.norm_eq_abs] at h0
      have hlt : ‖u - w‖ < ε / (C₀ + 1) := by simpa only [dist_eq_norm] using hu
      have hmul : C₀ * ‖u - w‖ < ε := by
        have h1 : C₀ * ‖u - w‖ ≤ (C₀ + 1) * ‖u - w‖ := by nlinarith [norm_nonneg (u - w)]
        have h2 : (C₀ + 1) * ‖u - w‖ < ε := (lt_div_iff₀' (by linarith)).1 hlt
        linarith
      exact h0.trans_lt hmul
    · have hconst : (fun w : CylHmSub N P m => cylHmRep w q) = fun _ => 0 :=
        funext fun w => (cylHmRep_spec hN hP hm w).2.2.1 q hqE
      rw [hconst]; exact continuous_const
  have hset : {w : CylHmSub N P m | OddGraph (cylHmRep w)} =
      ⋂ (a : ℝ) (b : ℝ), {w : CylHmSub N P m | cylHmRep w (-a, -b) = -cylHmRep w (a, b)} := by
    ext w; simp [OddGraph]
  rw [hset]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (heval_cont (-a, -b)) (heval_cont (a, b)).neg

private lemma continuous_disc_eval {α E : Type*} [NormedAddCommGroup E] (a : α) :
    Continuous (fun F : BoundedContinuousFunction (Disc α) E => F ⟨a⟩) := by
  refine LipschitzWith.continuous (K := 1) fun F G => ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (by
    rw [dist_eq_norm, dist_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (F - G) ⟨a⟩)

/-- Closedness of uniform `H^{m'}` ball inside `Disc α →ᵇ CylHmSub N P m`. -/
theorem isClosed_disc_hmLe {α : Type*} {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m m' : ℕ} (hm : 2 ≤ m) {B : α → ℝ} :
    IsClosed {F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) |
      ∀ a : α, HmLe (N : ℝ) P m' (cylHmRep (F ⟨a⟩)) (B a)} := by
  have hset : {F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) |
      ∀ a : α, HmLe (N : ℝ) P m' (cylHmRep (F ⟨a⟩)) (B a)} =
      ⋂ a : α, (fun F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) => F ⟨a⟩) ⁻¹'
        {w : CylHmSub N P m | HmLe (N : ℝ) P m' (cylHmRep w) (B a)} := by
    ext F; simp
  rw [hset]
  exact isClosed_iInter fun a =>
    (isClosed_cylHmSub_hmLe hN hP hm).preimage (continuous_disc_eval a)

/-- Closedness of uniform `OddGraph` subspace inside `Disc α →ᵇ CylHmSub N P m`. -/
theorem isClosed_disc_oddGraph {α : Type*} {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 2 ≤ m) :
    IsClosed {F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) |
      ∀ a : α, OddGraph (cylHmRep (F ⟨a⟩))} := by
  have hset : {F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) |
      ∀ a : α, OddGraph (cylHmRep (F ⟨a⟩))} =
      ⋂ a : α, (fun F : BoundedContinuousFunction (Disc α) (CylHmSub N P m) => F ⟨a⟩) ⁻¹'
        {w : CylHmSub N P m | OddGraph (cylHmRep w)} := by
    ext F; simp
  rw [hset]
  exact isClosed_iInter fun a =>
    (isClosed_cylHmSub_oddGraph hN hP hm).preimage (continuous_disc_eval a)

end SQG.NonlinClose
