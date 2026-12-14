/-
Weak derivatives on the cylinder `ℝ/(2πN) × E` (`E = [-hi, -lo] ∪ [lo, hi]`), smooth
inward-dilation mollification density in `H^m_J`, outward-dilation test-function density under
`ZeroExt`, and period-uniform 2D Sobolev embedding `H^m ↪ C^{m-2}` (`sqg.tex` §6.2).
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Sqg.Strip.Graphs.TailDxT

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.CylWeak

open TailDxT

/-! ### 1. Cylinder measure, test functions, and Riesz representation of weak derivatives -/

/-- The two-interval label set `E = [-hi, -lo] ∪ [lo, hi]`. -/
def cylE (lo hi : ℝ) : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi

/-- The unnormalized product measure on one period `Ioc 0 P × E`. -/
def cylμ (P lo hi : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 P)).prod (volume.restrict (cylE lo hi))

/-- Smooth `P`-periodic test functions vanishing near the boundary of `E` and outside `E`. -/
def IsTestCyl (P lo hi : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧
  (∀ x y, ψ (x + P, y) = ψ (x, y)) ∧
  ∃ δ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → ψ a = 0

lemma cylE_measurableSet (lo hi : ℝ) : MeasurableSet (cylE lo hi) :=
  measurableSet_Icc.union measurableSet_Icc

lemma cylμ_eq_restrict (P lo hi : ℝ) :
    cylμ P lo hi = volume.restrict (Ioc 0 P ×ˢ cylE lo hi) := by
  dsimp only [cylμ]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

lemma cylμ_univ {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) :
    cylμ P lo hi univ = ENNReal.ofReal (P * (2 * (hi - lo))) := by
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) := by
    rw [Set.disjoint_iff]; intro y hy; linarith [hy.1.2, hy.2.1]
  have hE_vol : volume (cylE lo hi) = ENNReal.ofReal (2 * (hi - lo)) := by
    dsimp only [cylE]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  dsimp only [cylμ]
  rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, hE_vol, ← ENNReal.ofReal_mul hP.le]

lemma isFiniteMeasure_cylμ {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) :
    IsFiniteMeasure (cylμ P lo hi) :=
  ⟨by rw [cylμ_univ hP hlo hlt]; exact ENNReal.ofReal_lt_top⟩

lemma IsTestCyl.zero {P lo hi : ℝ} : IsTestCyl P lo hi (fun _ => 0) :=
  ⟨contDiff_const, fun _ _ => rfl, 1, zero_lt_one, fun _ _ => rfl⟩

lemma IsTestCyl.add {P lo hi : ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsTestCyl P lo hi ψ₁) (h₂ : IsTestCyl P lo hi ψ₂) :
    IsTestCyl P lo hi (fun a => ψ₁ a + ψ₂ a) := by
  obtain ⟨hs₁, hp₁, δ₁, hδ₁, hz₁⟩ := h₁
  obtain ⟨hs₂, hp₂, δ₂, hδ₂, hz₂⟩ := h₂
  refine ⟨hs₁.add hs₂, fun x y => by dsimp only; rw [hp₁, hp₂],
    min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha => ?_⟩
  have h1 : |a.2| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |a.2| := by
    rcases ha with h | h
    · exact Or.inl (h.trans (by linarith [min_le_left δ₁ δ₂]))
    · exact Or.inr (le_trans (by linarith [min_le_left δ₁ δ₂]) h)
  have h2 : |a.2| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |a.2| := by
    rcases ha with h | h
    · exact Or.inl (h.trans (by linarith [min_le_right δ₁ δ₂]))
    · exact Or.inr (le_trans (by linarith [min_le_right δ₁ δ₂]) h)
  dsimp only; rw [hz₁ a h1, hz₂ a h2, add_zero]

lemma IsTestCyl.smul {P lo hi : ℝ} (c : ℝ) {ψ : ℝ × ℝ → ℝ} (h : IsTestCyl P lo hi ψ) :
    IsTestCyl P lo hi (fun a => c * ψ a) := by
  obtain ⟨hs, hp, δ, hδ, hz⟩ := h
  exact ⟨contDiff_const.mul hs, fun x y => by dsimp only; rw [hp],
    δ, hδ, fun a ha => by dsimp only; rw [hz a ha, mul_zero]⟩

lemma IsTestCyl.bounded {P lo hi : ℝ} (hP : 0 < P) (_hlo : 0 < lo) (_hlt : lo < hi)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTestCyl P lo hi ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ × ℝ, |ψ a| ≤ M := by
  obtain ⟨hs, hp, δ, hδ, hz⟩ := hψ
  let K : Set (ℝ × ℝ) := Icc 0 P ×ˢ Icc (-hi) hi
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := K) hs.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun a => ?_⟩
  by_cases hy : |a.2| ≤ hi
  · let x₀ : ℝ := toIocMod hP 0 a.1
    have hx₀_mem : x₀ ∈ Icc 0 P := by
      have h1 := toIocMod_mem_Ioc hP 0 a.1
      rw [zero_add] at h1
      exact ⟨h1.1.le, h1.2⟩
    have hper : Function.Periodic (fun x => ψ (x, a.2)) P := fun x => hp x a.2
    have hval : ψ a = ψ (x₀, a.2) := by
      let m : ℤ := toIocDiv hP 0 a.1
      have hmod := toIocMod_add_toIocDiv_zsmul hP 0 a.1
      simp only [zsmul_eq_mul] at hmod
      have h1 := hper.int_mul m x₀
      dsimp only [x₀, m] at hmod h1 ⊢
      rw [hmod] at h1
      exact h1
    rw [hval, ← Real.norm_eq_abs]
    exact (hM (x₀, a.2) ⟨hx₀_mem, abs_le.1 hy⟩).trans (le_max_left _ _)
  · push Not at hy
    rw [hz a (Or.inr (by linarith)), abs_zero]
    exact le_max_right _ _

lemma IsTestCyl.memLp_two {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTestCyl P lo hi ψ) :
    MemLp ψ 2 (cylμ P lo hi) := by
  have : IsFiniteMeasure (cylμ P lo hi) := isFiniteMeasure_cylμ hP hlo hlt
  obtain ⟨M, _, hM⟩ := hψ.bounded hP hlo hlt
  exact MemLp.of_bound hψ.1.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hM a)

/-- Two test functions agreeing a.e. on `cylμ P lo hi` are identical everywhere on `ℝ × ℝ`. -/
lemma IsTestCyl.eq_of_ae_eq {P lo hi : ℝ} (hP : 0 < P) (_hlo : 0 < lo) (hlt : lo < hi)
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} (h₁ : IsTestCyl P lo hi ψ₁) (h₂ : IsTestCyl P lo hi ψ₂)
    (hae : ψ₁ =ᵐ[cylμ P lo hi] ψ₂) : ψ₁ = ψ₂ := by
  -- First show `ψ₁ = ψ₂` on `Ioo 0 P ×ˢ (Ioo (-hi) (-lo) ∪ Ioo lo hi)` (open set of full density)
  let U : Set (ℝ × ℝ) := Ioo 0 P ×ˢ (Ioo (-hi) (-lo) ∪ Ioo lo hi)
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
  have hU_sub : U ⊆ Ioc 0 P ×ˢ cylE lo hi := by
    intro a ha
    refine ⟨⟨ha.1.1, ha.1.2.le⟩, ?_⟩
    rcases ha.2 with h | h
    · exact Or.inl ⟨h.1.le, h.2.le⟩
    · exact Or.inr ⟨h.1.le, h.2.le⟩
  have hU_eq : ∀ a ∈ U, ψ₁ a = ψ₂ a := by
    intro a ha
    by_contra hne
    have hcont : Continuous (fun b => ψ₁ b - ψ₂ b) := h₁.1.continuous.sub h₂.1.continuous
    have hopen : IsOpen (U ∩ {b | ψ₁ b - ψ₂ b ≠ 0}) :=
      hU_open.inter (isOpen_ne_fun hcont continuous_const)
    have ha_mem : a ∈ U ∩ {b | ψ₁ b - ψ₂ b ≠ 0} := ⟨ha, sub_ne_zero.2 hne⟩
    have hpos : 0 < volume (U ∩ {b | ψ₁ b - ψ₂ b ≠ 0}) := hopen.measure_pos volume ⟨a, ha_mem⟩
    have hnull : cylμ P lo hi {b | ψ₁ b ≠ ψ₂ b} = 0 := hae
    rw [cylμ_eq_restrict] at hnull
    have hsub : U ∩ {b | ψ₁ b - ψ₂ b ≠ 0} ⊆ {b | ψ₁ b ≠ ψ₂ b} ∩ (Ioc 0 P ×ˢ cylE lo hi) := by
      intro b hb
      exact ⟨sub_ne_zero.1 hb.2, hU_sub hb.1⟩
    have hvol0 : volume ({b | ψ₁ b ≠ ψ₂ b} ∩ (Ioc 0 P ×ˢ cylE lo hi)) = 0 := by
      rwa [Measure.restrict_apply' (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] at hnull
    exact hpos.ne' (measure_mono_null hsub hvol0)
  -- Extend by continuity to `Icc 0 P ×ˢ cylE lo hi`, then by periodicity and vanishing outside `E`
  have hcl_eq : ∀ a ∈ Icc 0 P ×ˢ cylE lo hi, ψ₁ a = ψ₂ a := by
    intro a ha
    have hmem_cl : a ∈ closure U := by
      rw [closure_prod_eq, closure_Ioo hP.ne, closure_union,
        closure_Ioo (by linarith : -hi ≠ -lo), closure_Ioo hlt.ne]
      exact ha
    have h1_c : ContinuousAt ψ₁ a := h₁.1.continuous.continuousAt
    have h2_c : ContinuousAt ψ₂ a := h₂.1.continuous.continuousAt
    have hsub_cl : U ⊆ {b | ψ₁ b = ψ₂ b} := hU_eq
    have hclosed : IsClosed {b | ψ₁ b = ψ₂ b} := isClosed_eq h₁.1.continuous h₂.1.continuous
    exact (closure_minimal hsub_cl hclosed) hmem_cl
  ext a
  by_cases hy : a.2 ∈ cylE lo hi
  · let x₀ : ℝ := toIocMod hP 0 a.1
    have hx₀ : x₀ ∈ Icc 0 P := by
      have h1 := toIocMod_mem_Ioc hP 0 a.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
    have hshift : ∀ ψ : ℝ × ℝ → ℝ, (∀ x y, ψ (x + P, y) = ψ (x, y)) → ψ a = ψ (x₀, a.2) := by
      intro ψ hp
      have hper : Function.Periodic (fun x => ψ (x, a.2)) P := fun x => hp x a.2
      let m : ℤ := toIocDiv hP 0 a.1
      have hmod := toIocMod_add_toIocDiv_zsmul hP 0 a.1
      simp only [zsmul_eq_mul] at hmod
      have h1 := hper.int_mul m x₀
      dsimp only [x₀, m] at hmod h1 ⊢
      rw [hmod] at h1; exact h1
    rw [hshift ψ₁ h₁.2.1, hshift ψ₂ h₂.2.1]
    exact hcl_eq (x₀, a.2) ⟨hx₀, hy⟩
  · have hout : |a.2| ≤ lo ∨ hi ≤ |a.2| := by
      by_contra hnot
      push Not at hnot
      apply hy
      rcases le_total 0 a.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hnot; exact Or.inr ⟨hnot.1.le, hnot.2.le⟩
      · rw [abs_of_nonpos h0] at hnot; exact Or.inl ⟨by linarith [hnot.2], by linarith [hnot.1]⟩
    obtain ⟨_, _, δ₁, hδ₁, hz₁⟩ := h₁
    obtain ⟨_, _, δ₂, hδ₂, hz₂⟩ := h₂
    have ho1 : |a.2| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |a.2| := by
      rcases hout with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    have ho2 : |a.2| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |a.2| := by
      rcases hout with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    rw [hz₁ a ho1, hz₂ a ho2]

/-- Density of smooth `P`-periodic test functions supported strictly inside `E` in `Lp ℝ 2 (cylμ P lo hi)`. -/
lemma dense_test_Lp {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (f : Lp ℝ 2 (cylμ P lo hi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ × ℝ → ℝ) (hψ : IsTestCyl P lo hi ψ),
      ‖f - (hψ.memLp_two hP hlo hlt).toLp ψ‖ ≤ ε := by
  let μ := cylμ P lo hi
  have hf_sq : Integrable (fun a => ((f : ℝ × ℝ → ℝ) a) ^ 2) μ := by
    have h := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    exact h
  -- Step 1: Truncate `f` at height `M : ℕ` so `∫ (f - f_M)^2 ∂μ → 0` by DCT
  let trunc (n : ℕ) (a : ℝ × ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) ((f : ℝ × ℝ → ℝ) a))
  have htrunc_bdd : ∀ n a, |trunc n a| ≤ (n : ℝ) := fun n a => by
    dsimp only [trunc]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have htrunc_diff_le : ∀ n a, ((f : ℝ × ℝ → ℝ) a - trunc n a) ^ 2 ≤ ((f : ℝ × ℝ → ℝ) a) ^ 2 := by
    intro n a
    set v := (f : ℝ × ℝ → ℝ) a
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [trunc]
    by_cases h1 : v ≤ (n : ℝ)
    · rw [min_eq_right h1]
      by_cases h2 : -(n : ℝ) ≤ v
      · rw [max_eq_right h2, sub_self, zero_pow two_ne_zero]; exact sq_nonneg v
      · rw [max_eq_left (le_of_not_ge h2)]; nlinarith
    · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by linarith)]; nlinarith
  have htrunc_tendsto : Tendsto (fun n : ℕ => ∫ a, ((f : ℝ × ℝ → ℝ) a - trunc n a) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _a : ℝ × ℝ, (0 : ℝ) ∂μ := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun a => ((f : ℝ × ℝ → ℝ) a) ^ 2) ?_ hf_sq ?_ ?_
    · intro n
      have hm : AEStronglyMeasurable (trunc n) μ :=
        (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable f)
      exact ((Lp.aestronglyMeasurable f).sub hm).pow 2
    · intro n
      refine Eventually.of_forall fun a => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact htrunc_diff_le n a
    · refine Eventually.of_forall fun a => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |(f : ℝ × ℝ → ℝ) a|)] with n hn
      have hle : |(f : ℝ × ℝ → ℝ) a| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have habs := abs_le.1 hle
      dsimp only [trunc]
      rw [min_eq_right habs.2, max_eq_right habs.1, sub_self, zero_pow two_ne_zero]
  have hev := (Metric.tendsto_atTop.1 htrunc_tendsto) ((ε / 2) ^ 2) (by positivity)
  obtain ⟨M, hM⟩ := hev
  have hM_le : ∫ a, ((f : ℝ × ℝ → ℝ) a - trunc M a) ^ 2 ∂μ ≤ (ε / 2) ^ 2 := by
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1.le
  -- Step 2: Approximate `trunc M` by a smooth test function `ψ` using `KernelTL2.exists_test_L2_approx_of_bdd`
  have htrunc_meas : AEStronglyMeasurable (trunc M) μ :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  obtain ⟨ψ, hψ_cd, hψ_per, hψ_supp, _, hψ_sq⟩ :=
    KernelTL2.exists_test_L2_approx_of_bdd hP hlo hlt (Nat.cast_nonneg M) (half_pos hε)
      htrunc_meas (htrunc_bdd M)
  have hψ : IsTestCyl P lo hi ψ := ⟨hψ_cd, hψ_per, hψ_supp⟩
  refine ⟨ψ, hψ, ?_⟩
  -- Triangle inequality in `L²(μ)`
  have htrunc_memLp : MemLp (trunc M) 2 μ := by
    have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
    exact MemLp.of_bound htrunc_meas (M : ℝ)
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact htrunc_bdd M a)
  have hnorm_sq : ∀ (h : Lp ℝ 2 μ), ‖h‖ ^ 2 = ∫ a, ((h : ℝ × ℝ → ℝ) a) ^ 2 ∂μ := fun h => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    congr 1; ext a; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hdist1 : ‖f - htrunc_memLp.toLp (trunc M)‖ ≤ ε / 2 := by
    have hsq : ‖f - htrunc_memLp.toLp (trunc M)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [hnorm_sq]
      have hae : (fun a => (((f - htrunc_memLp.toLp (trunc M) : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) a) ^ 2) =ᵐ[μ]
          fun a => ((f : ℝ × ℝ → ℝ) a - trunc M a) ^ 2 := by
        filter_upwards [Lp.coeFn_sub f (htrunc_memLp.toLp (trunc M)), htrunc_memLp.coeFn_toLp] with a h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [integral_congr_ae hae]; exact hM_le
    nlinarith [norm_nonneg (f - htrunc_memLp.toLp (trunc M)), hε]
  have hdist2 : ‖htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ‖ ≤ ε / 2 := by
    have hsq : ‖htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [hnorm_sq]
      have hae : (fun a => (((htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) a) ^ 2) =ᵐ[μ]
          fun a => (trunc M a - ψ a) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (htrunc_memLp.toLp (trunc M)) ((hψ.memLp_two hP hlo hlt).toLp ψ),
          htrunc_memLp.coeFn_toLp, (hψ.memLp_two hP hlo hlt).coeFn_toLp] with a h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      rw [integral_congr_ae hae]; exact hψ_sq
    nlinarith [norm_nonneg (htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ), hε]
  calc ‖f - (hψ.memLp_two hP hlo hlt).toLp ψ‖
      = ‖(f - htrunc_memLp.toLp (trunc M)) +
          (htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ)‖ := by
        congr 1; abel
    _ ≤ ‖f - htrunc_memLp.toLp (trunc M)‖ +
        ‖htrunc_memLp.toLp (trunc M) - (hψ.memLp_two hP hlo hlt).toLp ψ‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdist1 hdist2
    _ = ε := add_halves ε

private lemma measurable_toIocMod_zero' {L : ℝ} (hL : 0 < L) :
    Measurable (toIocMod hL 0) := by
  have heq : toIocMod hL 0 = fun x : ℝ => x - ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L := by
    ext x
    have hdiv : toIocDiv hL 0 x = ⌈x / L⌉ - 1 := by
      rw [toIocDiv_eq_iff]
      have h1 : ((⌈x / L⌉ - 1 : ℤ) : ℝ) * L < x := by
        have := Int.ceil_lt_add_one (x / L)
        have hlt : ((⌈x / L⌉ - 1 : ℤ) : ℝ) < x / L := by push_cast; linarith
        exact (lt_div_iff₀ hL).1 hlt
      have h2 : x ≤ (⌈x / L⌉ : ℝ) * L := (div_le_iff₀ hL).1 (Int.le_ceil (x / L))
      constructor
      · simp only [zsmul_eq_mul]; linarith
      · simp only [zero_add, zsmul_eq_mul]; push_cast; linarith
    have hmod := toIocMod_add_toIocDiv_zsmul hL 0 x
    rw [hdiv, zsmul_eq_mul] at hmod
    linarith
  rw [heq]
  have hcast : Measurable (fun n : ℤ => (n : ℝ)) := measurable_from_top
  exact measurable_id.sub
    ((hcast.comp ((Int.measurable_ceil.comp (measurable_id.div_const L)).sub measurable_const)).mul_const L)

/-- **Riesz representation of weak derivatives on the cylinder.**
Given `q ∈ L¹(cylμ P lo hi)` and a weak `(i, j)`-derivative bound `B ≥ 0`, there exists a
measurable `P`-periodic `g ∈ L²(cylμ P lo hi)` with `∫ g² ∂μ ≤ B²` representing `∂_x^i ∂_y^j q`. -/
theorem weakDeriv_exists {P lo hi B : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi) (hB : 0 ≤ B)
    {i j : ℕ} {q : ℝ × ℝ → ℝ} (hq_int : Integrable q (cylμ P lo hi))
    (hdual : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ a, ψ a ^ 2 ∂(cylμ P lo hi) ≤ 1 →
      |∫ a, q a * dxyAux i j ψ a ∂(cylμ P lo hi)| ≤ B) :
    ∃ g : ℝ × ℝ → ℝ,
      Measurable g ∧
      (∀ x y, g (x + P, y) = g (x, y)) ∧
      MemLp g 2 (cylμ P lo hi) ∧
      ∫ a, g a ^ 2 ∂(cylμ P lo hi) ≤ B ^ 2 ∧
      ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
        ∫ a, q a * dxyAux i j ψ a ∂(cylμ P lo hi) =
          (-1 : ℝ) ^ (i + j) * ∫ a, g a * ψ a ∂(cylμ P lo hi) := by
  let μ := cylμ P lo hi
  -- Define the dense submodule `V ⊆ Lp ℝ 2 μ` of test functions
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {f : Lp ℝ 2 μ | ∃ ψ, IsTestCyl P lo hi ψ ∧ (f : ℝ × ℝ → ℝ) =ᵐ[μ] ψ}
      zero_mem' := ⟨fun _ => 0, IsTestCyl.zero, Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro f₁ f₂ ⟨ψ₁, h₁, hae₁⟩ ⟨ψ₂, h₂, hae₂⟩
        refine ⟨fun a => ψ₁ a + ψ₂ a, h₁.add h₂, ?_⟩
        filter_upwards [Lp.coeFn_add f₁ f₂, hae₁, hae₂] with a ha h1 h2
        rw [ha, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c f ⟨ψ, h, hae⟩
        refine ⟨fun a => c * ψ a, h.smul c, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, hae] with a ha h1
        rw [ha, Pi.smul_apply, smul_eq_mul, h1] }
  -- Every element `v : V` has a UNIQUE test representative `rep v`
  let rep (v : V) : ℝ × ℝ → ℝ := Classical.choose v.2
  have hrep_spec (v : V) : IsTestCyl P lo hi (rep v) ∧ ((v : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) =ᵐ[μ] rep v :=
    Classical.choose_spec v.2
  have hrep_eq (v : V) {ψ : ℝ × ℝ → ℝ} (hψ : IsTestCyl P lo hi ψ)
      (hae : ((v : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) =ᵐ[μ] ψ) : rep v = ψ :=
    (hrep_spec v).1.eq_of_ae_eq hP hlo hlt hψ ((hrep_spec v).2.symm.trans hae)
  -- `dxyAux i j ψ` is bounded for every test function `ψ`, hence `q * dxyAux i j ψ` is integrable
  have hdxy_bdd : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ → ∃ M : ℝ, ∀ a : ℝ × ℝ, |dxyAux i j ψ a| ≤ M := by
    intro ψ hψ
    obtain ⟨hs, hp, δ, hδ, hz⟩ := hψ
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (fun a => |dxyAux i j ψ a|) :=
      ((hs.continuous_iteratedFDeriv (by simp)).eval_const e).abs
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine ⟨max M 0, fun a => ?_⟩
    by_cases hy : |a.2| ≤ hi
    · let x₀ : ℝ := toIocMod hP 0 a.1
      have hx₀ : x₀ ∈ Icc 0 P := by
        have h1 := toIocMod_mem_Ioc hP 0 a.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
      let m : ℤ := toIocDiv hP 0 a.1
      have hmod := toIocMod_add_toIocDiv_zsmul hP 0 a.1
      simp only [zsmul_eq_mul] at hmod
      have hshift_fn : (fun b : ℝ × ℝ => ψ (b + ((m : ℝ) * P, 0))) = ψ := by
        ext b
        have hper : Function.Periodic (fun x => ψ (x, b.2)) P := fun x => hp x b.2
        change ψ (b.1 + (m : ℝ) * P, b.2 + 0) = ψ b
        rw [add_zero]
        exact hper.int_mul m b.1
      have hiter : iteratedFDeriv ℝ (i + j) ψ a = iteratedFDeriv ℝ (i + j) ψ (x₀, a.2) := by
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i + j) (f := ψ)
          (((m : ℝ) * P, (0 : ℝ))) (x₀, a.2)
        have hpt : (x₀, a.2) + ((m : ℝ) * P, (0 : ℝ)) = a := by
          ext <;> simp [x₀, m, hmod]
        have hfn : (fun x : ℝ × ℝ => ψ (x + ((m : ℝ) * P, (0 : ℝ)))) = ψ := hshift_fn
        rw [hpt, hfn] at h1
        exact h1.symm
      have hval : |dxyAux i j ψ a| = |dxyAux i j ψ (x₀, a.2)| := by
        simp only [dxyAux, hiter]
      rw [hval]
      have := hM (x₀, a.2) ⟨hx₀, abs_le.1 hy⟩
      rw [Real.norm_eq_abs, abs_abs] at this
      exact this.trans (le_max_left _ _)
    · push Not at hy
      have hev : ψ =ᶠ[𝓝 a] fun _ => 0 := by
        have hopen : IsOpen {b : ℝ × ℝ | hi - δ < |b.2|} :=
          isOpen_lt continuous_const continuous_snd.abs
        filter_upwards [hopen.mem_nhds (by linarith : hi - δ < |a.2|)] with b hb
        exact hz b (Or.inr hb.le)
      have h0 : dxyAux i j ψ a = 0 := by
        dsimp only [dxyAux]
        rw [(hev.iteratedFDeriv ℝ (i + j)).self_of_nhds]
        cases h : i + j with
        | zero => simp
        | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      rw [h0, abs_zero]
      exact le_max_right _ _
  have hint_prod : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      Integrable (fun a => q a * dxyAux i j ψ a) μ := by
    intro ψ hψ
    obtain ⟨M, hM⟩ := hdxy_bdd ψ hψ
    have hcont : Continuous (dxyAux i j ψ) :=
      (hψ.1.continuous_iteratedFDeriv (by simp)).eval_const _
    refine (hq_int.norm.mul_const (max M 0)).mono'
      (hq_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM a).trans (le_max_left _ _)) (abs_nonneg _)
  -- Linear functional `L_V : V →ₗ[ℝ] ℝ` given by `v ↦ (-1)^(i+j) * ∫ q * dxyAux i j (rep v) ∂μ`
  let L_val (ψ : ℝ × ℝ → ℝ) : ℝ := (-1 : ℝ) ^ (i + j) * ∫ a, q a * dxyAux i j ψ a ∂μ
  have hL_add : ∀ {ψ₁ ψ₂}, IsTestCyl P lo hi ψ₁ → IsTestCyl P lo hi ψ₂ →
      L_val (fun a => ψ₁ a + ψ₂ a) = L_val ψ₁ + L_val ψ₂ := by
    intro ψ₁ ψ₂ h₁ h₂
    dsimp only [L_val]
    have hd : ∀ a, dxyAux i j (fun b => ψ₁ b + ψ₂ b) a = dxyAux i j ψ₁ a + dxyAux i j ψ₂ a := by
      intro a
      dsimp only [dxyAux]
      have h1 : iteratedFDeriv ℝ (i + j) (ψ₁ + ψ₂) a =
          iteratedFDeriv ℝ (i + j) ψ₁ a + iteratedFDeriv ℝ (i + j) ψ₂ a :=
        iteratedFDeriv_add_apply (h₁.1.of_le (by simp)).contDiffAt (h₂.1.of_le (by simp)).contDiffAt
      change iteratedFDeriv ℝ (i + j) (ψ₁ + ψ₂) a _ = _
      rw [h1]; rfl
    have hmul : (fun a => q a * dxyAux i j (fun b => ψ₁ b + ψ₂ b) a) =
        fun a => q a * dxyAux i j ψ₁ a + q a * dxyAux i j ψ₂ a := by
      ext a; rw [hd a, mul_add]
    rw [hmul, integral_add (hint_prod ψ₁ h₁) (hint_prod ψ₂ h₂), mul_add]
  have hL_smul : ∀ (c : ℝ) {ψ}, IsTestCyl P lo hi ψ →
      L_val (fun a => c * ψ a) = c * L_val ψ := by
    intro c ψ hψ
    dsimp only [L_val]
    have hd : ∀ a, dxyAux i j (fun b => c * ψ b) a = c * dxyAux i j ψ a := by
      intro a
      dsimp only [dxyAux]
      have h1 : iteratedFDeriv ℝ (i + j) (c • ψ) a = c • iteratedFDeriv ℝ (i + j) ψ a :=
        iteratedFDeriv_const_smul_apply (a := c) (hψ.1.of_le (by simp)).contDiffAt
      change iteratedFDeriv ℝ (i + j) (c • ψ) a _ = _
      rw [h1]; rfl
    have hmul : (fun a => q a * dxyAux i j (fun b => c * ψ b) a) =
        fun a => c * (q a * dxyAux i j ψ a) := by
      ext a; rw [hd a]; ring
    rw [hmul, integral_const_mul]; ring
  let L_lin : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => L_val (rep v)
      map_add' := fun v₁ v₂ => by
        have h1 : rep (v₁ + v₂) = fun a => rep v₁ a + rep v₂ a := by
          refine hrep_eq (v₁ + v₂) ((hrep_spec v₁).1.add (hrep_spec v₂).1) ?_
          rw [Submodule.coe_add]
          filter_upwards [Lp.coeFn_add (v₁ : Lp ℝ 2 μ) (v₂ : Lp ℝ 2 μ),
            (hrep_spec v₁).2, (hrep_spec v₂).2] with a ha h1 h2
          rw [ha, Pi.add_apply, h1, h2]
        rw [h1, hL_add (hrep_spec v₁).1 (hrep_spec v₂).1]
      map_smul' := fun c v => by
        have h1 : rep (c • v) = fun a => c * rep v a := by
          refine hrep_eq (c • v) ((hrep_spec v).1.smul c) ?_
          rw [Submodule.coe_smul]
          filter_upwards [Lp.coeFn_smul c (v : Lp ℝ 2 μ), (hrep_spec v).2] with a ha h1
          rw [ha, Pi.smul_apply, smul_eq_mul, h1]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [h1, hL_smul c (hrep_spec v).1] }
  -- Bound `|L_lin v| ≤ B * ‖v‖`
  have hL_bdd : ∀ v : V, ‖L_lin v‖ ≤ B * ‖v‖ := by
    intro v
    rw [Real.norm_eq_abs]
    have hnorm_v_sq : ‖v‖ ^ 2 = ∫ a, rep v a ^ 2 ∂μ := by
      have h1 : ‖(v : Lp ℝ 2 μ)‖ ^ 2 = ∫ a, (((v : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) a) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        congr 1; ext a; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      change ‖(v : Lp ℝ 2 μ)‖ ^ 2 = _
      rw [h1]
      exact integral_congr_ae (by filter_upwards [(hrep_spec v).2] with a ha; rw [ha])
    by_cases hv0 : ‖v‖ = 0
    · have hv_eq : (v : Lp ℝ 2 μ) = 0 := norm_eq_zero.1 hv0
      have hrep0 : rep v = fun _ => 0 := by
        refine hrep_eq v IsTestCyl.zero ?_
        rw [hv_eq]; exact Lp.coeFn_zero ℝ 2 μ
      have hL0 : L_lin v = 0 := by
        change (-1 : ℝ) ^ (i + j) * ∫ a, q a * dxyAux i j (rep v) a ∂μ = 0
        rw [hrep0]
        have hd0 : ∀ a, dxyAux i j (fun _ => (0 : ℝ)) a = 0 := fun a => by
          dsimp only [dxyAux]
          cases h : i + j with
          | zero => simp
          | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
        simp [hd0]
      rw [hL0, hv0, abs_zero, mul_zero]
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      let ψ₁ : ℝ × ℝ → ℝ := fun a => ‖v‖⁻¹ * rep v a
      have hψ₁ : IsTestCyl P lo hi ψ₁ := (hrep_spec v).1.smul ‖v‖⁻¹
      have hψ₁_L2 : ∫ a, ψ₁ a ^ 2 ∂μ ≤ 1 := by
        have heq : (fun a => ψ₁ a ^ 2) = fun a => (‖v‖ ^ 2)⁻¹ * rep v a ^ 2 := by
          ext a; dsimp only [ψ₁]; rw [mul_pow, inv_pow]
        rw [heq, integral_const_mul, ← hnorm_v_sq, inv_mul_cancel₀ (pow_ne_zero 2 hv_pos.ne')]
      have hb1 := hdual ψ₁ hψ₁ hψ₁_L2
      have hscale : L_val ψ₁ = ‖v‖⁻¹ * L_val (rep v) := hL_smul ‖v‖⁻¹ (hrep_spec v).1
      have habs_L : |L_val ψ₁| = |∫ a, q a * dxyAux i j ψ₁ a ∂μ| := by
        dsimp only [L_val]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hscale, abs_mul, abs_of_pos (inv_pos.2 hv_pos)] at habs_L
      have h2 : ‖v‖⁻¹ * |L_val (rep v)| ≤ B := by rw [habs_L]; exact hb1
      have h3 := mul_le_mul_of_nonneg_left h2 hv_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul, mul_comm] at h3
  -- Extend `L_lin` from dense submodule `V` to `Lp ℝ 2 μ`
  let L_clm : V →L[ℝ] ℝ := L_lin.mkContinuous B hL_bdd
  have hdense : DenseRange (V.subtypeL : V → Lp ℝ 2 μ) := by
    rw [Metric.denseRange_iff]
    intro f r hr
    obtain ⟨ψ, hψ, hdist⟩ := dense_test_Lp hP hlo hlt f (half_pos hr)
    let v : V := ⟨(hψ.memLp_two hP hlo hlt).toLp ψ, ⟨ψ, hψ, (hψ.memLp_two hP hlo hlt).coeFn_toLp⟩⟩
    refine ⟨v, ?_⟩
    rw [dist_eq_norm, show V.subtypeL v = (hψ.memLp_two hP hlo hlt).toLp ψ from rfl]
    exact lt_of_le_of_lt hdist (half_lt_self hr)
  have hL_ext_eq : ∀ v : V, (L_clm.extend V.subtypeL) (V.subtypeL v) = L_clm v :=
    ContinuousLinearMap.extend_eq L_clm hdense isometry_subtypeVal.isUniformInducing
  have hL_ext_norm : ‖L_clm.extend V.subtypeL‖ ≤ B := by
    have h1 := ContinuousLinearMap.opNorm_extend_le (N := 1) L_clm hdense (fun v => by simp)
    have h2 : ‖L_clm‖ ≤ B := LinearMap.mkContinuous_norm_le L_lin hB hL_bdd
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  -- Apply Hilbert Riesz representation `InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)`
  let G_lp : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (L_clm.extend V.subtypeL)
  have hG_norm : ‖G_lp‖ ≤ B := by
    rw [LinearIsometryEquiv.norm_map]; exact hL_ext_norm
  -- Construct a measurable `P`-periodic representative `g` of `G_lp`
  let g₁ : ℝ × ℝ → ℝ := (Lp.aestronglyMeasurable G_lp).mk (G_lp : ℝ × ℝ → ℝ)
  have hg₁_meas : Measurable g₁ := (Lp.aestronglyMeasurable G_lp).stronglyMeasurable_mk.measurable
  have hg₁_ae : (G_lp : ℝ × ℝ → ℝ) =ᵐ[μ] g₁ := (Lp.aestronglyMeasurable G_lp).ae_eq_mk
  let g : ℝ × ℝ → ℝ := fun a => g₁ (toIocMod hP 0 a.1, a.2)
  have hg_meas : Measurable g :=
    hg₁_meas.comp (((measurable_toIocMod_zero' hP).comp measurable_fst).prodMk measurable_snd)
  have hg_per : ∀ x y, g (x + P, y) = g (x, y) := fun x y => by
    simp only [g, toIocMod_add_right]
  have hg_ae : (G_lp : ℝ × ℝ → ℝ) =ᵐ[μ] g := by
    have h1 : g₁ =ᵐ[μ] g := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      dsimp only [g]
      rw [(toIocMod_eq_self hP).2 (by simpa only [zero_add] using ha.1)]
    exact hg₁_ae.trans h1
  have hg_memLp : MemLp g 2 μ := (Lp.memLp G_lp).ae_eq hg_ae
  have hg_sq : ∫ a, g a ^ 2 ∂μ ≤ B ^ 2 := by
    have h1 : ∫ a, g a ^ 2 ∂μ = ‖G_lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae] with a ha
      rw [← ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hG_norm 2
  refine ⟨g, hg_meas, hg_per, hg_memLp, hg_sq, fun ψ hψ => ?_⟩
  let v : V := ⟨(hψ.memLp_two hP hlo hlt).toLp ψ, ⟨ψ, hψ, (hψ.memLp_two hP hlo hlt).coeFn_toLp⟩⟩
  have hrep_v : rep v = ψ := hrep_eq v hψ (hψ.memLp_two hP hlo hlt).coeFn_toLp
  have hinner : ∫ a, g a * ψ a ∂μ = (L_clm.extend V.subtypeL) (V.subtypeL v) := by
    have hdual_eq : (L_clm.extend V.subtypeL) (V.subtypeL v) = inner ℝ G_lp (V.subtypeL v) := by
      have hinv : InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) G_lp = L_clm.extend V.subtypeL :=
        LinearIsometryEquiv.apply_symm_apply _ _
      rw [← hinv]
      rfl
    rw [hdual_eq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, (hψ.memLp_two hP hlo hlt).coeFn_toLp] with a ha hψa
    change g a * ψ a = inner ℝ ((G_lp : ℝ × ℝ → ℝ) a) (((hψ.memLp_two hP hlo hlt).toLp ψ : ℝ × ℝ → ℝ) a)
    rw [ha, hψa, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, hL_ext_eq v]
  change ∫ a, q a * dxyAux i j ψ a ∂μ = (-1 : ℝ) ^ (i + j) * ((-1 : ℝ) ^ (i + j) * ∫ a, q a * dxyAux i j (rep v) a ∂μ)
  rw [hrep_v, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Uniqueness of weak derivatives in `L²(cylμ P lo hi)`: if `g₁, g₂ ∈ L²(μ)` represent the same
weak `(i, j)`-derivative of `q`, then `g₁ =ᵐ[μ] g₂`. -/
lemma weakDeriv_unique {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {g₁ g₂ : ℝ × ℝ → ℝ} (h₁ : MemLp g₁ 2 (cylμ P lo hi)) (h₂ : MemLp g₂ 2 (cylμ P lo hi))
    (heq : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ a, g₁ a * ψ a ∂(cylμ P lo hi) = ∫ a, g₂ a * ψ a ∂(cylμ P lo hi)) :
    g₁ =ᵐ[cylμ P lo hi] g₂ := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hdiff_int : Integrable (fun a => g₁ a - g₂ a) μ := (h₁.sub h₂).integrable one_le_two
  have hdual0 : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ x y, ψ (x + P, y) = ψ (x, y)) →
      (∃ δ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → ψ a = 0) →
      ∫ a, ψ a ^ 2 ∂μ ≤ 1 → |∫ a, (g₁ a - g₂ a) * ψ a ∂μ| ≤ 0 := by
    intro ψ hcd hper hsupp _
    have hψ : IsTestCyl P lo hi ψ := ⟨hcd, hper, hsupp⟩
    have hsub : (fun a => (g₁ a - g₂ a) * ψ a) = fun a => g₁ a * ψ a - g₂ a * ψ a := by
      ext a; ring
    have hi1 : Integrable (fun a => g₁ a * ψ a) μ := h₁.integrable_mul (hψ.memLp_two hP hlo hlt)
    have hi2 : Integrable (fun a => g₂ a * ψ a) μ := h₂.integrable_mul (hψ.memLp_two hP hlo hlt)
    rw [hsub, integral_sub hi1 hi2, heq ψ hψ, sub_self, abs_zero]
  obtain ⟨_, hsq0⟩ := KernelTL2.L2_sq_le_of_test_bound hP hlo hlt le_rfl hdiff_int hdual0
  have hsq0' : ∫ a, (g₁ a - g₂ a) ^ 2 ∂μ ≤ 0 := by
    simpa only [μ, cylμ, cylE, zero_pow two_ne_zero] using hsq0
  have hzero_int : ∫ a, (g₁ a - g₂ a) ^ 2 ∂μ = 0 :=
    le_antisymm hsq0' (integral_nonneg fun _ => sq_nonneg _)
  have hsq_integrable : Integrable (fun a => (g₁ a - g₂ a) ^ 2) μ :=
    (memLp_two_iff_integrable_sq (h₁.sub h₂).aestronglyMeasurable).1 (h₁.sub h₂)
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq_integrable).1 hzero_int
  filter_upwards [hae_sq] with a ha
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (by simpa only [Pi.zero_apply] using ha))

/-! ### 2. Symmetry of `dxyAux` and `dyxAux` and `iteratedFDeriv` bound -/

private lemma deriv_xy_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (q : ℝ × ℝ) :
    deriv (fun x => deriv (fun y => f (x, y)) q.2) q.1 =
      deriv (fun y => deriv (fun x => f (x, y)) q.1) q.2 := by
  have hsym := (hf.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have h1 : deriv (fun x => deriv (fun y => f (x, y)) q.2) q.1 =
      fderiv ℝ (fderiv ℝ f) q (1, 0) (0, 1) := by
    have hinner : ∀ x, deriv (fun y => f (x, y)) q.2 = fderiv ℝ f (x, q.2) (0, 1) := fun x => by
      have hd : HasDerivAt (fun y : ℝ => f (x, y)) (fderiv ℝ f (x, q.2) (0, 1)) q.2 :=
        ((hf.differentiable (by norm_num) (x, q.2)).hasFDerivAt).comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 x).prodMk (hasDerivAt_id q.2))
      exact hd.deriv
    simp_rw [hinner]
    have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
      (((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable (by norm_num) q).hasFDerivAt
    have hcomp : HasDerivAt (fun x : ℝ => fderiv ℝ f (x, q.2) (0, 1))
        (fderiv ℝ (fderiv ℝ f) q (1, 0) (0, 1)) q.1 := by
      have h2 := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q hfd).comp_hasDerivAt q.1
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h2
    exact hcomp.deriv
  have h2 : deriv (fun y => deriv (fun x => f (x, y)) q.1) q.2 =
      fderiv ℝ (fderiv ℝ f) q (0, 1) (1, 0) := by
    have hinner : ∀ y, deriv (fun x => f (x, y)) q.1 = fderiv ℝ f (q.1, y) (1, 0) := fun y => by
      have hd : HasDerivAt (fun x : ℝ => f (x, y)) (fderiv ℝ f (q.1, y) (1, 0)) q.1 :=
        ((hf.differentiable (by norm_num) (q.1, y)).hasFDerivAt).comp_hasDerivAt q.1
          ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 y))
      exact hd.deriv
    simp_rw [hinner]
    have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) q :=
      (((contDiff_succ_iff_fderiv (n := 1)).1 hf).2.2.differentiable (by norm_num) q).hasFDerivAt
    have hcomp : HasDerivAt (fun y : ℝ => fderiv ℝ f (q.1, y) (1, 0))
        (fderiv ℝ (fderiv ℝ f) q (0, 1) (1, 0)) q.2 := by
      have h3 := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q hfd).comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h3
    exact hcomp.deriv
  rw [h1, h2]
  exact hsym.eq (1, 0) (0, 1)

/-- `dyxAux (j + 1) i f = deriv_y (dyxAux j i f)` for `C^{j + i + 1}` functions. -/
lemma dyxAux_succ_left {j i : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (j + i + 1 : ℕ) f) (q : ℝ × ℝ) :
    dyxAux (j + 1) i f q = deriv (fun y => dyxAux j i f (q.1, y)) q.2 := by
  have h1 : dyxAux (j + 1) i f q =
      fderiv ℝ (iteratedFDeriv ℝ (j + i) f) q (0, 1)
        (fun l : Fin (j + i) => if (l : ℕ) < j then (0, 1) else (1, 0)) := by
    dsimp only [dyxAux]
    have heq_idx : j + 1 + i = (j + i) + 1 := by omega
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
        iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
      intro n m h; subst h; intro v; rfl
    rw [hcast (j + 1 + i) (j + i + 1) heq_idx, iteratedFDeriv_succ_apply_left]
    refine congrArg₂ (fun a b => fderiv ℝ (iteratedFDeriv ℝ (j + i) f) q a b) ?_ ?_
    · simp only [Function.comp_apply, Fin.val_cast, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
    · funext l
      simp only [Function.comp_apply, Fin.tail, Fin.val_cast, Fin.val_succ, Nat.succ_lt_succ_iff]
  rw [h1]
  let v_ji : Fin (j + i) → ℝ × ℝ := fun l => if (l : ℕ) < j then (0, 1) else (1, 0)
  have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + i) f) q :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self (j + i)) q
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (j + i) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + i) => ℝ × ℝ) ℝ v_ji
  have hhd_slice : HasDerivAt (fun y : ℝ => (q.1, y)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have hhd_comp : HasDerivAt (fun y : ℝ => ev (iteratedFDeriv ℝ (j + i) f (q.1, y)))
      (ev ((fderiv ℝ (iteratedFDeriv ℝ (j + i) f) q) (0, 1))) q.2 :=
    ev.hasFDerivAt.comp_hasDerivAt q.2 (hdiff_iter.hasFDerivAt.comp_hasDerivAt q.2 hhd_slice)
  exact hhd_comp.deriv.symm

/-- For `ContDiff ℝ (i + j) f`, `dxyAux i j f = dyxAux j i f` everywhere. -/
lemma dxyAux_eq_dyxAux {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (i + j : ℕ) f) (q : ℝ × ℝ) :
    dxyAux i j f q = dyxAux j i f q := by
  induction i generalizing j q with
  | zero =>
    dsimp only [dxyAux, dyxAux]
    have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
        iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
      intro n m h; subst h; intro v; rfl
    rw [hcast (0 + j) (j + 0) (by omega)]
    congr 1; funext l; simp
  | succ i ihi =>
    induction j generalizing q with
    | zero =>
      dsimp only [dxyAux, dyxAux]
      have hcast : ∀ (n m : ℕ) (h : n = m) (v : Fin n → ℝ × ℝ),
          iteratedFDeriv ℝ n f q v = iteratedFDeriv ℝ m f q (v ∘ Fin.cast h.symm) := by
        intro n m h; subst h; intro v; rfl
      rw [hcast (i + 1 + 0) (0 + (i + 1)) (by omega)]
      congr 1; funext l
      simp only [Function.comp_apply, Fin.val_cast, Nat.not_lt_zero, ↓reduceIte]
      have hlt : (l : ℕ) < i + 1 := by omega
      simp [hlt]
    | succ j ihj =>
      have hf1 : ContDiff ℝ (i + (j + 1) + 1 : ℕ) f := hf.of_le (by norm_cast; omega)
      have hf2 : ContDiff ℝ (j + i + 2 : ℕ) f := hf.of_le (by norm_cast; omega)
      have hji_cd : ContDiff ℝ 2 (dyxAux j i f) := by
        have h := dyxAux_contDiff (j := j) (i := i) (m := j + i + 2) (by omega) hf2
        have h2 : ((j + i + 2 - (j + i) : ℕ) : WithTop ℕ∞) = 2 := by
          rw [show j + i + 2 - (j + i) = 2 by omega]; norm_cast
        rwa [h2] at h
      have hstep1 : dxyAux (i + 1) (j + 1) f q = deriv (fun x => dyxAux (j + 1) i f (x, q.2)) q.1 := by
        rw [dxyAux_succ_left hf1]
        congr 1; ext x
        exact ihi (hf.of_le (by norm_cast; omega)) (x, q.2)
      have hstep2 : ∀ x, dyxAux (j + 1) i f (x, q.2) = deriv (fun y => dyxAux j i f (x, y)) q.2 :=
        fun x => dyxAux_succ_left (hf.of_le (by norm_cast; omega)) (x, q.2)
      have hstep3 : ∀ y, deriv (fun x => dyxAux j i f (x, y)) q.1 = dyxAux j (i + 1) f (q.1, y) := by
        intro y
        have h1 : ∀ x, dyxAux j i f (x, y) = dxyAux i j f (x, y) :=
          fun x => (ihi (hf.of_le (by norm_cast; omega)) (x, y)).symm
        simp_rw [h1]
        rw [← dxyAux_succ_left (hf.of_le (by norm_cast; omega)) (q.1, y)]
        exact ihj (hf.of_le (by norm_cast; omega)) (q.1, y)
      rw [hstep1]
      simp_rw [hstep2]
      rw [deriv_xy_comm hji_cd q]
      simp_rw [hstep3]
      exact (dyxAux_succ_left (hf.of_le (by norm_cast; omega)) q).symm

/-- `dxyAux i (j + 1) f = deriv_y (dxyAux i j f)` for `C^{i + j + 1}` functions. -/
lemma dxyAux_succ_y {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (i + j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dxyAux i (j + 1) f q = deriv (fun y => dxyAux i j f (q.1, y)) q.2 := by
  rw [dxyAux_eq_dyxAux (hf.of_le (by exact_mod_cast le_refl (i + j + 1))),
    dyxAux_succ_left (hf.of_le (by exact_mod_cast (by omega : j + i + 1 ≤ i + j + 1)))]
  congr 1; ext y
  exact (dxyAux_eq_dyxAux (hf.of_le (by exact_mod_cast (by omega : i + j ≤ i + j + 1))) (q.1, y)).symm

/-- `dxyAux i j (deriv_x f) = dxyAux (i + 1) j f` for `C^{i + j + 1}` functions. -/
lemma dxyAux_deriv_x {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (i + j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dxyAux i j (fun p => deriv (fun x => f (x, p.2)) p.1) q = dxyAux (i + 1) j f q := by
  have hfx_cd : ContDiff ℝ (i + j : ℕ) (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
    have h1 : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) = fun p => fderiv ℝ f p (1, 0) := by
      ext p
      exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (((contDiff_succ_iff_fderiv (n := i + j)).1 hf).2.2)
  rw [dxyAux_eq_dyxAux hfx_cd q, dyxAux_deriv_x (hf.of_le (by norm_cast; omega)) q,
    ← dxyAux_eq_dyxAux (hf.of_le (by norm_cast; omega)) q]

/-- `dxyAux i j (deriv_y f) = dxyAux i (j + 1) f` for `C^{i + j + 1}` functions. -/
lemma dxyAux_deriv_y {i j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (i + j + 1 : ℕ) f) (q : ℝ × ℝ) :
    dxyAux i j (fun p => deriv (fun y => f (p.1, y)) p.2) q = dxyAux i (j + 1) f q := by
  induction i generalizing j q with
  | zero =>
    have hfy_cd : ContDiff ℝ (j : ℕ) (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
      have h1 : (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1) := by
        ext p
        exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [h1]
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (((contDiff_succ_iff_fderiv (n := j)).1 (hf.of_le (by norm_cast; omega))).2.2)
    rw [dxyAux_eq_dyxAux (by simpa using hfy_cd) q,
      dyxAux_deriv_y (hf.of_le (by exact_mod_cast (by omega : j + 1 ≤ 0 + j + 1))) q,
      ← dxyAux_eq_dyxAux (hf.of_le (by exact_mod_cast (by omega : 0 + (j + 1) ≤ 0 + j + 1))) q]
  | succ i ih =>
    have hfy_cd : ContDiff ℝ (i + j + 1 : ℕ) (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) := by
      have h1 : (fun p : ℝ × ℝ => deriv (fun y => f (p.1, y)) p.2) = fun p => fderiv ℝ f p (0, 1) := by
        ext p
        exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
      rw [h1]
      have hf' : ContDiff ℝ (((i + j + 1 : ℕ) : WithTop ℕ∞) + 1) f :=
        hf.of_le (by exact_mod_cast (by omega : i + j + 2 ≤ i + 1 + j + 1))
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (((contDiff_succ_iff_fderiv (n := (i + j + 1 : ℕ))).1 hf').2.2)
    rw [dxyAux_succ_left hfy_cd q]
    have hcongr : ∀ x, dxyAux i j (fun p => deriv (fun y => f (p.1, y)) p.2) (x, q.2) =
        dxyAux i (j + 1) f (x, q.2) :=
      fun x => ih (hf.of_le (by norm_cast; omega)) (x, q.2)
    simp_rw [hcongr]
    exact (dxyAux_succ_left (hf.of_le (by norm_cast; omega)) q).symm

/-- Integration by parts with `dxyAux` on both sides for `C^{i+j}` `P`-periodic functions. -/
lemma ibp_dxyAux_cyl {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f ψ : ℝ × ℝ → ℝ}
    (hf_cd : ContDiff ℝ (i + j : ℕ) f)
    (hf_per : ∀ q : ℝ × ℝ, f (q.1 + P, q.2) = f q)
    (hψ : IsTestCyl P lo hi ψ) :
    ∫ q, f q * dxyAux i j ψ q ∂(cylμ P lo hi) =
      (-1 : ℝ) ^ (i + j) * ∫ q, dxyAux i j f q * ψ q ∂(cylμ P lo hi) := by
  let N : ℝ := P / (2 * π)
  have hN : 0 < N := by positivity
  have h2piN : 2 * π * N = P := by dsimp only [N]; field_simp [Real.pi_pos.ne']
  obtain ⟨hψ_cd, hψ_per, δ, hδ, hψ_zero⟩ := hψ
  have hibp := TailDxT.ibp_dxy_cyl hN hlo hlt hf_cd
    (fun q => by rw [h2piN]; exact hf_per q) hψ_cd
    (fun q => by rw [h2piN]; exact hψ_per q.1 q.2) hδ hψ_zero
  simp only [h2piN] at hibp
  dsimp only [cylμ, cylE]
  rw [hibp]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only; rw [dxyAux_eq_dyxAux hf_cd q]

/-- Operator norm bound for `iteratedFDeriv ℝ k f q` in terms of `dxyAux i (k - i) f q`. -/
lemma norm_iteratedFDeriv_le_sum_dxyAux {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (k : ℕ) f)
    (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k f q‖ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k - i) f q| := by
  induction k generalizing f q with
  | zero =>
    simp [norm_iteratedFDeriv_zero, dxyAux_zero_zero]
  | succ k ih =>
    let ev10 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    let ev01 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    let fx : ℝ × ℝ → ℝ := fun p => deriv (fun x => f (x, p.2)) p.1
    let fy : ℝ × ℝ → ℝ := fun p => deriv (fun y => f (p.1, y)) p.2
    have hfd_cd : ContDiff ℝ (k : ℕ) (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := k)).1 hf).2.2
    have hfx_eq : fx = ev10 ∘ fderiv ℝ f := by
      ext p; dsimp only [fx, ev10, Function.comp_apply, ContinuousLinearMap.apply_apply]
      exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    have hfy_eq : fy = ev01 ∘ fderiv ℝ f := by
      ext p; dsimp only [fy, ev01, Function.comp_apply, ContinuousLinearMap.apply_apply]
      exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    have hfx_cd : ContDiff ℝ (k : ℕ) fx := by rw [hfx_eq]; exact ev10.contDiff.comp hfd_cd
    have hfy_cd : ContDiff ℝ (k : ℕ) fy := by rw [hfy_eq]; exact ev01.contDiff.comp hfd_cd
    refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun i _ => by positivity) fun v => ?_
    have hlast : v (Fin.last k) = (v (Fin.last k)).1 • ((1 : ℝ), (0 : ℝ)) +
        (v (Fin.last k)).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hstep : iteratedFDeriv ℝ (k + 1) f q v =
        (v (Fin.last k)).1 * iteratedFDeriv ℝ k fx q (Fin.init v) +
        (v (Fin.last k)).2 * iteratedFDeriv ℝ k fy q (Fin.init v) := by
      conv_lhs => rw [iteratedFDeriv_succ_apply_right, hlast]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : iteratedFDeriv ℝ k fx q (Fin.init v) =
          (iteratedFDeriv ℝ k (fderiv ℝ f) q (Fin.init v)) (1, 0) := by
        rw [hfx_eq, ev10.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) (i := k) le_rfl]; rfl
      have h2 : iteratedFDeriv ℝ k fy q (Fin.init v) =
          (iteratedFDeriv ℝ k (fderiv ℝ f) q (Fin.init v)) (0, 1) := by
        rw [hfy_eq, ev01.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) (i := k) le_rfl]; rfl
      rw [h1, h2]
    have hprod_eq : ∏ l : Fin (k + 1), ‖v l‖ = (∏ l : Fin k, ‖Fin.init v l‖) * ‖v (Fin.last k)‖ := by
      rw [Fin.prod_univ_castSucc]; rfl
    have h1_le : |(v (Fin.last k)).1| ≤ ‖v (Fin.last k)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le _
    have h2_le : |(v (Fin.last k)).2| ≤ ‖v (Fin.last k)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_snd_le _
    have hnorm_sum : ‖iteratedFDeriv ℝ k fx q‖ + ‖iteratedFDeriv ℝ k fy q‖ ≤
        ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * |dxyAux i (k + 1 - i) f q| := by
      have ihx := ih hfx_cd q
      have ihy := ih hfy_cd q
      have hfx_dxy : ∀ i ∈ Finset.range (k + 1), |dxyAux i (k - i) fx q| = |dxyAux (i + 1) (k - i) f q| := by
        intro i hi
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [dxyAux_deriv_x (hf.of_le (by norm_cast; omega)) q]
      have hfy_dxy : ∀ i ∈ Finset.range (k + 1), |dxyAux i (k - i) fy q| = |dxyAux i (k + 1 - i) f q| := by
        intro i hi
        have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [dxyAux_deriv_y (hf.of_le (by norm_cast; omega)) q, show k - i + 1 = k + 1 - i by omega]
      -- Combine the two sums using Pascal's identity
      have hsum_eq :
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux (i + 1) (k - i) f q|) +
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k + 1 - i) f q|) =
          ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * |dxyAux i (k + 1 - i) f q| := by
        rw [Finset.sum_range_succ' (f := fun i => ((k + 1).choose i : ℝ) * |dxyAux i (k + 1 - i) f q|)]
        rw [Finset.sum_range_succ' (f := fun i => (k.choose i : ℝ) * |dxyAux i (k + 1 - i) f q|)]
        rw [Finset.sum_range_succ (f := fun i => (k.choose i : ℝ) * |dxyAux (i + 1) (k - i) f q|)]
        have hchoose_add : ∀ i ∈ Finset.range k,
            ((k + 1).choose (i + 1) : ℝ) * |dxyAux (i + 1) (k + 1 - (i + 1)) f q| =
            (k.choose i : ℝ) * |dxyAux (i + 1) (k - i) f q| +
              (k.choose (i + 1) : ℝ) * |dxyAux (i + 1) (k + 1 - (i + 1)) f q| := by
          intro i _
          rw [Nat.choose_succ_succ, Nat.cast_add, show k + 1 - (i + 1) = k - i by omega]
          ring
        rw [Finset.sum_range_succ (f := fun i => ((k + 1).choose (i + 1) : ℝ) * |dxyAux (i + 1) (k + 1 - (i + 1)) f q|)]
        rw [Finset.sum_congr rfl hchoose_add, Finset.sum_add_distrib]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one, one_mul,
          show k + 1 - (k + 1) = 0 by omega]
        ring
      calc ‖iteratedFDeriv ℝ k fx q‖ + ‖iteratedFDeriv ℝ k fy q‖
          ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k - i) fx q|) +
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k - i) fy q|) :=
            add_le_add ihx ihy
        _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux (i + 1) (k - i) f q|) +
              (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k + 1 - i) f q|) := by
            congr 1
            · exact Finset.sum_congr rfl fun i hi => by rw [hfx_dxy i hi]
            · exact Finset.sum_congr rfl fun i hi => by rw [hfy_dxy i hi]
        _ = ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * |dxyAux i (k + 1 - i) f q| := hsum_eq
    rw [Real.norm_eq_abs, hstep, hprod_eq]
    calc |(v (Fin.last k)).1 * iteratedFDeriv ℝ k fx q (Fin.init v) +
            (v (Fin.last k)).2 * iteratedFDeriv ℝ k fy q (Fin.init v)|
        ≤ |(v (Fin.last k)).1| * ‖iteratedFDeriv ℝ k fx q (Fin.init v)‖ +
            |(v (Fin.last k)).2| * ‖iteratedFDeriv ℝ k fy q (Fin.init v)‖ := by
          simpa only [Real.norm_eq_abs, abs_mul] using
            abs_add_le ((v (Fin.last k)).1 * iteratedFDeriv ℝ k fx q (Fin.init v))
              ((v (Fin.last k)).2 * iteratedFDeriv ℝ k fy q (Fin.init v))
      _ ≤ ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k fx q‖ * ∏ l : Fin k, ‖Fin.init v l‖) +
            ‖v (Fin.last k)‖ * (‖iteratedFDeriv ℝ k fy q‖ * ∏ l : Fin k, ‖Fin.init v l‖) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul h1_le ((iteratedFDeriv ℝ k fx q).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
          · exact mul_le_mul h2_le ((iteratedFDeriv ℝ k fy q).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = (‖iteratedFDeriv ℝ k fx q‖ + ‖iteratedFDeriv ℝ k fy q‖) *
            ((∏ l : Fin k, ‖Fin.init v l‖) * ‖v (Fin.last k)‖) := by ring
      _ ≤ (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * |dxyAux i (k + 1 - i) f q|) *
            ((∏ l : Fin k, ‖Fin.init v l‖) * ‖v (Fin.last k)‖) :=
          mul_le_mul_of_nonneg_right hnorm_sum (by positivity)

/-! ### 3. 1D/2D smooth mollifier and inward-dilation `H^m_J` smooth approximation -/

/-- Normalized 1D smooth bump supported in `(-1, 1)` with `∫ = 1`. -/
def stdBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Rescaled 1D smooth mollifier supported in `(-ε, ε)` with `∫ = 1`. -/
def moll1D (ε : ℝ) (u : ℝ) : ℝ := ε⁻¹ * stdBump1D.normed volume (u / ε)

lemma moll1D_smooth {ε : ℝ} : ContDiff ℝ ∞ (moll1D ε) :=
  contDiff_const.mul (stdBump1D.contDiff_normed.comp (contDiff_id.div_const ε))

lemma moll1D_nonneg {ε : ℝ} (hε : 0 < ε) (u : ℝ) : 0 ≤ moll1D ε u :=
  mul_nonneg (inv_nonneg.2 hε.le) (stdBump1D.nonneg_normed _)

lemma moll1D_zero_of_le {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : ε ≤ |u|) : moll1D ε u = 0 := by
  dsimp only [moll1D]
  have hnot : u / ε ∉ Function.support (stdBump1D.normed volume) := by
    rw [stdBump1D.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_div, abs_of_pos hε]
    exact not_lt.2 ((one_le_div hε).2 hu)
  rw [Function.notMem_support.1 hnot, mul_zero]

lemma moll1D_integral {ε : ℝ} (hε : 0 < ε) : ∫ u : ℝ, moll1D ε u = 1 := by
  dsimp only [moll1D]
  have hdiv : (fun u : ℝ => stdBump1D.normed volume (u / ε)) =
      fun u : ℝ => stdBump1D.normed volume (ε⁻¹ * u) := by
    ext u; rw [div_eq_inv_mul]
  rw [integral_const_mul, hdiv, Measure.integral_comp_mul_left (stdBump1D.normed volume) ε⁻¹,
    inv_inv, abs_of_pos hε, smul_eq_mul, stdBump1D.integral_normed, mul_one,
    inv_mul_cancel₀ hε.ne']

lemma moll1D_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (moll1D ε) volume := by
  have hsupp : HasCompactSupport (moll1D ε) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    have hlt : |u| < ε := lt_of_not_ge (fun h => hu (moll1D_zero_of_le hε h))
    exact abs_le.1 hlt.le
  exact moll1D_smooth.continuous.integrable_of_hasCompactSupport hsupp

/-- `P`-periodicized 1D mollifier for `0 < ε < P / 4`. -/
def mollPer (P ε : ℝ) (hP : 0 < P) (t : ℝ) : ℝ :=
  moll1D ε (toIocMod hP (-P / 2) t)

lemma mollPer_periodic {P ε : ℝ} (hP : 0 < P) (t : ℝ) :
    mollPer P ε hP (t + P) = mollPer P ε hP t := by
  simp only [mollPer, toIocMod_add_right]

lemma mollPer_nonneg {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (t : ℝ) :
    0 ≤ mollPer P ε hP t := moll1D_nonneg hε _

lemma mollPer_eq_moll1D_of_abs {P ε : ℝ} (hP : 0 < P) {t : ℝ} (ht : |t| < P / 2) :
    mollPer P ε hP t = moll1D ε t := by
  dsimp only [mollPer]
  have hmem : t ∈ Ioc (-P / 2) (-P / 2 + P) := by
    have h := abs_lt.1 ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [(toIocMod_eq_self hP).2 hmem]

lemma mollPer_smooth {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (hεP : ε < P / 4) :
    ContDiff ℝ ∞ (mollPer P ε hP) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let u : ℝ := toIocMod hP (-P / 2) t
  let m : ℤ := toIocDiv hP (-P / 2) t
  have hu_mem : u ∈ Ioc (-P / 2) (-P / 2 + P) := toIocMod_mem_Ioc hP (-P / 2) t
  have hu_eq : u + (m : ℝ) * P = t := by
    simpa only [u, m, zsmul_eq_mul] using toIocMod_add_toIocDiv_zsmul hP (-P / 2) t
  by_cases hu_small : |u| < 3 * P / 8
  · -- Near `t`, `toIocMod hP (-P/2) s = s - m * P` identically
    have hev : mollPer P ε hP =ᶠ[𝓝 t] fun s => moll1D ε (s - (m : ℝ) * P) := by
      have hopen : IsOpen (Ioo (t - P / 8) (t + P / 8)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with s hs
      dsimp only [mollPer]
      have hs_mem : s - (m : ℝ) * P ∈ Ioc (-P / 2) (-P / 2 + P) := by
        have h1 := abs_lt.1 hu_small
        exact ⟨by linarith [hs.1, hu_eq, h1.1], by linarith [hs.2, hu_eq, h1.2]⟩
      have hmod : toIocMod hP (-P / 2) s = s - (m : ℝ) * P := by
        have h1 : toIocMod hP (-P / 2) ((s - (m : ℝ) * P) + (m : ℝ) * P) =
            toIocMod hP (-P / 2) (s - (m : ℝ) * P) := by
          simpa only [zsmul_eq_mul] using toIocMod_add_zsmul hP (-P / 2) (s - (m : ℝ) * P) m
        rw [sub_add_cancel] at h1
        rw [h1, (toIocMod_eq_self hP).2 hs_mem]
      rw [hmod]
    exact ((moll1D_smooth.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hev
  · -- Near `t`, `|toIocMod| ≥ P / 4 > ε`, so `mollPer = 0` identically
    push Not at hu_small
    have hev : mollPer P ε hP =ᶠ[𝓝 t] fun _ => 0 := by
      have hopen : IsOpen (Ioo (t - P / 16) (t + P / 16)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with s hs
      dsimp only [mollPer]
      refine moll1D_zero_of_le hε ?_
      -- Distance of `s` from `ℤ * P` is at least `3P/8 - P/16 = 5P/16 > P/4 > ε`
      set v := toIocMod hP (-P / 2) s
      set k := toIocDiv hP (-P / 2) s
      have hv_eq : v + (k : ℝ) * P = s := by
        simpa only [v, k, zsmul_eq_mul] using toIocMod_add_toIocDiv_zsmul hP (-P / 2) s
      by_contra hlt_v
      push Not at hlt_v
      -- Then `|u - v + (m - k) * P| = |t - s| < P / 16`, impossible since `|u| ≥ 3P/8`, `|v| < ε < P/4`, `|u| ≤ P/2`!
      have hdiff : |(u - v) + ((m - k : ℤ) : ℝ) * P| < P / 16 := by
        have h1 : (u - v) + ((m - k : ℤ) : ℝ) * P = t - s := by push_cast; linarith [hu_eq, hv_eq]
        rw [h1]; exact abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hmk0 : m - k = 0 := by
        by_contra hne
        have hge1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by
          have : (1 : ℤ) ≤ |m - k| := Int.one_le_abs hne
          exact_mod_cast this
        have hPge : P ≤ |((m - k : ℤ) : ℝ) * P| := by
          rw [abs_mul, abs_of_pos hP]; nlinarith
        have huv : |u - v| ≤ P / 2 + P / 4 := by
          have hu_le : |u| ≤ P / 2 := abs_le.2 ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
          have hv_le : |v| ≤ P / 4 := (hlt_v.trans hεP).le
          calc |u - v| ≤ |u| + |v| := abs_sub u v
            _ ≤ P / 2 + P / 4 := add_le_add hu_le hv_le
        have htri : |((m - k : ℤ) : ℝ) * P| - |u - v| ≤ |(u - v) + ((m - k : ℤ) : ℝ) * P| := by
          have := abs_sub_abs_le_abs_sub (((m - k : ℤ) : ℝ) * P) (-(u - v))
          rw [abs_neg, sub_neg_eq_add, add_comm] at this
          exact this
        linarith
      rw [hmk0, Int.cast_zero, zero_mul, add_zero] at hdiff
      have htri : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma mollPer_integral {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (hεP : ε < P / 4) (x : ℝ) :
    ∫ x' in Ioc 0 P, mollPer P ε hP (x - x') = 1 := by
  have hper : Function.Periodic (fun t => mollPer P ε hP t) P := mollPer_periodic hP
  have h1 : ∫ x' in Ioc 0 P, mollPer P ε hP (x - x') = ∫ u in Ioc (-P / 2) (-P / 2 + P), mollPer P ε hP u := by
    rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub := intervalIntegral.integral_comp_sub_left (fun t => mollPer P ε hP t) x (a := 0) (b := P)
    rw [sub_zero] at hsub
    rw [hsub]
    have hneg : ∫ t in (x - P)..x, mollPer P ε hP t = ∫ t in (-P / 2)..(-P / 2 + P), mollPer P ε hP t := by
      have ha := hper.intervalIntegral_add_eq (x - P) (-P / 2)
      rwa [sub_add_cancel] at ha
    exact hneg
  rw [h1]
  have hcongr : ∀ u ∈ Ioc (-P / 2) (-P / 2 + P), mollPer P ε hP u = moll1D ε u := fun u hu => by
    dsimp only [mollPer]; rw [(toIocMod_eq_self hP).2 hu]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hsupp_sub : Function.support (moll1D ε) ⊆ Ioc (-P / 2) (-P / 2 + P) := by
    intro u hu
    have hlt : |u| < ε := lt_of_not_ge (fun h => Function.mem_support.1 hu (moll1D_zero_of_le hε h))
    have h := abs_lt.1 (lt_trans hlt hεP)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => Function.notMem_support.1 (fun hs => hu (hsupp_sub hs)))]
  exact moll1D_integral hε

lemma mollPer_integral_left {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) (hεP : ε < P / 4) (x' : ℝ) :
    ∫ x in Ioc 0 P, mollPer P ε hP (x - x') = 1 := by
  have hper : Function.Periodic (fun t => mollPer P ε hP t) P := mollPer_periodic hP
  have h1 : ∫ x in Ioc 0 P, mollPer P ε hP (x - x') = ∫ u in Ioc (-P / 2) (-P / 2 + P), mollPer P ε hP u := by
    rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub := intervalIntegral.integral_comp_sub_right (fun t => mollPer P ε hP t) x' (a := 0) (b := P)
    rw [zero_sub] at hsub
    rw [hsub]
    have ha := hper.intervalIntegral_add_eq (-x') (-P / 2)
    rwa [show -x' + P = P - x' by ring] at ha
  rw [h1]
  have hcongr : ∀ u ∈ Ioc (-P / 2) (-P / 2 + P), mollPer P ε hP u = moll1D ε u := fun u hu => by
    dsimp only [mollPer]; rw [(toIocMod_eq_self hP).2 hu]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hsupp_sub : Function.support (moll1D ε) ⊆ Ioc (-P / 2) (-P / 2 + P) := by
    intro u hu
    have hlt : |u| < ε := lt_of_not_ge (fun h => Function.mem_support.1 hu (moll1D_zero_of_le hε h))
    have h := abs_lt.1 (lt_trans hlt hεP)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => Function.notMem_support.1 (fun hs => hu (hsupp_sub hs)))]
  exact moll1D_integral hε

/-- Smooth sign function equal to `+1` on `[lo / 4, ∞)` and `-1` on `(-∞, -lo / 4]`. -/
def stepSign (lo : ℝ) (y : ℝ) : ℝ :=
  2 * (∫ t in (-lo / 4)..y, moll1D (lo / 4) t) - 1

lemma stepSign_smooth {lo : ℝ} : ContDiff ℝ ∞ (stepSign lo) := by
  have hprim : ContDiff ℝ ∞ (fun y : ℝ => ∫ t in (-lo / 4)..y, moll1D (lo / 4) t) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y => (intervalIntegral.integral_hasDerivAt_right
      (moll1D_smooth.continuous.intervalIntegrable _ _)
      (moll1D_smooth.continuous.stronglyMeasurableAtFilter _ _)
      moll1D_smooth.continuous.continuousAt).differentiableAt, ?_⟩
    have hder : deriv (fun y : ℝ => ∫ t in (-lo / 4)..y, moll1D (lo / 4) t) = moll1D (lo / 4) := by
      ext y
      exact (intervalIntegral.integral_hasDerivAt_right
        (moll1D_smooth.continuous.intervalIntegrable _ _)
        (moll1D_smooth.continuous.stronglyMeasurableAtFilter _ _)
        moll1D_smooth.continuous.continuousAt).deriv
    rw [hder]
    exact moll1D_smooth
  exact (contDiff_const.mul hprim).sub contDiff_const

lemma stepSign_eq_one {lo y : ℝ} (hlo : 0 < lo) (hy : lo / 4 ≤ y) : stepSign lo y = 1 := by
  dsimp only [stepSign]
  have h1 : ∫ t in (-lo / 4)..y, moll1D (lo / 4) t = ∫ t : ℝ, moll1D (lo / 4) t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    refine moll1D_zero_of_le (by linarith) ?_
    by_contra hlt
    push Not at hlt
    have h := abs_lt.1 hlt
    exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [h1, moll1D_integral (by linarith)]; norm_num

lemma stepSign_eq_neg_one {lo y : ℝ} (hlo : 0 < lo) (hy : y ≤ -lo / 4) : stepSign lo y = -1 := by
  dsimp only [stepSign]
  have h0 : ∫ t in (-lo / 4)..y, moll1D (lo / 4) t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_ge hy] at ht
    refine moll1D_zero_of_le (by linarith) ?_
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
  rw [h0]; norm_num

/-- Smooth inward dilation on `cylE lo hi`: contracts each band `[lo, hi]` and `[-hi, -lo]`
strictly inside itself by factor `1 - δ`. -/
def inwardY (lo hi δ : ℝ) (y : ℝ) : ℝ :=
  (1 - δ) * y + δ * ((lo + hi) / 2) * stepSign lo y

lemma inwardY_smooth {lo hi δ : ℝ} : ContDiff ℝ ∞ (inwardY lo hi δ) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul stepSign_smooth)

lemma inwardY_pos_band {lo hi δ y : ℝ} (hlo : 0 < lo) (hy : lo / 4 ≤ y) :
    inwardY lo hi δ y = (1 - δ) * y + δ * ((lo + hi) / 2) := by
  dsimp only [inwardY]; rw [stepSign_eq_one hlo hy, mul_one]

lemma inwardY_neg_band {lo hi δ y : ℝ} (hlo : 0 < lo) (hy : y ≤ -lo / 4) :
    inwardY lo hi δ y = (1 - δ) * y - δ * ((lo + hi) / 2) := by
  dsimp only [inwardY]; rw [stepSign_eq_neg_one hlo hy]; ring

lemma inwardY_mem_interior {lo hi δ y : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : y ∈ cylE lo hi) :
    lo + δ * (hi - lo) / 2 ≤ |inwardY lo hi δ y| ∧
    |inwardY lo hi δ y| ≤ hi - δ * (hi - lo) / 2 := by
  rcases hy with hneg | hpos
  · rw [inwardY_neg_band hlo (by linarith [hneg.2])]
    have hnonpos : (1 - δ) * y - δ * ((lo + hi) / 2) ≤ 0 := by nlinarith [hneg.2]
    rw [abs_of_nonpos hnonpos]
    constructor <;> nlinarith [hneg.1, hneg.2]
  · rw [inwardY_pos_band hlo (by linarith [hpos.1])]
    have hnonneg : 0 ≤ (1 - δ) * y + δ * ((lo + hi) / 2) := by nlinarith [hpos.1]
    rw [abs_of_nonneg hnonneg]
    constructor <;> nlinarith [hpos.1, hpos.2]

/-- Smooth inward-dilated 2D mollification on the cylinder `cylμ P lo hi`. -/
def inwardMoll (P lo hi δ ε : ℝ) (hP : 0 < P) (q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ p, (mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)) * q p ∂(cylμ P lo hi)

lemma inwardMoll_periodic {P lo hi δ ε : ℝ} (hP : 0 < P) (q : ℝ × ℝ → ℝ) (x y : ℝ) :
    inwardMoll P lo hi δ ε hP q (x + P, y) = inwardMoll P lo hi δ ε hP q (x, y) := by
  dsimp only [inwardMoll]
  congr 1; ext p
  rw [show x + P - p.1 = (x - p.1) + P by ring, mollPer_periodic hP]

/-- General smoothness of an integral against a jointly `C^∞` kernel on `cylμ P lo hi`. -/
lemma contDiff_integral_smooth_kernel {P lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hF_smooth : ContDiff ℝ ∞ (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => F ap.1 ap.2))
    {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi)) :
    ContDiff ℝ ∞ (fun a => ∫ p, F a p * q p ∂(cylμ P lo hi)) := by
  rw [contDiff_infty]
  intro m
  rw [contDiff_iff_contDiffAt]
  intro a₀
  let K : ℝ × ℝ → ℝ × ℝ → ℝ := fun a p => F a p * q p
  let Cbox : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    Metric.closedBall a₀ 1 ×ˢ (Icc 0 P ×ˢ Icc (-hi) hi)
  have hCbox_comp : IsCompact Cbox :=
    (isCompact_closedBall a₀ 1).prod (isCompact_Icc.prod isCompact_Icc)
  let inlL : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hcomp_inl : ∀ (k : ℕ) (a p : ℝ × ℝ),
      iteratedFDeriv ℝ k (fun b => F b p) a =
        (iteratedFDeriv ℝ k (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => F ap.1 ap.2) (a, p)).compContinuousLinearMap
          (fun _ : Fin k => inlL) := by
    intro k a p
    let F₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ap => F ap.1 ap.2
    let aff : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun b => inlL b + (0, p)
    have hfn : (fun b => F b p) = F₂ ∘ aff := by ext b; simp [F₂, aff, inlL]
    rw [hfn]
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := k) (f := F₂) ((0 : ℝ × ℝ), p) (inlL a)
    have h2 := inlL.iteratedFDeriv_comp_right (f := fun b => F₂ (b + (0, p)))
      ((hF_smooth.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const))
      a (i := k) le_rfl
    have hpt : inlL a + (0, p) = (a, p) := by simp [inlL]
    rw [hpt] at h1
    simpa only [Function.comp_def, aff, h1] using h2
  have hbound_k : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ Metric.ball a₀ 1, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi,
      ‖iteratedFDeriv ℝ k (fun b => F b p) a‖ ≤ M := by
    intro k
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => (ℝ × ℝ) × (ℝ × ℝ)) ℝ →ₗ[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ :=
      { toFun := fun T => T.compContinuousLinearMap (fun _ => inlL)
        map_add' := fun T₁ T₂ => by ext v; simp
        map_smul' := fun c T => by ext v; simp }
    have hL_cont : Continuous L := (L.mkContinuous 1 fun T => by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      have h2 : ∀ i, ‖inlL (v i)‖ = ‖v i‖ := fun i => by simp [inlL, Prod.norm_def]
      calc ‖(L T) v‖ = ‖T (fun i => inlL (v i))‖ := rfl
        _ ≤ ‖T‖ * ∏ i, ‖inlL (v i)‖ := T.le_opNorm _
        _ = 1 * ‖T‖ * ∏ i, ‖v i‖ := by simp only [h2, one_mul]).continuous
    have hcont_d : Continuous (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
        ‖L (iteratedFDeriv ℝ k (fun x : (ℝ × ℝ) × (ℝ × ℝ) => F x.1 x.2) ap)‖) :=
      (hL_cont.comp (hF_smooth.continuous_iteratedFDeriv (by simp))).norm
    obtain ⟨M, hM⟩ := hCbox_comp.exists_bound_of_continuousOn hcont_d.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun a ha p hp => ?_⟩
    rw [hcomp_inl k a p]
    have hp_box : (a, p) ∈ Cbox := by
      refine ⟨Metric.ball_subset_closedBall ha, ⟨hp.1.1.le, hp.1.2⟩, ?_⟩
      rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
    have := hM (a, p) hp_box
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  choose Mk hMk_nn hMk_le using hbound_k
  let Mmax : ℝ := ∑ k ∈ Finset.range (m + 1), Mk k
  have hMk_le_max : ∀ k ≤ m, Mk k ≤ Mmax := fun k hk =>
    Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hcd_ball : ContDiffOn ℝ (m : ℕ) (fun a => ∫ p, F a p * q p ∂(cylμ P lo hi)) (Metric.ball a₀ 1) := by
    refine (TailDxT.contDiffOn_ball_integral_of_dominated (μ := cylμ P lo hi)
      (B₀ := fun p => Mmax * |q p|) (B₁ := fun p => Mmax * |q p|)
      (hq.abs.const_mul Mmax) (hq.abs.const_mul Mmax) (r := 1) zero_lt_one m K ?_ ?_ ?_ ?_).1
    · intro p
      exact (((hF_smooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)).mul contDiff_const).contDiffOn
    · intro j _ a _
      have hsmul : (fun p => iteratedFDeriv ℝ j (fun b => K b p) a) =
          fun p => q p • iteratedFDeriv ℝ j (fun b => F b p) a := by
        ext p
        have h1 : (fun b => K b p) = q p • (fun b => F b p) := by ext b; simp [K, mul_comm]
        have hFp : ContDiff ℝ (j : ℕ) (fun b => F b p) :=
          (hF_smooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
        rw [h1, iteratedFDeriv_const_smul_apply hFp.contDiffAt]
      rw [hsmul]
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin j => (ℝ × ℝ) × (ℝ × ℝ)) ℝ →ₗ[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ :=
        { toFun := fun T => T.compContinuousLinearMap (fun _ => inlL)
          map_add' := fun T₁ T₂ => by ext v; simp
          map_smul' := fun c T => by ext v; simp }
      have hL_cont : Continuous L := (L.mkContinuous 1 fun T => by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        have h2 : ∀ i, ‖inlL (v i)‖ = ‖v i‖ := fun i => by simp [inlL, Prod.norm_def]
        calc ‖(L T) v‖ = ‖T (fun i => inlL (v i))‖ := rfl
          _ ≤ ‖T‖ * ∏ i, ‖inlL (v i)‖ := T.le_opNorm _
          _ = 1 * ‖T‖ * ∏ i, ‖v i‖ := by simp only [h2, one_mul]).continuous
      have hcont_p : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ j (fun b => F b p) a) := by
        simp_rw [hcomp_inl j a]
        exact hL_cont.comp ((hF_smooth.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.prodMk continuous_id))
      exact hq.aestronglyMeasurable.smul hcont_p.aestronglyMeasurable
    · rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      intro a ha
      rw [Real.norm_eq_abs, abs_mul]
      have h0 := hMk_le 0 a ha p hp
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      exact mul_le_mul_of_nonneg_right (h0.trans (hMk_le_max 0 (Nat.zero_le m))) (abs_nonneg _)
    · intro j _ hjm
      rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      intro a ha
      have hsmul : (fun b => K b p) = (q p) • (fun b => F b p) := by ext b; simp [K, mul_comm]
      have hFp : ContDiff ℝ (j : ℕ) (fun b => F b p) :=
        (hF_smooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
      rw [hsmul, iteratedFDeriv_const_smul_apply hFp.contDiffAt, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMk_le j a ha p hp).trans (hMk_le_max j hjm)) (abs_nonneg _)
  exact hcd_ball.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

lemma inwardMoll_smooth {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hε : 0 < ε) (hεP : ε < P / 4) {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi)) :
    ContDiff ℝ ∞ (inwardMoll P lo hi δ ε hP q) := by
  refine contDiff_integral_smooth_kernel hlo hlt ?_ hq
  exact ((mollPer_smooth hP hε hεP).comp ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd))).mul
    (moll1D_smooth.comp ((inwardY_smooth.comp (contDiff_snd.comp contDiff_fst)).sub
      (contDiff_snd.comp contDiff_snd)))

/-- Product rule for `dxyAux` of separated functions `u x * v y`. -/
lemma dxyAux_mul_sep {i j : ℕ} {u v : ℝ → ℝ} (hu : ContDiff ℝ (i + j : ℕ) u)
    (hv : ContDiff ℝ (i + j : ℕ) v) (a : ℝ × ℝ) :
    dxyAux i j (fun p : ℝ × ℝ => u p.1 * v p.2) a =
      iteratedDeriv i u a.1 * iteratedDeriv j v a.2 := by
  induction i generalizing j a with
  | zero =>
    induction j generalizing a with
    | zero => simp [dxyAux_zero_zero, iteratedDeriv_zero]
    | succ j ihj =>
      have hsep : ContDiff ℝ (0 + j + 1 : ℕ) (fun p : ℝ × ℝ => u p.1 * v p.2) :=
        ((hu.of_le (by exact_mod_cast (by omega : 0 + j + 1 ≤ 0 + (j + 1)))).comp contDiff_fst).mul
          ((hv.of_le (by exact_mod_cast (by omega : 0 + j + 1 ≤ 0 + (j + 1)))).comp contDiff_snd)
      rw [dxyAux_succ_y hsep a]
      have hcongr : ∀ y : ℝ, dxyAux 0 j (fun p : ℝ × ℝ => u p.1 * v p.2) (a.1, y) =
          u a.1 * iteratedDeriv j v y := fun y => by
        simpa [iteratedDeriv_zero] using ihj (hu.of_le (by exact_mod_cast (by omega : 0 + j ≤ 0 + (j + 1))))
          (hv.of_le (by exact_mod_cast (by omega : 0 + j ≤ 0 + (j + 1)))) (a.1, y)
      simp_rw [hcongr]
      rw [deriv_const_mul _ (hv.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 0 + (j + 1))) a.2),
        iteratedDeriv_succ, iteratedDeriv_zero]
  | succ i ihi =>
    have hsep : ContDiff ℝ (i + j + 1 : ℕ) (fun p : ℝ × ℝ => u p.1 * v p.2) :=
      ((hu.of_le (by exact_mod_cast (by omega : i + j + 1 ≤ i + 1 + j))).comp contDiff_fst).mul
        ((hv.of_le (by exact_mod_cast (by omega : i + j + 1 ≤ i + 1 + j))).comp contDiff_snd)
    rw [dxyAux_succ_left hsep a]
    have hcongr : ∀ x : ℝ, dxyAux i j (fun p : ℝ × ℝ => u p.1 * v p.2) (x, a.2) =
        iteratedDeriv i u x * iteratedDeriv j v a.2 := fun x =>
      ihi (hu.of_le (by exact_mod_cast (by omega : i + j ≤ i + 1 + j)))
        (hv.of_le (by exact_mod_cast (by omega : i + j ≤ i + 1 + j))) (x, a.2)
    simp_rw [hcongr]
    rw [deriv_mul_const (hu.differentiable_iteratedDeriv i (by exact_mod_cast (by omega : i < i + 1 + j)) a.1),
      iteratedDeriv_succ]

private lemma iteratedDeriv_comp_affine {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (c d t : ℝ) :
    iteratedDeriv n (fun s => φ (c * s + d)) t = c ^ n * iteratedDeriv n φ (c * t + d) := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : (iteratedDeriv n fun s => φ (c * s + d)) =
        fun s => c ^ n * iteratedDeriv n φ (c * s + d) := funext fun s =>
      ih (hφ.of_le (by exact_mod_cast Nat.le_succ n)) s
    have hder : HasDerivAt (fun s => iteratedDeriv n φ (c * s + d))
        (iteratedDeriv (n + 1) φ (c * t + d) * c) t := by
      have h1 := (hφ.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) (c * t + d)).hasDerivAt
      rw [← iteratedDeriv_succ] at h1
      have h2 := h1.comp t (((hasDerivAt_id' t).const_mul c).add_const d)
      rw [mul_one] at h2
      exact h2
    rw [hcongr, deriv_const_mul _ hder.differentiableAt, hder.deriv]; ring

private lemma deriv_integral_smooth_param {P lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {G : ℝ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi))
    {t₀ : ℝ}
    (hG_smooth : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => G tp.1 tp.2)) :
    deriv (fun t => ∫ p, G t p * q p ∂(cylμ P lo hi)) t₀ =
      ∫ p, deriv (fun s => G s p) t₀ * q p ∂(cylμ P lo hi) := by
  let μ := cylμ P lo hi
  let Kbox : Set (ℝ × (ℝ × ℝ)) := Icc (t₀ - 1) (t₀ + 1) ×ˢ (Icc 0 P ×ˢ Icc (-hi) hi)
  have hK_comp : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont_G : Continuous (fun tp : ℝ × (ℝ × ℝ) => G tp.1 tp.2) := hG_smooth.continuous
  have hcont_dG : Continuous (fun tp : ℝ × (ℝ × ℝ) => deriv (fun s => G s tp.2) tp.1) := by
    have heq : (fun tp : ℝ × (ℝ × ℝ) => deriv (fun s => G s tp.2) tp.1) =
        fun tp => fderiv ℝ (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) tp (1, (0, 0)) := by
      ext tp
      exact ((hG_smooth.differentiable (by simp) tp).hasFDerivAt.comp_hasDerivAt tp.1
        ((hasDerivAt_id' tp.1).prodMk (hasDerivAt_const tp.1 tp.2))).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp
      (hG_smooth.continuous_fderiv (by simp))
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hcont_G.continuousOn
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hcont_dG.continuousOn
  have hp_in_K : ∀ t ∈ Metric.ball t₀ 1, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi, (t, p) ∈ Kbox := by
    intro t ht p hp
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 := abs_lt.1 ht
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨hp.1.1.le, hp.1.2⟩, ?_⟩
    rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t p => G t p * q p) (F' := fun t p => deriv (fun s => G s p) t * q p)
    (bound := fun p => max M1 0 * |q p|) (x₀ := t₀) (s := Metric.ball t₀ 1)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Eventually.of_forall fun t =>
      (hcont_G.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (by
      refine (hq.abs.const_mul (max M0 0)).mono'
        ((hcont_G.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
      have hae : ∀ᵐ p ∂μ, p ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      filter_upwards [hae] with p hp
      have h0 : |G t₀ p| ≤ M0 := by
        simpa [Real.norm_eq_abs] using hM0 (t₀, p) (hp_in_K t₀ (Metric.mem_ball_self zero_lt_one) p hp)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (h0.trans (le_max_left _ _)) (abs_nonneg _))
    ((hcont_dG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    (by
      have hae : ∀ᵐ p ∂μ, p ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      filter_upwards [hae] with p hp
      intro t ht
      have h1 : |deriv (fun s => G s p) t| ≤ M1 := by
        simpa [Real.norm_eq_abs] using hM1 (t, p) (hp_in_K t ht p hp)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (abs_nonneg _))
    (hq.abs.const_mul (max M1 0))
    (Eventually.of_forall fun p t _ =>
      ((hG_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t).hasDerivAt.mul_const (q p))
  exact hderiv.2.deriv

/-- Joint smoothness of `dxyAux i j` in the first argument of a smooth 2-point kernel `K`. -/
lemma contDiff_dxyAux_param {i j : ℕ} {K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hK : ContDiff ℝ ∞ (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2)) :
    ContDiff ℝ ∞ (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => dxyAux i j (fun b => K b ap.2) ap.1) := by
  let inlL : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  let e : Fin (i + j) → (ℝ × ℝ) × (ℝ × ℝ) := fun l =>
    inlL (if (l : ℕ) < i then (1, 0) else (0, 1))
  have heq : (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => dxyAux i j (fun b => K b ap.2) ap.1) =
      fun ap => iteratedFDeriv ℝ (i + j) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => K x.1 x.2) ap e := by
    ext ap
    dsimp only [dxyAux, e]
    let K₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => K x.1 x.2
    let aff : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun b => inlL b + (0, ap.2)
    have hfn : (fun b => K b ap.2) = K₂ ∘ aff := by ext b; simp [K₂, aff, inlL]
    rw [hfn]
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i + j) (f := K₂) ((0 : ℝ × ℝ), ap.2) (inlL ap.1)
    have h2 := inlL.iteratedFDeriv_comp_right (f := fun b => K₂ (b + (0, ap.2)))
      ((hK.of_le (by exact_mod_cast le_top)).comp (contDiff_id.add contDiff_const))
      ap.1 (i := i + j) le_rfl
    have hpt : inlL ap.1 + (0, ap.2) = ap := by simp [inlL]
    rw [hpt] at h1
    have h3 : iteratedFDeriv ℝ (i + j) (K₂ ∘ aff) ap.1 =
        (iteratedFDeriv ℝ (i + j) K₂ ap).compContinuousLinearMap (fun _ => inlL) := by
      simpa only [Function.comp_def, aff, h1] using h2
    rw [h3]; rfl
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => (ℝ × ℝ) × (ℝ × ℝ)) ℝ e).contDiff.comp
    (hK.iteratedFDeriv_right (by simp))

/-- Differentiation under the integral sign for `dxyAux i j` against a jointly `C^∞` kernel. -/
lemma dxyAux_integral_smooth_kernel {P lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hK : ContDiff ℝ ∞ (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2))
    {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi)) (i j : ℕ) (a : ℝ × ℝ) :
    dxyAux i j (fun b => ∫ p, K b p * q p ∂(cylμ P lo hi)) a =
      ∫ p, dxyAux i j (fun b => K b p) a * q p ∂(cylμ P lo hi) := by
  have hsm := contDiff_integral_smooth_kernel hlo hlt hK hq
  induction i generalizing j a with
  | zero =>
    induction j generalizing a with
    | zero => simp [dxyAux_zero_zero]
    | succ j ihj =>
      rw [dxyAux_succ_y (hsm.of_le (by simp)) a]
      have hcongr : ∀ y : ℝ, dxyAux 0 j (fun b => ∫ p, K b p * q p ∂(cylμ P lo hi)) (a.1, y) =
          ∫ p, dxyAux 0 j (fun b => K b p) (a.1, y) * q p ∂(cylμ P lo hi) := fun y => ihj (a.1, y)
      simp_rw [hcongr]
      have hG_sm : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => dxyAux 0 j (fun b => K b tp.2) (a.1, tp.1)) :=
        (contDiff_dxyAux_param hK).comp
          ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
      rw [deriv_integral_smooth_param hlo hlt hq hG_sm]
      congr 1; ext p
      have hKp : ContDiff ℝ ∞ (fun b => K b p) := hK.comp (contDiff_id.prodMk contDiff_const)
      rw [dxyAux_succ_y (hKp.of_le (by simp)) a]
  | succ i ihi =>
    rw [dxyAux_succ_left (hsm.of_le (by simp)) a]
    have hcongr : ∀ x : ℝ, dxyAux i j (fun b => ∫ p, K b p * q p ∂(cylμ P lo hi)) (x, a.2) =
        ∫ p, dxyAux i j (fun b => K b p) (x, a.2) * q p ∂(cylμ P lo hi) := fun x => ihi j (x, a.2)
    simp_rw [hcongr]
    have hG_sm : ContDiff ℝ ∞ (fun tp : ℝ × (ℝ × ℝ) => dxyAux i j (fun b => K b tp.2) (tp.1, a.2)) :=
      (contDiff_dxyAux_param hK).comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    rw [deriv_integral_smooth_param hlo hlt hq hG_sm]
    congr 1; ext p
    have hKp : ContDiff ℝ ∞ (fun b => K b p) := hK.comp (contDiff_id.prodMk contDiff_const)
    rw [dxyAux_succ_left (hKp.of_le (by simp)) a]

private lemma inwardMoll_kernel_symm {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo)
    (hε0 : 0 < ε) (hεP : ε < P / 4) (i j : ℕ) {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) (p : ℝ × ℝ) :
    dxyAux i j (fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε (inwardY lo hi δ b.2 - p.2)) a =
      (-1 : ℝ) ^ (i + j) * (1 - δ) ^ j *
        dxyAux i j (fun p' => mollPer P ε hP (a.1 - p'.1) * moll1D ε (inwardY lo hi δ a.2 - p'.2)) p := by
  let c : ℝ := if 0 ≤ a.2 then δ * ((lo + hi) / 2) else -(δ * ((lo + hi) / 2))
  have hin_ev : (fun b : ℝ × ℝ => mollPer P ε hP (b.1 - p.1) * moll1D ε (inwardY lo hi δ b.2 - p.2)) =ᶠ[𝓝 a]
      fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε ((1 - δ) * b.2 + c - p.2) := by
    rcases ha with hneg | hpos
    · have hopen : IsOpen {b : ℝ × ℝ | b.2 < -lo / 4} := isOpen_lt continuous_snd continuous_const
      filter_upwards [hopen.mem_nhds (by linarith [hneg.2] : a.2 < -lo / 4)] with b hb
      dsimp only [c]
      have hnot : ¬ (0 ≤ a.2) := by linarith [hneg.2]
      simp only [hnot, ↓reduceIte, inwardY_neg_band hlo hb.le]; ring_nf
    · have hopen : IsOpen {b : ℝ × ℝ | lo / 4 < b.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds (by linarith [hpos.1] : lo / 4 < a.2)] with b hb
      dsimp only [c]
      have hge : 0 ≤ a.2 := by linarith [hpos.1]
      simp only [hge, ↓reduceIte, inwardY_pos_band hlo hb.le]
  have hya : inwardY lo hi δ a.2 = (1 - δ) * a.2 + c := by
    rcases ha with hneg | hpos
    · rw [inwardY_neg_band hlo (by linarith [hneg.2])]
      dsimp only [c]
      have hnot : ¬ (0 ≤ a.2) := by linarith [hneg.2]
      simp only [hnot, ↓reduceIte]; ring
    · rw [inwardY_pos_band hlo (by linarith [hpos.1])]
      dsimp only [c]
      have hge : 0 ≤ a.2 := by linarith [hpos.1]
      simp only [hge, ↓reduceIte]
  have hmper_cd : ContDiff ℝ (i + j : ℕ) (mollPer P ε hP) := (mollPer_smooth hP hε0 hεP).of_le (by simp)
  have hm1_cd : ContDiff ℝ (i + j : ℕ) (moll1D ε) := moll1D_smooth.of_le (by simp)
  have hlhs : dxyAux i j (fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε (inwardY lo hi δ b.2 - p.2)) a =
      (iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
        ((1 - δ) ^ j * iteratedDeriv j (moll1D ε) (inwardY lo hi δ a.2 - p.2)) := by
    dsimp only [dxyAux]
    rw [(hin_ev.iteratedFDeriv ℝ (i + j)).self_of_nhds]
    have hfn_eq : (fun b : ℝ × ℝ => mollPer P ε hP (b.1 - p.1) * moll1D ε ((1 - δ) * b.2 + c - p.2)) =
        fun b : ℝ × ℝ => mollPer P ε hP (1 * b.1 + (-p.1)) *
          moll1D ε ((1 - δ) * b.2 + (c - p.2)) := by
      ext b; congr 1 <;> congr 1 <;> ring
    rw [hfn_eq]
    have hu : ContDiff ℝ (i + j : ℕ) (fun x => mollPer P ε hP (1 * x + (-p.1))) :=
      hmper_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hv : ContDiff ℝ (i + j : ℕ) (fun y => moll1D ε ((1 - δ) * y + (c - p.2))) :=
      hm1_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    change dxyAux i j (fun b : ℝ × ℝ => mollPer P ε hP (1 * b.1 + (-p.1)) *
      moll1D ε ((1 - δ) * b.2 + (c - p.2))) a = _
    rw [dxyAux_mul_sep hu hv a,
      iteratedDeriv_comp_affine (hmper_cd.of_le (by exact_mod_cast Nat.le_add_right i j)) 1 (-p.1) a.1,
      iteratedDeriv_comp_affine (hm1_cd.of_le (by exact_mod_cast Nat.le_add_left j i)) (1 - δ) (c - p.2) a.2,
      one_pow, one_mul, one_mul, ← sub_eq_add_neg,
      show (1 - δ) * a.2 + (c - p.2) = inwardY lo hi δ a.2 - p.2 by linarith [hya]]
  have hrhs : dxyAux i j (fun p' => mollPer P ε hP (a.1 - p'.1) * moll1D ε (inwardY lo hi δ a.2 - p'.2)) p =
      ((-1 : ℝ) ^ i * iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
        ((-1 : ℝ) ^ j * iteratedDeriv j (moll1D ε) (inwardY lo hi δ a.2 - p.2)) := by
    have hψ_eq : (fun p' : ℝ × ℝ => mollPer P ε hP (a.1 - p'.1) * moll1D ε (inwardY lo hi δ a.2 - p'.2)) =
        fun p' : ℝ × ℝ =>
          mollPer P ε hP ((-1) * p'.1 + a.1) * moll1D ε ((-1) * p'.2 + inwardY lo hi δ a.2) := by
      ext p'; congr 1 <;> congr 1 <;> ring
    rw [hψ_eq]
    have hu : ContDiff ℝ (i + j : ℕ) (fun x => mollPer P ε hP ((-1) * x + a.1)) :=
      hmper_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hv : ContDiff ℝ (i + j : ℕ) (fun y => moll1D ε ((-1) * y + inwardY lo hi δ a.2)) :=
      hm1_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [dxyAux_mul_sep hu hv p,
      iteratedDeriv_comp_affine (hmper_cd.of_le (by exact_mod_cast Nat.le_add_right i j)) (-1) a.1 p.1,
      iteratedDeriv_comp_affine (hm1_cd.of_le (by exact_mod_cast Nat.le_add_left j i)) (-1) (inwardY lo hi δ a.2) p.2]
    congr 1 <;> congr 1 <;> congr 1 <;> ring
  have hsq1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hlhs, hrhs, pow_add]
  calc iteratedDeriv i (mollPer P ε hP) (a.1 - p.1) *
          ((1 - δ) ^ j * iteratedDeriv j (moll1D ε) (inwardY lo hi δ a.2 - p.2))
      = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
          (iteratedDeriv i (mollPer P ε hP) (a.1 - p.1) *
            ((1 - δ) ^ j * iteratedDeriv j (moll1D ε) (inwardY lo hi δ a.2 - p.2))) := by
        rw [hsq1, hsq2, one_mul, one_mul]
    _ = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j * (1 - δ) ^ j *
          (((-1 : ℝ) ^ i * iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
            ((-1 : ℝ) ^ j * iteratedDeriv j (moll1D ε) (inwardY lo hi δ a.2 - p.2))) := by ring

private lemma inwardMoll_kernel_isTestCyl {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo)
    (hlt : lo < hi) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hεP : ε < P / 4)
    (hεy : ε < δ * (hi - lo) / 4) {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    IsTestCyl P lo hi (fun p : ℝ × ℝ =>
      mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)) := by
  refine ⟨((mollPer_smooth hP hε0 hεP).comp (contDiff_const.sub contDiff_fst)).mul
      (moll1D_smooth.comp (contDiff_const.sub contDiff_snd)),
    fun x y => ?_, δ * (hi - lo) / 4, by positivity, fun p hp => ?_⟩
  · dsimp only
    have h1 : a.1 - (x + P) = (a.1 - x) - P := by ring
    have hper_sub : mollPer P ε hP (a.1 - x - P) = mollPer P ε hP (a.1 - x) := by
      have := (mollPer_periodic hP (ε := ε) (a.1 - x - P)).symm
      rwa [sub_add_cancel] at this
    rw [h1, hper_sub]
  · dsimp only
    have hin := inwardY_mem_interior hlo hlt hδ0 hδ1 ha
    have hdist : ε ≤ |inwardY lo hi δ a.2 - p.2| := by
      have htri : |(|inwardY lo hi δ a.2| - |p.2|)| ≤ |inwardY lo hi δ a.2 - p.2| :=
        abs_abs_sub_abs_le_abs_sub _ _
      rcases hp with h | h
      · have h1 : δ * (hi - lo) / 4 ≤ |inwardY lo hi δ a.2| - |p.2| := by linarith [hin.1]
        linarith [le_abs_self (|inwardY lo hi δ a.2| - |p.2|)]
      · have h1 : δ * (hi - lo) / 4 ≤ |p.2| - |inwardY lo hi δ a.2| := by linarith [hin.2]
        have h2 : |p.2| - |inwardY lo hi δ a.2| ≤ |(|inwardY lo hi δ a.2| - |p.2|)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
    rw [moll1D_zero_of_le hε0 hdist, mul_zero]

/-- Exact derivative formula for `inwardMoll` at every point `a ∈ univ ×ˢ cylE lo hi`:
`dxyAux i j (inwardMoll q) a = (1 - δ)^j * inwardMoll (g i j) a`. -/
lemma inwardMoll_dxyAux {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hεP : ε < P / 4)
    (hεy : ε < δ * (hi - lo) / 4)
    {i j : ℕ} {q g : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi))
    (hweak : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ p, g p * ψ p ∂(cylμ P lo hi))
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    dxyAux i j (inwardMoll P lo hi δ ε hP q) a =
      (1 - δ) ^ j * inwardMoll P lo hi δ ε hP g a := by
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun b p =>
    mollPer P ε hP (b.1 - p.1) * moll1D ε (inwardY lo hi δ b.2 - p.2)
  have hF_smooth : ContDiff ℝ ∞ (fun bp : (ℝ × ℝ) × (ℝ × ℝ) => F bp.1 bp.2) :=
    ((mollPer_smooth hP hε0 hεP).comp ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd))).mul
      (moll1D_smooth.comp ((inwardY_smooth.comp (contDiff_snd.comp contDiff_fst)).sub
        (contDiff_snd.comp contDiff_snd)))
  have hfn : inwardMoll P lo hi δ ε hP q = fun b => ∫ p, F b p * q p ∂(cylμ P lo hi) := rfl
  rw [hfn, dxyAux_integral_smooth_kernel hlo hlt hF_smooth hq i j a]
  let ψ : ℝ × ℝ → ℝ := fun p => F a p
  have hψ_test : IsTestCyl P lo hi ψ :=
    inwardMoll_kernel_isTestCyl hP hlo hlt hδ0 hδ1 hε0 hεP hεy ha
  have h1 : ∫ p, dxyAux i j (fun b => F b p) a * q p ∂(cylμ P lo hi) =
      (-1 : ℝ) ^ (i + j) * (1 - δ) ^ j * ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) := by
    rw [← integral_const_mul]
    congr 1; ext p; rw [inwardMoll_kernel_symm hP hlo hε0 hεP i j ha p]; ring
  rw [h1, hweak ψ hψ_test]
  have hsq : (-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcomm : ∫ p, g p * ψ p ∂(cylμ P lo hi) = inwardMoll P lo hi δ ε hP g a := by
    dsimp only [inwardMoll, ψ, F]; congr 1; ext p; ring
  rw [hcomm]
  calc (-1 : ℝ) ^ (i + j) * (1 - δ) ^ j * ((-1 : ℝ) ^ (i + j) * inwardMoll P lo hi δ ε hP g a)
      = ((-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j)) * ((1 - δ) ^ j * inwardMoll P lo hi δ ε hP g a) := by ring
    _ = (1 - δ) ^ j * inwardMoll P lo hi δ ε hP g a := by rw [hsq, one_mul]

/-- The integral of the inward mollifier kernel over `p ∈ cylμ` equals `1` for every `a ∈ ℝ × cylE`. -/
lemma inwardMoll_kernel_integral_right {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hεP : ε < P / 4) (hεy : ε < δ * (hi - lo) / 4)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    ∫ p, mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2) ∂(cylμ P lo hi) = 1 := by
  dsimp only [cylμ]
  rw [MeasureTheory.integral_prod_mul (f := fun x' => mollPer P ε hP (a.1 - x'))
    (g := fun y' => moll1D ε (inwardY lo hi δ a.2 - y')),
    mollPer_integral hP hε0 hεP a.1, one_mul]
  have hsupp : ∀ y' : ℝ, y' ∉ cylE lo hi → moll1D ε (inwardY lo hi δ a.2 - y') = 0 := by
    intro y' hy'
    have hin := inwardY_mem_interior hlo hlt hδ0 hδ1 ha
    have hout : |y'| ≤ lo ∨ hi ≤ |y'| := by
      by_contra hnot; push Not at hnot; apply hy'
      rcases le_total 0 y' with h0 | h0
      · rw [abs_of_nonneg h0] at hnot; exact Or.inr ⟨hnot.1.le, hnot.2.le⟩
      · rw [abs_of_nonpos h0] at hnot; exact Or.inl ⟨by linarith [hnot.2], by linarith [hnot.1]⟩
    refine moll1D_zero_of_le hε0 ?_
    have htri : |(|inwardY lo hi δ a.2| - |y'|)| ≤ |inwardY lo hi δ a.2 - y'| :=
      abs_abs_sub_abs_le_abs_sub _ _
    rcases hout with h | h
    · have h1 : δ * (hi - lo) / 2 ≤ |inwardY lo hi δ a.2| - |y'| := by linarith [hin.1]
      linarith [le_abs_self (|inwardY lo hi δ a.2| - |y'|)]
    · have h1 : δ * (hi - lo) / 2 ≤ |y'| - |inwardY lo hi δ a.2| := by linarith [hin.2]
      have h2 : |y'| - |inwardY lo hi δ a.2| ≤ |(|inwardY lo hi δ a.2| - |y'|)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    integral_sub_left_eq_self (moll1D ε) volume (inwardY lo hi δ a.2), moll1D_integral hε0]

/-- The integral of the inward mollifier kernel over `a ∈ cylμ` is at most `2 * (1 - δ)⁻¹`. -/
lemma inwardMoll_kernel_integral_left {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (_hlt : lo < hi)
    (hδ1 : δ < 1) (hε0 : 0 < ε) (hεP : ε < P / 4) (p : ℝ × ℝ) :
    ∫ a, mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2) ∂(cylμ P lo hi) ≤
      2 * (1 - δ)⁻¹ := by
  dsimp only [cylμ]
  rw [MeasureTheory.integral_prod_mul (f := fun x => mollPer P ε hP (x - p.1))
    (g := fun y => moll1D ε (inwardY lo hi δ y - p.2)),
    mollPer_integral_left hP hε0 hεP p.1, one_mul]
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  have hcont : Continuous (fun y => moll1D ε (inwardY lo hi δ y - p.2)) :=
    moll1D_smooth.continuous.comp (inwardY_smooth.continuous.sub continuous_const)
  have hband_le : ∀ (s : Set ℝ) (c : ℝ), MeasurableSet s →
      (∀ y ∈ s, inwardY lo hi δ y = (1 - δ) * y + c) →
      ∫ y in s, moll1D ε (inwardY lo hi δ y - p.2) ≤ (1 - δ)⁻¹ := by
    intro s c hs haff
    have hint_lin : Integrable (fun y : ℝ => moll1D ε ((1 - δ) * y + (c - p.2))) volume := by
      have h1 := (moll1D_integrable hε0).comp_add_right (c - p.2)
      exact h1.comp_mul_left' (by linarith : (1 - δ) ≠ 0)
    have hval_lin : ∫ y : ℝ, moll1D ε ((1 - δ) * y + (c - p.2)) = (1 - δ)⁻¹ := by
      have h1 := Measure.integral_comp_mul_left (fun u => moll1D ε (u + (c - p.2))) (1 - δ)
      rw [h1, integral_add_right_eq_self (moll1D ε) (c - p.2), moll1D_integral hε0,
        abs_of_pos (inv_pos.2 (by linarith : 0 < 1 - δ)), smul_eq_mul, mul_one]
    have hcongr : ∀ y ∈ s, moll1D ε (inwardY lo hi δ y - p.2) =
        moll1D ε ((1 - δ) * y + (c - p.2)) := fun y hy => by rw [haff y hy]; ring_nf
    calc ∫ y in s, moll1D ε (inwardY lo hi δ y - p.2)
        = ∫ y in s, moll1D ε ((1 - δ) * y + (c - p.2)) :=
          setIntegral_congr_fun hs hcongr
      _ ≤ ∫ y : ℝ, moll1D ε ((1 - δ) * y + (c - p.2)) :=
          setIntegral_le_integral hint_lin (Eventually.of_forall fun y => moll1D_nonneg hε0 _)
      _ = (1 - δ)⁻¹ := hval_lin
  dsimp only [cylE]
  rw [setIntegral_union hdisj measurableSet_Icc hcont.integrableOn_Icc hcont.integrableOn_Icc]
  have h1 := hband_le (Icc (-hi) (-lo)) (-(δ * ((lo + hi) / 2))) measurableSet_Icc (fun y hy => by
    rw [inwardY_neg_band hlo (by linarith [hy.2])]; ring)
  have h2 := hband_le (Icc lo hi) (δ * ((lo + hi) / 2)) measurableSet_Icc (fun y hy =>
    inwardY_pos_band hlo (by linarith [hy.1]))
  linarith

/-- Uniform `L²` boundedness of `inwardMoll`: for `0 < δ ≤ 1/2`, `0 < ε < min (P/4) (δ(hi-lo)/4)`,
`∫ (inwardMoll h)² ∂μ ≤ 4 * ∫ h² ∂μ`. -/
lemma inwardMoll_L2_le {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε0 : 0 < ε) (hεP : ε < P / 4)
    (hεy : ε < δ * (hi - lo) / 4)
    {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (cylμ P lo hi)) :
    ∫ a, inwardMoll P lo hi δ ε hP h a ^ 2 ∂(cylμ P lo hi) ≤
      4 * ∫ a, h a ^ 2 ∂(cylμ P lo hi) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hh_int : Integrable h μ := hh.integrable one_le_two
  have hh_sq : Integrable (fun p => h p ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  let K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a p =>
    mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)
  have hK_nn : ∀ a p, 0 ≤ K a p := fun a p => mul_nonneg (mollPer_nonneg hP hε0 _) (moll1D_nonneg hε0 _)
  have hK_cont : Continuous (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2) :=
    ((mollPer_smooth hP hε0 hεP).continuous.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).mul
      (moll1D_smooth.continuous.comp ((inwardY_smooth.continuous.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_snd.comp continuous_snd)))
  -- `K` is bounded on `(Ioc 0 P × E) × (Ioc 0 P × E)`
  let Box : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Icc 0 P ×ˢ Icc (-hi) hi) ×ˢ (Icc 0 P ×ˢ Icc (-hi) hi)
  obtain ⟨MK, hMK⟩ := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s := Box) hK_cont.continuousOn
  have hK_le : ∀ a ∈ Ioc 0 P ×ˢ cylE lo hi, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi, K a p ≤ max MK 0 := by
    intro a ha p hp
    have hab : (a, p) ∈ Box := by
      refine ⟨⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩, ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩⟩
      · rcases ha.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      · rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
    have := hMK (a, p) hab
    rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn a p)] at this
    exact this.trans (le_max_left _ _)
  -- Pointwise Cauchy–Schwarz on `a ∈ Ioc 0 P ×ˢ cylE lo hi`: `(inwardMoll h a)² ≤ ∫ p, K a p * h p ^ 2 ∂μ`
  have hpt : ∀ a ∈ Ioc 0 P ×ˢ cylE lo hi,
      inwardMoll P lo hi δ ε hP h a ^ 2 ≤ ∫ p, K a p * h p ^ 2 ∂μ := by
    intro a ha
    have hK_int_a : Integrable (fun p => K a p) μ := by
      refine (integrable_const (max MK 0)).mono'
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn a p)]; exact hK_le a ha p hp
    have hKh_int_a : Integrable (fun p => K a p * h p) μ := by
      refine (hh_int.abs.const_mul (max MK 0)).mono'
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn a p)]
      exact mul_le_mul_of_nonneg_right (hK_le a ha p hp) (abs_nonneg _)
    have hKh2_int_a : Integrable (fun p => K a p * h p ^ 2) μ := by
      refine (hh_sq.const_mul (max MK 0)).mono'
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hh_sq.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn a p), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hK_le a ha p hp) (sq_nonneg _)
    have hK1 : ∫ p, K a p ∂μ = 1 :=
      inwardMoll_kernel_integral_right hP hlo hlt hδ0 (by linarith) hε0 hεP hεy ha.2
    -- Use `0 ≤ ∫ p, K a p * (h p - inwardMoll h a)² ∂μ`!
    set c := inwardMoll P lo hi δ ε hP h a
    have hnn : 0 ≤ ∫ p, K a p * (h p - c) ^ 2 ∂μ :=
      integral_nonneg fun p => mul_nonneg (hK_nn a p) (sq_nonneg _)
    have hexp : (fun p => K a p * (h p - c) ^ 2) =
        fun p => (K a p * h p ^ 2 - 2 * c * (K a p * h p)) + c ^ 2 * K a p := by
      ext p; ring
    rw [hexp] at hnn
    have hsub_int : Integrable (fun p => K a p * h p ^ 2 - 2 * c * (K a p * h p)) μ :=
      hKh2_int_a.sub (hKh_int_a.const_mul (2 * c))
    rw [integral_add hsub_int (hK_int_a.const_mul (c ^ 2)),
      integral_sub hKh2_int_a (hKh_int_a.const_mul (2 * c)),
      integral_const_mul, integral_const_mul, hK1] at hnn
    have hc_eq : ∫ p, K a p * h p ∂μ = c := rfl
    rw [hc_eq] at hnn
    linarith
  -- Integrate `hpt` over `a ∂μ` and apply Fubini!
  have hprod_int : Integrable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2 * h ap.2 ^ 2) (μ.prod μ) := by
    refine ((integrable_const (max MK 0)).mul_prod hh_sq).mono'
      (hK_cont.aestronglyMeasurable.mul (hh_sq.aestronglyMeasurable.comp_snd)) ?_
    have hmem : ∀ᵐ ap : (ℝ × ℝ) × (ℝ × ℝ) ∂(μ.prod μ),
        ap.1 ∈ Ioc 0 P ×ˢ cylE lo hi ∧ ap.2 ∈ Ioc 0 P ×ˢ cylE lo hi := by
      have h1 : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hms : MeasurableSet {ap : (ℝ × ℝ) × (ℝ × ℝ) | ap.1 ∈ Ioc 0 P ×ˢ cylE lo hi ∧ ap.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        (measurableSet_Ioc.prod (cylE_measurableSet lo hi)).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      exact (Measure.ae_prod_iff_ae_ae hms).2 (by
        filter_upwards [h1] with a ha; filter_upwards [h1] with p hp; exact ⟨ha, hp⟩)
    filter_upwards [hmem] with ap ⟨ha, hp⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn ap.1 ap.2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hK_le ap.1 ha ap.2 hp) (sq_nonneg _)
  have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  have hin_sq_int : Integrable (fun a => inwardMoll P lo hi δ ε hP h a ^ 2) μ := by
    have hcd := inwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hh_int
    refine hprod_int.integral_prod_left.mono' (hcd.continuous.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hae_cyl] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt a ha
  calc ∫ a, inwardMoll P lo hi δ ε hP h a ^ 2 ∂μ
      ≤ ∫ a, (∫ p, K a p * h p ^ 2 ∂μ) ∂μ := by
        refine integral_mono_ae hin_sq_int hprod_int.integral_prod_left ?_
        filter_upwards [hae_cyl] with a ha
        exact hpt a ha
    _ = ∫ p, (∫ a, K a p * h p ^ 2 ∂μ) ∂μ := MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ p, (∫ a, K a p ∂μ) * h p ^ 2 ∂μ := by
        congr 1; ext p; exact integral_mul_const _ _
    _ ≤ ∫ p, (4 : ℝ) * h p ^ 2 ∂μ := by
        refine integral_mono (by
          have h1 := hprod_int.integral_prod_right
          simpa only [integral_mul_const] using h1) (hh_sq.const_mul 4) fun p => ?_
        have hKleft : ∫ a, K a p ∂μ ≤ 2 * (1 - δ)⁻¹ :=
          inwardMoll_kernel_integral_left hP hlo hlt (by linarith) hε0 hεP p
        have h1mδ_pos : 0 < 1 - δ := by linarith
        have hinv_le : 2 * (1 - δ)⁻¹ ≤ 4 := by
          have hinv2 : (1 - δ)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ h1mδ_pos zero_lt_two, inv_eq_one_div]; linarith
          linarith
        exact mul_le_mul_of_nonneg_right (hKleft.trans hinv_le) (sq_nonneg _)
    _ = 4 * ∫ p, h p ^ 2 ∂μ := integral_const_mul _ _

/-- Strong `L²(cylμ)` convergence of `(1 - δ)^j * inwardMoll h → h` as `δ, ε → 0`. -/
lemma inwardMoll_L2_approx {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (j : ℕ) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (cylμ P lo hi)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ > 0, ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → 0 < ε → ε < P / 4 → ε < δ * (hi - lo) / 4 →
      ∫ a, ((1 - δ) ^ j * inwardMoll P lo hi δ ε hP h a - h a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hμ_vol : μ univ = ENNReal.ofReal (P * (2 * (hi - lo))) := cylμ_univ hP hlo hlt
  set Vvol : ℝ := P * (2 * (hi - lo))
  have hVvol_pos : 0 < Vvol := by positivity
  -- Step 1: Approximate `h` in `L²(μ)` by a smooth test function `ψ`
  obtain ⟨ψ, hψ, hψ_dist⟩ := dense_test_Lp hP hlo hlt (hh.toLp h) (show 0 < τ / 9 by positivity)
  have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
  have hdiff_sq : ∫ a, (h a - ψ a) ^ 2 ∂μ ≤ (τ / 9) ^ 2 := by
    have hnorm_sq : ‖hh.toLp h - hψ_mem.toLp ψ‖ ^ 2 = ∫ a, (h a - ψ a) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hh.toLp h) (hψ_mem.toLp ψ), hh.coeFn_toLp, hψ_mem.coeFn_toLp] with a h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hψ_dist 2
  -- Step 2: `ψ` is bounded and globally Lipschitz (hence uniformly continuous!) on `ℝ × ℝ`
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hψ.bounded hP hlo hlt
  -- Bound `‖fderiv ℝ ψ a‖ ≤ Lψ` globally using periodicity + compact support in `y`
  have hψ_lip : ∃ Lψ : ℝ, 0 ≤ Lψ ∧ ∀ a b : ℝ × ℝ, |ψ a - ψ b| ≤ Lψ * max |a.1 - b.1| |a.2 - b.2| := by
    obtain ⟨hs, hp, δψ, hδψ, hz⟩ := hψ
    obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) (hs.continuous_fderiv (by simp)).continuousOn
    refine ⟨max L₀ 0, le_max_right _ _, fun a b => ?_⟩
    have hfd_bd : ∀ q : ℝ × ℝ, ‖fderiv ℝ ψ q‖ ≤ max L₀ 0 := by
      intro q
      by_cases hy : |q.2| ≤ hi
      · let x₀ : ℝ := toIocMod hP 0 q.1
        let m : ℤ := toIocDiv hP 0 q.1
        have hx₀ : x₀ ∈ Icc 0 P := by
          have h1 := toIocMod_mem_Ioc hP 0 q.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
        have hmod := toIocMod_add_toIocDiv_zsmul hP 0 q.1; simp only [zsmul_eq_mul] at hmod
        have hshift : (fun w : ℝ × ℝ => ψ (w + ((m : ℝ) * P, 0))) = ψ := by
          ext w
          have hper : Function.Periodic (fun x => ψ (x, w.2)) P := fun x => hp x w.2
          change ψ (w.1 + (m : ℝ) * P, w.2 + 0) = ψ w; rw [add_zero]; exact hper.int_mul m w.1
        have hfd_eq : fderiv ℝ ψ q = fderiv ℝ ψ (x₀, q.2) := by
          have hpt : (x₀, q.2) + ((m : ℝ) * P, (0 : ℝ)) = q := by ext <;> simp [x₀, m, hmod]
          have hadd : HasFDerivAt (fun w : ℝ × ℝ => w + ((m : ℝ) * P, (0 : ℝ)))
              (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x₀, q.2) :=
            (hasFDerivAt_id (x₀, q.2)).add_const ((m : ℝ) * P, (0 : ℝ))
          have h1 := (hs.differentiable (by simp) _).hasFDerivAt.comp (x₀, q.2) hadd
          rw [ContinuousLinearMap.comp_id] at h1
          rw [hpt] at h1
          have h1' : HasFDerivAt ψ (fderiv ℝ ψ q) (x₀, q.2) := by
            rwa [show (ψ ∘ fun w : ℝ × ℝ => w + ((m : ℝ) * P, (0 : ℝ))) = ψ from hshift] at h1
          exact h1'.fderiv.symm
        rw [hfd_eq]
        exact (hL₀ (x₀, q.2) ⟨hx₀, abs_le.1 hy⟩).trans (le_max_left _ _)
      · push Not at hy
        have hev : ψ =ᶠ[𝓝 q] fun _ => 0 := by
          have hopen : IsOpen {w : ℝ × ℝ | hi - δψ < |w.2|} :=
            isOpen_lt continuous_const continuous_snd.abs
          filter_upwards [hopen.mem_nhds (by linarith : hi - δψ < |q.2|)] with w hw
          exact hz w (Or.inr hw.le)
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        exact le_max_right _ _
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := univ)
      (fun x _ => hs.differentiable (by simp) x) (fun x _ => hfd_bd x) convex_univ (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using hmv
  obtain ⟨Lψ, hLψ_nn, hψ_L⟩ := hψ_lip
  have hhi_pos : 0 < hi := hlo.trans hlt
  let η : ℝ := τ / (3 * √Vvol)
  have hη_pos : 0 < η := by positivity
  have hpow_lim : ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → (1 - (1 - δ) ^ j) * Mψ ≤ η / 2 := by
    have htend : Tendsto (fun δ : ℝ => (1 - (1 - δ) ^ j) * Mψ) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun δ : ℝ => (1 - (1 - δ) ^ j) * Mψ) := by fun_prop
      have h1 := hcont.tendsto 0
      have h0 : (1 - (1 - (0 : ℝ)) ^ j) * Mψ = 0 := by simp
      rwa [h0] at h1
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhds_nhds.1 htend (η / 2) (half_pos hη_pos)
    refine ⟨δ₁ / 2, half_pos hδ₁, fun δ hδ0 hδle => ?_⟩
    have h1 := hball (show dist δ 0 < δ₁ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith)
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  obtain ⟨δ₁, hδ₁, hpow_le⟩ := hpow_lim
  let δ₀ : ℝ := min (1 / 2) (min δ₁ (η / (2 * (Lψ + 1) * (hi + 1))))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min hδ₁ (by positivity))
  refine ⟨δ₀, hδ₀_pos, fun δ ε hδ0 hδle hε0 hεP hεy => ?_⟩
  have hδhalf : δ ≤ 1 / 2 := hδle.trans (min_le_left _ _)
  have hδ1 : δ ≤ δ₁ := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδL : δ ≤ η / (2 * (Lψ + 1) * (hi + 1)) :=
    hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Pointwise bound on `|(1 - δ)^j * inwardMoll ψ a - ψ a| ≤ η` for `a ∈ univ ×ˢ cylE lo hi`
  have hψ_unif : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      |(1 - δ) ^ j * inwardMoll P lo hi δ ε hP ψ a - ψ a| ≤ η := by
    intro a ha
    have hK1 := inwardMoll_kernel_integral_right hP hlo hlt hδ0 (by linarith) hε0 hεP hεy ha
    -- Bound `|inwardMoll ψ a - ψ a| ≤ Lψ * (δ * (hi - lo))`
    have hmoll_ψ_err : |inwardMoll P lo hi δ ε hP ψ a - ψ a| ≤ η / 2 := by
      let K : ℝ × ℝ → ℝ := fun p => mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)
      have hK_nn : ∀ p, 0 ≤ K p := fun p => mul_nonneg (mollPer_nonneg hP hε0 _) (moll1D_nonneg hε0 _)
      have hK_cont : Continuous K :=
        ((mollPer_smooth hP hε0 hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
          (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
      have hK_int : Integrable K μ := by
        have hcomp : IsCompact (Icc 0 P ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hK_cont.continuousOn
        refine (integrable_const (max M 0)).mono' hK_cont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
        have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
          rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
        exact (hM p hp').trans (le_max_left _ _)
      have hKψ_int : Integrable (fun p => K p * ψ p) μ := by
        refine (hK_int.mul_const Mψ).mono' (hK_cont.aestronglyMeasurable.mul hψ.1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
        exact mul_le_mul_of_nonneg_left (hMψ p) (hK_nn p)
      have hdiff_eq : inwardMoll P lo hi δ ε hP ψ a - ψ a = ∫ p, K p * (ψ p - ψ a) ∂μ := by
        dsimp only [inwardMoll]
        have h1 : ψ a = ∫ p, K p * ψ a ∂μ := by rw [integral_mul_const, hK1, one_mul]
        conv_lhs => rw [h1]
        rw [← integral_sub hKψ_int (hK_int.mul_const (ψ a))]
        congr 1; ext p; dsimp only [K]; ring
      rw [hdiff_eq]
      -- Whenever `K p ≠ 0`, `|toIocMod (a.1 - p.1)| < ε` and `|inwardY a.2 - p.2| < ε`
      have hpt_err : ∀ p : ℝ × ℝ, |K p * (ψ p - ψ a)| ≤ K p * (η / 2) := by
        intro p
        rw [abs_mul, abs_of_nonneg (hK_nn p)]
        by_cases hKp0 : K p = 0
        · rw [hKp0, zero_mul, zero_mul]
        · have hm1 : mollPer P ε hP (a.1 - p.1) ≠ 0 := fun h => hKp0 (by simp [K, h])
          have hm2 : moll1D ε (inwardY lo hi δ a.2 - p.2) ≠ 0 := fun h => hKp0 (by simp [K, h])
          have hu1 : |toIocMod hP (-P / 2) (a.1 - p.1)| < ε := by
            by_contra hge; push Not at hge; exact hm1 (moll1D_zero_of_le hε0 hge)
          have hu2 : |inwardY lo hi δ a.2 - p.2| < ε := by
            by_contra hge; push Not at hge; exact hm2 (moll1D_zero_of_le hε0 hge)
          -- Shift `p.1` by integer multiple of `P` so `|p'.1 - a.1| < ε` while `ψ p' = ψ p`!
          let m : ℤ := toIocDiv hP (-P / 2) (a.1 - p.1)
          have hmod := toIocMod_add_toIocDiv_zsmul hP (-P / 2) (a.1 - p.1)
          simp only [zsmul_eq_mul] at hmod
          let p' : ℝ × ℝ := (p.1 + (m : ℝ) * P, p.2)
          have hψp' : ψ p' = ψ p := by
            have hper : Function.Periodic (fun x => ψ (x, p.2)) P := fun x => hψ.2.1 x p.2
            exact hper.int_mul m p.1
          have hdx : |p'.1 - a.1| < ε := by
            have h1 : p'.1 - a.1 = -toIocMod hP (-P / 2) (a.1 - p.1) := by dsimp only [p']; linarith
            rw [h1, abs_neg]; exact hu1
          have hdy : |p'.2 - a.2| ≤ δ * (hi - lo) / 2 + ε := by
            have hin_diff : |inwardY lo hi δ a.2 - a.2| ≤ δ * (hi - lo) / 2 := by
              rcases ha with hneg | hpos
              · rw [inwardY_neg_band hlo (by linarith [hneg.2])]
                have h1 : (1 - δ) * a.2 - δ * ((lo + hi) / 2) - a.2 = -δ * (a.2 + (lo + hi) / 2) := by ring
                rw [h1, abs_mul, abs_neg, abs_of_pos hδ0]
                have h2 : |a.2 + (lo + hi) / 2| ≤ (hi - lo) / 2 := abs_le.2 ⟨by linarith [hneg.1], by linarith [hneg.2]⟩
                nlinarith
              · rw [inwardY_pos_band hlo (by linarith [hpos.1])]
                have h1 : (1 - δ) * a.2 + δ * ((lo + hi) / 2) - a.2 = δ * ((lo + hi) / 2 - a.2) := by ring
                rw [h1, abs_mul, abs_of_pos hδ0]
                have h2 : |(lo + hi) / 2 - a.2| ≤ (hi - lo) / 2 := abs_le.2 ⟨by linarith [hpos.2], by linarith [hpos.1]⟩
                nlinarith
            calc |p'.2 - a.2| = |(p.2 - inwardY lo hi δ a.2) + (inwardY lo hi δ a.2 - a.2)| := by dsimp only [p']; ring_nf
              _ ≤ |p.2 - inwardY lo hi δ a.2| + |inwardY lo hi δ a.2 - a.2| := abs_add_le _ _
              _ = |inwardY lo hi δ a.2 - p.2| + |inwardY lo hi δ a.2 - a.2| := by rw [abs_sub_comm]
              _ ≤ ε + δ * (hi - lo) / 2 := add_le_add hu2.le hin_diff
              _ = δ * (hi - lo) / 2 + ε := add_comm _ _
          have hmax_le : max |p'.1 - a.1| |p'.2 - a.2| ≤ δ * hi := by
            refine max_le ?_ ?_
            · nlinarith [hdx, hεy, hlo, hlt, hδ0]
            · nlinarith [hdy, hεy, hlo, hlt, hδ0]
          have hψ_diff : |ψ p - ψ a| ≤ η / 2 := by
            rw [← hψp']
            calc |ψ p' - ψ a| ≤ Lψ * max |p'.1 - a.1| |p'.2 - a.2| := hψ_L p' a
              _ ≤ Lψ * (δ * hi) := mul_le_mul_of_nonneg_left hmax_le hLψ_nn
              _ ≤ (Lψ + 1) * (δ * (hi + 1)) := by
                  have : 0 ≤ δ * hi := by positivity
                  nlinarith [hLψ_nn, hδ0, hlo, hlt]
              _ = δ * ((Lψ + 1) * (hi + 1)) := by ring
              _ ≤ (η / (2 * (Lψ + 1) * (hi + 1))) * ((Lψ + 1) * (hi + 1)) :=
                  mul_le_mul_of_nonneg_right hδL (by positivity)
              _ = η / 2 := by
                  have h1 : Lψ + 1 ≠ 0 := by linarith
                  have h2 : hi + 1 ≠ 0 := by linarith
                  field_simp [h1, h2]
          exact mul_le_mul_of_nonneg_left hψ_diff (hK_nn p)
      have hsub_int : Integrable (fun p => K p * (ψ p - ψ a)) μ :=
        (hKψ_int.sub (hK_int.mul_const (ψ a))).congr (Eventually.of_forall fun p => by
          dsimp only [Pi.sub_apply]; ring)
      calc |∫ p, K p * (ψ p - ψ a) ∂μ|
          = ‖∫ p, K p * (ψ p - ψ a) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖K p * (ψ p - ψ a)‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ p, K p * (η / 2) ∂μ := by
            refine integral_mono hsub_int.norm (hK_int.mul_const (η / 2)) fun p => ?_
            rw [Real.norm_eq_abs]; exact hpt_err p
        _ = η / 2 := by rw [integral_mul_const, hK1, one_mul]
    have hsplit : (1 - δ) ^ j * inwardMoll P lo hi δ ε hP ψ a - ψ a =
        (1 - δ) ^ j * (inwardMoll P lo hi δ ε hP ψ a - ψ a) - (1 - (1 - δ) ^ j) * ψ a := by ring
    have h1mδ_nn : 0 ≤ 1 - δ := by linarith
    have hpow_le1 : (1 - δ) ^ j ≤ 1 := pow_le_one₀ h1mδ_nn (by linarith)
    have hpow_nn : 0 ≤ (1 - δ) ^ j := pow_nonneg h1mδ_nn j
    have h1mpow_nn : 0 ≤ 1 - (1 - δ) ^ j := sub_nonneg.2 hpow_le1
    rw [hsplit]
    calc |(1 - δ) ^ j * (inwardMoll P lo hi δ ε hP ψ a - ψ a) - (1 - (1 - δ) ^ j) * ψ a|
        ≤ |(1 - δ) ^ j * (inwardMoll P lo hi δ ε hP ψ a - ψ a)| + |(1 - (1 - δ) ^ j) * ψ a| := abs_sub _ _
      _ = (1 - δ) ^ j * |inwardMoll P lo hi δ ε hP ψ a - ψ a| + (1 - (1 - δ) ^ j) * |ψ a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpow_nn, abs_of_nonneg h1mpow_nn]
      _ ≤ 1 * (η / 2) + (1 - (1 - δ) ^ j) * Mψ :=
          add_le_add (mul_le_mul hpow_le1 hmoll_ψ_err (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (hMψ a) (by linarith))
      _ ≤ η / 2 + η / 2 := by linarith [hpow_le δ hδ0 hδ1]
      _ = η := add_halves η
  -- Step 4: Combine `(1-δ)^j * inwardMoll (h - ψ)`, `(1-δ)^j * inwardMoll ψ - ψ`, and `ψ - h` in `L²(μ)`
  have hh_int : Integrable h μ := hh.integrable one_le_two
  have hψ_int : Integrable ψ μ := hψ_mem.integrable one_le_two
  have hmoll_lin : ∀ a, inwardMoll P lo hi δ ε hP h a - inwardMoll P lo hi δ ε hP ψ a =
      inwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a := by
    intro a
    dsimp only [inwardMoll]
    have hK_bdd : ∃ M, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi,
        |mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)| ≤ M := by
      have hcont : Continuous (fun p : ℝ × ℝ => mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)) :=
        ((mollPer_smooth hP hε0 hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
          (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
      refine ⟨M, fun p hp => ?_⟩
      have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
        rcases hp.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      simpa [Real.norm_eq_abs] using hM p hp'
    obtain ⟨M, hM⟩ := hK_bdd
    have hint_f : ∀ f : ℝ × ℝ → ℝ, Integrable f μ →
        Integrable (fun p => (mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)) * f p) μ := by
      intro f hf
      have hcont : Continuous (fun p : ℝ × ℝ => mollPer P ε hP (a.1 - p.1) * moll1D ε (inwardY lo hi δ a.2 - p.2)) :=
        ((mollPer_smooth hP hε0 hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
          (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
      refine (hf.abs.const_mul (max M 0)).mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM p hp).trans (le_max_left _ _)) (abs_nonneg _)
    rw [← integral_sub (hint_f h hh_int) (hint_f ψ hψ_int)]
    congr 1; ext p; ring
  -- Pointwise `(a + b + c)² ≤ 3 (a² + b² + c²)`
  have h3sq : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have hpow_le1 : (1 - δ) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow_nn : 0 ≤ (1 - δ) ^ j := pow_nonneg (by linarith) j
  let T1 : ℝ × ℝ → ℝ := fun a => (1 - δ) ^ j * inwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a
  let T2 : ℝ × ℝ → ℝ := fun a => (1 - δ) ^ j * inwardMoll P lo hi δ ε hP ψ a - ψ a
  let T3 : ℝ × ℝ → ℝ := fun a => ψ a - h a
  have hT1_sq : Integrable (fun a => T1 a ^ 2) μ := by
    have hcd := inwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP (hh_int.sub hψ_int)
    have hcont : Continuous (fun a => T1 a ^ 2) := ((continuous_const.mul hcd.continuous).pow 2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩
      rcases ha.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM a ha').trans (le_max_left _ _)
  have hT2_sq : Integrable (fun a => T2 a ^ 2) μ := by
    have hcd := inwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hψ_int
    have hcont : Continuous (fun a => T2 a ^ 2) := (((continuous_const.mul hcd.continuous).sub hψ.1.continuous).pow 2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩
      rcases ha.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM a ha').trans (le_max_left _ _)
  have hT3_sq : Integrable (fun a => T3 a ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hψ_mem.sub hh).aestronglyMeasurable).1 (hψ_mem.sub hh)
  have hI1 : ∫ a, T1 a ^ 2 ∂μ ≤ 4 * (τ / 9) ^ 2 := by
    have hpow2 : ((1 - δ) ^ j) ^ 2 ≤ 1 := by nlinarith
    have heq : (fun a => T1 a ^ 2) = fun a => ((1 - δ) ^ j) ^ 2 * inwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 := by
      ext a; dsimp only [T1]; ring
    rw [heq, integral_const_mul]
    have hL2 := inwardMoll_L2_le hP hlo hlt hδ0 hδhalf hε0 hεP hεy (hh.sub hψ_mem)
    have hnn : 0 ≤ ∫ a, inwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    calc ((1 - δ) ^ j) ^ 2 * ∫ a, inwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 ∂μ
        ≤ 1 * (4 * ∫ a, (h a - ψ a) ^ 2 ∂μ) :=
          mul_le_mul hpow2 hL2 hnn zero_le_one
      _ ≤ 4 * (τ / 9) ^ 2 := by linarith [hdiff_sq]
  have hI2 : ∫ a, T2 a ^ 2 ∂μ ≤ τ ^ 2 / 9 := by
    have hpt2 : ∀ᵐ a ∂μ, T2 a ^ 2 ≤ η ^ 2 := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_unif a ha.2) 2
    calc ∫ a, T2 a ^ 2 ∂μ ≤ ∫ _a, η ^ 2 ∂μ := integral_mono_ae hT2_sq (integrable_const _) hpt2
      _ = Vvol * η ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real, hμ_vol, ENNReal.toReal_ofReal hVvol_pos.le]
      _ = τ ^ 2 / 9 := by
          dsimp only [η]
          rw [div_pow, mul_pow, Real.sq_sqrt hVvol_pos.le]
          field_simp [hVvol_pos.ne']
          ring
  have hI3 : ∫ a, T3 a ^ 2 ∂μ ≤ (τ / 9) ^ 2 := by
    have heq : (fun a => T3 a ^ 2) = fun a => (h a - ψ a) ^ 2 := by ext a; dsimp only [T3]; ring
    rw [heq]; exact hdiff_sq
  have htot_eq : ∀ a, ((1 - δ) ^ j * inwardMoll P lo hi δ ε hP h a - h a) ^ 2 = (T1 a + T2 a + T3 a) ^ 2 := by
    intro a; dsimp only [T1, T2, T3]; rw [← hmoll_lin a]; ring
  simp_rw [htot_eq]
  have hT12_sq : Integrable (fun a => T1 a ^ 2 + T2 a ^ 2) μ := hT1_sq.add hT2_sq
  have hdom_int : Integrable (fun a => 3 * (T1 a ^ 2 + T2 a ^ 2 + T3 a ^ 2)) μ :=
    (hT12_sq.add hT3_sq).const_mul 3
  have hlhs_int : Integrable (fun a => (T1 a + T2 a + T3 a) ^ 2) μ := by
    refine hdom_int.mono' (((((inwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP (hh_int.sub hψ_int)).continuous.aestronglyMeasurable.const_mul _).add
      (((inwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hψ_int).continuous.aestronglyMeasurable.const_mul _).sub hψ.1.continuous.aestronglyMeasurable)).add
      (hψ.1.continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable)).pow 2) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h3sq _ _ _
  calc ∫ a, (T1 a + T2 a + T3 a) ^ 2 ∂μ
      ≤ ∫ a, 3 * (T1 a ^ 2 + T2 a ^ 2 + T3 a ^ 2) ∂μ :=
        integral_mono hlhs_int hdom_int fun a => h3sq _ _ _
    _ = 3 * (∫ a, T1 a ^ 2 ∂μ + ∫ a, T2 a ^ 2 ∂μ + ∫ a, T3 a ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add hT12_sq hT3_sq, integral_add hT1_sq hT2_sq]
    _ ≤ 3 * (4 * (τ / 9) ^ 2 + τ ^ 2 / 9 + (τ / 9) ^ 2) := by linarith
    _ ≤ τ ^ 2 := by nlinarith

/-- **Smooth `H^m_J` density on the cylinder:** given `q ∈ L¹(cylμ)` with `L²(cylμ)` weak
derivatives `g i j` for all `i ≤ m, j ≤ min J (m - i)` and any `τ > 0`, there exists a
globally smooth `P`-periodic function `u : ℝ × ℝ → ℝ` approximating all weak derivatives
`g i j` simultaneously within `τ` in `L²(cylμ)`. -/
theorem exists_smooth_HmJ_approx {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi))
    {g : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hg_mem : ∀ i ≤ m, ∀ j ≤ min J (m - i), MemLp (g i j) 2 (cylμ P lo hi))
    (hg_weak : ∀ i ≤ m, ∀ j ≤ min J (m - i), ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ p, g i j p * ψ p ∂(cylμ P lo hi))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x y, u (x + P, y) = u (x, y)) ∧
      ∀ i ≤ m, ∀ j ≤ min J (m - i),
        ∫ a, (dxyAux i j u a - g i j a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
  let idx : Finset (ℕ × ℕ) := (Finset.range (m + 1)).product (Finset.range (J + 1))
  have hδ_each : ∀ p : ℕ × ℕ, ∃ δ₀ > 0,
      p.1 ≤ m → p.2 ≤ min J (m - p.1) →
      ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → 0 < ε → ε < P / 4 → ε < δ * (hi - lo) / 4 →
        ∫ a, ((1 - δ) ^ p.2 * inwardMoll P lo hi δ ε hP (g p.1 p.2) a - g p.1 p.2 a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
    intro ⟨i, j⟩
    by_cases h : i ≤ m ∧ j ≤ min J (m - i)
    · obtain ⟨δ₀, hδ₀, hbd⟩ := inwardMoll_L2_approx hP hlo hlt j (hg_mem i h.1 j h.2) hτ
      exact ⟨δ₀, hδ₀, fun _ _ => hbd⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose δf hδf_pos hδf_bd using hδ_each
  have hidx_ne : idx.Nonempty := ⟨(0, 0), by simp [idx]⟩
  let δ : ℝ := min (1 / 2) (idx.inf' hidx_ne δf)
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) ?_
    rw [Finset.lt_inf'_iff]
    intro p _; exact hδf_pos p
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let ε : ℝ := min (P / 8) (δ * (hi - lo) / 8)
  have hε_pos : 0 < ε := lt_min (by positivity) (by nlinarith)
  have hεP : ε < P / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεy : ε < δ * (hi - lo) / 4 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  refine ⟨inwardMoll P lo hi δ ε hP q, inwardMoll_smooth hP hlo hlt hε_pos hεP hq,
    inwardMoll_periodic hP q, fun i hi_le j hj_le => ?_⟩
  have hij_mem : (i, j) ∈ idx :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi_le),
      Finset.mem_range.2 (Nat.lt_succ_of_le (hj_le.trans (min_le_left _ _)))⟩
  have hδ_le_ij : δ ≤ δf (i, j) := (min_le_right _ _).trans (Finset.inf'_le δf hij_mem)
  have hcongr : (fun a => (dxyAux i j (inwardMoll P lo hi δ ε hP q) a - g i j a) ^ 2) =ᵐ[cylμ P lo hi]
      fun a => ((1 - δ) ^ j * inwardMoll P lo hi δ ε hP (g i j) a - g i j a) ^ 2 := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    rw [inwardMoll_dxyAux hP hlo hlt hδ_pos (by linarith) hε_pos hεP hεy hq (hg_weak i hi_le j hj_le) ha.2]
  rw [integral_congr_ae hcongr]
  exact hδf_bd (i, j) hi_le hj_le δ ε hδ_pos hδ_le_ij hε_pos hεP hεy

end SQG.CylWeak

