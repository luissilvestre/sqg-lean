/-
Helper for `Sqg/Strip/Passage.lean`:
1. `L2_le_of_weakL2_raw`: duality characterization of `L²` on the cylinder `(0, 2πN) × E`
   via density of `C^∞_c(U)` (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) and
   Riesz representation on `Lp ℝ 2`.
2. `ibp_dxy_trigSum`: integration by parts for `dxy i j ψ` against a smooth horizontal
   trigonometric sum on `(0, 2πN) × E`, giving explicit `weakL2` upper bounds.
-/
import Mathlib
import Sqg.Strip.Passage.TrigOrtho

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-- The symmetric label set `E = {y | lo ≤ |y| ∧ |y| ≤ hi}`. -/
def symE (lo hi : ℝ) : Set ℝ := {y | lo ≤ |y| ∧ |y| ≤ hi}

/-- The unnormalized cylinder measure on `(0, 2πN] × E`. -/
def cylMeas (N lo hi : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (symE lo hi))

/-- Smooth periodic test functions vanishing near the boundary of `E`. -/
def IsCylTest (N lo hi : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ q : ℝ × ℝ, ψ (q.1 + 2 * π * N, q.2) = ψ q) ∧
  ∃ δ > 0, ∀ q : ℝ × ℝ, (|q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|) → ψ q = 0

/-- Mixed partial derivative `∂_x^i ∂_y^j ψ` (identical to `SQG.dxy`). -/
def dxyRaw (i j : ℕ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (i + j) ψ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))

/-! ### Part 1: Open interior of one period and periodic extension of `C^∞_c` functions -/

/-- Open interior `U = (0, 2πN) × ((-hi, -lo) ∪ (lo, hi))` of one period of the cylinder. -/
def cylOpen (N lo hi : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (2 * π * N) ×ˢ (Ioo (-hi) (-lo) ∪ Ioo lo hi)

theorem isOpen_cylOpen (N lo hi : ℝ) : IsOpen (cylOpen N lo hi) :=
  isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)

theorem symE_eq_union {lo hi : ℝ} (hlo : 0 < lo) :
    symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := by
  ext y
  simp only [symE, mem_ofPred_eq, mem_union, mem_Icc]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact ⟨Or.inr, fun h => h.elim (fun h => by linarith) id⟩
  · rw [abs_of_nonpos hy]
    exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
      fun h => h.elim (fun h => ⟨by linarith, by linarith⟩) (fun h => by linarith)⟩

theorem cylMeas_eq_restrict_open {N lo hi : ℝ} (hlo : 0 < lo) :
    cylMeas N lo hi = volume.restrict (cylOpen N lo hi) := by
  unfold cylMeas cylOpen
  have h2 : symE lo hi =ᵐ[volume] (Ioo (-hi) (-lo) ∪ Ioo lo hi) := by
    rw [symE_eq_union hlo]
    exact Ioo_ae_eq_Icc.symm.union Ioo_ae_eq_Icc.symm
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set h2,
    Measure.prod_restrict]
  rfl

theorem isFiniteMeasure_cylMeas {N lo hi : ℝ} (hlo : 0 < lo) :
    IsFiniteMeasure (cylMeas N lo hi) := by
  rw [cylMeas_eq_restrict_open hlo]
  have hsub : cylOpen N lo hi ⊆ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨hx.1.le, hx.2.le⟩, ?_⟩
    rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
  have hfin : volume (cylOpen N lo hi) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  exact ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩

/-- Extend a compactly supported smooth function `g` on `cylOpen N lo hi` `2πN`-periodically in `x`
to an `IsCylTest` function agreeing with `g` on `cylOpen N lo hi`. -/
theorem exists_cylTest_of_compact_open {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {g : ℝ × ℝ → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ cylOpen N lo hi) :
    ∃ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ ∧ ∀ q ∈ cylOpen N lo hi, ψ q = g q := by
  set P := 2 * π * N
  have hP : 0 < P := by positivity
  -- Define `ψ (x, y) = g (x - P * ⌊x / P⌋, y)`
  let ψ : ℝ × ℝ → ℝ := fun q => g (q.1 - P * (⌊q.1 / P⌋ : ℤ), q.2)
  have hK : IsCompact (tsupport g) := hg_supp
  -- Distance from `tsupport g` to the vertical boundaries `x = 0` and `x = P` and `|y| = lo, hi`
  have hx_margin : ∃ η > 0, ∀ q ∈ tsupport g, η ≤ q.1 ∧ q.1 ≤ P - η := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨q1, hq1_mem, hq1_min⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
      obtain ⟨q2, hq2_mem, hq2_max⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
      have h1 : 0 < q1.1 := (hg_sub hq1_mem).1.1
      have h2 : q2.1 < P := (hg_sub hq2_mem).1.2
      refine ⟨min q1.1 (P - q2.1), lt_min h1 (by linarith), fun q hq => ?_⟩
      have hq1_le : q1.1 ≤ q.1 := hq1_min hq
      have hq2_le : q.1 ≤ q2.1 := hq2_max hq
      exact ⟨(min_le_left _ _).trans hq1_le, by linarith [min_le_right q1.1 (P - q2.1)]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨P / 4, by positivity, fun q hq => by rw [hne] at hq; exact hq.elim⟩
  have hy_margin : ∃ δ > 0, ∀ q ∈ tsupport g, lo + δ < |q.2| ∧ |q.2| < hi - δ := by
    by_cases hne : (tsupport g).Nonempty
    · have hc : ContinuousOn (fun q : ℝ × ℝ => |q.2|) (tsupport g) :=
        (continuous_abs.comp continuous_snd).continuousOn
      obtain ⟨q1, hq1_mem, hq1_min⟩ := hK.exists_isMinOn hne hc
      obtain ⟨q2, hq2_mem, hq2_max⟩ := hK.exists_isMaxOn hne hc
      have h1 : lo < |q1.2| := by
        rcases (hg_sub hq1_mem).2 with h | h
        · rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
        · rw [abs_of_pos (by linarith [h.1])]; exact h.1
      have h2 : |q2.2| < hi := by
        rcases (hg_sub hq2_mem).2 with h | h
        · rw [abs_of_neg (by linarith [h.2])]; linarith [h.1]
        · rw [abs_of_pos (by linarith [h.1])]; exact h.2
      refine ⟨min ((|q1.2| - lo) / 2) ((hi - |q2.2|) / 2),
        lt_min (by linarith) (by linarith), fun q hq => ?_⟩
      have hm1 : |q1.2| ≤ |q.2| := hq1_min hq
      have hm2 : |q.2| ≤ |q2.2| := hq2_max hq
      constructor <;> linarith [min_le_left ((|q1.2| - lo) / 2) ((hi - |q2.2|) / 2),
        min_le_right ((|q1.2| - lo) / 2) ((hi - |q2.2|) / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨(hi - lo) / 4, by linarith, fun q hq => by rw [hne] at hq; exact hq.elim⟩
  obtain ⟨η, hη, hx_m⟩ := hx_margin
  obtain ⟨δ, hδ, hy_m⟩ := hy_margin
  -- Periodicity of `ψ`
  have hper : ∀ q : ℝ × ℝ, ψ (q.1 + P, q.2) = ψ q := by
    intro ⟨x, y⟩
    dsimp [ψ]
    have hdiv : (x + P) / P = x / P + 1 := by field_simp
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    exact congrArg g (Prod.ext (by ring) rfl)
  -- Agreement on `cylOpen`
  have heq : ∀ q ∈ cylOpen N lo hi, ψ q = g q := by
    intro ⟨x, y⟩ ⟨hx, _⟩
    dsimp [ψ]
    have hfl : ⌊x / P⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity [hx.1.le], (div_lt_one hP).mpr hx.2⟩
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]
  -- Support condition in `y`
  have hsupp_y : ∀ q : ℝ × ℝ, (|q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|) → ψ q = 0 := by
    intro q hq
    dsimp [ψ]
    by_contra hne
    have hmem : (q.1 - P * (⌊q.1 / P⌋ : ℤ), q.2) ∈ tsupport g := subset_tsupport g hne
    have hbd := hy_m _ hmem
    rcases hq with h | h <;> linarith
  -- Smoothness of `ψ` at every point `q₀ = (x₀, y₀)`
  have hcd : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro ⟨x₀, y₀⟩
    set k : ℤ := ⌊x₀ / P⌋
    set r : ℝ := x₀ - P * (k : ℝ)
    have hr0 : 0 ≤ r := by
      have : (k : ℝ) ≤ x₀ / P := Int.floor_le (x₀ / P)
      have := (le_div_iff₀ hP).mp this
      linarith
    have hrP : r < P := by
      have : x₀ / P < (k : ℝ) + 1 := Int.lt_floor_add_one (x₀ / P)
      have := (div_lt_iff₀ hP).mp this
      linarith
    -- Case 1: `r ∈ (0, P)` → `⌊x / P⌋ = k` locally, so `ψ = g(x - Pk, y)` on a neighborhood
    by_cases hr_pos : 0 < r
    · have hnhds : ∀ᶠ q : ℝ × ℝ in 𝓝 (x₀, y₀), ψ q = g (q.1 - P * (k : ℝ), q.2) := by
        have hopen : IsOpen {q : ℝ × ℝ | P * (k : ℝ) < q.1 ∧ q.1 < P * ((k : ℝ) + 1)} :=
          (isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)
        have hmem : (x₀, y₀) ∈ {q : ℝ × ℝ | P * (k : ℝ) < q.1 ∧ q.1 < P * ((k : ℝ) + 1)} := by
          exact ⟨by linarith, by linarith⟩
        filter_upwards [hopen.mem_nhds hmem] with ⟨x, y⟩ ⟨hx1, hx2⟩
        dsimp [ψ]
        have hfl : ⌊x / P⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hP).mpr (by linarith), (div_lt_iff₀ hP).mpr (by linarith)⟩
        rw [hfl]
      exact (hg_cd.contDiffAt.comp (x₀, y₀)
        (((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt)).congr_of_eventuallyEq hnhds
    · -- Case 2: `r = 0`, so `x₀ = P * k`; on a `min(η/2, P/2)`-neighborhood of `x₀`, `ψ = 0`!
      have hr0_eq : r = 0 := le_antisymm (not_lt.mp hr_pos) hr0
      have hx0_eq : x₀ = P * (k : ℝ) := by linarith
      set ε := min (η / 2) (P / 2)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      have hnhds : ∀ᶠ q : ℝ × ℝ in 𝓝 (x₀, y₀), ψ q = 0 := by
        have hopen : IsOpen {q : ℝ × ℝ | |q.1 - x₀| < ε} :=
          isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
        have hmem : (x₀, y₀) ∈ {q : ℝ × ℝ | |q.1 - x₀| < ε} := by simp [hε]
        filter_upwards [hopen.mem_nhds hmem] with ⟨x, y⟩ hx
        dsimp [ψ]
        have hx_abs : |x - P * (k : ℝ)| < ε := by simpa [hx0_eq] using hx
        have h1 : -ε < x - P * (k : ℝ) ∧ x - P * (k : ℝ) < ε := abs_lt.mp hx_abs
        have hε_η : ε ≤ η / 2 := min_le_left _ _
        have hε_P : ε ≤ P / 2 := min_le_right _ _
        by_contra hne
        have hm := hx_m _ (subset_tsupport g hne)
        rcases le_or_gt (P * (k : ℝ)) x with hge | hlt'
        · have hfl : ⌊x / P⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hP).mpr (by linarith), (div_lt_iff₀ hP).mpr (by linarith)⟩
          rw [hfl] at hm; linarith
        · have hfl : ⌊x / P⌋ = k - 1 := by
            rw [Int.floor_eq_iff]; push_cast
            exact ⟨(le_div_iff₀ hP).mpr (by linarith), (div_lt_iff₀ hP).mpr (by linarith)⟩
          rw [hfl] at hm; push_cast at hm; linarith
      exact contDiffAt_const.congr_of_eventuallyEq hnhds
  exact ⟨ψ, ⟨hcd, hper, δ, hδ, hsupp_y⟩, heq⟩

/-! ### Part 2: Duality `weakL2 0 0 ≤ A` implies `MemLp f 2` and `∫ f² ≤ A²` -/

/-- If `f` is integrable on `cylMeas N lo hi` and satisfies `|∫ f ψ| ≤ A` for every `IsCylTest`
function `ψ` with `∫ ψ² ≤ 1`, then `f ∈ L²(cylMeas N lo hi)` and `∫ f² ≤ A²`. -/
theorem L2_le_of_weakL2_raw {N lo hi A : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    {f : ℝ × ℝ → ℝ} (hf_int : Integrable f (cylMeas N lo hi))
    (hweak : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
      (∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) ≤ 1 →
      |∫ q, f q * ψ q ∂(cylMeas N lo hi)| ≤ A) :
    MemLp f 2 (cylMeas N lo hi) ∧ (∫ q, f q ^ 2 ∂(cylMeas N lo hi)) ≤ A ^ 2 := by
  set μ := cylMeas N lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylMeas hlo
  set U := cylOpen N lo hi
  have hU_open : IsOpen U := isOpen_cylOpen N lo hi
  have hμ_eq : μ = volume.restrict U := cylMeas_eq_restrict_open hlo
  -- Step 1: Bound `|∫ f ψ| ≤ A * √(∫ ψ²)` for ALL `ψ` with `IsCylTest`
  have hscale : ∀ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ →
      |∫ q, f q * ψ q ∂μ| ≤ A * √(∫ q, ψ q ^ 2 ∂μ) := by
    intro ψ hψ
    have hψ_bdd : ∃ M : ℝ, ∀ q ∈ U, |ψ q| ≤ M := by
      have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
      refine ⟨M, fun q hq => ?_⟩
      have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
        rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
      simpa [Real.norm_eq_abs] using hM q hq'
    have hψ_sq_int : Integrable (fun q => ψ q ^ 2) μ := by
      obtain ⟨M, hM⟩ := hψ_bdd
      refine (integrable_const (max M 0 ^ 2)).mono'
        (hψ.1.continuous.pow 2).aestronglyMeasurable ?_
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |ψ q| ≤ max M 0 := (hM q hq).trans (le_max_left _ _)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at h2
    set nrm := √(∫ q, ψ q ^ 2 ∂μ)
    by_cases hn0 : nrm = 0
    · -- `∫ ψ² = 0` → `ψ = 0` a.e. on `U` → `∫ f ψ = 0`
      have hint0 : ∫ q, ψ q ^ 2 ∂μ = 0 := by
        have hnn : 0 ≤ ∫ q, ψ q ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
        nlinarith [sq_sqrt hnn, sq_nonneg nrm]
      have hae0 : ∀ᵐ q ∂μ, ψ q ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hψ_sq_int).mp hint0
      have hzero : ∫ q, f q * ψ q ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with q hq
        simp [sq_eq_zero_iff.mp hq]
      rw [hzero, abs_zero, hn0, mul_zero]
    · have hn_pos : 0 < nrm := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hn0)
      have htest' : IsCylTest N lo hi (fun q => nrm⁻¹ * ψ q) := by
        refine ⟨contDiff_const.mul hψ.1, fun q => by simp [hψ.2.1 q], ?_⟩
        obtain ⟨δ, hδ, h0⟩ := hψ.2.2
        exact ⟨δ, hδ, fun q hq => by simp [h0 q hq]⟩
      have hsq_le : (∫ q, (nrm⁻¹ * ψ q) ^ 2 ∂μ) ≤ 1 := by
        have h1 : (fun q => (nrm⁻¹ * ψ q) ^ 2) = fun q => nrm⁻¹ ^ 2 * ψ q ^ 2 := by
          ext q; ring
        rw [h1, integral_const_mul]
        have hnn : 0 ≤ ∫ q, ψ q ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
        have hsq : nrm ^ 2 = ∫ q, ψ q ^ 2 ∂μ := sq_sqrt hnn
        rw [← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hn_pos.ne')]
      have hb := hweak (fun q => nrm⁻¹ * ψ q) htest' hsq_le
      have hlin : (∫ q, f q * (nrm⁻¹ * ψ q) ∂μ) = nrm⁻¹ * ∫ q, f q * ψ q ∂μ := by
        rw [← integral_const_mul]
        congr 1; ext q; ring
      rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hb
      calc |∫ q, f q * ψ q ∂μ| = nrm * (nrm⁻¹ * |∫ q, f q * ψ q ∂μ|) := by field_simp
        _ ≤ nrm * A := mul_le_mul_of_nonneg_left hb hn_pos.le
        _ = A * nrm := mul_comm _ _
  -- Step 2: Submodule `V ⊆ Lp ℝ 2 μ` of classes represented by `IsCylTest` functions
  let memV : Set (Lp ℝ 2 μ) := {v | ∃ ψ : ℝ × ℝ → ℝ, IsCylTest N lo hi ψ ∧ (v : ℝ × ℝ → ℝ) =ᵐ[μ] ψ}
  have hmemLp_test : ∀ ψ, IsCylTest N lo hi ψ → MemLp ψ 2 μ := by
    intro ψ hψ
    have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable M ?_
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with q hq
    refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
    rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
  let V : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := memV
      zero_mem' := ⟨0, ⟨contDiff_const, fun _ => rfl, (hi - lo) / 2, by linarith, fun _ _ => rfl⟩,
        Lp.coeFn_zero ℝ 2 μ⟩
      add_mem' := by
        rintro u v ⟨ψ₁, hψ₁, hu⟩ ⟨ψ₂, hψ₂, hv⟩
        refine ⟨fun q => ψ₁ q + ψ₂ q, ?_, ?_⟩
        · refine ⟨hψ₁.1.add hψ₂.1, fun q => by simp [hψ₁.2.1 q, hψ₂.2.1 q], ?_⟩
          obtain ⟨δ₁, hδ₁, h1⟩ := hψ₁.2.2
          obtain ⟨δ₂, hδ₂, h2⟩ := hψ₂.2.2
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
          have hq1 : |q.2| ≤ lo + δ₁ ∨ hi - δ₁ ≤ |q.2| := by
            rcases hq with h | h
            · left; linarith [min_le_left δ₁ δ₂]
            · right; linarith [min_le_left δ₁ δ₂]
          have hq2 : |q.2| ≤ lo + δ₂ ∨ hi - δ₂ ≤ |q.2| := by
            rcases hq with h | h
            · left; linarith [min_le_right δ₁ δ₂]
            · right; linarith [min_le_right δ₁ δ₂]
          simp [h1 q hq1, h2 q hq2]
        · filter_upwards [Lp.coeFn_add u v, hu, hv] with q hadd h1 h2
          rw [hadd, Pi.add_apply, h1, h2]
      smul_mem' := by
        rintro c u ⟨ψ, hψ, hu⟩
        refine ⟨fun q => c * ψ q, ?_, ?_⟩
        · refine ⟨contDiff_const.mul hψ.1, fun q => by simp [hψ.2.1 q], ?_⟩
          obtain ⟨δ, hδ, h0⟩ := hψ.2.2
          exact ⟨δ, hδ, fun q hq => by simp [h0 q hq]⟩
        · filter_upwards [Lp.coeFn_smul c u, hu] with q hsm h1
          rw [hsm, Pi.smul_apply, smul_eq_mul, h1] }
  -- Step 3: `V` is dense in `Lp ℝ 2 μ` (via `Vᗮ = ⊥` and `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`)
  have hV_dense : Dense (V : Set (Lp ℝ 2 μ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    rw [← Submodule.orthogonal_eq_bot_iff]
    rw [eq_bot_iff]
    intro h hh
    have hh_orth : ∀ v ∈ V, ⟪v, h⟫ = 0 := fun v hv => by
      have hv_cl : v ∈ V.topologicalClosure := Submodule.le_topologicalClosure V hv
      exact (Submodule.mem_orthogonal _ _).mp hh v hv_cl
    let hfn : ℝ × ℝ → ℝ := (h : ℝ × ℝ → ℝ)
    have hh_int : Integrable hfn μ := (Lp.memLp h).integrable one_le_two
    have hh_loc : LocallyIntegrableOn hfn U volume := by
      have hh_int' : Integrable hfn (volume.restrict U) := hμ_eq ▸ hh_int
      exact IntegrableOn.locallyIntegrableOn hh_int'
    have hzero_on_U : ∀ᵐ q ∂volume, q ∈ U → hfn q = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc ?_
      intro g hg_cd hg_supp hg_sub
      obtain ⟨ψ, hψ, hψ_eq⟩ := exists_cylTest_of_compact_open hN hlo hlt hg_cd hg_supp hg_sub
      let v : Lp ℝ 2 μ := (hmemLp_test ψ hψ).toLp ψ
      have hv_mem : v ∈ V := ⟨ψ, hψ, MemLp.coeFn_toLp _⟩
      have hinner0 : ⟪v, h⟫ = 0 := hh_orth v hv_mem
      rw [L2.inner_def] at hinner0
      have h1 : (∫ q, g q • hfn q) = ∫ q in U, g q * hfn q := by
        rw [← integral_indicator hU_open.measurableSet]
        congr 1; ext q
        by_cases hq : q ∈ U
        · simp [hq]
        · have hg0 : g q = 0 := by
            by_contra hne
            exact hq (hg_sub (subset_tsupport g hne))
          simp [hq, hg0]
      rw [h1, ← hμ_eq]
      have h2 : (∫ q, g q * hfn q ∂μ) = ∫ q, ⟪(v : ℝ × ℝ → ℝ) q, hfn q⟫ ∂μ := by
        refine integral_congr_ae ?_
        have hmem_U : ∀ᵐ q ∂μ, q ∈ U := by rw [hμ_eq]; exact ae_restrict_mem hU_open.measurableSet
        filter_upwards [hmem_U, MemLp.coeFn_toLp (hmemLp_test ψ hψ)] with q hq hvq
        rw [hvq, hψ_eq q hq]
        show g q * hfn q = hfn q * g q
        exact mul_comm _ _
      rw [h2]
      exact hinner0
    have hh_ae0 : (h : ℝ × ℝ → ℝ) =ᵐ[μ] (0 : Lp ℝ 2 μ) := by
      have h1 : ∀ᵐ q ∂μ, hfn q = 0 := by
        have h1' : ∀ᵐ q ∂(volume.restrict U), hfn q = 0 :=
          (ae_restrict_iff' hU_open.measurableSet).mpr hzero_on_U
        exact hμ_eq.symm ▸ h1'
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 μ] with q hq h0
      rw [h0, Pi.zero_apply]; exact hq
    exact Lp.ext hh_ae0
  -- Step 4: Bounded linear functional `Λ₀ : V →L[ℝ] ℝ` given by `v ↦ ∫ f v ∂μ`, extend to `Lp ℝ 2 μ`
  have hf_mul_int : ∀ v : V, Integrable (fun q => f q * (v.1 : ℝ × ℝ → ℝ) q) μ := by
    rintro ⟨v, ψ, hψ, hv⟩
    have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    have hψ_int : Integrable (fun q => f q * ψ q) μ := by
      refine (hf_int.norm.const_mul (max M 0)).mono'
        (hf_int.aestronglyMeasurable.mul hψ.1.continuous.aestronglyMeasurable) ?_
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with q hq
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
      have hq' : q ∈ Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
        rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
      have hle : |ψ q| ≤ max M 0 :=
        (show |ψ q| ≤ M by simpa [Real.norm_eq_abs] using hM q hq').trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    refine hψ_int.congr ?_
    filter_upwards [hv] with q hq
    rw [hq]
  let Λ₀_lin : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ q, f q * (v.1 : ℝ × ℝ → ℝ) q ∂μ
      map_add' := fun u v => by
        have hadd : (fun q => f q * ((u + v : V).1 : ℝ × ℝ → ℝ) q) =ᵐ[μ]
            fun q => f q * (u.1 : ℝ × ℝ → ℝ) q + f q * (v.1 : ℝ × ℝ → ℝ) q := by
          filter_upwards [Lp.coeFn_add u.1 v.1] with q hq
          change f q * ((u.1 + v.1 : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) q = _
          rw [hq, Pi.add_apply]; ring
        rw [integral_congr_ae hadd, integral_add (hf_mul_int u) (hf_mul_int v)]
      map_smul' := fun c u => by
        have hsm : (fun q => f q * ((c • u : V).1 : ℝ × ℝ → ℝ) q) =ᵐ[μ]
            fun q => c * (f q * (u.1 : ℝ × ℝ → ℝ) q) := by
          filter_upwards [Lp.coeFn_smul c u.1] with q hq
          change f q * ((c • u.1 : Lp ℝ 2 μ) : ℝ × ℝ → ℝ) q = _
          rw [hq, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hsm, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hΛ₀_bd : ∀ v : V, ‖Λ₀_lin v‖ ≤ A * ‖v‖ := by
    rintro ⟨v, ψ, hψ, hv⟩
    change |∫ q, f q * (v : ℝ × ℝ → ℝ) q ∂μ| ≤ A * ‖v‖
    have h1 : (∫ q, f q * (v : ℝ × ℝ → ℝ) q ∂μ) = ∫ q, f q * ψ q ∂μ :=
      integral_congr_ae (hv.mono fun q hq => by dsimp only; rw [hq])
    have h2 : (∫ q, ψ q ^ 2 ∂μ) = ‖v‖ ^ 2 := by
      have hsq : ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
      rw [hsq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv] with q hq
      rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [h1]
    calc |∫ q, f q * ψ q ∂μ| ≤ A * √(∫ q, ψ q ^ 2 ∂μ) := hscale ψ hψ
      _ = A * √(‖v‖ ^ 2) := by rw [h2]
      _ = A * ‖v‖ := by rw [sqrt_sq (norm_nonneg v)]
  let Λ₀ : V →L[ℝ] ℝ := Λ₀_lin.mkContinuous A hΛ₀_bd
  -- Extend `Λ₀` along the dense isometric inclusion `V.subtypeL : V →L[ℝ] Lp ℝ 2 μ`
  have hdense_rng : DenseRange V.subtypeL := by
    rw [DenseRange]
    convert hV_dense
    ext x
    simp
  have hisom : IsUniformInducing V.subtypeL := isometry_subtypeVal.isUniformInducing
  let Λ : Lp ℝ 2 μ →L[ℝ] ℝ := Λ₀.extend V.subtypeL
  have hΛ_eq : ∀ v : V, Λ v.1 = Λ₀ v := fun v =>
    ContinuousLinearMap.extend_eq Λ₀ hdense_rng hisom v
  have hΛ_norm : ‖Λ‖ ≤ A := by
    refine ContinuousLinearMap.opNorm_le_bound Λ hA fun x => ?_
    -- By continuity of `x ↦ ‖Λ x‖` and `x ↦ A * ‖x‖` and density of `V`
    have hclosed : IsClosed {y : Lp ℝ 2 μ | ‖Λ y‖ ≤ A * ‖y‖} :=
      isClosed_le (Λ.continuous.norm) (continuous_const.mul continuous_norm)
    have hsub : (V : Set (Lp ℝ 2 μ)) ⊆ {y : Lp ℝ 2 μ | ‖Λ y‖ ≤ A * ‖y‖} := by
      intro y hy
      change ‖Λ y‖ ≤ A * ‖y‖
      have := hΛ_eq ⟨y, hy⟩
      rw [this]
      exact hΛ₀_bd ⟨y, hy⟩
    have hall : Set.univ ⊆ {y : Lp ℝ 2 μ | ‖Λ y‖ ≤ A * ‖y‖} := by
      rw [← hV_dense.closure_eq]
      exact closure_minimal hsub hclosed
    exact hall (mem_univ x)
  -- Step 5: Riesz representation `g ∈ Lp ℝ 2 μ` with `‖g‖ = ‖Λ‖ ≤ A`
  let g : Lp ℝ 2 μ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm Λ
  have hg_norm : ‖g‖ ≤ A := by
    have : ‖g‖ = ‖Λ‖ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm.norm_map Λ
    linarith
  have hg_inner : ∀ v : Lp ℝ 2 μ, ⟪g, v⟫ = Λ v := fun v => by
    have := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).apply_symm_apply Λ
    exact congrArg (fun φ => φ v) this
  -- Step 6: `f = g` a.e. on `U` by `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`
  let gfn : ℝ × ℝ → ℝ := (g : ℝ × ℝ → ℝ)
  have hfg_int : Integrable (fun q => f q - gfn q) μ :=
    hf_int.sub ((Lp.memLp g).integrable one_le_two)
  have hfg_loc : LocallyIntegrableOn (fun q => f q - gfn q) U volume := by
    have hfg_int' : Integrable (fun q => f q - gfn q) (volume.restrict U) := hμ_eq ▸ hfg_int
    exact IntegrableOn.locallyIntegrableOn hfg_int'
  have hfg_ae : ∀ᵐ q ∂volume, q ∈ U → f q - gfn q = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hfg_loc ?_
    intro φ hφ_cd hφ_supp hφ_sub
    obtain ⟨ψ, hψ, hψ_eq⟩ := exists_cylTest_of_compact_open hN hlo hlt hφ_cd hφ_supp hφ_sub
    let v : Lp ℝ 2 μ := (hmemLp_test ψ hψ).toLp ψ
    have hv_mem : v ∈ V := ⟨ψ, hψ, MemLp.coeFn_toLp _⟩
    have h1 : (∫ q, φ q • (f q - gfn q)) =
        ∫ q in U, φ q * (f q - gfn q) := by
      rw [← integral_indicator hU_open.measurableSet]
      congr 1; ext q
      by_cases hq : q ∈ U
      · simp [hq]
      · have hφ0 : φ q = 0 := by
          by_contra hne
          exact hq (hφ_sub (subset_tsupport φ hne))
        simp [hq, hφ0]
    rw [h1, ← hμ_eq]
    have h2 : (∫ q, φ q * (f q - gfn q) ∂μ) =
        (∫ q, f q * (v : ℝ × ℝ → ℝ) q ∂μ) - ⟪g, v⟫ := by
      have hv_f := hf_mul_int ⟨v, hv_mem⟩
      have hv_g : Integrable (fun q => gfn q * (v : ℝ × ℝ → ℝ) q) μ :=
        (Lp.memLp g).integrable_mul (Lp.memLp v)
      have hcongr : (fun q => φ q * (f q - gfn q)) =ᵐ[μ]
          fun q => f q * (v : ℝ × ℝ → ℝ) q - gfn q * (v : ℝ × ℝ → ℝ) q := by
        have hmem_U : ∀ᵐ q ∂μ, q ∈ U := by rw [hμ_eq]; exact ae_restrict_mem hU_open.measurableSet
        filter_upwards [hmem_U, MemLp.coeFn_toLp (hmemLp_test ψ hψ)] with q hq hvq
        rw [hvq, hψ_eq q hq]; ring
      rw [integral_congr_ae hcongr, integral_sub hv_f hv_g, L2.inner_def]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      show gfn q * (v : ℝ × ℝ → ℝ) q = (v : ℝ × ℝ → ℝ) q * gfn q
      exact mul_comm _ _
    rw [h2, hg_inner v, hΛ_eq ⟨v, hv_mem⟩]
    exact sub_self _
  have hfg_eq : f =ᵐ[μ] gfn := by
    have h1 : ∀ᵐ q ∂(volume.restrict U), f q = gfn q := by
      rw [ae_restrict_iff' hU_open.measurableSet]
      filter_upwards [hfg_ae] with q hq hqU
      exact sub_eq_zero.mp (hq hqU)
    exact hμ_eq.symm ▸ h1
  constructor
  · exact (Lp.memLp g).ae_eq hfg_eq.symm
  · have hsq_eq : (∫ q, f q ^ 2 ∂μ) = ‖g‖ ^ 2 := by
      have h1 : ‖g‖ ^ 2 = ⟪g, g⟫ := (real_inner_self_eq_norm_sq g).symm
      rw [h1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfg_eq] with q hq
      rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hsq_eq]
    exact pow_le_pow_left₀ (norm_nonneg g) hg_norm 2

/-! ### Part 3: Integration by parts for `dxyRaw i j` on the cylinder -/

/-- `∂_x ψ` of an `IsCylTest` function is again `IsCylTest`. -/
theorem isCylTest_deriv_x {N lo hi : ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => deriv (fun x => ψ (x, q.2)) q.1) := by
  have heq : (fun q : ℝ × ℝ => deriv (fun x => ψ (x, q.2)) q.1) =
      fun q => fderiv ℝ ψ q (1, 0) := by
    ext ⟨x, y⟩
    have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hψ.1.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · exact (hψ.1.fderiv_right (by simp)).clm_apply contDiff_const
  · intro ⟨x, y⟩
    rw [← heq]
    dsimp only
    have hsh : (fun t : ℝ => ψ (t, y)) = fun t => ψ (t + 2 * π * N, y) := by
      ext t; exact (hψ.2.1 (t, y)).symm
    have h1 : deriv (fun t => ψ (t + 2 * π * N, y)) x = deriv (fun t => ψ (t, y)) (x + 2 * π * N) :=
      deriv_comp_add_const (fun t => ψ (t, y)) (2 * π * N) x
    rw [← h1, ← hsh]
  · obtain ⟨δ, hδ, h0⟩ := hψ.2.2
    refine ⟨δ, hδ, fun ⟨x, y⟩ hy => ?_⟩
    rw [← heq]
    dsimp only
    have hconst : (fun t : ℝ => ψ (t, y)) = fun _ => 0 := by ext t; exact h0 (t, y) hy
    rw [hconst, deriv_const]

/-- `∂_y ψ` of an `IsCylTest` function is again `IsCylTest`. -/
theorem isCylTest_deriv_y {N lo hi : ℝ} {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) :
    IsCylTest N lo hi (fun q => deriv (fun y => ψ (q.1, y)) q.2) := by
  have heq : (fun q : ℝ × ℝ => deriv (fun y => ψ (q.1, y)) q.2) =
      fun q => fderiv ℝ ψ q (0, 1) := by
    ext ⟨x, y⟩
    have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hψ.1.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · exact (hψ.1.fderiv_right (by simp)).clm_apply contDiff_const
  · intro ⟨x, y⟩
    rw [← heq]
    dsimp only
    have hper : (fun t : ℝ => ψ (x + 2 * π * N, t)) = fun t => ψ (x, t) := by
      ext t; exact hψ.2.1 (x, t)
    rw [hper]
  · obtain ⟨δ, hδ, h0⟩ := hψ.2.2
    refine ⟨δ / 2, by linarith, fun ⟨x, y⟩ hy => ?_⟩
    rw [← heq]
    have hnhds : ∀ᶠ t in 𝓝 y, ψ (x, t) = 0 := by
      have hopen : IsOpen {t : ℝ | |t| < lo + δ ∨ hi - δ < |t|} :=
        (isOpen_lt continuous_abs continuous_const).union
          (isOpen_lt continuous_const continuous_abs)
      have hmem : y ∈ {t : ℝ | |t| < lo + δ ∨ hi - δ < |t|} := by
        rcases hy with h | h
        · left; linarith
        · right; linarith
      filter_upwards [hopen.mem_nhds hmem] with t ht
      exact h0 (x, t) (ht.imp le_of_lt le_of_lt)
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hnhds |>.deriv

theorem dxyRaw_zero_zero (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : dxyRaw 0 0 ψ q = ψ q := by
  unfold dxyRaw; simp

theorem dxyRaw_succ_y (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxyRaw i (j + 1) ψ q = dxyRaw i j (fun p => deriv (fun y => ψ (p.1, y)) p.2) q := by
  unfold dxyRaw
  have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := ψ) (x := q) (n := i + j)
    (fun l : Fin ((i + j) + 1) => if (l : ℕ) < i then (1, 0) else (0, 1))
  change (iteratedFDeriv ℝ ((i + j) + 1) ψ q
      (fun l : Fin ((i + j) + 1) => if (l : ℕ) < i then (1, 0) else (0, 1))) = _
  rw [h1]
  have hlast : (if ((Fin.last (i + j) : Fin ((i + j) + 1)) : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (0, 1) := by
    simp
  rw [hlast]
  have hinit : Fin.init (fun l : Fin ((i + j) + 1) => if (l : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
      (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1)) := by
    funext l; simp [Fin.init]
  rw [hinit]
  have hev : (fun p : ℝ × ℝ => deriv (fun y => ψ (p.1, y)) p.2) =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ (fun p => fderiv ℝ ψ p) := by
    ext ⟨x, y⟩
    dsimp [ContinuousLinearMap.apply]
    have h : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hψ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt y h).deriv
  rw [hev]
  have hcd_fd : ContDiff ℝ (i + j : ℕ) (fun p => fderiv ℝ ψ p) :=
    (hψ.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  rw [(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).iteratedFDeriv_comp_left hcd_fd.contDiffAt le_rfl]
  rfl

theorem dxyRaw_succ_x (i : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxyRaw (i + 1) 0 ψ q = dxyRaw i 0 (fun p => deriv (fun x => ψ (x, p.2)) p.1) q := by
  unfold dxyRaw
  have h1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := ψ) (x := q) (n := i)
    (fun l : Fin (i + 1) => if (l : ℕ) < i + 1 then (1, 0) else (0, 1))
  simp only [Nat.add_zero] at h1 ⊢
  rw [h1]
  have hlast : (if ((Fin.last i : Fin (i + 1)) : ℕ) < i + 1 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (1, 0) := by
    simp
  rw [hlast]
  have hinit : Fin.init (fun l : Fin (i + 1) => if (l : ℕ) < i + 1 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) =
      (fun l : Fin i => if (l : ℕ) < i then (1, 0) else (0, 1)) := by
    funext l
    simp [Fin.init, l.isLt, Nat.lt_succ_of_lt l.isLt]
  rw [hinit]
  have hev : (fun p : ℝ × ℝ => deriv (fun x => ψ (x, p.2)) p.1) =
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ (fun p => fderiv ℝ ψ p) := by
    ext ⟨x, y⟩
    dsimp [ContinuousLinearMap.apply]
    have h : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hψ.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x h).deriv
  rw [hev]
  have hcd_fd : ContDiff ℝ (i : ℕ) (fun p => fderiv ℝ ψ p) :=
    (hψ.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  rw [(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).iteratedFDeriv_comp_left hcd_fd.contDiffAt le_rfl]
  rfl

/-- 1D integration by parts on `symE lo hi` for a smooth function `a` on `symE lo hi` against
`∂_y ψ` when `ψ` vanishes near `±lo, ±hi`. -/
theorem ibp_symE_one {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {a b : ℝ → ℝ} (ha : ∀ y ∈ symE lo hi, HasDerivAt a (b y) y)
    (hb_cont : ContinuousOn b (symE lo hi))
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_zero : ∃ δ > 0, ∀ y, (|y| ≤ lo + δ ∨ hi - δ ≤ |y|) → φ y = 0) :
    (∫ y in symE lo hi, a y * deriv φ y) = -(∫ y in symE lo hi, b y * φ y) := by
  have hIcc_ibp : ∀ u v : ℝ, u ≤ v → Icc u v ⊆ symE lo hi → φ u = 0 → φ v = 0 →
      (∫ y in Icc u v, a y * deriv φ y) = -(∫ y in Icc u v, b y * φ y) := by
    intro u v huv hsub hu hv
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le huv, ← intervalIntegral.integral_of_le huv]
    have hprod : ∀ y ∈ uIcc u v, HasDerivAt (fun t => a t * φ t) (b y * φ y + a y * deriv φ y) y := by
      intro y hy
      rw [uIcc_of_le huv] at hy
      exact (ha y (hsub hy)).mul (hφ_cd.differentiable (by simp) y).hasDerivAt
    have ha_cont : ContinuousOn a (Icc u v) := fun y hy => (ha y (hsub hy)).continuousAt.continuousWithinAt
    have hb_c : ContinuousOn b (Icc u v) := hb_cont.mono hsub
    have hφ_c : ContinuousOn φ (Icc u v) := hφ_cd.continuous.continuousOn
    have hdφ_c : ContinuousOn (deriv φ) (Icc u v) := (hφ_cd.continuous_deriv (by simp)).continuousOn
    have hi1 : IntervalIntegrable (fun y => b y * φ y) volume u v :=
      (hb_c.mul hφ_c).intervalIntegrable_of_Icc huv
    have hi2 : IntervalIntegrable (fun y => a y * deriv φ y) volume u v :=
      (ha_cont.mul hdφ_c).intervalIntegrable_of_Icc huv
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, hu, hv, mul_zero, mul_zero, sub_self] at hftc
    linarith
  obtain ⟨δ, hδ, h0⟩ := hφ_zero
  have hE_eq : symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := symE_eq_union hlo
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  have hsub_neg : Icc (-hi) (-lo) ⊆ symE lo hi := by rw [hE_eq]; exact subset_union_left
  have hsub_pos : Icc lo hi ⊆ symE lo hi := by rw [hE_eq]; exact subset_union_right
  have ha_cont : ContinuousOn a (symE lo hi) := fun y hy => (ha y hy).continuousAt.continuousWithinAt
  have hφ_c : ContinuousOn φ (symE lo hi) := hφ_cd.continuous.continuousOn
  have hdφ_c : ContinuousOn (deriv φ) (symE lo hi) := (hφ_cd.continuous_deriv (by simp)).continuousOn
  have h1 : IntegrableOn (fun y => a y * deriv φ y) (Icc (-hi) (-lo)) :=
    ((ha_cont.mono hsub_neg).mul (hdφ_c.mono hsub_neg)).integrableOn_Icc
  have h2 : IntegrableOn (fun y => a y * deriv φ y) (Icc lo hi) :=
    ((ha_cont.mono hsub_pos).mul (hdφ_c.mono hsub_pos)).integrableOn_Icc
  have h3 : IntegrableOn (fun y => b y * φ y) (Icc (-hi) (-lo)) :=
    ((hb_cont.mono hsub_neg).mul (hφ_c.mono hsub_neg)).integrableOn_Icc
  have h4 : IntegrableOn (fun y => b y * φ y) (Icc lo hi) :=
    ((hb_cont.mono hsub_pos).mul (hφ_c.mono hsub_pos)).integrableOn_Icc
  rw [hE_eq, setIntegral_union hdisj measurableSet_Icc h1 h2,
    setIntegral_union hdisj measurableSet_Icc h3 h4]
  have hp1 := hIcc_ibp (-hi) (-lo) (by linarith) hsub_neg
    (h0 (-hi) (Or.inr (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)))
    (h0 (-lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]; linarith)))
  have hp2 := hIcc_ibp lo hi hlt.le hsub_pos
    (h0 lo (Or.inl (by rw [abs_of_pos hlo]; linarith)))
    (h0 hi (Or.inr (by rw [abs_of_pos (by linarith)]; linarith)))
  linarith

/-- 1D periodic integration by parts on `[0, 2πN]` for `cos(nx/N)` and `sin(nx/N)`. -/
theorem ibp_per_one {N : ℝ} {u u' φ : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hu'_cont : Continuous u')
    (hu_per : u (2 * π * N) = u 0)
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_per : φ (2 * π * N) = φ 0) :
    (∫ x in (0 : ℝ)..(2 * π * N), u x * deriv φ x) =
      -(∫ x in (0 : ℝ)..(2 * π * N), u' x * φ x) := by
  have hprod : ∀ x ∈ uIcc 0 (2 * π * N),
      HasDerivAt (fun t => u t * φ t) (u' x * φ x + u x * deriv φ x) x := fun x _ =>
    (hu x).mul (hφ_cd.differentiable (by simp) x).hasDerivAt
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hi1 : IntervalIntegrable (fun x => u' x * φ x) volume 0 (2 * π * N) :=
    (hu'_cont.mul hφ_cd.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => u x * deriv φ x) volume 0 (2 * π * N) :=
    (hu_cont.mul (hφ_cd.continuous_deriv (by simp))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, hu_per, hφ_per, sub_self] at hftc
  linarith

/-- Iterated `x`-derivative of `a cos(kx) + b sin(kx)` as a function of `x`:
each step replaces `(a, b) ↦ (k * b, -k * a)` (with `k = n / N`). -/
def trigDerivPair (k : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, p => p
  | i + 1, p => trigDerivPair k i (k * p.2, -(k * p.1))

theorem trigDerivPair_norm_sq (k : ℝ) (i : ℕ) (a b : ℝ) :
    (trigDerivPair k i (a, b)).1 ^ 2 + (trigDerivPair k i (a, b)).2 ^ 2 =
      k ^ (2 * i) * (a ^ 2 + b ^ 2) := by
  induction i generalizing a b with
  | zero => simp [trigDerivPair]
  | succ i ih =>
    simp only [trigDerivPair]
    rw [ih (k * b) (-(k * a))]
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
    ring

theorem hasDerivAt_trigPair (k a b x : ℝ) :
    HasDerivAt (fun t => a * cos (k * t) + b * sin (k * t))
      ((k * b) * cos (k * x) + (-(k * a)) * sin (k * x)) x := by
  have hk : HasDerivAt (fun t => k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
  have hc : HasDerivAt (fun t => a * cos (k * t)) (a * (-sin (k * x) * k)) x :=
    ((Real.hasDerivAt_cos (k * x)).comp x hk).const_mul a
  have hs : HasDerivAt (fun t => b * sin (k * t)) (b * (cos (k * x) * k)) x :=
    ((Real.hasDerivAt_sin (k * x)).comp x hk).const_mul b
  have hadd := hc.add hs
  convert hadd using 1; ring

/-- Master integration-by-parts theorem for a finite trigonometric sum
`g(x, y) = ∑ n ∈ Ap, (a n y * cos(nx/N) + b n y * sin(nx/N))` with smooth vertical profiles
`a n, b n` on `symE lo hi` (given via `iteratedDeriv` on `symE lo hi`):
`|∫ g * dxyRaw i j ψ dμ| ≤ √(π N ∑ n ∈ Ap, (n/N)^{2i} ∫_{symE} ((a_n^{(j)})² + (b_n^{(j)})²)) * √(∫ ψ² dμ)`. -/
theorem abs_integral_trigSum_dxy_le {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (Ap : Finset ℕ) (hAp : ∀ n ∈ Ap, 1 ≤ n)
    (a b : ℕ → ℝ → ℝ) (i j : ℕ)
    (ha_cd : ∀ n ∈ Ap, ContDiff ℝ (j : ℕ) (a n))
    (hb_cd : ∀ n ∈ Ap, ContDiff ℝ (j : ℕ) (b n))
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ)
    (hψ_L2 : (∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) ≤ 1) :
    |∫ q, (∑ n ∈ Ap, (a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N))) *
        dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤
      √(π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
        ∫ y in symE lo hi, (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2piN : 0 ≤ 2 * π * (N : ℝ) := by positivity
  -- Helper: IBP identity for a single pair of `C^j` functions `(A, B)` and arbitrary `(i, j)`
  have hibp_mode : ∀ (n : ℕ), ∀ (j' : ℕ) (A B : ℝ → ℝ),
      ContDiff ℝ (j' : ℕ) A → ContDiff ℝ (j' : ℕ) B →
      ∀ (i' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest N lo hi φ →
      (∫ q, (A q.2 * cos (n * q.1 / N) + B q.2 * sin (n * q.1 / N)) *
          dxyRaw i' j' φ q ∂(cylMeas N lo hi)) =
        (-1 : ℝ) ^ (i' + j') *
          ∫ q, ((trigDerivPair ((n : ℝ) / N) i' (iteratedDeriv j' A q.2, iteratedDeriv j' B q.2)).1 *
              cos (n * q.1 / N) +
            (trigDerivPair ((n : ℝ) / N) i' (iteratedDeriv j' A q.2, iteratedDeriv j' B q.2)).2 *
              sin (n * q.1 / N)) * φ q ∂(cylMeas N lo hi) := by
    intro n j'
    induction j' with
    | zero =>
      intro A B hA hB i'
      induction i' generalizing A B with
      | zero =>
        intro φ _
        simp [dxyRaw_zero_zero, trigDerivPair]
      | succ i' ih =>
        intro φ hφ
        simp_rw [dxyRaw_succ_x i' hφ.1]
        have hstep := ih A B hA hB (fun p => deriv (fun x => φ (x, p.2)) p.1)
          (isCylTest_deriv_x hφ)
        rw [hstep]
        -- Integrate by parts once in `x` on `[0, 2πN]`
        set P1 : ℝ → ℝ := fun y => (trigDerivPair ((n : ℝ) / N) i' (A y, B y)).1
        set P2 : ℝ → ℝ := fun y => (trigDerivPair ((n : ℝ) / N) i' (A y, B y)).2
        have hcont_c : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
            ∀ (χ : ℝ × ℝ → ℝ), Continuous χ →
            Integrable (fun q : ℝ × ℝ => (u q.2 * cos (n * q.1 / N) + v q.2 * sin (n * q.1 / N)) * χ q)
              (cylMeas N lo hi) := by
          intro u v hu hv χ hχ
          have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
            isCompact_Icc.prod isCompact_Icc
          have hc : Continuous (fun q : ℝ × ℝ =>
              (u q.2 * cos (n * q.1 / N) + v q.2 * sin (n * q.1 / N)) * χ q) := by fun_prop
          obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
          have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
          refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
          rw [cylMeas_eq_restrict_open hlo]
          filter_upwards [ae_restrict_mem (isOpen_cylOpen N lo hi).measurableSet] with q hq
          refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
          rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
        have hP_cont : Continuous P1 ∧ Continuous P2 := by
          have hpair : ∀ k i (f g : ℝ → ℝ), Continuous f → Continuous g →
              Continuous (fun y => (trigDerivPair k i (f y, g y)).1) ∧
              Continuous (fun y => (trigDerivPair k i (f y, g y)).2) := by
            intro k ii
            induction ii with
            | zero => intro f g hf hg; exact ⟨hf, hg⟩
            | succ ii ih' =>
              intro f g hf hg
              exact ih' (fun y => k * g y) (fun y => -(k * f y)) (by fun_prop) (by fun_prop)
          exact hpair ((n : ℝ) / N) i' A B hA.continuous hB.continuous
        have hφx_cont : Continuous (fun p : ℝ × ℝ => deriv (fun x => φ (x, p.2)) p.1) :=
          (isCylTest_deriv_x hφ).1.continuous
        have hint1 := hcont_c P1 P2 hP_cont.1 hP_cont.2 _ hφx_cont
        have hint2 := hcont_c (fun y => ((n : ℝ) / N) * P2 y) (fun y => -(((n : ℝ) / N) * P1 y))
          (continuous_const.mul hP_cont.2) (continuous_const.mul hP_cont.1).neg φ hφ.1.continuous
        have hshift_pair : ∀ y,
            trigDerivPair ((n : ℝ) / N) (i' + 1) (A y, B y) =
              (((n : ℝ) / N) * P2 y, -(((n : ℝ) / N) * P1 y)) := by
          have hstep_comm : ∀ (k : ℝ) (ii : ℕ) (p : ℝ × ℝ),
              trigDerivPair k (ii + 1) p = (k * (trigDerivPair k ii p).2, -(k * (trigDerivPair k ii p).1)) := by
            intro k ii
            induction ii with
            | zero => intro p; rfl
            | succ ii ih' => intro p; exact ih' (k * p.2, -(k * p.1))
          intro y; exact hstep_comm ((n : ℝ) / N) i' (A y, B y)
        simp only [iteratedDeriv_zero] at hstep ⊢
        simp_rw [hshift_pair]
        rw [cylMeas, integral_prod_symm _ hint1, integral_prod_symm _ hint2]
        have hinner : ∀ y ∈ symE lo hi,
            (∫ x in Ioc 0 (2 * π * N),
              (P1 y * cos (n * x / N) + P2 y * sin (n * x / N)) * deriv (fun t => φ (t, y)) x) =
            -(∫ x in Ioc 0 (2 * π * N),
              ((((n : ℝ) / N) * P2 y) * cos (n * x / N) + (-(((n : ℝ) / N) * P1 y)) * sin (n * x / N)) *
                φ (x, y)) := by
          intro y _
          rw [← intervalIntegral.integral_of_le h2piN, ← intervalIntegral.integral_of_le h2piN]
          have hper_trig : P1 y * cos (n * (2 * π * N) / N) + P2 y * sin (n * (2 * π * N) / N) =
              P1 y * cos (n * 0 / N) + P2 y * sin (n * 0 / N) := by
            have harg : (n : ℝ) * (2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * (2 * π) := by field_simp
            rw [harg, mul_zero, zero_div, cos_zero, sin_zero]
            have hc : cos ((n : ℝ) * (2 * π)) = 1 := by
              simpa [mul_comm] using Real.cos_int_mul_two_pi n
            have hs : sin ((n : ℝ) * (2 * π)) = 0 := by
              have : (n : ℝ) * (2 * π) = ((2 * (n : ℤ) : ℤ) : ℝ) * π := by push_cast; ring
              rw [this, Real.sin_int_mul_pi]
            rw [hc, hs]
          have hφ_y : ContDiff ℝ ∞ (fun t : ℝ => φ (t, y)) :=
            hφ.1.comp (contDiff_id.prodMk contDiff_const)
          have harg_eq : ∀ t : ℝ, (n : ℝ) * t / (N : ℝ) = ((n : ℝ) / (N : ℝ)) * t := fun t => by ring
          simp_rw [harg_eq]
          exact ibp_per_one
            (fun x => hasDerivAt_trigPair ((n : ℝ) / N) (P1 y) (P2 y) x)
            (by fun_prop)
            (by simpa [harg_eq] using hper_trig)
            hφ_y
            (by simpa using hφ.2.1 (0, y))
        rw [setIntegral_congr_fun (by rw [symE_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc) hinner,
          integral_neg]
        dsimp only
        rw [Nat.add_zero, Nat.add_zero, pow_succ]
        ring
    | succ j' ih =>
      intro A B hA hB i' φ hφ
      simp_rw [dxyRaw_succ_y i' j' hφ.1]
      have hA_le : ContDiff ℝ (j' : ℕ) A := hA.of_le (by norm_cast; omega)
      have hB_le : ContDiff ℝ (j' : ℕ) B := hB.of_le (by norm_cast; omega)
      have hstep := ih A B hA_le hB_le i' (fun p => deriv (fun y => φ (p.1, y)) p.2)
        (isCylTest_deriv_y hφ)
      rw [hstep]
      -- Now integrate by parts once in `y` on `symE lo hi`!
      have hiter_c1 : ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f →
          ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) := by
        intro k
        induction k with
        | zero => intro f hf; simpa [iteratedDeriv_zero] using hf
        | succ k ihk =>
          intro f hf
          rw [iteratedDeriv_succ']
          have hfd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv f) :=
            (contDiff_succ_iff_deriv.mp hf).2.2
          exact ihk (deriv f) hfd
      set A_j := iteratedDeriv j' A
      set B_j := iteratedDeriv j' B
      have hAj_c1 : ContDiff ℝ (1 : ℕ) A_j := hiter_c1 j' A hA
      have hBj_c1 : ContDiff ℝ (1 : ℕ) B_j := hiter_c1 j' B hB
      have hAj_deriv : ∀ y, HasDerivAt A_j (iteratedDeriv (j' + 1) A y) y := fun y => by
        rw [iteratedDeriv_succ]
        exact (hAj_c1.differentiable (by simp) y).hasDerivAt
      have hBj_deriv : ∀ y, HasDerivAt B_j (iteratedDeriv (j' + 1) B y) y := fun y => by
        rw [iteratedDeriv_succ]
        exact (hBj_c1.differentiable (by simp) y).hasDerivAt
      have htrig_deriv : ∀ (k : ℝ) (ii : ℕ) (f f' g g' : ℝ → ℝ) (y : ℝ),
          HasDerivAt f (f' y) y → HasDerivAt g (g' y) y →
          HasDerivAt (fun t => (trigDerivPair k ii (f t, g t)).1)
            (trigDerivPair k ii (f' y, g' y)).1 y ∧
          HasDerivAt (fun t => (trigDerivPair k ii (f t, g t)).2)
            (trigDerivPair k ii (f' y, g' y)).2 y := by
        intro k ii
        induction ii with
        | zero => intro f f' g g' y hf hg; exact ⟨hf, hg⟩
        | succ ii ih' =>
          intro f f' g g' y hf hg
          exact ih' (fun t => k * g t) (fun t => k * g' t)
            (fun t => -(k * f t)) (fun t => -(k * f' t)) y
            (hg.const_mul k) ((hf.const_mul k).neg)
      have htrig_cont : ∀ (k : ℝ) (ii : ℕ) (f g : ℝ → ℝ), Continuous f → Continuous g →
          Continuous (fun y => (trigDerivPair k ii (f y, g y)).1) ∧
          Continuous (fun y => (trigDerivPair k ii (f y, g y)).2) := by
        intro k ii
        induction ii with
        | zero => intro f g hf hg; exact ⟨hf, hg⟩
        | succ ii ih' =>
          intro f g hf hg
          exact ih' (fun y => k * g y) (fun y => -(k * f y)) (by fun_prop) (by fun_prop)
      have hcont_c : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
          ∀ (χ : ℝ × ℝ → ℝ), Continuous χ →
          Integrable (fun q : ℝ × ℝ => (u q.2 * cos (n * q.1 / N) + v q.2 * sin (n * q.1 / N)) * χ q)
            (cylMeas N lo hi) := by
        intro u v hu hv χ hχ
        have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
          isCompact_Icc.prod isCompact_Icc
        have hc : Continuous (fun q : ℝ × ℝ =>
            (u q.2 * cos (n * q.1 / N) + v q.2 * sin (n * q.1 / N)) * χ q) := by fun_prop
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
        have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
        refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
        rw [cylMeas_eq_restrict_open hlo]
        filter_upwards [ae_restrict_mem (isOpen_cylOpen N lo hi).measurableSet] with q hq
        refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
        rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
      have hP0_cont := htrig_cont ((n : ℝ) / N) i' A_j B_j hAj_c1.continuous hBj_c1.continuous
      have hP1_cont := htrig_cont ((n : ℝ) / N) i' (iteratedDeriv (j' + 1) A) (iteratedDeriv (j' + 1) B)
        (hA.continuous_iteratedDeriv (j' + 1) (by simp))
        (hB.continuous_iteratedDeriv (j' + 1) (by simp))
      have hint1 := hcont_c _ _ hP0_cont.1 hP0_cont.2 _ (isCylTest_deriv_y hφ).1.continuous
      have hint2 := hcont_c _ _ hP1_cont.1 hP1_cont.2 φ hφ.1.continuous
      rw [cylMeas, integral_prod _ hint1, integral_prod _ hint2]
      have hinner : ∀ x ∈ Ioc (0 : ℝ) (2 * π * N),
          (∫ y in symE lo hi,
            ((trigDerivPair ((n : ℝ) / N) i' (A_j y, B_j y)).1 * cos (n * x / N) +
              (trigDerivPair ((n : ℝ) / N) i' (A_j y, B_j y)).2 * sin (n * x / N)) *
              deriv (fun t => φ (x, t)) y) =
          -(∫ y in symE lo hi,
            ((trigDerivPair ((n : ℝ) / N) i' (iteratedDeriv (j' + 1) A y, iteratedDeriv (j' + 1) B y)).1 *
                cos (n * x / N) +
              (trigDerivPair ((n : ℝ) / N) i' (iteratedDeriv (j' + 1) A y, iteratedDeriv (j' + 1) B y)).2 *
                sin (n * x / N)) * φ (x, y)) := by
        intro x _
        obtain ⟨δ, hδ, h0⟩ := hφ.2.2
        refine ibp_symE_one hlo hlt
          (fun y _ => ?_)
          ((hP1_cont.1.mul continuous_const).add (hP1_cont.2.mul continuous_const)).continuousOn
          (hφ.1.comp (contDiff_const.prodMk contDiff_id))
          ⟨δ, hδ, fun y hy => h0 (x, y) hy⟩
        have hd := htrig_deriv ((n : ℝ) / N) i' A_j (iteratedDeriv (j' + 1) A)
          B_j (iteratedDeriv (j' + 1) B) y (hAj_deriv y) (hBj_deriv y)
        exact (hd.1.mul_const _).add (hd.2.mul_const _)
      rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_neg]
      rw [show i' + (j' + 1) = (i' + j') + 1 by omega, pow_succ]
      ring
  -- Sum `hibp_mode` over `n ∈ Ap`
  have hcont_cyl : ∀ (g : ℝ × ℝ → ℝ), Continuous g → Integrable g (cylMeas N lo hi) := by
    intro g hg
    have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
    have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
    refine (integrable_const M).mono' hg.aestronglyMeasurable ?_
    rw [cylMeas_eq_restrict_open hlo]
    filter_upwards [ae_restrict_mem (isOpen_cylOpen N lo hi).measurableSet] with q hq
    refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
    rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
  have hdxy_cont : Continuous (dxyRaw i j ψ) := by
    unfold dxyRaw
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
      (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))).continuous.comp
      (hψ.1.continuous_iteratedFDeriv (by simp))
  have htrig_cont : ∀ (k : ℝ) (ii : ℕ) (f g : ℝ → ℝ), Continuous f → Continuous g →
      Continuous (fun y => (trigDerivPair k ii (f y, g y)).1) ∧
      Continuous (fun y => (trigDerivPair k ii (f y, g y)).2) := by
    intro k ii
    induction ii with
    | zero => intro f g hf hg; exact ⟨hf, hg⟩
    | succ ii ih' =>
      intro f g hf hg
      exact ih' (fun y => k * g y) (fun y => -(k * f y)) (by fun_prop) (by fun_prop)
  let P1 : ℕ → ℝ → ℝ := fun n y =>
    (trigDerivPair ((n : ℝ) / N) i (iteratedDeriv j (a n) y, iteratedDeriv j (b n) y)).1
  let P2 : ℕ → ℝ → ℝ := fun n y =>
    (trigDerivPair ((n : ℝ) / N) i (iteratedDeriv j (a n) y, iteratedDeriv j (b n) y)).2
  have hP_cont : ∀ n ∈ Ap, Continuous (P1 n) ∧ Continuous (P2 n) := fun n hn =>
    htrig_cont ((n : ℝ) / N) i (iteratedDeriv j (a n)) (iteratedDeriv j (b n))
      ((ha_cd n hn).continuous_iteratedDeriv j (by simp))
      ((hb_cd n hn).continuous_iteratedDeriv j (by simp))
  have hint_fsum : ∀ {α : Type} [MeasurableSpace α] {ν : Measure α} (s : Finset ℕ) (F : ℕ → α → ℝ),
      (∀ n ∈ s, Integrable (F n) ν) →
      (∫ q, ∑ n ∈ s, F n q ∂ν) = ∑ n ∈ s, ∫ q, F n q ∂ν := by
    intro α _ ν s F hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hs_int : Integrable (fun q => ∑ n ∈ s, F n q) ν := by
        have : ∀ (t : Finset ℕ), (∀ n ∈ t, Integrable (F n) ν) →
            Integrable (fun q => ∑ n ∈ t, F n q) ν := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | @insert r t hr iht =>
            simp_rw [Finset.sum_insert hr]
            exact (ht r (Finset.mem_insert_self r t)).add
              (iht fun m hm => ht m (Finset.mem_insert_of_mem hm))
        exact this s fun m hm => hF m (Finset.mem_insert_of_mem hm)
      rw [integral_add (hF k (Finset.mem_insert_self k s)) hs_int,
        ih fun m hm => hF m (Finset.mem_insert_of_mem hm)]
  have hibp_sum :
      (∫ q, (∑ n ∈ Ap, (a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N))) *
          dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (i + j) *
        ∫ q, (∑ n ∈ Ap, (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N))) *
          ψ q ∂(cylMeas N lo hi) := by
    have hL : (fun q : ℝ × ℝ => (∑ n ∈ Ap, (a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N))) *
        dxyRaw i j ψ q) = fun q => ∑ n ∈ Ap, ((a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N)) *
        dxyRaw i j ψ q) := by ext q; rw [Finset.sum_mul]
    have hR : (fun q : ℝ × ℝ => (∑ n ∈ Ap, (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N))) *
        ψ q) = fun q => ∑ n ∈ Ap, ((P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N)) *
        ψ q) := by ext q; rw [Finset.sum_mul]
    have hL' := hint_fsum (ν := cylMeas N lo hi) Ap
      (fun n (q : ℝ × ℝ) => (a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N)) * dxyRaw i j ψ q)
      (fun n hn => hcont_cyl (fun q : ℝ × ℝ => (a n q.2 * cos (n * q.1 / N) + b n q.2 * sin (n * q.1 / N)) * dxyRaw i j ψ q)
        (by have ha' := (ha_cd n hn).continuous; have hb' := (hb_cd n hn).continuous; fun_prop))
    have hR' := hint_fsum (ν := cylMeas N lo hi) Ap
      (fun n (q : ℝ × ℝ) => (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N)) * ψ q)
      (fun n hn => hcont_cyl (fun q : ℝ × ℝ => (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N)) * ψ q)
        (by have h1 := (hP_cont n hn).1; have h2 := (hP_cont n hn).2
            have h3 := hψ.1.continuous; fun_prop))
    rw [hL, hL', hR, hR', Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hibp_mode n j (a n) (b n) (ha_cd n hn) (hb_cd n hn) i ψ hψ
  rw [hibp_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- Apply Cauchy-Schwarz in `L²(cylMeas N lo hi)`
  set G : ℝ × ℝ → ℝ := fun q => ∑ n ∈ Ap, (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N))
  have hG_cont : Continuous G := by
    have hsum_c : ∀ (t : Finset ℕ), (∀ n ∈ t, Continuous fun q : ℝ × ℝ =>
        P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N)) →
        Continuous (fun q : ℝ × ℝ => ∑ n ∈ t, (P1 n q.2 * cos (n * q.1 / N) + P2 n q.2 * sin (n * q.1 / N))) := by
      intro t ht
      classical
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert k t hk iht =>
        simp_rw [Finset.sum_insert hk]
        exact (ht k (Finset.mem_insert_self k t)).add
          (iht fun m hm => ht m (Finset.mem_insert_of_mem hm))
    exact hsum_c Ap fun n hn => by
      have h1 := (hP_cont n hn).1; have h2 := (hP_cont n hn).2; fun_prop
  have hG_L2 : MemLp G 2 (cylMeas N lo hi) := by
    have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hG_cont.continuousOn
    have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
    refine MemLp.of_bound hG_cont.aestronglyMeasurable M ?_
    rw [cylMeas_eq_restrict_open hlo]
    filter_upwards [ae_restrict_mem (isOpen_cylOpen N lo hi).measurableSet] with q hq
    refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
    rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
  have hψ_L2_mem : MemLp ψ 2 (cylMeas N lo hi) := by
    have hcomp : IsCompact (Icc 0 (2 * π * N) ×ˢ Icc (-hi) hi) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    have : IsFiniteMeasure (cylMeas N lo hi) := isFiniteMeasure_cylMeas hlo
    refine MemLp.of_bound hψ.1.continuous.aestronglyMeasurable M ?_
    rw [cylMeas_eq_restrict_open hlo]
    filter_upwards [ae_restrict_mem (isOpen_cylOpen N lo hi).measurableSet] with q hq
    refine hM q ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
    rcases hq.2 with h | h <;> constructor <;> linarith [h.1, h.2]
  have hcs : |∫ q, G q * ψ q ∂(cylMeas N lo hi)| ≤
      √(∫ q, G q ^ 2 ∂(cylMeas N lo hi)) * √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) := by
    let gL : Lp ℝ 2 (cylMeas N lo hi) := hG_L2.toLp G
    let pL : Lp ℝ 2 (cylMeas N lo hi) := hψ_L2_mem.toLp ψ
    have hinner : ∫ q, G q * ψ q ∂(cylMeas N lo hi) = ⟪gL, pL⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hG_L2, MemLp.coeFn_toLp hψ_L2_mem] with q hg hp
      rw [hg, hp]
      show G q * ψ q = ψ q * G q
      exact mul_comm _ _
    have hg_sq : ∫ q, G q ^ 2 ∂(cylMeas N lo hi) = ‖gL‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hG_L2] with q hg
      rw [hg, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hp_sq : ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) = ‖pL‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hψ_L2_mem] with q hp
      rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hinner, hg_sq, hp_sq, sqrt_sq (norm_nonneg gL), sqrt_sq (norm_nonneg pL)]
    exact abs_real_inner_le_norm gL pL
  -- Compute `∫ G² ∂(cylMeas N lo hi)` via `TrigOrtho.integral_sq_trigSum`
  have hG_sq : (∫ q, G q ^ 2 ∂(cylMeas N lo hi)) =
      π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
        ∫ y in symE lo hi, (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2) := by
    have hG2_int : Integrable (fun q => G q ^ 2) (cylMeas N lo hi) := hcont_cyl _ (hG_cont.pow 2)
    rw [cylMeas, integral_prod_symm _ hG2_int]
    have hinner : ∀ y ∈ symE lo hi,
        (∫ x in Ioc (0 : ℝ) (2 * π * N), G (x, y) ^ 2) =
        π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
          (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2) := by
      intro y _
      rw [← intervalIntegral.integral_of_le h2piN]
      have hortho := integral_sq_trigSum N hN Ap hAp (fun n => P1 n y) (fun n => P2 n y)
      rw [hortho]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      exact trigDerivPair_norm_sq ((n : ℝ) / N) i (iteratedDeriv j (a n) y) (iteratedDeriv j (b n) y)
    have hE_meas : MeasurableSet (symE lo hi) := by
      rw [symE_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc
    have hsum_y := hint_fsum (ν := volume.restrict (symE lo hi)) Ap
      (fun n (y : ℝ) => ((n : ℝ) / (N : ℝ)) ^ (2 * i) * (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2))
      (fun n hn => by
        have h1 := (ha_cd n hn).continuous_iteratedDeriv j (by simp)
        have h2 := (hb_cd n hn).continuous_iteratedDeriv j (by simp)
        have hc : Continuous (fun y => ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
            (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2)) := by fun_prop
        change IntegrableOn _ (symE lo hi)
        rw [symE_eq_union hlo]
        exact hc.continuousOn.integrableOn_Icc.union hc.continuousOn.integrableOn_Icc)
    rw [setIntegral_congr_fun hE_meas hinner, integral_const_mul, hsum_y]
    congr 1
    refine Finset.sum_congr rfl fun n _ => integral_const_mul _ _
  calc |∫ q, G q * ψ q ∂(cylMeas N lo hi)|
      ≤ √(∫ q, G q ^ 2 ∂(cylMeas N lo hi)) * √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) := hcs
    _ ≤ √(∫ q, G q ^ 2 ∂(cylMeas N lo hi)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
        calc √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) ≤ √1 := sqrt_le_sqrt hψ_L2
          _ = 1 := sqrt_one
    _ = √(π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
          ∫ y in symE lo hi, (iteratedDeriv j (a n) y ^ 2 + iteratedDeriv j (b n) y ^ 2)) := by
        rw [mul_one, hG_sq]

end SQG.PassageAux
