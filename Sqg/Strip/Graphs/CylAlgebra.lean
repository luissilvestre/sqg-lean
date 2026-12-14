/-
Period-uniform Sobolev algebra, Minkowski integral inequality, series convergence, and
composition multiplication bounds on the cylinder `ℝ / Pℤ × E` (`E = [-hi, -lo] ∪ [lo, hi]`),
with all constants independent of `P ≥ P₀ > 0`.

Provides:
1. `weakL2Cyl`, `hmSqCyl`, `HmCylJ`: exact characterization via weak derivatives (`HmCylJ_iff`),
   linearity (`HmCylJ_add`, `HmCylJ_sub`, `HmCylJ_const_mul`), `L¹` limit closure
   (`HmCylJ_of_tendsto_L1`), Minkowski integral inequality (`HmCylJ_integral_Icc`), and
   `L¹`-convergent series bound (`HmCylJ_tsum`).
2. 2D Leibniz rule `dxyAux_mul`, smooth multiplier bound `HmCylJ_mul_of_Cm` (`C^m × H^m_J → H^m_J`),
   and unified period-uniform Sobolev algebra `HmCyl_mul_general` (`H^k × H^m → H^k` for all
   `k ≤ m`, `4 ≤ m`, with NO continuity/periodicity assumptions on the factors).
3. Inductive composition multiplication bound `HmCyl_comp_mul` (`u ↦ Ψ(x, y + Z + h) * u` on
   `H^k` for `k ≤ m`, `5 ≤ m`, zero `√P` growth) and the four Taylor composition/difference
   estimates for `Φ(x, y + Z + f)` needed by `quadratic_bounds` and `quadratic_differences`.
-/
import Sqg.Strip.Graphs.CylSobolev
import Sqg.Strip.Graphs.StripExt

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators

noncomputable section

namespace SQG.CylAlgebra

open SQG.CylWeak SQG.CylSobolev SQG.TailDxT

/-! ### Section 1: `weakL2Cyl`, `HmCylJ`, weak-derivative characterization, limits & Minkowski -/

/-- Cylinder weak `L²` norm of `∂_x^i ∂_y^j f` (matches `SQG.weakL2` when `P = 2πN`). -/
def weakL2Cyl (P lo hi : ℝ) (i j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : ℝ × ℝ → ℝ // IsTestCyl P lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylμ P lo hi) ≤ 1},
    ENNReal.ofReal |∫ q, f q * dxyAux i j ψ.1 q ∂(cylμ P lo hi)|

/-- Sum of squares of weak `L²` norms up to order `m` with at most `J` vertical derivatives. -/
def hmSqCyl (P lo hi : ℝ) (m J : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2Cyl P lo hi i j f ^ 2

/-- `‖f‖_{H^m_J} ≤ A` on `ℝ / Pℤ × cylE lo hi` (matches `SQG.HmLeJ` when `P = 2πN`). -/
def HmCylJ (P lo hi : ℝ) (m J : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ) : Prop :=
  Integrable f (cylμ P lo hi) ∧ hmSqCyl P lo hi m J f ≤ ENNReal.ofReal (A ^ 2)

/-- Exact evaluation of `weakL2Cyl` when `f` has a weak `dxyAux i j` derivative `g ∈ L²(cylμ)`. -/
lemma weakL2Cyl_eq_of_weakDeriv {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {f g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (cylμ P lo hi))
    (hweak : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ q, f q * dxyAux i j ψ q ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ q, g q * ψ q ∂(cylμ P lo hi)) :
    weakL2Cyl P lo hi i j f = ENNReal.ofReal √(∫ q, g q ^ 2 ∂(cylμ P lo hi)) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hgnorm_sq : ‖hg.toLp g‖ ^ 2 = ∫ q, g q ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with q h1
    rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hgnorm : ‖hg.toLp g‖ = √(∫ q, g q ^ 2 ∂μ) := by
    rw [← hgnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hgnorm]
  apply le_antisymm
  · refine iSup_le fun ⟨ψ, hψ_test, hψ_le1⟩ => ?_
    rw [hweak ψ hψ_test, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hψ_mem : MemLp ψ 2 μ := hψ_test.memLp_two hP hlo hlt
    have hψ_norm : ‖hψ_mem.toLp ψ‖ ≤ 1 := by
      have hsq : ‖hψ_mem.toLp ψ‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        have heq : ∫ q, @inner ℝ _ _ (hψ_mem.toLp ψ q) (hψ_mem.toLp ψ q) ∂μ = ∫ q, ψ q ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_mem.coeFn_toLp] with q h1
          rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rwa [heq]
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsr
    have hinner : ∫ q, g q * ψ q ∂μ = @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp, hψ_mem.coeFn_toLp] with q h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : |∫ q, g q * ψ q ∂μ| ≤ ‖hg.toLp g‖ := by
      rw [hinner]
      calc |@inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ)|
          ≤ ‖hg.toLp g‖ * ‖hψ_mem.toLp ψ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖hg.toLp g‖ * 1 := mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
        _ = ‖hg.toLp g‖ := mul_one _
    exact ENNReal.ofReal_le_ofReal hcs
  · by_cases hg0 : ‖hg.toLp g‖ = 0
    · rw [hg0, ENNReal.ofReal_zero]; exact zero_le
    · have hg_pos : 0 < ‖hg.toLp g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      by_cases htop : weakL2Cyl P lo hi i j f = ⊤
      · rw [htop]; exact le_top
      · have hle_real : ‖hg.toLp g‖ ≤ (weakL2Cyl P lo hi i j f).toReal := by
          refine le_of_forall_pos_le_add fun τ hτ => ?_
          -- Approximate `g` by `ψ` with `‖g - ψ‖ < δ` where `δ = min (‖g‖ / 2) (τ / 2)`
          let δ : ℝ := min (‖hg.toLp g‖ / 2) (τ / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hg_pos) (half_pos hτ)
          obtain ⟨ψ, hψ_test, hψ_dist⟩ := dense_test_Lp hP hlo hlt (hg.toLp g) hδ_pos
          have hψ_mem : MemLp ψ 2 μ := hψ_test.memLp_two hP hlo hlt
          have hψ_pos : 0 < ‖hψ_mem.toLp ψ‖ := by
            have htri : ‖hg.toLp g‖ - ‖hg.toLp g - hψ_mem.toLp ψ‖ ≤ ‖hψ_mem.toLp ψ‖ := by
              have := norm_sub_norm_le (hg.toLp g) (hψ_mem.toLp ψ); linarith
            have : δ ≤ ‖hg.toLp g‖ / 2 := min_le_left _ _
            linarith
          let c : ℝ := ‖hψ_mem.toLp ψ‖⁻¹
          let ψ₁ : ℝ × ℝ → ℝ := fun q => c * ψ q
          have hψ₁_test : IsTestCyl P lo hi ψ₁ := by
            obtain ⟨hs, hper, δψ, hδψ, hz⟩ := hψ_test
            exact ⟨contDiff_const.mul hs, fun x y => by simp only [ψ₁, hper x y],
              δψ, hδψ, fun q hq => by simp only [ψ₁, hz q hq, mul_zero]⟩
          have hψ₁_le1 : ∫ q, ψ₁ q ^ 2 ∂μ ≤ 1 := by
            have heq : (fun q => ψ₁ q ^ 2) = fun q => c ^ 2 * ψ q ^ 2 := by ext q; dsimp only [ψ₁]; ring
            rw [heq, integral_const_mul]
            have hψ_sq : ∫ q, ψ q ^ 2 ∂μ = ‖hψ_mem.toLp ψ‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hψ_mem.coeFn_toLp] with q h1
              rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            rw [hψ_sq]; dsimp only [c]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hψ_pos.ne')]
          have hsup_le : ENNReal.ofReal |∫ q, f q * dxyAux i j ψ₁ q ∂μ| ≤ weakL2Cyl P lo hi i j f :=
            le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTestCyl P lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂μ ≤ 1} =>
              ENNReal.ofReal |∫ q, f q * dxyAux i j s.1 q ∂μ|) ⟨ψ₁, hψ₁_test, hψ₁_le1⟩
          have hval_le : |∫ q, f q * dxyAux i j ψ₁ q ∂μ| ≤ (weakL2Cyl P lo hi i j f).toReal := by
            have h1 := ENNReal.toReal_mono htop hsup_le
            rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
          have hval_eq : |∫ q, f q * dxyAux i j ψ₁ q ∂μ| = c * |@inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ)| := by
            rw [hweak ψ₁ hψ₁_test, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have heq : ∫ q, g q * ψ₁ q ∂μ = c * ∫ q, g q * ψ q ∂μ := by
              rw [← integral_const_mul]; congr 1; ext q; dsimp only [ψ₁]; ring
            have hinner : ∫ q, g q * ψ q ∂μ = @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) := by
              rw [MeasureTheory.L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hg.coeFn_toLp, hψ_mem.coeFn_toLp] with q h1 h2
              rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
            rw [heq, hinner, abs_mul, abs_of_pos (inv_pos.2 hψ_pos)]
          -- Lower bound `c * ⟨g, ψ⟩ = ‖ψ‖ + c * ⟨g - ψ, ψ⟩ ≥ ‖ψ‖ - ‖g - ψ‖ ≥ ‖g‖ - 2δ ≥ ‖g‖ - τ`!
          have hlower : ‖hg.toLp g‖ - τ ≤ c * |@inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ)| := by
            have hsplit : @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) =
                ‖hψ_mem.toLp ψ‖ ^ 2 + @inner ℝ _ _ (hg.toLp g - hψ_mem.toLp ψ) (hψ_mem.toLp ψ) := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
            have hcs_err : |@inner ℝ _ _ (hg.toLp g - hψ_mem.toLp ψ) (hψ_mem.toLp ψ)| ≤
                δ * ‖hψ_mem.toLp ψ‖ :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hψ_dist (norm_nonneg _))
            have h1 : ‖hψ_mem.toLp ψ‖ ^ 2 - δ * ‖hψ_mem.toLp ψ‖ ≤ @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) := by
              linarith [(abs_le.1 hcs_err).1]
            have h2 : ‖hψ_mem.toLp ψ‖ - δ ≤ c * @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) := by
              have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hψ_pos.le)
              have hlhs : c * (‖hψ_mem.toLp ψ‖ ^ 2 - δ * ‖hψ_mem.toLp ψ‖) = ‖hψ_mem.toLp ψ‖ - δ := by
                dsimp only [c]; field_simp [hψ_pos.ne']
              linarith
            have h3 : ‖hg.toLp g‖ - δ ≤ ‖hψ_mem.toLp ψ‖ := by
              have := norm_sub_norm_le (hg.toLp g) (hψ_mem.toLp ψ); linarith
            have h4 : c * @inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ) ≤ c * |@inner ℝ _ _ (hg.toLp g) (hψ_mem.toLp ψ)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hψ_pos.le)
            have h5 : 2 * δ ≤ τ := by linarith [min_le_right (‖hg.toLp g‖ / 2) (τ / 2)]
            linarith
          linarith
        calc ENNReal.ofReal ‖hg.toLp g‖
            ≤ ENNReal.ofReal (weakL2Cyl P lo hi i j f).toReal := ENNReal.ofReal_le_ofReal hle_real
          _ = weakL2Cyl P lo hi i j f := ENNReal.ofReal_toReal htop

/-- Exact characterization of `HmCylJ` in terms of `L²` weak derivatives (for `0 ≤ A`). -/
theorem HmCylJ_iff_exists_weakDeriv {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) :
    HmCylJ P lo hi m J f A ↔
      Integrable f (cylμ P lo hi) ∧
      ∃ g : ℕ → ℕ → ℝ × ℝ → ℝ,
        (∀ i ≤ m, ∀ j ≤ min J (m - i), MemLp (g i j) 2 (cylμ P lo hi)) ∧
        (∀ i ≤ m, ∀ j ≤ min J (m - i), ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ q, f q * dxyAux i j ψ q ∂(cylμ P lo hi) =
            (-1 : ℝ) ^ (i + j) * ∫ q, g i j q * ψ q ∂(cylμ P lo hi)) ∧
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ∫ q, g i j q ^ 2 ∂(cylμ P lo hi) ≤ A ^ 2 := by
  let μ := cylμ P lo hi
  constructor
  · rintro ⟨hf_int, hhm⟩
    refine ⟨hf_int, ?_⟩
    have hex : ∀ i j : ℕ, ∃ g : ℝ × ℝ → ℝ,
        i ≤ m → j ≤ min J (m - i) →
        MemLp g 2 μ ∧
        (∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ q, f q * dxyAux i j ψ q ∂μ = (-1 : ℝ) ^ (i + j) * ∫ q, g q * ψ q ∂μ) ∧
        ENNReal.ofReal (∫ q, g q ^ 2 ∂μ) = weakL2Cyl P lo hi i j f ^ 2 := by
      intro i j
      by_cases hij : i ≤ m ∧ j ≤ min J (m - i)
      · have hle_sq : weakL2Cyl P lo hi i j f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
          have hi_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hij.1)
          have hj_mem : j ∈ Finset.range (min J (m - i) + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hij.2)
          have h1 : weakL2Cyl P lo hi i j f ^ 2 ≤
              ∑ j' ∈ Finset.range (min J (m - i) + 1), weakL2Cyl P lo hi i j' f ^ 2 :=
            Finset.single_le_sum (f := fun j' => weakL2Cyl P lo hi i j' f ^ 2) (fun _ _ => zero_le) hj_mem
          have h2 : ∑ j' ∈ Finset.range (min J (m - i) + 1), weakL2Cyl P lo hi i j' f ^ 2 ≤ hmSqCyl P lo hi m J f :=
            Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1), weakL2Cyl P lo hi i' j' f ^ 2)
              (fun _ _ => zero_le) hi_mem
          exact (h1.trans h2).trans hhm
        have hfin : weakL2Cyl P lo hi i j f ≠ ⊤ := by
          intro htop
          rw [htop, ENNReal.top_pow (by norm_num : 2 ≠ 0)] at hle_sq
          exact (lt_of_le_of_lt hle_sq ENNReal.ofReal_lt_top).false
        have hbound : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ → ∫ q, ψ q ^ 2 ∂μ ≤ 1 →
            |∫ q, f q * dxyAux i j ψ q ∂μ| ≤ A := by
          intro ψ hψ hψ1
          have h1 : ENNReal.ofReal |∫ q, f q * dxyAux i j ψ q ∂μ| ≤ weakL2Cyl P lo hi i j f :=
            le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTestCyl P lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂μ ≤ 1} =>
              ENNReal.ofReal |∫ q, f q * dxyAux i j s.1 q ∂μ|) ⟨ψ, hψ, hψ1⟩
          have h2 : (ENNReal.ofReal |∫ q, f q * dxyAux i j ψ q ∂μ|) ^ 2 ≤ ENNReal.ofReal (A ^ 2) :=
            (pow_le_pow_left₀ zero_le h1 2).trans hle_sq
          rw [← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)] at h2
          have hsr := Real.sqrt_le_sqrt h2
          rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hA] at hsr
        obtain ⟨g, _, _, hg_mem, _, hg_weak⟩ := weakDeriv_exists hP hlo hlt hA hf_int hbound
        refine ⟨g, fun _ _ => ⟨hg_mem, hg_weak, ?_⟩⟩
        rw [weakL2Cyl_eq_of_weakDeriv hP hlo hlt hg_mem hg_weak, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hij⟩
    choose g hg using hex
    refine ⟨g, fun i hi j hj => (hg i j hi hj).1, fun i hi j hj => (hg i j hi hj).2.1, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)]
    have hsum_eq : ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, g i j q ^ 2 ∂μ) = hmSqCyl P lo hi m J f := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (hg i j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).2.2
    rwa [hsum_eq]
  · rintro ⟨hf_int, g, hg_mem, hg_weak, hsum_le⟩
    refine ⟨hf_int, ?_⟩
    have hsum_eq : hmSqCyl P lo hi m J f =
        ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ∫ q, g i j q ^ 2 ∂μ) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [weakL2Cyl_eq_of_weakDeriv hP hlo hlt (hg_mem i hi' j hj') (hg_weak i hi' j hj'),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal hsum_le

/-- `HmCylJ` holds for any globally `C^m` `P`-periodic function whose `dxyAux i j` squares sum to `≤ A²`. -/
lemma HmCylJ_of_contDiff {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {f : ℝ × ℝ → ℝ} (hf_cd : ContDiff ℝ (m : ℕ) f)
    (hf_per : ∀ q : ℝ × ℝ, f (q.1 + P, q.2) = f q) {A : ℝ} (hA : 0 ≤ A)
    (hsum : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ∫ q, dxyAux i j f q ^ 2 ∂(cylμ P lo hi) ≤ A ^ 2) :
    HmCylJ P lo hi m J f A := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hmem_cont : ∀ h : ℝ × ℝ → ℝ, Continuous h → MemLp h 2 μ := fun h hc => by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable (max M 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM q hq').trans (le_max_left _ _)
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA]
  refine ⟨(hmem_cont f hf_cd.continuous).integrable one_le_two, fun i j => dxyAux i j f,
    fun i hi j hj => ?_, fun i hi j hj ψ hψ => ?_, hsum⟩
  · have hij : i + j ≤ m := by have := hj.trans (min_le_right _ _); omega
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j f) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        ((hf_cd.of_le (Nat.cast_le.2 hij)).continuous_iteratedFDeriv le_rfl)
    exact hmem_cont _ hcont
  · have hij : i + j ≤ m := by have := hj.trans (min_le_right _ _); omega
    exact ibp_dxyAux_cyl hP hlo hlt (hf_cd.of_le (Nat.cast_le.2 hij)) hf_per hψ

/-- Helper: finite-sum of `⨆` is bounded by `C` iff every choice of witnesses gives sum `≤ C`. -/
lemma hmSqCyl_le_iff {P lo hi : ℝ} (m J : ℕ) {f : ℝ × ℝ → ℝ} {C : ℝ≥0∞} :
    hmSqCyl P lo hi m J f ≤ C ↔
      ∀ ψ : ℕ → ℕ → {ψ : ℝ × ℝ → ℝ // IsTestCyl P lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylμ P lo hi) ≤ 1},
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ENNReal.ofReal |∫ q, f q * dxyAux i j (ψ i j).1 q ∂(cylμ P lo hi)| ^ 2 ≤ C := by
  let Test := {ψ : ℝ × ℝ → ℝ // IsTestCyl P lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylμ P lo hi) ≤ 1}
  have hsq_sup : ∀ i j : ℕ, weakL2Cyl P lo hi i j f ^ 2 =
      ⨆ ψ : Test, ENNReal.ofReal |∫ q, f q * dxyAux i j ψ.1 q ∂(cylμ P lo hi)| ^ 2 := by
    intro i j
    dsimp only [weakL2Cyl]
    apply le_antisymm
    · rw [sq, ENNReal.iSup_mul]
      refine iSup_le fun ψ₁ => ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun ψ₂ => ?_
      rcases le_total (ENNReal.ofReal |∫ q, f q * dxyAux i j ψ₁.1 q ∂(cylμ P lo hi)|)
          (ENNReal.ofReal |∫ q, f q * dxyAux i j ψ₂.1 q ∂(cylμ P lo hi)|) with h | h
      · calc _ ≤ ENNReal.ofReal |∫ q, f q * dxyAux i j ψ₂.1 q ∂(cylμ P lo hi)| ^ 2 := by rw [sq]; gcongr
          _ ≤ _ := le_iSup (fun ψ : Test => ENNReal.ofReal |∫ q, f q * dxyAux i j ψ.1 q ∂(cylμ P lo hi)| ^ 2) ψ₂
      · calc _ ≤ ENNReal.ofReal |∫ q, f q * dxyAux i j ψ₁.1 q ∂(cylμ P lo hi)| ^ 2 := by rw [sq]; gcongr
          _ ≤ _ := le_iSup (fun ψ : Test => ENNReal.ofReal |∫ q, f q * dxyAux i j ψ.1 q ∂(cylμ P lo hi)| ^ 2) ψ₁
    · refine iSup_le fun ψ => ?_
      exact pow_le_pow_left₀ zero_le (le_iSup (fun ψ : Test => ENNReal.ofReal |∫ q, f q * dxyAux i j ψ.1 q ∂(cylμ P lo hi)|) ψ) 2
  have h0_mem : (⟨fun _ => 0, ⟨contDiff_const, fun _ _ => rfl, 1, zero_lt_one, fun _ _ => rfl⟩,
      by simp⟩ : Test) ∈ (univ : Set Test) := trivial
  have hne : Nonempty Test := ⟨⟨fun _ => 0, ⟨contDiff_const, fun _ _ => rfl, 1, zero_lt_one, fun _ _ => rfl⟩, by simp⟩⟩
  constructor
  · intro h ψ
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h
    rw [hsq_sup i j]
    exact le_iSup (fun s : Test => ENNReal.ofReal |∫ q, f q * dxyAux i j s.1 q ∂(cylμ P lo hi)| ^ 2) (ψ i j)
  · intro h
    -- General helper: `D + ∑ x ∈ s, ⨆ t : Test, g x t ≤ C` if `∀ φ : α → Test, D + ∑ x ∈ s, g x (φ x) ≤ C`
    have hsum_iSup : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → Test → ℝ≥0∞) (D : ℝ≥0∞),
        (∀ φ : α → Test, D + ∑ x ∈ s, g x (φ x) ≤ C) → D + (∑ x ∈ s, ⨆ t : Test, g x t) ≤ C := by
      intro α _ s g
      induction s using Finset.induction_on with
      | empty => intro D hD; simpa using hD (fun _ => Classical.arbitrary Test)
      | insert a s ha ih =>
        intro D hD
        rw [Finset.sum_insert ha, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
        refine iSup_le fun ta => ?_
        refine ih (D + g a ta) fun φ => ?_
        let φ' : α → Test := fun x => if x = a then ta else φ x
        have h1 := hD φ'
        rw [Finset.sum_insert ha] at h1
        have hcongr : ∑ x ∈ s, g x (φ' x) = ∑ x ∈ s, g x (φ x) :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x ≠ a := fun h => ha (h ▸ hx)
            simp [φ', hne]
        simpa [φ', hcongr, add_assoc] using h1
    -- Flatten `(i, j)` to a single finite set `idx` and apply `hsum_iSup`!
    let idx := (Finset.range (m + 1)).sigma fun i => Finset.range (min J (m - i) + 1)
    have hflat_lhs : hmSqCyl P lo hi m J f =
        ∑ p ∈ idx, ⨆ t : Test, ENNReal.ofReal |∫ q, f q * dxyAux p.1 p.2 t.1 q ∂(cylμ P lo hi)| ^ 2 := by
      dsimp only [hmSqCyl, idx]
      rw [Finset.sum_sigma']
      exact Finset.sum_congr rfl fun p _ => hsq_sup p.1 p.2
    rw [hflat_lhs]
    have h0 := hsum_iSup idx (fun p t => ENNReal.ofReal |∫ q, f q * dxyAux p.1 p.2 t.1 q ∂(cylμ P lo hi)| ^ 2) 0
      (fun φ => by
        rw [zero_add]
        have h1 := h (fun i j => φ ⟨i, j⟩)
        dsimp only [idx]
        rwa [Finset.sum_sigma'] at h1)
    rwa [zero_add] at h0

/-- **General `L¹` limit closure for `HmCylJ`:** if `f_n → f` in `L¹(cylμ)` and `HmCylJ f_n A` for all `n`,
then `HmCylJ f A`. -/
lemma HmCylJ_of_tendsto_L1 {P lo hi : ℝ} (_hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf_int : Integrable f (cylμ P lo hi))
    (htend : Tendsto (fun n => ∫ q, |fn n q - f q| ∂(cylμ P lo hi)) atTop (𝓝 0))
    (hfn_hm : ∀ n, HmCylJ P lo hi m J (fn n) A) :
    HmCylJ P lo hi m J f A := by
  let μ := cylμ P lo hi
  refine ⟨hf_int, (hmSqCyl_le_iff m J).2 fun ψ => ?_⟩
  -- For each fixed `(i, j)`, `∫ fn n * dxyAux i j (ψ i j) → ∫ f * dxyAux i j (ψ i j)`
  have hterm_tend : ∀ i j : ℕ,
      Tendsto (fun n => |∫ q, fn n q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) atTop
        (𝓝 (|∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2)) := by
    intro i j
    have hψ_test := (ψ i j).2.1
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (ψ i j).1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_test.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_bd : ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux i j (ψ i j).1 q| ≤ M := by
      intro q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      exact (by simpa [Real.norm_eq_abs] using hM₀ q hq' : |dxyAux i j (ψ i j).1 q| ≤ M₀).trans (le_max_left _ _)
    have hae_cyl : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have hdiff_tend : Tendsto (fun n => ∫ q, fn n q * dxyAux i j (ψ i j).1 q ∂μ) atTop
        (𝓝 (∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ)) := by
      rw [Metric.tendsto_atTop]
      intro τ hτ
      have h0 : Tendsto (fun n => M * ∫ q, |fn n q - f q| ∂μ) atTop (𝓝 0) := by
        simpa using htend.const_mul M
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hi1 : Integrable (fun q => fn n q * dxyAux i j (ψ i j).1 q) μ := by
        refine ((hfn_hm n).1.abs.const_mul M).mono'
          ((hfn_hm n).1.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
        filter_upwards [hae_cyl] with q hq
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bd q hq) (abs_nonneg _)
      have hi2 : Integrable (fun q => f q * dxyAux i j (ψ i j).1 q) μ := by
        refine (hf_int.abs.const_mul M).mono'
          (hf_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
        filter_upwards [hae_cyl] with q hq
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bd q hq) (abs_nonneg _)
      rw [← integral_sub hi1 hi2]
      have hsub_int : Integrable (fun q => (fn n q - f q) * dxyAux i j (ψ i j).1 q) μ :=
        (hi1.sub hi2).congr (Eventually.of_forall fun q => by dsimp only [Pi.sub_apply]; ring)
      have heq : ∫ q, (fn n q * dxyAux i j (ψ i j).1 q - f q * dxyAux i j (ψ i j).1 q) ∂μ =
          ∫ q, (fn n q - f q) * dxyAux i j (ψ i j).1 q ∂μ := by congr 1; ext q; ring
      rw [heq]
      have hle : |∫ q, (fn n q - f q) * dxyAux i j (ψ i j).1 q ∂μ| ≤ M * ∫ q, |fn n q - f q| ∂μ := by
        rw [← integral_const_mul, ← Real.norm_eq_abs]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono_ae hsub_int.norm (((hfn_hm n).1.sub hf_int).abs.const_mul M) ?_)
        filter_upwards [hae_cyl] with q hq
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bd q hq) (abs_nonneg _)
      have hlt' := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_nn (integral_nonneg fun _ => abs_nonneg _))] at hlt'
      exact hle.trans_lt hlt'
    exact (hdiff_tend.abs).pow 2
  -- Sum over `(i, j)` in `ℝ` and take `n → ∞`!
  have hsum_real_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤ A ^ 2 := by
    have hsum_tend : Tendsto (fun n => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, fn n q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) atTop
        (𝓝 (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2)) := by
      have hfs : ∀ {ι : Type} {s : Finset ι} (u : ι → ℕ → ℝ) (a : ι → ℝ),
          (∀ x ∈ s, Tendsto (u x) atTop (𝓝 (a x))) →
          Tendsto (fun n => ∑ x ∈ s, u x n) atTop (𝓝 (∑ x ∈ s, a x)) := by
        intro ι s u a hu; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          simp_rw [Finset.sum_insert hx]
          exact (hu x (Finset.mem_insert_self x s)).add (ih fun y hy => hu y (Finset.mem_insert_of_mem hy))
      exact hfs (fun i n => ∑ j ∈ Finset.range (min J (m - i) + 1), |∫ q, fn n q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2)
        (fun i => ∑ j ∈ Finset.range (min J (m - i) + 1), |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2)
        fun i _ => hfs (fun j n => |∫ q, fn n q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2)
          (fun j => |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) fun j _ => hterm_tend i j
    refine le_of_tendsto hsum_tend (Eventually.of_forall fun n => ?_)
    have hle_enn := (hmSqCyl_le_iff m J).1 (hfn_hm n).2 ψ
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)]
    convert hle_enn using 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (abs_nonneg _) 2]
  have hconv : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ENNReal.ofReal |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 =
      ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, f q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hsum_real_le

lemma HmCylJ_congr_ae {P lo hi : ℝ} {m J : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hfg : f =ᵐ[cylμ P lo hi] g) (hf : HmCylJ P lo hi m J f A) : HmCylJ P lo hi m J g A := by
  refine ⟨hf.1.congr hfg, ?_⟩
  have hwl : ∀ i j, weakL2Cyl P lo hi i j g = weakL2Cyl P lo hi i j f := fun i j => by
    dsimp only [weakL2Cyl]
    congr 1; funext ψ; congr 2
    exact integral_congr_ae (by filter_upwards [hfg] with q hq; rw [hq])
  have hsq : hmSqCyl P lo hi m J g = hmSqCyl P lo hi m J f := by
    dsimp only [hmSqCyl]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwl]
  rw [hsq]; exact hf.2

lemma HmCylJ_mono_A {P lo hi : ℝ} {m J : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hf : HmCylJ P lo hi m J f A) : HmCylJ P lo hi m J f B :=
  ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hA hAB 2))⟩

lemma HmCylJ_mono_mJ {P lo hi : ℝ} {m₁ m₂ J₁ J₂ : ℕ} (hm : m₁ ≤ m₂) (hJ : J₁ ≤ J₂)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hf : HmCylJ P lo hi m₂ J₂ f A) : HmCylJ P lo hi m₁ J₁ f A := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  dsimp only [hmSqCyl]
  calc ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (min J₁ (m₁ - i) + 1), weakL2Cyl P lo hi i j f ^ 2
      ≤ ∑ i ∈ Finset.range (m₁ + 1), ∑ j ∈ Finset.range (min J₂ (m₂ - i) + 1), weakL2Cyl P lo hi i j f ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset
          (Finset.range_mono (Nat.succ_le_succ (min_le_min hJ (Nat.sub_le_sub_right hm i))))
    _ ≤ ∑ i ∈ Finset.range (m₂ + 1), ∑ j ∈ Finset.range (min J₂ (m₂ - i) + 1), weakL2Cyl P lo hi i j f ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hm))

lemma HmCylJ_zero {P lo hi : ℝ} (m J : ℕ) {A : ℝ} : HmCylJ P lo hi m J (fun _ => 0) A := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  have hwl : ∀ i j, weakL2Cyl P lo hi i j (fun _ => 0) = 0 := fun i j => by
    dsimp only [weakL2Cyl]; simp
  have hsq : hmSqCyl P lo hi m J (fun _ => 0) = 0 := by
    dsimp only [hmSqCyl]; simp [hwl]
  rw [hsq]; exact zero_le

lemma HmCylJ_const_mul {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : HmCylJ P lo hi m J f A) :
    HmCylJ P lo hi m J (fun q => c * f q) (|c| * A) := by
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA] at hf
  obtain ⟨hf_int, g, hg_mem, hg_weak, hsum⟩ := hf
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J (by positivity)]
  refine ⟨hf_int.const_mul c, fun i j q => c * g i j q,
    fun i hi_l j hj_l => (hg_mem i hi_l j hj_l).const_mul c,
    fun i hi_l j hj_l ψ hψ => ?_, ?_⟩
  · have h1 : ∫ q, (c * f q) * dxyAux i j ψ q ∂(cylμ P lo hi) =
        c * ∫ q, f q * dxyAux i j ψ q ∂(cylμ P lo hi) := by
      rw [← integral_const_mul]; congr 1; ext q; ring
    have h2 : ∫ q, (c * g i j q) * ψ q ∂(cylμ P lo hi) =
        c * ∫ q, g i j q * ψ q ∂(cylμ P lo hi) := by
      rw [← integral_const_mul]; congr 1; ext q; ring
    rw [h1, h2, hg_weak i hi_l j hj_l ψ hψ]; ring
  · have heq : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, (c * g i j q) ^ 2 ∂(cylμ P lo hi) =
        c ^ 2 * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ∫ q, g i j q ^ 2 ∂(cylμ P lo hi) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]; congr 1; ext q; ring
    rw [heq, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg c)

lemma HmCylJ_neg {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : HmCylJ P lo hi m J f A) : HmCylJ P lo hi m J (fun q => -f q) A := by
  have h1 := HmCylJ_const_mul hP hlo hlt m J (-1) hA hf
  simpa using h1

/-- Triangle inequality in `H^m_J`: `‖f + g‖_{H^m_J} ≤ A + B`. -/
lemma HmCylJ_add {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {f₁ f₂ : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf₁ : HmCylJ P lo hi m J f₁ A) (hf₂ : HmCylJ P lo hi m J f₂ B) :
    HmCylJ P lo hi m J (fun q => f₁ q + f₂ q) (A + B) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA] at hf₁
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hB] at hf₂
  obtain ⟨hf₁_int, g₁, hg₁_mem, hg₁_weak, hsum₁⟩ := hf₁
  obtain ⟨hf₂_int, g₂, hg₂_mem, hg₂_weak, hsum₂⟩ := hf₂
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J (add_nonneg hA hB)]
  refine ⟨hf₁_int.add hf₂_int, fun i j q => g₁ i j q + g₂ i j q,
    fun i hi_l j hj_l => (hg₁_mem i hi_l j hj_l).add (hg₂_mem i hi_l j hj_l),
    fun i hi_l j hj_l ψ hψ => ?_, ?_⟩
  · have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
    have hdψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux i j ψ q| ≤ M := by
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      have hcont : Continuous (dxyAux i j ψ) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          (hψ.1.continuous_iteratedFDeriv (by simp))
      obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
      refine ⟨max M₀ 0, le_max_right _ _, fun q hq => ?_⟩
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      exact (by simpa [Real.norm_eq_abs] using hM₀ q hq' : |dxyAux i j ψ q| ≤ M₀).trans (le_max_left _ _)
    obtain ⟨M, _, hM⟩ := hdψ_bdd
    have hint_mul : ∀ h : ℝ × ℝ → ℝ, Integrable h μ → Integrable (fun q => h q * dxyAux i j ψ q) μ := by
      intro h hh
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      have hcont : Continuous (dxyAux i j ψ) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          (hψ.1.continuous_iteratedFDeriv (by simp))
      refine (hh.abs.const_mul M).mono' (hh.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM q hq) (abs_nonneg _)
    have h1 : ∫ q, (f₁ q + f₂ q) * dxyAux i j ψ q ∂μ =
        (∫ q, f₁ q * dxyAux i j ψ q ∂μ) + (∫ q, f₂ q * dxyAux i j ψ q ∂μ) := by
      rw [← integral_add (hint_mul f₁ hf₁_int) (hint_mul f₂ hf₂_int)]; congr 1; ext q; ring
    have h2 : ∫ q, (g₁ i j q + g₂ i j q) * ψ q ∂μ =
        (∫ q, g₁ i j q * ψ q ∂μ) + (∫ q, g₂ i j q * ψ q ∂μ) := by
      have hi1 : Integrable (fun q => g₁ i j q * ψ q) μ := (hg₁_mem i hi_l j hj_l).integrable_mul hψ_mem
      have hi2 : Integrable (fun q => g₂ i j q * ψ q) μ := (hg₂_mem i hi_l j hj_l).integrable_mul hψ_mem
      rw [← integral_add hi1 hi2]; congr 1; ext q; ring
    rw [h1, h2, hg₁_weak i hi_l j hj_l ψ hψ, hg₂_weak i hi_l j hj_l ψ hψ]; ring
  · -- Minkowski inequality in `L²` summed over `(i, j)` via `∑ ∫ (g₁ + g₂)² = S₁ + 2 C + S₂ ≤ (√S₁ + √S₂)² ≤ (A + B)²`!
    set S₁ : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g₁ i j q ^ 2 ∂μ
    set S₂ : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g₂ i j q ^ 2 ∂μ
    set Cr : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g₁ i j q * g₂ i j q ∂μ
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hexp : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, (g₁ i j q + g₂ i j q) ^ 2 ∂μ = S₁ + 2 * Cr + S₂ := by
      have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
          ∫ q, (g₁ i j q + g₂ i j q) ^ 2 ∂μ =
            (∫ q, g₁ i j q ^ 2 ∂μ) + 2 * (∫ q, g₁ i j q * g₂ i j q ∂μ) + (∫ q, g₂ i j q ^ 2 ∂μ) := by
        intro i hi_mem j hj_mem
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
        have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem)
        have h1sq : Integrable (fun q => g₁ i j q ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hg₁_mem i hi' j hj').aestronglyMeasurable).1 (hg₁_mem i hi' j hj')
        have h2sq : Integrable (fun q => g₂ i j q ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hg₂_mem i hi' j hj').aestronglyMeasurable).1 (hg₂_mem i hi' j hj')
        have h12 : Integrable (fun q => g₁ i j q * g₂ i j q) μ :=
          (hg₁_mem i hi' j hj').integrable_mul (hg₂_mem i hi' j hj')
        have hsq : (fun q => (g₁ i j q + g₂ i j q) ^ 2) =
            fun q => (g₁ i j q ^ 2 + 2 * (g₁ i j q * g₂ i j q)) + g₂ i j q ^ 2 := by ext q; ring
        have h12' : Integrable (fun q => g₁ i j q ^ 2 + 2 * (g₁ i j q * g₂ i j q)) μ :=
          h1sq.add (h12.const_mul 2)
        rw [hsq, integral_add h12' h2sq, integral_add h1sq (h12.const_mul 2), integral_const_mul]
      calc _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ((∫ q, g₁ i j q ^ 2 ∂μ) + 2 * (∫ q, g₁ i j q * g₂ i j q ∂μ) + (∫ q, g₂ i j q ^ 2 ∂μ)) :=
          Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => hterm i hi_m j hj_m
        _ = S₁ + 2 * Cr + S₂ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₁, S₂, Cr]
    -- Discriminant: for all `t : ℝ`, `0 ≤ S₁ + 2 t Cr + t² S₂`, hence `Cr² ≤ S₁ * S₂`!
    have hcr_le : Cr ≤ √S₁ * √S₂ := by
      have hquad : ∀ t : ℝ, 0 ≤ S₁ + 2 * t * Cr + t ^ 2 * S₂ := by
        intro t
        have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ∫ q, (g₁ i j q + t * g₂ i j q) ^ 2 ∂μ :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
        have hrew : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ∫ q, (g₁ i j q + t * g₂ i j q) ^ 2 ∂μ = S₁ + 2 * t * Cr + t ^ 2 * S₂ := by
          have ht : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
              ∫ q, (g₁ i j q + t * g₂ i j q) ^ 2 ∂μ =
                (∫ q, g₁ i j q ^ 2 ∂μ) + 2 * t * (∫ q, g₁ i j q * g₂ i j q ∂μ) + t ^ 2 * (∫ q, g₂ i j q ^ 2 ∂μ) := by
            intro i hi_m j hj_m
            have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
            have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
            have h1sq : Integrable (fun q => g₁ i j q ^ 2) μ :=
              (memLp_two_iff_integrable_sq (hg₁_mem i hi' j hj').aestronglyMeasurable).1 (hg₁_mem i hi' j hj')
            have h2sq : Integrable (fun q => g₂ i j q ^ 2) μ :=
              (memLp_two_iff_integrable_sq (hg₂_mem i hi' j hj').aestronglyMeasurable).1 (hg₂_mem i hi' j hj')
            have h12 : Integrable (fun q => g₁ i j q * g₂ i j q) μ :=
              (hg₁_mem i hi' j hj').integrable_mul (hg₂_mem i hi' j hj')
            have hsq : (fun q => (g₁ i j q + t * g₂ i j q) ^ 2) =
                fun q => (g₁ i j q ^ 2 + 2 * t * (g₁ i j q * g₂ i j q)) + t ^ 2 * g₂ i j q ^ 2 := by ext q; ring
            have h12' : Integrable (fun q => g₁ i j q ^ 2 + 2 * t * (g₁ i j q * g₂ i j q)) μ :=
              h1sq.add (h12.const_mul (2 * t))
            rw [hsq, integral_add h12' (h2sq.const_mul (t ^ 2)), integral_add h1sq (h12.const_mul (2 * t)),
              integral_const_mul, integral_const_mul]
          calc _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
                ((∫ q, g₁ i j q ^ 2 ∂μ) + 2 * t * (∫ q, g₁ i j q * g₂ i j q ∂μ) + t ^ 2 * (∫ q, g₂ i j q ^ 2 ∂μ)) :=
              Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => ht i hi_m j hj_m
            _ = S₁ + 2 * t * Cr + t ^ 2 * S₂ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₁, S₂, Cr]
        linarith
      by_cases hS₂_0 : S₂ = 0
      · have hCr0 : Cr = 0 := by
          by_contra hne
          have := hquad (-((S₁ + 1) / (2 * Cr)))
          rw [hS₂_0, mul_zero, add_zero] at this
          have h1 : 2 * (-((S₁ + 1) / (2 * Cr))) * Cr = -(S₁ + 1) := by field_simp [hne]
          linarith
        rw [hCr0, hS₂_0, Real.sqrt_zero, mul_zero]
      · have hS₂_pos : 0 < S₂ := lt_of_le_of_ne hS₂_nn (Ne.symm hS₂_0)
        have hq := hquad (-Cr / S₂)
        have hcr_sq : Cr ^ 2 ≤ S₁ * S₂ := by
          have h1 : S₁ + 2 * (-Cr / S₂) * Cr + (-Cr / S₂) ^ 2 * S₂ = S₁ - Cr ^ 2 / S₂ := by
            field_simp [hS₂_pos.ne']; ring
          have h2 : Cr ^ 2 / S₂ ≤ S₁ := by linarith
          rwa [div_le_iff₀ hS₂_pos] at h2
        calc Cr ≤ |Cr| := le_abs_self Cr
          _ = √(Cr ^ 2) := (Real.sqrt_sq_eq_abs Cr).symm
          _ ≤ √(S₁ * S₂) := Real.sqrt_le_sqrt hcr_sq
          _ = √S₁ * √S₂ := Real.sqrt_mul hS₁_nn S₂
    have hsr1 : √S₁ ≤ A := by have := Real.sqrt_le_sqrt hsum₁; rwa [Real.sqrt_sq hA] at this
    have hsr2 : √S₂ ≤ B := by have := Real.sqrt_le_sqrt hsum₂; rwa [Real.sqrt_sq hB] at this
    rw [hexp]
    calc S₁ + 2 * Cr + S₂ ≤ S₁ + 2 * (√S₁ * √S₂) + S₂ := by linarith
      _ = (√S₁ + √S₂) ^ 2 := by rw [add_sq, Real.sq_sqrt hS₁_nn, Real.sq_sqrt hS₂_nn]; ring
      _ ≤ (A + B) ^ 2 := pow_le_pow_left₀ (by positivity) (add_le_add hsr1 hsr2) 2

lemma HmCylJ_sub {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {f₁ f₂ : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf₁ : HmCylJ P lo hi m J f₁ A) (hf₂ : HmCylJ P lo hi m J f₂ B) :
    HmCylJ P lo hi m J (fun q => f₁ q - f₂ q) (A + B) := by
  have heq : (fun q => f₁ q - f₂ q) = fun q => f₁ q + (-f₂ q) := by ext q; ring
  rw [heq]
  exact HmCylJ_add hP hlo hlt m J hA hB hf₁ (HmCylJ_neg hP hlo hlt m J hB hf₂)

lemma HmCylJ_finset_sum {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ) (A : ι → ℝ)
    (hA : ∀ k ∈ s, 0 ≤ A k) (hf : ∀ k ∈ s, HmCylJ P lo hi m J (f k) (A k)) :
    HmCylJ P lo hi m J (fun q => ∑ k ∈ s, f k q) (∑ k ∈ s, A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HmCylJ_zero (P := P) (lo := lo) (hi := hi) m J (A := 0)
  | insert x s hx ih =>
    have heq : (fun q => ∑ k ∈ insert x s, f k q) = fun q => f x q + ∑ k ∈ s, f k q := by
      ext q; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx]
    exact HmCylJ_add hP hlo hlt m J (hA x (Finset.mem_insert_self x s))
      (Finset.sum_nonneg fun k hk => hA k (Finset.mem_insert_of_mem hk))
      (hf x (Finset.mem_insert_self x s))
      (ih (fun k hk => hA k (Finset.mem_insert_of_mem hk)) (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

/-- **Minkowski integral inequality for `HmCylJ` over `t ∈ [0, 1]`:** if `F : ℝ → ℝ × ℝ → ℝ`
is jointly integrable on `[0, 1] × cylμ` and `HmCylJ P lo hi m J (F t) B` for all `t ∈ [0, 1]`
(`0 ≤ B`), then `HmCylJ P lo hi m J (fun q => ∫ t in Icc (0 : ℝ) 1, F t q) B`. -/
theorem HmCylJ_integral_Icc {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {F : ℝ → ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hF_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2) ((volume.restrict (Icc (0 : ℝ) 1)).prod (cylμ P lo hi)))
    (hF_hm : ∀ t ∈ Icc (0 : ℝ) 1, HmCylJ P lo hi m J (F t) B) :
    HmCylJ P lo hi m J (fun q => ∫ t in Icc (0 : ℝ) 1, F t q) B := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_vol : ν univ = 1 := by
    dsimp only [ν]; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have : IsFiniteMeasure ν := ⟨by rw [hν_vol]; exact ENNReal.one_lt_top⟩
  refine ⟨hF_int.integral_prod_right, (hmSqCyl_le_iff m J).2 fun ψ => ?_⟩
  -- For each `(i, j)`, let `a i j t := |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ|`.
  -- By Fubini + Cauchy–Schwarz on `[0, 1]` (measure `1`!), `|∫_q (∫_0^1 F t q dt) dxy ψ|² ≤ ∫_0^1 (a i j t)² dt`!
  have hterm : ∀ i ≤ m, ∀ j ≤ min J (m - i),
      |∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤
        ∫ t in Icc (0 : ℝ) 1, |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 := by
    intro i hi_le j hj_le
    have hψ_test := (ψ i j).2.1
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (ψ i j).1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_test.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_bd : ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux i j (ψ i j).1 q| ≤ M := by
      intro q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      exact (by simpa [Real.norm_eq_abs] using hM₀ q hq' : |dxyAux i j (ψ i j).1 q| ≤ M₀).trans (le_max_left _ _)
    have hprod_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2 * dxyAux i j (ψ i j).1 tq.2) (ν.prod μ) := by
      refine (hF_int.abs.const_mul M).mono'
        (hF_int.aestronglyMeasurable.mul (hcont.comp continuous_snd).aestronglyMeasurable) ?_
      have h1 : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have h2 : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae hms).2 (by
        filter_upwards [h1] with t ht; filter_upwards [h2] with q hq; exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM_bd tq.2 hq) (abs_nonneg _)
    have hfub : ∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ =
        ∫ t in Icc (0 : ℝ) 1, ∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ := by
      have h1 : ∀ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q =
          ∫ t in Icc (0 : ℝ) 1, F t q * dxyAux i j (ψ i j).1 q := fun q => (integral_mul_const _ _).symm
      simp_rw [h1]
      exact (MeasureTheory.integral_integral_swap hprod_int).symm
    rw [hfub]
    let a : ℝ → ℝ := fun t => |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ|
    have ha_int : Integrable a ν := hprod_int.integral_prod_left.norm
    have ha_bdd : ∀ t ∈ Icc (0 : ℝ) 1, a t ≤ B := by
      intro t ht
      have hle_enn := (hmSqCyl_le_iff m J).1 (hF_hm t ht).2 ψ
      have hi_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi_le)
      have hj_mem : j ∈ Finset.range (min J (m - i) + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj_le)
      have h1 : ENNReal.ofReal (a t) ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by
        have s1 := Finset.single_le_sum (f := fun j' => ENNReal.ofReal |∫ q, F t q * dxyAux i j' (ψ i j').1 q ∂μ| ^ 2)
          (fun _ _ => zero_le) hj_mem
        have s2' := Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1),
          ENNReal.ofReal |∫ q, F t q * dxyAux i' j' (ψ i' j').1 q ∂μ| ^ 2)
          (fun _ _ => zero_le) hi_mem
        exact (s1.trans s2').trans hle_enn
      rw [← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)] at h1
      have hsr := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hB] at hsr
    have ha_sq_int : Integrable (fun t => a t ^ 2) ν := by
      refine (integrable_const (B ^ 2)).mono' (ha_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha_bdd t ht) 2
    -- Cauchy–Schwarz on `ν` (measure `1`): `(∫ a ∂ν)² ≤ ∫ a² ∂ν`, and `|∫ g| ≤ ∫ |g| = ∫ a`!
    have hnorm_le : |∫ t in Icc (0 : ℝ) 1, ∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ≤ ∫ t, a t ∂ν := by
      simpa only [Real.norm_eq_abs, a] using MeasureTheory.norm_integral_le_integral_norm
        (μ := ν) (f := fun t => ∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ)
    have hcs_1 : (∫ t, a t ∂ν) ^ 2 ≤ ∫ t, a t ^ 2 ∂ν := by
      set c := ∫ t, a t ∂ν
      have hnn : 0 ≤ ∫ t, (a t - c) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun t => (a t - c) ^ 2) = fun t => (a t ^ 2 - 2 * c * a t) + c ^ 2 := by ext t; ring
      have hsub : Integrable (fun t => a t ^ 2 - 2 * c * a t) ν := ha_sq_int.sub (ha_int.const_mul (2 * c))
      rw [hexp, integral_add hsub (integrable_const _), integral_sub ha_sq_int (ha_int.const_mul (2 * c)),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real_def, hν_vol, ENNReal.toReal_one, one_mul] at hnn
      linarith
    exact (pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2).trans hcs_1
  -- Sum over `(i, j)` and integrate `≤ B²` over `t ∈ [0, 1]`!
  have ha_sq_int_ij : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
      Integrable (fun t => |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ν := by
    intro i hi_m j hj_m
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
    have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
    have hψ_test := (ψ i j).2.1
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i j (ψ i j).1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_test.1.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_bd : ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux i j (ψ i j).1 q| ≤ M := by
      intro q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      exact (by simpa [Real.norm_eq_abs] using hM₀ q hq' : |dxyAux i j (ψ i j).1 q| ≤ M₀).trans (le_max_left _ _)
    have hprod_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2 * dxyAux i j (ψ i j).1 tq.2) (ν.prod μ) := by
      refine (hF_int.abs.const_mul M).mono'
        (hF_int.aestronglyMeasurable.mul (hcont.comp continuous_snd).aestronglyMeasurable) ?_
      have h1 : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have h2 : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae hms).2 (by
        filter_upwards [h1] with t ht; filter_upwards [h2] with q hq; exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM_bd tq.2 hq) (abs_nonneg _)
    refine (integrable_const (B ^ 2)).mono' (hprod_int.integral_prod_left.norm.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle_enn := (hmSqCyl_le_iff m J).1 (hF_hm t ht).2 ψ
    have s1 := Finset.single_le_sum (f := fun j' => ENNReal.ofReal |∫ q, F t q * dxyAux i j' (ψ i j').1 q ∂μ| ^ 2)
      (fun _ _ => zero_le) hj_m
    have s2 := Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1),
      ENNReal.ofReal |∫ q, F t q * dxyAux i' j' (ψ i' j').1 q ∂μ| ^ 2)
      (fun _ _ => zero_le) hi_m
    have h1 := (s1.trans s2).trans hle_enn
    rwa [← ENNReal.ofReal_pow (abs_nonneg _) 2, ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)] at h1
  have hsum_real : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      |∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤ B ^ 2 := by
    have h1 : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ∫ t, |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ∂ν :=
      Finset.sum_le_sum fun i hi_m => Finset.sum_le_sum fun j hj_m =>
        hterm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)) j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m))
    have h2 : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ t, |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ∂ν =
        ∫ t, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ∂ν := by
      rw [MeasureTheory.integral_finsetSum _ fun i hi_m => MeasureTheory.integrable_finsetSum _ fun j hj_m => ha_sq_int_ij i hi_m j hj_m]
      refine Finset.sum_congr rfl fun i hi_m => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j hj_m => ha_sq_int_ij i hi_m j hj_m]
    have h3 : ∫ t, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ∂ν ≤ B ^ 2 := by
      have hint_sum : Integrable (fun t => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ν :=
        MeasureTheory.integrable_finsetSum _ fun i hi_m =>
          MeasureTheory.integrable_finsetSum _ fun j hj_m => ha_sq_int_ij i hi_m j hj_m
      have hae_le : ∀ᵐ t ∂ν, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 ≤ B ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hle_enn := (hmSqCyl_le_iff m J).1 (hF_hm t ht).2 ψ
        rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)]
        convert hle_enn using 1
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_pow (abs_nonneg _) 2
      calc ∫ t, (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
              |∫ q, F t q * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) ∂ν
          ≤ ∫ _t, B ^ 2 ∂ν := integral_mono_ae hint_sum (integrable_const _) hae_le
        _ = B ^ 2 := by rw [integral_const, smul_eq_mul, Measure.real_def, hν_vol, ENNReal.toReal_one, one_mul]
    exact h1.trans (h2.le.trans h3)
  have hconv : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ENNReal.ofReal |∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2 =
      ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        |∫ q, (∫ t in Icc (0 : ℝ) 1, F t q) * dxyAux i j (ψ i j).1 q ∂μ| ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_pow (abs_nonneg _) 2).symm
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hsum_real

/-- **Series convergence in `HmCylJ`:** if `∑' n, B n ≤ B`, `HmCylJ (f n) (B n)`, and
`∑' n, ∫ |f n| ∂μ < ∞`, then `HmCylJ (fun q => ∑' n, f n q) B`. -/
lemma HmCylJ_tsum {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m J : ℕ) {fn : ℕ → ℝ × ℝ → ℝ} {Bn : ℕ → ℝ} {B : ℝ}
    (hBn_nn : ∀ n, 0 ≤ Bn n) (hBn_sum : Summable Bn) (hBn_le : ∑' n, Bn n ≤ B)
    (hfn_hm : ∀ n, HmCylJ P lo hi m J (fn n) (Bn n))
    (hL1_sum : Summable fun n => ∫ q, |fn n q| ∂(cylμ P lo hi)) :
    HmCylJ P lo hi m J (fun q => ∑' n, fn n q) B := by
  let μ := cylμ P lo hi
  have hnorm_sum : Summable fun n => ∫ q, ‖fn n q‖ ∂μ := by simpa [Real.norm_eq_abs] using hL1_sum
  have hfin_tsum : ∑' n, ∫⁻ q, ‖fn n q‖ₑ ∂μ < ⊤ := by
    have heq : (∑' n, ∫⁻ q, ‖fn n q‖ₑ ∂μ) = ∑' n, ENNReal.ofReal (∫ q, ‖fn n q‖ ∂μ) :=
      tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_eNorm (hfn_hm n).1).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hnorm_sum]
    exact ENNReal.ofReal_lt_top
  have hS_hm : ∀ N : ℕ, HmCylJ P lo hi m J (fun q => ∑ n ∈ Finset.range N, fn n q) B := fun N =>
    HmCylJ_mono_A (Finset.sum_nonneg fun n _ => hBn_nn n)
      ((hBn_sum.sum_le_tsum (Finset.range N) (fun n _ => hBn_nn n)).trans hBn_le)
      (HmCylJ_finset_sum hP hlo hlt m J (Finset.range N) fn Bn (fun n _ => hBn_nn n) (fun n _ => hfn_hm n))
  have hae_meas_tsum : AEMeasurable (fun q => ∑' n, ‖fn n q‖ₑ) μ := by
    have heq : (fun q => ∑' n, ‖fn n q‖ₑ) = fun q => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ‖fn n q‖ₑ :=
      funext fun q => ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact AEMeasurable.iSup fun N => Finset.aemeasurable_fun_sum _ fun n _ => (hfn_hm n).1.aestronglyMeasurable.eNorm
  have hae_fin : ∀ᵐ q ∂μ, ∑' n, ‖fn n q‖ₑ < ⊤ := by
    have hlint : ∫⁻ q, ∑' n, ‖fn n q‖ₑ ∂μ ≠ ⊤ := by
      rw [lintegral_tsum (fun n => (hfn_hm n).1.aestronglyMeasurable.eNorm)]; exact hfin_tsum.ne
    exact ae_lt_top' hae_meas_tsum hlint
  have hae_sum : ∀ᵐ q ∂μ, Summable (fun n => |fn n q|) := by
    filter_upwards [hae_fin] with q hq
    refine summable_of_sum_le (c := (∑' n, ‖fn n q‖ₑ).toReal) (fun _ => abs_nonneg _) fun s => ?_
    have h1 : ENNReal.ofReal (∑ n ∈ s, |fn n q|) ≤ ∑' n, ‖fn n q‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      calc ∑ n ∈ s, ENNReal.ofReal |fn n q|
          = ∑ n ∈ s, ‖fn n q‖ₑ := Finset.sum_congr rfl fun n _ => by rw [Real.eNorm_eq_ofReal_abs]
        _ ≤ ∑' n, ‖fn n q‖ₑ := sum_le_tsum s
    have h2 := ENNReal.toReal_mono hq.ne h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
  have hdom_int : Integrable (fun q => ∑' n, |fn n q|) μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (MeasureTheory.integrable_finsetSum _ fun n _ => (hfn_hm n).1.abs).aestronglyMeasurable)
        (by filter_upwards [hae_sum] with q hq; exact hq.hasSum.tendsto_sum_nat), ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ q, ‖∑' n, |fn n q|‖ₑ ∂μ
        ≤ ∫⁻ q, ∑' n, ‖fn n q‖ₑ ∂μ := lintegral_mono_ae (by
          filter_upwards [hae_sum] with q hq
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _),
            ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hq]
          exact le_of_eq (tsum_congr fun n => (Real.eNorm_eq_ofReal_abs _).symm))
      _ = ∑' n, ∫⁻ q, ‖fn n q‖ₑ ∂μ := lintegral_tsum (fun n => (hfn_hm n).1.aestronglyMeasurable.eNorm)
      _ < ⊤ := hfin_tsum
  have hf_int : Integrable (fun q => ∑' n, fn n q) μ := by
    refine hdom_int.mono'
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N => (MeasureTheory.integrable_finsetSum _ fun n _ => (hfn_hm n).1).aestronglyMeasurable)
        (by filter_upwards [hae_sum] with q hq; exact hq.of_abs.hasSum.tendsto_sum_nat)) ?_
    filter_upwards [hae_sum] with q hq
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => fn n q) (by simpa [Real.norm_eq_abs] using hq)
  have htend : Tendsto (fun N => ∫ q, |(∑ n ∈ Finset.range N, fn n q) - ∑' n, fn n q| ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _q, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun q => 2 * ∑' n, |fn n q|)
      (fun N => ((MeasureTheory.integrable_finsetSum _ fun n _ => (hfn_hm n).1).sub hf_int).abs.aestronglyMeasurable)
      (hdom_int.const_mul 2) (fun N => ?_) ?_
    · filter_upwards [hae_sum] with q hq
      rw [Real.norm_eq_abs, abs_abs]
      have h1 : |∑ n ∈ Finset.range N, fn n q| ≤ ∑' n, |fn n q| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (hq.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _))
      have h2 : |∑' n, fn n q| ≤ ∑' n, |fn n q| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n => fn n q) (by simpa [Real.norm_eq_abs] using hq)
      calc |(∑ n ∈ Finset.range N, fn n q) - ∑' n, fn n q|
          ≤ |∑ n ∈ Finset.range N, fn n q| + |∑' n, fn n q| := abs_sub _ _
        _ ≤ 2 * ∑' n, |fn n q| := by linarith
    · filter_upwards [hae_sum] with q hq
      have hsum_fn : Summable (fun n => fn n q) := hq.of_abs
      have ht := (hsum_fn.hasSum.tendsto_sum_nat.sub (tendsto_const_nhds (x := ∑' n, fn n q))).abs
      simpa [sub_self] using ht
  exact HmCylJ_of_tendsto_L1 hP hlo hlt m J hf_int htend hS_hm

/-! ### Section 2: 2D Leibniz Rule, `C^m × H^m_J`, and Period-Uniform `H^k × H^m → H^k` Algebra -/

/-- 2D Leibniz rule for `dxyAux i j (u * v)` on globally `C^{i+j}` functions. -/
lemma dxyAux_mul {i j : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ (i + j : ℕ) u) (hv : ContDiff ℝ (i + j : ℕ) v) (q : ℝ × ℝ) :
    dxyAux i j (fun p => u p * v p) q =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u q * dxyAux (i - a) (j - b) v q := by
  induction i generalizing j q with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.zero_add]
    have hline : ∀ {k : ℕ} {w : ℝ × ℝ → ℝ}, ContDiff ℝ (k : ℕ) w →
        dxyAux 0 k w q = iteratedDeriv k (fun y => w (q.1, y)) q.2 := by
      intro k w hw
      induction k generalizing q with
      | zero => simp [dxyAux_zero_zero, iteratedDeriv_zero]
      | succ k ihk =>
        rw [dxyAux_succ_y (by simpa using hw) q, iteratedDeriv_succ]
        congr 1; ext y; exact ihk (q.1, y) (hw.of_le (Nat.cast_le.2 (Nat.le_succ k)))
    rw [hline (by simpa using hu.mul hv)]
    have hu1 : ContDiff ℝ (j : ℕ) (fun y => u (q.1, y)) :=
      (by simpa using hu : ContDiff ℝ (j : ℕ) u).comp (contDiff_const.prodMk contDiff_id)
    have hv1 : ContDiff ℝ (j : ℕ) (fun y => v (q.1, y)) :=
      (by simpa using hv : ContDiff ℝ (j : ℕ) v).comp (contDiff_const.prodMk contDiff_id)
    -- 1D Leibniz rule for `iteratedDeriv j (u(q.1, ·) * v(q.1, ·))`
    have h1d : ∀ {k : ℕ} {f g : ℝ → ℝ}, ContDiff ℝ (k : ℕ) f → ContDiff ℝ (k : ℕ) g → ∀ t : ℝ,
        iteratedDeriv k (fun s => f s * g s) t =
          ∑ b ∈ Finset.range (k + 1), (k.choose b : ℝ) * iteratedDeriv b f t * iteratedDeriv (k - b) g t := by
      intro k; induction k with
      | zero => intro f g _ _ t; simp [iteratedDeriv_zero]
      | succ k ihk =>
        intro f g hf hg t
        rw [iteratedDeriv_succ']
        have hder : deriv (fun s => f s * g s) = fun s => deriv f s * g s + f s * deriv g s := by
          ext s; exact ((hf.differentiable (by simp) s).hasDerivAt.mul (hg.differentiable (by simp) s).hasDerivAt).deriv
        rw [hder]
        have hfk := hf.of_le (Nat.cast_le.2 (Nat.le_succ k))
        have hgk := hg.of_le (Nat.cast_le.2 (Nat.le_succ k))
        have hdf : ContDiff ℝ (k : ℕ) (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
        have hdg : ContDiff ℝ (k : ℕ) (deriv g) := (contDiff_succ_iff_deriv.1 hg).2.2
        rw [iteratedDeriv_fun_add (hdf.mul hgk).contDiffAt (hfk.mul hdg).contDiffAt, ihk hdf hgk t, ihk hfk hdg t]
        have hs1 : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l (deriv f) t * iteratedDeriv (k - l) g t =
            ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t :=
          Finset.sum_congr rfl fun l _ => by rw [← congrFun (iteratedDeriv_succ' (n := l) (f := f)) t]
        have hs2 : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k - l) (deriv g) t =
            ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t :=
          Finset.sum_congr rfl fun l hl => by
            have hl' : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            rw [← congrFun (iteratedDeriv_succ' (n := k - l) (f := g)) t, show k - l + 1 = k + 1 - l by omega]
        rw [hs1, hs2,
          Finset.sum_range_succ' (f := fun l => ((k + 1).choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t),
          Finset.sum_range_succ' (f := fun l => (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t),
          Finset.sum_range_succ (f := fun l => (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t),
          Finset.sum_range_succ (f := fun l => ((k + 1).choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t)]
        have hcomb : ∑ l ∈ Finset.range k, ((k + 1).choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t =
            (∑ l ∈ Finset.range k, (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t) +
            (∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by
            rw [Nat.choose_succ_succ, Nat.cast_add, show k + 1 - (l + 1) = k - l by omega]; ring
        rw [hcomb]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one, one_mul,
          show k + 1 - (k + 1) = 0 by omega]
        ring
    rw [h1d hu1 hv1 q.2]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    rw [hline (hu.of_le (Nat.cast_le.2 (by omega))), hline (hv.of_le (Nat.cast_le.2 (by omega)))]
  | succ i ihi =>
    have hprod_cd : ContDiff ℝ (i + j + 1 : ℕ) (fun p => u p * v p) :=
      (hu.mul hv).of_le (Nat.cast_le.2 (by omega))
    rw [dxyAux_succ_left hprod_cd q]
    have hcongr : (fun x => dxyAux i j (fun p => u p * v p) (x, q.2)) =
        fun x => ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u (x, q.2) * dxyAux (i - a) (j - b) v (x, q.2) :=
      funext fun x => ihi (hu.of_le (Nat.cast_le.2 (by omega))) (hv.of_le (Nat.cast_le.2 (by omega))) (x, q.2)
    rw [hcongr]
    have hdxy_diff : ∀ (r s : ℕ) {w : ℝ × ℝ → ℝ}, ContDiff ℝ (r + s + 1 : ℕ) w →
        HasDerivAt (fun x => dxyAux r s w (x, q.2)) (dxyAux (r + 1) s w q) q.1 := by
      intro r s w hw
      let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
      have hcd1 : ContDiff ℝ (1 : ℕ) (dxyAux r s w) := by
        have hfd : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ (r + s) w) :=
          contDiff_iff_contDiffAt.2 fun p =>
            (contDiff_iff_contDiffAt.1 hw p).iteratedFDeriv_right (m := (1 : ℕ)) (i := r + s) (by norm_cast; omega)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).contDiff.comp hfd
      have h1 : HasDerivAt (fun x => dxyAux r s w (x, q.2)) (fderiv ℝ (dxyAux r s w) q (1, 0)) q.1 := by
        simpa [Function.comp_def] using (hcd1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
          ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
      have h2 : deriv (fun x => dxyAux r s w (x, q.2)) q.1 = dxyAux (r + 1) s w q :=
        (dxyAux_succ_left hw q).symm
      rw [← h2, h1.deriv]; exact h1
    -- Differentiate the double sum term-by-term in `x`!
    have hderiv_term : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        HasDerivAt (fun x => (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u (x, q.2) * dxyAux (i - a) (j - b) v (x, q.2))
          ((i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i - a) (j - b) v q +
           (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u q * dxyAux (i + 1 - a) (j - b) v q) q.1 := by
      intro a ha b hb
      have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hb' : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
      have hdu := hdxy_diff a b (hu.of_le (Nat.cast_le.2 (by omega)))
      have hdv := hdxy_diff (i - a) (j - b) (hv.of_le (Nat.cast_le.2 (by omega)))
      have hmul := (hdu.const_mul ((i.choose a : ℝ) * (j.choose b : ℝ))).mul hdv
      have hsub : i - a + 1 = i + 1 - a := by omega
      rw [hsub] at hmul
      convert hmul using 1
    have hderiv_outer : ∀ a ∈ Finset.range (i + 1),
        HasDerivAt (fun x => ∑ b ∈ Finset.range (j + 1),
          (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u (x, q.2) * dxyAux (i - a) (j - b) v (x, q.2))
          (∑ b ∈ Finset.range (j + 1),
            ((i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i - a) (j - b) v q +
             (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u q * dxyAux (i + 1 - a) (j - b) v q)) q.1 :=
      fun a ha => HasDerivAt.fun_sum fun b hb => hderiv_term a ha b hb
    have hderiv_tot := HasDerivAt.fun_sum hderiv_outer
    rw [hderiv_tot.deriv]
    -- Swap sums and apply Pascal's identity on the `a`-index!
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.range (i + 1)), Finset.sum_comm (s := Finset.range (i + 1)),
      ← Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range (i + 1 + 1))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_range_succ' (f := fun a => ((i + 1).choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u q * dxyAux (i + 1 - a) (j - b) v q),
      Finset.sum_range_succ' (f := fun a => (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b u q * dxyAux (i + 1 - a) (j - b) v q),
      Finset.sum_range_succ (f := fun a => (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i - a) (j - b) v q),
      Finset.sum_range_succ (f := fun a => ((i + 1).choose (a + 1) : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i + 1 - (a + 1)) (j - b) v q)]
    have hcomb : ∑ a ∈ Finset.range i, ((i + 1).choose (a + 1) : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i + 1 - (a + 1)) (j - b) v q =
        (∑ a ∈ Finset.range i, (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i - a) (j - b) v q) +
        (∑ a ∈ Finset.range i, (i.choose (a + 1) : ℝ) * (j.choose b : ℝ) * dxyAux (a + 1) b u q * dxyAux (i + 1 - (a + 1)) (j - b) v q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Nat.choose_succ_succ, Nat.cast_add, show i + 1 - (a + 1) = i - a by omega]; ring
    rw [hcomb]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one, one_mul,
      show i + 1 - (i + 1) = 0 by omega]
    ring

/-- **Fundamental lemma of the calculus of variations on `L¹(cylμ)`:** if `h ∈ L¹(cylμ)` satisfies
`∫ h * ψ ∂μ = 0` for every test function `ψ` (`IsTestCyl P lo hi ψ`), then `h =ᵐ[cylμ] 0`. -/
lemma ae_eq_zero_of_integral_mul_test_eq_zero {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {h : ℝ × ℝ → ℝ} (hh : Integrable h (cylμ P lo hi))
    (hzero : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ → ∫ q, h q * ψ q ∂(cylμ P lo hi) = 0) :
    h =ᵐ[cylμ P lo hi] 0 := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let s : ℝ × ℝ → ℝ := fun q => if 0 < h q then 1 else if h q < 0 then -1 else 0
  have hs_abs : ∀ q, |s q| ≤ 1 := fun q => by dsimp only [s]; split_ifs <;> norm_num
  have hs_meas : AEStronglyMeasurable s μ := by
    let h₀ := hh.aestronglyMeasurable.mk h
    have hh₀_m : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let s₀ : ℝ × ℝ → ℝ := fun q => if 0 < h₀ q then 1 else if h₀ q < 0 then -1 else 0
    have hs₀_m : Measurable s₀ :=
      Measurable.ite (measurableSet_lt measurable_const hh₀_m) measurable_const
        (Measurable.ite (measurableSet_lt hh₀_m measurable_const) measurable_const measurable_const)
    refine hs₀_m.aestronglyMeasurable.congr ?_
    filter_upwards [hh.aestronglyMeasurable.ae_eq_mk] with q hq
    dsimp only [s, s₀]; rw [hq]
  have hs_mem : MemLp s 2 μ := MemLp.of_bound hs_meas 1 (Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs]; exact hs_abs q)
  have hs_int : Integrable s μ := hs_mem.integrable one_le_two
  -- Build a sequence `ψ_n` of `IsTestCyl P lo hi` with `|ψ_n| ≤ 1` on `Ioc 0 P × cylE` and `ψ_n → s` in `L²(μ)`!
  have hex_ψ : ∀ n : ℕ, ∃ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ ∧
      (∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |ψ q| ≤ 1) ∧
      ∫ q, (ψ q - s q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
    intro n
    obtain ⟨δ₀, hδ₀, happrox⟩ := inwardMoll_L2_approx hP hlo hlt 0 hs_mem (show 0 < (1 / 2 : ℝ) ^ n / 2 by positivity)
    let δ : ℝ := min (1 / 2) δ₀
    have hδ_pos : 0 < δ := lt_min (by norm_num) hδ₀
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let ε : ℝ := min (P / 8) (δ * (hi - lo) / 8)
    have hε_pos : 0 < ε := lt_min (by positivity) (by nlinarith)
    have hεP : ε < P / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hεy : ε < δ * (hi - lo) / 4 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
    let u : ℝ × ℝ → ℝ := inwardMoll P lo hi δ ε hP s
    have hu_le1 : ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |u q| ≤ 1 := by
      intro q hq
      have hK1 := inwardMoll_kernel_integral_right hP hlo hlt hδ_pos hδ_lt1 hε_pos hεP hεy hq.2
      let K : ℝ × ℝ → ℝ := fun p => mollPer P ε hP (q.1 - p.1) * moll1D ε (inwardY lo hi δ q.2 - p.2)
      have hK_nn : ∀ p, 0 ≤ K p := fun p => mul_nonneg (mollPer_nonneg hP hε_pos _) (moll1D_nonneg hε_pos _)
      have hK_cont : Continuous K :=
        ((mollPer_smooth hP hε_pos hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
          (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
      have hK_int : Integrable K μ := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hK_cont.continuousOn
        refine (integrable_const (max M 0)).mono' hK_cont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
        have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
          rcases hp.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM p hp').trans (le_max_left _ _)
      have hKs_int : Integrable (fun p => K p * s p) μ := by
        refine hK_int.mono' (hK_cont.aestronglyMeasurable.mul hs_meas) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
        exact (mul_le_mul_of_nonneg_left (hs_abs p) (hK_nn p)).trans_eq (mul_one _)
      dsimp only [u, inwardMoll]
      calc |∫ p, K p * s p ∂μ| = ‖∫ p, K p * s p ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖K p * s p‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ p, K p ∂μ := integral_mono hKs_int.norm hK_int fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
            exact (mul_le_mul_of_nonneg_left (hs_abs p) (hK_nn p)).trans_eq (mul_one _)
        _ = 1 := hK1
    have hu_err : ∫ q, (u q - s q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / 2) ^ 2 := by
      simpa using happrox δ ε hδ_pos (min_le_right _ _) hε_pos hεP hεy
    -- Multiply `u` by `collarCut lo hi r q.2` with `r` small enough so `∫ (u * (1 - collarCut r))² ≤ ((1/2)^n / 2)²`!
    let r : ℝ := min ((hi - lo) / 8) (((1 / 2 : ℝ) ^ n / 2) ^ 2 / (16 * P + 1))
    have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
    let ψ : ℝ × ℝ → ℝ := fun q => u q * collarCut lo hi r q.2
    have hψ_test : IsTestCyl P lo hi ψ :=
      ⟨(inwardMoll_smooth hP hlo hlt hε_pos hεP hs_int).mul (collarCut_smooth.comp contDiff_snd),
        fun x y => by dsimp only [ψ, u]; rw [inwardMoll_periodic hP s x y],
        r, hr_pos, fun q hq => by dsimp only [ψ]; rw [collarCut_eq_zero_of_near_bdry hlo hr_pos hq, mul_zero]⟩
    have hψ_le1 : ∀ q ∈ Ioc 0 P ×ˢ cylE lo hi, |ψ q| ≤ 1 := fun q hq => by
      dsimp only [ψ]
      have hcb := collarCut_bounds (lo := lo) (hi := hi) hlo hr_pos (y := q.2)
      rw [abs_mul, abs_of_nonneg hcb.1]
      exact (mul_le_mul (hu_le1 q hq) hcb.2 hcb.1 zero_le_one).trans_eq (one_mul 1)
    -- Bound `∫ (ψ - u)² ≤ 8 * P * r ≤ ((1/2)^n / 2)² / 2`!
    have hψu_err : ∫ q, (ψ q - u q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / 2) ^ 2 / 2 := by
      let ColY : Set ℝ := Icc (-hi) (-hi + 2 * r) ∪ Icc (-lo - 2 * r) (-lo) ∪
        Icc lo (lo + 2 * r) ∪ Icc (hi - 2 * r) hi
      let ColSet : Set (ℝ × ℝ) := Ioc 0 P ×ˢ ColY
      have hColY_meas : MeasurableSet ColY :=
        ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union measurableSet_Icc
      have hColSet_meas : MeasurableSet ColSet := measurableSet_Ioc.prod hColY_meas
      have hColY_vol : volume ColY ≤ ENNReal.ofReal (8 * r) := by
        have h1 : volume (Icc (-hi) (-hi + 2 * r)) = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
        have h2 : volume (Icc (-lo - 2 * r) (-lo)) = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
        have h3 : volume (Icc lo (lo + 2 * r)) = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
        have h4 : volume (Icc (hi - 2 * r) hi) = ENNReal.ofReal (2 * r) := by rw [Real.volume_Icc]; ring_nf
        calc volume ColY ≤ volume (Icc (-hi) (-hi + 2 * r) ∪ Icc (-lo - 2 * r) (-lo) ∪ Icc lo (lo + 2 * r)) +
              volume (Icc (hi - 2 * r) hi) := measure_union_le _ _
          _ ≤ (volume (Icc (-hi) (-hi + 2 * r) ∪ Icc (-lo - 2 * r) (-lo)) + volume (Icc lo (lo + 2 * r))) +
              volume (Icc (hi - 2 * r) hi) := by gcongr; exact measure_union_le _ _
          _ ≤ ((volume (Icc (-hi) (-hi + 2 * r)) + volume (Icc (-lo - 2 * r) (-lo))) + volume (Icc lo (lo + 2 * r))) +
              volume (Icc (hi - 2 * r) hi) := by gcongr; exact measure_union_le _ _
          _ = ENNReal.ofReal (8 * r) := by
              rw [h1, h2, h3, h4, ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      have hColSet_vol : μ ColSet ≤ ENNReal.ofReal (P * (8 * r)) := by
        dsimp only [μ, cylμ, ColSet]; rw [Measure.prod_prod]
        have h1 : volume.restrict (Ioc 0 P) (Ioc 0 P) = ENNReal.ofReal P := by
          rw [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero]
        have h2 : volume.restrict (cylE lo hi) ColY ≤ ENNReal.ofReal (8 * r) :=
          (Measure.restrict_le_self _).trans hColY_vol
        rw [h1, ENNReal.ofReal_mul hP.le]; gcongr
      have hae_bd : ∀ᵐ q ∂μ, (ψ q - u q) ^ 2 ≤ ColSet.indicator (fun _ => (1 : ℝ)) q := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        by_cases hmem : q ∈ ColSet
        · rw [indicator_of_mem hmem]
          have hcb := collarCut_bounds (lo := lo) (hi := hi) hlo hr_pos (y := q.2)
          have habs : |ψ q - u q| ≤ 1 := by
            dsimp only [ψ]; rw [show u q * collarCut lo hi r q.2 - u q = u q * (collarCut lo hi r q.2 - 1) by ring,
              abs_mul]
            have hc1 : |collarCut lo hi r q.2 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
            exact (mul_le_mul (hu_le1 q hq) hc1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        · rw [indicator_of_notMem hmem]
          have hnotY : q.2 ∉ ColY := fun h => hmem ⟨hq.1, h⟩
          have hmid : lo + 2 * r ≤ |q.2| ∧ |q.2| ≤ hi - 2 * r := by
            rcases hq.2 with hneg | hpos
            · rw [abs_of_nonpos (by linarith [hneg.2])]
              exact ⟨by by_contra h; push Not at h; exact hnotY (Or.inl (Or.inl (Or.inr ⟨by linarith, hneg.2⟩))),
                by by_contra h; push Not at h; exact hnotY (Or.inl (Or.inl (Or.inl ⟨hneg.1, by linarith⟩)))⟩
            · rw [abs_of_nonneg (by linarith [hpos.1])]
              exact ⟨by by_contra h; push Not at h; exact hnotY (Or.inl (Or.inr ⟨hpos.1, h.le⟩)),
                by by_contra h; push Not at h; exact hnotY (Or.inr ⟨h.le, hpos.2⟩)⟩
          dsimp only [ψ]; rw [collarCut_eq_one_of_interior hlo hr_pos hmid.1 hmid.2, mul_one, sub_self, zero_pow (by norm_num)]
      have hint_lhs : Integrable (fun q => (ψ q - u q) ^ 2) μ := by
        have hcont : Continuous (fun q => (ψ q - u q) ^ 2) :=
          (hψ_test.1.continuous.sub (inwardMoll_smooth hP hlo hlt hε_pos hεP hs_int).continuous).pow 2
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM q hq').trans (le_max_left _ _)
      calc ∫ q, (ψ q - u q) ^ 2 ∂μ
          ≤ ∫ q, ColSet.indicator (fun _ => (1 : ℝ)) q ∂μ :=
            integral_mono_ae hint_lhs ((integrable_const 1).indicator hColSet_meas) hae_bd
        _ = (μ ColSet).toReal * 1 := by rw [integral_indicator_const 1 hColSet_meas, smul_eq_mul, Measure.real_def]
        _ ≤ P * (8 * r) := by
            rw [mul_one]
            calc (μ ColSet).toReal ≤ (ENNReal.ofReal (P * (8 * r))).toReal :=
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top hColSet_vol
              _ = P * (8 * r) := ENNReal.toReal_ofReal (by positivity)
        _ ≤ ((1 / 2 : ℝ) ^ n / 2) ^ 2 / 2 := by
            have hr_le : r ≤ ((1 / 2 : ℝ) ^ n / 2) ^ 2 / (16 * P + 1) := min_le_right _ _
            have hmul : r * (16 * P + 1) ≤ ((1 / 2 : ℝ) ^ n / 2) ^ 2 :=
              (le_div_iff₀ (show 0 < 16 * P + 1 by positivity)).1 hr_le
            nlinarith
    have hu_mem : MemLp u 2 μ := by
      have hc := (inwardMoll_smooth (δ := δ) hP hlo hlt hε_pos hεP hs_int).continuous
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) hc.continuousOn
      refine MemLp.of_bound hc.aestronglyMeasurable (max M 0) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      exact (hM q hq').trans (le_max_left _ _)
    have hi1 : Integrable (fun q => (ψ q - u q) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hψ_test.memLp_two hP hlo hlt).sub hu_mem).aestronglyMeasurable).1
        ((hψ_test.memLp_two hP hlo hlt).sub hu_mem)
    have hi2 : Integrable (fun q => (u q - s q) ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hu_mem.sub hs_mem).aestronglyMeasurable).1 (hu_mem.sub hs_mem)
    have hi12 : Integrable (fun q => (ψ q - s q) ^ 2) μ :=
      (memLp_two_iff_integrable_sq ((hψ_test.memLp_two hP hlo hlt).sub hs_mem).aestronglyMeasurable).1
        ((hψ_test.memLp_two hP hlo hlt).sub hs_mem)
    refine ⟨ψ, hψ_test, hψ_le1, ?_⟩
    calc ∫ q, (ψ q - s q) ^ 2 ∂μ
        ≤ ∫ q, 2 * ((ψ q - u q) ^ 2 + (u q - s q) ^ 2) ∂μ :=
          integral_mono hi12 ((hi1.add hi2).const_mul 2) fun q => by
            nlinarith [sq_nonneg ((ψ q - u q) - (u q - s q))]
      _ = 2 * (∫ q, (ψ q - u q) ^ 2 ∂μ + ∫ q, (u q - s q) ^ 2 ∂μ) := by rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 2 * (((1 / 2 : ℝ) ^ n / 2) ^ 2 / 2 + ((1 / 2 : ℝ) ^ n / 2) ^ 2) := by linarith
      _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by nlinarith
  choose ψn hψn_test hψn_le1 hψn_err using hex_ψ
  -- Since `∑' n, ∫ (ψn n - s)² ≤ ∑' n, (1/4)^n < ∞`, `ψn n → s` a.e. `μ`!
  have hae_tend : ∀ᵐ q ∂μ, Tendsto (fun n => ψn n q) atTop (𝓝 (s q)) := by
    have hsum_int : Summable fun n : ℕ => ∫ q, (ψn n q - s q) ^ 2 ∂μ :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => sq_nonneg _) hψn_err (by
        have hrew : (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) = fun n => (1 / 4 : ℝ) ^ n := by
          ext n; rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [hrew]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hterm_am : ∀ n, AEMeasurable (fun q => ENNReal.ofReal ((ψn n q - s q) ^ 2)) μ := fun n =>
      (((hψn_test n).1.continuous.aestronglyMeasurable.sub hs_meas).pow 2).aemeasurable.ennreal_ofReal
    have htsum_am : AEMeasurable (fun q => ∑' n, ENNReal.ofReal ((ψn n q - s q) ^ 2)) μ := by
      have heq : (fun q => ∑' n, ENNReal.ofReal ((ψn n q - s q) ^ 2)) =
          fun q => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal ((ψn n q - s q) ^ 2) :=
        funext fun q => ENNReal.tsum_eq_iSup_nat
      rw [heq]; exact AEMeasurable.iSup fun N => Finset.aemeasurable_fun_sum _ fun n _ => hterm_am n
    have hlint : ∫⁻ q, ∑' n, ENNReal.ofReal ((ψn n q - s q) ^ 2) ∂μ ≠ ⊤ := by
      rw [lintegral_tsum hterm_am]
      have heq : (∑' n, ∫⁻ q, ENNReal.ofReal ((ψn n q - s q) ^ 2) ∂μ) =
          ∑' n, ENNReal.ofReal (∫ q, (ψn n q - s q) ^ 2 ∂μ) :=
        tsum_congr fun n => by
          have hi : Integrable (fun q => (ψn n q - s q) ^ 2) μ :=
            (memLp_two_iff_integrable_sq (((hψn_test n).memLp_two hP hlo hlt).sub hs_mem).aestronglyMeasurable).1
              (((hψn_test n).memLp_two hP hlo hlt).sub hs_mem)
          exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top
    have hae_fin := ae_lt_top' htsum_am hlint
    filter_upwards [hae_fin] with q hq
    have hsq_sum : Summable fun n => (ψn n q - s q) ^ 2 := by
      refine summable_of_sum_le (c := (∑' n, ENNReal.ofReal ((ψn n q - s q) ^ 2)).toReal) (fun _ => sq_nonneg _) fun t => ?_
      have h1 : ENNReal.ofReal (∑ n ∈ t, (ψn n q - s q) ^ 2) ≤ ∑' n, ENNReal.ofReal ((ψn n q - s q) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact sum_le_tsum t
      have h2 := ENNReal.toReal_mono hq.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    have hsq_tend := hsq_sum.tendsto_atTop_zero
    have habs_tend : Tendsto (fun n => |ψn n q - s q|) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq_tend.sqrt
    rw [Metric.tendsto_atTop] at habs_tend ⊢
    intro τ hτ
    obtain ⟨N, hN⟩ := habs_tend τ hτ
    exact ⟨N, fun n hn => by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_abs, ← Real.dist_eq] at this⟩
  -- Apply DCT to `0 = ∫ h * ψn n ∂μ → ∫ h * s ∂μ = ∫ |h| ∂μ`!
  have hhs_tend : Tendsto (fun n => ∫ q, h q * ψn n q ∂μ) atTop (𝓝 (∫ q, h q * s q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => |h q|)
      (fun n => hh.aestronglyMeasurable.mul (hψn_test n).1.continuous.aestronglyMeasurable)
      hh.abs (fun n => ?_) ?_
    · dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hψn_le1 n q hq) (abs_nonneg _)).trans_eq (mul_one _)
    · filter_upwards [hae_tend] with q hq
      exact hq.const_mul (h q)
  have hzero_seq : (fun n => ∫ q, h q * ψn n q ∂μ) = fun _ => 0 :=
    funext fun n => hzero (ψn n) (hψn_test n)
  rw [hzero_seq] at hhs_tend
  have hint_hs : ∫ q, h q * s q ∂μ = 0 := (tendsto_nhds_unique tendsto_const_nhds hhs_tend).symm
  have hhs_eq_abs : (fun q => h q * s q) = fun q => |h q| := by
    ext q; dsimp only [s]; split_ifs with h1 h2
    · rw [mul_one, abs_of_pos h1]
    · rw [mul_neg_one, abs_of_neg h2]
    · have h0 : h q = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      simp [h0]
  rw [hhs_eq_abs] at hint_hs
  have hae_abs0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hh.abs).1 hint_hs
  filter_upwards [hae_abs0] with q hq
  exact abs_eq_zero.1 hq

/-- Any function in `HmCylJ P lo hi m J u A` (`0 ≤ A`) belongs to `L²(cylμ)` with `∫ u² ∂μ ≤ A²`. -/
lemma HmCylJ.memLp_two {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {m J : ℕ} {u : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hu : HmCylJ P lo hi m J u A) :
    MemLp u 2 (cylμ P lo hi) ∧ ∫ q, u q ^ 2 ∂(cylμ P lo hi) ≤ A ^ 2 := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA] at hu
  obtain ⟨hu_int, g, hg_mem, hg_weak, hsum⟩ := hu
  have hg00_mem : MemLp (g 0 0) 2 μ := hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  have hae : (fun q => u q - g 0 0 q) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_mul_test_eq_zero hP hlo hlt (hu_int.sub (hg00_mem.integrable one_le_two)) fun ψ hψ => ?_
    obtain ⟨Mψ, _, hMψ⟩ := hψ.bounded hP hlo hlt
    have hi1 : Integrable (fun q => u q * ψ q) μ :=
      (hu_int.abs.const_mul Mψ).mono' (hu_int.aestronglyMeasurable.mul hψ.1.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_mul, mul_comm Mψ]; exact mul_le_mul_of_nonneg_left (hMψ q) (abs_nonneg _))
    have hi2 : Integrable (fun q => g 0 0 q * ψ q) μ := hg00_mem.integrable_mul (hψ.memLp_two hP hlo hlt)
    have hsub : ∫ q, (u q - g 0 0 q) * ψ q ∂μ = (∫ q, u q * ψ q ∂μ) - ∫ q, g 0 0 q * ψ q ∂μ := by
      rw [← integral_sub hi1 hi2]; congr 1; ext q; ring
    have hw := hg_weak 0 (Nat.zero_le _) 0 (Nat.zero_le _) ψ hψ
    simp only [dxyAux_zero_zero, Nat.add_zero, pow_zero, one_mul] at hw
    rw [hsub, hw, sub_self]
  have hu_ae : g 0 0 =ᵐ[μ] u := by
    filter_upwards [hae] with q hq; exact (sub_eq_zero.1 hq).symm
  refine ⟨hg00_mem.ae_eq hu_ae, ?_⟩
  have heq : ∫ q, u q ^ 2 ∂μ = ∫ q, g 0 0 q ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hu_ae] with q hq; rw [hq])
  rw [heq]
  have h1 : ∫ q, g 0 0 q ^ 2 ∂μ ≤ ∑ j ∈ Finset.range (min J (m - 0) + 1), ∫ q, g 0 j q ^ 2 ∂μ :=
    Finset.single_le_sum (f := fun j => ∫ q, g 0 j q ^ 2 ∂μ) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.zero_lt_succ _))
  have h2 : ∑ j ∈ Finset.range (min J (m - 0) + 1), ∫ q, g 0 j q ^ 2 ∂μ ≤
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g i j q ^ 2 ∂μ :=
    Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (min J (m - i) + 1), ∫ q, g i j q ^ 2 ∂μ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.zero_lt_succ _))
  exact (h1.trans h2).trans hsum

/-- `HmCylJ` bound on `L¹(cylμ)` norm via Cauchy–Schwarz: `∫ |u| ∂μ ≤ √(P * 2 * (hi - lo)) * A`. -/
lemma HmCylJ.integral_abs_le {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {m J : ℕ} {u : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hu : HmCylJ P lo hi m J u A) :
    ∫ q, |u q| ∂(cylμ P lo hi) ≤ √(P * (2 * (hi - lo))) * A := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hvol := cylμ_univ hP hlo hlt
  set V : ℝ := P * (2 * (hi - lo))
  have hV_pos : 0 < V := by positivity
  obtain ⟨hu_mem, hu_sq⟩ := hu.memLp_two hP hlo hlt hA
  have h1_mem : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  have hu_abs_mem : MemLp (fun q => |u q|) 2 μ := hu_mem.abs
  have hcs : ∫ q, |u q| ∂μ ≤ ‖hu_abs_mem.toLp (fun q => |u q|)‖ * ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ := by
    have h1 : ∫ q, |u q| ∂μ = @inner ℝ _ _ (hu_abs_mem.toLp (fun q => |u q|)) (h1_mem.toLp (fun _ => (1 : ℝ))) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_abs_mem.coeFn_toLp, h1_mem.coeFn_toLp] with q ha hb
      rw [ha, hb, RCLike.inner_apply, conj_trivial, one_mul]
    rw [h1]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hn1 : ‖hu_abs_mem.toLp (fun q => |u q|)‖ ≤ A := by
    have hsq : ‖hu_abs_mem.toLp (fun q => |u q|)‖ ^ 2 = ∫ q, u q ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_abs_mem.coeFn_toLp] with q ha
      rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
    have hsr := Real.sqrt_le_sqrt (show ‖hu_abs_mem.toLp (fun q => |u q|)‖ ^ 2 ≤ A ^ 2 by rw [hsq]; exact hu_sq)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hA] at hsr
  have hn2 : ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ = √V := by
    have hsq : ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ ^ 2 = V := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have heq : ∫ q, @inner ℝ _ _ (h1_mem.toLp (fun _ => (1 : ℝ)) q)
          (h1_mem.toLp (fun _ => (1 : ℝ)) q) ∂μ = ∫ _q, (1 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h1_mem.coeFn_toLp] with q h1
        rw [h1, real_inner_self_eq_norm_sq]; norm_num
      rw [heq, integral_const, smul_eq_mul, mul_one, Measure.real_def, hvol, ENNReal.toReal_ofReal hV_pos.le]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hn2, mul_comm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hn1 (Real.sqrt_nonneg _))

/-- Helper: if `HmCylJ P lo hi m J f (A + ε)` holds for EVERY `ε > 0` (`0 ≤ A`), then `HmCylJ P lo hi m J f A`. -/
lemma HmCylJ_of_forall_add_pos {P lo hi : ℝ} {m J : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ε > 0, HmCylJ P lo hi m J f (A + ε)) : HmCylJ P lo hi m J f A := by
  refine ⟨(h 1 zero_lt_one).1, ?_⟩
  have hfin : hmSqCyl P lo hi m J f ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (h 1 zero_lt_one).2 ENNReal.ofReal_lt_top)
  have hle_real : (hmSqCyl P lo hi m J f).toReal ≤ A ^ 2 := by
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    let ε : ℝ := min 1 (τ / (2 * A + 2))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h ε hε_pos).2
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * (2 * A + 2) ≤ τ := (le_div_iff₀ (show 0 < 2 * A + 2 by positivity)).1 (min_le_right _ _)
    have hsq : (A + ε) ^ 2 ≤ A ^ 2 + τ := by nlinarith
    exact h1.trans hsq
  calc hmSqCyl P lo hi m J f = ENNReal.ofReal (hmSqCyl P lo hi m J f).toReal := (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (A ^ 2) := ENNReal.ofReal_le_ofReal hle_real

/-- **Smooth multiplier bound `C^m × H^m_J → H^m_J`** (completely independent of period `P > 0`!). -/
theorem HmCylJ_mul_of_Cm {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (m J : ℕ) :
    ∃ C > 0, ∀ (P : ℝ), 0 < P → ∀ (a u : ℝ × ℝ → ℝ) (M A : ℝ), 0 ≤ M → 0 ≤ A →
      ContDiffOn ℝ (m : ℕ) a ((univ : Set ℝ) ×ˢ cylE lo hi) →
      (∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDerivWithin ℝ k a ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ M) →
      (∀ x y : ℝ, a (x + P, y) = a (x, y)) →
      HmCylJ P lo hi m J u A →
      HmCylJ P lo hi m J (fun q => a q * u q) (C * M * A) := by
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt m
  let C : ℝ := ((m : ℝ) + 1) * ((2 : ℝ) ^ m * C_ext)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP a u M A hM hA ha_cd ha_bd ha_per hu_hm => ?_⟩
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let ae := StripExt.stripExtOp lo hi hlo hlt m a
  have hae_res := hExt a M hM ha_cd ha_bd
  have hae_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, ae q = a q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hlo hlt m a hq.2
  have hae_per : ∀ q : ℝ × ℝ, ae (q.1 + P, q.2) = ae q := fun q =>
    StripExt.stripExtOp_perX hlo hlt m P (fun p => ha_per p.1 p.2) q
  have hu_mem2 := (hu_hm.memLp_two hP hlo hlt hA).1
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA] at hu_hm
  obtain ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩ := hu_hm
  have hu_ae_g00 : g 0 0 =ᵐ[μ] u :=
    weakDeriv_unique hP hlo hlt (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)) hu_mem2 fun ψ hψ => by
      simpa [dxyAux_zero_zero] using (hg_weak 0 (Nat.zero_le _) 0 (Nat.zero_le _) ψ hψ).symm
  have hex_un : ∀ n : ℕ, ∃ un : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ un ∧ (∀ x y : ℝ, un (x + P, y) = un (x, y)) ∧
      ∀ i ≤ m, ∀ j ≤ min J (m - i),
        ∫ q, (dxyAux i j un q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun n =>
    exists_smooth_HmJ_approx hP hlo hlt m J hu_int hg_mem hg_weak (by positivity)
  choose un hun_cd hun_per hun_err using hex_un
  have hae_dxy_bd : ∀ r s : ℕ, r + s ≤ m → ∀ q : ℝ × ℝ, |dxyAux r s ae q| ≤ C_ext * M := by
    intro r s hrs q
    dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
    have h1 := (iteratedFDeriv ℝ (r + s) ae q).le_opNorm (fun l : Fin (r + s) => if (l : ℕ) < r then (1, 0) else (0, 1))
    have hprod1 : ∏ l : Fin (r + s), ‖if (l : ℕ) < r then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 :=
      Finset.prod_eq_one fun l _ => by split_ifs <;> simp [Prod.norm_def]
    rw [hprod1, mul_one] at h1
    exact h1.trans (hae_res.2 (r + s) hrs q)
  have hprod_hm : ∀ n : ℕ, HmCylJ P lo hi m J (fun q => ae q * un n q) (C * M * (A + (1 / 2 : ℝ) ^ n)) := by
    intro n
    have hun_hm_sq : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, dxyAux i j (un n) q ^ 2 ∂μ ≤ (A + (1 / 2 : ℝ) ^ n) ^ 2 := by
      have hdiff_hm : HmCylJ P lo hi m J (fun q => un n q - u q) ((1 / 2 : ℝ) ^ n) := by
        rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m J (by positivity)]
        have hun_mem_all : ∀ i ≤ m, ∀ j ≤ min J (m - i), MemLp (dxyAux i j (un n)) 2 μ := fun i _ j _ => by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          have hcont : Continuous (dxyAux i j (un n)) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
              ((hun_cd n).continuous_iteratedFDeriv (by simp))
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
          have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
          exact (hM0 q hq').trans (le_max_left _ _)
        refine ⟨((hun_mem_all 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two).sub hu_int,
          fun i j q => dxyAux i j (un n) q - g i j q,
          fun i hi_l j hj_l => (hun_mem_all i hi_l j hj_l).sub (hg_mem i hi_l j hj_l),
          fun i hi_l j hj_l ψ hψ => ?_, ?_⟩
        · have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          have hcont : Continuous (dxyAux i j ψ) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
              (hψ.1.continuous_iteratedFDeriv (by simp))
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          have hint_m : ∀ f : ℝ × ℝ → ℝ, Integrable f μ → Integrable (fun q => f q * dxyAux i j ψ q) μ := fun f hf => by
            refine (hf.abs.const_mul (max M0 0)).mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
            dsimp only [μ]; rw [cylμ_eq_restrict]
            filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
            have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
              refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
              rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
            rw [Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
            have hle_m : |dxyAux i j ψ q| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 q hq'
            exact mul_le_mul_of_nonneg_left (hle_m.trans (le_max_left _ _)) (abs_nonneg _)
          have h1 : ∫ q, (un n q - u q) * dxyAux i j ψ q ∂μ =
              (∫ q, un n q * dxyAux i j ψ q ∂μ) - ∫ q, u q * dxyAux i j ψ q ∂μ := by
            have hi_a : Integrable (fun q => un n q * dxyAux i j ψ q) μ := by
              have h0 := hint_m _ ((hun_mem_all 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two)
              simpa only [dxyAux_zero_zero] using h0
            have hi_b := hint_m _ hu_int
            rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
          have h2 : ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ =
              (∫ q, dxyAux i j (un n) q * ψ q ∂μ) - ∫ q, g i j q * ψ q ∂μ := by
            have hi_a : Integrable (fun q => dxyAux i j (un n) q * ψ q) μ :=
              (hun_mem_all i hi_l j hj_l).integrable_mul hψ_mem
            have hi_b : Integrable (fun q => g i j q * ψ q) μ :=
              (hg_mem i hi_l j hj_l).integrable_mul hψ_mem
            rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
          rw [h1, h2, ibp_dxyAux_cyl hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ,
            hg_weak i hi_l j hj_l ψ hψ]; ring
        · calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
                  ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ
              ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1),
                  ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
                Finset.sum_le_sum fun i hi_m => Finset.sum_le_sum fun j hj_m =>
                  hun_err n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)) j
                    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m))
            _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) := by
                have h1 : ∀ i ∈ Finset.range (m + 1),
                    ∑ _j ∈ Finset.range (min J (m - i) + 1), ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 ≤
                      ((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun i _ => by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  exact_mod_cast (show min J (m - i) + 1 ≤ m + 1 by omega)
                calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) :=
                      Finset.sum_le_sum h1
                  _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
            _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
                have hm1 : (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 ≤ 1 := by
                  have hle : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
                  nlinarith [show 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) by positivity]
                have heq : ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) =
                    (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
                rw [heq]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ n)]
      have hu_hm' : HmCylJ P lo hi m J u A := (HmCylJ_iff_exists_weakDeriv hP hlo hlt m J hA).2 ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩
      have hun_hm := HmCylJ_add hP hlo hlt m J hA (by positivity) hu_hm' hdiff_hm
      have hun_eq : (fun q => u q + (un n q - u q)) = un n := by ext q; ring
      rw [hun_eq] at hun_hm
      obtain ⟨_, g', hg'_mem, hg'_weak, hg'_sum⟩ := (HmCylJ_iff_exists_weakDeriv hP hlo hlt m J (by positivity)).1 hun_hm
      have heq_sum : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ∫ q, dxyAux i j (un n) q ^ 2 ∂μ =
          ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ∫ q, g' i j q ^ 2 ∂μ := by
        refine Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
        have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
        have hdu_mem : MemLp (dxyAux i j (un n)) 2 μ := by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          have hcont : Continuous (dxyAux i j (un n)) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
              ((hun_cd n).continuous_iteratedFDeriv (by simp))
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
          have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
          exact (hM0 q hq').trans (le_max_left _ _)
        have hae := weakDeriv_unique hP hlo hlt hdu_mem (hg'_mem i hi' j hj') fun ψ hψ => by
          have h1 := ibp_dxyAux_cyl (i := i) (j := j) hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ
          have h2 := hg'_weak i hi' j hj' ψ hψ
          exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : ((-1 : ℝ) ^ (i + j)) ≠ 0) (h1.symm.trans h2)
        exact integral_congr_ae (by filter_upwards [hae] with q hq; rw [hq])
      rw [heq_sum]; exact hg'_sum
    refine HmCylJ_of_contDiff hP hlo hlt m J (hae_res.1.mul ((hun_cd n).of_le (by simp)))
      (fun q => by show ae (q.1 + P, q.2) * un n (q.1 + P, q.2) = ae q * un n q; rw [hae_per q, hun_per n q.1 q.2]) (by positivity) ?_
    set Su : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
      ∫ q, dxyAux i j (un n) q ^ 2 ∂μ
    have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hterm_le : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (min J (m - i) + 1),
        ∫ q, dxyAux i j (fun p => ae p * un n p) q ^ 2 ∂μ ≤ ((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su := by
      intro i hi_m j hj_m
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
      have hj' : j ≤ min J (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
      have hij : i + j ≤ m := by have := hj'.trans (min_le_right _ _); omega
      have hpt : ∀ q : ℝ × ℝ, dxyAux i j (fun p => ae p * un n p) q ^ 2 ≤
          ((2 : ℝ) ^ (i + j)) * (C_ext * M) ^ 2 *
            ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
              (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (i - a) (j - b) (un n) q ^ 2 := by
        intro q
        rw [dxyAux_mul (hae_res.1.of_le (Nat.cast_le.2 hij)) ((hun_cd n).of_le (by simp)) q]
        let idx := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
        let w : ℕ × ℕ → ℝ := fun p => (i.choose p.1 : ℝ) * (j.choose p.2 : ℝ)
        let fv : ℕ × ℕ → ℝ := fun p => dxyAux p.1 p.2 ae q * dxyAux (i - p.1) (j - p.2) (un n) q
        have hw_sum : ∑ p ∈ idx, w p = (2 : ℝ) ^ (i + j) := by
          dsimp only [idx, w]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
          have h1 : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
          have h2 : ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
          rw [h1, h2, pow_add]
        have hcs : (∑ p ∈ idx, w p * fv p) ^ 2 ≤ (∑ p ∈ idx, w p) * (∑ p ∈ idx, w p * fv p ^ 2) := by
          have := Finset.sum_mul_sq_le_sq_mul_sq idx (fun p => √(w p)) (fun p => √(w p) * fv p)
          have hL : ∑ p ∈ idx, √(w p) * (√(w p) * fv p) = ∑ p ∈ idx, w p * fv p :=
            Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (by dsimp only [w]; positivity)]
          have hR1 : ∑ p ∈ idx, √(w p) ^ 2 = ∑ p ∈ idx, w p :=
            Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by dsimp only [w]; positivity)
          have hR2 : ∑ p ∈ idx, (√(w p) * fv p) ^ 2 = ∑ p ∈ idx, w p * fv p ^ 2 :=
            Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (by dsimp only [w]; positivity)]
          rwa [hL, hR1, hR2] at this
        have hrew : ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b ae q * dxyAux (i - a) (j - b) (un n) q =
            ∑ p ∈ idx, w p * fv p := by
          dsimp only [idx, w, fv]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew]; refine hcs.trans ?_; rw [hw_sum]
        have hR : ∑ p ∈ idx, w p * fv p ^ 2 ≤ (C_ext * M) ^ 2 * ∑ p ∈ idx, w p * dxyAux (i - p.1) (j - p.2) (un n) q ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : p.1 ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
          have hp2 : p.2 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
          have hae_sq : dxyAux p.1 p.2 ae q ^ 2 ≤ (C_ext * M) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hae_dxy_bd p.1 p.2 (by omega) q) 2
          dsimp only [fv]; rw [mul_pow]
          have hw_nn : 0 ≤ w p := by dsimp only [w]; positivity
          calc w p * (dxyAux p.1 p.2 ae q ^ 2 * dxyAux (i - p.1) (j - p.2) (un n) q ^ 2)
              ≤ w p * ((C_ext * M) ^ 2 * dxyAux (i - p.1) (j - p.2) (un n) q ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hae_sq (sq_nonneg _)) hw_nn
            _ = (C_ext * M) ^ 2 * (w p * dxyAux (i - p.1) (j - p.2) (un n) q ^ 2) := by ring
        have hback : ∑ p ∈ idx, w p * dxyAux (i - p.1) (j - p.2) (un n) q ^ 2 =
            ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
              (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (i - a) (j - b) (un n) q ^ 2 := by
          dsimp only [idx, w]; rw [Finset.sum_product]
        rw [hback] at hR
        calc (2 : ℝ) ^ (i + j) * ∑ p ∈ idx, w p * fv p ^ 2
            ≤ (2 : ℝ) ^ (i + j) * ((C_ext * M) ^ 2 *
                ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
                  (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (i - a) (j - b) (un n) q ^ 2) :=
              mul_le_mul_of_nonneg_left hR (by positivity)
          _ = _ := by ring
      have hint_term : ∀ (r s : ℕ), Integrable (fun q => dxyAux r s (un n) q ^ 2) μ := fun r s => by
        let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
        have hcont : Continuous (fun q => dxyAux r s (un n) q ^ 2) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp))).pow 2
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine (integrable_const (max M0 0)).mono' hcont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hint_lhs : Integrable (fun q => dxyAux i j (fun p => ae p * un n p) q ^ 2) μ := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (fun q => dxyAux i j (fun p => ae p * un n p) q ^ 2) :=
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            (((hae_res.1.mul ((hun_cd n).of_le (by simp))).of_le (Nat.cast_le.2 hij)).continuous_iteratedFDeriv le_rfl)).pow 2
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine (integrable_const (max M0 0)).mono' hcont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hint_rhs : Integrable (fun q => ((2 : ℝ) ^ (i + j)) * (C_ext * M) ^ 2 *
          ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (i - a) (j - b) (un n) q ^ 2) μ :=
        (MeasureTheory.integrable_finsetSum _ fun a _ =>
          MeasureTheory.integrable_finsetSum _ fun b _ => (hint_term (i - a) (j - b)).const_mul _).const_mul _
      calc ∫ q, dxyAux i j (fun p => ae p * un n p) q ^ 2 ∂μ
          ≤ ∫ q, ((2 : ℝ) ^ (i + j)) * (C_ext * M) ^ 2 *
              ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
                (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux (i - a) (j - b) (un n) q ^ 2 ∂μ :=
            integral_mono hint_lhs hint_rhs hpt
        _ = ((2 : ℝ) ^ (i + j)) * (C_ext * M) ^ 2 *
              ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
                (i.choose a : ℝ) * (j.choose b : ℝ) * ∫ q, dxyAux (i - a) (j - b) (un n) q ^ 2 ∂μ := by
            rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun a _ =>
              MeasureTheory.integrable_finsetSum _ fun b _ => (hint_term (i - a) (j - b)).const_mul _]
            congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            rw [MeasureTheory.integral_finsetSum _ fun b _ => (hint_term (i - a) (j - b)).const_mul _]
            refine Finset.sum_congr rfl fun b _ => integral_const_mul _ _
        _ ≤ ((2 : ℝ) ^ (i + j)) * (C_ext * M) ^ 2 *
              ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
                (i.choose a : ℝ) * (j.choose b : ℝ) * Su := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_) (by positivity)
            have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
            have hb' : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hi_s : i - a ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
            have hj_s : j - b ∈ Finset.range (min J (m - (i - a)) + 1) := Finset.mem_range.2 (by
              have hJ1 : j ≤ J := hj'.trans (min_le_left _ _)
              have hJ2 : j ≤ m - i := hj'.trans (min_le_right _ _)
              omega)
            exact (Finset.single_le_sum (f := fun j' => ∫ q, dxyAux (i - a) j' (un n) q ^ 2 ∂μ)
              (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hj_s).trans
              (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min J (m - i') + 1),
                ∫ q, dxyAux i' j' (un n) q ^ 2 ∂μ)
                (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hi_s)
        _ = ((2 : ℝ) ^ (i + j)) ^ 2 * (C_ext * M) ^ 2 * Su := by
            have h1 : ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
                (i.choose a : ℝ) * (j.choose b : ℝ) * Su = (2 : ℝ) ^ (i + j) * Su := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              have s1 : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
              have s2 : ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
              rw [s2, ← Finset.sum_mul, s1, pow_add]
            rw [h1]; ring
        _ ≤ ((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su := by
            have hp : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hij
            have hpsq : ((2 : ℝ) ^ (i + j)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) hp 2
            calc ((2 : ℝ) ^ (i + j)) ^ 2 * (C_ext * M) ^ 2 * Su
                ≤ ((2 : ℝ) ^ m) ^ 2 * (C_ext * M) ^ 2 * Su :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpsq (sq_nonneg _)) hSu_nn
              _ = ((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su := by ring
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
            ∫ q, dxyAux i j (fun p => ae p * un n p) q ^ 2 ∂μ
        ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min J (m - i) + 1),
            (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su) := Finset.sum_le_sum fun i hi_m => Finset.sum_le_sum fun j hj_m => hterm_le i hi_m j hj_m
      _ ≤ ((m : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su) := by
          have h1 : ∀ i ∈ Finset.range (m + 1),
              ∑ _j ∈ Finset.range (min J (m - i) + 1), (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su) ≤
                ((m : ℝ) + 1) * (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su) := fun i _ => by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (show min J (m - i) + 1 ≤ m + 1 by omega)
          calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m : ℝ) + 1) * (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su)) := Finset.sum_le_sum h1
            _ = ((m : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ m * C_ext * M) ^ 2 * Su) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) ^ 2 * (((2 : ℝ) ^ m * C_ext * M) ^ 2 * (A + (1 / 2 : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hun_hm_sq (sq_nonneg _)) (sq_nonneg _)
      _ = (C * M * (A + (1 / 2 : ℝ) ^ n)) ^ 2 := by dsimp only [C]; ring
  have hau_int : Integrable (fun q => a q * u q) μ := by
    have hae_int : Integrable (fun q => ae q * u q) μ := by
      refine (hu_int.abs.const_mul (C_ext * M)).mono'
        (hae_res.1.continuous.aestronglyMeasurable.mul hu_int.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h0 : |ae q| ≤ C_ext * M := by simpa [dxyAux_zero_zero] using hae_dxy_bd 0 0 (Nat.zero_le m) q
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    refine hae_int.congr ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    rw [hae_eq q ⟨trivial, hq.2⟩]
  have htend_L1 : Tendsto (fun n => ∫ q, |ae q * un n q - a q * u q| ∂μ) atTop (𝓝 0) := by
    have hvol := cylμ_univ hP hlo hlt
    set V : ℝ := P * (2 * (hi - lo))
    have hV_pos : 0 < V := by positivity
    have h0 : Tendsto (fun n : ℕ => C_ext * M * √V * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).div_const ((m : ℝ) + 2)).const_mul (C_ext * M * √V)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h0
    have hdiff_ae : (fun q => |ae q * un n q - a q * u q|) =ᵐ[μ] fun q => |ae q| * |un n q - g 0 0 q| := by
      have hae_cyl : ∀ᵐ q ∂μ, q ∈ Ioc 0 P ×ˢ cylE lo hi := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      filter_upwards [hae_cyl, hu_ae_g00] with q hq hg0
      rw [← hae_eq q ⟨trivial, hq.2⟩, ← hg0, ← mul_sub, abs_mul]
    rw [integral_congr_ae hdiff_ae]
    have hun_mem : MemLp (un n) 2 μ := by
      obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ Icc (-hi) hi) (hun_cd n).continuous.continuousOn
      refine MemLp.of_bound (hun_cd n).continuous.aestronglyMeasurable (max M0 0) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
        rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      exact (hM0 q hq').trans (le_max_left _ _)
    have hdiff_m := hun_mem.sub (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _))
    have hdiff_int : Integrable (fun q => |un n q - g 0 0 q|) μ := (hdiff_m.integrable one_le_two).abs
    have h1 : ∫ q, |ae q| * |un n q - g 0 0 q| ∂μ ≤ (C_ext * M) * ∫ q, |un n q - g 0 0 q| ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (by
        refine (hdiff_int.const_mul (C_ext * M)).mono'
          (hae_res.1.continuous.abs.aestronglyMeasurable.mul hdiff_int.aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        have h0' : |ae q| ≤ C_ext * M := by simpa [dxyAux_zero_zero] using hae_dxy_bd 0 0 (Nat.zero_le m) q
        exact mul_le_mul_of_nonneg_right h0' (abs_nonneg _)) (hdiff_int.const_mul (C_ext * M)) fun q => by
          have h0' : |ae q| ≤ C_ext * M := by simpa [dxyAux_zero_zero] using hae_dxy_bd 0 0 (Nat.zero_le m) q
          exact mul_le_mul_of_nonneg_right h0' (abs_nonneg _)
    have h2 : ∫ q, |un n q - g 0 0 q| ∂μ ≤ √V * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) := by
      have h1_mem : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
      have hdiff_abs : MemLp (fun q => |un n q - g 0 0 q|) 2 μ := hdiff_m.abs
      have hcs : ∫ q, |un n q - g 0 0 q| ∂μ ≤
          ‖hdiff_abs.toLp (fun q => |un n q - g 0 0 q|)‖ * ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ := by
        have hi : ∫ q, |un n q - g 0 0 q| ∂μ =
            @inner ℝ _ _ (hdiff_abs.toLp (fun q => |un n q - g 0 0 q|)) (h1_mem.toLp (fun _ => (1 : ℝ))) := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hdiff_abs.coeFn_toLp, h1_mem.coeFn_toLp] with q ha hb
          rw [ha, hb, RCLike.inner_apply, conj_trivial, one_mul]
        rw [hi]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hn1 : ‖hdiff_abs.toLp (fun q => |un n q - g 0 0 q|)‖ ≤ (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2) := by
        have hsq : ‖hdiff_abs.toLp (fun q => |un n q - g 0 0 q|)‖ ^ 2 = ∫ q, (un n q - g 0 0 q) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hdiff_abs.coeFn_toLp] with q ha
          rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
        have herr := hun_err n 0 (Nat.zero_le m) 0 (Nat.zero_le _)
        simp only [dxyAux_zero_zero] at herr
        have hsr := Real.sqrt_le_sqrt (show ‖hdiff_abs.toLp (fun q => |un n q - g 0 0 q|)‖ ^ 2 ≤
          ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 by rw [hsq]; exact herr)
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
      have hn2 : ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ = √V := by
        have hsq : ‖h1_mem.toLp (fun _ => (1 : ℝ))‖ ^ 2 = V := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          have heq : ∫ q, @inner ℝ _ _ (h1_mem.toLp (fun _ => (1 : ℝ)) q)
              (h1_mem.toLp (fun _ => (1 : ℝ)) q) ∂μ = ∫ _q, (1 : ℝ) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [h1_mem.coeFn_toLp] with q ha
            rw [ha, real_inner_self_eq_norm_sq]; norm_num
          rw [heq, integral_const, smul_eq_mul, mul_one, Measure.real_def, hvol, ENNReal.toReal_ofReal hV_pos.le]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [hn2, mul_comm] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hn1 (Real.sqrt_nonneg _))
    calc ∫ q, |ae q| * |un n q - g 0 0 q| ∂μ
        ≤ (C_ext * M) * (√V * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2))) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = C_ext * M * √V * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) := by ring
  refine HmCylJ_of_forall_add_pos (by positivity) fun τ hτ => ?_
  have h0 : Tendsto (fun n : ℕ => C * M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C * M)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
  refine HmCylJ_of_tendsto_L1 hP hlo hlt m J (fn := fun n q => ae q * un (n + N₀) q) hau_int
    (htend_L1.comp (tendsto_add_atTop_nat N₀)) fun n => ?_
  have hlt' := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
  exact HmCylJ_mono_A (by positivity) (by nlinarith) (hprod_hm (n + N₀))

/-- `HmCylJ` depends only on `|A|` because the bound uses `A ^ 2`. -/
lemma HmCylJ_abs_iff {P lo hi : ℝ} {m J : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ} :
    HmCylJ P lo hi m J f |A| ↔ HmCylJ P lo hi m J f A := by
  simp only [HmCylJ, sq_abs]

/-- Helper: extract a smooth `P`-periodic approximating sequence for any `u ∈ H^m` (`HmCylJ P lo hi m m u A`). -/
lemma exists_smooth_Hm_approx_seq {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (m : ℕ) {u : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hu : HmCylJ P lo hi m m u A) :
    ∃ un : ℕ → ℝ × ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (un n)) ∧
      (∀ n x y, un n (x + P, y) = un n (x, y)) ∧
      (∀ n, ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ q, dxyAux i j (un n) q ^ 2 ∂(cylμ P lo hi) ≤ (A + (1 / 2 : ℝ) ^ n) ^ 2) ∧
      (∀ n, ∫ q, (un n q - u q) ^ 2 ∂(cylμ P lo hi) ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hu_mem2 := (hu.memLp_two hP hlo hlt hA).1
  rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m m hA] at hu
  obtain ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩ := hu
  have hu_ae_g00 : g 0 0 =ᵐ[μ] u :=
    weakDeriv_unique hP hlo hlt (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)) hu_mem2 fun ψ hψ => by
      simpa [dxyAux_zero_zero] using (hg_weak 0 (Nat.zero_le _) 0 (Nat.zero_le _) ψ hψ).symm
  have hex_un : ∀ n : ℕ, ∃ un : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ un ∧ (∀ x y : ℝ, un (x + P, y) = un (x, y)) ∧
      ∀ i ≤ m, ∀ j ≤ min m (m - i),
        ∫ q, (dxyAux i j un q - g i j q) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun n =>
    exists_smooth_HmJ_approx hP hlo hlt m m hu_int hg_mem hg_weak (by positivity)
  choose un hun_cd hun_per hun_err using hex_un
  refine ⟨un, hun_cd, hun_per, fun n => ?_, fun n => ?_⟩
  · have hmin_eq : ∀ i, min m (m - i) = m - i := fun i => min_eq_right (Nat.sub_le m i)
    have hdiff_hm : HmCylJ P lo hi m m (fun q => un n q - u q) ((1 / 2 : ℝ) ^ n) := by
      rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt m m (by positivity)]
      have hun_mem_all : ∀ i ≤ m, ∀ j ≤ min m (m - i), MemLp (dxyAux i j (un n)) 2 μ := fun i _ j _ => by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (dxyAux i j (un n)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp))
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      refine ⟨((hun_mem_all 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two).sub hu_int,
        fun i j q => dxyAux i j (un n) q - g i j q,
        fun i hi_l j hj_l => (hun_mem_all i hi_l j hj_l).sub (hg_mem i hi_l j hj_l),
        fun i hi_l j hj_l ψ hψ => ?_, ?_⟩
      · have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (dxyAux i j ψ) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            (hψ.1.continuous_iteratedFDeriv (by simp))
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        have hint_m : ∀ f : ℝ × ℝ → ℝ, Integrable f μ → Integrable (fun q => f q * dxyAux i j ψ q) μ := fun f hf => by
          refine (hf.abs.const_mul (max M0 0)).mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
          have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
          rw [Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
          have hle_m : |dxyAux i j ψ q| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 q hq'
          exact mul_le_mul_of_nonneg_left (hle_m.trans (le_max_left _ _)) (abs_nonneg _)
        have h1 : ∫ q, (un n q - u q) * dxyAux i j ψ q ∂μ =
            (∫ q, un n q * dxyAux i j ψ q ∂μ) - ∫ q, u q * dxyAux i j ψ q ∂μ := by
          have hi_a : Integrable (fun q => un n q * dxyAux i j ψ q) μ := by
            have h0 := hint_m _ ((hun_mem_all 0 (Nat.zero_le _) 0 (Nat.zero_le _)).integrable one_le_two)
            simpa only [dxyAux_zero_zero] using h0
          have hi_b := hint_m _ hu_int
          rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
        have h2 : ∫ q, (dxyAux i j (un n) q - g i j q) * ψ q ∂μ =
            (∫ q, dxyAux i j (un n) q * ψ q ∂μ) - ∫ q, g i j q * ψ q ∂μ := by
          have hi_a : Integrable (fun q => dxyAux i j (un n) q * ψ q) μ :=
            (hun_mem_all i hi_l j hj_l).integrable_mul hψ_mem
          have hi_b : Integrable (fun q => g i j q * ψ q) μ :=
            (hg_mem i hi_l j hj_l).integrable_mul hψ_mem
          rw [← integral_sub hi_a hi_b]; congr 1; ext q; ring
        rw [h1, h2, ibp_dxyAux_cyl hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ,
          hg_weak i hi_l j hj_l ψ hψ]; ring
      · calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
                ∫ q, (dxyAux i j (un n) q - g i j q) ^ 2 ∂μ
            ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min m (m - i) + 1),
                ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 :=
              Finset.sum_le_sum fun i hi_m => Finset.sum_le_sum fun j hj_m =>
                hun_err n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)) j
                  (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m))
          _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) := by
              have h1 : ∀ i ∈ Finset.range (m + 1),
                  ∑ _j ∈ Finset.range (min m (m - i) + 1), ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 ≤
                    ((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := fun i _ => by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                exact_mod_cast (show min m (m - i) + 1 ≤ m + 1 by omega)
              calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) :=
                    Finset.sum_le_sum h1
                _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
              have hm1 : (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 ≤ 1 := by
                have hle : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
                nlinarith [show 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) by positivity]
              have heq : ((m : ℝ) + 1) * (((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) =
                  (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
              rw [heq]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ n)]
    have hu_hm' : HmCylJ P lo hi m m u A :=
      (HmCylJ_iff_exists_weakDeriv hP hlo hlt m m hA).2 ⟨hu_int, g, hg_mem, hg_weak, hg_sum⟩
    have hun_hm := HmCylJ_add hP hlo hlt m m hA (by positivity) hu_hm' hdiff_hm
    have hun_eq : (fun q => u q + (un n q - u q)) = un n := by ext q; ring
    rw [hun_eq] at hun_hm
    obtain ⟨_, g', hg'_mem, hg'_weak, hg'_sum⟩ := (HmCylJ_iff_exists_weakDeriv hP hlo hlt m m (by positivity)).1 hun_hm
    simp_rw [hmin_eq] at hg'_sum
    have heq_sum : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ q, dxyAux i j (un n) q ^ 2 ∂μ =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
          ∫ q, g' i j q ^ 2 ∂μ := by
      refine Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
      have hj' : j ≤ min m (m - i) := by rw [hmin_eq]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
      have hdu_mem : MemLp (dxyAux i j (un n)) 2 μ := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (dxyAux i j (un n)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp))
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine MemLp.of_bound hcont.aestronglyMeasurable (max M0 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hae := weakDeriv_unique hP hlo hlt hdu_mem (hg'_mem i hi' j hj') fun ψ hψ => by
        have h1 := ibp_dxyAux_cyl (i := i) (j := j) hP hlo hlt ((hun_cd n).of_le (by simp)) (fun q => hun_per n q.1 q.2) hψ
        have h2 := hg'_weak i hi' j hj' ψ hψ
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : ((-1 : ℝ) ^ (i + j)) ≠ 0) (h1.symm.trans h2)
      exact integral_congr_ae (by filter_upwards [hae] with q hq; rw [hq])
    rw [heq_sum]; exact hg'_sum
  · have hcongr : ∫ q, (un n q - u q) ^ 2 ∂μ = ∫ q, (dxyAux 0 0 (un n) q - g 0 0 q) ^ 2 ∂μ :=
      integral_congr_ae (by filter_upwards [hu_ae_g00] with q hq; rw [dxyAux_zero_zero, hq])
    rw [hcongr]
    exact hun_err n 0 (Nat.zero_le m) 0 (Nat.zero_le _)

/-- **Unified Period-Uniform Sobolev Algebra `H^k × H^m → H^k`** for ALL `k ≤ m` and `4 ≤ m`,
uniform in `P ≥ P₀ > 0`, with NO continuity or periodicity hypotheses on `u, v`! -/
theorem HmCyl_mul_general {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m k : ℕ) (hm : 4 ≤ m) (hk : k ≤ m) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P → ∀ (u v : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      HmCylJ P lo hi k k u A → HmCylJ P lo hi m m v B →
      HmCylJ P lo hi k k (fun q => u q * v q) (C * A * B) := by
  obtain ⟨C_m, hC_m_pos, hSob_m⟩ := norm_iteratedFDeriv_le_Hm_smooth hP₀ hlo hlt m (by omega)
  have hex_Ck : ∃ C_k > 0, ∀ (P : ℝ), P₀ ≤ P → ∀ (u : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ u → (∀ x y : ℝ, u (x + P, y) = u (x, y)) →
      2 ≤ k → ∀ r ≤ k - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDeriv ℝ r u q‖ ≤
          C_k * √(∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            ∫ p, dxyAux i j u p ^ 2 ∂(cylμ P lo hi)) := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨C_k, hC_k_pos, hSob_k⟩ := norm_iteratedFDeriv_le_Hm_smooth hP₀ hlo hlt k hk2
      exact ⟨C_k, hC_k_pos, fun P hP u hu hp _ r hr q hq => hSob_k P hP u hu hp r hr q hq⟩
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ h2 => absurd h2 hk2⟩
  obtain ⟨C_k, hC_k_pos, hSob_k⟩ := hex_Ck
  let C_sob : ℝ := max C_m C_k
  have hC_sob_pos : 0 < C_sob := lt_of_lt_of_le hC_m_pos (le_max_left _ _)
  let C : ℝ := ((k : ℝ) + 1) * (2 : ℝ) ^ k * C_sob
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun P hP_ge u v A B hA hB hu hv => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  obtain ⟨hu_mem2, hu_sq_le⟩ := hu.memLp_two hP hlo hlt hA
  obtain ⟨hv_mem2, hv_sq_le⟩ := hv.memLp_two hP hlo hlt hB
  obtain ⟨un, hun_cd, hun_per, hun_hm, hun_err⟩ := exists_smooth_Hm_approx_seq hP hlo hlt k hA hu
  obtain ⟨vn, hvn_cd, hvn_per, hvn_hm, hvn_err⟩ := exists_smooth_Hm_approx_seq hP hlo hlt m hB hv
  have hmem_cont : ∀ h : ℝ × ℝ → ℝ, Continuous h → MemLp h 2 μ := fun h hc => by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable (max M 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM q hq').trans (le_max_left _ _)
  have hdxy_le_op : ∀ (r s : ℕ) (w : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
      |dxyAux r s w q| ≤ ‖iteratedFDeriv ℝ (r + s) w q‖ := by
    intro r s w q
    dsimp only [dxyAux]; rw [← Real.norm_eq_abs]
    have h1 := (iteratedFDeriv ℝ (r + s) w q).le_opNorm (fun l : Fin (r + s) => if (l : ℕ) < r then (1, 0) else (0, 1))
    have hprod1 : ∏ l : Fin (r + s), ‖if (l : ℕ) < r then ((1 : ℝ), (0 : ℝ)) else (0, 1)‖ = 1 :=
      Finset.prod_eq_one fun l _ => by split_ifs <;> simp [Prod.norm_def]
    rwa [hprod1, mul_one] at h1
  -- For each `n`, prove `HmCylJ P lo hi k k (un n * vn n) (C * (A + (1/2)^n) * (B + (1/2)^n))`!
  have hprod_hm : ∀ n : ℕ,
      HmCylJ P lo hi k k (fun q => un n q * vn n q) (C * (A + (1 / 2 : ℝ) ^ n) * (B + (1 / 2 : ℝ) ^ n)) := by
    intro n
    set An : ℝ := A + (1 / 2 : ℝ) ^ n
    set Bn : ℝ := B + (1 / 2 : ℝ) ^ n
    have hAn_nn : 0 ≤ An := by dsimp only [An]; positivity
    have hBn_nn : 0 ≤ Bn := by dsimp only [Bn]; positivity
    set Su : ℝ := ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j (un n) q ^ 2 ∂μ
    set Sv : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), ∫ q, dxyAux i j (vn n) q ^ 2 ∂μ
    have hSu_le : Su ≤ An ^ 2 := hun_hm n
    have hSv_le : Sv ≤ Bn ^ 2 := hvn_hm n
    have hSu_sr : √Su ≤ An := by have := Real.sqrt_le_sqrt hSu_le; rwa [Real.sqrt_sq hAn_nn] at this
    have hSv_sr : √Sv ≤ Bn := by have := Real.sqrt_le_sqrt hSv_le; rwa [Real.sqrt_sq hBn_nn] at this
    have hSu_term : ∀ a b, a + b ≤ k → ∫ q, dxyAux a b (un n) q ^ 2 ∂μ ≤ Su := fun a b hab => by
      have ha_m : a ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
      have hb_m : b ∈ Finset.range (k - a + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.single_le_sum (f := fun j => ∫ q, dxyAux a j (un n) q ^ 2 ∂μ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hb_m).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j (un n) q ^ 2 ∂μ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) ha_m)
    have hSv_term : ∀ a b, a + b ≤ m → ∫ q, dxyAux a b (vn n) q ^ 2 ∂μ ≤ Sv := fun a b hab => by
      have ha_m : a ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
      have hb_m : b ∈ Finset.range (m - a + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.single_le_sum (f := fun j => ∫ q, dxyAux a j (vn n) q ^ 2 ∂μ)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hb_m).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (m - i + 1), ∫ q, dxyAux i j (vn n) q ^ 2 ∂μ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) ha_m)
    refine HmCylJ_of_contDiff hP hlo hlt k k (((hun_cd n).mul (hvn_cd n)).of_le (by simp))
      (fun q => by show un n (q.1 + P, q.2) * vn n (q.1 + P, q.2) = un n q * vn n q; rw [hun_per n, hvn_per n])
      (by positivity) ?_
    have hmin_k : ∀ i, min k (k - i) = k - i := fun i => min_eq_right (Nat.sub_le k i)
    simp_rw [hmin_k]
    -- Bound each `(i, j)` term with `i + j ≤ k` by `((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2`!
    have hterm_ij : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k - i + 1),
        ∫ q, dxyAux i j (fun p => un n p * vn n p) q ^ 2 ∂μ ≤ ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := by
      intro i hi_m j hj_m
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
      have hj' : j ≤ k - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
      have hij : i + j ≤ k := by omega
      let idx := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
      let w : ℕ × ℕ → ℝ := fun p => (i.choose p.1 : ℝ) * (j.choose p.2 : ℝ)
      have hw_sum : ∑ p ∈ idx, w p = (2 : ℝ) ^ (i + j) := by
        dsimp only [idx, w]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
        have h1 : ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = (2 : ℝ) ^ i := by exact_mod_cast Nat.sum_range_choose i
        have h2 : ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast Nat.sum_range_choose j
        rw [h1, h2, pow_add]
      have hpt : ∀ q : ℝ × ℝ, dxyAux i j (fun p => un n p * vn n p) q ^ 2 ≤
          (2 : ℝ) ^ (i + j) * ∑ p ∈ idx, w p * (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 := by
        intro q
        rw [dxyAux_mul ((hun_cd n).of_le (by simp)) ((hvn_cd n).of_le (by simp)) q]
        let fv : ℕ × ℕ → ℝ := fun p => dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q
        have hrew : ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            (i.choose a : ℝ) * (j.choose b : ℝ) * dxyAux a b (un n) q * dxyAux (i - a) (j - b) (vn n) q =
            ∑ p ∈ idx, w p * fv p := by
          dsimp only [idx, w, fv]; rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hrew, ← hw_sum]
        have := Finset.sum_mul_sq_le_sq_mul_sq idx (fun p => √(w p)) (fun p => √(w p) * fv p)
        have hL : ∑ p ∈ idx, √(w p) * (√(w p) * fv p) = ∑ p ∈ idx, w p * fv p :=
          Finset.sum_congr rfl fun p _ => by rw [← mul_assoc, Real.mul_self_sqrt (by dsimp only [w]; positivity)]
        have hR1 : ∑ p ∈ idx, √(w p) ^ 2 = ∑ p ∈ idx, w p :=
          Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by dsimp only [w]; positivity)
        have hR2 : ∑ p ∈ idx, (√(w p) * fv p) ^ 2 = ∑ p ∈ idx, w p * fv p ^ 2 :=
          Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (by dsimp only [w]; positivity)]
        rwa [hL, hR1, hR2] at this
      have hint_ab : ∀ p ∈ idx, Integrable (fun q => (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2) μ := by
        intro p _
        let e1 : Fin (p.1 + p.2) → ℝ × ℝ := fun l => if (l : ℕ) < p.1 then (1, 0) else (0, 1)
        let e2 : Fin ((i - p.1) + (j - p.2)) → ℝ × ℝ := fun l => if (l : ℕ) < i - p.1 then (1, 0) else (0, 1)
        have hc1 : Continuous (dxyAux p.1 p.2 (un n)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p.1 + p.2) => ℝ × ℝ) ℝ e1).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp))
        have hc2 : Continuous (dxyAux (i - p.1) (j - p.2) (vn n)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin ((i - p.1) + (j - p.2)) => ℝ × ℝ) ℝ e2).continuous.comp
            ((hvn_cd n).continuous_iteratedFDeriv (by simp))
        exact (hmem_cont _ ((hc1.mul hc2).pow 2)).integrable one_le_two
      have hint_lhs : Integrable (fun q => dxyAux i j (fun p => un n p * vn n p) q ^ 2) μ := by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hc : Continuous (dxyAux i j (fun p => un n p * vn n p)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            (((hun_cd n).mul (hvn_cd n)).continuous_iteratedFDeriv (by simp))
        exact (hmem_cont _ (hc.pow 2)).integrable one_le_two
      have hpair_le : ∀ p ∈ idx,
          ∫ q, (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 ∂μ ≤ (C_sob * An * Bn) ^ 2 := by
        intro p hp
        have hp1 : p.1 ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
        have hp2 : p.2 ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).2)
        have hae_cyl : ∀ᵐ q ∂μ, q ∈ (univ : Set ℝ) ×ˢ cylE lo hi := by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
          exact ⟨trivial, hq.2⟩
        by_cases hs : (i - p.1) + (j - p.2) ≤ m - 2
        · -- Case 1: bound `vn` derivative in `L^∞` via `H^m ↪ C^{m-2}`, keep `un` derivative in `L²`!
          have hv_inf : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
              |dxyAux (i - p.1) (j - p.2) (vn n) q| ≤ C_sob * Bn := fun q hq => by
            calc |dxyAux (i - p.1) (j - p.2) (vn n) q|
                ≤ ‖iteratedFDeriv ℝ ((i - p.1) + (j - p.2)) (vn n) q‖ := hdxy_le_op _ _ _ _
              _ ≤ C_m * √Sv := hSob_m P hP_ge (vn n) (hvn_cd n) (hvn_per n) _ hs q hq
              _ ≤ C_sob * Bn := mul_le_mul (le_max_left _ _) hSv_sr (Real.sqrt_nonneg _) hC_sob_pos.le
          have hint_u : Integrable (fun q => dxyAux p.1 p.2 (un n) q ^ 2) μ := by
            let e1 : Fin (p.1 + p.2) → ℝ × ℝ := fun l => if (l : ℕ) < p.1 then (1, 0) else (0, 1)
            have hc1 : Continuous (dxyAux p.1 p.2 (un n)) :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p.1 + p.2) => ℝ × ℝ) ℝ e1).continuous.comp
                ((hun_cd n).continuous_iteratedFDeriv (by simp))
            exact (hmem_cont _ (hc1.pow 2)).integrable one_le_two
          calc ∫ q, (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 ∂μ
              ≤ ∫ q, (C_sob * Bn) ^ 2 * dxyAux p.1 p.2 (un n) q ^ 2 ∂μ := by
                refine integral_mono_ae (hint_ab p hp) (hint_u.const_mul _) ?_
                filter_upwards [hae_cyl] with q hq
                rw [mul_pow, mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_inf q hq) 2
            _ = (C_sob * Bn) ^ 2 * ∫ q, dxyAux p.1 p.2 (un n) q ^ 2 ∂μ := integral_const_mul _ _
            _ ≤ (C_sob * Bn) ^ 2 * Su := mul_le_mul_of_nonneg_left (hSu_term p.1 p.2 (by omega)) (sq_nonneg _)
            _ ≤ (C_sob * Bn) ^ 2 * An ^ 2 := mul_le_mul_of_nonneg_left hSu_le (sq_nonneg _)
            _ = (C_sob * An * Bn) ^ 2 := by ring
        · -- Case 2: `(i - p.1) + (j - p.2) ≥ m - 1`, so `k ≥ 3 ≥ 2` and `p.1 + p.2 ≤ 1 ≤ k - 2`!
          have hk2 : 2 ≤ k := by omega
          have hr : p.1 + p.2 ≤ k - 2 := by omega
          have hu_inf : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
              |dxyAux p.1 p.2 (un n) q| ≤ C_sob * An := fun q hq => by
            calc |dxyAux p.1 p.2 (un n) q|
                ≤ ‖iteratedFDeriv ℝ (p.1 + p.2) (un n) q‖ := hdxy_le_op _ _ _ _
              _ ≤ C_k * √Su := hSob_k P hP_ge (un n) (hun_cd n) (hun_per n) hk2 _ hr q hq
              _ ≤ C_sob * An := mul_le_mul (le_max_right _ _) hSu_sr (Real.sqrt_nonneg _) hC_sob_pos.le
          have hint_v : Integrable (fun q => dxyAux (i - p.1) (j - p.2) (vn n) q ^ 2) μ := by
            let e2 : Fin ((i - p.1) + (j - p.2)) → ℝ × ℝ := fun l => if (l : ℕ) < i - p.1 then (1, 0) else (0, 1)
            have hc2 : Continuous (dxyAux (i - p.1) (j - p.2) (vn n)) :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin ((i - p.1) + (j - p.2)) => ℝ × ℝ) ℝ e2).continuous.comp
                ((hvn_cd n).continuous_iteratedFDeriv (by simp))
            exact (hmem_cont _ (hc2.pow 2)).integrable one_le_two
          calc ∫ q, (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 ∂μ
              ≤ ∫ q, (C_sob * An) ^ 2 * dxyAux (i - p.1) (j - p.2) (vn n) q ^ 2 ∂μ := by
                refine integral_mono_ae (hint_ab p hp) (hint_v.const_mul _) ?_
                filter_upwards [hae_cyl] with q hq
                rw [mul_pow]
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_inf q hq) 2
            _ = (C_sob * An) ^ 2 * ∫ q, dxyAux (i - p.1) (j - p.2) (vn n) q ^ 2 ∂μ := integral_const_mul _ _
            _ ≤ (C_sob * An) ^ 2 * Sv := mul_le_mul_of_nonneg_left (hSv_term (i - p.1) (j - p.2) (by omega)) (sq_nonneg _)
            _ ≤ (C_sob * An) ^ 2 * Bn ^ 2 := mul_le_mul_of_nonneg_left hSv_le (sq_nonneg _)
            _ = (C_sob * An * Bn) ^ 2 := by ring
      calc ∫ q, dxyAux i j (fun p => un n p * vn n p) q ^ 2 ∂μ
          ≤ ∫ q, (2 : ℝ) ^ (i + j) * ∑ p ∈ idx, w p * (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 ∂μ :=
            integral_mono hint_lhs ((MeasureTheory.integrable_finsetSum _ fun p hp => (hint_ab p hp).const_mul _).const_mul _) hpt
        _ = (2 : ℝ) ^ (i + j) * ∑ p ∈ idx, w p * ∫ q, (dxyAux p.1 p.2 (un n) q * dxyAux (i - p.1) (j - p.2) (vn n) q) ^ 2 ∂μ := by
            rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun p hp => (hint_ab p hp).const_mul _]
            congr 1; refine Finset.sum_congr rfl fun p _ => integral_const_mul _ _
        _ ≤ (2 : ℝ) ^ (i + j) * ∑ p ∈ idx, w p * (C_sob * An * Bn) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp =>
              mul_le_mul_of_nonneg_left (hpair_le p hp) (by dsimp only [w]; positivity)) (by positivity)
        _ = ((2 : ℝ) ^ (i + j)) ^ 2 * (C_sob * An * Bn) ^ 2 := by rw [← Finset.sum_mul, hw_sum]; ring
        _ ≤ ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := by
            have hp : ((2 : ℝ) ^ (i + j)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij) 2
            calc ((2 : ℝ) ^ (i + j)) ^ 2 * (C_sob * An * Bn) ^ 2
                ≤ ((2 : ℝ) ^ k) ^ 2 * (C_sob * An * Bn) ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
              _ = ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := by ring
    calc ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
            ∫ q, dxyAux i j (fun p => un n p * vn n p) q ^ 2 ∂μ
        ≤ ∑ i ∈ Finset.range (k + 1), ∑ _j ∈ Finset.range (k - i + 1), ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 :=
          Finset.sum_le_sum fun i hi_m => Finset.sum_le_sum fun j hj_m => hterm_ij i hi_m j hj_m
      _ ≤ ((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := by
          have h1 : ∀ i ∈ Finset.range (k + 1),
              ∑ _j ∈ Finset.range (k - i + 1), ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 ≤
                ((k : ℝ) + 1) * ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := fun i _ => by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast (show k - i + 1 ≤ k + 1 by omega)
          calc _ ≤ ∑ _i ∈ Finset.range (k + 1), (((k : ℝ) + 1) * ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2) :=
                Finset.sum_le_sum h1
            _ = ((k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ k * C_sob * An * Bn) ^ 2 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ = (C * An * Bn) ^ 2 := by dsimp only [C]; ring
  -- Show `un n * vn n → u * v` in `L¹(μ)` using Cauchy–Schwarz (`|u_n v_n - u v| ≤ |u_n - u| |v_n| + |u| |v_n - v|`)!
  have huv_int : Integrable (fun q => u q * v q) μ := hu_mem2.integrable_mul hv_mem2
  have hcs_L1 : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
      ∫ q, |f₁ q * f₂ q| ∂μ ≤ √(∫ q, f₁ q ^ 2 ∂μ) * √(∫ q, f₂ q ^ 2 ∂μ) := by
    intro f₁ f₂ hf₁ hf₂
    have ha1 : MemLp (fun q => |f₁ q|) 2 μ := hf₁.abs
    have ha2 : MemLp (fun q => |f₂ q|) 2 μ := hf₂.abs
    have h1 : ∫ q, |f₁ q * f₂ q| ∂μ = @inner ℝ _ _ (ha1.toLp (fun q => |f₁ q|)) (ha2.toLp (fun q => |f₂ q|)) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ha1.coeFn_toLp, ha2.coeFn_toLp] with q h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
    have hn : ∀ {f : ℝ × ℝ → ℝ} (hf : MemLp (fun q => |f q|) 2 μ),
        ‖hf.toLp (fun q => |f q|)‖ = √(∫ q, f q ^ 2 ∂μ) := fun {f} hf => by
      have hsq : ‖hf.toLp (fun q => |f q|)‖ ^ 2 = ∫ q, f q ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with q ha
        rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [h1, ← hn ha1, ← hn ha2]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have htend_L1 : Tendsto (fun n => ∫ q, |un n q * vn n q - u q * v q| ∂μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) * (B + 1) +
        A * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2))) atTop (𝓝 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using ((ht.div_const ((k : ℝ) + 2)).mul_const (B + 1)).add ((ht.div_const ((m : ℝ) + 2)).const_mul A)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h0
    have hun_m : MemLp (un n) 2 μ := hmem_cont (un n) (hun_cd n).continuous
    have hvn_m : MemLp (vn n) 2 μ := hmem_cont (vn n) (hvn_cd n).continuous
    have hi1 : Integrable (fun q => |(un n q - u q) * vn n q|) μ := ((hun_m.sub hu_mem2).integrable_mul hvn_m).abs
    have hi2 : Integrable (fun q => |u q * (vn n q - v q)|) μ := (hu_mem2.integrable_mul (hvn_m.sub hv_mem2)).abs
    have htri : ∫ q, |un n q * vn n q - u q * v q| ∂μ ≤
        (∫ q, |(un n q - u q) * vn n q| ∂μ) + (∫ q, |u q * (vn n q - v q)| ∂μ) := by
      rw [← integral_add hi1 hi2]
      refine integral_mono (((hun_m.integrable_mul hvn_m).sub huv_int).abs) (hi1.add hi2) fun q => ?_
      have heq : un n q * vn n q - u q * v q = (un n q - u q) * vn n q + u q * (vn n q - v q) := by ring
      rw [heq]; exact abs_add_le _ _
    have hvn_sq : ∫ q, vn n q ^ 2 ∂μ ≤ (B + 1) ^ 2 := by
      have h00 : ∫ q, dxyAux 0 0 (vn n) q ^ 2 ∂μ ≤ (B + (1 / 2 : ℝ) ^ n) ^ 2 := by
        have hs1 := Finset.single_le_sum (s := Finset.range (m - 0 + 1)) (f := fun j => ∫ q, dxyAux 0 j (vn n) q ^ 2 ∂μ)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.zero_lt_succ (m - 0)))
        have hs2 := Finset.single_le_sum (s := Finset.range (m + 1))
          (f := fun i => ∑ j ∈ Finset.range (m - i + 1), ∫ q, dxyAux i j (vn n) q ^ 2 ∂μ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.zero_lt_succ m))
        exact (hs1.trans hs2).trans (hvn_hm n)
      simp only [dxyAux_zero_zero] at h00
      have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact h00.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have ht1 : ∫ q, |(un n q - u q) * vn n q| ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((k : ℝ) + 2)) * (B + 1) := by
      refine (hcs_L1 (hun_m.sub hu_mem2) hvn_m).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
      · have hsr := Real.sqrt_le_sqrt (hun_err n); rwa [Real.sqrt_sq (by positivity)] at hsr
      · have hsr := Real.sqrt_le_sqrt hvn_sq; rwa [Real.sqrt_sq (by positivity)] at hsr
    have ht2 : ∫ q, |u q * (vn n q - v q)| ∂μ ≤ A * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) := by
      refine (hcs_L1 hu_mem2 (hvn_m.sub hv_mem2)).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hA)
      · have hsr := Real.sqrt_le_sqrt hu_sq_le; rwa [Real.sqrt_sq hA] at hsr
      · have hsr := Real.sqrt_le_sqrt (hvn_err n); rwa [Real.sqrt_sq (by positivity)] at hsr
    linarith
  refine HmCylJ_of_forall_add_pos (by positivity) fun τ hτ => ?_
  have h0 : Tendsto (fun n : ℕ => C * (A + (1 / 2 : ℝ) ^ n) * (B + (1 / 2 : ℝ) ^ n) - C * A * B) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := ((tendsto_const_nhds (x := A)).add ht).mul ((tendsto_const_nhds (x := B)).add ht)
    simpa [mul_assoc, sub_self] using (h1.const_mul C).sub (tendsto_const_nhds (x := C * A * B))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
  refine HmCylJ_of_tendsto_L1 hP hlo hlt k k (fn := fun n q => un (n + N₀) q * vn (n + N₀) q) huv_int
    (htend_L1.comp (tendsto_add_atTop_nat N₀)) fun n => ?_
  have hlt' := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hnn : 0 ≤ C * (A + (1 / 2 : ℝ) ^ (n + N₀)) * (B + (1 / 2 : ℝ) ^ (n + N₀)) - C * A * B := by
    have h1 : A * B ≤ (A + (1 / 2 : ℝ) ^ (n + N₀)) * (B + (1 / 2 : ℝ) ^ (n + N₀)) :=
      mul_le_mul (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + N₀) by positivity])
        (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + N₀) by positivity]) hB (by positivity)
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt'
  exact HmCylJ_mono_A (by positivity) (by linarith) (hprod_hm (n + N₀))

/-! ### Section 3: Inductive Composition Multiplication `HmCyl_comp_mul` & Taylor `Φ` Bounds -/

/-- Helper: for globally `C^{k+1}` `P`-periodic `F`, `‖F‖_{H^{k+1}} ≤ ‖F‖_{L²} + ‖∂_x F‖_{H^k} + ‖∂_y F‖_{H^k}`. -/
lemma HmCyl_succ_of_partials {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (k : ℕ) {F : ℝ × ℝ → ℝ} (hF_cd : ContDiff ℝ (k + 1 : ℕ) F)
    (hF_per : ∀ q : ℝ × ℝ, F (q.1 + P, q.2) = F q)
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hL2 : ∫ q, F q ^ 2 ∂(cylμ P lo hi) ≤ B₀ ^ 2)
    (hFx : HmCylJ P lo hi k k (dxyAux 1 0 F) B₁)
    (hFy : HmCylJ P lo hi k k (dxyAux 0 1 F) B₂) :
    HmCylJ P lo hi (k + 1) (k + 1) F (B₀ + B₁ + B₂) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hdxy_per : ∀ r s : ℕ, ∀ q : ℝ × ℝ, dxyAux r s F (q.1 + P, q.2) = dxyAux r s F q := by
    intro r s q
    dsimp only [dxyAux]
    have hshift : (fun w : ℝ × ℝ => F (w + (P, 0))) = F := by
      ext w; change F (w.1 + P, w.2 + 0) = F w; rw [add_zero]; exact hF_per w
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := r + s) (f := F) (P, (0 : ℝ)) q
    rw [hshift] at h1
    simpa [Prod.add_def, add_zero] using congrArg (fun M => M (fun l => if (l : ℕ) < r then (1, 0) else (0, 1))) h1.symm
  have hdxy_cd : ∀ {r s : ℕ}, r + s ≤ 1 → ContDiff ℝ (k : ℕ) (dxyAux r s F) := by
    intro r s hrs
    let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
    have hfd : ContDiff ℝ (k : ℕ) (iteratedFDeriv ℝ (r + s) F) :=
      contDiff_iff_contDiffAt.2 fun p =>
        (contDiff_iff_contDiffAt.1 hF_cd p).iteratedFDeriv_right (m := (k : ℕ)) (i := r + s) (by norm_cast; omega)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).contDiff.comp hfd
  have hmem_cont : ∀ h : ℝ × ℝ → ℝ, Continuous h → MemLp h 2 μ := fun h hc => by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable (max M 0) ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
    have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
      rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM q hq').trans (le_max_left _ _)
  -- Extract exact `dxyAux` square sums for `dxyAux 1 0 F` and `dxyAux 0 1 F`!
  have hsum_of_Hm : ∀ {w : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ (k : ℕ) w →
      (∀ q, w (q.1 + P, q.2) = w q) → HmCylJ P lo hi k k w B →
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j w q ^ 2 ∂μ ≤ B ^ 2 := by
    intro w B hB hw_cd hw_per hw_hm
    obtain ⟨_, g, hg_mem, hg_weak, hg_sum⟩ := (HmCylJ_iff_exists_weakDeriv hP hlo hlt k k hB).1 hw_hm
    have hmin : ∀ i, min k (k - i) = k - i := fun i => min_eq_right (Nat.sub_le k i)
    simp_rw [hmin] at hg_sum
    have heq : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j w q ^ 2 ∂μ =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, g i j q ^ 2 ∂μ := by
      refine Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
      have hj' : j ≤ min k (k - i) := by rw [hmin]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
      have hij : i + j ≤ k := by have := hj'.trans (min_le_right _ _); omega
      let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
      have hc : Continuous (dxyAux i j w) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
          ((hw_cd.of_le (Nat.cast_le.2 hij)).continuous_iteratedFDeriv le_rfl)
      have hae := weakDeriv_unique hP hlo hlt (hmem_cont _ hc) (hg_mem i hi' j hj') fun ψ hψ => by
        have h1 := ibp_dxyAux_cyl (i := i) (j := j) hP hlo hlt (hw_cd.of_le (Nat.cast_le.2 hij)) hw_per hψ
        have h2 := hg_weak i hi' j hj' ψ hψ
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num) : ((-1 : ℝ) ^ (i + j)) ≠ 0) (h1.symm.trans h2)
      exact integral_congr_ae (by filter_upwards [hae] with q hq; rw [hq])
    rw [heq]; exact hg_sum
  have hS1 := hsum_of_Hm hB₁ (hdxy_cd (by omega)) (hdxy_per 1 0) hFx
  have hS2 := hsum_of_Hm hB₂ (hdxy_cd (by omega)) (hdxy_per 0 1) hFy
  refine HmCylJ_of_contDiff hP hlo hlt (k + 1) (k + 1) hF_cd hF_per (by positivity) ?_
  have hmin1 : ∀ i, min (k + 1) (k + 1 - i) = k + 1 - i := fun i => min_eq_right (Nat.sub_le (k + 1) i)
  simp_rw [hmin1]
  rw [Finset.sum_range_succ' (f := fun i => ∑ j ∈ Finset.range (k + 1 - i + 1), ∫ q, dxyAux i j F q ^ 2 ∂μ)]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
  rw [Finset.sum_range_succ' (f := fun j => ∫ q, dxyAux 0 j F q ^ 2 ∂μ)]
  have h00 : ∫ q, dxyAux 0 0 F q ^ 2 ∂μ ≤ B₀ ^ 2 := by simpa only [dxyAux_zero_zero] using hL2
  have h0j : ∑ j ∈ Finset.range (k + 1), ∫ q, dxyAux 0 (j + 1) F q ^ 2 ∂μ ≤ B₂ ^ 2 := by
    have heq : ∑ j ∈ Finset.range (k + 1), ∫ q, dxyAux 0 (j + 1) F q ^ 2 ∂μ =
        ∑ j ∈ Finset.range (k - 0 + 1), ∫ q, dxyAux 0 j (dxyAux 0 1 F) q ^ 2 ∂μ := by
      simp only [Nat.sub_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [dxyAux_dxyAux (a := 0) (b := j) (i := 0) (j := 1) (hF_cd.of_le (Nat.cast_le.2 (by omega))) q, Nat.zero_add]
    rw [heq]
    exact (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j (dxyAux 0 1 F) q ^ 2 ∂μ)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.zero_lt_succ k))).trans hS2
  have hij : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux (i + 1) j F q ^ 2 ∂μ ≤ B₁ ^ 2 := by
    have heq : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux (i + 1) j F q ^ 2 ∂μ =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), ∫ q, dxyAux i j (dxyAux 1 0 F) q ^ 2 ∂μ := by
      refine Finset.sum_congr rfl fun i hi_m => Finset.sum_congr rfl fun j hj_m => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
      have hj' : j ≤ k - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_m)
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [dxyAux_dxyAux (a := i) (b := j) (i := 1) (j := 0) (hF_cd.of_le (Nat.cast_le.2 (by omega))) q]; simp only [Nat.add_zero]
    rw [heq]; exact hS1
  nlinarith

/-- Helper: directional derivative `p ↦ fderiv ℝ Ψ p v` of a `C^{k+1}` function `Ψ : ℝ × ℝ → ℝ`
with `‖v‖ = 1` is `C^k`, inherits the same `C^k` derivative bound `M`, and preserves `P`-periodicity. -/
lemma fderiv_dir_contDiff_and_bound {k : ℕ} {Ψ : ℝ × ℝ → ℝ} {M : ℝ}
    (hΨ_cd : ContDiff ℝ (k + 1 : ℕ) Ψ) (hΨ_bd : ∀ r ≤ k + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ M)
    (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    ContDiff ℝ (k : ℕ) (fun p => fderiv ℝ Ψ p v) ∧
    (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun q => fderiv ℝ Ψ q v) p‖ ≤ M) ∧
    (∀ (P : ℝ), (∀ x y : ℝ, Ψ (x + P, y) = Ψ (x, y)) →
      ∀ x y : ℝ, fderiv ℝ Ψ (x + P, y) v = fderiv ℝ Ψ (x, y) v) := by
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfd_cd : ContDiff ℝ (k : ℕ) (fderiv ℝ Ψ) :=
    contDiff_iff_contDiffAt.2 fun p =>
      (contDiff_iff_contDiffAt.1 hΨ_cd p).fderiv_right (m := (k : ℕ)) (by norm_cast)
  refine ⟨ev.contDiff.comp hfd_cd, fun r hr p => ?_, fun P hper x y => ?_⟩
  · have hcomp : iteratedFDeriv ℝ r (⇑ev ∘ fderiv ℝ Ψ) p =
        ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ Ψ) p) :=
      ev.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hr)).contDiffAt) le_rfl
    rw [show (fun q => fderiv ℝ Ψ q v) = ⇑ev ∘ fderiv ℝ Ψ from rfl, hcomp]
    have h1 : ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ Ψ) p)‖ ≤
        ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ Ψ) p‖ := ev.norm_compContinuousMultilinearMap_le _
    have hev_le : ‖ev‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      simpa [ev, one_mul] using (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L)))
    have hnorm_fd : ‖iteratedFDeriv ℝ r (fderiv ℝ Ψ) p‖ = ‖iteratedFDeriv ℝ (r + 1) Ψ p‖ :=
      norm_iteratedFDeriv_fderiv
    rw [hnorm_fd] at h1
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hΨ_bd (r + 1) (by omega) p)
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ Ψ) p)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ (r + 1) Ψ p‖ := h1
      _ ≤ 1 * M := mul_le_mul hev_le (hΨ_bd (r + 1) (by omega) p) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · have hshift : (fun w : ℝ × ℝ => Ψ (w + (P, 0))) = Ψ := by
      ext w; change Ψ (w.1 + P, w.2 + 0) = Ψ w; rw [add_zero]; exact hper w.1 w.2
    have h1 : fderiv ℝ (fun w => Ψ (w + (P, (0 : ℝ)))) (x, y) = fderiv ℝ Ψ ((x, y) + (P, (0 : ℝ))) :=
      fderiv_comp_add_right (𝕜 := ℝ) (f := Ψ) (P, (0 : ℝ))
    rw [hshift] at h1
    simpa [Prod.add_def, add_zero] using congrArg (fun L => L v) h1.symm

/-- **Inductive Period-Uniform Composition Multiplication Bound `HmCyl_comp_mul`:**
for `m ≥ 5`, `k ≤ m`, `R ≥ 0`, `P ≥ P₀ > 0`, `P`-periodic `Ψ ∈ C^k` with `‖D^r Ψ‖ ≤ M`,
`P`-periodic `Z ∈ C^k(ℝ × E)` with `‖D^r Z‖ ≤ R`, `h ∈ H^m` with `‖h‖_{H^m} ≤ R`, and
`u ∈ H^k` with `‖u‖_{H^k} ≤ A`:
`‖q ↦ Ψ (q.1, q.2 + Z q + h q) * u q‖_{H^k} ≤ C * M * A`, with `C` completely independent of `P`! -/
theorem HmCyl_comp_mul {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m : ℕ) (hm : 5 ≤ m) :
    ∀ k ≤ m, ∀ (R : ℝ), 0 ≤ R →
      ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P →
        ∀ (Ψ Z h u : ℝ × ℝ → ℝ) (M A : ℝ), 0 ≤ M → 0 ≤ A →
          ContDiff ℝ (k : ℕ) Ψ →
          (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ p‖ ≤ M) →
          (∀ x y : ℝ, Ψ (x + P, y) = Ψ (x, y)) →
          ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
          (∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
            ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
          (∀ x y : ℝ, Z (x + P, y) = Z (x, y)) →
          HmCylJ P lo hi m m h R →
          HmCylJ P lo hi k k u A →
          HmCylJ P lo hi k k (fun q => Ψ (q.1, q.2 + Z q + h q) * u q) (C * M * A) := by
  intro k
  induction k with
  | zero =>
    intro _ R hR
    refine ⟨1, zero_lt_one, fun P hP_ge Ψ Z h u M A hM hA hΨ_cd hΨ_bd _ hZ_cd hZ_bd _ hh hu => ?_⟩
    have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
    let μ := cylμ P lo hi
    have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
    obtain ⟨hu_mem, hu_sq⟩ := hu.memLp_two hP hlo hlt hA
    let Ze := StripExt.stripExtOp lo hi hlo hlt 0 Z
    have hZe_cont : Continuous Ze := by
      obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 0
      exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
    have hΨ_le : ∀ p : ℝ × ℝ, |Ψ p| ≤ M := fun p => by
      have h0 := hΨ_bd 0 le_rfl p
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    have hmap_am : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, q.2 + Z q + h q)) μ := by
      have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, q.2 + Ze q + h q)) μ :=
        continuous_fst.aestronglyMeasurable.prodMk
          ((continuous_snd.aestronglyMeasurable.add hZe_cont.aestronglyMeasurable).add hh.1.aestronglyMeasurable)
      refine h1.congr ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt 0 Z hq.2]
    have hF_meas : AEStronglyMeasurable (fun q => Ψ (q.1, q.2 + Z q + h q) * u q) μ :=
      (hΨ_cd.continuous.comp_aestronglyMeasurable hmap_am).mul hu_mem.aestronglyMeasurable
    have hF_mem : MemLp (fun q => Ψ (q.1, q.2 + Z q + h q) * u q) 2 μ :=
      (hu_mem.norm.const_mul M).mono' hF_meas (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hΨ_le _) (abs_nonneg _))
    rw [HmCylJ_iff_exists_weakDeriv hP hlo hlt 0 0 (by positivity)]
    refine ⟨hF_mem.integrable one_le_two, fun _ _ => fun q => Ψ (q.1, q.2 + Z q + h q) * u q,
      fun _ _ _ _ => hF_mem, fun i hi_l j hj_l ψ _ => ?_, ?_⟩
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi_l
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (hj_l.trans (min_le_left _ _))
      subst hi0; subst hj0; simp [dxyAux_zero_zero]
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, one_mul, Nat.sub_zero, min_self]
      have hsq_int_u : Integrable (fun q => u q ^ 2) μ :=
        (memLp_two_iff_integrable_sq hu_mem.aestronglyMeasurable).1 hu_mem
      have hsq_int_F : Integrable (fun q => (Ψ (q.1, q.2 + Z q + h q) * u q) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hF_mem.aestronglyMeasurable).1 hF_mem
      calc ∫ q, (Ψ (q.1, q.2 + Z q + h q) * u q) ^ 2 ∂μ
          ≤ ∫ q, M ^ 2 * u q ^ 2 ∂μ := integral_mono hsq_int_F (hsq_int_u.const_mul _) fun q => by
            rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_le _) 2
        _ = M ^ 2 * ∫ q, u q ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ M ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hu_sq (sq_nonneg M)
        _ = (M * A) ^ 2 := by ring
  | succ k ihk =>
    intro hk1 R hR
    obtain ⟨Ck, hCk_pos, hIH⟩ := ihk (by omega) (R + 1) (by linarith)
    obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (k + 1)
    obtain ⟨C_mulCm, hC_mulCm_pos, hMulCm⟩ := HmCylJ_mul_of_Cm hlo hlt k k
    -- Unified Sobolev algebra constant for `∂h_n * u_n` in `H^k`!
    have hex_Calg : ∃ C_alg > 0, ∀ (P : ℝ), P₀ ≤ P →
        ∀ (dh u' : ℝ × ℝ → ℝ) (B' A' : ℝ), 0 ≤ B' → 0 ≤ A' →
          HmCylJ P lo hi (m - 1) (m - 1) dh B' →
          HmCylJ P lo hi (k + 1) (k + 1) u' A' →
          HmCylJ P lo hi k k (fun q => dh q * u' q) (C_alg * B' * A') := by
      by_cases hkm : k + 1 = m
      · obtain ⟨C_a, hC_a_pos, hAlg⟩ := HmCyl_mul_general hlo hlt hP₀ m k (by omega) (by omega)
        refine ⟨C_a, hC_a_pos, fun P hP_ge dh u' B' A' hB' hA' hdh hu' => ?_⟩
        have hkm1 : m - 1 = k := by omega
        rw [hkm1] at hdh; rw [hkm] at hu'
        exact hAlg P hP_ge dh u' B' A' hB' hA' hdh hu'
      · obtain ⟨C_a, hC_a_pos, hAlg⟩ := HmCyl_mul_general hlo hlt hP₀ (m - 1) k (by omega) (by omega)
        refine ⟨C_a, hC_a_pos, fun P hP_ge dh u' B' A' hB' hA' hdh hu' => ?_⟩
        have hu'_k : HmCylJ P lo hi k k u' A' := HmCylJ_mono_mJ (Nat.le_succ k) (Nat.le_succ k) hu'
        have h1 := hAlg P hP_ge u' dh A' B' hA' hB' hu'_k hdh
        have hcomm : (fun q => u' q * dh q) = fun q => dh q * u' q := by ext q; ring
        rw [hcomm] at h1
        have heqC : C_a * A' * B' = C_a * B' * A' := by ring
        rwa [heqC] at h1
    obtain ⟨C_alg, hC_alg_pos, hAlg_dh⟩ := hex_Calg
    let K_part : ℝ := Ck * (2 + C_mulCm * C_ext * R + C_alg * (R + 1))
    let C : ℝ := 1 + 2 * K_part
    have hC_pos : 0 < C := by dsimp only [C, K_part]; positivity
    refine ⟨C, hC_pos, fun P hP_ge Ψ Z h u M A hM hA hΨ_cd hΨ_bd hΨ_per hZ_cd hZ_bd hZ_per hh hu => ?_⟩
    have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
    let μ := cylμ P lo hi
    have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
    let Ze := StripExt.stripExtOp lo hi hlo hlt (k + 1) Z
    have hZe_res := hExt Z R hR hZ_cd hZ_bd
    have hZe_per : ∀ q : ℝ × ℝ, Ze (q.1 + P, q.2) = Ze q := fun q =>
      StripExt.stripExtOp_perX hlo hlt (k + 1) P (fun p => hZ_per p.1 p.2) q
    have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi, Ze q = Z q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hlo hlt (k + 1) Z hq.2
    have hΨ_le : ∀ p : ℝ × ℝ, |Ψ p| ≤ M := fun p => by
      have h0 := hΨ_bd 0 (Nat.zero_le _) p
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    -- Directional derivatives `Ψ_x`, `Ψ_y` (smooth `C^k`, bounded by `M`, `P`-periodic!)
    let Ψ_x : ℝ × ℝ → ℝ := fun p => fderiv ℝ Ψ p (1, 0)
    let Ψ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ Ψ p (0, 1)
    have hΨx_info := fderiv_dir_contDiff_and_bound hΨ_cd hΨ_bd (1, 0) (by simp [Prod.norm_def])
    have hΨy_info := fderiv_dir_contDiff_and_bound hΨ_cd hΨ_bd (0, 1) (by simp [Prod.norm_def])
    -- `dxyAux 1 0 Ze` and `dxyAux 0 1 Ze` are `C^k`, bounded by `C_ext * R`, `P`-periodic!
    have hZex_info : ContDiff ℝ (k : ℕ) (dxyAux 1 0 Ze) ∧
        (∀ r ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r (dxyAux 1 0 Ze) q‖ ≤ C_ext * R) ∧
        (∀ x y : ℝ, dxyAux 1 0 Ze (x + P, y) = dxyAux 1 0 Ze (x, y)) := by
      have heq : dxyAux 1 0 Ze = fun q => fderiv ℝ Ze q (1, 0) := funext fun q => by
        have h1 := dxyAux_succ_left (i := 0) (j := 0) (hZe_res.1.of_le (by norm_cast; omega)) q
        simp only [dxyAux_zero_zero] at h1
        have h2 : HasDerivAt (fun x => Ze (x, q.2)) (fderiv ℝ Ze q (1, 0)) q.1 := by
          simpa [Function.comp_def] using (hZe_res.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
            ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
        rw [h1, h2.deriv]
      rw [heq]
      have hinfo := fderiv_dir_contDiff_and_bound hZe_res.1 hZe_res.2 (1, 0) (by simp [Prod.norm_def])
      exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2 P (fun x y => hZe_per (x, y))⟩
    have hZey_info : ContDiff ℝ (k : ℕ) (dxyAux 0 1 Ze) ∧
        (∀ r ≤ k, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ r (dxyAux 0 1 Ze) q‖ ≤ C_ext * R) ∧
        (∀ x y : ℝ, dxyAux 0 1 Ze (x + P, y) = dxyAux 0 1 Ze (x, y)) := by
      have heq : dxyAux 0 1 Ze = fun q => fderiv ℝ Ze q (0, 1) := funext fun q => by
        have h1 := dxyAux_succ_y (i := 0) (j := 0) (hZe_res.1.of_le (by norm_cast; omega)) q
        simp only [dxyAux_zero_zero] at h1
        have h2 : HasDerivAt (fun y => Ze (q.1, y)) (fderiv ℝ Ze q (0, 1)) q.2 := by
          simpa [Function.comp_def] using (hZe_res.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
            ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
        rw [h1, h2.deriv]
      rw [heq]
      have hinfo := fderiv_dir_contDiff_and_bound hZe_res.1 hZe_res.2 (0, 1) (by simp [Prod.norm_def])
      exact ⟨hinfo.1, hinfo.2.1, hinfo.2.2 P (fun x y => hZe_per (x, y))⟩
    -- Smooth approximating sequences `hn → h` in `H^m`, `un → u` in `H^{k+1}`!
    obtain ⟨hn, hhn_cd, hhn_per, hhn_hm, hhn_err⟩ := exists_smooth_Hm_approx_seq hP hlo hlt m hR hh
    obtain ⟨un, hun_cd, hun_per, hun_hm, hun_err⟩ := exists_smooth_Hm_approx_seq hP hlo hlt (k + 1) hA hu
    -- Bound each smooth approximant `Fn n q := Ψ (q.1, q.2 + Ze q + hn n q) * un n q` in `H^{k+1}`!
    have hFn_hm : ∀ n : ℕ,
        HmCylJ P lo hi (k + 1) (k + 1) (fun q => Ψ (q.1, q.2 + Ze q + hn n q) * un n q)
          (C * M * (A + (1 / 2 : ℝ) ^ n)) := by
      intro n
      set An : ℝ := A + (1 / 2 : ℝ) ^ n
      have hAn_nn : 0 ≤ An := by dsimp only [An]; positivity
      have hpow_le1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.2 + Ze q + hn n q)
      let Fn : ℝ × ℝ → ℝ := fun q => Ψ (φ q) * un n q
      have hφ_cd : ContDiff ℝ (k + 1 : ℕ) φ :=
        contDiff_fst.prodMk ((contDiff_snd.add hZe_res.1).add ((hhn_cd n).of_le (by simp)))
      have hFn_cd : ContDiff ℝ (k + 1 : ℕ) Fn := (hΨ_cd.comp hφ_cd).mul ((hun_cd n).of_le (by simp))
      have hFn_per : ∀ q : ℝ × ℝ, Fn (q.1 + P, q.2) = Fn q := fun q => by
        dsimp only [Fn, φ]; rw [hZe_per q, hhn_per n q.1 q.2, hΨ_per, hun_per n q.1 q.2]
      have hZ_k_cd : ContDiffOn ℝ (k : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) :=
        hZ_cd.of_le (Nat.cast_le.2 (Nat.le_succ k))
      have hZ_k_bd : ∀ r ≤ k, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R + 1 :=
        fun r hr q hq => (hZ_bd r (by omega) q hq).trans (by linarith)
      have hhn_R1 : HmCylJ P lo hi m m (hn n) (R + 1) := by
        refine HmCylJ_of_contDiff hP hlo hlt m m ((hhn_cd n).of_le (by simp))
          (fun q => hhn_per n q.1 q.2) (by linarith) ?_
        have hmin : ∀ i, min m (m - i) = m - i := fun i => min_eq_right (Nat.sub_le m i)
        simp_rw [hmin]
        exact (hhn_hm n).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have hun_An : HmCylJ P lo hi (k + 1) (k + 1) (un n) An := by
        refine HmCylJ_of_contDiff hP hlo hlt (k + 1) (k + 1) ((hun_cd n).of_le (by simp))
          (fun q => hun_per n q.1 q.2) hAn_nn ?_
        have hmin : ∀ i, min (k + 1) (k + 1 - i) = k + 1 - i := fun i => min_eq_right (Nat.sub_le (k + 1) i)
        simp_rw [hmin]; exact hun_hm n
      -- Helper: first partial derivative of a smooth `P`-periodic function drops `H^{r+1}` to `H^r` with same norm!
      have hpart_Hm : ∀ {r : ℕ} {w : ℝ × ℝ → ℝ} {B : ℝ}, 0 ≤ B → ContDiff ℝ ∞ w →
          (∀ x y, w (x + P, y) = w (x, y)) →
          (∑ i ∈ Finset.range (r + 1 + 1), ∑ j ∈ Finset.range (r + 1 - i + 1), ∫ q, dxyAux i j w q ^ 2 ∂μ ≤ B ^ 2) →
          HmCylJ P lo hi r r (dxyAux 1 0 w) B ∧ HmCylJ P lo hi r r (dxyAux 0 1 w) B := by
        intro r w B hB hw_cd hw_per hw_sum
        have hdxy_cd_inf : ∀ a b : ℕ, ContDiff ℝ ∞ (dxyAux a b w) := fun a b => by
          let e : Fin (a + b) → ℝ × ℝ := fun l => if (l : ℕ) < a then (1, 0) else (0, 1)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) => ℝ × ℝ) ℝ e).contDiff.comp
            (hw_cd.iteratedFDeriv_right (i := a + b) (by simp))
        have hdxy_per_w : ∀ a b : ℕ, ∀ q : ℝ × ℝ, dxyAux a b w (q.1 + P, q.2) = dxyAux a b w q := by
          intro a b q; dsimp only [dxyAux]
          have hshift : (fun p : ℝ × ℝ => w (p + (P, 0))) = w := by
            ext p; change w (p.1 + P, p.2 + 0) = w p; rw [add_zero]; exact hw_per p.1 p.2
          have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := a + b) (f := w) (P, (0 : ℝ)) q
          rw [hshift] at h1
          simpa [Prod.add_def, add_zero] using congrArg (fun M => M (fun l => if (l : ℕ) < a then (1, 0) else (0, 1))) h1.symm
        have hmin_r : ∀ i, min r (r - i) = r - i := fun i => min_eq_right (Nat.sub_le r i)
        constructor
        · refine HmCylJ_of_contDiff hP hlo hlt r r ((hdxy_cd_inf 1 0).of_le (by simp)) (hdxy_per_w 1 0) hB ?_
          simp_rw [hmin_r]
          have hrew : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r - i + 1),
              ∫ q, dxyAux i j (dxyAux 1 0 w) q ^ 2 ∂μ =
              ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - (i + 1) + 1),
                ∫ q, dxyAux (i + 1) j w q ^ 2 ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Nat.succ_sub_succ_eq_sub]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only
            rw [dxyAux_dxyAux (a := i) (b := j) (i := 1) (j := 0) (hw_cd.of_le (by simp)) q]; simp only [Nat.add_zero]
          rw [hrew]
          have hsplit := Finset.sum_range_succ' (f := fun i => ∑ j ∈ Finset.range (r + 1 - i + 1), ∫ q, dxyAux i j w q ^ 2 ∂μ) (r + 1)
          have hnn0 : 0 ≤ ∑ j ∈ Finset.range (r + 1 - 0 + 1), ∫ q, dxyAux 0 j w q ^ 2 ∂μ :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          linarith
        · refine HmCylJ_of_contDiff hP hlo hlt r r ((hdxy_cd_inf 0 1).of_le (by simp)) (hdxy_per_w 0 1) hB ?_
          simp_rw [hmin_r]
          have hrew : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r - i + 1),
              ∫ q, dxyAux i j (dxyAux 0 1 w) q ^ 2 ∂μ ≤
              ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i + 1),
                ∫ q, dxyAux i j w q ^ 2 ∂μ := by
            refine Finset.sum_le_sum fun i hi_m => ?_
            have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_m)
            have h1 : ∑ j ∈ Finset.range (r - i + 1), ∫ q, dxyAux i j (dxyAux 0 1 w) q ^ 2 ∂μ =
                ∑ j ∈ Finset.range (r - i + 1), ∫ q, dxyAux i (j + 1) w q ^ 2 ∂μ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              refine integral_congr_ae (Eventually.of_forall fun q => ?_)
              dsimp only
              rw [dxyAux_dxyAux (a := i) (b := j) (i := 0) (j := 1) (hw_cd.of_le (by simp)) q, Nat.add_zero]
            rw [h1, show r + 1 - i = (r - i) + 1 by omega,
              Finset.sum_range_succ' (f := fun j => ∫ q, dxyAux i j w q ^ 2 ∂μ)]
            linarith [integral_nonneg (μ := μ) fun q => sq_nonneg (dxyAux i 0 w q)]
          have hsplit := Finset.sum_range_succ (f := fun i => ∑ j ∈ Finset.range (r + 1 - i + 1), ∫ q, dxyAux i j w q ^ 2 ∂μ) (r + 1)
          have hnn1 : 0 ≤ ∑ j ∈ Finset.range (r + 1 - (r + 1) + 1), ∫ q, dxyAux (r + 1) j w q ^ 2 ∂μ :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          linarith
      have hdh_Hm : HmCylJ P lo hi (m - 1) (m - 1) (dxyAux 1 0 (hn n)) (R + 1) ∧
          HmCylJ P lo hi (m - 1) (m - 1) (dxyAux 0 1 (hn n)) (R + 1) := by
        have hm1 : m - 1 + 1 = m := by omega
        have hsum' : ∑ i ∈ Finset.range ((m - 1) + 1 + 1), ∑ j ∈ Finset.range ((m - 1) + 1 - i + 1),
            ∫ q, dxyAux i j (hn n) q ^ 2 ∂μ ≤ (R + 1) ^ 2 := by
          rw [hm1]; exact (hhn_hm n).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        exact hpart_Hm (by linarith) (hhn_cd n) (hhn_per n) hsum'
      have hdu_Hm : HmCylJ P lo hi k k (dxyAux 1 0 (un n)) An ∧
          HmCylJ P lo hi k k (dxyAux 0 1 (un n)) An :=
        hpart_Hm hAn_nn (hun_cd n) (hun_per n) (hun_hm n)
      -- Chain rule formulas for `dxyAux 1 0 Fn` and `dxyAux 0 1 Fn`!
      have hdFn_x : dxyAux 1 0 Fn = fun q =>
          Ψ_x (φ q) * un n q +
          Ψ_y (φ q) * (dxyAux 1 0 Ze q * un n q) +
          Ψ_y (φ q) * (dxyAux 1 0 (hn n) q * un n q) +
          Ψ (φ q) * dxyAux 1 0 (un n) q := by
        ext q
        have h1 := dxyAux_succ_left (i := 0) (j := 0) (hFn_cd.of_le (by norm_cast; omega)) q
        simp only [dxyAux_zero_zero] at h1
        have hd_Ze : HasDerivAt (fun x => Ze (x, q.2)) (dxyAux 1 0 Ze q) q.1 := by
          have ha : HasDerivAt (fun x => Ze (x, q.2)) (fderiv ℝ Ze q (1, 0)) q.1 := by
            simpa [Function.comp_def] using (hZe_res.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
          have hb := dxyAux_succ_left (i := 0) (j := 0) (hZe_res.1.of_le (by norm_cast; omega)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_hn : HasDerivAt (fun x => hn n (x, q.2)) (dxyAux 1 0 (hn n) q) q.1 := by
          have ha : HasDerivAt (fun x => hn n (x, q.2)) (fderiv ℝ (hn n) q (1, 0)) q.1 := by
            simpa [Function.comp_def] using ((hhn_cd n).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
          have hb := dxyAux_succ_left (i := 0) (j := 0) ((hhn_cd n).of_le (by simp)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_un : HasDerivAt (fun x => un n (x, q.2)) (dxyAux 1 0 (un n) q) q.1 := by
          have ha : HasDerivAt (fun x => un n (x, q.2)) (fderiv ℝ (un n) q (1, 0)) q.1 := by
            simpa [Function.comp_def] using ((hun_cd n).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
          have hb := dxyAux_succ_left (i := 0) (j := 0) ((hun_cd n).of_le (by simp)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_φ : HasDerivAt (fun x => φ (x, q.2)) ((1 : ℝ), dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q) q.1 := by
          have h2 := ((hasDerivAt_const q.1 q.2).add hd_Ze).add hd_hn
          rw [zero_add] at h2
          exact (hasDerivAt_id' q.1).prodMk h2
        have hd_Ψφ : HasDerivAt (fun x => Ψ (φ (x, q.2)))
            (fderiv ℝ Ψ (φ q) (1, dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q)) q.1 := by
          simpa [Function.comp_def] using (hΨ_cd.differentiable (by simp) (φ q)).hasFDerivAt.comp_hasDerivAt q.1 hd_φ
        have hd_Fn := hd_Ψφ.fun_mul hd_un
        rw [h1, hd_Fn.deriv]
        have hlin : fderiv ℝ Ψ (φ q) (1, dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q) =
            Ψ_x (φ q) + (dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q) * Ψ_y (φ q) := by
          have hv : ((1 : ℝ), dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q) =
              ((1 : ℝ), (0 : ℝ)) + (dxyAux 1 0 Ze q + dxyAux 1 0 (hn n) q) • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          rw [hv, map_add, map_smul, smul_eq_mul]
        rw [hlin]; ring
      have hdFn_y : dxyAux 0 1 Fn = fun q =>
          Ψ_y (φ q) * un n q +
          Ψ_y (φ q) * (dxyAux 0 1 Ze q * un n q) +
          Ψ_y (φ q) * (dxyAux 0 1 (hn n) q * un n q) +
          Ψ (φ q) * dxyAux 0 1 (un n) q := by
        ext q
        have h1 := dxyAux_succ_y (i := 0) (j := 0) (hFn_cd.of_le (by norm_cast; omega)) q
        simp only [dxyAux_zero_zero] at h1
        have hd_Ze : HasDerivAt (fun y => Ze (q.1, y)) (dxyAux 0 1 Ze q) q.2 := by
          have ha : HasDerivAt (fun y => Ze (q.1, y)) (fderiv ℝ Ze q (0, 1)) q.2 := by
            simpa [Function.comp_def] using (hZe_res.1.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
              ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
          have hb := dxyAux_succ_y (i := 0) (j := 0) (hZe_res.1.of_le (by norm_cast; omega)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_hn : HasDerivAt (fun y => hn n (q.1, y)) (dxyAux 0 1 (hn n) q) q.2 := by
          have ha : HasDerivAt (fun y => hn n (q.1, y)) (fderiv ℝ (hn n) q (0, 1)) q.2 := by
            simpa [Function.comp_def] using ((hhn_cd n).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
              ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
          have hb := dxyAux_succ_y (i := 0) (j := 0) ((hhn_cd n).of_le (by simp)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_un : HasDerivAt (fun y => un n (q.1, y)) (dxyAux 0 1 (un n) q) q.2 := by
          have ha : HasDerivAt (fun y => un n (q.1, y)) (fderiv ℝ (un n) q (0, 1)) q.2 := by
            simpa [Function.comp_def] using ((hun_cd n).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
              ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
          have hb := dxyAux_succ_y (i := 0) (j := 0) ((hun_cd n).of_le (by simp)) q
          simp only [dxyAux_zero_zero] at hb; rw [hb, ha.deriv]; exact ha
        have hd_φ : HasDerivAt (fun y => φ (q.1, y)) ((0 : ℝ), 1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q) q.2 :=
          (hasDerivAt_const q.2 q.1).prodMk (((hasDerivAt_id' q.2).add hd_Ze).add hd_hn)
        have hd_Ψφ : HasDerivAt (fun y => Ψ (φ (q.1, y)))
            (fderiv ℝ Ψ (φ q) (0, 1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q)) q.2 := by
          simpa [Function.comp_def] using (hΨ_cd.differentiable (by simp) (φ q)).hasFDerivAt.comp_hasDerivAt q.2 hd_φ
        have hd_Fn := hd_Ψφ.fun_mul hd_un
        rw [h1, hd_Fn.deriv]
        have hlin : fderiv ℝ Ψ (φ q) (0, 1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q) =
            (1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q) * Ψ_y (φ q) := by
          have hv : ((0 : ℝ), 1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q) =
              (1 + dxyAux 0 1 Ze q + dxyAux 0 1 (hn n) q) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hv, map_smul, smul_eq_mul]
        rw [hlin]; ring
      -- Helper to transfer `Ψ'(q.1, q.2 + Z q + hn n q) * w q` to `Ψ'(φ q) * w q` (a.e. equal on `cylμ`!)
      have hIH_ae : ∀ (Ψ' w : ℝ × ℝ → ℝ) (Aw : ℝ), 0 ≤ Aw →
          ContDiff ℝ (k : ℕ) Ψ' → (∀ r ≤ k, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Ψ' p‖ ≤ M) →
          (∀ x y : ℝ, Ψ' (x + P, y) = Ψ' (x, y)) →
          HmCylJ P lo hi k k w Aw →
          HmCylJ P lo hi k k (fun q => Ψ' (φ q) * w q) (Ck * M * Aw) := by
        intro Ψ' w Aw hAw hΨ'_cd hΨ'_bd hΨ'_per hw
        have h1 := hIH P hP_ge Ψ' Z (hn n) w M Aw hM hAw hΨ'_cd hΨ'_bd hΨ'_per hZ_k_cd hZ_k_bd hZ_per hhn_R1 hw
        refine HmCylJ_congr_ae ?_ h1
        rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        dsimp only [φ]; rw [hZe_eq q ⟨trivial, hq.2⟩]
      -- Bound `dxyAux 1 0 Ze * un n` and `dxyAux 0 1 Ze * un n` in `H^k` via `HmCylJ_mul_of_Cm`!
      have hZex_u : HmCylJ P lo hi k k (fun q => dxyAux 1 0 Ze q * un n q) (C_mulCm * (C_ext * R) * An) :=
        hMulCm P hP (dxyAux 1 0 Ze) (un n) (C_ext * R) An (by positivity) hAn_nn hZex_info.1.contDiffOn
          (fun r hr q hq => by
            rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cylE hlt)
              ((hZex_info.1.of_le (Nat.cast_le.2 hr)).contDiffAt) hq]
            exact hZex_info.2.1 r hr q)
          hZex_info.2.2 (HmCylJ_mono_mJ (Nat.le_succ k) (Nat.le_succ k) hun_An)
      have hZey_u : HmCylJ P lo hi k k (fun q => dxyAux 0 1 Ze q * un n q) (C_mulCm * (C_ext * R) * An) :=
        hMulCm P hP (dxyAux 0 1 Ze) (un n) (C_ext * R) An (by positivity) hAn_nn hZey_info.1.contDiffOn
          (fun r hr q hq => by
            rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_cylE hlt)
              ((hZey_info.1.of_le (Nat.cast_le.2 hr)).contDiffAt) hq]
            exact hZey_info.2.1 r hr q)
          hZey_info.2.2 (HmCylJ_mono_mJ (Nat.le_succ k) (Nat.le_succ k) hun_An)
      have hdhx_u : HmCylJ P lo hi k k (fun q => dxyAux 1 0 (hn n) q * un n q) (C_alg * (R + 1) * An) :=
        hAlg_dh P hP_ge _ _ (R + 1) An (by linarith) hAn_nn hdh_Hm.1 hun_An
      have hdhy_u : HmCylJ P lo hi k k (fun q => dxyAux 0 1 (hn n) q * un n q) (C_alg * (R + 1) * An) :=
        hAlg_dh P hP_ge _ _ (R + 1) An (by linarith) hAn_nn hdh_Hm.2 hun_An
      have hFx_Hm : HmCylJ P lo hi k k (dxyAux 1 0 Fn) (K_part * M * An) := by
        rw [hdFn_x]
        have t1 := hIH_ae Ψ_x (un n) An hAn_nn hΨx_info.1 hΨx_info.2.1 (hΨx_info.2.2 P hΨ_per)
          (HmCylJ_mono_mJ (Nat.le_succ k) (Nat.le_succ k) hun_An)
        have t2 := hIH_ae Ψ_y (fun q => dxyAux 1 0 Ze q * un n q) _ (by positivity)
          hΨy_info.1 hΨy_info.2.1 (hΨy_info.2.2 P hΨ_per) hZex_u
        have t3 := hIH_ae Ψ_y (fun q => dxyAux 1 0 (hn n) q * un n q) _ (by positivity)
          hΨy_info.1 hΨy_info.2.1 (hΨy_info.2.2 P hΨ_per) hdhx_u
        have t4 := hIH_ae Ψ (dxyAux 1 0 (un n)) An hAn_nn (hΨ_cd.of_le (Nat.cast_le.2 (Nat.le_succ k)))
          (fun r hr => hΨ_bd r (by omega)) hΨ_per hdu_Hm.1
        have hsum := HmCylJ_add hP hlo hlt k k (by positivity) (by positivity)
          (HmCylJ_add hP hlo hlt k k (by positivity) (by positivity)
            (HmCylJ_add hP hlo hlt k k (by positivity) (by positivity) t1 t2) t3) t4
        have hCeq : Ck * M * An + Ck * M * (C_mulCm * (C_ext * R) * An) +
            Ck * M * (C_alg * (R + 1) * An) + Ck * M * An = K_part * M * An := by dsimp only [K_part]; ring
        rwa [hCeq] at hsum
      have hFy_Hm : HmCylJ P lo hi k k (dxyAux 0 1 Fn) (K_part * M * An) := by
        rw [hdFn_y]
        have t1 := hIH_ae Ψ_y (un n) An hAn_nn hΨy_info.1 hΨy_info.2.1 (hΨy_info.2.2 P hΨ_per)
          (HmCylJ_mono_mJ (Nat.le_succ k) (Nat.le_succ k) hun_An)
        have t2 := hIH_ae Ψ_y (fun q => dxyAux 0 1 Ze q * un n q) _ (by positivity)
          hΨy_info.1 hΨy_info.2.1 (hΨy_info.2.2 P hΨ_per) hZey_u
        have t3 := hIH_ae Ψ_y (fun q => dxyAux 0 1 (hn n) q * un n q) _ (by positivity)
          hΨy_info.1 hΨy_info.2.1 (hΨy_info.2.2 P hΨ_per) hdhy_u
        have t4 := hIH_ae Ψ (dxyAux 0 1 (un n)) An hAn_nn (hΨ_cd.of_le (Nat.cast_le.2 (Nat.le_succ k)))
          (fun r hr => hΨ_bd r (by omega)) hΨ_per hdu_Hm.2
        have hsum := HmCylJ_add hP hlo hlt k k (by positivity) (by positivity)
          (HmCylJ_add hP hlo hlt k k (by positivity) (by positivity)
            (HmCylJ_add hP hlo hlt k k (by positivity) (by positivity) t1 t2) t3) t4
        have hCeq : Ck * M * An + Ck * M * (C_mulCm * (C_ext * R) * An) +
            Ck * M * (C_alg * (R + 1) * An) + Ck * M * An = K_part * M * An := by dsimp only [K_part]; ring
        rwa [hCeq] at hsum
      have hL2_Fn : ∫ q, Fn q ^ 2 ∂μ ≤ (M * An) ^ 2 := by
        have hun_sq := (hun_An.memLp_two hP hlo hlt hAn_nn).2
        have hint_u : Integrable (fun q => un n q ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hun_An.memLp_two hP hlo hlt hAn_nn).1.aestronglyMeasurable).1
            (hun_An.memLp_two hP hlo hlt hAn_nn).1
        have hint_F : Integrable (fun q => Fn q ^ 2) μ := by
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) (hFn_cd.continuous.pow 2).continuousOn
          refine (integrable_const (max M0 0)).mono' (hFn_cd.continuous.pow 2).aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
          have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
            rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
          exact (hM0 q hq').trans (le_max_left _ _)
        calc ∫ q, Fn q ^ 2 ∂μ
            ≤ ∫ q, M ^ 2 * un n q ^ 2 ∂μ := integral_mono hint_F (hint_u.const_mul _) fun q => by
              dsimp only [Fn]; rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨ_le _) 2
          _ = M ^ 2 * ∫ q, un n q ^ 2 ∂μ := integral_const_mul _ _
          _ ≤ M ^ 2 * An ^ 2 := mul_le_mul_of_nonneg_left hun_sq (sq_nonneg M)
          _ = (M * An) ^ 2 := by ring
      have hres := HmCyl_succ_of_partials hP hlo hlt k hFn_cd hFn_per (by positivity) (by positivity) (by positivity)
        hL2_Fn hFx_Hm hFy_Hm
      have hCeq : M * An + K_part * M * An + K_part * M * An = C * M * An := by dsimp only [C]; ring
      rwa [hCeq] at hres
    -- Pass `n → ∞` in `L¹(μ)` using Lipschitz continuity of `Ψ` (`‖D Ψ‖ ≤ M`)!
    obtain ⟨hu_mem, _⟩ := hu.memLp_two hP hlo hlt hA
    obtain ⟨hh_mem, _⟩ := hh.memLp_two hP hlo hlt hR
    have hF_int : Integrable (fun q => Ψ (q.1, q.2 + Z q + h q) * u q) μ := by
      have hmap_am : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, q.2 + Z q + h q)) μ := by
        have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => (q.1, q.2 + Ze q + h q)) μ :=
          continuous_fst.aestronglyMeasurable.prodMk
            ((continuous_snd.aestronglyMeasurable.add hZe_res.1.continuous.aestronglyMeasurable).add hh.1.aestronglyMeasurable)
        refine h1.congr ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        simp only [hZe_eq q ⟨trivial, hq.2⟩]
      refine (hu.1.abs.const_mul M).mono' ((hΨ_cd.continuous.comp_aestronglyMeasurable hmap_am).mul hu.1.aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hΨ_le _) (abs_nonneg _))
    have hΨ_lip : ∀ x y₁ y₂ : ℝ, |Ψ (x, y₁) - Ψ (x, y₂)| ≤ M * |y₁ - y₂| := fun x y₁ y₂ => by
      have hg : ContDiff ℝ (1 : ℕ) (fun t : ℝ => Ψ (x, t)) :=
        (hΨ_cd.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id)
      have hlip : LipschitzWith (Real.toNNReal M) (fun t : ℝ => Ψ (x, t)) :=
        lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp)) fun t => by
          have hd : HasDerivAt (fun s : ℝ => Ψ (x, s)) (fderiv ℝ Ψ (x, t) (0, 1)) t := by
            simpa [Function.comp_def] using (hΨ_cd.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
          rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM]
          have h1 := (fderiv ℝ Ψ (x, t)).le_opNorm (0, 1)
          have h2 : ‖fderiv ℝ Ψ (x, t)‖ = ‖iteratedFDeriv ℝ 1 Ψ (x, t)‖ := (norm_iteratedFDeriv_one (f := Ψ)).symm
          have h3 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h3, mul_one, h2] at h1
          exact h1.trans (hΨ_bd 1 (by omega) (x, t))
      have h1 := hlip.dist_le_mul y₁ y₂
      simpa [Real.dist_eq, Real.coe_toNNReal M hM] using h1
    have hcs_L1 : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
        ∫ q, |f₁ q * f₂ q| ∂μ ≤ √(∫ q, f₁ q ^ 2 ∂μ) * √(∫ q, f₂ q ^ 2 ∂μ) := by
      intro f₁ f₂ hf₁ hf₂
      have ha1 : MemLp (fun q => |f₁ q|) 2 μ := hf₁.abs
      have ha2 : MemLp (fun q => |f₂ q|) 2 μ := hf₂.abs
      have h1 : ∫ q, |f₁ q * f₂ q| ∂μ = @inner ℝ _ _ (ha1.toLp (fun q => |f₁ q|)) (ha2.toLp (fun q => |f₂ q|)) := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ha1.coeFn_toLp, ha2.coeFn_toLp] with q h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm]
      have hn : ∀ {f : ℝ × ℝ → ℝ} (hf : MemLp (fun q => |f q|) 2 μ),
          ‖hf.toLp (fun q => |f q|)‖ = √(∫ q, f q ^ 2 ∂μ) := fun {f} hf => by
        have hsq : ‖hf.toLp (fun q => |f q|)‖ ^ 2 = ∫ q, f q ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf.coeFn_toLp] with q ha
          rw [ha, real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_abs, sq_abs]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [h1, ← hn ha1, ← hn ha2]
      exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have htend_L1 : Tendsto (fun n => ∫ q, |Ψ (q.1, q.2 + Ze q + hn n q) * un n q -
        Ψ (q.1, q.2 + Z q + h q) * u q| ∂μ) atTop (𝓝 0) := by
      set V : ℝ := P * (2 * (hi - lo))
      have hV_pos : 0 < V := by positivity
      have h0 : Tendsto (fun n : ℕ => M * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) * (A + 1) +
          M * √V * ((1 / 2 : ℝ) ^ n / ((k + 1 : ℕ) + 2 : ℝ))) atTop (𝓝 0) := by
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        simpa using (((ht.div_const ((m : ℝ) + 2)).const_mul M).mul_const (A + 1)).add
          ((ht.div_const (((k + 1 : ℕ) : ℝ) + 2)).const_mul (M * √V))
      refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) h0
      have hmem_c : ∀ f : ℝ × ℝ → ℝ, Continuous f → MemLp f 2 μ := fun f fc => by
        obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) fc.continuousOn
        refine MemLp.of_bound fc.aestronglyMeasurable (max M0 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        have hq' : q ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hq.1.1.le, hq.1.2⟩, ?_⟩
          rcases hq.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM0 q hq').trans (le_max_left _ _)
      have hun_m : MemLp (un n) 2 μ := hmem_c (un n) (hun_cd n).continuous
      have hhn_m : MemLp (hn n) 2 μ := hmem_c (hn n) (hhn_cd n).continuous
      have h1_m : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
      have hi1 : Integrable (fun q => M * |(hn n q - h q) * un n q|) μ :=
        (((hhn_m.sub hh_mem).integrable_mul hun_m).abs).const_mul M
      have hi2 : Integrable (fun q => M * |un n q - u q|) μ :=
        (((hun_m.sub hu_mem).integrable one_le_two).abs).const_mul M
      have hFn_int : Integrable (fun q => Ψ (q.1, q.2 + Ze q + hn n q) * un n q) μ := (hFn_hm n).1
      have hpt_ae : ∀ᵐ q ∂μ, |Ψ (q.1, q.2 + Ze q + hn n q) * un n q - Ψ (q.1, q.2 + Z q + h q) * u q| ≤
          M * |(hn n q - h q) * un n q| + M * |un n q - u q| := by
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        rw [hZe_eq q ⟨trivial, hq.2⟩]
        have heq : Ψ (q.1, q.2 + Z q + hn n q) * un n q - Ψ (q.1, q.2 + Z q + h q) * u q =
            (Ψ (q.1, q.2 + Z q + hn n q) - Ψ (q.1, q.2 + Z q + h q)) * un n q +
            Ψ (q.1, q.2 + Z q + h q) * (un n q - u q) := by ring
        rw [heq]
        have h1 : |(Ψ (q.1, q.2 + Z q + hn n q) - Ψ (q.1, q.2 + Z q + h q)) * un n q| ≤
            M * |(hn n q - h q) * un n q| := by
          rw [abs_mul, abs_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hl := hΨ_lip q.1 (q.2 + Z q + hn n q) (q.2 + Z q + h q)
          rwa [show q.2 + Z q + hn n q - (q.2 + Z q + h q) = hn n q - h q by ring] at hl
        have h2 : |Ψ (q.1, q.2 + Z q + h q) * (un n q - u q)| ≤ M * |un n q - u q| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΨ_le _) (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hbound1 : ∫ q, |Ψ (q.1, q.2 + Ze q + hn n q) * un n q - Ψ (q.1, q.2 + Z q + h q) * u q| ∂μ ≤
          M * (∫ q, |(hn n q - h q) * un n q| ∂μ) + M * (∫ q, |un n q - u q| ∂μ) := by
        calc _ ≤ ∫ q, (M * |(hn n q - h q) * un n q| + M * |un n q - u q|) ∂μ :=
              integral_mono_ae (hFn_int.sub hF_int).abs (hi1.add hi2) hpt_ae
          _ = _ := by rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      have hun_sq : ∫ q, un n q ^ 2 ∂μ ≤ (A + 1) ^ 2 := by
        have h00 : ∫ q, dxyAux 0 0 (un n) q ^ 2 ∂μ ≤ (A + (1 / 2 : ℝ) ^ n) ^ 2 := by
          have hs1 := Finset.single_le_sum (s := Finset.range (k + 1 - 0 + 1)) (f := fun j => ∫ q, dxyAux 0 j (un n) q ^ 2 ∂μ)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.zero_lt_succ (k + 1 - 0)))
          have hs2 := Finset.single_le_sum (s := Finset.range (k + 1 + 1))
            (f := fun i => ∑ j ∈ Finset.range (k + 1 - i + 1), ∫ q, dxyAux i j (un n) q ^ 2 ∂μ)
            (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_range.2 (Nat.zero_lt_succ (k + 1)))
          exact (hs1.trans hs2).trans (hun_hm n)
        simp only [dxyAux_zero_zero] at h00
        have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact h00.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      have ht1 : ∫ q, |(hn n q - h q) * un n q| ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) * (A + 1) := by
        refine (hcs_L1 (hhn_m.sub hh_mem) hun_m).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity))
        · have hsr := Real.sqrt_le_sqrt (hhn_err n); rwa [Real.sqrt_sq (by positivity)] at hsr
        · have hsr := Real.sqrt_le_sqrt hun_sq; rwa [Real.sqrt_sq (by positivity)] at hsr
      have ht2 : ∫ q, |un n q - u q| ∂μ ≤ √V * ((1 / 2 : ℝ) ^ n / (((k + 1 : ℕ) : ℝ) + 2)) := by
        have h1eq : ∫ q, |un n q - u q| ∂μ = ∫ q, |(un n q - u q) * (1 : ℝ)| ∂μ := by simp
        rw [h1eq]
        have hcs := hcs_L1 (hun_m.sub hu_mem) h1_m
        have hvol : ∫ _q, (1 : ℝ) ^ 2 ∂μ = V := by
          rw [show (1 : ℝ) ^ 2 = 1 by norm_num, integral_const, smul_eq_mul, mul_one,
            Measure.real_def, cylμ_univ hP hlo hlt, ENNReal.toReal_ofReal hV_pos.le]
        rw [hvol, mul_comm] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        have hsr := Real.sqrt_le_sqrt (hun_err n); rwa [Real.sqrt_sq (by positivity)] at hsr
      have hb1 := mul_le_mul_of_nonneg_left ht1 hM
      have hb2 := mul_le_mul_of_nonneg_left ht2 hM
      linarith
    refine HmCylJ_of_forall_add_pos (by positivity) fun τ hτ => ?_
    have h0 : Tendsto (fun n : ℕ => C * M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C * M)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
    refine HmCylJ_of_tendsto_L1 hP hlo hlt (k + 1) (k + 1)
      (fn := fun n q => Ψ (q.1, q.2 + Ze q + hn (n + N₀) q) * un (n + N₀) q) hF_int
      (htend_L1.comp (tendsto_add_atTop_nat N₀)) fun n => ?_
    have hlt' := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
    exact HmCylJ_mono_A (by positivity) (by nlinarith) (hFn_hm (n + N₀))

/-- Helper: 1D Fundamental Theorem of Calculus on `[0, 1]` for a `C¹` function `g : ℝ → ℝ`. -/
private lemma ftc_Icc_zero_one {g : ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) :
    g 1 - g 0 = ∫ t in Icc (0 : ℝ) 1, deriv g t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).1 hg).2.2.continuous
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hg.differentiable (by simp) t).hasDerivAt)
    (hcont.intervalIntegrable 0 1)).symm

/-- Helper: 1D second-order Taylor with integral remainder on `[0, 1]` for a `C²` function `g : ℝ → ℝ`. -/
private lemma taylor2_Icc_zero_one {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ) g) :
    g 1 - g 0 - deriv g 0 = ∫ t in Icc (0 : ℝ) 1, (1 - t) * deriv (deriv g) t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun t => (1 - t) * deriv g t + g t
  have hg1 : ContDiff ℝ (1 : ℕ) (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).1 hg).2.2
  have hg2 : Continuous (deriv (deriv g)) := ((contDiff_succ_iff_deriv (n := 0)).1 hg1).2.2.continuous
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * deriv (deriv g) t) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 : HasDerivAt (deriv g) (deriv (deriv g) t) t := (hg1.differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt g (deriv g t) t := (hg.differentiable (by simp) t).hasDerivAt
    have h4 := (h1.fun_mul h2).fun_add h3
    convert h4 using 1; ring
  have hF_int : IntervalIntegrable (fun t => (1 - t) * deriv (deriv g) t) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hg2).intervalIntegrable 0 1
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  rw [hres]; dsimp only [F]; ring

/-- **Taylor Composition Bound 1 (`Φ(Z+f) - Φ(Z)` in `H^m`):**
for `m ≥ 5`, `R ≥ 0`, `P ≥ P₀ > 0`, `Φ ∈ C^{m+1}` `P`-periodic with `‖D^r Φ‖ ≤ Λ`,
`Z ∈ C^m` `P`-periodic with `‖D^r Z‖ ≤ R`, and `f ∈ H^m` with `‖f‖_{H^m} ≤ η ≤ R`:
`‖Φ(x, y + Z + f) - Φ(x, y + Z)‖_{H^m} ≤ C * Λ * η`. -/
theorem HmCyl_comp_sub {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m : ℕ) (hm : 5 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P →
      ∀ (Φ Z f : ℝ × ℝ → ℝ) (Λ η : ℝ), 0 ≤ Λ → 0 ≤ η → η ≤ R →
        ContDiff ℝ (m + 1 : ℕ) Φ →
        (∀ r ≤ m + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + P, y) = Φ (x, y)) →
        ContDiffOn ℝ (m : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + P, y) = Z (x, y)) →
        HmCylJ P lo hi m m f η →
        HmCylJ P lo hi m m (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q)) (C * Λ * η) := by
  obtain ⟨C, hC_pos, hComp⟩ := HmCyl_comp_mul hlo hlt hP₀ m hm m le_rfl R hR
  refine ⟨C, hC_pos, fun P hP_ge Φ Z f Λ η hΛ hη hηR hΦ_cd hΦ_bd hΦ_per hZ_cd hZ_bd hZ_per hf => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let Φ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1)
  have hΦy := fderiv_dir_contDiff_and_bound hΦ_cd hΦ_bd (0, 1) (by simp [Prod.norm_def])
  have hΦy_le : ∀ p, |Φ_y p| ≤ Λ := fun p => by
    have h0 := hΦy.2.1 0 (Nat.zero_le _) p
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  let F : ℝ → ℝ × ℝ → ℝ := fun t q => Φ_y (q.1, q.2 + Z q + t * f q) * f q
  have hrew : (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q)) =
      fun q => ∫ t in Icc (0 : ℝ) 1, F t q := by
    ext q
    let g : ℝ → ℝ := fun t => Φ (q.1, q.2 + Z q + t * f q)
    have hg_cd : ContDiff ℝ (1 : ℕ) g :=
      (hΦ_cd.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)))
    have hftc := ftc_Icc_zero_one hg_cd
    have hderiv : ∀ t : ℝ, deriv g t = F t q := fun t => by
      have hd1 : HasDerivAt (fun s : ℝ => (q.1, q.2 + Z q + s * f q)) (0, f q) t := by
        have h1 : HasDerivAt (fun s : ℝ => (q.2 + Z q) + s * f q) (f q) t := by
          simpa using ((hasDerivAt_id' t).mul_const (f q)).const_add (q.2 + Z q)
        exact (hasDerivAt_const t q.1).prodMk h1
      have hd2 : HasDerivAt g (fderiv ℝ Φ (q.1, q.2 + Z q + t * f q) (0, f q)) t := by
        simpa [Function.comp_def, g] using (hΦ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd1
      rw [hd2.deriv]
      have hv : ((0 : ℝ), f q) = f q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul, mul_comm]
    simp only [g, one_mul, zero_mul, add_zero] at hftc
    rw [hftc]; congr 1; ext t; exact hderiv t
  rw [hrew]
  -- Joint integrability of `F` on `[0, 1] × cylμ`:
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  let Ze := StripExt.stripExtOp lo hi hlo hlt m Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt m
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hF_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2) (ν.prod μ) := by
    have hmap_am : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Z tq.2 + tq.1 * f tq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Ze tq.2 + tq.1 * f tq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).aestronglyMeasurable.add
            (hZe_cont.comp continuous_snd).aestronglyMeasurable).add
            (continuous_fst.aestronglyMeasurable.mul (hf.1.aestronglyMeasurable.comp_snd (μ := ν))))
      refine h1.congr ?_
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt m Z hq.2]
    have hdom : Integrable (fun tq : ℝ × (ℝ × ℝ) => Λ * |f tq.2|) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod (hf.1.abs.const_mul Λ)).congr (Eventually.of_forall fun _ => by simp)
    refine hdom.mono' ((hΦy.1.continuous.comp_aestronglyMeasurable hmap_am).mul
      (hf.1.aestronglyMeasurable.comp_snd (μ := ν))) (Eventually.of_forall fun tq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hΦy_le _) (abs_nonneg _)
  refine HmCylJ_integral_Icc hP hlo hlt m m (by positivity) hF_int fun t ht => ?_
  have htf : HmCylJ P lo hi m m (fun q => t * f q) R := by
    have h1 := HmCylJ_const_mul hP hlo hlt m m t hη hf
    exact HmCylJ_mono_A (by positivity) (by
      rw [abs_of_nonneg ht.1]; nlinarith [ht.2]) h1
  exact hComp P hP_ge Φ_y Z (fun q => t * f q) f Λ η hΛ hη hΦy.1 hΦy.2.1 (hΦy.2.2 P hΦ_per)
    hZ_cd hZ_bd hZ_per htf hf

/-- **Taylor Composition Bound 2 (`Φ(Z+f) - Φ(Z) - ∂_2 Φ(Z) * f` in `H^m`):**
for `m ≥ 5`, `R ≥ 0`, `P ≥ P₀ > 0`, `Φ ∈ C^{m+2}` `P`-periodic with `‖D^r Φ‖ ≤ Λ`,
`Z ∈ C^m` `P`-periodic with `‖D^r Z‖ ≤ R`, and `f ∈ H^m` with `‖f‖_{H^m} ≤ η ≤ R`:
`‖Φ(x, y + Z + f) - Φ(x, y + Z) - ∂₂ Φ(x, y + Z) * f‖_{H^m} ≤ C * Λ * η ^ 2`. -/
theorem HmCyl_comp_quad {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m : ℕ) (hm : 5 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P →
      ∀ (Φ Z f : ℝ × ℝ → ℝ) (Λ η : ℝ), 0 ≤ Λ → 0 ≤ η → η ≤ R →
        ContDiff ℝ (m + 2 : ℕ) Φ →
        (∀ r ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + P, y) = Φ (x, y)) →
        ContDiffOn ℝ (m : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + P, y) = Z (x, y)) →
        HmCylJ P lo hi m m f η →
        HmCylJ P lo hi m m
          (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q)
          (C * Λ * η ^ 2) := by
  obtain ⟨C_comp, hC_comp_pos, hComp⟩ := HmCyl_comp_mul hlo hlt hP₀ m hm m le_rfl R hR
  obtain ⟨C_alg, hC_alg_pos, hAlg⟩ := HmCyl_mul_general hlo hlt hP₀ m m (by omega) le_rfl
  refine ⟨C_comp * C_alg, by positivity, fun P hP_ge Φ Z f Λ η hΛ hη hηR hΦ_cd hΦ_bd hΦ_per hZ_cd hZ_bd hZ_per hf => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let Φ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1)
  have hΦy := fderiv_dir_contDiff_and_bound (k := m + 1) hΦ_cd hΦ_bd (0, 1) (by simp [Prod.norm_def])
  let Φ_yy : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ_y p (0, 1)
  have hΦyy := fderiv_dir_contDiff_and_bound (k := m) hΦy.1 hΦy.2.1 (0, 1) (by simp [Prod.norm_def])
  have hΦyy_le : ∀ p, |Φ_yy p| ≤ Λ := fun p => by
    have h0 := hΦyy.2.1 0 (Nat.zero_le _) p
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  let F : ℝ → ℝ × ℝ → ℝ := fun t q => (1 - t) * (Φ_yy (q.1, q.2 + Z q + t * f q) * (f q * f q))
  have hrew : (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q) =
      fun q => ∫ t in Icc (0 : ℝ) 1, F t q := by
    ext q
    let g : ℝ → ℝ := fun t => Φ (q.1, q.2 + Z q + t * f q)
    have hg_cd : ContDiff ℝ (2 : ℕ) g :=
      (hΦ_cd.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)))
    have hdg : deriv g = fun t => Φ_y (q.1, q.2 + Z q + t * f q) * f q := funext fun t => by
      have hd1 : HasDerivAt (fun s : ℝ => (q.1, q.2 + Z q + s * f q)) (0, f q) t :=
        (hasDerivAt_const t q.1).prodMk (by simpa using ((hasDerivAt_id' t).mul_const (f q)).const_add (q.2 + Z q))
      have hd2 : HasDerivAt g (fderiv ℝ Φ (q.1, q.2 + Z q + t * f q) (0, f q)) t := by
        simpa [Function.comp_def, g] using (hΦ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd1
      rw [hd2.deriv]
      have hv : ((0 : ℝ), f q) = f q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul, mul_comm]
    have hddg : ∀ t : ℝ, deriv (deriv g) t = Φ_yy (q.1, q.2 + Z q + t * f q) * (f q * f q) := fun t => by
      rw [hdg]
      have hd1 : HasDerivAt (fun s : ℝ => (q.1, q.2 + Z q + s * f q)) (0, f q) t :=
        (hasDerivAt_const t q.1).prodMk (by simpa using ((hasDerivAt_id' t).mul_const (f q)).const_add (q.2 + Z q))
      have hd2 : HasDerivAt (fun s => Φ_y (q.1, q.2 + Z q + s * f q)) (fderiv ℝ Φ_y (q.1, q.2 + Z q + t * f q) (0, f q)) t := by
        simpa [Function.comp_def] using (hΦy.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd1
      rw [(hd2.mul_const (f q)).deriv]
      have hv : ((0 : ℝ), f q) = f q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul]; dsimp only [Φ_yy]; ring
    have htay := taylor2_Icc_zero_one hg_cd
    have hg0 : deriv g 0 = fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q := by simp [hdg, Φ_y]
    simp only [g, one_mul, zero_mul, add_zero, hg0] at htay
    rw [htay]; congr 1; ext t; rw [hddg t]
  rw [hrew]
  have hff : HmCylJ P lo hi m m (fun q => f q * f q) (C_alg * η * η) := hAlg P hP_ge f f η η hη hη hf hf
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  let Ze := StripExt.stripExtOp lo hi hlo hlt m Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt m
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hF_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2) (ν.prod μ) := by
    have hmap_am : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Z tq.2 + tq.1 * f tq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Ze tq.2 + tq.1 * f tq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).aestronglyMeasurable.add
            (hZe_cont.comp continuous_snd).aestronglyMeasurable).add
            (continuous_fst.aestronglyMeasurable.mul (hf.1.aestronglyMeasurable.comp_snd (μ := ν))))
      refine h1.congr ?_
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt m Z hq.2]
    have hdom : Integrable (fun tq : ℝ × (ℝ × ℝ) => Λ * |f tq.2 * f tq.2|) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod (hff.1.abs.const_mul Λ)).congr (Eventually.of_forall fun _ => by simp)
    refine hdom.mono' (((continuous_const.sub continuous_fst).aestronglyMeasurable).mul
      ((hΦyy.1.continuous.comp_aestronglyMeasurable hmap_am).mul (hff.1.aestronglyMeasurable.comp_snd (μ := ν)))) ?_
    have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_fst
    have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact Eventually.of_forall fun _ => ht)
    filter_upwards [hae] with tq ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h1 : (1 - tq.1) * |Φ_yy (tq.2.1, tq.2.2 + Z tq.2 + tq.1 * f tq.2)| ≤ Λ := by
      calc _ ≤ 1 * Λ := mul_le_mul (by linarith [ht.1]) (hΦyy_le _) (abs_nonneg _) zero_le_one
        _ = Λ := one_mul Λ
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine HmCylJ_integral_Icc hP hlo hlt m m (by positivity) hF_int fun t ht => ?_
  have htf : HmCylJ P lo hi m m (fun q => t * f q) R :=
    HmCylJ_mono_A (by positivity) (by rw [abs_of_nonneg ht.1]; nlinarith [ht.2])
      (HmCylJ_const_mul hP hlo hlt m m t hη hf)
  have h1 := hComp P hP_ge Φ_yy Z (fun q => t * f q) (fun q => f q * f q) Λ (C_alg * η * η)
    hΛ (by positivity) hΦyy.1 hΦyy.2.1 (hΦyy.2.2 P (hΦy.2.2 P hΦ_per)) hZ_cd hZ_bd hZ_per htf hff
  have h2 := HmCylJ_const_mul hP hlo hlt m m (1 - t) (by positivity) h1
  exact HmCylJ_mono_A (by positivity) (by
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
    have heq : C_comp * Λ * (C_alg * η * η) = C_comp * C_alg * Λ * η ^ 2 := by ring
    rw [heq]; nlinarith [ht.1, show 0 ≤ C_comp * C_alg * Λ * η ^ 2 by positivity]) h2

/-- **Taylor Composition Bound 3 (`Φ(Z+f) - Φ(Z+g)` in `H^{m-1}`):**
for `m ≥ 6`, `R ≥ 0`, `P ≥ P₀ > 0`, `Φ ∈ C^m` `P`-periodic with `‖D^r Φ‖ ≤ Λ`,
`Z ∈ C^{m-1}` `P`-periodic with `‖D^r Z‖ ≤ R`, `f, g ∈ H^m` (`‖f‖, ‖g‖ ≤ η ≤ R`), and
`f - g ∈ H^{m-1}` (`‖f - g‖_{H^{m-1}} ≤ D`): `‖Φ(Z+f) - Φ(Z+g)‖_{H^{m-1}} ≤ C * Λ * D`. -/
theorem HmCyl_comp_diff {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m : ℕ) (hm : 6 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P →
      ∀ (Φ Z f g : ℝ × ℝ → ℝ) (Λ η D : ℝ), 0 ≤ Λ → 0 ≤ η → η ≤ R → 0 ≤ D →
        ContDiff ℝ (m : ℕ) Φ →
        (∀ r ≤ m, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + P, y) = Φ (x, y)) →
        ContDiffOn ℝ (m - 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m - 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + P, y) = Z (x, y)) →
        HmCylJ P lo hi m m f η → HmCylJ P lo hi m m g η →
        HmCylJ P lo hi (m - 1) (m - 1) (fun q => f q - g q) D →
        HmCylJ P lo hi (m - 1) (m - 1)
          (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q + g q)) (C * Λ * D) := by
  obtain ⟨C, hC_pos, hComp⟩ := HmCyl_comp_mul hlo hlt hP₀ m (by omega) (m - 1) (Nat.sub_le m 1) R hR
  refine ⟨C, hC_pos, fun P hP_ge Φ Z f g Λ η D hΛ hη hηR hD hΦ_cd hΦ_bd hΦ_per hZ_cd hZ_bd hZ_per hf hg hfg => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hm1 : (m - 1) + 1 = m := by omega
  let Φ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1)
  have hΦy := fderiv_dir_contDiff_and_bound (k := m - 1) (hm1.symm ▸ hΦ_cd) (fun r hr => hΦ_bd r (by omega))
    (0, 1) (by simp [Prod.norm_def])
  have hΦy_le : ∀ p, |Φ_y p| ≤ Λ := fun p => by
    have h0 := hΦy.2.1 0 (Nat.zero_le _) p
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  let ht_fn : ℝ → ℝ × ℝ → ℝ := fun t q => (1 - t) * g q + t * f q
  let F : ℝ → ℝ × ℝ → ℝ := fun t q => Φ_y (q.1, q.2 + Z q + ht_fn t q) * (f q - g q)
  have hrew : (fun q => Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q + g q)) =
      fun q => ∫ t in Icc (0 : ℝ) 1, F t q := by
    ext q
    let γ : ℝ → ℝ := fun t => Φ (q.1, q.2 + Z q + ht_fn t q)
    have hγ_cd : ContDiff ℝ (1 : ℕ) γ :=
      (hΦ_cd.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk
        (contDiff_const.add (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))))
    have hftc := ftc_Icc_zero_one hγ_cd
    have hderiv : ∀ t : ℝ, deriv γ t = F t q := fun t => by
      have hd_ht : HasDerivAt (fun s : ℝ => ht_fn s q) (f q - g q) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * g q) (-g q) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (g q)
        have h2 : HasDerivAt (fun s : ℝ => s * f q) (f q) t := by simpa using (hasDerivAt_id' t).mul_const (f q)
        convert h1.add h2 using 1; ring
      have hd1 : HasDerivAt (fun s : ℝ => (q.1, q.2 + Z q + ht_fn s q)) (0, f q - g q) t :=
        (hasDerivAt_const t q.1).prodMk (hd_ht.const_add (q.2 + Z q))
      have hd2 : HasDerivAt γ (fderiv ℝ Φ (q.1, q.2 + Z q + ht_fn t q) (0, f q - g q)) t := by
        simpa [Function.comp_def, γ] using (hΦ_cd.differentiable (by norm_cast; omega) _).hasFDerivAt.comp_hasDerivAt t hd1
      rw [hd2.deriv]
      have hv : ((0 : ℝ), f q - g q) = (f q - g q) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul, mul_comm]
    have hγ1 : γ 1 = Φ (q.1, q.2 + Z q + f q) := by dsimp only [γ, ht_fn]; ring_nf
    have hγ0 : γ 0 = Φ (q.1, q.2 + Z q + g q) := by dsimp only [γ, ht_fn]; ring_nf
    rw [hγ1, hγ0] at hftc
    rw [hftc]; congr 1; ext t; exact hderiv t
  rw [hrew]
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  let Ze := StripExt.stripExtOp lo hi hlo hlt (m - 1) Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m - 1)
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hF_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2) (ν.prod μ) := by
    have hmap_am : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Z tq.2 + ht_fn tq.1 tq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Ze tq.2 + ht_fn tq.1 tq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).aestronglyMeasurable.add
            (hZe_cont.comp continuous_snd).aestronglyMeasurable).add
            (((continuous_const.sub continuous_fst).aestronglyMeasurable.mul (hg.1.aestronglyMeasurable.comp_snd (μ := ν))).add
              (continuous_fst.aestronglyMeasurable.mul (hf.1.aestronglyMeasurable.comp_snd (μ := ν)))))
      refine h1.congr ?_
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt (m - 1) Z hq.2]
    have hdom : Integrable (fun tq : ℝ × (ℝ × ℝ) => Λ * |f tq.2 - g tq.2|) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod (hfg.1.abs.const_mul Λ)).congr (Eventually.of_forall fun _ => by simp)
    refine hdom.mono' ((hΦy.1.continuous.comp_aestronglyMeasurable hmap_am).mul
      (hfg.1.aestronglyMeasurable.comp_snd (μ := ν))) (Eventually.of_forall fun tq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hΦy_le _) (abs_nonneg _)
  refine HmCylJ_integral_Icc hP hlo hlt (m - 1) (m - 1) (by positivity) hF_int fun t ht => ?_
  have hht_R : HmCylJ P lo hi m m (ht_fn t) R := by
    have h1 := HmCylJ_const_mul hP hlo hlt m m (1 - t) hη hg
    have h2 := HmCylJ_const_mul hP hlo hlt m m t hη hf
    have h3 := HmCylJ_add hP hlo hlt m m (by positivity) (by positivity) h1 h2
    exact HmCylJ_mono_A (by positivity) (by
      rw [abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]; linarith) h3
  exact hComp P hP_ge Φ_y Z (ht_fn t) (fun q => f q - g q) Λ D hΛ hD hΦy.1 hΦy.2.1 (hΦy.2.2 P hΦ_per)
    hZ_cd hZ_bd hZ_per hht_R hfg

/-- **Taylor Composition Bound 4 (Quadratic Difference in `H^{m-1}`):**
for `m ≥ 6`, `R ≥ 0`, `P ≥ P₀ > 0`, `Φ ∈ C^{m+1}` `P`-periodic with `‖D^r Φ‖ ≤ Λ`,
`Z ∈ C^{m-1}` `P`-periodic with `‖D^r Z‖ ≤ R`, `f, g ∈ H^m` (`‖f‖, ‖g‖ ≤ η ≤ R`), and
`f - g ∈ H^{m-1}` (`‖f - g‖_{H^{m-1}} ≤ D`):
`‖[Φ(Z+f) - Φ(Z) - ∂₂ Φ(Z) f] - [Φ(Z+g) - Φ(Z) - ∂₂ Φ(Z) g]‖_{H^{m-1}} ≤ C * Λ * η * D`. -/
theorem HmCyl_comp_quad_diff {lo hi P₀ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hP₀ : 0 < P₀)
    (m : ℕ) (hm : 6 ≤ m) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P →
      ∀ (Φ Z f g : ℝ × ℝ → ℝ) (Λ η D : ℝ), 0 ≤ Λ → 0 ≤ η → η ≤ R → 0 ≤ D →
        ContDiff ℝ (m + 1 : ℕ) Φ →
        (∀ r ≤ m + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ r Φ p‖ ≤ Λ) →
        (∀ x y : ℝ, Φ (x + P, y) = Φ (x, y)) →
        ContDiffOn ℝ (m - 1 : ℕ) Z ((univ : Set ℝ) ×ˢ cylE lo hi) →
        (∀ r ≤ m - 1, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ R) →
        (∀ x y : ℝ, Z (x + P, y) = Z (x, y)) →
        HmCylJ P lo hi m m f η → HmCylJ P lo hi m m g η →
        HmCylJ P lo hi (m - 1) (m - 1) (fun q => f q - g q) D →
        HmCylJ P lo hi (m - 1) (m - 1)
          (fun q => (Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q) -
            (Φ (q.1, q.2 + Z q + g q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * g q))
          (C * Λ * η * D) := by
  obtain ⟨C_comp, hC_comp_pos, hComp⟩ := HmCyl_comp_mul hlo hlt hP₀ m (by omega) (m - 1) (Nat.sub_le m 1) R hR
  obtain ⟨C_alg, hC_alg_pos, hAlg⟩ := HmCyl_mul_general hlo hlt hP₀ m (m - 1) (by omega) (Nat.sub_le m 1)
  refine ⟨C_comp * C_alg, by positivity, fun P hP_ge Φ Z f g Λ η D hΛ hη hηR hD hΦ_cd hΦ_bd hΦ_per hZ_cd hZ_bd hZ_per hf hg hfg => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hm1 : (m - 1) + 1 = m := by omega
  let Φ_y : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ p (0, 1)
  have hΦy := fderiv_dir_contDiff_and_bound (k := m) hΦ_cd hΦ_bd (0, 1) (by simp [Prod.norm_def])
  let Φ_yy : ℝ × ℝ → ℝ := fun p => fderiv ℝ Φ_y p (0, 1)
  have hΦyy := fderiv_dir_contDiff_and_bound (k := m - 1) (hm1.symm ▸ hΦy.1)
    (fun r hr => hΦy.2.1 r (by omega)) (0, 1) (by simp [Prod.norm_def])
  have hΦyy_le : ∀ p, |Φ_yy p| ≤ Λ := fun p => by
    have h0 := hΦyy.2.1 0 (Nat.zero_le _) p
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  let ht_fn : ℝ → ℝ × ℝ → ℝ := fun t q => (1 - t) * g q + t * f q
  let F : ℝ → ℝ × ℝ → ℝ := fun t q => (Φ_y (q.1, q.2 + Z q + ht_fn t q) - Φ_y (q.1, q.2 + Z q)) * (f q - g q)
  have hrew : (fun q => (Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q) -
        (Φ (q.1, q.2 + Z q + g q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * g q)) =
      fun q => ∫ t in Icc (0 : ℝ) 1, F t q := by
    ext q
    let γ : ℝ → ℝ := fun t => Φ (q.1, q.2 + Z q + ht_fn t q) - Φ_y (q.1, q.2 + Z q) * ht_fn t q
    have hγ_cd : ContDiff ℝ (1 : ℕ) γ := by
      have hht_cd : ContDiff ℝ (1 : ℕ) (fun t : ℝ => ht_fn t q) :=
        ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
      exact ((hΦ_cd.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk (contDiff_const.add hht_cd))).sub
        (contDiff_const.mul hht_cd)
    have hftc := ftc_Icc_zero_one hγ_cd
    have hderiv : ∀ t : ℝ, deriv γ t = F t q := fun t => by
      have hd_ht : HasDerivAt (fun s : ℝ => ht_fn s q) (f q - g q) t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * g q) (-g q) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const (g q)
        have h2 : HasDerivAt (fun s : ℝ => s * f q) (f q) t := by simpa using (hasDerivAt_id' t).mul_const (f q)
        convert h1.add h2 using 1; ring
      have hd1 : HasDerivAt (fun s : ℝ => (q.1, q.2 + Z q + ht_fn s q)) (0, f q - g q) t :=
        (hasDerivAt_const t q.1).prodMk (hd_ht.const_add (q.2 + Z q))
      have hd2 : HasDerivAt (fun s => Φ (q.1, q.2 + Z q + ht_fn s q))
          (fderiv ℝ Φ (q.1, q.2 + Z q + ht_fn t q) (0, f q - g q)) t := by
        simpa [Function.comp_def] using (hΦ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd1
      have hd3 := hd2.fun_sub (hd_ht.const_mul (Φ_y (q.1, q.2 + Z q)))
      rw [hd3.deriv]
      have hv : ((0 : ℝ), f q - g q) = (f q - g q) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul]; dsimp only [F, Φ_y]; ring
    have hγ1 : γ 1 = Φ (q.1, q.2 + Z q + f q) - Φ_y (q.1, q.2 + Z q) * f q := by
      dsimp only [γ, ht_fn]; ring_nf
    have hγ0 : γ 0 = Φ (q.1, q.2 + Z q + g q) - Φ_y (q.1, q.2 + Z q) * g q := by
      dsimp only [γ, ht_fn]; ring_nf
    rw [hγ1, hγ0] at hftc
    have hsub : (Φ (q.1, q.2 + Z q + f q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * f q) -
        (Φ (q.1, q.2 + Z q + g q) - Φ (q.1, q.2 + Z q) - fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1) * g q) =
        (Φ (q.1, q.2 + Z q + f q) - Φ_y (q.1, q.2 + Z q) * f q) -
        (Φ (q.1, q.2 + Z q + g q) - Φ_y (q.1, q.2 + Z q) * g q) := by dsimp only [Φ_y]; ring
    rw [hsub, hftc]; congr 1; ext t; exact hderiv t
  rw [hrew]
  -- Bound each `F t` (`t ∈ [0, 1]`) by writing `F t q = ∫ s in [0, 1], Φ_yy (Z + s * ht_fn t) * ((f - g) * ht_fn t)`!
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  let Ze := StripExt.stripExtOp lo hi hlo hlt (m - 1) Z
  have hZe_cont : Continuous Ze := by
    obtain ⟨_, _, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt (m - 1)
    exact (hExt Z R hR hZ_cd hZ_bd).1.continuous
  have hΦy_lip : ∀ x y₁ y₂ : ℝ, |Φ_y (x, y₁) - Φ_y (x, y₂)| ≤ Λ * |y₁ - y₂| := fun x y₁ y₂ => by
    have hg1 : ContDiff ℝ (1 : ℕ) (fun s : ℝ => Φ_y (x, s)) :=
      (hΦy.1.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id)
    have hlip : LipschitzWith (Real.toNNReal Λ) (fun s : ℝ => Φ_y (x, s)) :=
      lipschitzWith_of_nnNorm_deriv_le (hg1.differentiable (by simp)) fun s => by
        have hd : HasDerivAt (fun r : ℝ => Φ_y (x, r)) (fderiv ℝ Φ_y (x, s) (0, 1)) s := by
          simpa [Function.comp_def] using (hΦy.1.differentiable (by norm_cast; omega) (x, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))
        rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal Λ hΛ]
        exact hΦyy_le (x, s)
    simpa [Real.dist_eq, Real.coe_toNNReal Λ hΛ] using hlip.dist_le_mul y₁ y₂
  obtain ⟨hf_m, _⟩ := hf.memLp_two hP hlo hlt hη
  obtain ⟨hg_m, _⟩ := hg.memLp_two hP hlo hlt hη
  obtain ⟨hfg_m, _⟩ := hfg.memLp_two hP hlo hlt hD
  have hF_int : Integrable (fun tq : ℝ × (ℝ × ℝ) => F tq.1 tq.2) (ν.prod μ) := by
    have hmap1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Z tq.2 + ht_fn tq.1 tq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Ze tq.2 + ht_fn tq.1 tq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).aestronglyMeasurable.add
            (hZe_cont.comp continuous_snd).aestronglyMeasurable).add
            (((continuous_const.sub continuous_fst).aestronglyMeasurable.mul (hg.1.aestronglyMeasurable.comp_snd (μ := ν))).add
              (continuous_fst.aestronglyMeasurable.mul (hf.1.aestronglyMeasurable.comp_snd (μ := ν)))))
      refine h1.congr ?_
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt (m - 1) Z hq.2]
    have hmap2 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Z tq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun tq : ℝ × (ℝ × ℝ) => (tq.2.1, tq.2.2 + Ze tq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          ((continuous_snd.comp continuous_snd).aestronglyMeasurable.add (hZe_cont.comp continuous_snd).aestronglyMeasurable)
      refine h1.congr ?_
      have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1 ∧ tq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨ht, hq⟩)
      filter_upwards [hae] with tq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt (m - 1) Z hq.2]
    have hdom_q : Integrable (fun q => Λ * ((|g q| + |f q|) * |f q - g q|)) μ :=
      ((hg_m.abs.add hf_m.abs).integrable_mul hfg_m.abs).const_mul Λ
    have hdom : Integrable (fun tq : ℝ × (ℝ × ℝ) => Λ * ((|g tq.2| + |f tq.2|) * |f tq.2 - g tq.2|)) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod hdom_q).congr (Eventually.of_forall fun _ => by simp)
    refine hdom.mono' (((hΦy.1.continuous.comp_aestronglyMeasurable hmap1).sub
      (hΦy.1.continuous.comp_aestronglyMeasurable hmap2)).mul (hfg.1.aestronglyMeasurable.comp_snd (μ := ν))) ?_
    have hms : MeasurableSet {tq : ℝ × (ℝ × ℝ) | tq.1 ∈ Icc (0 : ℝ) 1} := measurableSet_Icc.preimage measurable_fst
    have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact Eventually.of_forall fun _ => ht)
    filter_upwards [hae] with tq ht
    rw [Real.norm_eq_abs, abs_mul]
    have hl := hΦy_lip tq.2.1 (tq.2.2 + Z tq.2 + ht_fn tq.1 tq.2) (tq.2.2 + Z tq.2)
    rw [show tq.2.2 + Z tq.2 + ht_fn tq.1 tq.2 - (tq.2.2 + Z tq.2) = ht_fn tq.1 tq.2 by ring] at hl
    have hht_le : |ht_fn tq.1 tq.2| ≤ |g tq.2| + |f tq.2| := by
      dsimp only [ht_fn]
      calc |(1 - tq.1) * g tq.2 + tq.1 * f tq.2|
          ≤ |(1 - tq.1) * g tq.2| + |tq.1 * f tq.2| := abs_add_le _ _
        _ = (1 - tq.1) * |g tq.2| + tq.1 * |f tq.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
        _ ≤ 1 * |g tq.2| + 1 * |f tq.2| := add_le_add
            (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
        _ = |g tq.2| + |f tq.2| := by ring
    calc _ ≤ (Λ * |ht_fn tq.1 tq.2|) * |f tq.2 - g tq.2| := mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      _ ≤ (Λ * (|g tq.2| + |f tq.2|)) * |f tq.2 - g tq.2| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hht_le hΛ) (abs_nonneg _)
      _ = _ := by ring
  refine HmCylJ_integral_Icc hP hlo hlt (m - 1) (m - 1) (by positivity) hF_int fun t ht => ?_
  have hht_η : HmCylJ P lo hi m m (ht_fn t) η := by
    have h1 := HmCylJ_const_mul hP hlo hlt m m (1 - t) hη hg
    have h2 := HmCylJ_const_mul hP hlo hlt m m t hη hf
    have h3 := HmCylJ_add hP hlo hlt m m (by positivity) (by positivity) h1 h2
    exact HmCylJ_mono_A (by positivity) (by rw [abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]; linarith) h3
  have hprod_hm : HmCylJ P lo hi (m - 1) (m - 1) (fun q => (f q - g q) * ht_fn t q) (C_alg * D * η) :=
    hAlg P hP_ge (fun q => f q - g q) (ht_fn t) D η hD hη hfg hht_η
  let G : ℝ → ℝ × ℝ → ℝ := fun s q => Φ_yy (q.1, q.2 + Z q + s * ht_fn t q) * ((f q - g q) * ht_fn t q)
  have hF_eq_G : F t = fun q => ∫ s in Icc (0 : ℝ) 1, G s q := by
    ext q
    let γ : ℝ → ℝ := fun s => Φ_y (q.1, q.2 + Z q + s * ht_fn t q)
    have hγ_cd : ContDiff ℝ (1 : ℕ) γ :=
      (hΦy.1.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.mul contDiff_const)))
    have hftc := ftc_Icc_zero_one hγ_cd
    have hderiv : ∀ s : ℝ, deriv γ s = Φ_yy (q.1, q.2 + Z q + s * ht_fn t q) * ht_fn t q := fun s => by
      have hd1 : HasDerivAt (fun r : ℝ => (q.1, q.2 + Z q + r * ht_fn t q)) (0, ht_fn t q) s :=
        (hasDerivAt_const s q.1).prodMk (by simpa using ((hasDerivAt_id' s).mul_const (ht_fn t q)).const_add (q.2 + Z q))
      have hd2 : HasDerivAt γ (fderiv ℝ Φ_y (q.1, q.2 + Z q + s * ht_fn t q) (0, ht_fn t q)) s := by
        simpa [Function.comp_def, γ] using (hΦy.1.differentiable (by norm_cast; omega) _).hasFDerivAt.comp_hasDerivAt s hd1
      rw [hd2.deriv]
      have hv : ((0 : ℝ), ht_fn t q) = ht_fn t q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul, mul_comm]
    simp only [γ, one_mul, zero_mul, add_zero] at hftc
    dsimp only [F]
    rw [hftc, ← integral_mul_const]
    congr 1; ext s; rw [hderiv s]; dsimp only [G]; ring
  rw [hF_eq_G]
  have hG_int : Integrable (fun sq : ℝ × (ℝ × ℝ) => G sq.1 sq.2) (ν.prod μ) := by
    have hmap_am : AEStronglyMeasurable (fun sq : ℝ × (ℝ × ℝ) => (sq.2.1, sq.2.2 + Z sq.2 + sq.1 * ht_fn t sq.2)) (ν.prod μ) := by
      have h1 : AEStronglyMeasurable (fun sq : ℝ × (ℝ × ℝ) => (sq.2.1, sq.2.2 + Ze sq.2 + sq.1 * ht_fn t sq.2)) (ν.prod μ) :=
        (continuous_fst.comp continuous_snd).aestronglyMeasurable.prodMk
          (((continuous_snd.comp continuous_snd).aestronglyMeasurable.add
            (hZe_cont.comp continuous_snd).aestronglyMeasurable).add
            (continuous_fst.aestronglyMeasurable.mul (hht_η.1.aestronglyMeasurable.comp_snd (μ := ν))))
      refine h1.congr ?_
      have hms : MeasurableSet {sq : ℝ × (ℝ × ℝ) | sq.1 ∈ Icc (0 : ℝ) 1 ∧ sq.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
        measurableSet_Icc.prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      have hae := (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := μ) hms).2 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq
        exact ⟨hs, hq⟩)
      filter_upwards [hae] with sq ⟨_, hq⟩
      simp only [Ze, StripExt.stripExtOp_eq_of_mem hlo hlt (m - 1) Z hq.2]
    have hdom : Integrable (fun sq : ℝ × (ℝ × ℝ) => Λ * |(f sq.2 - g sq.2) * ht_fn t sq.2|) (ν.prod μ) :=
      ((integrable_const (1 : ℝ)).mul_prod (hprod_hm.1.abs.const_mul Λ)).congr (Eventually.of_forall fun _ => by simp)
    refine hdom.mono' ((hΦyy.1.continuous.comp_aestronglyMeasurable hmap_am).mul
      (hprod_hm.1.aestronglyMeasurable.comp_snd (μ := ν))) (Eventually.of_forall fun sq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hΦyy_le _) (abs_nonneg _)
  refine HmCylJ_integral_Icc hP hlo hlt (m - 1) (m - 1) (by positivity) hG_int fun s hs => ?_
  have hsht_R : HmCylJ P lo hi m m (fun q => s * ht_fn t q) R :=
    HmCylJ_mono_A (by positivity) (by rw [abs_of_nonneg hs.1]; nlinarith [hs.2])
      (HmCylJ_const_mul hP hlo hlt m m s hη hht_η)
  have hres := hComp P hP_ge Φ_yy Z (fun q => s * ht_fn t q) (fun q => (f q - g q) * ht_fn t q) Λ (C_alg * D * η)
    hΛ (by positivity) hΦyy.1 hΦyy.2.1 (hΦyy.2.2 P (hΦy.2.2 P hΦ_per)) hZ_cd hZ_bd hZ_per hsht_R hprod_hm
  have heq : C_comp * Λ * (C_alg * D * η) = C_comp * C_alg * Λ * η * D := by ring
  rwa [heq] at hres

end SQG.CylAlgebra



