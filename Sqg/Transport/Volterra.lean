/-
The integration operator on the Banach space `C(I, F)` of continuous curves on the unit
interval, and the invertibility of `1 + W` for operators `W` of Volterra type.
-/
import Mathlib

open Set Filter Topology
local notation "I" => unitInterval

noncomputable section

namespace SQG

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The extension of a continuous curve on `I` to `ℝ` (constant outside `I`) is continuous. -/
theorem continuous_comp_projIcc (h : C(I, F)) :
    Continuous fun τ : ℝ => h (projIcc 0 1 zero_le_one τ) :=
  h.continuous.comp continuous_projIcc

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The extension of a continuous curve on `I` to `ℝ` is interval integrable. -/
theorem intervalIntegrable_comp_projIcc (h : C(I, F)) (a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ => h (projIcc 0 1 zero_le_one τ)) MeasureTheory.volume a b :=
  (continuous_comp_projIcc h).intervalIntegrable a b

/-- The integration operator `h ↦ (σ ↦ ∫₀^σ h)` on `C(I, F)`. -/
def intC : C(I, F) →L[ℝ] C(I, F) :=
  LinearMap.mkContinuous
    { toFun := fun h =>
        ⟨fun σ : I => ∫ τ in (0 : ℝ)..σ, h (projIcc 0 1 zero_le_one τ),
          (intervalIntegral.continuous_primitive (intervalIntegrable_comp_projIcc h) 0).comp
            continuous_subtypeVal⟩
      map_add' := fun h g => by
        ext σ
        simp only [ContinuousMap.coe_mk, add_apply]
        exact intervalIntegral.integral_add (intervalIntegrable_comp_projIcc h _ _)
          (intervalIntegrable_comp_projIcc g _ _)
      map_smul' := fun c h => by
        ext σ
        simp only [ContinuousMap.coe_mk, smul_apply, RingHom.id_apply]
        exact intervalIntegral.integral_smul c _ }
    1 (fun h => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro σ
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := σ)
        (C := ‖h‖) (f := fun τ : ℝ => h (projIcc 0 1 zero_le_one τ))
        (fun x _ => h.norm_coe_le_norm _)
      refine hb.trans ?_
      rw [sub_zero, abs_of_nonneg σ.2.1, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) σ.2.2)

-- `[CompleteSpace F]` is not needed here; it is kept so that the signature stays unchanged.
set_option linter.unusedSectionVars false in
theorem intC_apply (h : C(I, F)) (σ : I) :
    intC h σ = ∫ τ in (0 : ℝ)..σ, h (projIcc 0 1 zero_le_one τ) :=
  rfl

/-- A curve whose derivative on `[0, 1]` is the continuous curve `h` is the integral of `h`. -/
theorem eq_add_intC_of_hasDerivWithinAt {β : ℝ → F} {h : C(I, F)}
    (hβ : ∀ σ : I, HasDerivWithinAt β (h σ) (Icc 0 1) σ) (σ : I) :
    β σ = β 0 + intC h σ := by
  have key : ∫ τ in (0 : ℝ)..σ, h (projIcc 0 1 zero_le_one τ) = β σ - β 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le σ.2.1 ?_ ?_
      (intervalIntegrable_comp_projIcc h _ _)
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans σ.2.2⟩
      exact ((hβ ⟨x, hx'⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl σ.2.2)
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans σ.2.2⟩
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 (hx.2.trans_le σ.2.2)
      have := ((hβ ⟨x, hx'⟩).hasDerivAt hnhds).hasDerivWithinAt (s := Ioi x)
      simpa only [projIcc_of_mem zero_le_one hx'] using this
  rw [intC_apply, key]
  abel

/-- The integral of `h` has derivative `h`. -/
theorem hasDerivWithinAt_intC (h : C(I, F)) (σ : I) :
    HasDerivWithinAt (fun s : ℝ => intC h (projIcc 0 1 zero_le_one s)) (h σ) (Icc 0 1) σ := by
  have hc := continuous_comp_projIcc h
  have hd : HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, h (projIcc 0 1 zero_le_one τ))
      (h (projIcc 0 1 zero_le_one (σ : ℝ))) σ :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_comp_projIcc h _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [projIcc_of_mem zero_le_one σ.2] at hd
  refine hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · rw [intC_apply, projIcc_of_mem zero_le_one hs]
  · rw [intC_apply, projIcc_of_mem zero_le_one σ.2]

omit [CompleteSpace F] in
/-- Iterated Volterra bound: if `‖W h σ‖ ≤ C ∫₀^σ ‖h‖` with `0 ≤ C`, then
`‖W ^ n h σ‖ ≤ C ^ n σ ^ n / n! ‖h‖`. -/
theorem norm_volterra_pow_apply_le (W : C(I, F) →L[ℝ] C(I, F)) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ (h : C(I, F)) (σ : I),
      ‖W h σ‖ ≤ C * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖)
    (n : ℕ) (h : C(I, F)) (σ : I) :
    ‖(W ^ n) h σ‖ ≤ C ^ n / (n.factorial : ℝ) * ‖h‖ * (σ : ℝ) ^ n := by
  induction n generalizing σ with
  | zero => simpa using h.norm_coe_le_norm σ
  | succ n ih =>
    have hstep : ‖(W ^ (n + 1)) h σ‖ ≤
        C * ∫ τ in (0 : ℝ)..σ, ‖(W ^ n) h (projIcc 0 1 zero_le_one τ)‖ := by
      rw [pow_succ']
      exact hW ((W ^ n) h) σ
    have hmono : ∫ τ in (0 : ℝ)..σ, ‖(W ^ n) h (projIcc 0 1 zero_le_one τ)‖ ≤
        ∫ τ in (0 : ℝ)..σ, C ^ n / (n.factorial : ℝ) * ‖h‖ * τ ^ n := by
      refine intervalIntegral.integral_mono_on σ.2.1
        ((continuous_comp_projIcc ((W ^ n) h)).norm.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun τ hτ => ?_)
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans σ.2.2⟩
      rw [projIcc_of_mem zero_le_one hτ']
      exact ih ⟨τ, hτ'⟩
    have hint : ∫ τ in (0 : ℝ)..σ, C ^ n / (n.factorial : ℝ) * ‖h‖ * τ ^ n =
        C ^ n / (n.factorial : ℝ) * ‖h‖ * ((σ : ℝ) ^ (n + 1) / (n + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp
    refine (hstep.trans (mul_le_mul_of_nonneg_left hmono hC)).trans (le_of_eq ?_)
    rw [hint, Nat.factorial_succ]
    push_cast
    field_simp
    ring

omit [CompleteSpace F] in
/-- Operator norm bound for the powers of a Volterra type operator. -/
theorem norm_volterra_pow_le (W : C(I, F) →L[ℝ] C(I, F)) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ (h : C(I, F)) (σ : I),
      ‖W h σ‖ ≤ C * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖) (n : ℕ) :
    ‖W ^ n‖ ≤ C ^ n / (n.factorial : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  refine (norm_volterra_pow_apply_le W hC hW n h σ).trans ?_
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ σ.2.1 σ.2.2)

/-- If `W` is an operator of Volterra type, then `1 + W` is invertible. -/
theorem exists_equiv_one_add_volterra (W : C(I, F) →L[ℝ] C(I, F)) (C : ℝ)
    (hW : ∀ (h : C(I, F)) (σ : I),
      ‖W h σ‖ ≤ C * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖) :
    ∃ e : C(I, F) ≃L[ℝ] C(I, F),
      (e : C(I, F) →L[ℝ] C(I, F)) = ContinuousLinearMap.id ℝ C(I, F) + W := by
  -- the Volterra bound for `-W`, with a nonnegative constant
  have hW' : ∀ (h : C(I, F)) (σ : I),
      ‖(-W) h σ‖ ≤ max C 0 * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ := by
    intro h σ
    have h0 : 0 ≤ ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ :=
      intervalIntegral.integral_nonneg σ.2.1 fun _ _ => norm_nonneg _
    rw [neg_apply, neg_apply, norm_neg]
    exact (hW h σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
  have hC' : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  -- some power of `-W` has norm `< 1`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖(-W) ^ N‖ < 1 := by
    have ht : Tendsto (fun n : ℕ => (max C 0) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
      FloorSemiring.tendsto_pow_div_factorial_atTop (max C 0)
    obtain ⟨N, hN⟩ := (ht.eventually_lt_const zero_lt_one).exists
    exact ⟨N, (norm_volterra_pow_le (-W) hC' hW' N).trans_lt hN⟩
  -- hence `1 - (-W) ^ N` is a unit, and so is its factor `1 - (-W)`
  have hu : IsUnit (1 - (-W) ^ N) :=
    isUnit_one_sub_of_norm_lt_one (x := (-W) ^ N) hN
  have hcomm : Commute (1 - (-W)) (∑ i ∈ Finset.range N, (-W) ^ i) :=
    (mul_neg_geom_sum (-W) N).trans (geom_sum_mul_neg (-W) N).symm
  rw [← mul_neg_geom_sum (-W) N, hcomm.isUnit_mul_iff, sub_neg_eq_add] at hu
  obtain ⟨u, hu⟩ := hu.1
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
  rw [← ContinuousLinearMap.one_def, ← hu]
  rfl

end SQG
