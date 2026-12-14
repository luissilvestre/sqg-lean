/-
Existence and continuous dependence of linear flows `Ḟ = M F`, `F(0) = 1` on `[0, T]`:
- `exists_linearFlow_proof` (Peano–Baker series + FTC via clamping)
- `linearFlow_tendsto_proof` (energy Grönwall inequality via `frob (Fn - F)²`)
-/
import Sqg.Choice.ParamsFrame

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

/-! ### Submultiplicativity and entrywise algebra for `frob` -/

lemma frob_mul_le (A B : Mat2) : frob (A * B) ≤ frob A * frob B := by
  have ha : 0 ≤ frob A := frob_nonneg A
  have hb : 0 ≤ frob B := frob_nonneg B
  rw [← sq_le_sq₀ (frob_nonneg _) (mul_nonneg ha hb), mul_pow, frob_sq, frob_sq, frob_sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

lemma frob_one : frob (1 : Mat2) = √2 := by
  unfold frob
  norm_num

lemma frob_continuousOn_bound {T : ℝ} {M : ℝ → Mat2} (hM : ContinuousOn M (Icc 0 T)) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, frob (M t) ≤ B := by
  obtain ⟨B00, h00, hb00⟩ := continuousOn_bound (continuousOn_entry hM 0 0)
  obtain ⟨B01, h01, hb01⟩ := continuousOn_bound (continuousOn_entry hM 0 1)
  obtain ⟨B10, h10, hb10⟩ := continuousOn_bound (continuousOn_entry hM 1 0)
  obtain ⟨B11, h11, hb11⟩ := continuousOn_bound (continuousOn_entry hM 1 1)
  set B := max (max B00 B01) (max B10 B11)
  have hB : 0 ≤ B := le_trans h00 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨2 * B, by positivity, fun t ht => frob_le_of_entries fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hb00 t ht).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact (hb01 t ht).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact (hb10 t ht).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hb11 t ht).trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### FTC helper on `[0, T]` via continuous clamping -/

lemma hasDerivWithinAt_intervalIntegral_of_continuousOn {T : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let clamp : ℝ → ℝ := fun s => max 0 (min T s)
  have hclamp_mem : ∀ s, clamp s ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc 0 T, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hg_cont : Continuous (fun s => g (clamp s)) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hder : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g (clamp s)) (g (clamp t)) (Icc 0 T) t :=
    (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  rw [hclamp_eq t ht] at hder
  refine hder.congr (fun u hu => ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    rw [hclamp_eq s ⟨hs.1, hs.2.trans hu.2⟩]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]

/-! ### Existence via Peano–Baker series -/

/-- The `n`-th iterated integral term of the Peano–Baker series for `Ḟ = M F`, `F(0) = 1`. -/
def peanoTerm (M : ℝ → Mat2) : ℕ → ℝ → Mat2
  | 0, _ => 1
  | n + 1, t => Matrix.of fun i j => ∫ s in (0 : ℝ)..t, (M s * peanoTerm M n s) i j

lemma peanoTerm_cont {M : ℝ → Mat2} {T : ℝ} (hM : ContinuousOn M (Icc 0 T)) :
    ∀ n : ℕ, ContinuousOn (peanoTerm M n) (Icc 0 T)
  | 0 => continuousOn_const
  | n + 1 => by
    have ih := peanoTerm_cont hM n
    have hprod := mat_mul_continuousOn hM ih
    refine continuousOn_of_entries fun i j => ?_
    have hc : ContinuousOn (fun s => (M s * peanoTerm M n s) i j) (Icc 0 T) :=
      continuousOn_entry hprod i j
    intro t ht
    exact (hasDerivWithinAt_intervalIntegral_of_continuousOn hc ht).continuousWithinAt

lemma peanoTerm_bound {M : ℝ → Mat2} {T B : ℝ} (hB : 0 ≤ B)
    (hM : ContinuousOn M (Icc 0 T)) (hMb : ∀ t ∈ Icc 0 T, frob (M t) ≤ B) :
    ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T →
      frob (peanoTerm M n t) ≤ √2 * (2 * B * t) ^ n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp [peanoTerm, frob_one]
  | succ n ih =>
    intro t ht
    have hprod := mat_mul_continuousOn hM (peanoTerm_cont hM n)
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hEntry : ∀ i j : Fin 2, |(peanoTerm M (n + 1) t) i j| ≤
        B * √2 * (2 * B) ^ n * t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      intro i j
      change |∫ s in (0 : ℝ)..t, (M s * peanoTerm M n s) i j| ≤ _
      have hc : ContinuousOn (fun s => (M s * peanoTerm M n s) i j) (Icc 0 t) :=
        (continuousOn_entry hprod i j).mono hsub
      have hint1 : IntervalIntegrable (fun s => (M s * peanoTerm M n s) i j) volume 0 t :=
        hc.intervalIntegrable_of_Icc ht.1
      have hdom : ∀ s ∈ Icc 0 t, |(M s * peanoTerm M n s) i j| ≤
          B * (√2 * (2 * B) ^ n / (n.factorial : ℝ)) * s ^ n := by
        intro s hs
        have h1 : |(M s * peanoTerm M n s) i j| ≤ frob (M s * peanoTerm M n s) :=
          abs_entry_le_frob _ i j
        have h2 : frob (M s * peanoTerm M n s) ≤ frob (M s) * frob (peanoTerm M n s) :=
          frob_mul_le _ _
        have h3 := hMb s (hsub hs)
        have h4 := ih s (hsub hs)
        calc |(M s * peanoTerm M n s) i j|
            ≤ frob (M s) * frob (peanoTerm M n s) := h1.trans h2
          _ ≤ B * (√2 * (2 * B * s) ^ n / (n.factorial : ℝ)) :=
              mul_le_mul h3 h4 (frob_nonneg _) hB
          _ = B * (√2 * (2 * B) ^ n / (n.factorial : ℝ)) * s ^ n := by rw [mul_pow]; ring
      have hint2 : IntervalIntegrable
          (fun s => B * (√2 * (2 * B) ^ n / (n.factorial : ℝ)) * s ^ n) volume 0 t :=
        (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t
      have habs : |∫ s in (0 : ℝ)..t, (M s * peanoTerm M n s) i j| ≤
          ∫ s in (0 : ℝ)..t, B * (√2 * (2 * B) ^ n / (n.factorial : ℝ)) * s ^ n := by
        refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
        refine intervalIntegral.integral_mono_on ht.1 hint1.abs hint2 fun s hs => hdom s hs
      refine habs.trans ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp
      rfl
    have hf := frob_le_of_entries hEntry
    refine hf.trans ?_
    rw [mul_pow, pow_succ, mul_pow]
    ring_nf
    exact le_rfl

theorem exists_linearFlow_proof {M : ℝ → Mat2} {T : ℝ} (hM : ContinuousOn M (Icc 0 T)) :
    ∃ F : ℝ → Mat2, IsLinearFlow M T F := by
  by_cases hT : 0 ≤ T
  · obtain ⟨B, hB, hMb⟩ := frob_continuousOn_bound hM
    let F : ℝ → Mat2 := fun t => Matrix.of fun i j => ∑' n, peanoTerm M n t i j
    have hsum_bound : Summable (fun n : ℕ => √2 * (2 * B * T) ^ n / (n.factorial : ℝ)) := by
      have h1 : Summable (fun n : ℕ => (2 * B * T) ^ n / (n.factorial : ℝ)) :=
        Real.summable_pow_div_factorial (2 * B * T)
      simpa [mul_div_assoc] using h1.mul_left √2
    have hbound : ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 T → ∀ i j : Fin 2,
        ‖peanoTerm M n t i j‖ ≤ √2 * (2 * B * T) ^ n / (n.factorial : ℝ) := by
      intro n t ht i j
      rw [Real.norm_eq_abs]
      refine (abs_entry_le_frob _ i j).trans ((peanoTerm_bound hB hM hMb n t ht).trans ?_)
      have h0 : 0 ≤ 2 * B * t := mul_nonneg (by positivity) ht.1
      have h1 : 2 * B * t ≤ 2 * B * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      gcongr
    have hF_cont : ContinuousOn F (Icc 0 T) := by
      refine continuousOn_of_entries fun i j => ?_
      change ContinuousOn (fun t => ∑' n, peanoTerm M n t i j) (Icc 0 T)
      exact continuousOn_tsum (fun n => continuousOn_entry (peanoTerm_cont hM n) i j)
        hsum_bound (fun n t ht => hbound n t ht i j)
    have hint_eq : ∀ t ∈ Icc 0 T, ∀ i j : Fin 2,
        F t i j = (1 : Mat2) i j + ∫ s in (0 : ℝ)..t, (M s * F s) i j := by
      intro t ht i j
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hsum_t : Summable (fun n => peanoTerm M n t i j) :=
        Summable.of_norm_bounded hsum_bound (fun n => hbound n t ht i j)
      have hF0 : F t i j = (1 : Mat2) i j + ∑' n, peanoTerm M (n + 1) t i j := by
        change ∑' n, peanoTerm M n t i j = _
        rw [hsum_t.tsum_eq_zero_add]
        rfl
      rw [hF0]
      congr 1
      have hprod_sum : ∀ s ∈ Icc 0 T,
          (M s * F s) i j = ∑' n, (M s * peanoTerm M n s) i j := by
        intro s hs
        have hs0 : Summable (fun n => peanoTerm M n s 0 j) :=
          Summable.of_norm_bounded hsum_bound (fun n => hbound n s hs 0 j)
        have hs1 : Summable (fun n => peanoTerm M n s 1 j) :=
          Summable.of_norm_bounded hsum_bound (fun n => hbound n s hs 1 j)
        simp only [Matrix.mul_apply, Fin.sum_univ_two]
        change M s i 0 * (∑' n, peanoTerm M n s 0 j) + M s i 1 * (∑' n, peanoTerm M n s 1 j) = _
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left _).tsum_add (hs1.mul_left _)]
      have hterm_bd : ∀ n : ℕ, ∀ s ∈ Icc 0 T,
          ‖(M s * peanoTerm M n s) i j‖ ≤ B * (√2 * (2 * B * T) ^ n / (n.factorial : ℝ)) := by
        intro n s hs
        rw [Real.norm_eq_abs]
        refine (abs_entry_le_frob _ i j).trans ((frob_mul_le _ _).trans ?_)
        have h1 : frob (peanoTerm M n s) ≤ √2 * (2 * B * T) ^ n / (n.factorial : ℝ) :=
          (peanoTerm_bound hB hM hMb n s hs).trans (by
            have h0 : 0 ≤ 2 * B * s := mul_nonneg (by positivity) hs.1
            have : 2 * B * s ≤ 2 * B * T := mul_le_mul_of_nonneg_left hs.2 (by positivity)
            gcongr)
        exact mul_le_mul (hMb s hs) h1 (frob_nonneg _) hB
      have hterm_sum_bd : Summable (fun n : ℕ => B * (√2 * (2 * B * T) ^ n / (n.factorial : ℝ))) :=
        hsum_bound.mul_left B
      have hlim_int : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, peanoTerm M (n + 1) t i j)
          atTop (𝓝 (∫ s in (0 : ℝ)..t, (M s * F s) i j)) := by
        have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, peanoTerm M (n + 1) t i j =
            ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.range N, (M s * peanoTerm M n s) i j := by
          intro N
          symm
          induction N with
          | zero => simp
          | succ N ihN =>
            rw [Finset.sum_range_succ, ← ihN]
            have h1 : IntervalIntegrable
                (fun s => ∑ n ∈ Finset.range N, (M s * peanoTerm M n s) i j) volume 0 t := by
              have hcont_sum : ∀ K : ℕ, ContinuousOn
                  (fun s => ∑ n ∈ Finset.range K, (M s * peanoTerm M n s) i j) (Icc 0 t) := by
                intro K
                induction K with
                | zero => simp [continuousOn_const]
                | succ K ihK =>
                  have heqK : (fun s => ∑ n ∈ Finset.range (K + 1), (M s * peanoTerm M n s) i j) =
                      fun s => (∑ n ∈ Finset.range K, (M s * peanoTerm M n s) i j) +
                        (M s * peanoTerm M K s) i j := funext fun s => Finset.sum_range_succ _ K
                  rw [heqK]
                  exact ihK.add ((continuousOn_entry (mat_mul_continuousOn hM (peanoTerm_cont hM K)) i j).mono hsub)
              exact (hcont_sum N).intervalIntegrable_of_Icc ht.1
            have h2 : IntervalIntegrable (fun s => (M s * peanoTerm M N s) i j) volume 0 t :=
              ((continuousOn_entry (mat_mul_continuousOn hM (peanoTerm_cont hM N)) i j).mono
                hsub).intervalIntegrable_of_Icc ht.1
            have heq : (fun s => ∑ n ∈ Finset.range (N + 1), (M s * peanoTerm M n s) i j) =
                fun s => (∑ n ∈ Finset.range N, (M s * peanoTerm M n s) i j) +
                  (M s * peanoTerm M N s) i j := by
              funext s; exact Finset.sum_range_succ _ N
            rw [heq, intervalIntegral.integral_add h1 h2]
            rfl
        simp_rw [hpartial]
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (bound := fun _ => ∑' n, B * (√2 * (2 * B * T) ^ n / (n.factorial : ℝ))) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall fun N => by
            have hcont_sum : ∀ K : ℕ, ContinuousOn
                (fun s => ∑ n ∈ Finset.range K, (M s * peanoTerm M n s) i j) (Icc 0 t) := by
              intro K
              induction K with
              | zero => simp [continuousOn_const]
              | succ K ihK =>
                have heqK : (fun s => ∑ n ∈ Finset.range (K + 1), (M s * peanoTerm M n s) i j) =
                    fun s => (∑ n ∈ Finset.range K, (M s * peanoTerm M n s) i j) +
                      (M s * peanoTerm M K s) i j := funext fun s => Finset.sum_range_succ _ K
                rw [heqK]
                exact ihK.add ((continuousOn_entry (mat_mul_continuousOn hM (peanoTerm_cont hM K)) i j).mono hsub)
            exact ((hcont_sum N).aestronglyMeasurable measurableSet_Icc).mono_measure
              (Measure.restrict_mono (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self) le_rfl)
        · refine Filter.Eventually.of_forall fun N => ?_
          filter_upwards with s hs
          rw [uIoc_of_le ht.1] at hs
          have hs' : s ∈ Icc 0 T := hsub (Ioc_subset_Icc_self hs)
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun n _ => hterm_bd n s hs').trans ?_
          exact hterm_sum_bd.sum_le_tsum _ fun n _ => by positivity
        · exact intervalIntegrable_const
        · filter_upwards with s hs
          rw [uIoc_of_le ht.1] at hs
          have hs' : s ∈ Icc 0 T := hsub (Ioc_subset_Icc_self hs)
          rw [hprod_sum s hs']
          exact (Summable.of_norm_bounded hterm_sum_bd (fun n => hterm_bd n s hs')).hasSum.tendsto_sum_nat
      have hlim_sum : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, peanoTerm M (n + 1) t i j)
          atTop (𝓝 (∑' n, peanoTerm M (n + 1) t i j)) := by
        have hs1 : Summable (fun n => peanoTerm M (n + 1) t i j) :=
          (summable_nat_add_iff 1).2 hsum_t
        exact hs1.hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hlim_sum hlim_int
    refine ⟨F, ?_, ?_⟩
    · ext i j
      have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
      simpa using hint_eq 0 h0 i j
    · intro t ht
      change HasDerivWithinAt (fun u (i j : Fin 2) => F u i j) (fun i j => (M t * F t) i j) (Icc 0 T) t
      rw [hasDerivWithinAt_pi]
      intro i
      rw [hasDerivWithinAt_pi]
      intro j
      have hc : ContinuousOn (fun s => (M s * F s) i j) (Icc 0 T) :=
        continuousOn_entry (mat_mul_continuousOn hM hF_cont) i j
      have hder : HasDerivWithinAt (fun u => (1 : Mat2) i j + ∫ s in (0 : ℝ)..u, (M s * F s) i j)
          ((M t * F t) i j) (Icc 0 T) t := by
        simpa using (hasDerivWithinAt_intervalIntegral_of_continuousOn hc ht).const_add ((1 : Mat2) i j)
      exact hder.congr (fun u hu => hint_eq u hu i j) (hint_eq t ht i j)
  · refine ⟨fun _ => 1, rfl, fun t ht => absurd (ht.1.trans ht.2) hT⟩

/-! ### Continuous dependence via energy Grönwall inequality -/

lemma frob_inner_le (A B : Mat2) :
    A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ frob A * frob B := by
  unfold frob
  rw [← Real.sqrt_mul (by positivity)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
    sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
    sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]

theorem linearFlow_tendsto_proof {T : ℝ} {Mn : ℕ → ℝ → Mat2} {M : ℝ → Mat2}
    {Fn : ℕ → ℝ → Mat2} {F : ℝ → Mat2}
    (_hMn : ∀ n, ContinuousOn (Mn n) (Icc 0 T)) (hM : ContinuousOn M (Icc 0 T))
    (hFn : ∀ n, IsLinearFlow (Mn n) T (Fn n)) (hF : IsLinearFlow M T F)
    (h : MatTendstoUniformly T Mn M) : MatTendstoUniformly T Fn F := by
  by_cases hT : 0 ≤ T
  · obtain ⟨BM, hBM, hMbd⟩ := frob_continuousOn_bound hM
    obtain ⟨BF, hBF, hFbd⟩ := frob_continuousOn_bound (linearFlow_continuousOn hF)
    set K : ℝ := 2 * (BM + 1) + 1
    have hKpos : 0 < K := by positivity
    intro ε hε
    set C : ℝ := (BF + 1) * √((T + 1) * exp (K * T))
    have hCpos : 0 < C := by positivity
    obtain ⟨N0, hN0⟩ := h 1 one_pos
    obtain ⟨N1, hN1⟩ := h (ε / C) (by positivity)
    refine ⟨max N0 N1, fun n hn t ht => ?_⟩
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
    set δ : ℝ := ε / C
    have hδpos : 0 < δ := by positivity
    have hMnb : ∀ s ∈ Icc 0 T, frob (Mn n s) ≤ BM + 1 := fun s hs => by
      have e : Mn n s = (Mn n s - M s) + M s := by abel
      rw [e]
      exact (frob_add_le' _ _).trans (by linarith [hN0 n hn0 s hs, hMbd s hs])
    let D : ℝ → Mat2 := fun s => Fn n s - F s
    let ψ : ℝ → ℝ := fun s => frob (D s) ^ 2
    let φ : ℝ → ℝ := fun s => exp (-K * s) * ψ s - (δ * BF) ^ 2 * s
    have hD_entry : ∀ s ∈ Icc 0 T, ∀ i j : Fin 2,
        HasDerivWithinAt (fun u => D u i j) ((Mn n s * D s + (Mn n s - M s) * F s) i j) (Icc 0 T) s := by
      intro s hs i j
      have h1 := ((hFn n).entry hs i j).sub (hF.entry hs i j)
      have heq : (Mn n s i 0 * Fn n s 0 j + Mn n s i 1 * Fn n s 1 j) -
          (M s i 0 * F s 0 j + M s i 1 * F s 1 j) =
          (Mn n s * D s + (Mn n s - M s) * F s) i j := by
        simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
        ring
      rw [heq] at h1
      exact h1
    have hψ_der : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt ψ
          (2 * ((D s 0 0) * ((Mn n s * D s + (Mn n s - M s) * F s) 0 0) +
                (D s 0 1) * ((Mn n s * D s + (Mn n s - M s) * F s) 0 1) +
                (D s 1 0) * ((Mn n s * D s + (Mn n s - M s) * F s) 1 0) +
                (D s 1 1) * ((Mn n s * D s + (Mn n s - M s) * F s) 1 1)))
          (Icc 0 T) s := by
      intro s hs
      have hE : ∀ i j : Fin 2, HasDerivWithinAt (fun u => D u i j ^ 2)
          (2 * (D s i j * (Mn n s * D s + (Mn n s - M s) * F s) i j)) (Icc 0 T) s := by
        intro i j
        have hsq := (hD_entry s hs i j).pow 2
        convert hsq using 1
        ring
      have hsum := (((hE 0 0).fun_add (hE 0 1)).fun_add (hE 1 0)).fun_add (hE 1 1)
      have heq_f : (fun u => D u 0 0 ^ 2 + D u 0 1 ^ 2 + D u 1 0 ^ 2 + D u 1 1 ^ 2) = ψ := by
        funext u; exact (frob_sq (D u)).symm
      rw [heq_f] at hsum
      convert hsum using 1
      ring
    have hφ_nonpos : ∀ s ∈ Icc 0 T, ∃ d : ℝ, HasDerivWithinAt φ d (Icc 0 T) s ∧ d ≤ 0 := by
      intro s hs
      have h1 := hψ_der s hs
      set ψ' := 2 * ((D s 0 0) * ((Mn n s * D s + (Mn n s - M s) * F s) 0 0) +
                     (D s 0 1) * ((Mn n s * D s + (Mn n s - M s) * F s) 0 1) +
                     (D s 1 0) * ((Mn n s * D s + (Mn n s - M s) * F s) 1 0) +
                     (D s 1 1) * ((Mn n s * D s + (Mn n s - M s) * F s) 1 1))
      have hexp : HasDerivWithinAt (fun u => exp (-K * u)) (-K * exp (-K * s)) (Icc 0 T) s := by
        have hlin : HasDerivWithinAt (fun u => -K * u) (-K) (Icc 0 T) s := by
          simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_mul (-K)
        simpa [mul_comm] using hlin.exp
      have hlin2 : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 T) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 T)).const_mul ((δ * BF) ^ 2)
      refine ⟨(-K * exp (-K * s)) * ψ s + exp (-K * s) * ψ' - (δ * BF) ^ 2,
        (hexp.fun_mul h1).fun_sub hlin2, ?_⟩
      have hψ'_le : ψ' ≤ K * ψ s + (δ * BF) ^ 2 := by
        have hin := frob_inner_le (D s) (Mn n s * D s + (Mn n s - M s) * F s)
        have hnorm : frob (Mn n s * D s + (Mn n s - M s) * F s) ≤
            (BM + 1) * frob (D s) + δ * BF := by
          refine (frob_add_le' _ _).trans (add_le_add ?_ ?_)
          · exact (frob_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hMnb s hs) (frob_nonneg _))
          · exact (frob_mul_le _ _).trans (mul_le_mul (hN1 n hn1 s hs) (hFbd s hs) (frob_nonneg _) hδpos.le)
        have h2in : ψ' ≤ 2 * (frob (D s) * ((BM + 1) * frob (D s) + δ * BF)) := by
          have := mul_le_mul_of_nonneg_left (hin.trans (mul_le_mul_of_nonneg_left hnorm (frob_nonneg _))) zero_le_two
          linarith
        have hamgm : 2 * (frob (D s) * (δ * BF)) ≤ frob (D s) ^ 2 + (δ * BF) ^ 2 := by
          nlinarith [sq_nonneg (frob (D s) - δ * BF)]
        change ψ' ≤ (2 * (BM + 1) + 1) * frob (D s) ^ 2 + (δ * BF) ^ 2
        nlinarith
      have hexp_pos : 0 < exp (-K * s) := exp_pos _
      have hexp_le1 : exp (-K * s) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hs.1])
      have hstep : (-K * exp (-K * s)) * ψ s + exp (-K * s) * ψ' ≤ exp (-K * s) * (δ * BF) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hψ'_le hexp_pos.le]
      nlinarith [sq_nonneg (δ * BF)]
    have hφ_anti : AntitoneOn φ (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      · exact fun s hs => (hφ_nonpos s hs).choose_spec.1.continuousWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 T := interior_subset hs
        exact ((hφ_nonpos s hs').choose_spec.1.hasDerivAt
          (mem_nhds_iff.2 ⟨interior (Icc 0 T), interior_subset, isOpen_interior, hs⟩)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Icc 0 T := interior_subset hs
        obtain ⟨d, hd, hd0⟩ := hφ_nonpos s hs'
        have hd_at : HasDerivAt φ d s := hd.hasDerivAt
          (mem_nhds_iff.2 ⟨interior (Icc 0 T), interior_subset, isOpen_interior, hs⟩)
        rw [hd_at.deriv]
        exact hd0
    have hφ0 : φ 0 = 0 := by
      simp [φ, ψ, D, (hFn n).init, hF.init, frob]
    have hφt : φ t ≤ 0 := hφ0 ▸ hφ_anti (left_mem_Icc.2 hT) ht ht.1
    have hψt : frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * T * exp (K * T) := by
      have h1 : exp (-K * t) * frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * t := by
        change exp (-K * t) * ψ t - (δ * BF) ^ 2 * t ≤ 0 at hφt
        linarith
      have h2 : frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * t * exp (K * t) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (K * t)).le
        have hcancel : exp (-K * t) * frob (D t) ^ 2 * exp (K * t) = frob (D t) ^ 2 := by
          rw [mul_comm, ← mul_assoc, ← exp_add]
          simp
        linarith
      have hexp_mono : exp (K * t) ≤ exp (K * T) := exp_le_exp.2 (by nlinarith [ht.2])
      calc frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * t * exp (K * t) := h2
        _ ≤ (δ * BF) ^ 2 * T * exp (K * T) := by
            gcongr
            exact ht.2
    have hfinal : frob (D t) ^ 2 ≤ ε ^ 2 := by
      have hCsq : C ^ 2 = (BF + 1) ^ 2 * ((T + 1) * exp (K * T)) := by
        unfold C
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hδC : δ * C = ε := by unfold δ; field_simp
      have hBFle : BF ^ 2 * T ≤ (BF + 1) ^ 2 * (T + 1) := by nlinarith
      calc frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * T * exp (K * T) := hψt
        _ = δ ^ 2 * (BF ^ 2 * T) * exp (K * T) := by ring
        _ ≤ δ ^ 2 * ((BF + 1) ^ 2 * (T + 1)) * exp (K * T) := by gcongr
        _ = δ ^ 2 * C ^ 2 := by rw [hCsq]; ring
        _ = (δ * C) ^ 2 := by ring
        _ = ε ^ 2 := by rw [hδC]
    exact (sq_le_sq₀ (frob_nonneg _) hε.le).1 hfinal
  · intro ε _
    exact ⟨0, fun _ _ t ht => absurd (ht.1.trans ht.2) hT⟩

end ChoiceAux

end SQG
