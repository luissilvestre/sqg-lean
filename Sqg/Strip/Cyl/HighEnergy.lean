/-
High-frequency Galerkin energy estimates (`sqg.tex` §10.1, lines 1926–1947):

1. **Monotone symmetric operator energy inequality** (`inner_monotone_op_le_integral`) and Bochner
   Hilbert norm-squared identity (`norm_sq_bochner_eq_integral`) for `AEStronglyMeasurable` bounded
   derivatives `w` (no differentiation of Lipschitz `B(s)` or `w(s)` needed).
2. **Exact `ℬ_n` decomposition & transport pairing** (`pair_B_mult_eq_symE`, `pair_B_int_eq_symE`,
   `galSynthL2`, `galSynthL2_inner_eq`, `hasWeakDxy_mul_leibniz_comm`, `derivL2_galDx_galProj_eq`,
   `galTransport_L2_pairing_bound`, `galTransport_B_pairing_bound`).
3. **Triangular vertical energy hierarchy & `K`-uniform a priori bounds** on `galHighSol` (with
   `R = 0`, matching `sqg.tex` l.1927):
   - Weighted `WHmLe` bound `ω(s)⁻¹ ‖f_K(s)‖_{H^r} ≤ Q^{C_r} A_F` (`r ∈ {m - 1, m}`),
   - `L¹`-in-time stability bound `‖f_K(s)‖_{H^r} ≤ C(L, Q) ∫_I ‖P_H F(τ)‖_{H^r, parseval} dτ`,
   - `H^m → Lip(I, H^{m-1})` time-increment bound uniform in `K`.
-/
import Sqg.Strip.Cyl.HighGalerkin
import Sqg.Strip.Terminal.SpectralBounds
import Sqg.Strip.Terminal.Recovery

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal BigOperators Classical

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### Part 1: Monotone Symmetric Operator Energy Inequality -/

/-- **Monotone symmetric operator energy inequality for Bochner-integral curves:**
If `A : ℝ → (H →L[ℝ] H)` is continuous, symmetric, and nonincreasing on `[a, b]`, and
`v(t) = v(a) + ∫ τ in a..t, w τ` with `w` bounded and `AEStronglyMeasurable` on `[a, b]`, then
`⟪v b, A b (v b)⟫ - ⟪v a, A a (v a)⟫ ≤ ∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫`. -/
theorem inner_monotone_op_le_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → (H →L[ℝ] H)) (v w : ℝ → H)
    (hA_cont : ContinuousOn A (Icc a b))
    (hA_symm : ∀ t ∈ Icc a b, ∀ x y : H, ⟪A t x, y⟫ = ⟪x, A t y⟫)
    (hA_anti : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ∀ x : H, ⟪x, A t x⟫ ≤ ⟪x, A s x⟫)
    {M_w : ℝ} (hMw : 0 ≤ M_w)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a b)))
    (hw_bd : ∀ t ∈ Icc a b, ‖w t‖ ≤ M_w)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + ∫ τ in a..t, w τ) :
    ⟪v b, A b (v b)⟫ - ⟪v a, A a (v a)⟫ ≤ ∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hw_int_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable w volume s t := fun s t hs hst ht => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hsub : Ioc s t ⊆ Icc a b := fun x hx => ⟨hs.trans hx.1.le, hx.2.trans ht⟩
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_w)).mono'
      (hw_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hw_bd x (hsub hx)
  have hv_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → v t - v s = ∫ τ in s..t, w τ := fun s t hs hst ht => by
    rw [hv_eq t ⟨hs.trans hst, ht⟩, hv_eq s ⟨hs, hst.trans ht⟩, add_sub_add_left_eq_sub]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hw_int_sub a s le_rfl hs (hst.trans ht)) (hw_int_sub s t hs hst ht)
    rw [← hadd]; abel
  have hv_lip : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ‖v t - v s‖ ≤ M_w * (t - s) := fun s t hs hst ht => by
    rw [hv_sub s t hs hst ht]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := M_w)
      (f := w) fun τ hτ => by
        rw [uIoc_of_le hst] at hτ
        exact hw_bd τ ⟨hs.trans hτ.1.le, hτ.2.trans ht⟩
    rwa [abs_of_nonneg (sub_nonneg.2 hst)] at h1
  have hv_cont : ContinuousOn v (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    refine ⟨ε / (M_w + 1), by positivity, fun s hs hst => ?_⟩
    rw [dist_eq_norm]
    rcases le_total s t with hle | hle
    · rw [norm_sub_rev]
      calc ‖v t - v s‖ ≤ M_w * (t - s) := hv_lip s t hs.1 hle ht.2
        _ ≤ (M_w + 1) * |s - t| := by
            rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
            nlinarith [sub_nonneg.2 hle]
        _ < (M_w + 1) * (ε / (M_w + 1)) := by
            rw [Real.dist_eq] at hst
            exact mul_lt_mul_of_pos_left hst (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · calc ‖v s - v t‖ ≤ M_w * (s - t) := hv_lip t s ht.1 hle hs.2
        _ ≤ (M_w + 1) * |s - t| := by
            rw [abs_of_nonneg (sub_nonneg.2 hle)]
            nlinarith [sub_nonneg.2 hle]
        _ < (M_w + 1) * (ε / (M_w + 1)) := by
            rw [Real.dist_eq] at hst
            exact mul_lt_mul_of_pos_left hst (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hAv_cont : ContinuousOn (fun τ => A τ (v τ)) (Icc a b) := hA_cont.clm_apply hv_cont
  obtain ⟨M_A, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  set M_A0 : ℝ := max M_A 0
  have hMA0 : 0 ≤ M_A0 := le_max_right _ _
  have hA_bd : ∀ t ∈ Icc a b, ‖A t‖ ≤ M_A0 := fun t ht => (hMA t ht).trans (le_max_left _ _)
  obtain ⟨M_Av, hMAv⟩ := isCompact_Icc.exists_bound_of_continuousOn hAv_cont
  set M_Av0 : ℝ := max M_Av 0
  have hAv_bd : ∀ t ∈ Icc a b, ‖A t (v t)‖ ≤ M_Av0 := fun t ht => (hMAv t ht).trans (le_max_left _ _)
  have hint_rhs_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      IntervalIntegrable (fun τ => 2 * ⟪A τ (v τ), w τ⟫) volume s t := fun s t hs hst ht => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hsub : Ioc s t ⊆ Icc a b := fun x hx => ⟨hs.trans hx.1.le, hx.2.trans ht⟩
    have hm1 : AEStronglyMeasurable (fun τ => A τ (v τ)) (volume.restrict (Ioc s t)) :=
      (hAv_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc
    have hm2 : AEStronglyMeasurable w (volume.restrict (Ioc s t)) :=
      hw_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * M_Av0 * M_w)).mono'
      (aestronglyMeasurable_const.mul (hm1.inner hm2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ' := hsub hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪A τ (v τ), w τ⟫| ≤ 2 * (‖A τ (v τ)‖ * ‖w τ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (M_Av0 * M_w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hAv_bd τ hτ') (hw_bd τ hτ') (norm_nonneg _) (le_max_right _ _)) (by norm_num)
      _ = 2 * M_Av0 * M_w := by ring
  -- Show LHS ≤ RHS + ε for every ε > 0 via uniform partition of `[a, b]`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have huc : UniformContinuousOn (fun τ => A τ (v τ)) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hAv_cont
  set η : ℝ := ε / (4 * (M_w + 1) * (b - a))
  have hη : 0 < η := by
    have : 0 < b - a := sub_pos.2 hlt; positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  -- Choose `n : ℕ` large enough so `(b - a) / n < δ` and `M_A0 * M_w² * (b - a)² / n ≤ ε / 2`
  set C_rem : ℝ := M_A0 * M_w ^ 2 * (b - a) ^ 2
  have hCrem_nn : 0 ≤ C_rem := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((b - a) / δ) (2 * C_rem / ε) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < max ((b - a) / δ) (2 * C_rem / ε) + 1 := by
      have h1 : 0 ≤ max ((b - a) / δ) (2 * C_rem / ε) := le_trans (by positivity) (le_max_right _ _)
      linarith
    linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hstep_lt_δ : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : (b - a) / δ < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (by linarith)) hn
    have := (div_lt_iff₀ hδ).1 h1
    linarith
  have hrem_le : C_rem / (n : ℝ) ≤ ε / 2 := by
    have h1 : 2 * C_rem / ε < (n : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (by linarith)) hn
    rw [div_le_iff₀ hn_pos]
    have h2 : 2 * C_rem < (n : ℝ) * ε := (div_lt_iff₀ hε).1 h1
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) / (n : ℝ) * (b - a)
  have ht_0 : t 0 = a := by simp [t]
  have ht_n : t n = b := by simp [t, div_self hn_ne]
  have ht_mem : ∀ k ≤ n, t k ∈ Icc a b := fun k hk => by
    have hk' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hk
    have hdiv_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).2 hk'
    have hdiv_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
    refine ⟨?_, ?_⟩
    · dsimp [t]; nlinarith [sub_pos.2 hlt]
    · dsimp [t]; nlinarith [sub_pos.2 hlt]
  have ht_diff : ∀ k, t (k + 1) - t k = (b - a) / (n : ℝ) := fun k => by
    dsimp [t]; push_cast; field_simp [hn_ne]; ring
  have ht_le : ∀ k, t k ≤ t (k + 1) := fun k => by
    have h1 : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.2 hab) hn_pos.le
    linarith [ht_diff k]
  -- Telescope both LHS and RHS over `k ∈ Finset.range n`
  have htel_L : ⟪v b, A b (v b)⟫ - ⟪v a, A a (v a)⟫ =
      ∑ k ∈ Finset.range n, (⟪v (t (k + 1)), A (t (k + 1)) (v (t (k + 1)))⟫ - ⟪v (t k), A (t k) (v (t k))⟫) := by
    rw [Finset.sum_range_sub (fun k => ⟪v (t k), A (t k) (v (t k))⟫) n, ht_0, ht_n]
  have htel_R : (∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫) =
      ∑ k ∈ Finset.range n, ∫ τ in (t k)..(t (k + 1)), 2 * ⟪A τ (v τ), w τ⟫ := by
    have hgen : ∀ m ≤ n, (∫ τ in a..(t m), 2 * ⟪A τ (v τ), w τ⟫) =
        ∑ k ∈ Finset.range m, ∫ τ in (t k)..(t (k + 1)), 2 * ⟪A τ (v τ), w τ⟫ := by
      intro m
      induction m with
      | zero => intro _; simp [ht_0]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (by omega)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_rhs_sub a (t m) le_rfl (ht_mem m (by omega)).1 (ht_mem m (by omega)).2)
          (hint_rhs_sub (t m) (t (m + 1)) (ht_mem m (by omega)).1 (ht_le m) (ht_mem (m + 1) hm).2)).symm
    simpa [ht_n] using hgen n le_rfl
  -- Estimate each subinterval `k < n`
  have hstep_k : ∀ k ∈ Finset.range n,
      ⟪v (t (k + 1)), A (t (k + 1)) (v (t (k + 1)))⟫ - ⟪v (t k), A (t k) (v (t k))⟫ ≤
        (∫ τ in (t k)..(t (k + 1)), 2 * ⟪A τ (v τ), w τ⟫) +
          2 * η * M_w * ((b - a) / (n : ℝ)) + C_rem / ((n : ℝ) ^ 2) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.1 hk
    have htk := ht_mem k (by omega)
    have htk1 := ht_mem (k + 1) (by omega)
    have hkle := ht_le k
    -- Monotonicity of `A`
    have hmono : ⟪v (t (k + 1)), A (t (k + 1)) (v (t (k + 1)))⟫ ≤ ⟪v (t (k + 1)), A (t k) (v (t (k + 1)))⟫ :=
      hA_anti (t k) (t (k + 1)) htk.1 hkle htk1.2 (v (t (k + 1)))
    -- Algebraic expansion with `Δv = v(t_{k+1}) - v(t_k)`
    set dv : H := v (t (k + 1)) - v (t k)
    have hv_split : v (t (k + 1)) = v (t k) + dv := by dsimp [dv]; abel
    have hexp : ⟪v (t (k + 1)), A (t k) (v (t (k + 1)))⟫ - ⟪v (t k), A (t k) (v (t k))⟫ =
        2 * ⟪A (t k) (v (t k)), dv⟫ + ⟪dv, A (t k) dv⟫ := by
      rw [hv_split, map_add, inner_add_left, inner_add_right, inner_add_right,
        ← hA_symm (t k) htk (v (t k)) dv, real_inner_comm dv (A (t k) (v (t k)))]
      ring
    -- Quadratic remainder bound `⟪dv, A (t k) dv⟫ ≤ C_rem / n^2`
    have hdv_norm : ‖dv‖ ≤ M_w * ((b - a) / (n : ℝ)) := by
      rw [← ht_diff k]; exact hv_lip (t k) (t (k + 1)) htk.1 hkle htk1.2
    have hquad : ⟪dv, A (t k) dv⟫ ≤ C_rem / ((n : ℝ) ^ 2) := by
      have h1 : ⟪dv, A (t k) dv⟫ ≤ ‖dv‖ * ‖A (t k) dv‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : ‖A (t k) dv‖ ≤ M_A0 * ‖dv‖ :=
        ((A (t k)).le_opNorm dv).trans (mul_le_mul_of_nonneg_right (hA_bd (t k) htk) (norm_nonneg _))
      have h3 : ‖dv‖ * (M_A0 * ‖dv‖) = M_A0 * ‖dv‖ ^ 2 := by ring
      have h4 : ‖dv‖ ^ 2 ≤ (M_w * ((b - a) / (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdv_norm 2
      calc ⟪dv, A (t k) dv⟫ ≤ ‖dv‖ * (M_A0 * ‖dv‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = M_A0 * ‖dv‖ ^ 2 := h3
        _ ≤ M_A0 * (M_w * ((b - a) / (n : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left h4 hMA0
        _ = C_rem / ((n : ℝ) ^ 2) := by dsimp [C_rem]; ring
    -- Convert `2 * ⟪A (t k) (v (t k)), dv⟫` to `∫_{t_k}^{t_{k+1}} 2 * ⟪A (t k) (v (t k)), w τ⟫ dτ`
    have hdv_eq : dv = ∫ τ in (t k)..(t (k + 1)), w τ := hv_sub (t k) (t (k + 1)) htk.1 hkle htk1.2
    have hint_w := hw_int_sub (t k) (t (k + 1)) htk.1 hkle htk1.2
    have hlin_int : 2 * ⟪A (t k) (v (t k)), dv⟫ =
        ∫ τ in (t k)..(t (k + 1)), 2 * ⟪A (t k) (v (t k)), w τ⟫ := by
      rw [hdv_eq, intervalIntegral.integral_const_mul]
      congr 1
      exact ((innerSL ℝ (A (t k) (v (t k)))).intervalIntegral_comp_comm hint_w).symm
    -- Compare `∫ 2 * ⟪A(t_k)(v(t_k)), w τ⟫` to `∫ 2 * ⟪A τ (v τ), w τ⟫`
    have hint_const_ip : IntervalIntegrable (fun τ => 2 * ⟪A (t k) (v (t k)), w τ⟫) volume (t k) (t (k + 1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hkle]
      have hsub : Ioc (t k) (t (k + 1)) ⊆ Icc a b := fun x hx => ⟨htk.1.trans hx.1.le, hx.2.trans htk1.2⟩
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * M_Av0 * M_w)).mono'
        (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.inner
          (hw_meas.mono_measure (Measure.restrict_mono hsub le_rfl)))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |⟪A (t k) (v (t k)), w τ⟫| ≤ 2 * (‖A (t k) (v (t k))‖ * ‖w τ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * (M_Av0 * M_w) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hAv_bd (t k) htk) (hw_bd τ (hsub hτ)) (norm_nonneg _) (le_max_right _ _)) (by norm_num)
        _ = 2 * M_Av0 * M_w := by ring
    have hint_true_ip := hint_rhs_sub (t k) (t (k + 1)) htk.1 hkle htk1.2
    have hdiff_int : (∫ τ in (t k)..(t (k + 1)), 2 * ⟪A (t k) (v (t k)), w τ⟫) -
        (∫ τ in (t k)..(t (k + 1)), 2 * ⟪A τ (v τ), w τ⟫) ≤ 2 * η * M_w * ((b - a) / (n : ℝ)) := by
      rw [← intervalIntegral.integral_sub hint_const_ip hint_true_ip]
      have hbd_sub : ∀ τ ∈ uIoc (t k) (t (k + 1)),
          ‖2 * ⟪A (t k) (v (t k)), w τ⟫ - 2 * ⟪A τ (v τ), w τ⟫‖ ≤ 2 * η * M_w := fun τ hτ => by
        rw [uIoc_of_le hkle] at hτ
        have hτ_Icc : τ ∈ Icc a b := ⟨htk.1.trans hτ.1.le, hτ.2.trans htk1.2⟩
        have hdist : dist τ (t k) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1.le)]
          calc τ - t k ≤ t (k + 1) - t k := by linarith [hτ.2]
            _ = (b - a) / (n : ℝ) := ht_diff k
            _ < δ := hstep_lt_δ
        have hAv_dist : ‖A τ (v τ) - A (t k) (v (t k))‖ < η := by
          simpa [dist_eq_norm] using huc_δ τ hτ_Icc (t k) htk hdist
        have hsub_ip : 2 * ⟪A (t k) (v (t k)), w τ⟫ - 2 * ⟪A τ (v τ), w τ⟫ =
            2 * ⟪A (t k) (v (t k)) - A τ (v τ), w τ⟫ := by rw [inner_sub_left]; ring
        rw [hsub_ip, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        calc 2 * |⟪A (t k) (v (t k)) - A τ (v τ), w τ⟫|
            ≤ 2 * (‖A (t k) (v (t k)) - A τ (v τ)‖ * ‖w τ‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ ≤ 2 * (η * M_w) := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hAv_dist.le (hw_bd τ hτ_Icc) (norm_nonneg _) hη.le) (by norm_num)
          _ = 2 * η * M_w := by ring
      have h1 := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd_sub)
      rwa [abs_of_nonneg (sub_nonneg.2 hkle), ht_diff k] at h1
    linarith
  -- Sum over `k ∈ Finset.range n`
  calc ⟪v b, A b (v b)⟫ - ⟪v a, A a (v a)⟫
      = ∑ k ∈ Finset.range n, (⟪v (t (k + 1)), A (t (k + 1)) (v (t (k + 1)))⟫ - ⟪v (t k), A (t k) (v (t k))⟫) := htel_L
    _ ≤ ∑ k ∈ Finset.range n, ((∫ τ in (t k)..(t (k + 1)), 2 * ⟪A τ (v τ), w τ⟫) +
          2 * η * M_w * ((b - a) / (n : ℝ)) + C_rem / ((n : ℝ) ^ 2)) := Finset.sum_le_sum hstep_k
    _ = (∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫) + 2 * η * M_w * (b - a) + C_rem / (n : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← htel_R]
        field_simp [hn_ne]
    _ ≤ (∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫) + ε / 2 + ε / 2 := by
        have h1 : 2 * η * M_w * (b - a) ≤ ε / 2 := by
          dsimp [η]
          have hba : 0 < b - a := sub_pos.2 hlt
          have hMw1 : 0 < M_w + 1 := by positivity
          have hcalc : 2 * (ε / (4 * (M_w + 1) * (b - a))) * M_w * (b - a) = (ε / 2) * (M_w / (M_w + 1)) := by
            field_simp [hba.ne', hMw1.ne']; ring
          rw [hcalc]
          have hfrac : M_w / (M_w + 1) ≤ 1 := (div_le_one hMw1).2 (by linarith)
          nlinarith
        linarith
    _ = (∫ τ in a..b, 2 * ⟪A τ (v τ), w τ⟫) + ε := by ring

/-- Exact Hilbert norm-squared integral identity for Bochner-integral curves (corollary of
`inner_monotone_op_le_integral` applied to `+id` and `-id`). -/
theorem norm_sq_bochner_eq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a ≤ b) (v w : ℝ → H) {M_w : ℝ} (hMw : 0 ≤ M_w)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc a b)))
    (hw_bd : ∀ t ∈ Icc a b, ‖w t‖ ≤ M_w)
    (hv_eq : ∀ t ∈ Icc a b, v t = v a + ∫ τ in a..t, w τ) :
    ‖v b‖ ^ 2 - ‖v a‖ ^ 2 = ∫ τ in a..b, 2 * ⟪v τ, w τ⟫ := by
  have hneg : ∀ x : H, (-ContinuousLinearMap.id ℝ H) x = -x := fun _ => rfl
  have h1 := inner_monotone_op_le_integral hab (fun _ => ContinuousLinearMap.id ℝ H) v w
    continuousOn_const (fun _ _ x y => rfl) (fun _ _ _ _ _ _ => le_rfl) hMw hw_meas hw_bd hv_eq
  have h2 := inner_monotone_op_le_integral hab (fun _ => -ContinuousLinearMap.id ℝ H) v w
    continuousOn_const
    (fun _ _ x y => by simp only [hneg, inner_neg_left, inner_neg_right])
    (fun _ _ _ _ _ _ => le_rfl) hMw hw_meas hw_bd hv_eq
  simp only [ContinuousLinearMap.id_apply, hneg, inner_neg_right, inner_neg_left,
    real_inner_self_eq_norm_sq, mul_neg, intervalIntegral.integral_neg] at h1 h2
  linarith

/-! ### Part 2: `opKCLM` Lipschitz continuity, `ℬ_n` exact decomposition, and `L²(Cyl)` synthesis -/

/-- Quantitative operator-norm difference bound for `opKCLM` in `(κ, B)`. -/
lemma opKCLM_sub_opNorm_le' {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
      ‖opKCLM hS hκ hB - opKCLM hS hκ' hB'‖ ≤
        |B - B'| * ‖opMultY hS‖ + C_op * |κ - κ'| / min κ' κ := by
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set M0 : ℝ := max Mφ 0
  have hle := hS.strip.lo_lt_hi.le
  refine ⟨M0 ^ 2 * (2 * π⁻¹) * (S.P.hi - S.P.lo), by positivity, fun {κ' κ B' B} hκ' hκ hB' hB => ?_⟩
  rw [opKCLM_sub_eq hS hκ' hκ hB' hB]
  have hmin : 0 < min κ' κ := lt_min hκ' hκ
  have h1 : ‖(B - B') • opMultY hS‖ = |B - B'| * ‖opMultY hS‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hbd : ∀ p ∈ Icc S.P.lo S.P.hi ×ˢ Icc S.P.lo S.P.hi,
      |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2| ≤
        M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by
    intro p hp
    have hφ1 : |S.P.φ p.1| ≤ M0 := (show |S.P.φ p.1| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.1 hp.1).trans (le_max_left _ _)
    have hφ2 : |S.P.φ p.2| ≤ M0 := (show |S.P.φ p.2| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ p.2 hp.2).trans (le_max_left _ _)
    have hint : |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))| ≤
        ((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'| := by
      have hint0 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun r => r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)))
        (C := (min κ' κ)⁻¹ * (2 * π⁻¹)) (a := κ') (b := κ) fun r hr => by
          have hr_pos : 0 < r := lt_of_lt_of_le hmin hr.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hr_pos)]
          have hsub_le : |gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2)| ≤ 2 * π⁻¹ := by
            have h1 := gkerDerivK_nonneg r (p.1 - p.2)
            have h2 := gkerDerivK_le r (p.1 - p.2)
            have h3 := gkerDerivK_nonneg r (p.1 + p.2)
            have h4 := gkerDerivK_le r (p.1 + p.2)
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul (inv_anti₀ hmin hr.1.le) hsub_le (abs_nonneg _) (by positivity)
      simpa [Real.norm_eq_abs] using hint0
    calc |S.P.φ p.1 * (∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))) * S.P.φ p.2|
        = |S.P.φ p.1| * |∫ r in κ'..κ, r⁻¹ * (gkerDerivK r (p.1 - p.2) - gkerDerivK r (p.1 + p.2))| * |S.P.φ p.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ M0 * (((min κ' κ)⁻¹ * (2 * π⁻¹)) * |κ - κ'|) * M0 :=
          mul_le_mul (mul_le_mul hφ1 hint (abs_nonneg _) (le_max_right _ _)) hφ2 (abs_nonneg _) (by positivity)
      _ = M0 ^ 2 * (2 * π⁻¹) * |κ - κ'| / min κ' κ := by rw [div_eq_mul_inv]; ring
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  refine add_le_add le_rfl ?_
  refine (symmIntOpCLM_opNorm_le hle _ _ (by positivity) hbd).trans_eq ?_
  ring

/-- Continuity of `t ↦ opDCLM hS (κ t) (B t)` and `t ↦ opKCLM hS (κ t) (B t)` on `Icc a b`. -/
lemma continuousOn_opDK_clm {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {a b : ℝ} {κ B : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hB_cont : ContinuousOn B (Icc a b))
    (hκ_pos : ∀ t ∈ Icc a b, 0 < κ t) (hB_nn : ∀ t ∈ Icc a b, 0 ≤ B t) :
    ContinuousOn (fun t => if h : 0 < κ t ∧ 0 ≤ B t then opDCLM hS h.1 h.2 else 0) (Icc a b) ∧
    ContinuousOn (fun t => if h : 0 < κ t ∧ 0 ≤ B t then opKCLM hS h.1 h.2 else 0) (Icc a b) := by
  have hmk : ∀ (op : ∀ {κ B : ℝ}, 0 < κ → 0 ≤ B → L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi),
      (∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ {κ' κ B' B : ℝ} (hκ' : 0 < κ') (hκ : 0 < κ) (hB' : 0 ≤ B') (hB : 0 ≤ B),
        ‖op hκ hB - op hκ' hB'‖ ≤ |B - B'| * ‖opMultY hS‖ + C_op * |κ - κ'| / min κ' κ) →
      ContinuousOn (fun t => if h : 0 < κ t ∧ 0 ≤ B t then op h.1 h.2 else 0) (Icc a b) := by
    intro op ⟨C_op, hCop_nn, hsub⟩
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have h0 : 0 < κ t₀ ∧ 0 ≤ B t₀ := ⟨hκ_pos t₀ ht₀, hB_nn t₀ ht₀⟩
    set K_B : ℝ := ‖opMultY hS‖ + 1
    set K_κ : ℝ := (C_op + 1) * (2 / κ t₀)
    have hKB : 0 < K_B := by positivity
    have hKκ : 0 < K_κ := by have := h0.1; positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.1 hκ_cont t₀ ht₀ (min (κ t₀ / 2) (ε / (2 * K_κ))) (by have := h0.1; positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.1 hB_cont t₀ ht₀ (ε / (2 * K_B)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hd => ?_⟩
    have h_t : 0 < κ t ∧ 0 ≤ B t := ⟨hκ_pos t ht, hB_nn t ht⟩
    rw [dist_eq_norm, dite_eq_left h_t, dite_eq_left h0]
    have hdκ : |κ t - κ t₀| < min (κ t₀ / 2) (ε / (2 * K_κ)) := by
      simpa [Real.dist_eq] using h1 t ht (lt_of_lt_of_le hd (min_le_left _ _))
    have hdB : |B t - B t₀| < ε / (2 * K_B) := by
      simpa [Real.dist_eq] using h2 t ht (lt_of_lt_of_le hd (min_le_right _ _))
    have hmin_ge : κ t₀ / 2 ≤ min (κ t₀) (κ t) :=
      le_min (by linarith [h0.1]) (by linarith [(abs_lt.1 (lt_of_lt_of_le hdκ (min_le_left _ _))).1])
    have hT1 : |B t - B t₀| * ‖opMultY hS‖ < ε / 2 := by
      have hle1 : |B t - B t₀| * ‖opMultY hS‖ ≤ |B t - B t₀| * K_B :=
        mul_le_mul_of_nonneg_left (by dsimp [K_B]; linarith) (abs_nonneg _)
      calc |B t - B t₀| * ‖opMultY hS‖ ≤ |B t - B t₀| * K_B := hle1
        _ < (ε / (2 * K_B)) * K_B := mul_lt_mul_of_pos_right hdB hKB
        _ = ε / 2 := by field_simp [hKB.ne']
    have hT2 : C_op * |κ t - κ t₀| / min (κ t₀) (κ t) < ε / 2 := by
      have hinv : (min (κ t₀) (κ t))⁻¹ ≤ 2 / κ t₀ := by
        calc (min (κ t₀) (κ t))⁻¹ ≤ (κ t₀ / 2)⁻¹ := inv_anti₀ (half_pos h0.1) hmin_ge
          _ = 2 / κ t₀ := by rw [inv_div]
      calc C_op * |κ t - κ t₀| / min (κ t₀) (κ t)
          = C_op * (min (κ t₀) (κ t))⁻¹ * |κ t - κ t₀| := by rw [div_eq_mul_inv]; ring
        _ ≤ (C_op + 1) * (2 / κ t₀) * |κ t - κ t₀| := by
            have hc1 : C_op * (min (κ t₀) (κ t))⁻¹ ≤ (C_op + 1) * (2 / κ t₀) :=
              mul_le_mul (by linarith) hinv (inv_nonneg.2 (lt_min h0.1 h_t.1).le) (by positivity)
            exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
        _ = K_κ * |κ t - κ t₀| := rfl
        _ < K_κ * (ε / (2 * K_κ)) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdκ (min_le_right _ _)) hKκ
        _ = ε / 2 := by field_simp [hKκ.ne']
    exact (hsub h0.1 h_t.1 h0.2 h_t.2).trans_lt (by linarith)
  exact ⟨hmk (fun hκ hB => opDCLM hS hκ hB) (opDCLM_sub_opNorm_le hS),
         hmk (fun hκ hB => opKCLM hS hκ hB) (opKCLM_sub_opNorm_le' hS)⟩

/-- Bounded multiplication by `|S.UB B y| * φ(y)²` on `L2E S.P.lo S.P.hi`. -/
def mulUBPhi2CLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B : ℝ) :
    L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi :=
  mulL2CLM hS.strip.lo_pos (fun y => |S.UB B y| * S.P.φ y ^ 2)
    (((stripUB_contDiff hS B).continuous.abs.mul (hS.strip.φ_smooth.continuous.pow 2)).continuousOn)

/-- Bounded multiplication by `S.P.p` on `L2E S.P.lo S.P.hi`. -/
def mulPCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    L2E S.P.lo S.P.hi →L[ℝ] L2E S.P.lo S.P.hi :=
  mulL2CLM hS.strip.lo_pos S.P.p (profileP_contDiff hS.strip).continuous.continuousOn

/-- **Exact `ℬ_n` pairing identity on `symE`:**
For any `a, h : L2E S.P.lo S.P.hi`, `κ > 0`, `B ≥ 0`:
`⟪evenSign a, opDCLM (evenSign h)⟫ + ⟪oddSign a, opKCLM (oddSign h)⟫ =
  ⟪mulUBPhi2CLM hS B a, h⟫ - ⟪mulPCLM hS a, gkerConvL2CLM κ (mulPCLM hS h)⟫`. -/
theorem opDK_even_odd_inner_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (a h : L2E S.P.lo S.P.hi) :
    ⟪evenSignL2CLM hS a, opDCLM hS hκ hB (evenSignL2CLM hS h)⟫ +
      ⟪oddSignL2CLM hS a, opKCLM hS hκ hB (oddSignL2CLM hS h)⟫ =
      ⟪mulUBPhi2CLM hS B a, h⟫ -
      ⟪mulPCLM hS a, gkerConvL2CLM hS.strip.lo_pos hκ (mulPCLM hS h)⟫ := by
  have hlo := hS.strip.lo_pos
  have hle := hS.strip.lo_lt_hi.le
  have hsub : Icc S.P.lo S.P.hi ⊆ symE S.P.lo S.P.hi := by rw [symE_eq_union hlo]; exact subset_union_right
  have hsymE_int_split : ∀ {g : ℝ → ℝ}, IntegrableOn g (symE S.P.lo S.P.hi) volume →
      (∫ y in symE S.P.lo S.P.hi, g y) =
        (∫ y in Icc S.P.lo S.P.hi, g y) + (∫ y in Icc S.P.lo S.P.hi, g (-y)) := by
    intro g hg
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-S.P.hi) (-S.P.lo) = Icc S.P.lo S.P.hi := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro hy <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Icc (-S.P.hi) (-S.P.lo))
    rw [hpre] at hmp
    rw [symE_eq_union hlo, setIntegral_union (by
      rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, hy2.1]) measurableSet_Icc
      (hg.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
      (hg.mono_set hsub), add_comm]
    congr 1
    exact (hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding g).symm
  -- Rewrite LHS via `opDCLM_coeFn` and `opKCLM_coeFn`
  have hL : ⟪evenSignL2CLM hS a, opDCLM hS hκ hB (evenSignL2CLM hS h)⟫ +
      ⟪oddSignL2CLM hS a, opKCLM hS hκ hB (oddSignL2CLM hS h)⟫ =
      2 * ∫ y in Icc S.P.lo S.P.hi,
        (((evenSignL2CLM hS a : ℝ → ℝ) y * S.opD κ B (evenSignL2CLM hS h : ℝ → ℝ) y) +
         ((oddSignL2CLM hS a : ℝ → ℝ) y * S.opK κ B (oddSignL2CLM hS h : ℝ → ℝ) y)) := by
    rw [L2Eplus_inner_eq hle, L2Eplus_inner_eq hle,
      intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    have h1 : (∫ y in Icc S.P.lo S.P.hi, (evenSignL2CLM hS a : ℝ → ℝ) y *
          ((opDCLM hS hκ hB (evenSignL2CLM hS h) : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y) =
        ∫ y in Icc S.P.lo S.P.hi, (evenSignL2CLM hS a : ℝ → ℝ) y * S.opD κ B (evenSignL2CLM hS h : ℝ → ℝ) y := by
      refine integral_congr_ae ?_
      filter_upwards [opDCLM_coeFn hS hκ hB (evenSignL2CLM hS h)] with y hy; rw [hy]
    have h2 : (∫ y in Icc S.P.lo S.P.hi, (oddSignL2CLM hS a : ℝ → ℝ) y *
          ((opKCLM hS hκ hB (oddSignL2CLM hS h) : L2Eplus S.P.lo S.P.hi) : ℝ → ℝ) y) =
        ∫ y in Icc S.P.lo S.P.hi, (oddSignL2CLM hS a : ℝ → ℝ) y * S.opK κ B (oddSignL2CLM hS h : ℝ → ℝ) y := by
      refine integral_congr_ae ?_
      filter_upwards [opKCLM_coeFn hS hκ hB (oddSignL2CLM hS h)] with y hy; rw [hy]
    have hint1 : IntegrableOn (fun y => (evenSignL2CLM hS a : ℝ → ℝ) y *
        S.opD κ B (evenSignL2CLM hS h : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume :=
      ((L2Eplus_is_L2 (evenSignL2CLM hS a)).integrable_mul (L2Eplus_is_L2 (opDCLM hS hκ hB (evenSignL2CLM hS h)))).congr
        (by filter_upwards [opDCLM_coeFn hS hκ hB (evenSignL2CLM hS h)] with y hy; simp only [Pi.mul_apply, hy])
    have hint2 : IntegrableOn (fun y => (oddSignL2CLM hS a : ℝ → ℝ) y *
        S.opK κ B (oddSignL2CLM hS h : ℝ → ℝ) y) (Icc S.P.lo S.P.hi) volume :=
      ((L2Eplus_is_L2 (oddSignL2CLM hS a)).integrable_mul (L2Eplus_is_L2 (opKCLM hS hκ hB (oddSignL2CLM hS h)))).congr
        (by filter_upwards [opKCLM_coeFn hS hκ hB (oddSignL2CLM hS h)] with y hy; simp only [Pi.mul_apply, hy])
    rw [h1, h2, ← mul_add, ← integral_add hint1 hint2]
  -- Rewrite RHS as `∫_{Icc lo hi}` using `hsymE_int_split`
  set mul_w : L2E S.P.lo S.P.hi := mulUBPhi2CLM hS B a
  set pa : L2E S.P.lo S.P.hi := mulPCLM hS a
  set ph : L2E S.P.lo S.P.hi := mulPCLM hS h
  have hmul_w_ae : (mul_w : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
      fun y => |S.UB B y| * S.P.φ y ^ 2 * (a : ℝ → ℝ) y := mulL2CLM_coeFn hlo _ _ a
  have hpa_ae : (pa : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
      fun y => S.P.p y * (a : ℝ → ℝ) y := mulL2CLM_coeFn hlo _ _ a
  have hph_ae : (ph : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
      fun y => S.P.p y * (h : ℝ → ℝ) y := mulL2CLM_coeFn hlo _ _ h
  have hR1 : ⟪mul_w, h⟫ = ∫ y in symE S.P.lo S.P.hi, |S.UB B y| * S.P.φ y ^ 2 * (a : ℝ → ℝ) y * (h : ℝ → ℝ) y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmul_w_ae] with y hy
    simp only [RCLike.inner_apply, conj_trivial]; rw [hy]; ring
  have hR1_int : IntegrableOn (fun y => |S.UB B y| * S.P.φ y ^ 2 * (a : ℝ → ℝ) y * (h : ℝ → ℝ) y)
      (symE S.P.lo S.P.hi) volume := by
    have h0 := (Lp.memLp mul_w).integrable_mul (Lp.memLp h)
    refine h0.congr ?_
    filter_upwards [hmul_w_ae] with y hy; simp only [Pi.mul_apply, hy]
  have hR2 : ⟪pa, gkerConvL2CLM hlo hκ ph⟫ =
      ∫ y in symE S.P.lo S.P.hi,
        (S.P.p y * (a : ℝ → ℝ) y) * (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hpa_ae, gkerConvL2CLM_coeFn hlo hκ ph] with y hya hyg
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hya, hyg]
    have hcongr_t : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (ph : ℝ → ℝ) t) =
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t) := by
      refine integral_congr_ae ?_
      filter_upwards [hph_ae] with t ht; rw [ht]
    rw [hcongr_t]; ring
  have hR2_int : IntegrableOn (fun y => (S.P.p y * (a : ℝ → ℝ) y) *
      (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)))
      (symE S.P.lo S.P.hi) volume := by
    have h0 := (Lp.memLp pa).integrable_mul (Lp.memLp (gkerConvL2CLM hlo hκ ph))
    refine h0.congr ?_
    filter_upwards [hpa_ae, gkerConvL2CLM_coeFn hlo hκ ph] with y hya hyg
    simp only [Pi.mul_apply, hya, hyg]
    have hcongr_t : (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (ph : ℝ → ℝ) t) =
        ∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t) := by
      refine integral_congr_ae ?_
      filter_upwards [hph_ae] with t ht; rw [ht]
    rw [hcongr_t]
  have hR12_int : IntegrableOn (fun y => |S.UB B y| * S.P.φ y ^ 2 * (a : ℝ → ℝ) y * (h : ℝ → ℝ) y -
      (S.P.p y * (a : ℝ → ℝ) y) * (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)))
      (symE S.P.lo S.P.hi) volume := hR1_int.sub hR2_int
  rw [hL, show ⟪mulUBPhi2CLM hS B a, h⟫ = ⟪mul_w, h⟫ from rfl,
    show ⟪mulPCLM hS a, gkerConvL2CLM hlo hκ (mulPCLM hS h)⟫ = ⟪pa, gkerConvL2CLM hlo hκ ph⟫ from rfl,
    hR1, hR2, ← integral_sub hR1_int hR2_int, hsymE_int_split hR12_int]
  have hsub_pos : IntegrableOn (fun y => |S.UB B y| * S.P.φ y ^ 2 * (a : ℝ → ℝ) y * (h : ℝ → ℝ) y -
      (S.P.p y * (a : ℝ → ℝ) y) * (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)))
      (Icc S.P.lo S.P.hi) volume := (hR1_int.sub hR2_int).mono_set hsub
  have hsub_neg : IntegrableOn (fun y => |S.UB B (-y)| * S.P.φ (-y) ^ 2 * (a : ℝ → ℝ) (-y) * (h : ℝ → ℝ) (-y) -
      (S.P.p (-y) * (a : ℝ → ℝ) (-y)) * (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (-y - t) * (S.P.p t * (h : ℝ → ℝ) t)))
      (Icc S.P.lo S.P.hi) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc (-S.P.hi) (-S.P.lo) = Icc S.P.lo S.P.hi := by
      ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro hy <;> constructor <;> linarith
    have hmp := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Icc (-S.P.hi) (-S.P.lo))
    rw [hpre] at hmp
    exact (hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).2
      ((hR1_int.sub hR2_int).mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
  rw [← integral_add hsub_pos hsub_neg, ← integral_const_mul]
  -- Prepare a.e. split of `gkerRaw κ (±y - t)` integrals on `Icc lo hi`
  have hsplit : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
      (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)) =
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))) ∧
      (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (-y - t) * (S.P.p t * (h : ℝ → ℝ) t)) =
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))) := by
    have hsplit_one : ∀ (z : ℝ),
        IntegrableOn (fun t => gkerRaw κ (z - t) * (S.P.p t * (h : ℝ → ℝ) t)) (symE S.P.lo S.P.hi) volume →
        (∫ t in symE S.P.lo S.P.hi, gkerRaw κ (z - t) * (S.P.p t * (h : ℝ → ℝ) t)) =
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (z - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
          (∫ t in S.P.lo..S.P.hi, gkerRaw κ (z + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))) := by
      intro z hz_int
      rw [hsymE_int_split hz_int, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
      have hp_pos : (∫ t in S.P.lo..S.P.hi, gkerRaw κ (z - t) * (S.P.p t * (h : ℝ → ℝ) t)) =
          ∫ t in S.P.lo..S.P.hi, gkerRaw κ (z - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hle] at ht
        unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hlo ht.1), one_mul]
      have hp_neg : (∫ t in S.P.lo..S.P.hi, gkerRaw κ (z - -t) * (S.P.p (-t) * (h : ℝ → ℝ) (-t))) =
          -(∫ t in S.P.lo..S.P.hi, gkerRaw κ (z + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hle] at ht
        rw [sub_neg_eq_add, profileP_odd hS.strip t]
        unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hlo ht.1)]; ring
      rw [hp_pos, hp_neg, sub_eq_add_neg]
    have hph_L2 : MemLp (fun t => S.P.p t * (h : ℝ → ℝ) t) 2 (volume.restrict (symE S.P.lo S.P.hi)) :=
      (Lp.memLp ph).ae_eq hph_ae
    have hconv_ae := (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 hph_L2).1
    have hconv_pos : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun t => gkerRaw κ (y - t) * (S.P.p t * (h : ℝ → ℝ) t)) (symE S.P.lo S.P.hi) volume :=
      ae_restrict_of_ae hconv_ae
    have hconv_neg : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun t => gkerRaw κ (-y - t) * (S.P.p t * (h : ℝ → ℝ) t)) (symE S.P.lo S.P.hi) volume :=
      ae_restrict_of_ae ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hconv_ae)
    filter_upwards [hconv_pos, hconv_neg] with y hp hn
    refine ⟨hsplit_one y hp, ?_⟩
    rw [hsplit_one (-y) hn]
    have h1 : (∫ t in S.P.lo..S.P.hi, gkerRaw κ (-y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) =
        ∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t) :=
      intervalIntegral.integral_congr fun t _ => by rw [show -y - t = -(y + t) by ring, gkerRaw_neg]
    have h2 : (∫ t in S.P.lo..S.P.hi, gkerRaw κ (-y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))) =
        ∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t)) :=
      intervalIntegral.integral_congr fun t _ => by rw [show -y + t = -(y - t) by ring, gkerRaw_neg]
    rw [h1, h2]
  -- Integrability of `gkerRaw κ (y ± t) * (φ t ^ 2 * h (±t))` on `Icc lo hi` for a.e. `y`
  have hL2_φ2_pos : MemLp (fun t => S.P.φ t ^ 2 * (h : ℝ → ℝ) t) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
    have hh_p : MemLp (h : ℝ → ℝ) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
      (Lp.memLp h).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (hh_p.norm.const_mul (max M 0 ^ 2)).mono'
      ((hS.strip.φ_smooth.continuous.pow 2).aestronglyMeasurable.mul hh_p.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |S.P.φ t| ≤ max M 0 := (show |S.P.φ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (abs_nonneg _)
  have hL2_φ2_neg : MemLp (fun t => S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t)) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
    have hmp_symE : MeasurePreserving Neg.neg (volume.restrict (symE S.P.lo S.P.hi))
        (volume.restrict (symE S.P.lo S.P.hi)) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' symE S.P.lo S.P.hi = symE S.P.lo S.P.hi := by
        ext y; simp [symE]
      simpa [hpre] using (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (symE S.P.lo S.P.hi)
    have hh_n : MemLp (fun t => (h : ℝ → ℝ) (-t)) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
      ((Lp.memLp h).comp_measurePreserving hmp_symE).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (hh_n.norm.const_mul (max M 0 ^ 2)).mono'
      ((hS.strip.φ_smooth.continuous.pow 2).aestronglyMeasurable.mul hh_n.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : |S.P.φ t| ≤ max M 0 := (show |S.P.φ t| ≤ M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_le.1 h1, le_max_right M 0]) (abs_nonneg _)
  have hint_conv : ∀ {F : ℝ → ℝ}, MemLp F 2 (volume.restrict (Icc S.P.lo S.P.hi)) →
      ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntervalIntegrable (fun t => gkerRaw κ (y - t) * F t) volume S.P.lo S.P.hi ∧
        IntervalIntegrable (fun t => gkerRaw κ (y + t) * F t) volume S.P.lo S.P.hi := fun {F} hF => by
    have h1 := ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
      (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ).1 hF).1
    have h2 : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
        IntegrableOn (fun t => gkerRaw κ (y + t) * F t) (Icc S.P.lo S.P.hi) volume := by
      filter_upwards [ae_restrict_of_ae (s := Icc S.P.lo S.P.hi)
        ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
          (l2_conv_bound measurableSet_Icc (gkerRaw_L1_integral hκ).1 hF).1)] with y hy
      exact hy.congr_fun (fun t _ => by dsimp only; rw [show -y - t = -(y + t) by ring, gkerRaw_neg]) measurableSet_Icc
    filter_upwards [h1, h2] with y ha hb
    exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 ha,
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hb⟩
  have hI_p := hint_conv hL2_φ2_pos
  have hI_n := hint_conv hL2_φ2_neg
  refine integral_congr_ae ?_
  filter_upwards [evenSignL2CLM_coeFn hS a, oddSignL2CLM_coeFn hS a,
    evenSignL2CLM_coeFn hS h, oddSignL2CLM_coeFn hS h,
    hsplit, hI_p, hI_n, ae_restrict_mem measurableSet_Icc] with y hae hao hhe hho hsp hIp hIn hy
  rw [hae, hao]
  unfold Shear.opD Shear.opK Shear.Gev Shear.God
  rw [hS.hg, hhe, hho, hsp.1, hsp.2, stripUB_odd hS B y, abs_neg, hS.strip.φ_even,
    profileP_odd hS.strip y]
  have hp_pos : S.P.p y = S.P.φ y ^ 2 := by
    unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hlo hy.1), one_mul]
  rw [hp_pos]
  have hGev_eq : (∫ t in S.P.lo..S.P.hi,
        (gker κ (y - t) + gker κ (y + t)) * (S.P.φ t * ((evenSignL2CLM hS h : ℝ → ℝ) t))) =
      (1 / 2 : ℝ) * (((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t)))) +
        ((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))))) := by
    rw [← intervalIntegral.integral_sub hIp.1 hIn.2, ← intervalIntegral.integral_sub hIp.2 hIn.1,
      ← intervalIntegral.integral_add (hIp.1.sub hIn.2) (hIp.2.sub hIn.1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_ev : ∀ᵐ t ∂volume, t ∈ uIoc S.P.lo S.P.hi →
        (evenSignL2CLM hS h : ℝ → ℝ) t = (1 / 2 : ℝ) * S.P.φ t * ((h : ℝ → ℝ) t - (h : ℝ → ℝ) (-t)) := by
      rw [uIoc_of_le hle, ← MeasureTheory.ae_restrict_iff' measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact evenSignL2CLM_coeFn hS h
    filter_upwards [hae_ev] with t ht hmem
    rw [ht hmem]; have hg : ∀ v, gker κ v = gkerRaw κ v := fun _ => rfl; simp_rw [hg]; ring
  have hGod_eq : (∫ t in S.P.lo..S.P.hi,
        (gker κ (y - t) - gker κ (y + t)) * (S.P.φ t * ((oddSignL2CLM hS h : ℝ → ℝ) t))) =
      (1 / 2 : ℝ) * (((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t)))) -
        ((∫ t in S.P.lo..S.P.hi, gkerRaw κ (y + t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) t)) -
        (∫ t in S.P.lo..S.P.hi, gkerRaw κ (y - t) * (S.P.φ t ^ 2 * (h : ℝ → ℝ) (-t))))) := by
    rw [← intervalIntegral.integral_sub hIp.1 hIn.2, ← intervalIntegral.integral_sub hIp.2 hIn.1,
      ← intervalIntegral.integral_sub (hIp.1.sub hIn.2) (hIp.2.sub hIn.1),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae_od : ∀ᵐ t ∂volume, t ∈ uIoc S.P.lo S.P.hi →
        (oddSignL2CLM hS h : ℝ → ℝ) t = (1 / 2 : ℝ) * S.P.φ t * ((h : ℝ → ℝ) t + (h : ℝ → ℝ) (-t)) := by
      rw [uIoc_of_le hle, ← MeasureTheory.ae_restrict_iff' measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact oddSignL2CLM_coeFn hS h
    filter_upwards [hae_od] with t ht hmem
    rw [ht hmem]; have hg : ∀ v, gker κ v = gkerRaw κ v := fun _ => rfl; simp_rw [hg]; ring
  rw [hGev_eq, hGod_eq]; ring

/-- Symmetry of `gkerConvL2CLM` on `L2E lo hi` (from evenness `gkerRaw κ (-v) = gkerRaw κ v`). -/
lemma gkerConvL2CLM_isSymmetric {lo hi : ℝ} (hlo : 0 < lo) {κ : ℝ} (hκ : 0 < κ)
    (u v : L2E lo hi) :
    ⟪u, gkerConvL2CLM hlo hκ v⟫ = ⟪gkerConvL2CLM hlo hκ u, v⟫ := by
  have h1 : ⟪u, gkerConvL2CLM hlo hκ v⟫ =
      ∫ y in symE lo hi, (u : ℝ → ℝ) y * ∫ t in symE lo hi, gkerRaw κ (y - t) * (v : ℝ → ℝ) t := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gkerConvL2CLM_coeFn hlo hκ v] with y hy
    simp only [RCLike.inner_apply, conj_trivial]; rw [hy]; ring
  have h2 : ⟪gkerConvL2CLM hlo hκ u, v⟫ =
      ∫ t in symE lo hi, (v : ℝ → ℝ) t * ∫ y in symE lo hi, gkerRaw κ (t - y) * (u : ℝ → ℝ) y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gkerConvL2CLM_coeFn hlo hκ u] with t ht
    simp only [RCLike.inner_apply, conj_trivial]; rw [ht]
  rw [h1, h2]
  -- Fubini on `symE lo hi ×ˢ symE lo hi`
  set μE := volume.restrict (symE lo hi)
  have hprod_int : Integrable (fun q : ℝ × ℝ => (u : ℝ → ℝ) q.1 * gkerRaw κ (q.1 - q.2) * (v : ℝ → ℝ) q.2)
      (μE.prod μE) := by
    have hmeas : AEStronglyMeasurable
        (fun q : ℝ × ℝ => (u : ℝ → ℝ) q.1 * gkerRaw κ (q.1 - q.2) * (v : ℝ → ℝ) q.2) (μE.prod μE) := by
      have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => (u : ℝ → ℝ) q.1) (μE.prod μE) :=
        (Lp.aestronglyMeasurable u).comp_fst
      have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ => (v : ℝ → ℝ) q.2) (μE.prod μE) :=
        (Lp.aestronglyMeasurable v).comp_snd
      have hm3 : AEStronglyMeasurable (fun q : ℝ × ℝ => gkerRaw κ (q.1 - q.2)) (μE.prod μE) := by
        let K' := (gkerRaw_L1_integral hκ).1.aestronglyMeasurable.mk (gkerRaw κ)
        have hK'_sm : StronglyMeasurable (fun p : ℝ × ℝ => K' (p.1 - p.2)) :=
          ((gkerRaw_L1_integral hκ).1.aestronglyMeasurable.stronglyMeasurable_mk).comp_measurable
            (measurable_fst.sub measurable_snd)
        refine ⟨fun p => K' (p.1 - p.2), hK'_sm, ?_⟩
        have hnull : volume {v : ℝ | gkerRaw κ v ≠ K' v} = 0 :=
          ae_iff.1 (gkerRaw_L1_integral hκ).1.aestronglyMeasurable.ae_eq_mk
        set N0 := toMeasurable volume {v : ℝ | gkerRaw κ v ≠ K' v}
        have hN0_m : MeasurableSet N0 := measurableSet_toMeasurable _ _
        have hN0_0 : volume N0 = 0 := by rw [measure_toMeasurable, hnull]
        have hae_vol : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 - p.2 ∉ N0 := by
          have hswap : ∀ᵐ p : ℝ × ℝ ∂(μE.prod volume), p.2 - p.1 ∉ N0 := by
            have hpre_swap : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∉ N0} :=
              (measurable_snd.sub measurable_fst) hN0_m.compl
            rw [Measure.ae_prod_iff_ae_ae hpre_swap]
            filter_upwards with t
            have h2 : volume ((fun y => y - t) ⁻¹' N0) = 0 := by
              rw [(MeasureTheory.measurePreserving_sub_right volume t).measure_preimage hN0_m.nullMeasurableSet, hN0_0]
            rw [ae_iff]
            show volume {y : ℝ | ¬ y - t ∉ N0} = 0
            simpa [Set.preimage] using h2
          exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := μE)).quasiMeasurePreserving.ae hswap
        filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hae_vol] with p hp
        by_contra hne; exact hp (subset_toMeasurable _ _ hne)
      exact (hm1.mul hm3).mul hm2
    refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
    · have hconv_ae := (l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 (Lp.memLp v)).1
      filter_upwards [ae_restrict_of_ae hconv_ae] with y hy
      have h3 := hy.const_mul ((u : ℝ → ℝ) y)
      refine h3.congr (Eventually.of_forall fun t => by ring)
    · have hconv_abs := l2_conv_bound (measurableSet_symE hlo) (gkerRaw_L1_integral hκ).1 (Lp.memLp v).norm
      have hL2_norm : MemLp (fun y => ∫ t in symE lo hi, gkerRaw κ (y - t) * ‖(v : ℝ → ℝ) t‖) 2 μE :=
        hconv_abs.2.1.mono_measure Measure.restrict_le_self
      have hint_abs := (Lp.memLp u).norm.integrable_mul hL2_norm
      refine hint_abs.mono' (hmeas.norm.integral_prod_right') ?_
      filter_upwards [ae_restrict_of_ae hconv_abs.1] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hrew : (∫ t in symE lo hi, ‖(u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t‖) =
          ‖(u : ℝ → ℝ) y‖ * ∫ t in symE lo hi, gkerRaw κ (y - t) * ‖(v : ℝ → ℝ) t‖ := by
        calc ∫ t in symE lo hi, ‖(u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t‖
            = ∫ t in symE lo hi, ‖(u : ℝ → ℝ) y‖ * (gkerRaw κ (y - t) * ‖(v : ℝ → ℝ) t‖) := by
              refine integral_congr_ae (Eventually.of_forall fun t => ?_)
              have hg : ‖gkerRaw κ (y - t)‖ = gkerRaw κ (y - t) := by
                rw [Real.norm_eq_abs, abs_of_nonneg (gkerRaw_nonneg κ _)]
              simp only [norm_mul, hg]; ring
          _ = ‖(u : ℝ → ℝ) y‖ * ∫ t in symE lo hi, gkerRaw κ (y - t) * ‖(v : ℝ → ℝ) t‖ :=
              MeasureTheory.integral_const_mul _ _
      rw [hrew]
      exact le_rfl
  have hL_fub : (∫ y in symE lo hi, (u : ℝ → ℝ) y * ∫ t in symE lo hi, gkerRaw κ (y - t) * (v : ℝ → ℝ) t) =
      ∫ y in symE lo hi, ∫ t in symE lo hi, (u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    calc (u : ℝ → ℝ) y * ∫ t in symE lo hi, gkerRaw κ (y - t) * (v : ℝ → ℝ) t
        = ∫ t in symE lo hi, (u : ℝ → ℝ) y * (gkerRaw κ (y - t) * (v : ℝ → ℝ) t) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ t in symE lo hi, (u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t :=
          integral_congr_ae (Eventually.of_forall fun t => by ring)
  have hR_fub : (∫ t in symE lo hi, (v : ℝ → ℝ) t * ∫ y in symE lo hi, gkerRaw κ (t - y) * (u : ℝ → ℝ) y) =
      ∫ t in symE lo hi, ∫ y in symE lo hi, (u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    calc (v : ℝ → ℝ) t * ∫ y in symE lo hi, gkerRaw κ (t - y) * (u : ℝ → ℝ) y
        = ∫ y in symE lo hi, (v : ℝ → ℝ) t * (gkerRaw κ (t - y) * (u : ℝ → ℝ) y) :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ = ∫ y in symE lo hi, (u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t :=
          integral_congr_ae (Eventually.of_forall fun y => by
            have hg : gkerRaw κ (t - y) = gkerRaw κ (y - t) := by
              have h1 : t - y = -(y - t) := by ring
              rw [h1]; exact gkerRaw_neg κ (y - t)
            calc (v : ℝ → ℝ) t * (gkerRaw κ (t - y) * (u : ℝ → ℝ) y)
                = (v : ℝ → ℝ) t * (gkerRaw κ (y - t) * (u : ℝ → ℝ) y) := by rw [hg]
              _ = (u : ℝ → ℝ) y * gkerRaw κ (y - t) * (v : ℝ → ℝ) t := by ring)
  rw [hL_fub, hR_fub]
  exact integral_integral_swap hprod_int

/-! ### Part 2b: `L²(Cyl)` finite-mode synthesis, `galProj` weak-derivative modes, and periodic `x`-IBP -/

private lemma integral_finset_sum_cyl {ι : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) → Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert b t' hb ih =>
      intro ht
      simp_rw [Finset.sum_insert hb]
      exact (ht b (Finset.mem_insert_self b t')).add (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (hint_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- `L²(cylMeas)` synthesis of a finite high-frequency mode vector
`V : {n // n ∈ highFinset N K} → L2E lo hi × L2E lo hi`. -/
def galSynthL2 {lo hi : ℝ} (_hlo : 0 < lo) (N K : ℕ) (_hN : 1 ≤ N)
    (V : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    Lp ℝ 2 (cylMeas (N : ℝ) lo hi) :=
  ∑ n : {n : ℕ // n ∈ highFinset N K},
    ((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
        (Lp.memLp (V n).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _ +
     (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
        (Lp.memLp (V n).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _)

/-- `L²` a.e. formula for `galSynthL2 V`. -/
lemma galSynthL2_coeFn {lo hi : ℝ} (hlo : 0 < lo) (N K : ℕ) (hN : 1 ≤ N)
    (V : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
      fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
        (((V n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) +
         ((V n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N)) := by
  have hsum_ae : ∀ (s : Finset {n : ℕ // n ∈ highFinset N K})
      (f : {n : ℕ // n ∈ highFinset N K} → Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
      ((∑ n ∈ s, f n : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => ∑ n ∈ s, (f n : ℝ × ℝ → ℝ) q := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (cylMeas (N : ℝ) lo hi)] with q hq; simpa using hq
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with q h1 h2
      rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]
  have hterm : ∀ n : {n : ℕ // n ∈ highFinset N K},
      ((((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
            (Lp.memLp (V n).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _ +
         (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
            (Lp.memLp (V n).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _) :
          Lp ℝ 2 (cylMeas (N : ℝ) lo hi)) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => ((V n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) + ((V n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N) := fun n => by
    have h1_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
      (Lp.memLp (V n).1) (by fun_prop) (fun x => abs_cos_le_one _)
    have h2_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
      (Lp.memLp (V n).2) (by fun_prop) (fun x => abs_sin_le_one _)
    filter_upwards [Lp.coeFn_add (h1_lp.toLp _) (h2_lp.toLp _), h1_lp.coeFn_toLp, h2_lp.coeFn_toLp] with q h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have hall := Filter.eventually_all.2 hterm
  filter_upwards [hsum_ae Finset.univ _, hall] with q h1 h2
  rw [galSynthL2, h1]
  exact Finset.sum_congr rfl fun n _ => h2 n

/-- Exact Parseval norm squared of `galSynthL2 V`. -/
lemma galSynthL2_norm_sq {lo hi : ℝ} (hlo : 0 < lo) (N K : ℕ) (hN : 1 ≤ N)
    (V : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    ‖galSynthL2 hlo N K hN V‖ ^ 2 =
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K}, (‖(V n).1‖ ^ 2 + ‖(V n).2‖ ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hcongr : (∫ q, ⟪(galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q, (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, (∑ n : {n : ℕ // n ∈ highFinset N K},
        (((V n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) +
         ((V n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N))) ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V] with q hq
    rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hcongr]
  have hint_sq : Integrable (fun q : ℝ × ℝ => (∑ n : {n : ℕ // n ∈ highFinset N K},
      (((V n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) +
       ((V n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N))) ^ 2) (cylMeas (N : ℝ) lo hi) := by
    refine ((Lp.memLp (galSynthL2 hlo N K hN V)).integrable_sq).congr ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V] with q hq; rw [hq]
  rw [cylMeas, integral_prod_symm _ hint_sq]
  have hinner : ∀ y : ℝ,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), (∑ n : {n : ℕ // n ∈ highFinset N K},
        (((V n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * x / N) +
         ((V n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * x / N))) ^ 2) =
      π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((((V n).1 : ℝ → ℝ) y) ^ 2 + (((V n).2 : ℝ → ℝ) y) ^ 2) := fun y => by
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
    have hsum_eq : ∀ x : ℝ, (∑ n : {n : ℕ // n ∈ highFinset N K},
        (((V n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * x / N) +
         ((V n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * x / N))) =
        ∑ n ∈ highFinset N K,
          ((if h : n ∈ highFinset N K then ((V ⟨n, h⟩).1 : ℝ → ℝ) y else 0) * cos ((n : ℝ) * x / N) +
           (if h : n ∈ highFinset N K then ((V ⟨n, h⟩).2 : ℝ → ℝ) y else 0) * sin ((n : ℝ) * x / N)) := fun x => by
      rw [← Finset.sum_coe_sort (highFinset N K)]
      refine Finset.sum_congr rfl fun n _ => by simp only [n.2, ↓reduceDIte]
    simp_rw [hsum_eq]
    have hparse := integral_sq_trigSum N hN (highFinset N K)
      (fun n hn => by have := (mem_highFinset.1 hn).2; omega)
      (fun n => if h : n ∈ highFinset N K then ((V ⟨n, h⟩).1 : ℝ → ℝ) y else 0)
      (fun n => if h : n ∈ highFinset N K then ((V ⟨n, h⟩).2 : ℝ → ℝ) y else 0)
    rw [hparse, ← Finset.sum_coe_sort (highFinset N K)]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by simp only [n.2, ↓reduceDIte]
  simp_rw [hinner]
  have hcm := MeasureTheory.integral_const_mul (μ := volume.restrict (symE lo hi)) (π * (N : ℝ))
    (fun y => ∑ n : {n : ℕ // n ∈ highFinset N K}, ((((V n).1 : ℝ → ℝ) y) ^ 2 + (((V n).2 : ℝ → ℝ) y) ^ 2))
  rw [hcm, integral_finset_sum_cyl (s := Finset.univ)
    (f := fun (n : {n : ℕ // n ∈ highFinset N K}) y => (((V n).1 : ℝ → ℝ) y) ^ 2 + (((V n).2 : ℝ → ℝ) y) ^ 2)
    (fun n _ => ((Lp.memLp (V n).1).integrable_sq).add ((Lp.memLp (V n).2).integrable_sq))]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_add (Lp.memLp (V n).1).integrable_sq (Lp.memLp (V n).2).integrable_sq]
  have h1 : (∫ y in symE lo hi, (((V n).1 : ℝ → ℝ) y) ^ 2) = ‖(V n).1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun y => by
      simp only [RCLike.inner_apply, conj_trivial, sq])
  have h2 : (∫ y in symE lo hi, (((V n).2 : ℝ → ℝ) y) ^ 2) = ‖(V n).2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun y => by
      simp only [RCLike.inner_apply, conj_trivial, sq])
  rw [h1, h2]

/-- Modewise `(i, j)`-derivative `L²(symE)` vector of `U : GalH lo hi N K r` (`j ≤ r`). -/
def galDerivModes {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ)
    (i j : ℕ) (U : GalH lo hi N K r) :
    {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi := fun n =>
  (H1D.derivL2CLM hlo hlt r j (((galDxCLM (lo := lo) (hi := hi) N K r)^[i] U) n).1,
   H1D.derivL2CLM hlo hlt r j (((galDxCLM (lo := lo) (hi := hi) N K r)^[i] U) n).2)

/-- Norm-squared identity for `galDerivModes`: `galDxCLM^[i]` multiplies mode `n` norm squared
by `(n / N)^(2 i)`. -/
lemma galDerivModes_norm_sq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ)
    (i j : ℕ) (U : GalH lo hi N K r) (n : {n : ℕ // n ∈ highFinset N K}) :
    ‖(galDerivModes hlo hlt N K r i j U n).1‖ ^ 2 + ‖(galDerivModes hlo hlt N K r i j U n).2‖ ^ 2 =
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) := by
  induction i with
  | zero => simp [galDerivModes]
  | succ i ih =>
    have hstep : (((galDxCLM (lo := lo) (hi := hi) N K r)^[i + 1] U) n) =
        (((n.1 : ℝ) / N) • (((galDxCLM (lo := lo) (hi := hi) N K r)^[i] U) n).2,
         -(((n.1 : ℝ) / N) • (((galDxCLM (lo := lo) (hi := hi) N K r)^[i] U) n).1)) := by
      rw [Function.iterate_succ_apply', galDxCLM_apply]
      exact Prod.ext rfl (neg_smul _ _)
    dsimp only [galDerivModes] at ih ⊢
    rw [hstep, map_smul, map_neg, map_smul, norm_neg, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.1 : ℝ) / N)]
    have hrew : ((n.1 : ℝ) / N * ‖H1D.derivL2CLM hlo hlt r j (((galDxCLM N K r)^[i] U) n).2‖) ^ 2 +
        ((n.1 : ℝ) / N * ‖H1D.derivL2CLM hlo hlt r j (((galDxCLM N K r)^[i] U) n).1‖) ^ 2 =
        ((n.1 : ℝ) / N) ^ 2 *
          (‖H1D.derivL2CLM hlo hlt r j (((galDxCLM N K r)^[i] U) n).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j (((galDxCLM N K r)^[i] U) n).2‖ ^ 2) := by ring
    rw [hrew, ih, ← mul_assoc, ← pow_add]
    congr 2; omega

/-- `galSynthL2 (galDerivModes i j U)` is the exact weak `(i, j)`-derivative of `galSynth U`. -/
lemma galSynthL2_galDerivModes_hasWeakDxy {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (U : GalH lo hi N K r)
    (i j : ℕ) (hj : j ≤ r) :
    HasWeakDxy (N : ℝ) lo hi i j (galSynth N K r U)
      (galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  induction i generalizing U with
  | zero =>
    intro ψ hψ
    have hgal_eq : ∀ q : ℝ × ℝ, q.2 ∈ symE lo hi →
        galSynth N K r U q = ∑ n : {n : ℕ // n ∈ highFinset N K},
          (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N) +
           H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) := fun q hq => by
      simp [galSynth, hq]
    have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hψ_lp := isCylTest_memLp (N := (N : ℝ)) hlo hψ
    have hL : (∫ q, (galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r 0 j U) : ℝ × ℝ → ℝ) q * ψ q
          ∂(cylMeas (N : ℝ) lo hi)) =
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((∫ q, (((H1D.derivL2CLM hlo hlt r j (U n).1 : L2E lo hi) : ℝ → ℝ) q.2 *
              cos ((n.1 : ℝ) * q.1 / N)) * ψ q ∂(cylMeas (N : ℝ) lo hi)) +
           (∫ q, (((H1D.derivL2CLM hlo hlt r j (U n).2 : L2E lo hi) : ℝ → ℝ) q.2 *
              sin ((n.1 : ℝ) * q.1 / N)) * ψ q ∂(cylMeas (N : ℝ) lo hi))) := by
      have h1 : (∫ q, (galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r 0 j U) : ℝ × ℝ → ℝ) q * ψ q
            ∂(cylMeas (N : ℝ) lo hi)) =
          ∫ q, (∑ n : {n : ℕ // n ∈ highFinset N K},
            ((((H1D.derivL2CLM hlo hlt r j (U n).1 : L2E lo hi) : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N)) * ψ q +
             (((H1D.derivL2CLM hlo hlt r j (U n).2 : L2E lo hi) : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N)) * ψ q))
            ∂(cylMeas (N : ℝ) lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [galSynthL2_coeFn hlo N K hN (galDerivModes hlo hlt N K r 0 j U)] with q hq
        rw [hq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => by dsimp [galDerivModes]; ring
      rw [h1, integral_finset_sum_cyl _ _ (fun n _ => by
        have hm1 := (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
          (Lp.memLp (H1D.derivL2CLM hlo hlt r j (U n).1)) (by fun_prop) (fun x => abs_cos_le_one _)).integrable_mul hψ_lp
        have hm2 := (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
          (Lp.memLp (H1D.derivL2CLM hlo hlt r j (U n).2)) (by fun_prop) (fun x => abs_sin_le_one _)).integrable_mul hψ_lp
        exact hm1.add hm2)]
      refine Finset.sum_congr rfl fun n _ => integral_add
        ((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
          (Lp.memLp (H1D.derivL2CLM hlo hlt r j (U n).1)) (by fun_prop) (fun x => abs_cos_le_one _)).integrable_mul hψ_lp)
        ((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
          (Lp.memLp (H1D.derivL2CLM hlo hlt r j (U n).2)) (by fun_prop) (fun x => abs_sin_le_one _)).integrable_mul hψ_lp)
    have hR : (∫ q, galSynth N K r U q * dxyRaw 0 j ψ q ∂(cylMeas (N : ℝ) lo hi)) =
        ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((∫ q, (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q
              ∂(cylMeas (N : ℝ) lo hi)) +
           (∫ q, (H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q
              ∂(cylMeas (N : ℝ) lo hi))) := by
      have hdψ_lp := isCylTest_memLp (N := (N : ℝ)) hlo (isCylTest_dxyRaw 0 j hψ)
      have h1 : (∫ q, galSynth N K r U q * dxyRaw 0 j ψ q ∂(cylMeas (N : ℝ) lo hi)) =
          ∫ q, (∑ n : {n : ℕ // n ∈ highFinset N K},
            ((H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q +
             (H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q))
            ∂(cylMeas (N : ℝ) lo hi) := by
        refine integral_congr_ae ?_
        rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        rw [hgal_eq q hq.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [h1, integral_finset_sum_cyl _ _ (fun n _ => by
        have hm1 := (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
          (H1D.derivRep_memLp hlo hlt r (U n).1 0 (Nat.zero_le r)) (by fun_prop) (fun x => abs_cos_le_one _)).integrable_mul hdψ_lp
        have hm2 := (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
          (H1D.derivRep_memLp hlo hlt r (U n).2 0 (Nat.zero_le r)) (by fun_prop) (fun x => abs_sin_le_one _)).integrable_mul hdψ_lp
        exact hm1.add hm2)]
      refine Finset.sum_congr rfl fun n _ => integral_add
        ((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
          (H1D.derivRep_memLp hlo hlt r (U n).1 0 (Nat.zero_le r)) (by fun_prop) (fun x => abs_cos_le_one _)).integrable_mul hdψ_lp)
        ((memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
          (H1D.derivRep_memLp hlo hlt r (U n).2 0 (Nat.zero_le r)) (by fun_prop) (fun x => abs_sin_le_one _)).integrable_mul hdψ_lp)
    have hmode_ibp : ∀ (u : H1D lo hi r) (h : ℝ → ℝ), Continuous h → (∀ x, |h x| ≤ 1) →
        (∫ q, (((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) q.2 * h q.1) * ψ q
            ∂(cylMeas (N : ℝ) lo hi)) =
        (-1 : ℝ) ^ j * ∫ q, (H1D.derivRep lo hi r u 0 q.2 * h q.1) * dxyRaw 0 j ψ q
            ∂(cylMeas (N : ℝ) lo hi) := fun u h hh hh1 => by
      have hdψ_lp := isCylTest_memLp (N := (N : ℝ)) hlo (isCylTest_dxyRaw 0 j hψ)
      have hintL : Integrable (fun q : ℝ × ℝ => (((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) q.2 * h q.1) * ψ q)
          (cylMeas (N : ℝ) lo hi) :=
        (memLp_cyl_prod_trig (N := (N : ℝ)) (Lp.memLp (H1D.derivL2CLM hlo hlt r j u)) hh hh1).integrable_mul hψ_lp
      have hintR : Integrable (fun q : ℝ × ℝ => (H1D.derivRep lo hi r u 0 q.2 * h q.1) * dxyRaw 0 j ψ q)
          (cylMeas (N : ℝ) lo hi) :=
        (memLp_cyl_prod_trig (N := (N : ℝ)) (H1D.derivRep_memLp hlo hlt r u 0 (Nat.zero_le r)) hh hh1).integrable_mul hdψ_lp
      obtain ⟨hχ_test, hχ_deriv⟩ := cylTest_trig_integral_isTest1D hNpos hψ j hh
      unfold cylMeas at hintL hintR ⊢
      rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR]
      have hL1 : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N),
            (((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) y * h x) * ψ (x, y)) =
          ∫ y in symE lo hi, H1D.derivRep lo hi r u j y *
            (∫ x in (0 : ℝ)..(2 * π * N), h x * ψ (x, y)) := by
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj u] with y hy
        rw [hy, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
        calc ∫ x in Ioc (0 : ℝ) (2 * π * N), H1D.derivRep lo hi r u j y * h x * ψ (x, y)
            = ∫ x in Ioc (0 : ℝ) (2 * π * N), H1D.derivRep lo hi r u j y * (h x * ψ (x, y)) :=
              integral_congr_ae (Eventually.of_forall fun x => by ring)
          _ = H1D.derivRep lo hi r u j y * ∫ x in Ioc (0 : ℝ) (2 * π * N), h x * ψ (x, y) :=
              MeasureTheory.integral_const_mul _ _
      have hR1 : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N),
            (H1D.derivRep lo hi r u 0 y * h x) * dxyRaw 0 j ψ (x, y)) =
          ∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y *
            iteratedDeriv j (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), h x * ψ (x, y')) y := by
        have hdxy_0j : ∀ (k : ℕ) (x y : ℝ), dxyRaw 0 k ψ (x, y) = iteratedDeriv k (fun t => ψ (x, t)) y := by
          intro k
          induction k with
          | zero => intro x y; simp [dxyRaw_zero_zero]
          | succ k ihk =>
            intro x y
            rw [dxyRaw_eq_deriv_y 0 k hψ.1 (x, y), iteratedDeriv_succ]
            exact congrFun (congrArg deriv (funext fun y' => ihk x y')) y
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hχ_deriv y, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
        calc ∫ x in Ioc (0 : ℝ) (2 * π * N), H1D.derivRep lo hi r u 0 y * h x * dxyRaw 0 j ψ (x, y)
            = ∫ x in Ioc (0 : ℝ) (2 * π * N), H1D.derivRep lo hi r u 0 y * (h x * iteratedDeriv j (fun t => ψ (x, t)) y) :=
              integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hdxy_0j j x y]; ring)
          _ = H1D.derivRep lo hi r u 0 y * ∫ x in Ioc (0 : ℝ) (2 * π * N), h x * iteratedDeriv j (fun t => ψ (x, t)) y :=
              MeasureTheory.integral_const_mul _ _
      rw [hL1, hR1]
      have hibp := H1D.ibp hlo hlt r u j hj hχ_test
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc ∫ y in symE lo hi, H1D.derivRep lo hi r u j y * (∫ x in (0 : ℝ)..(2 * π * N), h x * ψ (x, y))
          = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u j y * (∫ x in (0 : ℝ)..(2 * π * N), h x * ψ (x, y))) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = (-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y *
              iteratedDeriv j (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), h x * ψ (x, y')) y := by rw [hibp]
    rw [hL, hR, zero_add]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsum_eq : (∑ n : {n : ℕ // n ∈ highFinset N K},
          ((∫ q, (((H1D.derivL2CLM hlo hlt r j (U n).1 : L2E lo hi) : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N)) * ψ q ∂(cylMeas (N : ℝ) lo hi)) +
           (∫ q, (((H1D.derivL2CLM hlo hlt r j (U n).2 : L2E lo hi) : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N)) * ψ q ∂(cylMeas (N : ℝ) lo hi)))) =
        (-1 : ℝ) ^ j * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((∫ q, (H1D.derivRep lo hi r (U n).1 0 q.2 * cos ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q ∂(cylMeas (N : ℝ) lo hi)) +
           (∫ q, (H1D.derivRep lo hi r (U n).2 0 q.2 * sin ((n.1 : ℝ) * q.1 / N)) * dxyRaw 0 j ψ q ∂(cylMeas (N : ℝ) lo hi))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_add, hmode_ibp (U n).1 (fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop) (fun x => abs_cos_le_one _),
        hmode_ibp (U n).2 (fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop) (fun x => abs_sin_le_one _)]
    rw [hsum_eq, ← mul_assoc, hsq, one_mul]
  | succ i ih =>
    have hmode_eq : galDerivModes hlo hlt N K r (i + 1) j U =
        galDerivModes hlo hlt N K r i j (galDxCLM N K r U) := by
      funext n; dsimp only [galDerivModes]; rw [Function.iterate_succ_apply]
    rw [hmode_eq]
    have hdx_weak := ih (galDxCLM N K r U)
    intro ψ hψ
    have h1 := hdx_weak ψ hψ
    have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hU_per := perXRaw_galSynth hN U
    have hU_cont := continuousOn_galSynth hlo hlt N K hr U
    have hDx_cont := continuousOn_galSynth hlo hlt N K hr (galDxCLM N K r U)
    have hψ_ij := isCylTest_dxyRaw i j hψ
    have hψ_i1j := isCylTest_dxyRaw (i + 1) j hψ
    have hint1 : Integrable (fun q => galSynth N K r (galDxCLM N K r U) q * dxyRaw i j ψ q)
        (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact (((hDx_cont.mul hψ_ij.1.continuous.continuousOn).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hint2 : Integrable (fun q => galSynth N K r U q * dxyRaw (i + 1) j ψ q)
        (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact (((hU_cont.mul hψ_i1j.1.continuous.continuousOn).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hibp : (∫ q, galSynth N K r (galDxCLM N K r U) q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) lo hi)) =
        -(∫ q, galSynth N K r U q * dxyRaw (i + 1) j ψ q ∂(cylMeas (N : ℝ) lo hi)) := by
      rw [cylMeas, integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_neg]
      refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      let f_x : ℝ → ℝ := fun x => galSynth N K r U (x, y)
      let f'_x : ℝ → ℝ := fun x => galSynth N K r (galDxCLM N K r U) (x, y)
      let g_x : ℝ → ℝ := fun x => dxyRaw i j ψ (x, y)
      let g'_x : ℝ → ℝ := fun x => dxyRaw (i + 1) j ψ (x, y)
      have hf_d : ∀ x, HasDerivAt f_x (f'_x x) x := fun x => by
        have hfx : f_x = fun x' => ∑ n : {n : ℕ // n ∈ highFinset N K},
            (H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * x' / N) +
             H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * x' / N)) :=
          funext fun x' => by simp [f_x, galSynth, hy]
        rw [hfx]
        have hterm : ∀ n : {n : ℕ // n ∈ highFinset N K},
            HasDerivAt (fun x' => H1D.derivRep lo hi r (U n).1 0 y * cos ((n.1 : ℝ) * x' / N) +
              H1D.derivRep lo hi r (U n).2 0 y * sin ((n.1 : ℝ) * x' / N))
              (H1D.derivRep lo hi r (U n).1 0 y * (-sin ((n.1 : ℝ) * x / N) * ((n.1 : ℝ) / N)) +
               H1D.derivRep lo hi r (U n).2 0 y * (cos ((n.1 : ℝ) * x / N) * ((n.1 : ℝ) / N))) x := fun n => by
          have hl : HasDerivAt (fun x' => (n.1 : ℝ) * x' / N) ((n.1 : ℝ) / N) x := by
            have := ((hasDerivAt_id x).const_mul (n.1 : ℝ)).div_const (N : ℝ)
            simpa [mul_one] using this
          exact ((hl.cos).const_mul _).add ((hl.sin).const_mul _)
        have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset {n : ℕ // n ∈ highFinset N K}))
          (fun n _ => hterm n)
        refine hsum.congr_deriv ?_
        dsimp only [f'_x]; simp only [galSynth, hy, ↓reduceIte]
        refine Finset.sum_congr rfl fun n _ => ?_
        have h1 : H1D.derivRep lo hi r (galDxCLM N K r U n).1 0 y =
            ((n.1 : ℝ) / N) * H1D.derivRep lo hi r (U n).2 0 y := by
          rw [galDxCLM_apply, H1D.derivRep_smul_pt hlo r _ (U n).2 (by omega) hy]
        have h2 : H1D.derivRep lo hi r (galDxCLM N K r U n).2 0 y =
            -(((n.1 : ℝ) / N) * H1D.derivRep lo hi r (U n).1 0 y) := by
          rw [galDxCLM_apply, H1D.derivRep_smul_pt hlo r _ (U n).1 (by omega) hy]; ring
        rw [h1, h2]; ring
      have hg_d : ∀ x, HasDerivAt g_x (g'_x x) x := fun x => by
        have hdiff : DifferentiableAt ℝ g_x x :=
          ((contDiff_dxyRaw i j hψ.1).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
        have hder : deriv g_x x = g'_x x := (dxyRaw_eq_deriv_x i j hψ.1 (x, y)).symm
        exact hder ▸ hdiff.hasDerivAt
      have hprod_d : ∀ x, HasDerivAt (fun x' => f_x x' * g_x x') (f'_x x * g_x x + f_x x * g'_x x) x :=
        fun x => (hf_d x).mul (hg_d x)
      have hint_a : IntervalIntegrable (fun x => f'_x x * g_x x) volume 0 (2 * π * N) :=
        ((hDx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x _ => ⟨trivial, hy⟩)).mul
          ((hψ_ij.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)).intervalIntegrable
      have hint_b : IntervalIntegrable (fun x => f_x x * g'_x x) volume 0 (2 * π * N) :=
        ((hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x _ => ⟨trivial, hy⟩)).mul
          ((hψ_i1j.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod_d x) (hint_a.add hint_b)
      have hper_fg : f_x (2 * π * N) * g_x (2 * π * N) = f_x 0 * g_x 0 := by
        have h1 : f_x (2 * π * N) = f_x 0 := by simpa [f_x] using hU_per (0, y)
        have h2 : g_x (2 * π * N) = g_x 0 := by simpa [g_x] using hψ_ij.2.1 (0, y)
        rw [h1, h2]
      rw [hper_fg, sub_self, intervalIntegral.integral_add hint_a hint_b] at hftc
      change ∫ x in (0 : ℝ)..(2 * π * N), f'_x x * g_x x = -(∫ x in (0 : ℝ)..(2 * π * N), f_x x * g'_x x)
      linarith
    have hgoal_eq : (∫ q, galSynth N K r U q * dxyRaw (i + 1) j ψ q ∂(cylMeas (N : ℝ) lo hi)) =
        -(∫ q, galSynth N K r (galDxCLM N K r U) q * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) lo hi)) := by linarith
    rw [hgoal_eq, h1, show i + 1 + j = (i + j) + 1 by omega, pow_succ]; ring

/-- **Exact `L²(Cyl)` pairing of `galSynthL2 V` with ANY `Z ∈ L²(cylMeas)`:**
for any `h` continuous on `univ ×ˢ symE lo hi` with `HmLeRaw r h A` and weak `(i, j)`-derivative `Z`,
`π N ∑_n (⟪(V n).1, (galDerivModes i j (galProj h) n).1⟫ + ⟪(V n).2, (galDerivModes i j (galProj h) n).2⟫) = ⟪galSynthL2 V, Z⟫`! -/
theorem galDerivModes_galProj_inner_eq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (i j : ℕ) (hj : j ≤ r) {h : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (_hh_per : PerXRaw (N : ℝ) h) (hh_cont : ContinuousOn h (univ ×ˢ symE lo hi))
    (hh_hm : HmLeRaw (N : ℝ) lo hi r h A)
    {Z : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)} (hZ : HasWeakDxy (N : ℝ) lo hi i j h Z)
    (V : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      (⟪(V n).1, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).1⟫ +
       ⟪(V n).2, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).2⟫) =
      ⟪galSynthL2 hlo N K hN V, Z⟫ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hmode_eq : ∀ n : {n : ℕ // n ∈ highFinset N K},
      (∀ w : L2E lo hi,
        π * (N : ℝ) * ⟪w, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).1⟫ =
          ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
              (Lp.memLp w) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _, Z⟫) ∧
      (∀ w : L2E lo hi,
        π * (N : ℝ) * ⟪w, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).2⟫ =
          ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
              (Lp.memLp w) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _, Z⟫) := by
    intro n
    have htrig_clm : ∀ (f : ℝ → ℝ) (hf_cont : Continuous f) (hf_bd : ∀ x, |f x| ≤ 1),
        ∃ z : L2E lo hi, ∀ w : L2E lo hi,
          π * (N : ℝ) * ⟪w, z⟫ =
            ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd).toLp _, Z⟫ := by
      intro f hf_cont hf_bd
      let Lf : L2E lo hi →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun w =>
              (π * (N : ℝ))⁻¹ *
                ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd).toLp _, Z⟫
            map_add' := fun w₁ w₂ => by
              have hadd : (memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp (w₁ + w₂)) hf_cont hf_bd).toLp _ =
                  (memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w₁) hf_cont hf_bd).toLp _ +
                  (memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w₂) hf_cont hf_bd).toLp _ := by
                refine Lp.ext ?_
                have h1_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp (w₁ + w₂)) hf_cont hf_bd
                have h2_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w₁) hf_cont hf_bd
                have h3_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w₂) hf_cont hf_bd
                have hae_add := QuasiMeasurePreserving.ae
                  (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
                    (ν := volume.restrict (symE lo hi))) (Lp.coeFn_add w₁ w₂)
                filter_upwards [h1_lp.coeFn_toLp, Lp.coeFn_add (h2_lp.toLp _) (h3_lp.toLp _),
                  h2_lp.coeFn_toLp, h3_lp.coeFn_toLp, hae_add] with q h1 h2 h3 h4 h5
                rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
              rw [hadd, inner_add_left, mul_add]
            map_smul' := fun c w => by
              have hsm : (memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp (c • w)) hf_cont hf_bd).toLp _ =
                  c • (memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd).toLp _ := by
                refine Lp.ext ?_
                have h1_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp (c • w)) hf_cont hf_bd
                have h2_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd
                have hae_sm := QuasiMeasurePreserving.ae
                  (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
                    (ν := volume.restrict (symE lo hi))) (Lp.coeFn_smul c w)
                filter_upwards [h1_lp.coeFn_toLp, Lp.coeFn_smul c (h2_lp.toLp _), h2_lp.coeFn_toLp, hae_sm] with q h1 h2 h3 h4
                rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring
              rw [hsm, inner_smul_left, RingHom.id_apply, smul_eq_mul, conj_trivial]; ring }
          ((π * (N : ℝ))⁻¹ * √(2 * π * N) * ‖Z‖) fun w => by
            have hwf_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd
            set wf := hwf_lp.toLp _
            have hwf_norm : ‖wf‖ ≤ √(2 * π * N) * ‖w‖ := by
              have hsq : ‖wf‖ ^ 2 ≤ (√(2 * π * N) * ‖w‖) ^ 2 := by
                rw [mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π * N), ← real_inner_self_eq_norm_sq, L2.inner_def]
                have hcongr : (∫ q, ⟪(wf : ℝ × ℝ → ℝ) q, (wf : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
                    ∫ q, ((w : ℝ → ℝ) q.2 * f q.1) ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
                  refine integral_congr_ae ?_
                  filter_upwards [hwf_lp.coeFn_toLp] with q hq
                  rw [show (wf : ℝ × ℝ → ℝ) q = (hwf_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq]
                  simp only [RCLike.inner_apply, conj_trivial, sq]
                rw [hcongr]
                have hint1 : Integrable (fun q : ℝ × ℝ => ((w : ℝ → ℝ) q.2 * f q.1) ^ 2) (cylMeas (N : ℝ) lo hi) :=
                  (Lp.memLp wf).integrable_sq.congr (by
                    filter_upwards [hwf_lp.coeFn_toLp] with q hq
                    rw [show (wf : ℝ × ℝ → ℝ) q = (hwf_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq])
                have hint2 : Integrable (fun q : ℝ × ℝ => ((w : ℝ → ℝ) q.2) ^ 2) (cylMeas (N : ℝ) lo hi) := by
                  have hconst := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun _ => (1 : ℝ))
                    (Lp.memLp w) continuous_const (fun _ => by norm_num)
                  exact hconst.integrable_sq.congr (Eventually.of_forall fun q => by simp)
                have hmono : (∫ q, ((w : ℝ → ℝ) q.2 * f q.1) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤
                    ∫ q, ((w : ℝ → ℝ) q.2) ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
                  refine integral_mono hint1 hint2 fun q => ?_
                  rw [mul_pow]
                  have hf2 : f q.1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 (hf_bd q.1)]
                  nlinarith [sq_nonneg ((w : ℝ → ℝ) q.2)]
                have h2 : (∫ q, ((w : ℝ → ℝ) q.2) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) = 2 * π * N * ‖w‖ ^ 2 := by
                  rw [cylMeas, integral_prod_symm _ hint2]
                  have hin : ∀ y : ℝ, (∫ _x in Ioc (0 : ℝ) (2 * π * N), ((w : ℝ → ℝ) y) ^ 2) =
                      2 * π * N * ((w : ℝ → ℝ) y) ^ 2 := fun y => by
                    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
                      ENNReal.toReal_ofReal (by positivity)]
                  simp_rw [hin]
                  have hcm := MeasureTheory.integral_const_mul (μ := volume.restrict (symE lo hi)) (2 * π * N)
                    (fun y => ((w : ℝ → ℝ) y) ^ 2)
                  rw [hcm]
                  congr 1
                  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                  refine integral_congr_ae (Eventually.of_forall fun y => by
                    simp only [RCLike.inner_apply, conj_trivial, sq])
                linarith
              nlinarith [norm_nonneg wf, show 0 ≤ √(2 * π * N) * ‖w‖ by positivity]
            change |(π * (N : ℝ))⁻¹ * ⟪wf, Z⟫| ≤ _
            rw [abs_mul, abs_of_nonneg (by positivity)]
            calc (π * (N : ℝ))⁻¹ * |⟪wf, Z⟫|
                ≤ (π * (N : ℝ))⁻¹ * (‖wf‖ * ‖Z‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
              _ ≤ (π * (N : ℝ))⁻¹ * ((√(2 * π * N) * ‖w‖) * ‖Z‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwf_norm (norm_nonneg _)) (by positivity)
              _ = (π * (N : ℝ))⁻¹ * √(2 * π * N) * ‖Z‖ * ‖w‖ := by ring
      refine ⟨(InnerProductSpace.toDual ℝ (L2E lo hi)).symm Lf, fun w => ?_⟩
      have hdual := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := L2E lo hi) (x := w) (y := Lf)
      rw [real_inner_comm, hdual]
      have hLf_eq : Lf w = (π * (N : ℝ))⁻¹ *
          ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cont hf_bd).toLp _, Z⟫ := rfl
      rw [hLf_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    obtain ⟨zc, hzc⟩ := htrig_clm (fun x => cos ((n.1 : ℝ) * x / N)) (by fun_prop) (fun x => abs_cos_le_one _)
    obtain ⟨zs, hzs⟩ := htrig_clm (fun x => sin ((n.1 : ℝ) * x / N)) (by fun_prop) (fun x => abs_sin_le_one _)
    have hl2_eq_of_test : ∀ u₁ u₂ : L2E lo hi,
        (∀ χ : ℝ → ℝ, IsTest1D lo hi χ →
          ∫ y in symE lo hi, (u₁ : ℝ → ℝ) y * χ y = ∫ y in symE lo hi, (u₂ : ℝ → ℝ) y * χ y) →
        u₁ = u₂ := fun u₁ u₂ htest => by
      have hzero : ‖u₁ - u₂‖ = 0 := by
        set d : L2E lo hi := u₁ - u₂
        have hwd_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun _ => (1 : ℝ))
          (Lp.memLp d) continuous_const (fun _ => by norm_num)
        set wd := hwd_lp.toLp _
        have hwd_weak : HasWeakDxy (N : ℝ) lo hi 0 0 (fun q => (d : ℝ → ℝ) q.2) wd := by
          intro ψ _
          simp only [Nat.add_zero, pow_zero, one_mul]
          refine integral_congr_ae ?_
          filter_upwards [hwd_lp.coeFn_toLp] with q hq
          rw [show (wd : ℝ × ℝ → ℝ) q = (hwd_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq, mul_one]; simp [dxyRaw]
        have hwd_zero : weakL2Raw (N : ℝ) lo hi 0 0 (fun q => (d : ℝ → ℝ) q.2) ≤ ENNReal.ofReal 0 := by
          refine iSup_le fun ⟨ψ, hψ_test, _⟩ => ?_
          have hd_lp : MemLp (fun q : ℝ × ℝ => (d : ℝ → ℝ) q.2) 2 (cylMeas (N : ℝ) lo hi) :=
            (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun _ => (1 : ℝ)) (Lp.memLp d) continuous_const
              (fun _ => by norm_num)).ae_eq (Eventually.of_forall fun _ => by simp)
          have hint : Integrable (fun q : ℝ × ℝ => (d : ℝ → ℝ) q.2 * ψ q) (cylMeas (N : ℝ) lo hi) :=
            hd_lp.integrable_mul (isCylTest_memLp hlo hψ_test)
          have hval : (∫ q, (d : ℝ → ℝ) q.2 * dxyRaw 0 0 ψ q ∂(cylMeas (N : ℝ) lo hi)) = 0 := by
            have h00 : ∀ q, dxyRaw 0 0 ψ q = ψ q := fun q => by simp [dxyRaw]
            simp_rw [h00]
            rw [cylMeas, integral_prod_symm _ hint]
            have hrew : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), (d : ℝ → ℝ) y * ψ (x, y)) =
                ∫ y in symE lo hi, (d : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y)) := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              calc ∫ x in Ioc (0 : ℝ) (2 * π * N), (d : ℝ → ℝ) y * ψ (x, y)
                  = ∫ x in Ioc (0 : ℝ) (2 * π * N), (d : ℝ → ℝ) y * ((1 : ℝ) * ψ (x, y)) :=
                    integral_congr_ae (Eventually.of_forall fun x => by ring)
                _ = (d : ℝ → ℝ) y * ∫ x in Ioc (0 : ℝ) (2 * π * N), (1 : ℝ) * ψ (x, y) :=
                    MeasureTheory.integral_const_mul _ _
                _ = (d : ℝ → ℝ) y * ∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y) := by
                    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
            rw [hrew]
            have hχ : IsTest1D lo hi (fun y => ∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y)) :=
              (cylTest_trig_integral_isTest1D hNpos hψ_test 0 (trig := fun _ => (1 : ℝ)) continuous_const).1
            have hχ_mem : MemLp (fun y => ∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y)) 2
                (volume.restrict (symE lo hi)) := by
              obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hχ.1.continuous.continuousOn
              have : IsFiniteMeasure (volume.restrict (symE lo hi)) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_symE hlo).measure_lt_top⟩
              exact MemLp.of_bound hχ.1.continuous.aestronglyMeasurable M
                (ae_restrict_of_forall_mem (measurableSet_symE hlo) hM)
            have hsub_int : (∫ y in symE lo hi, (d : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) =
                (∫ y in symE lo hi, (u₁ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) -
                (∫ y in symE lo hi, (u₂ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) := by
              calc ∫ y in symE lo hi, (d : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))
                  = ∫ y in symE lo hi, ((u₁ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y)) -
                      (u₂ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) := by
                    refine integral_congr_ae ?_
                    filter_upwards [Lp.coeFn_sub u₁ u₂] with y hy
                    rw [show (d : ℝ → ℝ) y = ((u₁ - u₂ : L2E lo hi) : ℝ → ℝ) y from rfl, hy, Pi.sub_apply]; ring
                _ = (∫ y in symE lo hi, (u₁ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) -
                    (∫ y in symE lo hi, (u₂ : ℝ → ℝ) y * (∫ x in (0 : ℝ)..(2 * π * N), (1 : ℝ) * ψ (x, y))) :=
                    integral_sub ((Lp.memLp u₁).integrable_mul hχ_mem) ((Lp.memLp u₂).integrable_mul hχ_mem)
            rw [hsub_int, htest _ hχ, sub_self]
          simp [hval]
        have hd_int : IntegrableOn (fun q : ℝ × ℝ => (d : ℝ → ℝ) q.2) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
          have hfin : IsFiniteMeasure (cylMeas (N : ℝ) lo hi) := by
            rw [hmeas_eq]
            exact ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
                      exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
          have hd_lp : MemLp (fun q : ℝ × ℝ => (d : ℝ → ℝ) q.2) 2 (cylMeas (N : ℝ) lo hi) :=
            (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun _ => (1 : ℝ)) (Lp.memLp d) continuous_const
              (fun _ => by norm_num)).ae_eq (Eventually.of_forall fun _ => by simp)
          show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hd_lp.integrable one_le_two
        have hwd_le := norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt le_rfl hd_int hwd_weak hwd_zero
        have hwd_sq : ‖wd‖ ^ 2 = 2 * π * N * ‖d‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : (∫ q, ⟪(wd : ℝ × ℝ → ℝ) q, (wd : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
              ∫ q, ((d : ℝ → ℝ) q.2) ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
            refine integral_congr_ae ?_
            filter_upwards [hwd_lp.coeFn_toLp] with q hq
            rw [show (wd : ℝ × ℝ → ℝ) q = (hwd_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq, mul_one,
              real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [hc]
          have hint2 : Integrable (fun q : ℝ × ℝ => ((d : ℝ → ℝ) q.2) ^ 2) (cylMeas (N : ℝ) lo hi) :=
            (Lp.memLp wd).integrable_sq.congr (by
              filter_upwards [hwd_lp.coeFn_toLp] with q hq
              rw [show (wd : ℝ × ℝ → ℝ) q = (hwd_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq, mul_one])
          rw [cylMeas, integral_prod_symm _ hint2]
          have hin : ∀ y : ℝ, (∫ _x in Ioc (0 : ℝ) (2 * π * N), ((d : ℝ → ℝ) y) ^ 2) =
              2 * π * N * ((d : ℝ → ℝ) y) ^ 2 := fun y => by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity)]
          simp_rw [hin]
          have hcm := MeasureTheory.integral_const_mul (μ := volume.restrict (symE lo hi)) (2 * π * N)
            (fun y => ((d : ℝ → ℝ) y) ^ 2)
          rw [hcm]; congr 1
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun y => by
            simp only [RCLike.inner_apply, conj_trivial, sq])
        have hd_sq : ‖d‖ ^ 2 = 0 := by
          have : ‖wd‖ ^ 2 = 0 := by nlinarith [norm_nonneg wd]
          nlinarith [show 0 < 2 * π * N by positivity, sq_nonneg ‖d‖]
        exact sq_eq_zero_iff.1 hd_sq
      exact sub_eq_zero.1 (norm_eq_zero.1 hzero)
    have hdx_proj_trig : ∀ (m : ℕ) (y : ℝ), y ∈ symE lo hi →
        π * (N : ℝ) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).1 0 y =
          (-1 : ℝ) ^ m * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv m (fun x' => cos ((n.1 : ℝ) * x' / N)) x ∧
        π * (N : ℝ) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).2 0 y =
          (-1 : ℝ) ^ m * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv m (fun x' => sin ((n.1 : ℝ) * x' / N)) x := by
      intro m y hy
      have hderiv_cos : ∀ k x,
          iteratedDeriv (k + 1) (fun x' => cos ((n.1 : ℝ) * x' / N)) x =
            -((n.1 : ℝ) / N) * iteratedDeriv k (fun x' => sin ((n.1 : ℝ) * x' / N)) x := fun k x => by
        rw [iteratedDeriv_succ']
        have hder : deriv (fun x' => cos ((n.1 : ℝ) * x' / N)) =
            fun x' => -((n.1 : ℝ) / N) * sin ((n.1 : ℝ) * x' / N) := by
          ext x'
          have hl : HasDerivAt (fun t => (n.1 : ℝ) * t / N) ((n.1 : ℝ) / N) x' := by
            simpa [mul_one] using ((hasDerivAt_id x').const_mul (n.1 : ℝ)).div_const (N : ℝ)
          rw [hl.cos.deriv]; ring
        rw [hder, iteratedDeriv_const_mul_field]
      have hderiv_sin : ∀ k x,
          iteratedDeriv (k + 1) (fun x' => sin ((n.1 : ℝ) * x' / N)) x =
            ((n.1 : ℝ) / N) * iteratedDeriv k (fun x' => cos ((n.1 : ℝ) * x' / N)) x := fun k x => by
        rw [iteratedDeriv_succ']
        have hder : deriv (fun x' => sin ((n.1 : ℝ) * x' / N)) =
            fun x' => ((n.1 : ℝ) / N) * cos ((n.1 : ℝ) * x' / N) := by
          ext x'
          have hl : HasDerivAt (fun t => (n.1 : ℝ) * t / N) ((n.1 : ℝ) / N) x' := by
            simpa [mul_one] using ((hasDerivAt_id x').const_mul (n.1 : ℝ)).div_const (N : ℝ)
          rw [hl.sin.deriv]; ring
        rw [hder, iteratedDeriv_const_mul_field]
      induction m with
      | zero =>
        have hp := galProj_derivRep_zero hlo hlt hN hr hA hh_cont hh_hm n hy
        simp only [Function.iterate_zero_apply, pow_zero, one_mul, iteratedDeriv_zero]
        rw [hp.1, hp.2]
        unfold cylModeC cylModeS
        constructor <;> (rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul])
      | succ m ih =>
        have h1 : (((galDxCLM N K r)^[m + 1] (galProj (lo := lo) (hi := hi) N K r h)) n).1 =
            ((n.1 : ℝ) / N) • (((galDxCLM N K r)^[m] (galProj (lo := lo) (hi := hi) N K r h)) n).2 := by
          rw [Function.iterate_succ_apply', galDxCLM_apply]
        have h2 : (((galDxCLM N K r)^[m + 1] (galProj (lo := lo) (hi := hi) N K r h)) n).2 =
            (-((n.1 : ℝ) / N)) • (((galDxCLM N K r)^[m] (galProj (lo := lo) (hi := hi) N K r h)) n).1 := by
          rw [Function.iterate_succ_apply', galDxCLM_apply]
        constructor
        · rw [h1, H1D.derivRep_smul_pt hlo r _ _ (by omega) hy]
          have hcalc : π * (N : ℝ) * (((n.1 : ℝ) / N) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).2 0 y) =
              ((n.1 : ℝ) / N) * (π * (N : ℝ) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).2 0 y) := by ring
          rw [hcalc, ih.2]
          simp_rw [hderiv_cos m]
          have hrew : (fun x => h (x, y) * (-((n.1 : ℝ) / N) * iteratedDeriv m (fun x' => sin ((n.1 : ℝ) * x' / N)) x)) =
              fun x => (-((n.1 : ℝ) / N)) * (h (x, y) * iteratedDeriv m (fun x' => sin ((n.1 : ℝ) * x' / N)) x) :=
            funext fun x => by ring
          rw [hrew, intervalIntegral.integral_const_mul, pow_succ]; ring
        · rw [h2, H1D.derivRep_smul_pt hlo r _ _ (by omega) hy]
          have hcalc : π * (N : ℝ) * (-((n.1 : ℝ) / N) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).1 0 y) =
              -((n.1 : ℝ) / N) * (π * (N : ℝ) * H1D.derivRep lo hi r (((galDxCLM N K r)^[m] (galProj N K r h)) n).1 0 y) := by ring
          rw [hcalc, ih.1]
          simp_rw [hderiv_sin m]
          have hrew : (fun x => h (x, y) * (((n.1 : ℝ) / N) * iteratedDeriv m (fun x' => cos ((n.1 : ℝ) * x' / N)) x)) =
              fun x => ((n.1 : ℝ) / N) * (h (x, y) * iteratedDeriv m (fun x' => cos ((n.1 : ℝ) * x' / N)) x) :=
            funext fun x => by ring
          rw [hrew, intervalIntegral.integral_const_mul, pow_succ]; ring
    have htest_trig : ∀ (f : ℝ → ℝ) (z : L2E lo hi) (u : H1D lo hi r)
        (hf_cd : ContDiff ℝ ∞ f) (hf_bd : ∀ x, |f x| ≤ 1) (hf_per : PerXRaw (N : ℝ) (fun q => f q.1)),
        (∀ w : L2E lo hi, π * (N : ℝ) * ⟪w, z⟫ =
          ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp w) hf_cd.continuous hf_bd).toLp _, Z⟫) →
        (∀ y ∈ symE lo hi, π * (N : ℝ) * H1D.derivRep lo hi r u 0 y =
          (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) →
        H1D.derivL2CLM hlo hlt r j u = z := fun f z u hf_cd hf_bd hf_per hz_ip hu_rep => by
      refine hl2_eq_of_test _ _ fun χ hχ => ?_
      have hχ_mem : MemLp χ 2 (volume.restrict (symE lo hi)) := by
        obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hχ.1.continuous.continuousOn
        have : IsFiniteMeasure (volume.restrict (symE lo hi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_symE hlo).measure_lt_top⟩
        exact MemLp.of_bound hχ.1.continuous.aestronglyMeasurable M
          (ae_restrict_of_forall_mem (measurableSet_symE hlo) hM)
      set wχ : L2E lo hi := hχ_mem.toLp χ
      have hLHS : π * (N : ℝ) * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) y * χ y =
          (-1 : ℝ) ^ (i + j) * ∫ q, h q * dxyRaw i j (fun q => f q.1 * χ q.2) q ∂(cylMeas (N : ℝ) lo hi) := by
        have h1 : (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) y * χ y) =
            (-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y * iteratedDeriv j χ y := by
          have hc : (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) y * χ y) =
              ∫ y in symE lo hi, H1D.derivRep lo hi r u j y * χ y := by
            refine integral_congr_ae ?_
            filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j hj u] with y hy; rw [hy]
          have hibp := H1D.ibp hlo hlt r u j hj hχ
          have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hc]
          calc ∫ y in symE lo hi, H1D.derivRep lo hi r u j y * χ y
              = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u j y * χ y) := by
                rw [← mul_assoc, hsq, one_mul]
            _ = (-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y * iteratedDeriv j χ y := by rw [hibp]
        rw [h1]
        have hdxy_prod : ∀ q : ℝ × ℝ, dxyRaw i j (fun p => f p.1 * χ p.2) q =
            iteratedDeriv i f q.1 * iteratedDeriv j χ q.2 := fun q =>
          dxyRaw_sep_mul i j hf_cd hχ.1 q
        have hint_h : Integrable (fun q => h q * dxyRaw i j (fun p => f p.1 * χ p.2) q) (cylMeas (N : ℝ) lo hi) := by
          rw [hmeas_eq]
          have hcd_p : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 * χ p.2) :=
            (hf_cd.comp contDiff_fst).mul (hχ.1.comp contDiff_snd)
          exact (((hh_cont.mul (contDiff_dxyRaw i j hcd_p).continuous.continuousOn).mono
            (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
        rw [cylMeas, integral_prod_symm _ hint_h]
        have hrew : (∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N),
              h (x, y) * dxyRaw i j (fun p => f p.1 * χ p.2) (x, y)) =
            ∫ y in symE lo hi, (∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) * iteratedDeriv j χ y := by
          refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
          simp_rw [hdxy_prod]
          rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N), ← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun x => by ring)
        rw [hrew, pow_add]
        have hL_cm : π * (N : ℝ) * ((-1 : ℝ) ^ j * ∫ y in symE lo hi, H1D.derivRep lo hi r u 0 y * iteratedDeriv j χ y) =
            ∫ y in symE lo hi, π * (N : ℝ) * ((-1 : ℝ) ^ j * (H1D.derivRep lo hi r u 0 y * iteratedDeriv j χ y)) := by
          rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
        have hR_cm : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j *
              ∫ y in symE lo hi, (∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) * iteratedDeriv j χ y =
            ∫ y in symE lo hi, (-1 : ℝ) ^ i * (-1 : ℝ) ^ j *
              ((∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) * iteratedDeriv j χ y) :=
          (MeasureTheory.integral_const_mul _ _).symm
        rw [hL_cm, hR_cm]
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
        have hu := hu_rep y hy
        calc π * (N : ℝ) * ((-1 : ℝ) ^ j * (H1D.derivRep lo hi r u 0 y * iteratedDeriv j χ y))
            = (-1 : ℝ) ^ j * ((π * (N : ℝ) * H1D.derivRep lo hi r u 0 y) * iteratedDeriv j χ y) := by ring
          _ = (-1 : ℝ) ^ j * (((-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) *
                iteratedDeriv j χ y) := by rw [hu]
          _ = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j *
                ((∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * iteratedDeriv i f x) * iteratedDeriv j χ y) := by ring
      have hψ_test : IsCylTest (N : ℝ) lo hi (fun q => f q.1 * χ q.2) := by
        obtain ⟨δ, hδ, hsupp⟩ := hχ.2
        refine ⟨(hf_cd.comp contDiff_fst).mul (hχ.1.comp contDiff_snd),
          fun q => by dsimp only; rw [show f (q.1 + 2 * π * N) = f q.1 from hf_per q],
          ⟨δ, hδ, fun q hq => by dsimp only; rw [hsupp q.2 hq, mul_zero]⟩⟩
      have hRHS : π * (N : ℝ) * ∫ y in symE lo hi, (z : ℝ → ℝ) y * χ y =
          (-1 : ℝ) ^ (i + j) * ∫ q, h q * dxyRaw i j (fun q => f q.1 * χ q.2) q ∂(cylMeas (N : ℝ) lo hi) := by
        have h1 : (∫ y in symE lo hi, (z : ℝ → ℝ) y * χ y) = ⟪wχ, z⟫ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hχ_mem.coeFn_toLp] with y hy
          simp only [RCLike.inner_apply, conj_trivial]; rw [hy]
        rw [h1, hz_ip wχ, L2.inner_def]
        have h2 : (∫ q, ⟪((memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp wχ) hf_cd.continuous hf_bd).toLp _ :
              ℝ × ℝ → ℝ) q, (Z : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
            ∫ q, (Z : ℝ × ℝ → ℝ) q * (f q.1 * χ q.2) ∂(cylMeas (N : ℝ) lo hi) := by
          have hae_wχ : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (wχ : ℝ → ℝ) q.2 = χ q.2 :=
            QuasiMeasurePreserving.ae
              (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
                (ν := volume.restrict (symE lo hi))) hχ_mem.coeFn_toLp
          have hwf_lp := memLp_cyl_prod_trig (N := (N : ℝ)) (h := f) (Lp.memLp wχ) hf_cd.continuous hf_bd
          refine integral_congr_ae ?_
          filter_upwards [hwf_lp.coeFn_toLp, hae_wχ] with q hq1 hq2
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq1, hq2]; ring
        have hZ_eq := hZ _ hψ_test
        have hsq : (-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [h2, hZ_eq, ← mul_assoc, hsq, one_mul]
      have hmul : π * (N : ℝ) * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt r j u : L2E lo hi) : ℝ → ℝ) y * χ y =
          π * (N : ℝ) * ∫ y in symE lo hi, (z : ℝ → ℝ) y * χ y := hLHS.trans hRHS.symm
      exact mul_left_cancel₀ (by positivity : π * (N : ℝ) ≠ 0) hmul
    have hper_c : PerXRaw (N : ℝ) (fun q => cos ((n.1 : ℝ) * q.1 / N)) := fun q => by
      dsimp only
      have harg : (n.1 : ℝ) * (q.1 + 2 * π * N) / N = (n.1 : ℝ) * q.1 / N + (n.1 : ℝ) * (2 * π) := by
        field_simp [hNpos.ne']
      rw [harg, Real.cos_add_nat_mul_two_pi]
    have hper_s : PerXRaw (N : ℝ) (fun q => sin ((n.1 : ℝ) * q.1 / N)) := fun q => by
      dsimp only
      have harg : (n.1 : ℝ) * (q.1 + 2 * π * N) / N = (n.1 : ℝ) * q.1 / N + (n.1 : ℝ) * (2 * π) := by
        field_simp [hNpos.ne']
      rw [harg, Real.sin_add_nat_mul_two_pi]
    have hcd_c : ContDiff ℝ ∞ (fun x => cos ((n.1 : ℝ) * x / N)) :=
      Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const _)
    have hcd_s : ContDiff ℝ ∞ (fun x => sin ((n.1 : ℝ) * x / N)) :=
      Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _)
    have heq_c : (galDerivModes hlo hlt N K r i j (galProj N K r h) n).1 = zc :=
      htest_trig _ zc _ hcd_c (fun x => abs_cos_le_one _) hper_c hzc (fun y hy => (hdx_proj_trig i y hy).1)
    have heq_s : (galDerivModes hlo hlt N K r i j (galProj N K r h) n).2 = zs :=
      htest_trig _ zs _ hcd_s (fun x => abs_sin_le_one _) hper_s hzs (fun y hy => (hdx_proj_trig i y hy).2)
    exact ⟨fun w => by rw [heq_c]; exact hzc w, fun w => by rw [heq_s]; exact hzs w⟩
  rw [Finset.mul_sum]
  have hsum_eq : (∑ n : {n : ℕ // n ∈ highFinset N K},
        π * (N : ℝ) * (⟪(V n).1, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).1⟫ +
          ⟪(V n).2, (galDerivModes hlo hlt N K r i j (galProj N K r h) n).2⟫)) =
      ∑ n : {n : ℕ // n ∈ highFinset N K},
        ⟪(memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => cos ((n.1 : ℝ) * x / N))
            (Lp.memLp (V n).1) (by fun_prop) (fun x => abs_cos_le_one _)).toLp _ +
         (memLp_cyl_prod_trig (N := (N : ℝ)) (h := fun x => sin ((n.1 : ℝ) * x / N))
            (Lp.memLp (V n).2) (by fun_prop) (fun x => abs_sin_le_one _)).toLp _, Z⟫ := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_add, (hmode_eq n).1 (V n).1, (hmode_eq n).2 (V n).2, ← inner_add_left]
  rw [hsum_eq, ← sum_inner]
  rfl

/-- **1D periodic `x`-IBP for `galSynthL2` finite-mode functions** paired against a `C¹` periodic
coefficient `c`:
`⟪galSynthL2 V, c * galSynthL2 (dxModes W)⟫ = -⟪(∂_x c) * galSynthL2 V + c * galSynthL2 (dxModes V), galSynthL2 W⟫`.
In particular, when `V = W`, `⟪galSynthL2 V, c * galSynthL2 (dxModes V)⟫ = -(1/2) ⟪(∂_x c) * galSynthL2 V, galSynthL2 V⟫`! -/
def galDxL2 {lo hi : ℝ} (N K : ℕ)
    (V : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi := fun n =>
  (((n.1 : ℝ) / N) • (V n).2, -(((n.1 : ℝ) / N) • (V n).1))

lemma galDxL2_galDerivModes {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ)
    (i j : ℕ) (U : GalH lo hi N K r) :
    galDxL2 N K (galDerivModes hlo hlt N K r i j U) =
      galDerivModes hlo hlt N K r (i + 1) j U := by
  funext n
  dsimp only [galDxL2, galDerivModes]
  have h1 : (((galDxCLM (lo := lo) (hi := hi) N K r)^[i + 1] U) n) =
      (((n.1 : ℝ) / N) • (((galDxCLM N K r)^[i] U) n).2,
       -(((n.1 : ℝ) / N) • (((galDxCLM N K r)^[i] U) n).1)) := by
    rw [Function.iterate_succ_apply', galDxCLM_apply]; exact Prod.ext rfl (neg_smul _ _)
  rw [h1, map_smul, map_neg, map_smul]

/-- Periodic `x`-IBP in `L²(cylMeas)` between `galSynthL2 V` and `c * galSynthL2 (galDxL2 W)`. -/
theorem galSynthL2_ibp_x {lo hi : ℝ} (hlo : 0 < lo) {N K : ℕ} (hN : 1 ≤ N)
    {c cx : ℝ × ℝ → ℝ} (hc_per : PerXRaw (N : ℝ) c) (hc_cont : ContinuousOn c (univ ×ˢ symE lo hi))
    (hcx_cont : ContinuousOn cx (univ ×ˢ symE lo hi))
    (hcd : ∀ x : ℝ, ∀ y ∈ symE lo hi, HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x)
    (V W : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) :
    (∫ q, (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q * (c q * (galSynthL2 hlo N K hN (galDxL2 N K W) : ℝ × ℝ → ℝ) q)
        ∂(cylMeas (N : ℝ) lo hi)) =
      -(∫ q, (cx q * (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q +
          c q * (galSynthL2 hlo N K hN (galDxL2 N K V) : ℝ × ℝ → ℝ) q) *
        (galSynthL2 hlo N K hN W : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  -- Bounds for `c` and `cx` on compact `Icc 0 (2πN) ×ˢ symE lo hi`
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
    (hc_cont.mono (prod_mono (subset_univ _) subset_rfl))
  obtain ⟨Mcx, hMcx⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
    (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl))
  have hmul_int : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), ContinuousOn f (univ ×ˢ symE lo hi) →
      (∀ q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi, ‖f q‖ ≤ Mf) →
      ∀ (X Y : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
      Integrable (fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) := by
    intro f Mf hf_cont hMf X Y
    have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine (((Lp.memLp X).integrable_mul (Lp.memLp Y)).norm.const_mul (max Mf 0)).mono' ?_ ?_
    · have hf_m : AEStronglyMeasurable f (cylMeas (N : ℝ) lo hi) := by
        rw [hmeas_eq]
        exact (hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hlo))
      exact (hf_m.mul (Lp.aestronglyMeasurable X)).mul (Lp.aestronglyMeasurable Y)
    · filter_upwards [hae_mem] with q hq
      rw [norm_mul, norm_mul]
      have h1 := (hMf q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mf 0)
      have h2 : ‖f q‖ * ‖(X : ℝ × ℝ → ℝ) q‖ * ‖(Y : ℝ × ℝ → ℝ) q‖ = ‖f q‖ * (‖(X : ℝ × ℝ → ℝ) q‖ * ‖(Y : ℝ × ℝ → ℝ) q‖) := by ring
      rw [h2]
      calc ‖f q‖ * (‖(X : ℝ × ℝ → ℝ) q‖ * ‖(Y : ℝ × ℝ → ℝ) q‖)
          ≤ max Mf 0 * (‖(X : ℝ × ℝ → ℝ) q‖ * ‖(Y : ℝ × ℝ → ℝ) q‖) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = max Mf 0 * ‖(X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q‖ := by rw [norm_mul]
  -- Replace `galSynthL2` by its explicit finite trigonometric sum a.e.
  let sV : ℝ × ℝ → ℝ := fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
    (((V n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) + ((V n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N))
  let sW : ℝ × ℝ → ℝ := fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
    (((W n).1 : ℝ → ℝ) q.2 * cos ((n.1 : ℝ) * q.1 / N) + ((W n).2 : ℝ → ℝ) q.2 * sin ((n.1 : ℝ) * q.1 / N))
  let sdV : ℝ × ℝ → ℝ := fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
    (((n.1 : ℝ) / N * ((V n).2 : ℝ → ℝ) q.2) * cos ((n.1 : ℝ) * q.1 / N) +
     (-((n.1 : ℝ) / N * ((V n).1 : ℝ → ℝ) q.2)) * sin ((n.1 : ℝ) * q.1 / N))
  let sdW : ℝ × ℝ → ℝ := fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
    (((n.1 : ℝ) / N * ((W n).2 : ℝ → ℝ) q.2) * cos ((n.1 : ℝ) * q.1 / N) +
     (-((n.1 : ℝ) / N * ((W n).1 : ℝ → ℝ) q.2)) * sin ((n.1 : ℝ) * q.1 / N))
  have hae_sd : ∀ (U : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi),
      (galSynthL2 hlo N K hN (galDxL2 N K U) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => ∑ n : {n : ℕ // n ∈ highFinset N K},
          (((n.1 : ℝ) / N * ((U n).2 : ℝ → ℝ) q.2) * cos ((n.1 : ℝ) * q.1 / N) +
           (-((n.1 : ℝ) / N * ((U n).1 : ℝ → ℝ) q.2)) * sin ((n.1 : ℝ) * q.1 / N)) := fun U => by
    have hall : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), ∀ n : {n : ℕ // n ∈ highFinset N K},
        (((galDxL2 N K U n).1 : ℝ → ℝ) q.2 = (n.1 : ℝ) / N * ((U n).2 : ℝ → ℝ) q.2) ∧
        (((galDxL2 N K U n).2 : ℝ → ℝ) q.2 = -((n.1 : ℝ) / N * ((U n).1 : ℝ → ℝ) q.2)) := by
      refine ae_all_iff.2 fun n => ?_
      have h1 := QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
          (ν := volume.restrict (symE lo hi))) (Lp.coeFn_smul ((n.1 : ℝ) / N) (U n).2)
      have h2_ae : ((-( ((n.1 : ℝ) / N) • (U n).1 ) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          fun y => -((n.1 : ℝ) / N * ((U n).1 : ℝ → ℝ) y) := by
        filter_upwards [Lp.coeFn_neg (((n.1 : ℝ) / N) • (U n).1), Lp.coeFn_smul ((n.1 : ℝ) / N) (U n).1] with y h1 h2
        rw [h1, Pi.neg_apply, h2, Pi.smul_apply, smul_eq_mul]
      have h2 := QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
          (ν := volume.restrict (symE lo hi))) h2_ae
      filter_upwards [h1, h2] with q hq1 hq2
      exact ⟨by simpa [galDxL2] using hq1, by simpa [galDxL2] using hq2⟩
    filter_upwards [galSynthL2_coeFn hlo N K hN (galDxL2 N K U), hall] with q h1 h2
    rw [h1]
    refine Finset.sum_congr rfl fun n _ => by rw [(h2 n).1, (h2 n).2]
  have hintL : Integrable (fun q => sV q * (c q * sdW q)) (cylMeas (N : ℝ) lo hi) := by
    refine ((hmul_int c Mc hc_cont hMc (galSynthL2 hlo N K hN V) (galSynthL2 hlo N K hN (galDxL2 N K W)))).congr ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V, hae_sd W] with q h1 h2
    rw [h1, h2]; dsimp only [sV, sdW]; ring
  have hintR : Integrable (fun q => (cx q * sV q + c q * sdV q) * sW q) (cylMeas (N : ℝ) lo hi) := by
    have h1 := (hmul_int cx Mcx hcx_cont hMcx (galSynthL2 hlo N K hN V) (galSynthL2 hlo N K hN W))
    have h2 := (hmul_int c Mc hc_cont hMc (galSynthL2 hlo N K hN (galDxL2 N K V)) (galSynthL2 hlo N K hN W))
    refine (h1.add h2).congr ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V, galSynthL2_coeFn hlo N K hN W, hae_sd V] with q hv hw hdv
    simp only [Pi.add_apply]; rw [hv, hw, hdv]; dsimp only [sV, sW, sdV]; ring
  have hL_eq : (∫ q, (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q *
        (c q * (galSynthL2 hlo N K hN (galDxL2 N K W) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, sV q * (c q * sdW q) ∂(cylMeas (N : ℝ) lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V, hae_sd W] with q h1 h2; rw [h1, h2]
  have hR_eq : (∫ q, (cx q * (galSynthL2 hlo N K hN V : ℝ × ℝ → ℝ) q +
        c q * (galSynthL2 hlo N K hN (galDxL2 N K V) : ℝ × ℝ → ℝ) q) *
        (galSynthL2 hlo N K hN W : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ q, (cx q * sV q + c q * sdV q) * sW q ∂(cylMeas (N : ℝ) lo hi) := by
    refine integral_congr_ae ?_
    filter_upwards [galSynthL2_coeFn hlo N K hN V, galSynthL2_coeFn hlo N K hN W, hae_sd V] with q h1 h2 h3
    rw [h1, h2, h3]
  rw [hL_eq, hR_eq, cylMeas, integral_prod_symm _ hintL, integral_prod_symm _ hintR, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => ?_
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
  have hder_trig : ∀ (U : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi) (x : ℝ),
      HasDerivAt (fun x' => ∑ n : {n : ℕ // n ∈ highFinset N K},
          (((U n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * x' / N) + ((U n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * x' / N)))
        (∑ n : {n : ℕ // n ∈ highFinset N K},
          (((n.1 : ℝ) / N * ((U n).2 : ℝ → ℝ) y) * cos ((n.1 : ℝ) * x / N) +
           (-((n.1 : ℝ) / N * ((U n).1 : ℝ → ℝ) y)) * sin ((n.1 : ℝ) * x / N))) x := fun U x => by
    have hterm : ∀ n : {n : ℕ // n ∈ highFinset N K},
        HasDerivAt (fun x' => ((U n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * x' / N) +
            ((U n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * x' / N))
          (((n.1 : ℝ) / N * ((U n).2 : ℝ → ℝ) y) * cos ((n.1 : ℝ) * x / N) +
           (-((n.1 : ℝ) / N * ((U n).1 : ℝ → ℝ) y)) * sin ((n.1 : ℝ) * x / N)) x := fun n => by
      have hl : HasDerivAt (fun x' => (n.1 : ℝ) * x' / N) ((n.1 : ℝ) / N) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul (n.1 : ℝ)).div_const (N : ℝ)
      refine (((hl.cos).const_mul _).add ((hl.sin).const_mul _)).congr_deriv ?_; ring
    exact HasDerivAt.fun_sum (fun n _ => hterm n)
  have hprod_d : ∀ x, HasDerivAt (fun x' => c (x', y) * sV (x', y) * sW (x', y))
      ((cx (x, y) * sV (x, y) + c (x, y) * sdV (x, y)) * sW (x, y) + sV (x, y) * (c (x, y) * sdW (x, y))) x := fun x => by
    have h1 := ((hcd x y hy).mul (hder_trig V x)).mul (hder_trig W x)
    exact h1.congr_deriv (by simp only [Pi.mul_apply, sV, sW, sdV, sdW]; ring)
  have hcont_V : Continuous (fun x => sV (x, y)) := by
    dsimp [sV]; fun_prop
  have hcont_W : Continuous (fun x => sW (x, y)) := by
    dsimp [sW]; fun_prop
  have hcont_dV : Continuous (fun x => sdV (x, y)) := by
    dsimp [sdV]; fun_prop
  have hcont_dW : Continuous (fun x => sdW (x, y)) := by
    dsimp [sdW]; fun_prop
  have hcont_c : Continuous (fun x => c (x, y)) :=
    continuousOn_univ.1 (hc_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x _ => ⟨trivial, hy⟩)
  have hcont_cx : Continuous (fun x => cx (x, y)) :=
    continuousOn_univ.1 (hcx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x _ => ⟨trivial, hy⟩)
  have hint_a : IntervalIntegrable (fun x => (cx (x, y) * sV (x, y) + c (x, y) * sdV (x, y)) * sW (x, y))
      volume 0 (2 * π * N) := (((hcont_cx.mul hcont_V).add (hcont_c.mul hcont_dV)).mul hcont_W).intervalIntegrable _ _
  have hint_b : IntervalIntegrable (fun x => sV (x, y) * (c (x, y) * sdW (x, y)))
      volume 0 (2 * π * N) := (hcont_V.mul (hcont_c.mul hcont_dW)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod_d x) (hint_a.add hint_b)
  have hper_s : ∀ (U : {n : ℕ // n ∈ highFinset N K} → L2E lo hi × L2E lo hi),
      (∑ n : {n : ℕ // n ∈ highFinset N K},
        (((U n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * (2 * π * N) / N) +
         ((U n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * (2 * π * N) / N))) =
      ∑ n : {n : ℕ // n ∈ highFinset N K},
        (((U n).1 : ℝ → ℝ) y * cos ((n.1 : ℝ) * 0 / N) + ((U n).2 : ℝ → ℝ) y * sin ((n.1 : ℝ) * 0 / N)) := fun U => by
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : (n.1 : ℝ) * (2 * π * N) / N = (n.1 : ℝ) * 0 / N + (n.1 : ℝ) * (2 * π) := by
      field_simp [hNpos.ne']; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hper_prod : c (2 * π * N, y) * sV (2 * π * N, y) * sW (2 * π * N, y) = c (0, y) * sV (0, y) * sW (0, y) := by
    have h1 : c (2 * π * N, y) = c (0, y) := by
      simpa [zero_add] using hc_per (0, y)
    dsimp only [sV, sW]
    rw [h1, hper_s V, hper_s W]
  rw [hper_prod, sub_self, intervalIntegral.integral_add hint_a hint_b] at hftc
  linarith

/-! ### Part 3: Leibniz `L²` Commutator Bound & Full Transport Energy Pairing -/

/-- **Master Leibniz `L²` commutator bound:**
Given `g` (`PerXRaw N`, `ContinuousOn`, weak deriv table `wg`), `f` (`PerXRaw N`, `IntegrableOn`,
weak deriv table `wf`), and `W` the weak `(i, j)`-derivative of `g * f`:
if every `(a, b) ≠ (0, 0)` with `a ≤ i, b ≤ j` satisfies `case1 ∨ case2` with bound `B a b`, then
`‖W - g · wf i j‖_{L²(cylMeas)} ≤ ∑_{(a,b) ≠ (0,0)} C(i, a) C(j, b) B a b`! -/
theorem norm_sub_mul_of_hasWeakDxy_leibniz {N lo hi : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo) (hlt : lo < hi)
    {i j : ℕ} {g f : ℝ × ℝ → ℝ}
    (hg_per : PerXRaw N g) (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi))
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (wg wf : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi))
    (hwg : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b g (wg a b))
    (hwf : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b f (wf a b))
    {W : Lp ℝ 2 (cylMeas N lo hi)} (hW : HasWeakDxy N lo hi i j (fun q => g q * f q) W)
    {gwf : Lp ℝ 2 (cylMeas N lo hi)}
    (hgwf : (gwf : ℝ × ℝ → ℝ) =ᵐ[cylMeas N lo hi] fun q => g q * (wf i j : ℝ × ℝ → ℝ) q)
    (B : ℕ → ℕ → ℝ) (hB_nn : ∀ a ≤ i, ∀ b ≤ j, 0 ≤ B a b)
    (hsplit : ∀ a ≤ i, ∀ b ≤ j, ¬(a = 0 ∧ b = 0) →
      (∃ G : ℝ × ℝ → ℝ, PerXRaw N G ∧ ContinuousOn G (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wg a b : ℝ × ℝ → ℝ) q = G q) ∧
        ∃ Mg ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G q| ≤ Mg) ∧
          Mg * ‖wf (i - a) (j - b)‖ ≤ B a b) ∨
      (∃ F : ℝ × ℝ → ℝ, PerXRaw N F ∧ ContinuousOn F (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q = F q) ∧
        ∃ Mf ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F q| ≤ Mf) ∧
          ‖wg a b‖ * Mf ≤ B a b)) :
    ‖W - gwf‖ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B a b := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  set S_bd : ℝ := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
    if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B a b
  have hS_nn : 0 ≤ S_bd := Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (hB_nn a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
        b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)))
  set D : Lp ℝ 2 (cylMeas N lo hi) := W - gwf
  have hW_sub_weak : HasWeakDxy N lo hi 0 0 (D : ℝ × ℝ → ℝ) D := fun ψ _ => by
    simp only [Nat.add_zero, pow_zero, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => by simp [dxyRaw])
  have hW_sub_int : IntegrableOn (D : ℝ × ℝ → ℝ) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    have hfin : IsFiniteMeasure (cylMeas N lo hi) := by
      rw [hmeas_eq]
      exact ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
                exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (Lp.memLp D).integrable one_le_two
  refine norm_le_of_hasWeakDxy_weakL2Raw hNpos hlo hlt hS_nn hW_sub_int hW_sub_weak ?_
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨δ, hδ, hψ_supp⟩ := hψ_test.2.2
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
    have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hc : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
          ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq
        rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hc]; simpa using hψ_L2
    nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
  have h00 : ∀ q, dxyRaw 0 0 ψ q = ψ q := fun q => by simp [dxyRaw]
  simp_rw [h00]
  have hlhs_eq : (∫ q, (D : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
      (-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) := by
    have h1 : (∫ q, (D : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) -
        (∫ q, (gwf : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) := by
      calc ∫ q, (D : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)
          = ∫ q, ((W : ℝ × ℝ → ℝ) q * ψ q - (gwf : ℝ × ℝ → ℝ) q * ψ q) ∂(cylMeas N lo hi) := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub W gwf] with q hq
            rw [show (D : ℝ × ℝ → ℝ) q = ((W - gwf : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q from rfl, hq, Pi.sub_apply]; ring
        _ = (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) -
            (∫ q, (gwf : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) :=
            integral_sub ((Lp.memLp W).integrable_mul hψ_lp) ((Lp.memLp gwf).integrable_mul hψ_lp)
    have hW_eq := hW ψ hψ_test
    have hsq : (-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hW_symm : (∫ q, (W : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        (-1 : ℝ) ^ (i + j) * ∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi) := by
      rw [hW_eq, ← mul_assoc, hsq, one_mul]
    rw [h1, hW_symm]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hgwf] with q hq; rw [hq]
  rw [hlhs_eq]
  -- Show `|...| ≤ S_bd + η` for EVERY `η > 0` by passing `ε → 0⁺` in `hasWeakDxy_smooth_mul_leibniz`!
  refine le_of_forall_pos_le_add fun η hη => ?_
  let K : ℝ := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)
  have hK_pos : 0 < K + 1 := by
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  -- Step A: `ε_1` for `|∫ (moll2D ε g - g) * (f * dxyRaw i j ψ)| ≤ η / 3`
  have hf_dxy_int : Integrable (fun q => f q * dxyRaw i j ψ q) (cylMeas N lo hi) := by
    have hc := (contDiff_dxyRaw i j hψ_test.1).continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    rw [hmeas_eq]
    refine (hf_int.norm.const_mul (max M 0)).mono' (hf_int.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
    have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  set Lf := ∫ q, |f q * dxyRaw i j ψ q| ∂(cylMeas N lo hi)
  have hLf_nn : 0 ≤ Lf := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_1, hε1_pos, hε1⟩ := moll2D_tendsto_uniform hNpos hlo (show 0 < δ / 2 by linarith) hg_per hg_cont
    ((η / 3) / (Lf + 1)) (by positivity)
  -- Step B: `ε_2` for `|∫ (moll2D ε g - g) * (wf i j * ψ)| ≤ η / 3`
  have hwf_ψ_int : Integrable (fun q => (wf i j : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
    (Lp.memLp (wf i j)).integrable_mul hψ_lp
  set Lw := ∫ q, |(wf i j : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)
  have hLw_nn : 0 ≤ Lw := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_2, hε2_pos, hε2⟩ := moll2D_tendsto_uniform hNpos hlo (show 0 < δ / 2 by linarith) hg_per hg_cont
    ((η / 3) / (Lw + 1)) (by positivity)
  -- Step C: For each `(a, b) ≠ (0, 0)`, choose `ε_{a,b} > 0` via `leibniz_term_case1` / `leibniz_term_case2`
  have hex_ab : ∀ ab : Fin (i + 1) × Fin (j + 1), ∃ ε_ab > 0, ∀ ε, 0 < ε → ε < ε_ab →
      ¬(ab.1.1 = 0 ∧ ab.2.1 = 0) →
      |∫ q, (dxyRaw ab.1.1 ab.2.1 (moll2D lo hi ε g) q * (wf (i - ab.1.1) (j - ab.2.1) : ℝ × ℝ → ℝ) q) * ψ q
          ∂(cylMeas N lo hi)| ≤ B ab.1.1 ab.2.1 + (η / 3) / (K + 1) := by
    intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases h00' : a = 0 ∧ b = 0
    · exact ⟨1, zero_lt_one, fun _ _ _ hne => absurd h00' hne⟩
    · have ha' : a ≤ i := Nat.lt_succ_iff.1 ha
      have hb' : b ≤ j := Nat.lt_succ_iff.1 hb
      rcases hsplit a ha' b hb' h00' with
        ⟨G, hG_per, hG_cont, hG_ae, Mg, hMg0, hMg_bd, hMg_B⟩ |
        ⟨F, hF_per, hF_cont, hF_ae, Mf, hMf0, hMf_bd, hMf_B⟩
      · obtain ⟨ε_ab, hε_pos, hε_bd⟩ := leibniz_term_case1 (wf := wf (i - a) (j - b))
          (η' := (η / 3) / (K + 1)) (B := B a b) hN hlo hδ (by positivity)
          hg_per hg_int (hwg a ha' b hb') hψ_test hψ_supp hψ_norm hG_per hG_cont hG_ae hMg0 hMg_bd hMg_B
        exact ⟨ε_ab, hε_pos, fun ε h1 h2 _ => hε_bd ε h1 h2⟩
      · obtain ⟨ε_ab, hε_pos, hε_bd⟩ := leibniz_term_case2 (wf := wf (i - a) (j - b))
          (η' := (η / 3) / (K + 1)) (B := B a b) hN hlo hδ (by positivity)
          hg_per hg_int (hwg a ha' b hb') hψ_test hψ_supp hψ_norm hF_per hF_cont hF_ae hMf0 hMf_bd hMf_B
        exact ⟨ε_ab, hε_pos, fun ε h1 h2 _ => hε_bd ε h1 h2⟩
  choose ε_ab hεab_pos hεab_bd using hex_ab
  let ε_min : ℝ := (Finset.univ : Finset (Fin (i + 1) × Fin (j + 1))).inf'
    ⟨(⟨0, Nat.zero_lt_succ i⟩, ⟨0, Nat.zero_lt_succ j⟩), Finset.mem_univ _⟩ ε_ab
  have hεmin_pos : 0 < ε_min := (Finset.lt_inf'_iff _).2 fun ab _ => hεab_pos ab
  set ε : ℝ := min (min (δ / 2) (min ε_1 ε_2)) ε_min / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_δ2 : ε < δ / 2 := by
    have h1 : min (min (δ / 2) (min ε_1 ε_2)) ε_min ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : 0 < min (min (δ / 2) (min ε_1 ε_2)) ε_min := by positivity
    dsimp only [ε]; linarith
  have hε_lt_1 : ε < ε_1 := by
    have h1 : min (min (δ / 2) (min ε_1 ε_2)) ε_min ≤ ε_1 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : 0 < min (min (δ / 2) (min ε_1 ε_2)) ε_min := by positivity
    dsimp only [ε]; linarith
  have hε_lt_2 : ε < ε_2 := by
    have h1 : min (min (δ / 2) (min ε_1 ε_2)) ε_min ≤ ε_2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 0 < min (min (δ / 2) (min ε_1 ε_2)) ε_min := by positivity
    dsimp only [ε]; linarith
  have hε_lt_ab : ∀ ab, ε < ε_ab ab := fun ab => by
    have h1 : min (min (δ / 2) (min ε_1 ε_2)) ε_min ≤ ε_ab ab :=
      (min_le_right _ _).trans (Finset.inf'_le ε_ab (Finset.mem_univ ab))
    have h2 : 0 < min (min (δ / 2) (min ε_1 ε_2)) ε_min := by positivity
    dsimp only [ε]; linarith
  -- Apply `hasWeakDxy_smooth_mul_leibniz` to `g_ε = moll2D lo hi ε g`!
  have hgε_cd := contDiff_and_dxyRaw_moll2D hNpos hlo hε_pos hg_per hg_int
  have hleib' := hasWeakDxy_smooth_mul_leibniz hlo wf hwf hgε_cd.1 (perXRaw_moll2D hg_per) hψ_test
  have hae_cyl_mem : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hg_aem : AEStronglyMeasurable g (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact (hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hdiff_1 : |(-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))| ≤ η / 3 := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hmoll_int : Integrable (fun q => (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hgε_cd.1.continuous.continuousOn
      refine (hf_dxy_int.norm.const_mul (max Mg 0)).mono'
        ((hgε_cd.1.continuous.aestronglyMeasurable.mul hf_dxy_int.aestronglyMeasurable).congr
          (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)) ?_
      filter_upwards [hae_cyl_mem] with q hq
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
    have hg_dxy_int : Integrable (fun q => (g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
        (hg_cont.mono (prod_mono (subset_univ _) subset_rfl))
      refine (hf_dxy_int.norm.const_mul (max Mg 0)).mono'
        ((hg_aem.mul hf_dxy_int.aestronglyMeasurable).congr (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)) ?_
      filter_upwards [hae_cyl_mem] with q hq
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
    rw [← integral_sub hg_dxy_int hmoll_int]
    have h1 : |∫ q, ((g q * f q) * dxyRaw i j ψ q - (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi) := by
      have hrew : (fun q => (g q * f q) * dxyRaw i j ψ q - (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) =
          fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q) := funext fun q => by ring
      rw [hrew]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi)) ≤
        ((η / 3) / (Lf + 1)) * Lf := by
      rw [← integral_const_mul]
      refine integral_mono (((hg_dxy_int.sub hmoll_int).congr (Eventually.of_forall fun q => by
        simp only [Pi.sub_apply]; ring)).abs) (hf_dxy_int.abs.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
      · have hzero : dxyRaw i j ψ q = 0 := by
          have hev : ψ =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
            have hmem : (univ : Set ℝ) ×ˢ Ioo (q.2 - δ / 2) (q.2 + δ / 2) ∈ nhds q := by
              rw [nhds_prod_eq]
              exact Filter.prod_mem_prod Filter.univ_mem
                (Ioo_mem_nhds (show q.2 - δ / 2 < q.2 by linarith) (show q.2 < q.2 + δ / 2 by linarith))
            filter_upwards [hmem] with p hp
            apply hψ_supp p
            have hdiff : |p.2 - q.2| < δ / 2 := abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
            rcases hq with hq | hq
            · left; linarith [abs_sub_abs_le_abs_sub p.2 q.2]
            · right; linarith [abs_sub_abs_le_abs_sub q.2 p.2, abs_sub_comm q.2 p.2]
          have h1 := (Filter.EventuallyEq.iteratedFDeriv ℝ hev (i + j)).self_of_nhds
          unfold dxyRaw
          rw [h1]
          rcases Nat.eq_zero_or_pos (i + j) with h0 | hpos
          · rw [h0, iteratedFDeriv_zero_apply]
          · rw [iteratedFDeriv_const_of_ne hpos.ne']; simp
        rw [hzero, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hε1 ε hε_pos hε_lt_1 q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : ((η / 3) / (Lf + 1)) * Lf ≤ η / 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Lf + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  have hdiff_2 : |(∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤ η / 3 := by
    have hmoll_int : Integrable (fun q => (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hgε_cd.1.continuous.continuousOn
      refine (hwf_ψ_int.norm.const_mul (max Mg 0)).mono'
        ((hgε_cd.1.continuous.aestronglyMeasurable.mul hwf_ψ_int.aestronglyMeasurable).congr
          (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)) ?_
      filter_upwards [hae_cyl_mem] with q hq
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
    have hg_int' : Integrable (fun q => (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
        (hg_cont.mono (prod_mono (subset_univ _) subset_rfl))
      refine (hwf_ψ_int.norm.const_mul (max Mg 0)).mono'
        ((hg_aem.mul hwf_ψ_int.aestronglyMeasurable).congr (Eventually.of_forall fun q => by simp only [Pi.mul_apply]; ring)) ?_
      filter_upwards [hae_cyl_mem] with q hq
      rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
    rw [← integral_sub hmoll_int hg_int']
    have h1 : |∫ q, ((moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q -
          (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi) := by
      have hrew : (fun q => (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q -
            (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q) =
          fun q => (moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q) := funext fun q => by ring
      rw [hrew]
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(moll2D lo hi ε g q - g q) * ((wf i j : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi)) ≤
        ((η / 3) / (Lw + 1)) * Lw := by
      rw [← integral_const_mul]
      refine integral_mono (((hmoll_int.sub hg_int').congr (Eventually.of_forall fun q => by
        simp only [Pi.sub_apply]; ring)).abs) (hwf_ψ_int.abs.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
      · have hzero : ψ q = 0 := hψ_supp q (hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
        rw [hzero, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hε2 ε hε_pos hε_lt_2 q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : ((η / 3) / (Lw + 1)) * Lw ≤ η / 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Lw + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  -- Separate the `(0, 0)` term from `hleib'` and bound the remaining `(a, b) ≠ (0, 0)` terms!
  have hsum_split :
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0
        else (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
    have h00_term :
        (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then
            (i.choose a * j.choose b : ℝ) *
              ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)
          else 0) =
        ∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
      have hinner : ∀ a ∈ Finset.range (i + 1),
          (∑ b ∈ Finset.range (j + 1),
            if a = 0 ∧ b = 0 then
              (i.choose a * j.choose b : ℝ) *
                ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)
            else 0) =
          if a = 0 then ∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) else 0 := by
        intro a _
        by_cases ha0 : a = 0
        · subst ha0
          simp only [true_and, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
            ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          refine integral_congr_ae (Eventually.of_forall fun q => by simp [dxyRaw])
        · simp [ha0]
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
    have hadd : ∀ a b,
        (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) =
        (if a = 0 ∧ b = 0 then
          (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)
         else 0) +
        (if a = 0 ∧ b = 0 then 0
         else (i.choose a * j.choose b : ℝ) *
           ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) := by
      intro a b; split_ifs <;> ring
    have htot : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) =
        (∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) +
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          if a = 0 ∧ b = 0 then 0
          else (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
      rw [← h00_term, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => hadd a b
    linarith
  have hcomm_bd : |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      if a = 0 ∧ b = 0 then 0
      else (i.choose a * j.choose b : ℝ) *
        ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤
      S_bd + η / 3 := by
    calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), _|
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            |if a = 0 ∧ b = 0 then 0
             else (i.choose a * j.choose b : ℝ) *
               ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            ((if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * B a b) +
              (i.choose a * j.choose b : ℝ) * ((η / 3) / (K + 1))) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          by_cases h00' : a = 0 ∧ b = 0
          · rcases h00' with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, abs_zero, zero_add]
            exact mul_nonneg (by positivity) (div_nonneg (by positivity) hK_pos.le)
          · simp only [h00', ↓reduceIte]
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i.choose a * j.choose b : ℝ))]
            have hbd := hεab_bd (⟨a, Finset.mem_range.1 ha⟩, ⟨b, Finset.mem_range.1 hb⟩) ε hε_pos (hε_lt_ab _) h00'
            have := mul_le_mul_of_nonneg_left hbd (by positivity : (0 : ℝ) ≤ (i.choose a * j.choose b : ℝ))
            linarith
      _ = S_bd + K * ((η / 3) / (K + 1)) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ ≤ S_bd + η / 3 := by
          have h1 : K * ((η / 3) / (K + 1)) ≤ η / 3 := by
            rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith
          linarith
  have hleib_sign : (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi) := by
    rw [hleib', ← mul_assoc, ← sq, ← pow_mul, mul_comm (i + j) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have htri : (-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) =
      ((-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
       (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))) +
      ((∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
       (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))) +
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        if a = 0 ∧ b = 0 then 0
        else (i.choose a * j.choose b : ℝ) *
          ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) := by
    rw [← hsum_split, ← hleib_sign]; ring
  rw [htri]
  set T1 := (-1 : ℝ) ^ (i + j) * (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (-1 : ℝ) ^ (i + j) * (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))
  set T2 := (∫ q, (moll2D lo hi ε g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (g q * (wf i j : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))
  set T3 := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      if a = 0 ∧ b = 0 then 0
      else (i.choose a * j.choose b : ℝ) *
        ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)
  calc |T1 + T2 + T3| ≤ |T1 + T2| + |T3| := abs_add_le _ _
    _ ≤ |T1| + |T2| + |T3| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ η / 3 + η / 3 + (S_bd + η / 3) := add_le_add (add_le_add hdiff_1 hdiff_2) hcomm_bd
    _ = S_bd + η := by ring

/-! ### Part 3b: `galNormSq`, `C¹` horizontal derivative, and `L²`/`ℬ_n` Transport Pairings -/

/-- Exact `H^r` Parseval squared norm of a high-frequency Galerkin state `U : GalH lo hi N K r`
(summing `j` outer, `i` inner over `i + j ≤ r`). -/
def galNormSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ)
    (U : GalH lo hi N K r) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
    π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
      ((n.1 : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2)

lemma galNormSq_nonneg {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (N K r : ℕ)
    (U : GalH lo hi N K r) : 0 ≤ galNormSq hlo hlt N K r U := by
  unfold galNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma galDerivModes_norm_sq_le_galNormSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (U : GalH lo hi N K r) {i j : ℕ} (hij : i + j ≤ r) :
    ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2 ≤ galNormSq hlo hlt N K r U := by
  rw [galSynthL2_norm_sq]
  simp_rw [galDerivModes_norm_sq hlo hlt N K r i j U]
  have hterm_nn : ∀ j' ∈ Finset.range (r + 1), ∀ i' ∈ Finset.range (r + 1 - j'),
      0 ≤ π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i') *
          (‖H1D.derivL2CLM hlo hlt r j' (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j' (U n).2‖ ^ 2) :=
    fun _ _ _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have h1 : π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        ((n.1 : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) ≤
      ∑ i' ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * i') *
            (‖H1D.derivL2CLM hlo hlt r j (U n).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U n).2‖ ^ 2) :=
    Finset.single_le_sum (fun i' hi' => hterm_nn j (Finset.mem_range.2 (by omega)) i' hi')
      (Finset.mem_range.2 (by omega))
  exact h1.trans (Finset.single_le_sum
    (fun j' hj' => Finset.sum_nonneg fun i' hi' => hterm_nn j' hj' i' hi')
    (Finset.mem_range.2 (by omega)))

lemma galDerivModes_norm_le_sqrt_galNormSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (U : GalH lo hi N K r) {i j : ℕ} (hij : i + j ≤ r) :
    ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ≤ √(galNormSq hlo hlt N K r U) := by
  have hsq := galDerivModes_norm_sq_le_galNormSq hlo hlt hN U hij
  calc ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖
      = √(‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(galNormSq hlo hlt N K r U) := Real.sqrt_le_sqrt hsq

/-- Exact `HmLeRaw` bound on `galSynth U` with constant `1` (independent of `K` and `N`!). -/
theorem hmLeRaw_galSynth_galNormSq {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (U : GalH lo hi N K r) :
    HmLeRaw (N : ℝ) lo hi r (galSynth N K r U) (√(galNormSq hlo hlt N K r U)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hint : Integrable (galSynth N K r U) (cylMeas (N : ℝ) lo hi) := by
    rw [hmeas_eq]
    exact (((continuousOn_galSynth hlo hlt N K hr U).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  refine ⟨hint, ?_⟩
  rw [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r U)]
  have hweak_le : ∀ i j, i + j ≤ r →
      weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ^ 2 ≤
        ENNReal.ofReal (‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) := by
    intro i j hij
    have hw := galSynthL2_galDerivModes_hasWeakDxy hlo hlt hN hr U i j (by omega)
    have h1 : weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ≤
        ENNReal.ofReal ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ := by
      refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
      have hψ_lp := isCylTest_memLp hlo hψ_test
      have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
        have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hc : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)) =
              ∫ q, ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
            refine integral_congr_ae ?_
            filter_upwards [hψ_lp.coeFn_toLp] with q hq
            rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [hc]; simpa using hψ_L2
        nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
      rw [hw ψ hψ_test, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hip : (∫ q, (galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U) : ℝ × ℝ → ℝ) q * ψ q
            ∂(cylMeas (N : ℝ) lo hi)) =
          ⟪galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U), hψ_lp.toLp ψ⟫ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq
        rw [hq]; simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hip]
      exact (abs_real_inner_le_norm _ _).trans (by
        calc ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ * ‖hψ_lp.toLp ψ‖
            ≤ ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ * 1 :=
              mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
          _ = ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ := mul_one _)
    calc weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ^ 2
        ≤ (ENNReal.ofReal ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖) ^ 2 :=
          pow_le_pow_left h1 2
      _ = ENNReal.ofReal (‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) := by
          rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]
  have hsum_swap :
      (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
        ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) =
      galNormSq hlo hlt N K r U := by
    let F : ℕ → ℕ → ℝ := fun i j =>
      if i + j ≤ r then ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2 else 0
    have hL : (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
          ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) =
        ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1), F i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [← Finset.sum_subset (Finset.range_mono (show r + 1 - i ≤ r + 1 by omega))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : i + j ≤ r := by have := Finset.mem_range.1 hj; omega
        simp [F, hj']
      · intro j _ hnot
        have hgt : ¬(i + j ≤ r) := by rw [Finset.mem_range] at hnot; omega
        simp [F, hgt]
    have hR : galNormSq hlo hlt N K r U =
        ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), F i j := by
      unfold galNormSq
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [← Finset.sum_subset (Finset.range_mono (show r + 1 - j ≤ r + 1 by omega))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hij' : i + j ≤ r := by have := Finset.mem_range.1 hi; omega
        simp only [F, hij', ↓reduceIte, galSynthL2_norm_sq, galDerivModes_norm_sq hlo hlt N K r i j U]
      · intro i _ hnot
        have hgt : ¬(i + j ≤ r) := by rw [Finset.mem_range] at hnot; omega
        simp [F, hgt]
    rw [hL, hR, Finset.sum_comm]
  unfold hmSqRaw
  have hmin_eq : (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
        weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ^ 2) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
        weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show min r (r - i) + 1 = r + 1 - i by omega]
  rw [hmin_eq]
  calc ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
        weakL2Raw (N : ℝ) lo hi i j (galSynth N K r U) ^ 2
      ≤ ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
          ENNReal.ofReal (‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hweak_le i j (by have := Finset.mem_range.1 hi; have := Finset.mem_range.1 hj; omega)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - i),
          ‖galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r i j U)‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
    _ = ENNReal.ofReal (galNormSq hlo hlt N K r U) := by rw [hsum_swap]

/-- `K`- and `N`-uniform bound on `galNormSq (galProj f)` in terms of `HmLeRaw r f A`. -/
lemma galNormSq_galProj_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi)) (hf_hm : HmLeRaw (N : ℝ) lo hi r f A) :
    galNormSq hlo hlt N K r (galProj N K r f) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * A ^ 2 := by
  unfold galNormSq
  calc ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1 - j),
        π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
          ((n.1 : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (galProj N K r f n).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt r j (galProj N K r f n).2‖ ^ 2)
      ≤ ∑ j ∈ Finset.range (r + 1), ∑ _i ∈ Finset.range (r + 1 - j), A ^ 2 :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi =>
          galProj_parseval_le hlo hlt hN hr hA hf_cont hf_hm
            (by have := Finset.mem_range.1 hj; have := Finset.mem_range.1 hi; omega)
    _ ≤ ∑ _j ∈ Finset.range (r + 1), ∑ _i ∈ Finset.range (r + 1), A ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _
    _ = ((r + 1 : ℕ) : ℝ) ^ 2 * A ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Horizontal `HasDerivAt` for any `ContDiffOn ℝ 1` function on `univ ×ˢ symE lo hi`. -/
lemma hasDerivAt_x_dxyWithinRaw {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi)) (x y : ℝ) (hy : y ∈ symE lo hi) :
    HasDerivAt (fun x' => f (x', y)) (dxyWithinRaw lo hi 1 0 f (x, y)) x := by
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ symE lo hi) (x, y))
      (univ ×ˢ symE lo hi) (x, y) :=
    (hf.differentiableOn (by norm_num) (x, y) ⟨trivial, hy⟩).hasFDerivWithinAt
  have hγ : HasDerivWithinAt (fun x' : ℝ => (x', y)) ((1 : ℝ), (0 : ℝ)) univ x :=
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun x' : ℝ => (x', y)) univ (univ ×ˢ symE lo hi) :=
    fun _ _ => ⟨trivial, hy⟩
  have hcomp : HasDerivWithinAt (f ∘ fun x' : ℝ => (x', y))
      (fderivWithin ℝ f (univ ×ˢ symE lo hi) (x, y) (1, 0)) univ x :=
    hfd.comp_hasDerivWithinAt x hγ hmaps
  rw [hasDerivWithinAt_univ] at hcomp
  refine hcomp.congr_deriv ?_
  unfold dxyWithinRaw
  simp only [Nat.add_zero]
  have hud : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ symE lo hi) (x, y) := by
    have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
      rw [symE_eq_union hlo]
      exact uniqueDiffOn_univ.prod (fun y' hy' => hy'.elim
        (fun h => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y' h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hlt y' h).mono subset_union_right))
    exact hu (x, y) ⟨trivial, hy⟩
  rw [iteratedFDerivWithin_one_apply hud]
  congr 1

private lemma sum_choose_prod_real (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) =
      (2 : ℝ) ^ (i + j) := by
  have hi : (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) = (2 : ℝ) ^ i := by
    exact_mod_cast Nat.sum_range_choose i
  have hj : (∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)
      = ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) * (∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ i * (2 : ℝ) ^ j := by rw [hi, hj]
    _ = (2 : ℝ) ^ (i + j) := (pow_add 2 i j).symm

private lemma mulL2CLM_isSymmetric {lo hi : ℝ} (hlo : 0 < lo) (f : ℝ → ℝ)
    (hf : ContinuousOn f (symE lo hi)) (u v : L2E lo hi) :
    ⟪u, mulL2CLM hlo f hf v⟫ = ⟪mulL2CLM hlo f hf u, v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL2CLM_coeFn hlo f hf u, mulL2CLM_coeFn hlo f hf v] with y hu hv
  simp only [RCLike.inner_apply, conj_trivial]; rw [hu, hv]; ring

private lemma mulL2CLM_norm_le {lo hi : ℝ} (hlo : 0 < lo) (f : ℝ → ℝ)
    (hf : ContinuousOn f (symE lo hi)) {Mf : ℝ} (hMf0 : 0 ≤ Mf)
    (hMf : ∀ y ∈ symE lo hi, |f y| ≤ Mf) (u : L2E lo hi) :
    ‖mulL2CLM hlo f hf u‖ ≤ Mf * ‖u‖ := by
  set v : L2E lo hi := mulL2CLM hlo f hf u
  have hv_ae := mulL2CLM_coeFn hlo f hf u
  have hsq : ‖v‖ ^ 2 ≤ (Mf * ‖u‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
      ← integral_const_mul]
    have hv_int : Integrable (fun y => ⟪(v : ℝ → ℝ) y, (v : ℝ → ℝ) y⟫) (volume.restrict (symE lo hi)) :=
      ((Lp.memLp v).integrable_mul (Lp.memLp v)).congr (Eventually.of_forall fun y => by simp [sq])
    have hu_int : Integrable (fun y => ⟪(u : ℝ → ℝ) y, (u : ℝ → ℝ) y⟫) (volume.restrict (symE lo hi)) :=
      ((Lp.memLp u).integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun y => by simp [sq])
    refine integral_mono_ae hv_int (hu_int.const_mul (Mf ^ 2)) ?_
    filter_upwards [hv_ae, ae_restrict_mem (measurableSet_symE hlo)] with y hy hyE
    simp only [RCLike.inner_apply, conj_trivial]
    rw [show (v : ℝ → ℝ) y = (mulL2CLM hlo f hf u : ℝ → ℝ) y from rfl, hy]
    have hf2 : f y ^ 2 ≤ Mf ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hMf y hyE) 2; rwa [sq_abs] at this
    nlinarith [sq_nonneg ((u : ℝ → ℝ) y)]
  nlinarith [norm_nonneg v, mul_nonneg hMf0 (norm_nonneg u)]

private lemma mulPCLM_isSymmetric {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (u v : L2E S.P.lo S.P.hi) : ⟪u, mulPCLM hS v⟫ = ⟪mulPCLM hS u, v⟫ :=
  mulL2CLM_isSymmetric hS.strip.lo_pos S.P.p (profileP_contDiff hS.strip).continuous.continuousOn u v

private lemma mulPCLM_norm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {Mp : ℝ} (hMp0 : 0 ≤ Mp) (hMp : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.p y| ≤ Mp)
    (u : L2E S.P.lo S.P.hi) : ‖mulPCLM hS u‖ ≤ Mp * ‖u‖ :=
  mulL2CLM_norm_le hS.strip.lo_pos S.P.p (profileP_contDiff hS.strip).continuous.continuousOn hMp0 hMp u

private lemma mulUBPhi2CLM_coeFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B : ℝ)
    (u : L2E S.P.lo S.P.hi) :
    (mulUBPhi2CLM hS B u : ℝ → ℝ) =ᵐ[volume.restrict (symE S.P.lo S.P.hi)]
      fun y => |S.UB B y| * S.P.φ y ^ 2 * (u : ℝ → ℝ) y :=
  mulL2CLM_coeFn hS.strip.lo_pos (fun y => |S.UB B y| * S.P.φ y ^ 2)
    ((stripUB_contDiff hS B).continuous.abs.mul (hS.strip.φ_smooth.continuous.pow 2)).continuousOn u

private lemma mulUBPhi2CLM_norm_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (B : ℝ)
    {Mw : ℝ} (hMw0 : 0 ≤ Mw) (hMw : ∀ y ∈ symE S.P.lo S.P.hi, |(|S.UB B y| * S.P.φ y ^ 2)| ≤ Mw)
    (u : L2E S.P.lo S.P.hi) : ‖mulUBPhi2CLM hS B u‖ ≤ Mw * ‖u‖ :=
  mulL2CLM_norm_le hS.strip.lo_pos (fun y => |S.UB B y| * S.P.φ y ^ 2)
    ((stripUB_contDiff hS B).continuous.abs.mul (hS.strip.φ_smooth.continuous.pow 2)).continuousOn hMw0 hMw u

private lemma galTransport_csm_comm {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 4 ≤ r) {ε : ℝ} (hε : 0 ≤ ε)
    {csm : ℝ × ℝ → ℝ} (hcsm_per : PerXRaw (N : ℝ) csm)
    (hcsm_cd : ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE lo hi))
    (hcsm_bd : ∀ k ≤ r, ∀ q ∈ univ ×ˢ symE lo hi,
      ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE lo hi) q‖ ≤ ε)
    (U : GalH lo hi N K r) {i j : ℕ} (hij : i + j ≤ r) :
    ∃ (W_sm gwf_sm : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
      HasWeakDxy (N : ℝ) lo hi i j (fun q => csm q * galSynth N K r (galDxCLM N K r U) q) W_sm ∧
      ((gwf_sm : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => csm q * (galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) : ℝ × ℝ → ℝ) q) ∧
      ‖W_sm - gwf_sm‖ ≤ (2 : ℝ) ^ (i + j) * ε * √(galNormSq hlo hlt N K r U) := by
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  set fx : ℝ × ℝ → ℝ := galSynth N K r (galDxCLM N K r U)
  have hfx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
  have hsm_hm := hmLeRaw_mul_cm hN1 hlo hlt hε (mul_nonneg hCs_nn (norm_nonneg _))
    hcsm_per hcsm_cd hcsm_bd hfx_int (hCs (galDxCLM N K r U))
  have hsm_int : IntegrableOn (fun q => csm q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hsm_hm.1
  obtain ⟨W_sm, _, hW_sm⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hsm_int
    (weakL2Raw_le_of_hmLeRaw (by positivity) hij hsm_hm)
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi) := fun a b =>
    galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r a b (galDxCLM N K r U))
  have hwf_weak : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy (N : ℝ) lo hi a b fx (wf a b) := fun a _ b hb =>
    galSynthL2_galDerivModes_hasWeakDxy hlo hlt hN hr1 (galDxCLM N K r U) a b (by omega)
  have hwf_eq_U : ∀ a b, wf a b = galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r (a + 1) b U) := fun _ _ => rfl
  have hwf_ij_eq : wf i j = galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) := by
    dsimp only [wf]; congr 1; exact (galDxL2_galDerivModes hlo hlt N K r i j U).symm
  have hcsm_wf_lp : MemLp (fun q => csm q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas (N : ℝ) lo hi) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
      (hcsm_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    have hg_m : AEStronglyMeasurable csm (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact (hcsm_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine ((Lp.memLp (wf i j)).norm.const_mul (max Mg 0)).mono' (hg_m.mul (Lp.aestronglyMeasurable (wf i j))) ?_
    have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
  set gwf_sm : Lp ℝ 2 (cylMeas (N : ℝ) lo hi) := hcsm_wf_lp.toLp _
  have hwg_sm_ex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      (a + b ≤ r → HasWeakDxy (N : ℝ) lo hi a b csm w ∧
        (w : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi] dxyWithinRaw lo hi a b csm) := fun a b => by
    by_cases hab : a + b ≤ r
    · obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hcsm_per a b
        (hcsm_cd.of_le (by exact_mod_cast hab))
      exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
    · exact ⟨0, fun h => (hab h).elim⟩
  choose wg_sm hwg_sm using hwg_sm_ex
  have hgwf_sm_ae : (gwf_sm : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
      fun q => csm q * (galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) : ℝ × ℝ → ℝ) q := by
    filter_upwards [hcsm_wf_lp.coeFn_toLp] with q hq
    rw [show (gwf_sm : ℝ × ℝ → ℝ) q = (hcsm_wf_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq, hwf_ij_eq]
  refine ⟨W_sm, gwf_sm, hW_sm, hgwf_sm_ae, ?_⟩
  have hle := norm_sub_mul_of_hasWeakDxy_leibniz hN1 hlo hlt hcsm_per hcsm_cd.continuousOn hfx_int
    wg_sm wf
    (fun a ha b hb => (hwg_sm a b (by omega)).1)
    hwf_weak hW_sm hcsm_wf_lp.coeFn_toLp
    (fun _ _ => ε * √(galNormSq hlo hlt N K r U)) (fun _ _ _ _ => by positivity)
    (fun a ha b hb hne => by
      left
      have hab_le : a + b ≤ r := by omega
      have hrem_le : (i - a + 1) + (j - b) ≤ r := by omega
      refine ⟨dxyWithinRaw lo hi a b csm, dxyWithinRaw_perX hcsm_per,
        continuousOn_dxyWithinRaw hlo hlt (hcsm_cd.of_le (by exact_mod_cast hab_le)),
        (hwg_sm a b hab_le).2, ε, hε,
        fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi a b csm q).trans
          (hcsm_bd (a + b) hab_le q hq), ?_⟩
      rw [hwf_eq_U (i - a) (j - b)]
      exact mul_le_mul_of_nonneg_left (galDerivModes_norm_le_sqrt_galNormSq hlo hlt hN U hrem_le) hε)
  refine hle.trans ?_
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * (ε * √(galNormSq hlo hlt N K r U)))
      ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) * (ε * √(galNormSq hlo hlt N K r U)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          split_ifs
          · positivity
          · exact le_rfl
    _ = (2 : ℝ) ^ (i + j) * ε * √(galNormSq hlo hlt N K r U) := by
        have h1 : ∀ a, (∑ b ∈ Finset.range (j + 1),
            (i.choose a * j.choose b : ℝ) * (ε * √(galNormSq hlo hlt N K r U))) =
            (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * (ε * √(galNormSq hlo hlt N K r U)) :=
          fun _ => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul, sum_choose_prod_real i j]; ring

private lemma galTransport_cr_comm {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N K r : ℕ} (hN : 1 ≤ N) (hr : 4 ≤ r) {ε C_sob : ℝ} (hε : 0 ≤ ε) (hCsob : 0 < C_sob)
    (hsob : ∀ (g : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerXRaw (N : ℝ) g → ContinuousOn g (univ ×ˢ symE lo hi) →
      HmLeRaw (N : ℝ) lo hi (r - 2 + 2) g A →
      ContDiffOn ℝ (r - 2 : ℕ) g (univ ×ˢ symE lo hi) ∧
      ∀ k ≤ r - 2, ∀ q ∈ univ ×ˢ symE lo hi, ‖iteratedFDerivWithin ℝ k g (univ ×ˢ symE lo hi) q‖ ≤ C_sob * A)
    {cr : ℝ × ℝ → ℝ} (hcr_per : PerXRaw (N : ℝ) cr) (hcr_cont : ContinuousOn cr (univ ×ˢ symE lo hi))
    (hcr_hm : HmLeRaw (N : ℝ) lo hi r cr ε)
    (U : GalH lo hi N K r) {i j : ℕ} (hij : i + j ≤ r) :
    ∃ (W_r gwf_r : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
      HasWeakDxy (N : ℝ) lo hi i j (fun q => cr q * galSynth N K r (galDxCLM N K r U) q) W_r ∧
      ((gwf_r : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
        fun q => cr q * (galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) : ℝ × ℝ → ℝ) q) ∧
      ‖W_r - gwf_r‖ ≤ (2 : ℝ) ^ (i + j) * C_sob * ε * √(galNormSq hlo hlt N K r U) := by
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hsob_cr := hsob cr ε hε hcr_per hcr_cont (by simpa [show r - 2 + 2 = r by omega] using hcr_hm)
  have hU_per := perXRaw_galSynth hN U
  have hU_cont := continuousOn_galSynth hlo hlt N K hr1 U
  have hU_hm := hmLeRaw_galSynth_galNormSq hlo hlt hN hr1 U
  have hsob_U := hsob (galSynth N K r U) (√(galNormSq hlo hlt N K r U)) (Real.sqrt_nonneg _)
    hU_per hU_cont (by simpa [show r - 2 + 2 = r by omega] using hU_hm)
  set fx : ℝ × ℝ → ℝ := galSynth N K r (galDxCLM N K r U)
  have hfx_per := perXRaw_galSynth hN (galDxCLM N K r U)
  have hfx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
  have hfx_int : IntegrableOn fx (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  have hcr_mul_hm := hCalg N hN cr fx ε (C_s * ‖galDxCLM N K r U‖) hε (mul_nonneg hCs_nn (norm_nonneg _))
    hcr_per hcr_cont hcr_hm hfx_per hfx_cont (hCs (galDxCLM N K r U))
  have hcr_mul_int : IntegrableOn (fun q => cr q * fx q) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_mul_hm.1
  obtain ⟨W_r, _, hW_r⟩ := exists_hasWeakDxy_of_weakL2Raw hlo (by positivity) hcr_mul_int
    (weakL2Raw_le_of_hmLeRaw (by positivity) hij hcr_mul_hm)
  let wf : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi) := fun a b =>
    galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r a b (galDxCLM N K r U))
  have hwf_weak : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy (N : ℝ) lo hi a b fx (wf a b) := fun a _ b hb =>
    galSynthL2_galDerivModes_hasWeakDxy hlo hlt hN hr1 (galDxCLM N K r U) a b (by omega)
  have hwf_eq_U : ∀ a b, wf a b = galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r (a + 1) b U) := fun _ _ => rfl
  have hwf_ij_eq : wf i j = galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) := by
    dsimp only [wf]; congr 1; exact (galDxL2_galDerivModes hlo hlt N K r i j U).symm
  have hcr_wf_lp : MemLp (fun q => cr q * (wf i j : ℝ × ℝ → ℝ) q) 2 (cylMeas (N : ℝ) lo hi) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo)).exists_bound_of_continuousOn
      (hcr_cont.mono (prod_mono (subset_univ _) subset_rfl))
    have hg_m : AEStronglyMeasurable cr (cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_eq]
      exact (hcr_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine ((Lp.memLp (wf i j)).norm.const_mul (max Mg 0)).mono' (hg_m.mul (Lp.aestronglyMeasurable (wf i j))) ?_
    have hae : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)) (norm_nonneg _)
  set gwf_r : Lp ℝ 2 (cylMeas (N : ℝ) lo hi) := hcr_wf_lp.toLp _
  have hcr_int : IntegrableOn cr (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hcr_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hwg_cr_ex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
      (a + b ≤ r → ‖w‖ ≤ ε ∧ HasWeakDxy (N : ℝ) lo hi a b cr w) ∧
      (a + b ≤ r - 2 → (w : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi] dxyWithinRaw lo hi a b cr) := fun a b => by
    by_cases hlow : a + b ≤ r - 2
    · have hcd_ab : ContDiffOn ℝ (a + b : ℕ) cr (univ ×ˢ symE lo hi) :=
        hsob_cr.1.of_le (by exact_mod_cast hlow)
      obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hcr_per a b hcd_ab
      have hwn := norm_toLp_le_of_hasWeakDxy_continuousOn hNpos hlo hlt hε
        (dxyWithinRaw_perX hcr_per) (continuousOn_dxyWithinRaw hlo hlt hcd_ab) hmem hw
        (weakL2Raw_le_of_hmLeRaw hε (by omega) hcr_hm)
      exact ⟨hmem.toLp _, ⟨fun _ => ⟨hwn, hw⟩, fun _ => hmem.coeFn_toLp⟩⟩
    · by_cases hhi : a + b ≤ r
      · obtain ⟨w, hwn, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hε hcr_int
          (weakL2Raw_le_of_hmLeRaw hε hhi hcr_hm)
        exact ⟨w, ⟨fun _ => ⟨hwn, hw⟩, fun h => (hlow h).elim⟩⟩
      · exact ⟨0, ⟨fun h => (hhi h).elim, fun h => (hlow h).elim⟩⟩
  choose wg_cr hwg_cr1 hwg_cr2 using hwg_cr_ex
  have hgwf_r_ae : (gwf_r : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
      fun q => cr q * (galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) : ℝ × ℝ → ℝ) q := by
    filter_upwards [hcr_wf_lp.coeFn_toLp] with q hq
    rw [show (gwf_r : ℝ × ℝ → ℝ) q = (hcr_wf_lp.toLp _ : ℝ × ℝ → ℝ) q from rfl, hq, hwf_ij_eq]
  refine ⟨W_r, gwf_r, hW_r, hgwf_r_ae, ?_⟩
  have hle := norm_sub_mul_of_hasWeakDxy_leibniz hN1 hlo hlt hcr_per hcr_cont hfx_int
    wg_cr wf
    (fun a ha b hb => (hwg_cr1 a b (by omega)).2)
    hwf_weak hW_r hcr_wf_lp.coeFn_toLp
    (fun _ _ => C_sob * ε * √(galNormSq hlo hlt N K r U)) (fun _ _ _ _ => by positivity)
    (fun a ha b hb hne => by
      by_cases hlow : a + b ≤ r - 2
      · left
        have hrem_le : (i - a + 1) + (j - b) ≤ r := by omega
        refine ⟨dxyWithinRaw lo hi a b cr, dxyWithinRaw_perX hcr_per,
          continuousOn_dxyWithinRaw hlo hlt (hsob_cr.1.of_le (by exact_mod_cast hlow)),
          hwg_cr2 a b hlow, C_sob * ε, by positivity,
          fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi a b cr q).trans
            (hsob_cr.2 (a + b) hlow q hq), ?_⟩
        rw [hwf_eq_U (i - a) (j - b)]
        have := mul_le_mul_of_nonneg_left (galDerivModes_norm_le_sqrt_galNormSq hlo hlt hN U hrem_le)
          (by positivity : 0 ≤ C_sob * ε)
        linarith
      · right
        have hlow_U : (i - a + 1) + (j - b) ≤ r - 2 := by omega
        have hcd_U : ContDiffOn ℝ ((i - a + 1) + (j - b) : ℕ) (galSynth N K r U) (univ ×ˢ symE lo hi) :=
          hsob_U.1.of_le (by exact_mod_cast hlow_U)
        obtain ⟨hmem_U, hw_U⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hU_per (i - a + 1) (j - b) hcd_U
        have hw_gal := galSynthL2_galDerivModes_hasWeakDxy hlo hlt hN hr1 U (i - a + 1) (j - b) (by omega)
        have hae_U : (wf (i - a) (j - b) : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi]
            dxyWithinRaw lo hi (i - a + 1) (j - b) (galSynth N K r U) := by
          rw [hwf_eq_U (i - a) (j - b)]
          have heq_lp : galSynthL2 hlo N K hN (galDerivModes hlo hlt N K r (i - a + 1) (j - b) U) =
              hmem_U.toLp _ := hasWeakDxy_unique hNpos hlo hlt hw_gal hw_U
          rw [heq_lp]; exact hmem_U.coeFn_toLp
        refine ⟨dxyWithinRaw lo hi (i - a + 1) (j - b) (galSynth N K r U), dxyWithinRaw_perX hU_per,
          continuousOn_dxyWithinRaw hlo hlt hcd_U, hae_U, C_sob * √(galNormSq hlo hlt N K r U), by positivity,
          fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi (i - a + 1) (j - b) (galSynth N K r U) q).trans
            (hsob_U.2 ((i - a + 1) + (j - b)) hlow_U q hq), ?_⟩
        have := mul_le_mul_of_nonneg_right (hwg_cr1 a b (by omega)).1
          (by positivity : 0 ≤ C_sob * √(galNormSq hlo hlt N K r U))
        linarith)
  refine hle.trans ?_
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (if a = 0 ∧ b = 0 then 0 else (i.choose a * j.choose b : ℝ) * (C_sob * ε * √(galNormSq hlo hlt N K r U)))
      ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) * (C_sob * ε * √(galNormSq hlo hlt N K r U)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          split_ifs
          · positivity
          · exact le_rfl
    _ = (2 : ℝ) ^ (i + j) * C_sob * ε * √(galNormSq hlo hlt N K r U) := by
        have h1 : ∀ a, (∑ b ∈ Finset.range (j + 1),
            (i.choose a * j.choose b : ℝ) * (C_sob * ε * √(galNormSq hlo hlt N K r U))) =
            (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * (C_sob * ε * √(galNormSq hlo hlt N K r U)) :=
          fun _ => (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul, sum_choose_prod_real i j]; ring

/-- Shared weak-derivative splitting for the real transport operator `-(csm + cr) ∂_x (galSynth U)`:
splits the weak `(i, j)`-derivative of `-((csm + cr) * dxRaw (galSynth U))` into the principal
transport term `-(c · ∂_x (∂_x^i ∂_y^j U))` plus a commutator `W_comm` bounded in `L²` by
`C_tr * ε * √(galNormSq U)` (with `C_tr > 0` depending ONLY on `lo, hi, r` for `4 ≤ r`!). -/
theorem galTransport_weak_split {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {r : ℕ} (hr : 4 ≤ r) :
    ∃ C_tr > 0, ∀ {N K : ℕ} (hN : 1 ≤ N) {ε : ℝ}, 0 ≤ ε →
      ∀ {csm cr : ℝ × ℝ → ℝ},
        PerXRaw (N : ℝ) csm → ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE lo hi) →
        (∀ k ≤ r, ∀ q ∈ univ ×ˢ symE lo hi, ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE lo hi) q‖ ≤ ε) →
        PerXRaw (N : ℝ) cr → ContinuousOn cr (univ ×ˢ symE lo hi) →
        HmLeRaw (N : ℝ) lo hi r cr ε →
        ∀ (U : GalH lo hi N K r) {i j : ℕ}, i + j ≤ r →
          let c : ℝ × ℝ → ℝ := fun q => csm q + cr q
          let cx : ℝ × ℝ → ℝ := fun q => dxyWithinRaw lo hi 1 0 csm q + dxyWithinRaw lo hi 1 0 cr q
          let h : ℝ × ℝ → ℝ := fun q => -(c q * dxRaw (galSynth N K r U) q)
          PerXRaw (N : ℝ) c ∧
          ContinuousOn c (univ ×ˢ symE lo hi) ∧
          ContinuousOn cx (univ ×ˢ symE lo hi) ∧
          (∀ x y, y ∈ symE lo hi → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x) ∧
          (∀ q ∈ univ ×ˢ symE lo hi, |c q| ≤ C_tr * ε ∧ |cx q| ≤ C_tr * ε) ∧
          ∃ (W_T W_comm : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
            HasWeakDxy (N : ℝ) lo hi i j h W_T ∧
            ((W_T : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) lo hi] fun q =>
              -(c q * (galSynthL2 hlo N K hN (galDxL2 N K (galDerivModes hlo hlt N K r i j U)) : ℝ × ℝ → ℝ) q) +
                (W_comm : ℝ × ℝ → ℝ) q) ∧
            ‖W_comm‖ ≤ C_tr * ε * √(galNormSq hlo hlt N K r U) := by
  obtain ⟨C_sob, hCsob_pos, hsob⟩ := cyl_sobolev_Ck_embedding hlo hlt (r - 2)
  set C_tr : ℝ := (2 : ℝ) ^ r * (1 + C_sob) + 2
  refine ⟨C_tr, by positivity, ?_⟩
  intro N K hN ε hε csm cr hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U i j hij
  have hr1 : 1 ≤ r := by omega
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hsob_cr := hsob N cr ε hN hε hcr_per hcr_cont (by simpa [show r - 2 + 2 = r by omega] using hcr_hm)
  let c : ℝ × ℝ → ℝ := fun q => csm q + cr q
  let cx : ℝ × ℝ → ℝ := fun q => dxyWithinRaw lo hi 1 0 csm q + dxyWithinRaw lo hi 1 0 cr q
  have hc_per : PerXRaw (N : ℝ) c := fun q => by dsimp only [c]; rw [hcsm_per q, hcr_per q]
  have hc_cont : ContinuousOn c (univ ×ˢ symE lo hi) := hcsm_cd.continuousOn.add hcr_cont
  have hcsm_cd1 : ContDiffOn ℝ (1 : ℕ) csm (univ ×ˢ symE lo hi) :=
    hcsm_cd.of_le (by exact_mod_cast (show 1 ≤ r by omega))
  have hcr_cd1 : ContDiffOn ℝ (1 : ℕ) cr (univ ×ˢ symE lo hi) :=
    hsob_cr.1.of_le (by exact_mod_cast (show 1 ≤ r - 2 by omega))
  have hcx_cont : ContinuousOn cx (univ ×ˢ symE lo hi) :=
    (continuousOn_dxyWithinRaw hlo hlt (by simpa using hcsm_cd1)).add
      (continuousOn_dxyWithinRaw hlo hlt (by simpa using hcr_cd1))
  have hcd : ∀ x y, y ∈ symE lo hi → HasDerivAt (fun x' => c (x', y)) (cx (x, y)) x := fun x y hy =>
    (hasDerivAt_x_dxyWithinRaw hlo hlt hcsm_cd1 x y hy).add (hasDerivAt_x_dxyWithinRaw hlo hlt hcr_cd1 x y hy)
  have hc_bd : ∀ q ∈ univ ×ˢ symE lo hi, |c q| ≤ C_tr * ε ∧ |cx q| ≤ C_tr * ε := fun q hq => by
    have h1 : |csm q| ≤ ε := by
      have h0 := abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 0 0 csm q
      have h0_eq : dxyWithinRaw lo hi 0 0 csm q = csm q := by
        unfold dxyWithinRaw; simp [iteratedFDerivWithin_zero_apply]
      rw [h0_eq] at h0; exact h0.trans (hcsm_bd 0 (Nat.zero_le r) q hq)
    have h2 : |cr q| ≤ C_sob * ε := by
      have h0 := abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 0 0 cr q
      have h0_eq : dxyWithinRaw lo hi 0 0 cr q = cr q := by
        unfold dxyWithinRaw; simp [iteratedFDerivWithin_zero_apply]
      rw [h0_eq] at h0; exact h0.trans (hsob_cr.2 0 (Nat.zero_le _) q hq)
    have h3 : |dxyWithinRaw lo hi 1 0 csm q| ≤ ε :=
      (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 1 0 csm q).trans (hcsm_bd 1 (by omega) q hq)
    have h4 : |dxyWithinRaw lo hi 1 0 cr q| ≤ C_sob * ε :=
      (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi 1 0 cr q).trans (hsob_cr.2 1 (by omega) q hq)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    exact ⟨by calc |c q| ≤ |csm q| + |cr q| := abs_add_le _ _
                _ ≤ (1 + C_sob) * ε := by linarith
                _ ≤ C_tr * ε := mul_le_mul_of_nonneg_right (by dsimp [C_tr]; nlinarith) hε,
           by calc |cx q| ≤ |dxyWithinRaw lo hi 1 0 csm q| + |dxyWithinRaw lo hi 1 0 cr q| := abs_add_le _ _
                _ ≤ (1 + C_sob) * ε := by linarith
                _ ≤ C_tr * ε := mul_le_mul_of_nonneg_right (by dsimp [C_tr]; nlinarith) hε⟩
  refine ⟨hc_per, hc_cont, hcx_cont, hcd, hc_bd, ?_⟩
  obtain ⟨W_sm, gwf_sm, hW_sm, hgwf_sm, hcomm_sm⟩ :=
    galTransport_csm_comm hlo hlt hN hr hε hcsm_per hcsm_cd hcsm_bd U hij
  obtain ⟨W_r, gwf_r, hW_r, hgwf_r, hcomm_r⟩ :=
    galTransport_cr_comm hlo hlt hN hr hε hCsob_pos (fun g A hA => hsob N g A hN hA)
      hcr_per hcr_cont hcr_hm U hij
  set fx : ℝ × ℝ → ℝ := galSynth N K r (galDxCLM N K r U)
  have hfx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
  refine ⟨-(W_sm + W_r), -((W_sm - gwf_sm) + (W_r - gwf_r)), ?_, ?_, ?_⟩
  · intro ψ hψ
    have hψ_lp := isCylTest_memLp hlo hψ
    have h1 := hW_sm ψ hψ
    have h2 := hW_r ψ hψ
    have hae_cyl : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q.2 ∈ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
    have hL_eq : (∫ q, (-(c q * dxRaw (galSynth N K r U) q)) * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) lo hi)) =
        -((∫ q, (csm q * fx q) * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) lo hi)) +
          (∫ q, (cr q * fx q) * dxyRaw i j ψ q ∂(cylMeas (N : ℝ) lo hi))) := by
      have hint1 : Integrable (fun q => (csm q * fx q) * dxyRaw i j ψ q) (cylMeas (N : ℝ) lo hi) := by
        rw [hmeas_eq]
        exact ((((hcsm_cd.continuousOn.mul hfx_cont).mul (isCylTest_dxyRaw i j hψ).1.continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      have hint2 : Integrable (fun q => (cr q * fx q) * dxyRaw i j ψ q) (cylMeas (N : ℝ) lo hi) := by
        rw [hmeas_eq]
        exact ((((hcr_cont.mul hfx_cont).mul (isCylTest_dxyRaw i j hψ).1.continuous.continuousOn).mono
          (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [← integral_add hint1 hint2, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae_cyl] with q hq
      dsimp only [c, fx]; rw [dxRaw_galSynth hlo N K hr1 U q]; ring
    have hR_eq : (∫ q, ((-(W_sm + W_r) : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)) : ℝ × ℝ → ℝ) q * ψ q
          ∂(cylMeas (N : ℝ) lo hi)) =
        -((∫ q, (W_sm : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) lo hi)) +
          (∫ q, (W_r : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas (N : ℝ) lo hi))) := by
      have hint_sm : Integrable (fun q => (W_sm : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) lo hi) :=
        (Lp.memLp W_sm).integrable_mul hψ_lp
      have hint_r : Integrable (fun q => (W_r : ℝ × ℝ → ℝ) q * ψ q) (cylMeas (N : ℝ) lo hi) :=
        (Lp.memLp W_r).integrable_mul hψ_lp
      rw [← integral_add hint_sm hint_r, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg (W_sm + W_r), Lp.coeFn_add W_sm W_r] with q h1' h2'
      rw [h1', Pi.neg_apply, h2', Pi.add_apply]; ring
    rw [hL_eq, hR_eq, h1, h2]; ring
  · filter_upwards [Lp.coeFn_neg (W_sm + W_r), Lp.coeFn_add W_sm W_r,
      Lp.coeFn_neg ((W_sm - gwf_sm) + (W_r - gwf_r)), Lp.coeFn_add (W_sm - gwf_sm) (W_r - gwf_r),
      Lp.coeFn_sub W_sm gwf_sm, Lp.coeFn_sub W_r gwf_r, hgwf_sm, hgwf_r] with q h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.neg_apply, h2, Pi.add_apply, h3, Pi.neg_apply, h4, Pi.add_apply,
      h5, Pi.sub_apply, h6, Pi.sub_apply, h7, h8]
    ring
  · rw [norm_neg]
    have hpow : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hij
    calc ‖(W_sm - gwf_sm) + (W_r - gwf_r)‖
        ≤ ‖W_sm - gwf_sm‖ + ‖W_r - gwf_r‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (i + j) * ε * √(galNormSq hlo hlt N K r U) +
          (2 : ℝ) ^ (i + j) * C_sob * ε * √(galNormSq hlo hlt N K r U) := add_le_add hcomm_sm hcomm_r
      _ = (2 : ℝ) ^ (i + j) * (1 + C_sob) * (ε * √(galNormSq hlo hlt N K r U)) := by ring
      _ ≤ C_tr * (ε * √(galNormSq hlo hlt N K r U)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_tr]; nlinarith) (by positivity)
      _ = C_tr * ε * √(galNormSq hlo hlt N K r U) := by ring

/-- **Plain `L²` transport energy pairing bound (`4 ≤ r`, `i + j ≤ r`):**
`K`- and `N`-uniform bound on `|π N ∑_n (⟪(V_{ij} n).1, (T_{ij} n).1⟫ + ⟪(V_{ij} n).2, (T_{ij} n).2⟫)|`
for `T_U = galProj (-(csm + cr) ∂_x (galSynth U))`! -/
theorem galTransport_L2_pairing_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {r : ℕ} (hr : 4 ≤ r) :
    ∃ C_L2 > 0, ∀ {N K : ℕ}, 1 ≤ N → ∀ {ε : ℝ}, 0 ≤ ε →
      ∀ {csm cr : ℝ × ℝ → ℝ},
        PerXRaw (N : ℝ) csm → ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE lo hi) →
        (∀ k ≤ r, ∀ q ∈ univ ×ˢ symE lo hi, ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE lo hi) q‖ ≤ ε) →
        PerXRaw (N : ℝ) cr → ContinuousOn cr (univ ×ˢ symE lo hi) →
        HmLeRaw (N : ℝ) lo hi r cr ε →
        ∀ (U : GalH lo hi N K r) {i j : ℕ}, i + j ≤ r →
          let T_U := galProj (lo := lo) (hi := hi) N K r
            (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q))
          let V_ij := galDerivModes hlo hlt N K r i j U
          let T_ij := galDerivModes hlo hlt N K r i j T_U
          |π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (⟪(V_ij n).1, (T_ij n).1⟫ + ⟪(V_ij n).2, (T_ij n).2⟫)| ≤
            C_L2 * ε * galNormSq hlo hlt N K r U := by
  obtain ⟨C_tr, hCtr_pos, hsplit⟩ := galTransport_weak_split hlo hlt hr
  refine ⟨2 * C_tr, by positivity, ?_⟩
  intro N K hN ε hε csm cr hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U i j hij
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨hc_per, hc_cont, hcx_cont, hcd, hc_bd, W_T, W_comm, hWT_weak, hWT_ae, hWcomm_bd⟩ :=
    hsplit hN hε hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U hij
  set c : ℝ × ℝ → ℝ := fun q => csm q + cr q
  set cx : ℝ × ℝ → ℝ := fun q => dxyWithinRaw lo hi 1 0 csm q + dxyWithinRaw lo hi 1 0 cr q
  set h : ℝ × ℝ → ℝ := fun q => -(c q * dxRaw (galSynth N K r U) q)
  set V_ij := galDerivModes hlo hlt N K r i j U
  -- Verify `h` is `PerXRaw`, `ContinuousOn`, and `HmLeRaw r` (for `galDerivModes_galProj_inner_eq`)
  have hfx_per := perXRaw_galSynth hN (galDxCLM N K r U)
  have hfx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
  have hdx_eq : ∀ q, dxRaw (galSynth N K r U) q = galSynth N K r (galDxCLM N K r U) q :=
    dxRaw_galSynth hlo N K hr1 U
  have hh_per : PerXRaw (N : ℝ) h := fun q => by
    dsimp only [h]; rw [hc_per q, hdx_eq, hdx_eq, hfx_per q]
  have hh_cont : ContinuousOn h (univ ×ˢ symE lo hi) :=
    (hc_cont.mul (hfx_cont.congr fun q _ => hdx_eq q)).neg
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
  have hfx_int : IntegrableOn (galSynth N K r (galDxCLM N K r U)) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hsm_hm := hmLeRaw_mul_cm hN1 hlo hlt hε (mul_nonneg hCs_nn (norm_nonneg _))
    hcsm_per hcsm_cd hcsm_bd hfx_int (hCs (galDxCLM N K r U))
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  have hcr_mul_hm := hCalg N hN cr (galSynth N K r (galDxCLM N K r U)) ε (C_s * ‖galDxCLM N K r U‖)
    hε (mul_nonneg hCs_nn (norm_nonneg _)) hcr_per hcr_cont hcr_hm hfx_per hfx_cont (hCs (galDxCLM N K r U))
  have h1_int : IntegrableOn (fun q => csm q * galSynth N K r (galDxCLM N K r U) q)
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hsm_hm.1
  have h2_int : IntegrableOn (fun q => cr q * galSynth N K r (galDxCLM N K r U) q)
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_mul_hm.1
  have h12_hm := hmLeRaw_smul (-1 : ℝ) (by positivity)
    (hmLeRaw_add hlo (by positivity) (by positivity) h1_int h2_int hsm_hm hcr_mul_hm)
  have hh_eq_fn : h = fun q => (-1 : ℝ) * (csm q * galSynth N K r (galDxCLM N K r U) q +
      cr q * galSynth N K r (galDxCLM N K r U) q) := funext fun q => by
    dsimp only [h, c]; rw [hdx_eq q]; ring
  have hh_hm : HmLeRaw (N : ℝ) lo hi r h _ := hh_eq_fn ▸ h12_hm
  -- Identify the pairing with `⟪galSynthL2 V_ij, W_T⟫`!
  have hpair_eq := galDerivModes_galProj_inner_eq hlo hlt hN hr1 i j (by omega) (by positivity)
    hh_per hh_cont hh_hm hWT_weak V_ij
  dsimp only
  rw [hpair_eq]
  -- Split `⟪galSynthL2 V_ij, W_T⟫ = -(∫ V_ij * (c * d_x V_ij)) + ⟪galSynthL2 V_ij, W_comm⟫`!
  have hibp := galSynthL2_ibp_x hlo hN hc_per hc_cont hcx_cont hcd V_ij V_ij
  have hprinc : (∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
        (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi)) =
      -(1 / 2 : ℝ) * ∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi) := by
    have hmul_int : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), ContinuousOn f (univ ×ˢ symE lo hi) →
        (∀ q ∈ univ ×ˢ symE lo hi, |f q| ≤ Mf) →
        ∀ (X Y : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)),
        Integrable (fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) := by
      intro f Mf hf_cont hMf X Y
      have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
        rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
      refine (((Lp.memLp X).integrable_mul (Lp.memLp Y)).norm.const_mul (max Mf 0)).mono' ?_ ?_
      · have hf_m : AEStronglyMeasurable f (cylMeas (N : ℝ) lo hi) := by
          rw [hmeas_eq]
          exact (hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
            (measurableSet_Ioc.prod (measurableSet_symE hlo))
        exact (hf_m.mul (Lp.aestronglyMeasurable X)).mul (Lp.aestronglyMeasurable Y)
      · filter_upwards [hae_mem] with q hq
        rw [norm_mul, norm_mul, mul_assoc, ← norm_mul]
        have h1 : ‖f q‖ ≤ max Mf 0 := by
          rw [Real.norm_eq_abs]; exact (hMf q ⟨trivial, hq.2⟩).trans (le_max_left Mf 0)
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hint1 := hmul_int cx (C_tr * ε) hcx_cont (fun q hq => (hc_bd q hq).2)
      (galSynthL2 hlo N K hN V_ij) (galSynthL2 hlo N K hN V_ij)
    have hint2 := hmul_int c (C_tr * ε) hc_cont (fun q hq => (hc_bd q hq).1)
      (galSynthL2 hlo N K hN (galDxL2 N K V_ij)) (galSynthL2 hlo N K hN V_ij)
    have hsplit_r : (∫ q, (cx q * (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q +
          c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) *
          (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)) =
        (∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) +
        (∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
          (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi)) := by
      have h1 : (fun q => (cx q * (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q +
            c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) *
            (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) =
          fun q => cx q * (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q * (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q +
            c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q *
              (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q := funext fun q => by ring
      rw [h1, integral_add hint1 hint2]
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun q => by ring)
      · refine integral_congr_ae (Eventually.of_forall fun q => by ring)
    rw [hsplit_r] at hibp
    linarith
  have hinner_split : ⟪galSynthL2 hlo N K hN V_ij, W_T⟫ =
      (1 / 2 : ℝ) * (∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) +
        ⟪galSynthL2 hlo N K hN V_ij, W_comm⟫ := by
    have h1 : ⟪galSynthL2 hlo N K hN V_ij, W_T⟫ =
        -(∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
          (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi)) +
        ⟪galSynthL2 hlo N K hN V_ij, W_comm⟫ := by
      have hint_a : Integrable (fun q => (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
          (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q))) (cylMeas (N : ℝ) lo hi) := by
        have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
          rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
        refine (((Lp.memLp (galSynthL2 hlo N K hN V_ij)).integrable_mul
            (Lp.memLp (galSynthL2 hlo N K hN (galDxL2 N K V_ij)))).norm.const_mul (C_tr * ε)).mono' ?_ ?_
        · have hc_m : AEStronglyMeasurable c (cylMeas (N : ℝ) lo hi) := by
            rw [hmeas_eq]
            exact (hc_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
              (measurableSet_Ioc.prod (measurableSet_symE hlo))
          exact (Lp.aestronglyMeasurable _).mul ((hc_m.mul (Lp.aestronglyMeasurable _)).neg)
        · filter_upwards [hae_mem] with q hq
          simp only [norm_mul, norm_neg, Pi.mul_apply, Real.norm_eq_abs]
          have h1' := (hc_bd q ⟨trivial, hq.2⟩).1
          calc |(galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q| *
                (|c q| * |(galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q|)
              = |c q| * (|(galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q| *
                  |(galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q|) := by ring
            _ ≤ C_tr * ε * (|(galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q| *
                  |(galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q|) :=
                mul_le_mul_of_nonneg_right h1' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have hint_b : Integrable (fun q => (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
          (W_comm : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) :=
        (Lp.memLp (galSynthL2 hlo N K hN V_ij)).integrable_mul (Lp.memLp W_comm)
      rw [L2.inner_def, L2.inner_def]
      calc ∫ q, ⟪(galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q, (W_T : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi)
          = ∫ q, ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
              (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q)) +
              (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi) := by
            refine integral_congr_ae ?_
            filter_upwards [hWT_ae] with q hq
            simp only [RCLike.inner_apply, conj_trivial]; rw [hq]; ring
        _ = (∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
              (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q)) ∂(cylMeas (N : ℝ) lo hi)) +
            (∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)) :=
            integral_add hint_a hint_b
        _ = -(∫ q, (galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q *
              (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_ij) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) lo hi)) +
            ∫ q, ⟪(galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q, (W_comm : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) lo hi) := by
            congr 1
            · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun q => by ring)
            · refine integral_congr_ae (Eventually.of_forall fun q => by simp [RCLike.inner_apply, mul_comm])
    rw [h1, hprinc]; ring
  rw [hinner_split]
  have hV_sq : ‖galSynthL2 hlo N K hN V_ij‖ ^ 2 ≤ galNormSq hlo hlt N K r U :=
    galDerivModes_norm_sq_le_galNormSq hlo hlt hN U hij
  have hV_le : ‖galSynthL2 hlo N K hN V_ij‖ ≤ √(galNormSq hlo hlt N K r U) :=
    galDerivModes_norm_le_sqrt_galNormSq hlo hlt hN U hij
  have hterm1 : |(1 / 2 : ℝ) * ∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2
        ∂(cylMeas (N : ℝ) lo hi)| ≤ (1 / 2 : ℝ) * C_tr * ε * galNormSq hlo hlt N K r U := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hnorm_int : |∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)| ≤
        ∫ q, |cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2| ∂(cylMeas (N : ℝ) lo hi) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2) (μ := cylMeas (N : ℝ) lo hi)
    have hsq_int : Integrable (fun q => ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2)
        (cylMeas (N : ℝ) lo hi) := (Lp.memLp _).integrable_sq
    have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    have hcx_int : Integrable (fun q => |cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2|)
        (cylMeas (N : ℝ) lo hi) := by
      refine (hsq_int.const_mul (C_tr * ε)).mono' ?_ ?_
      · have hcx_m : AEStronglyMeasurable cx (cylMeas (N : ℝ) lo hi) := by
          rw [hmeas_eq]
          exact (hcx_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
            (measurableSet_Ioc.prod (measurableSet_symE hlo))
        exact continuous_abs.comp_aestronglyMeasurable (hcx_m.mul ((Lp.aestronglyMeasurable _).pow 2))
      · filter_upwards [hae_mem] with q hq
        rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_sq]
        exact mul_le_mul_of_nonneg_right (hc_bd q ⟨trivial, hq.2⟩).2 (sq_nonneg _)
    have hmono : (∫ q, |cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2| ∂(cylMeas (N : ℝ) lo hi)) ≤
        C_tr * ε * ‖galSynthL2 hlo N K hN V_ij‖ ^ 2 := by
      have hsq_eq : (∫ q, ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) =
          ‖galSynthL2 hlo N K hN V_ij‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun q => by simp [sq])
      rw [← hsq_eq, ← integral_const_mul]
      refine integral_mono_ae hcx_int (hsq_int.const_mul _) ?_
      filter_upwards [hae_mem] with q hq
      rw [abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right (hc_bd q ⟨trivial, hq.2⟩).2 (sq_nonneg _)
    have hle1 : |∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)| ≤
        C_tr * ε * galNormSq hlo hlt N K r U :=
      (hnorm_int.trans hmono).trans (mul_le_mul_of_nonneg_left hV_sq (by positivity))
    nlinarith
  have hterm2 : |⟪galSynthL2 hlo N K hN V_ij, W_comm⟫| ≤ C_tr * ε * galNormSq hlo hlt N K r U := by
    calc |⟪galSynthL2 hlo N K hN V_ij, W_comm⟫|
        ≤ ‖galSynthL2 hlo N K hN V_ij‖ * ‖W_comm‖ := abs_real_inner_le_norm _ _
      _ ≤ √(galNormSq hlo hlt N K r U) * (C_tr * ε * √(galNormSq hlo hlt N K r U)) :=
          mul_le_mul hV_le hWcomm_bd (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = C_tr * ε * (√(galNormSq hlo hlt N K r U) ^ 2) := by ring
      _ = C_tr * ε * galNormSq hlo hlt N K r U := by rw [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r U)]
  calc |(1 / 2 : ℝ) * (∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)) +
        ⟪galSynthL2 hlo N K hN V_ij, W_comm⟫|
      ≤ |(1 / 2 : ℝ) * ∫ q, cx q * ((galSynthL2 hlo N K hN V_ij : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) lo hi)| +
        |⟪galSynthL2 hlo N K hN V_ij, W_comm⟫| := abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * C_tr * ε * galNormSq hlo hlt N K r U + C_tr * ε * galNormSq hlo hlt N K r U :=
        add_le_add hterm1 hterm2
    _ ≤ (2 * C_tr) * ε * galNormSq hlo hlt N K r U := by
        have : 0 ≤ C_tr * ε * galNormSq hlo hlt N K r U :=
          mul_nonneg (mul_nonneg hCtr_pos.le hε) (galNormSq_nonneg hlo hlt N K r U)
        linarith

private lemma cyl_mul_inner_bound {lo hi : ℝ} (hlo : 0 < lo) {N : ℕ} (f : ℝ × ℝ → ℝ) {Mf : ℝ}
    (hMf0 : 0 ≤ Mf) (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hMf : ∀ q ∈ univ ×ˢ symE lo hi, |f q| ≤ Mf)
    (X Y : Lp ℝ 2 (cylMeas (N : ℝ) lo hi)) :
    Integrable (fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) ∧
    |∫ q, f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)| ≤ Mf * ‖X‖ * ‖Y‖ := by
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hint : Integrable (fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) lo hi) := by
    refine (((Lp.memLp X).integrable_mul (Lp.memLp Y)).norm.const_mul Mf).mono' ?_ ?_
    · have hf_m : AEStronglyMeasurable f (cylMeas (N : ℝ) lo hi) := by
        rw [hmeas_eq]
        exact (hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hlo))
      exact (hf_m.mul (Lp.aestronglyMeasurable X)).mul (Lp.aestronglyMeasurable Y)
    · filter_upwards [hae_mem] with q hq
      rw [norm_mul, norm_mul, mul_assoc, ← norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hMf q ⟨trivial, hq.2⟩) (norm_nonneg _)
  refine ⟨hint, ?_⟩
  have h1 : |∫ q, f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)| ≤
      ∫ q, Mf * (|(X : ℝ × ℝ → ℝ) q| * |(Y : ℝ × ℝ → ℝ) q|) ∂(cylMeas (N : ℝ) lo hi) := by
    have hni : |∫ q, f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)| ≤
        ∫ q, |f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q| ∂(cylMeas (N : ℝ) lo hi) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (μ := cylMeas (N : ℝ) lo hi)
    refine hni.trans (integral_mono_ae hint.abs (((Lp.memLp X).abs.integrable_mul (Lp.memLp Y).abs).const_mul Mf) ?_)
    filter_upwards [hae_mem] with q hq
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMf q ⟨trivial, hq.2⟩) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : (∫ q, |(X : ℝ × ℝ → ℝ) q| * |(Y : ℝ × ℝ → ℝ) q| ∂(cylMeas (N : ℝ) lo hi)) ≤ ‖X‖ * ‖Y‖ := by
    have hXabs : MemLp (fun q => |(X : ℝ × ℝ → ℝ) q|) 2 (cylMeas (N : ℝ) lo hi) := (Lp.memLp X).abs
    have hYabs : MemLp (fun q => |(Y : ℝ × ℝ → ℝ) q|) 2 (cylMeas (N : ℝ) lo hi) := (Lp.memLp Y).abs
    have hip : (∫ q, |(X : ℝ × ℝ → ℝ) q| * |(Y : ℝ × ℝ → ℝ) q| ∂(cylMeas (N : ℝ) lo hi)) =
        ⟪hXabs.toLp _, hYabs.toLp _⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hXabs.coeFn_toLp, hYabs.coeFn_toLp] with q hx hy
      rw [hx, hy]; simp [mul_comm]
    have hnX : ‖hXabs.toLp _‖ = ‖X‖ := by
      have hsq : ‖hXabs.toLp _‖ ^ 2 = ‖X‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hXabs.coeFn_toLp] with q hq
        rw [hq]; simp only [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      nlinarith [norm_nonneg (hXabs.toLp _), norm_nonneg X]
    have hnY : ‖hYabs.toLp _‖ = ‖Y‖ := by
      have hsq : ‖hYabs.toLp _‖ ^ 2 = ‖Y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hYabs.coeFn_toLp] with q hq
        rw [hq]; simp only [RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
      nlinarith [norm_nonneg (hYabs.toLp _), norm_nonneg Y]
    rw [hip, ← hnX, ← hnY]; exact real_inner_le_norm _ _
  rw [integral_const_mul] at h1
  calc |∫ q, f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) lo hi)|
      ≤ Mf * ∫ q, |(X : ℝ × ℝ → ℝ) q| * |(Y : ℝ × ℝ → ℝ) q| ∂(cylMeas (N : ℝ) lo hi) := h1
    _ ≤ Mf * (‖X‖ * ‖Y‖) := mul_le_mul_of_nonneg_left h2 hMf0
    _ = Mf * ‖X‖ * ‖Y‖ := by ring

/-- **`ℬ_n`-weighted transport energy pairing bound (`4 ≤ r`, `j = 0`, `i ≤ r`):**
`K`- and `N`-uniform bound on the `ℬ_n(κ_n, B)` transport pairing (using `opDK_even_odd_inner_eq`,
`gkerConvL2CLM_isSymmetric`, `gkerConvL2CLM_opNorm_le`, and `galSynthL2_ibp_x`, with the
`(n/N) * ‖G_{κ_n}‖ ≤ 1/lam` cancellation eliminating all `K`-dependence!). -/
theorem galTransport_B_pairing_bound {S : Shear} {c_S C_S : ℝ} (hS : GoodShear S c_S C_S)
    {r : ℕ} (hr : 4 ≤ r) :
    ∃ C_B > 0, ∀ {N K : ℕ} (hN : 1 ≤ N) {lam B ε : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B), 0 ≤ ε →
      ∀ {csm cr : ℝ × ℝ → ℝ},
        PerXRaw (N : ℝ) csm → ContDiffOn ℝ (r : ℕ) csm (univ ×ˢ symE S.P.lo S.P.hi) →
        (∀ k ≤ r, ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi,
          ‖iteratedFDerivWithin ℝ k csm (univ ×ˢ symE S.P.lo S.P.hi) q‖ ≤ ε) →
        PerXRaw (N : ℝ) cr → ContinuousOn cr (univ ×ˢ symE S.P.lo S.P.hi) →
        HmLeRaw (N : ℝ) S.P.lo S.P.hi r cr ε →
        ∀ (U : GalH S.P.lo S.P.hi N K r) {i : ℕ}, i ≤ r →
          let T_U := galProj (lo := S.P.lo) (hi := S.P.hi) N K r
            (fun q => -((csm q + cr q) * dxRaw (galSynth N K r U) q))
          let V_i := galDerivModes hS.strip.lo_pos hS.strip.lo_lt_hi N K r i 0 U
          let T_i := galDerivModes hS.strip.lo_pos hS.strip.lo_lt_hi N K r i 0 T_U
          |π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
            (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
               mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega)))
                 (Nat.cast_pos.2 (by omega)))
             ⟪evenSignL2CLM hS (V_i n).1, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).1)⟫ +
             ⟪oddSignL2CLM hS (V_i n).1, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).1)⟫ +
             ⟪evenSignL2CLM hS (V_i n).2, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).2)⟫ +
             ⟪oddSignL2CLM hS (V_i n).2, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).2)⟫)| ≤
            C_B * (1 + B + 1 / lam) * ε * galNormSq hS.strip.lo_pos hS.strip.lo_lt_hi N K r U := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨C_tr, hCtr_pos, hsplit⟩ := galTransport_weak_split hlo hlt hr
  obtain ⟨M_U, hMU_nn, hMU_bd⟩ := stripUB_deriv_bound hS 0
  obtain ⟨M_φ, hMφ_bd⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
    hS.strip.φ_smooth.continuous.continuousOn
  obtain ⟨M_p, hMp_bd⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn
    (profileP_contDiff hS.strip).continuous.continuousOn
  set A_φ : ℝ := max M_φ 0
  set A_p : ℝ := max M_p 0
  set C_M : ℝ := M_U * A_φ ^ 2
  set C_B : ℝ := (2 * C_M + 3 * A_p ^ 2 + 1) * C_tr
  refine ⟨C_B, by positivity, ?_⟩
  intro N K hN lam B ε hlam hB hε csm cr hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U i hi
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
      volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨hc_per, hc_cont, hcx_cont, hcd, hc_bd, W_T, W_comm, hWT_weak, hWT_ae, hWcomm_bd⟩ :=
    hsplit hN hε hcsm_per hcsm_cd hcsm_bd hcr_per hcr_cont hcr_hm U (show i + 0 ≤ r by omega)
  set c : ℝ × ℝ → ℝ := fun q => csm q + cr q
  set cx : ℝ × ℝ → ℝ := fun q => dxyWithinRaw S.P.lo S.P.hi 1 0 csm q + dxyWithinRaw S.P.lo S.P.hi 1 0 cr q
  set h : ℝ × ℝ → ℝ := fun q => -(c q * dxRaw (galSynth N K r U) q)
  set T_U := galProj (lo := S.P.lo) (hi := S.P.hi) N K r h
  set V_i := galDerivModes hlo hlt N K r i 0 U
  set T_i := galDerivModes hlo hlt N K r i 0 T_U
  -- Build `M_V` and `G_V` mode vectors!
  let M_V : {n : ℕ // n ∈ highFinset N K} → L2E S.P.lo S.P.hi × L2E S.P.lo S.P.hi := fun n =>
    (mulUBPhi2CLM hS B (V_i n).1, mulUBPhi2CLM hS B (V_i n).2)
  let G_V : {n : ℕ // n ∈ highFinset N K} → L2E S.P.lo S.P.hi × L2E S.P.lo S.P.hi := fun n =>
    let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
      mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
    (mulPCLM hS (gkerConvL2CLM hlo hκ (mulPCLM hS (V_i n).1)),
     mulPCLM hS (gkerConvL2CLM hlo hκ (mulPCLM hS (V_i n).2)))
  -- Rewrite the `ℬ_n` sum as `⟪galSynthL2 M_V, W_T⟫ - ⟪galSynthL2 G_V, W_T⟫`!
  have hfx_per := perXRaw_galSynth hN (galDxCLM N K r U)
  have hfx_cont := continuousOn_galSynth hlo hlt N K hr1 (galDxCLM N K r U)
  have hdx_eq : ∀ q, dxRaw (galSynth N K r U) q = galSynth N K r (galDxCLM N K r U) q :=
    dxRaw_galSynth hlo N K hr1 U
  have hh_per : PerXRaw (N : ℝ) h := fun q => by
    dsimp only [h]; rw [hc_per q, hdx_eq, hdx_eq, hfx_per q]
  have hh_cont : ContinuousOn h (univ ×ˢ symE S.P.lo S.P.hi) :=
    (hc_cont.mul (hfx_cont.congr fun q _ => hdx_eq q)).neg
  obtain ⟨C_s, hCs_nn, hCs⟩ := exists_galSynth_hmLeRaw_bound hlo hlt (N := N) (K := K) hN hr1
  have hfx_int : IntegrableOn (galSynth N K r (galDxCLM N K r U))
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume :=
    ((hfx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE (hi := S.P.hi) hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hsm_hm := hmLeRaw_mul_cm hN1 hlo hlt hε (mul_nonneg hCs_nn (norm_nonneg _))
    hcsm_per hcsm_cd hcsm_bd hfx_int (hCs (galDxCLM N K r U))
  obtain ⟨C_alg, hCalg_pos, hCalg⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  have hcr_mul_hm := hCalg N hN cr (galSynth N K r (galDxCLM N K r U)) ε (C_s * ‖galDxCLM N K r U‖)
    hε (mul_nonneg hCs_nn (norm_nonneg _)) hcr_per hcr_cont hcr_hm hfx_per hfx_cont (hCs (galDxCLM N K r U))
  have h1_int : IntegrableOn (fun q => csm q * galSynth N K r (galDxCLM N K r U) q)
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hsm_hm.1
  have h2_int : IntegrableOn (fun q => cr q * galSynth N K r (galDxCLM N K r U) q)
      (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcr_mul_hm.1
  have h12_hm := hmLeRaw_smul (-1 : ℝ) (by positivity)
    (hmLeRaw_add hlo (by positivity) (by positivity) h1_int h2_int hsm_hm hcr_mul_hm)
  have hh_eq_fn : h = fun q => (-1 : ℝ) * (csm q * galSynth N K r (galDxCLM N K r U) q +
      cr q * galSynth N K r (galDxCLM N K r U) q) := funext fun q => by
    dsimp only [h, c]; rw [hdx_eq q]; ring
  have hh_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi r h _ := hh_eq_fn ▸ h12_hm
  have hB_eq :
      (π * (N : ℝ) * ∑ n : {n : ℕ // n ∈ highFinset N K},
        (let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
           mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega)))
             (Nat.cast_pos.2 (by omega)))
         ⟪evenSignL2CLM hS (V_i n).1, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).1)⟫ +
         ⟪oddSignL2CLM hS (V_i n).1, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).1)⟫ +
         ⟪evenSignL2CLM hS (V_i n).2, opDCLM hS hκ hB (evenSignL2CLM hS (T_i n).2)⟫ +
         ⟪oddSignL2CLM hS (V_i n).2, opKCLM hS hκ hB (oddSignL2CLM hS (T_i n).2)⟫)) =
      ⟪galSynthL2 hlo N K hN M_V, W_T⟫ - ⟪galSynthL2 hlo N K hN G_V, W_T⟫ := by
    rw [← galDerivModes_galProj_inner_eq hlo hlt hN hr1 i 0 (Nat.zero_le r) (by positivity) hh_per hh_cont hh_hm hWT_weak M_V,
      ← galDerivModes_galProj_inner_eq hlo hlt hN hr1 i 0 (Nat.zero_le r) (by positivity) hh_per hh_cont hh_hm hWT_weak G_V,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
      mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
    have h1 := opDK_even_odd_inner_eq hS hκ hB (V_i n).1 (T_i n).1
    have h2 := opDK_even_odd_inner_eq hS hκ hB (V_i n).2 (T_i n).2
    have hsym1 : ⟪mulPCLM hS (V_i n).1, gkerConvL2CLM hlo hκ (mulPCLM hS (T_i n).1)⟫ =
        ⟪(G_V n).1, (T_i n).1⟫ := by
      dsimp only [G_V]
      rw [gkerConvL2CLM_isSymmetric hlo hκ, mulPCLM_isSymmetric hS]
    have hsym2 : ⟪mulPCLM hS (V_i n).2, gkerConvL2CLM hlo hκ (mulPCLM hS (T_i n).2)⟫ =
        ⟪(G_V n).2, (T_i n).2⟫ := by
      dsimp only [G_V]
      rw [gkerConvL2CLM_isSymmetric hlo hκ, mulPCLM_isSymmetric hS]
    have h1' := h1
    have h2' := h2
    rw [hsym1] at h1'
    rw [hsym2] at h2'
    dsimp only [M_V, T_i, T_U] at h1' h2' ⊢
    linarith
  dsimp only
  rw [hB_eq]
  -- Pointwise bounds on `|U_B(y)| φ(y)²` and `|p(y)|` on `symE`
  have hw_bd : ∀ y ∈ symE S.P.lo S.P.hi, |(|S.UB B y| * S.P.φ y ^ 2)| ≤ C_M * (1 + B) := fun y hy => by
    have hU := hMU_bd B 0 (Nat.zero_le 0) y hy
    rw [iteratedDeriv_zero, abs_of_nonneg hB] at hU
    have hφ : |S.P.φ y| ≤ A_φ := (Real.norm_eq_abs _ ▸ hMφ_bd y hy).trans (le_max_left _ _)
    rw [abs_mul, abs_abs, abs_pow]
    calc |S.UB B y| * |S.P.φ y| ^ 2 ≤ (M_U * (1 + B)) * A_φ ^ 2 :=
          mul_le_mul hU (pow_le_pow_left₀ (abs_nonneg _) hφ 2) (sq_nonneg _) (by positivity)
      _ = C_M * (1 + B) := by dsimp [C_M]; ring
  have hp_bd : ∀ y ∈ symE S.P.lo S.P.hi, |S.P.p y| ≤ A_p := fun y hy =>
    (Real.norm_eq_abs _ ▸ hMp_bd y hy).trans (le_max_left _ _)
  -- Norm bounds on `galSynthL2 V_i`, `galSynthL2 M_V`, `galSynthL2 G_V`, and `galSynthL2 (galDxL2 G_V)`!
  have hV_le : ‖galSynthL2 hlo N K hN V_i‖ ≤ √(galNormSq hlo hlt N K r U) :=
    galDerivModes_norm_le_sqrt_galNormSq hlo hlt hN U (show i + 0 ≤ r by omega)
  have hV_sq : ‖galSynthL2 hlo N K hN V_i‖ ^ 2 ≤ galNormSq hlo hlt N K r U :=
    galDerivModes_norm_sq_le_galNormSq hlo hlt hN U (show i + 0 ≤ r by omega)
  have hMV_norm : ‖galSynthL2 hlo N K hN M_V‖ ≤ C_M * (1 + B) * ‖galSynthL2 hlo N K hN V_i‖ := by
    have hsq : ‖galSynthL2 hlo N K hN M_V‖ ^ 2 ≤ (C_M * (1 + B) * ‖galSynthL2 hlo N K hN V_i‖) ^ 2 := by
      rw [mul_pow, galSynthL2_norm_sq hlo N K hN M_V, galSynthL2_norm_sq hlo N K hN V_i,
        mul_left_comm _ (π * (N : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ π * (N : ℝ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h1 : ‖(M_V n).1‖ ≤ C_M * (1 + B) * ‖(V_i n).1‖ :=
        mulUBPhi2CLM_norm_le hS B (by positivity) hw_bd (V_i n).1
      have h2 : ‖(M_V n).2‖ ≤ C_M * (1 + B) * ‖(V_i n).2‖ :=
        mulUBPhi2CLM_norm_le hS B (by positivity) hw_bd (V_i n).2
      have hs1 : ‖(M_V n).1‖ ^ 2 ≤ (C_M * (1 + B)) ^ 2 * ‖(V_i n).1‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 : ‖(M_V n).2‖ ^ 2 ≤ (C_M * (1 + B)) ^ 2 * ‖(V_i n).2‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    nlinarith [norm_nonneg (galSynthL2 hlo N K hN M_V),
      show 0 ≤ C_M * (1 + B) * ‖galSynthL2 hlo N K hN V_i‖ by positivity]
  have hGV_mode : ∀ (n : {n : ℕ // n ∈ highFinset N K}) (u : L2E S.P.lo S.P.hi),
      let hκ : 0 < lam * ((n.1 : ℝ) / N) :=
        mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
      ‖mulPCLM hS (gkerConvL2CLM hlo hκ (mulPCLM hS u))‖ ≤
        A_p ^ 2 * (lam * ((n.1 : ℝ) / N))⁻¹ * ‖u‖ := fun n u => by
    have hκ : 0 < lam * ((n.1 : ℝ) / N) :=
      mul_pos hlam (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos)
    have h1 : ‖mulPCLM hS (gkerConvL2CLM hlo hκ (mulPCLM hS u))‖ ≤
        A_p * ‖gkerConvL2CLM hlo hκ (mulPCLM hS u)‖ :=
      mulPCLM_norm_le hS (le_max_right _ _) hp_bd (gkerConvL2CLM hlo hκ (mulPCLM hS u))
    have h2 : ‖gkerConvL2CLM hlo hκ (mulPCLM hS u)‖ ≤ (lam * ((n.1 : ℝ) / N))⁻¹ * ‖mulPCLM hS u‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (gkerConvL2CLM_opNorm_le hlo hκ) (norm_nonneg _))
    have h3 : ‖mulPCLM hS u‖ ≤ A_p * ‖u‖ :=
      mulPCLM_norm_le hS (le_max_right _ _) hp_bd u
    calc ‖mulPCLM hS (gkerConvL2CLM hlo hκ (mulPCLM hS u))‖
        ≤ A_p * ‖gkerConvL2CLM hlo hκ (mulPCLM hS u)‖ := h1
      _ ≤ A_p * ((lam * ((n.1 : ℝ) / N))⁻¹ * ‖mulPCLM hS u‖) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ ≤ A_p * ((lam * ((n.1 : ℝ) / N))⁻¹ * (A_p * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (le_max_right _ _)
      _ = A_p ^ 2 * (lam * ((n.1 : ℝ) / N))⁻¹ * ‖u‖ := by ring
  have hGV_norm : ‖galSynthL2 hlo N K hN G_V‖ ≤ A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖ := by
    have hsq : ‖galSynthL2 hlo N K hN G_V‖ ^ 2 ≤ (A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖) ^ 2 := by
      rw [mul_pow, galSynthL2_norm_sq hlo N K hN G_V, galSynthL2_norm_sq hlo N K hN V_i,
        mul_left_comm _ (π * (N : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ π * (N : ℝ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hn_ge : (1 : ℝ) ≤ (n.1 : ℝ) / N := by
        rw [one_le_div hNpos]
        have := (mem_highFinset.1 n.2).2
        have : N ≤ n.1 := by omega
        exact_mod_cast this
      have hinv : (lam * ((n.1 : ℝ) / N))⁻¹ ≤ 1 / lam := by
        rw [one_div]; exact inv_anti₀ hlam (by nlinarith)
      have h1 := (hGV_mode n (V_i n).1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (sq_nonneg A_p)) (norm_nonneg _))
      have h2 := (hGV_mode n (V_i n).2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv (sq_nonneg A_p)) (norm_nonneg _))
      have hs1 : ‖(G_V n).1‖ ^ 2 ≤ (A_p ^ 2 * (1 / lam)) ^ 2 * ‖(V_i n).1‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 : ‖(G_V n).2‖ ^ 2 ≤ (A_p ^ 2 * (1 / lam)) ^ 2 * ‖(V_i n).2‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    nlinarith [norm_nonneg (galSynthL2 hlo N K hN G_V),
      show 0 ≤ A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖ by positivity]
  have hdGV_norm : ‖galSynthL2 hlo N K hN (galDxL2 N K G_V)‖ ≤
      A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖ := by
    have hsq : ‖galSynthL2 hlo N K hN (galDxL2 N K G_V)‖ ^ 2 ≤
        (A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖) ^ 2 := by
      rw [mul_pow, galSynthL2_norm_sq hlo N K hN (galDxL2 N K G_V), galSynthL2_norm_sq hlo N K hN V_i,
        mul_left_comm _ (π * (N : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ π * (N : ℝ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hn_pos : (0 : ℝ) < (n.1 : ℝ) / N :=
        div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by have := (highFinset_pos hN n.2).1; omega))) hNpos
      have hcancel : ((n.1 : ℝ) / N) * (lam * ((n.1 : ℝ) / N))⁻¹ = 1 / lam := by
        rw [mul_inv, ← mul_assoc, mul_comm ((n.1 : ℝ) / N) lam⁻¹, mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', mul_one, one_div]
      have hd1 : ‖(galDxL2 N K G_V n).1‖ ≤ A_p ^ 2 * (1 / lam) * ‖(V_i n).2‖ := by
        simp only [galDxL2, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
        calc ((n.1 : ℝ) / N) * ‖(G_V n).2‖
            ≤ ((n.1 : ℝ) / N) * (A_p ^ 2 * (lam * ((n.1 : ℝ) / N))⁻¹ * ‖(V_i n).2‖) :=
              mul_le_mul_of_nonneg_left (hGV_mode n (V_i n).2) hn_pos.le
          _ = A_p ^ 2 * (((n.1 : ℝ) / N) * (lam * ((n.1 : ℝ) / N))⁻¹) * ‖(V_i n).2‖ := by ring
          _ = A_p ^ 2 * (1 / lam) * ‖(V_i n).2‖ := by rw [hcancel]
      have hd2 : ‖(galDxL2 N K G_V n).2‖ ≤ A_p ^ 2 * (1 / lam) * ‖(V_i n).1‖ := by
        simp only [galDxL2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos]
        calc ((n.1 : ℝ) / N) * ‖(G_V n).1‖
            ≤ ((n.1 : ℝ) / N) * (A_p ^ 2 * (lam * ((n.1 : ℝ) / N))⁻¹ * ‖(V_i n).1‖) :=
              mul_le_mul_of_nonneg_left (hGV_mode n (V_i n).1) hn_pos.le
          _ = A_p ^ 2 * (((n.1 : ℝ) / N) * (lam * ((n.1 : ℝ) / N))⁻¹) * ‖(V_i n).1‖ := by ring
          _ = A_p ^ 2 * (1 / lam) * ‖(V_i n).1‖ := by rw [hcancel]
      have hs1 : ‖(galDxL2 N K G_V n).1‖ ^ 2 ≤ (A_p ^ 2 * (1 / lam)) ^ 2 * ‖(V_i n).2‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hd1 2
      have hs2 : ‖(galDxL2 N K G_V n).2‖ ^ 2 ≤ (A_p ^ 2 * (1 / lam)) ^ 2 * ‖(V_i n).1‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hd2 2
      linarith
    nlinarith [norm_nonneg (galSynthL2 hlo N K hN (galDxL2 N K G_V)),
      show 0 ≤ A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖ by positivity]
  -- Helper: split `⟪X, W_T⟫ = -(∫ X * (c * d_x V_i)) + ⟪X, W_comm⟫` for any `X ∈ L²(cylMeas)`
  have hsplit_inner : ∀ X : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi),
      ⟪X, W_T⟫ =
        -(∫ q, (X : ℝ × ℝ → ℝ) q * (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q)
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) + ⟪X, W_comm⟫ := fun X => by
    have hint_a : Integrable (fun q => (X : ℝ × ℝ → ℝ) q *
        (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q)))
        (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi),
          q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi := by
        rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
      refine (((Lp.memLp X).integrable_mul
          (Lp.memLp (galSynthL2 hlo N K hN (galDxL2 N K V_i)))).norm.const_mul (C_tr * ε)).mono' ?_ ?_
      · have hc_m : AEStronglyMeasurable c (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [hmeas_eq]
          exact (hc_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
            (measurableSet_Ioc.prod (measurableSet_symE hlo))
        exact (Lp.aestronglyMeasurable X).mul ((hc_m.mul (Lp.aestronglyMeasurable _)).neg)
      · filter_upwards [hae_mem] with q hq
        simp only [norm_mul, norm_neg, Pi.mul_apply, Real.norm_eq_abs]
        have h1' := (hc_bd q ⟨trivial, hq.2⟩).1
        calc |(X : ℝ × ℝ → ℝ) q| * (|c q| * |(galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q|)
            = |c q| * (|(X : ℝ × ℝ → ℝ) q| * |(galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q|) := by ring
          _ ≤ C_tr * ε * (|(X : ℝ × ℝ → ℝ) q| * |(galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q|) :=
              mul_le_mul_of_nonneg_right h1' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hint_b : Integrable (fun q => (X : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q)
        (cylMeas (N : ℝ) S.P.lo S.P.hi) := (Lp.memLp X).integrable_mul (Lp.memLp W_comm)
    rw [L2.inner_def, L2.inner_def]
    calc ∫ q, ⟪(X : ℝ × ℝ → ℝ) q, (W_T : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)
        = ∫ q, ((X : ℝ × ℝ → ℝ) q * (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q)) +
            (X : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hWT_ae] with q hq
          simp only [RCLike.inner_apply, conj_trivial]; rw [hq]; ring
      _ = (∫ q, (X : ℝ × ℝ → ℝ) q * (-(c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q))
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (X : ℝ × ℝ → ℝ) q * (W_comm : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) :=
          integral_add hint_a hint_b
      _ = -(∫ q, (X : ℝ × ℝ → ℝ) q * (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q)
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          ∫ q, ⟪(X : ℝ × ℝ → ℝ) q, (W_comm : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          congr 1
          · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun q => by ring)
          · refine integral_congr_ae (Eventually.of_forall fun q => by simp [RCLike.inner_apply, mul_comm])
  -- Bound 1: `|⟪galSynthL2 M_V, W_T⟫| ≤ 2 * C_M * (1 + B) * C_tr * ε * galNormSq U`!
  have hbound_M : |⟪galSynthL2 hlo N K hN M_V, W_T⟫| ≤
      2 * C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
    rw [hsplit_inner (galSynthL2 hlo N K hN M_V)]
    have hMV_ae : (galSynthL2 hlo N K hN M_V : ℝ × ℝ → ℝ) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
        fun q => (|S.UB B q.2| * S.P.φ q.2 ^ 2) * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q := by
      have hall : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi), ∀ n : {n : ℕ // n ∈ highFinset N K},
          (((M_V n).1 : ℝ → ℝ) q.2 = (|S.UB B q.2| * S.P.φ q.2 ^ 2) * ((V_i n).1 : ℝ → ℝ) q.2) ∧
          (((M_V n).2 : ℝ → ℝ) q.2 = (|S.UB B q.2| * S.P.φ q.2 ^ 2) * ((V_i n).2 : ℝ → ℝ) q.2) := by
        refine ae_all_iff.2 fun n => ?_
        have h1 := QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
            (ν := volume.restrict (symE S.P.lo S.P.hi)))
          (mulUBPhi2CLM_coeFn hS B (V_i n).1)
        have h2 := QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))
            (ν := volume.restrict (symE S.P.lo S.P.hi)))
          (mulUBPhi2CLM_coeFn hS B (V_i n).2)
        filter_upwards [h1, h2] with q hq1 hq2
        exact ⟨hq1, hq2⟩
      filter_upwards [galSynthL2_coeFn hlo N K hN M_V, galSynthL2_coeFn hlo N K hN V_i, hall] with q h1 h2 h3
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by rw [(h3 n).1, (h3 n).2]; ring
    let cw : ℝ × ℝ → ℝ := fun q => (|S.UB B q.2| * S.P.φ q.2 ^ 2) * c q
    let cwx : ℝ × ℝ → ℝ := fun q => (|S.UB B q.2| * S.P.φ q.2 ^ 2) * cx q
    have hwf_cont : ContinuousOn (fun q : ℝ × ℝ => |S.UB B q.2| * S.P.φ q.2 ^ 2)
        (univ ×ˢ symE S.P.lo S.P.hi) :=
      (((stripUB_contDiff hS B).continuous.abs.mul (hS.strip.φ_smooth.continuous.pow 2)).comp
        continuous_snd).continuousOn
    have hcw_per : PerXRaw (N : ℝ) cw := fun q => by dsimp only [cw]; rw [hc_per q]
    have hcw_cont : ContinuousOn cw (univ ×ˢ symE S.P.lo S.P.hi) := hwf_cont.mul hc_cont
    have hcwx_cont : ContinuousOn cwx (univ ×ˢ symE S.P.lo S.P.hi) := hwf_cont.mul hcx_cont
    have hcw_d : ∀ x y, y ∈ symE S.P.lo S.P.hi → HasDerivAt (fun x' => cw (x', y)) (cwx (x, y)) x :=
      fun x y hy => (hcd x y hy).const_mul (|S.UB B y| * S.P.φ y ^ 2)
    have hibp_M := galSynthL2_ibp_x hlo hN hcw_per hcw_cont hcwx_cont hcw_d V_i V_i
    have hcw_bd : ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi,
        |cw q| ≤ C_M * (1 + B) * (C_tr * ε) ∧ |cwx q| ≤ C_M * (1 + B) * (C_tr * ε) := fun q hq =>
      ⟨by rw [abs_mul]; exact mul_le_mul (hw_bd q.2 hq.2) (hc_bd q hq).1 (abs_nonneg _) (by positivity),
       by rw [abs_mul]; exact mul_le_mul (hw_bd q.2 hq.2) (hc_bd q hq).2 (abs_nonneg _) (by positivity)⟩
    have hae_mem : ∀ᵐ q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi),
        q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    have hmul_int : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) →
        (∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi, |f q| ≤ Mf) →
        ∀ (X Y : Lp ℝ 2 (cylMeas (N : ℝ) S.P.lo S.P.hi)),
        Integrable (fun q => f q * (X : ℝ × ℝ → ℝ) q * (Y : ℝ × ℝ → ℝ) q) (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      intro f Mf hf_cont hMf X Y
      refine (((Lp.memLp X).integrable_mul (Lp.memLp Y)).norm.const_mul (max Mf 0)).mono' ?_ ?_
      · have hf_m : AEStronglyMeasurable f (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [hmeas_eq]
          exact (hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
            (measurableSet_Ioc.prod (measurableSet_symE hlo))
        exact (hf_m.mul (Lp.aestronglyMeasurable X)).mul (Lp.aestronglyMeasurable Y)
      · filter_upwards [hae_mem] with q hq
        rw [norm_mul, norm_mul, mul_assoc, ← norm_mul]
        have h1 : ‖f q‖ ≤ max Mf 0 := by
          rw [Real.norm_eq_abs]; exact (hMf q ⟨trivial, hq.2⟩).trans (le_max_left Mf 0)
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hint1 := hmul_int cwx (C_M * (1 + B) * (C_tr * ε)) hcwx_cont (fun q hq => (hcw_bd q hq).2)
      (galSynthL2 hlo N K hN V_i) (galSynthL2 hlo N K hN V_i)
    have hint2 := hmul_int cw (C_M * (1 + B) * (C_tr * ε)) hcw_cont (fun q hq => (hcw_bd q hq).1)
      (galSynthL2 hlo N K hN (galDxL2 N K V_i)) (galSynthL2 hlo N K hN V_i)
    have hprinc_M : (∫ q, (galSynthL2 hlo N K hN M_V : ℝ × ℝ → ℝ) q *
          (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
        -(1 / 2 : ℝ) * ∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
          ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      have hcongr : (∫ q, (galSynthL2 hlo N K hN M_V : ℝ × ℝ → ℝ) q *
            (c q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          ∫ q, (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q *
            (cw q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hMV_ae] with q hq; rw [hq]; dsimp only [cw]; ring
      rw [hcongr]
      have hsplit_r : (∫ q, (cwx q * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q +
            cw q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) *
            (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          (∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
          (∫ q, (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q *
            (cw q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) := by
        have h1 : (fun q => (cwx q * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q +
              cw q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q) *
              (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) =
            fun q => cwx q * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q +
              cw q * (galSynthL2 hlo N K hN (galDxL2 N K V_i) : ℝ × ℝ → ℝ) q *
                (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q := funext fun q => by ring
        rw [h1, integral_add hint1 hint2]
        congr 1
        · refine integral_congr_ae (Eventually.of_forall fun q => by ring)
        · refine integral_congr_ae (Eventually.of_forall fun q => by ring)
      rw [hsplit_r] at hibp_M
      linarith
    rw [hprinc_M]
    have hM1 : |-( -(1 / 2 : ℝ) * ∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
          ∂(cylMeas (N : ℝ) S.P.lo S.P.hi))| ≤
        C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
      rw [neg_mul, neg_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hnorm_int : |∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤
          ∫ q, |cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2| ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun q => cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2)
          (μ := cylMeas (N : ℝ) S.P.lo S.P.hi)
      have hsq_int : Integrable (fun q => ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2)
          (cylMeas (N : ℝ) S.P.lo S.P.hi) := (Lp.memLp _).integrable_sq
      have hcwx_int : Integrable (fun q => |cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2|)
          (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        (hint1.abs).congr (Eventually.of_forall fun q => by ring_nf)
      have hmono : (∫ q, |cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2|
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) ≤
          C_M * (1 + B) * (C_tr * ε) * ‖galSynthL2 hlo N K hN V_i‖ ^ 2 := by
        have hsq_eq : (∫ q, ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            ‖galSynthL2 hlo N K hN V_i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun q => by simp [sq])
        rw [← hsq_eq, ← integral_const_mul]
        refine integral_mono_ae hcwx_int (hsq_int.const_mul _) ?_
        filter_upwards [hae_mem] with q hq
        rw [abs_mul, abs_sq]
        exact mul_le_mul_of_nonneg_right (hcw_bd q ⟨trivial, hq.2⟩).2 (sq_nonneg _)
      have hle1 : |∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤
          C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
        calc _ ≤ C_M * (1 + B) * (C_tr * ε) * ‖galSynthL2 hlo N K hN V_i‖ ^ 2 := hnorm_int.trans hmono
          _ ≤ C_M * (1 + B) * (C_tr * ε) * galNormSq hlo hlt N K r U :=
              mul_le_mul_of_nonneg_left hV_sq (by positivity)
          _ = C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by ring
      have : 0 ≤ C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
        have := galNormSq_nonneg hlo hlt N K r U; positivity
      linarith
    have hM2 : |⟪galSynthL2 hlo N K hN M_V, W_comm⟫| ≤
        C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
      calc |⟪galSynthL2 hlo N K hN M_V, W_comm⟫|
          ≤ ‖galSynthL2 hlo N K hN M_V‖ * ‖W_comm‖ := abs_real_inner_le_norm _ _
        _ ≤ (C_M * (1 + B) * √(galNormSq hlo hlt N K r U)) *
            (C_tr * ε * √(galNormSq hlo hlt N K r U)) :=
            mul_le_mul (hMV_norm.trans (mul_le_mul_of_nonneg_left hV_le (by positivity))) hWcomm_bd
              (norm_nonneg _) (by positivity)
        _ = C_M * (1 + B) * C_tr * ε * (√(galNormSq hlo hlt N K r U) ^ 2) := by ring
        _ = C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by
            rw [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r U)]
    calc |-( -(1 / 2 : ℝ) * ∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
              ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) + ⟪galSynthL2 hlo N K hN M_V, W_comm⟫|
        ≤ |-( -(1 / 2 : ℝ) * ∫ q, cwx q * ((galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) ^ 2
              ∂(cylMeas (N : ℝ) S.P.lo S.P.hi))| + |⟪galSynthL2 hlo N K hN M_V, W_comm⟫| := abs_add_le _ _
      _ ≤ 2 * C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U := by linarith
  -- Bound 2: `|⟪galSynthL2 G_V, W_T⟫| ≤ 3 * A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq U`!
  have hbound_G : |⟪galSynthL2 hlo N K hN G_V, W_T⟫| ≤
      3 * A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
    rw [hsplit_inner (galSynthL2 hlo N K hN G_V)]
    have hibp_G := galSynthL2_ibp_x hlo hN hc_per hc_cont hcx_cont hcd G_V V_i
    rw [hibp_G, neg_neg]
    obtain ⟨hint_a, hbd_a⟩ := cyl_mul_inner_bound hlo cx (by positivity) hcx_cont (fun q hq => (hc_bd q hq).2)
      (galSynthL2 hlo N K hN G_V) (galSynthL2 hlo N K hN V_i)
    obtain ⟨hint_b, hbd_b⟩ := cyl_mul_inner_bound hlo c (by positivity) hc_cont (fun q hq => (hc_bd q hq).1)
      (galSynthL2 hlo N K hN (galDxL2 N K G_V)) (galSynthL2 hlo N K hN V_i)
    have hG1 : |∫ q, (cx q * (galSynthL2 hlo N K hN G_V : ℝ × ℝ → ℝ) q +
          c q * (galSynthL2 hlo N K hN (galDxL2 N K G_V) : ℝ × ℝ → ℝ) q) *
          (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤
        2 * A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
      have hrew : (fun q => (cx q * (galSynthL2 hlo N K hN G_V : ℝ × ℝ → ℝ) q +
            c q * (galSynthL2 hlo N K hN (galDxL2 N K G_V) : ℝ × ℝ → ℝ) q) *
            (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q) =
          fun q => cx q * (galSynthL2 hlo N K hN G_V : ℝ × ℝ → ℝ) q * (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q +
            c q * (galSynthL2 hlo N K hN (galDxL2 N K G_V) : ℝ × ℝ → ℝ) q *
              (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q := funext fun q => by ring
      rw [hrew, integral_add hint_a hint_b]
      have ha' : |∫ q, cx q * (galSynthL2 hlo N K hN G_V : ℝ × ℝ → ℝ) q *
            (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤
          A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
        calc _ ≤ C_tr * ε * ‖galSynthL2 hlo N K hN G_V‖ * ‖galSynthL2 hlo N K hN V_i‖ := hbd_a
          _ ≤ C_tr * ε * (A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖) * ‖galSynthL2 hlo N K hN V_i‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGV_norm (by positivity)) (norm_nonneg _)
          _ = A_p ^ 2 * (1 / lam) * C_tr * ε * ‖galSynthL2 hlo N K hN V_i‖ ^ 2 := by ring
          _ ≤ A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U :=
              mul_le_mul_of_nonneg_left hV_sq (by positivity)
      have hb' : |∫ q, c q * (galSynthL2 hlo N K hN (galDxL2 N K G_V) : ℝ × ℝ → ℝ) q *
            (galSynthL2 hlo N K hN V_i : ℝ × ℝ → ℝ) q ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤
          A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
        calc _ ≤ C_tr * ε * ‖galSynthL2 hlo N K hN (galDxL2 N K G_V)‖ * ‖galSynthL2 hlo N K hN V_i‖ := hbd_b
          _ ≤ C_tr * ε * (A_p ^ 2 * (1 / lam) * ‖galSynthL2 hlo N K hN V_i‖) * ‖galSynthL2 hlo N K hN V_i‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdGV_norm (by positivity)) (norm_nonneg _)
          _ = A_p ^ 2 * (1 / lam) * C_tr * ε * ‖galSynthL2 hlo N K hN V_i‖ ^ 2 := by ring
          _ ≤ A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U :=
              mul_le_mul_of_nonneg_left hV_sq (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    have hG2 : |⟪galSynthL2 hlo N K hN G_V, W_comm⟫| ≤
        A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
      calc |⟪galSynthL2 hlo N K hN G_V, W_comm⟫|
          ≤ ‖galSynthL2 hlo N K hN G_V‖ * ‖W_comm‖ := abs_real_inner_le_norm _ _
        _ ≤ (A_p ^ 2 * (1 / lam) * √(galNormSq hlo hlt N K r U)) *
            (C_tr * ε * √(galNormSq hlo hlt N K r U)) :=
            mul_le_mul (hGV_norm.trans (mul_le_mul_of_nonneg_left hV_le (by positivity))) hWcomm_bd
              (norm_nonneg _) (by positivity)
        _ = A_p ^ 2 * (1 / lam) * C_tr * ε * (√(galNormSq hlo hlt N K r U) ^ 2) := by ring
        _ = A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := by
            rw [Real.sq_sqrt (galNormSq_nonneg hlo hlt N K r U)]
    exact (abs_add_le _ _).trans (by linarith)
  -- Combine Bound 1 and Bound 2!
  have hgn := galNormSq_nonneg hlo hlt N K r U
  have h1lam : 0 < 1 / lam := div_pos zero_lt_one hlam
  calc |⟪galSynthL2 hlo N K hN M_V, W_T⟫ - ⟪galSynthL2 hlo N K hN G_V, W_T⟫|
      ≤ |⟪galSynthL2 hlo N K hN M_V, W_T⟫| + |⟪galSynthL2 hlo N K hN G_V, W_T⟫| := abs_sub _ _
    _ ≤ 2 * C_M * (1 + B) * C_tr * ε * galNormSq hlo hlt N K r U +
        3 * A_p ^ 2 * (1 / lam) * C_tr * ε * galNormSq hlo hlt N K r U := add_le_add hbound_M hbound_G
    _ ≤ C_B * (1 + B + 1 / lam) * ε * galNormSq hlo hlt N K r U := by
        have hCM_nn : 0 ≤ C_M := by positivity
        have hAp_nn : 0 ≤ A_p ^ 2 := sq_nonneg _
        have hcoeff : 2 * C_M * (1 + B) * C_tr + 3 * A_p ^ 2 * (1 / lam) * C_tr ≤
            C_B * (1 + B + 1 / lam) := by
          dsimp [C_B]
          nlinarith [mul_nonneg hCM_nn hCtr_pos.le, mul_nonneg hAp_nn hCtr_pos.le]
        have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hε hgn)
        linarith

end SQG.Cyl
