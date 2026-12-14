/-
Auxiliary bridge, projection, reflection, low-frequency continuity, and coupling-operator
estimates for Lemma 10.1 (`SQG.earlyall`) and its family extension (`earlyall_family`,
`sqg.tex` §10.1 & ll.2192, 2204).

Contents:
1. Parameter & coefficient bridge (`tuned_lamf_ge_five_sixths`, `coeffs_ok_high_hyp`,
   `apOK_low_freq` proving `n ∈ Ap → 2 * n ≤ 3 * N`).
2. Low/high orthogonal projections `projL`, `projH`: exact splitting, `LowFreq`/`HighFreq`
   identities, `HmLe` bounds, time measurability, reflection covariance (`reflFnRaw` with
   `projL`, `projH`, `dxRaw`, `flatL`, `ProjEq`, `ranP`, `liftZ`, `HmLe`), and `hmLe_avg`.
3. Reflection-symmetrized low-frequency solver `earlylow_sym` (wrapping `Passage.earlylow`)
   together with `hmContOn_of_mildSol_lowFreq` (`LowFreq + MildSol → HmContOn`).
4. Low–high coupling operators `coupL` & `coupH` (`G_L`, `G_H`) with zero-derivative-loss
   `WHmLe` contraction bounds at orders `m - 1` and `m`, linearity, `Src`, `LowFreq`/`HighFreq`,
   reflection covariance, and `UnifHmTendsto (m - 1)` under `EarlyPertTendsto`.

All proofs here have ZERO local `sorry`s (transitively depending on `sorryAx` solely via
`SQG.earlylow` in Section 3) and stay strictly upstream of `Sqg/Strip/Terminal.lean`.
-/
import Sqg.Strip.Cyl.EarlyAllHigh3
import Sqg.Strip.Cyl.Commutator
import Sqg.Strip.Passage

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical InnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG SQG.PassageAux

/-! ### Private Measure / Test-Function Helpers -/

private lemma gker_even (κ v : ℝ) : gker κ (-v) = gker κ v := by
  unfold gker; simp only [neg_sq]

private lemma isCylTest_dxy_continuous {N lo hi : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : IsCylTest N lo hi ψ) (i j : ℕ) : Continuous (dxyRaw i j ψ) :=
  (isCylTest_dxyRaw i j hψ).1.continuous

private lemma isCylTest_dxy_bounded {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsCylTest N lo hi ψ) (i j : ℕ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, ‖dxyRaw i j ψ q‖ ≤ M := by
  have hφ := isCylTest_dxyRaw i j hψ
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_symE hlo)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  refine ⟨max M 0, fun q => ?_⟩
  by_cases hq2 : q.2 ∈ symE lo hi
  · set P : ℝ := 2 * π * N
    have hP : 0 < P := by positivity
    let k : ℤ := ⌊q.1 / P⌋
    set x' : ℝ := q.1 - k * P
    have hx' : x' ∈ Icc (0 : ℝ) P := by
      have h1 := Int.floor_le (q.1 / P)
      have h2 := Int.lt_floor_add_one (q.1 / P)
      have h1' : (k : ℝ) * P ≤ q.1 := (le_div_iff₀ hP).1 h1
      have h2' : q.1 < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP).1 h2
      exact ⟨by linarith, by linarith⟩
    have hper_int : ∀ m : ℤ, dxyRaw i j ψ (x' + m * P, q.2) = dxyRaw i j ψ (x', q.2) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have h1 : x' + (((n : ℤ) + 1 : ℤ) : ℝ) * P = (x' + ((n : ℤ) : ℝ) * P) + P := by push_cast; ring
        rw [h1, hφ.2.1 (x' + ((n : ℤ) : ℝ) * P, q.2)]; exact ih
      | pred n ih =>
        have h1 : (x' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P) + P = x' + ((-(n : ℤ) : ℤ) : ℝ) * P := by push_cast; ring
        rw [← hφ.2.1 (x' + ((-(n : ℤ) - 1 : ℤ) : ℝ) * P, q.2), h1]; exact ih
    have hq_eq : q = (x' + k * P, q.2) := by ext <;> simp [x']
    rw [hq_eq, hper_int k]
    exact (hM (x', q.2) ⟨hx', hq2⟩).trans (le_max_left _ _)
  · obtain ⟨δ, hδ, hsupp⟩ := hφ.2.2
    have hout : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| := by
      have hnot : ¬ (lo ≤ |q.2| ∧ |q.2| ≤ hi) := hq2
      rw [not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have h0 : dxyRaw i j ψ q = 0 := hsupp q hout
    rw [h0, norm_zero]; exact le_max_right _ _

private lemma continuousOn_integrable_cylMeas {N lo hi : ℝ} (_hN : 0 < N) (hlo : 0 < lo)
    {f : ℝ × ℝ → ℝ} (hc : ContinuousOn f (univ ×ˢ symE lo hi)) :
    Integrable f (cylMeas N lo hi) := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hmeas_eq]
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
    isCompact_Icc.prod (isCompact_symE hlo)
  have hint : IntegrableOn f (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    (hc.mono (Set.prod_mono (subset_univ _) subset_rfl)).integrableOn_compact hK
  exact hint.mono_set (Set.prod_mono Ioc_subset_Icc_self subset_rfl)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
      rw [this]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_cos_mode_zero {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hc : (k : ℝ) / N ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
      HasDerivAt (fun t : ℝ => (N : ℝ) / k * sin ((k : ℝ) * t / N)) (cos ((k : ℝ) * x / N)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t / N) ((k : ℝ) / N) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).div_const (N : ℝ)
    convert (h1.sin).const_mul ((N : ℝ) / k) using 1
    field_simp [hNpos.ne', hkpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun x : ℝ => cos ((k : ℝ) * x / N)).intervalIntegrable _ _)]
  have harg : (k : ℝ) * (2 * π * N) / N = (k : ℕ) * (2 * π) := by field_simp [hNpos.ne']
  rw [harg, mul_zero, zero_div, sin_zero, show (k : ℕ) * (2 * π) = 0 + (k : ℕ) * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, sin_zero]; ring

private lemma integral_sin_mode_zero {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * π * N),
      HasDerivAt (fun t : ℝ => -((N : ℝ) / k) * cos ((k : ℝ) * t / N)) (sin ((k : ℝ) * x / N)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t / N) ((k : ℝ) / N) x := by
      simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).div_const (N : ℝ)
    convert (h1.cos).const_mul (-((N : ℝ) / k)) using 1
    field_simp [hNpos.ne', hkpos.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun x : ℝ => sin ((k : ℝ) * x / N)).intervalIntegrable _ _)]
  have harg : (k : ℝ) * (2 * π * N) / N = (k : ℕ) * (2 * π) := by field_simp [hNpos.ne']
  rw [harg, mul_zero, zero_div, cos_zero, show (k : ℕ) * (2 * π) = 0 + (k : ℕ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi, cos_zero]; ring

private lemma integral_cos_cos_eq {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N) = π * N := by
  have heq : (fun x : ℝ => cos ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N)) =
      fun x => (1 / 2 : ℝ) + (1 / 2 : ℝ) * cos (((2 * k : ℕ) : ℝ) * x / N) := funext fun x => by
    have h := Real.cos_two_mul ((k : ℝ) * x / N)
    have h2 : 2 * ((k : ℝ) * x / N) = ((2 * k : ℕ) : ℝ) * x / N := by push_cast; ring
    rw [h2] at h; nlinarith [sq (cos ((k : ℝ) * x / N))]
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos (((2 * k : ℕ) : ℝ) * x / N)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_mode_zero hN (by omega : 1 ≤ 2 * k)]
  simp [smul_eq_mul]; ring

private lemma integral_sin_sin_eq {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N) = π * N := by
  have heq : (fun x : ℝ => sin ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N)) =
      fun x => (1 / 2 : ℝ) - (1 / 2 : ℝ) * cos (((2 * k : ℕ) : ℝ) * x / N) := funext fun x => by
    have h := Real.cos_two_mul' ((k : ℝ) * x / N)
    have h2 : 2 * ((k : ℝ) * x / N) = ((2 * k : ℕ) : ℝ) * x / N := by push_cast; ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * x / N)
    nlinarith [sq (sin ((k : ℝ) * x / N)), sq (cos ((k : ℝ) * x / N))]
  rw [heq, intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos (((2 * k : ℕ) : ℝ) * x / N)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_mode_zero hN (by omega : 1 ≤ 2 * k)]
  simp [smul_eq_mul]; ring

private lemma integral_cos_cos_ne {N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hk : 1 ≤ k) (hne : n ≠ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N) = 0 := by
  let d : ℕ := if n ≤ k then k - n else n - k
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have heq : (fun x : ℝ => cos ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) =
      fun x => (1 / 2 : ℝ) * cos (((n + k : ℕ) : ℝ) * x / N) + (1 / 2 : ℝ) * cos ((d : ℝ) * x / N) := funext fun x => by
    have h1 := Real.cos_add ((n : ℝ) * x / N) ((k : ℝ) * x / N)
    have h2 := Real.cos_sub ((n : ℝ) * x / N) ((k : ℝ) * x / N)
    have hadd : (n : ℝ) * x / N + (k : ℝ) * x / N = ((n + k : ℕ) : ℝ) * x / N := by push_cast; ring
    have hsub : cos ((n : ℝ) * x / N - (k : ℝ) * x / N) = cos ((d : ℝ) * x / N) := by
      dsimp [d]; split_ifs with hle
      · rw [← Real.cos_neg]; congr 1
        have hcast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hle
        rw [hcast]; ring
      · congr 1
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]; ring
    rw [hadd] at h1; rw [hsub] at h2; linarith
  rw [heq, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos (((n + k : ℕ) : ℝ) * x / N)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos ((d : ℝ) * x / N)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mode_zero hN (by omega : 1 ≤ n + k), integral_cos_mode_zero hN hd1]
  ring

private lemma integral_sin_sin_ne {N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hk : 1 ≤ k) (hne : n ≠ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N) = 0 := by
  let d : ℕ := if n ≤ k then k - n else n - k
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have heq : (fun x : ℝ => sin ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N)) =
      fun x => (1 / 2 : ℝ) * cos ((d : ℝ) * x / N) - (1 / 2 : ℝ) * cos (((n + k : ℕ) : ℝ) * x / N) := funext fun x => by
    have h1 := Real.cos_add ((n : ℝ) * x / N) ((k : ℝ) * x / N)
    have h2 := Real.cos_sub ((n : ℝ) * x / N) ((k : ℝ) * x / N)
    have hadd : (n : ℝ) * x / N + (k : ℝ) * x / N = ((n + k : ℕ) : ℝ) * x / N := by push_cast; ring
    have hsub : cos ((n : ℝ) * x / N - (k : ℝ) * x / N) = cos ((d : ℝ) * x / N) := by
      dsimp [d]; split_ifs with hle
      · rw [← Real.cos_neg]; congr 1
        have hcast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hle
        rw [hcast]; ring
      · congr 1
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]; ring
    rw [hadd] at h1; rw [hsub] at h2; linarith
  rw [heq, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos ((d : ℝ) * x / N)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * cos (((n + k : ℕ) : ℝ) * x / N)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_mode_zero hN hd1, integral_cos_mode_zero hN (by omega : 1 ≤ n + k)]
  ring

private lemma integral_sin_cos_zero {N n k : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N) = 0 := by
  by_cases hnk : n = k
  · subst hnk
    have heq : (fun x : ℝ => sin ((n : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
        fun x => (1 / 2 : ℝ) * sin (((2 * n : ℕ) : ℝ) * x / N) := funext fun x => by
      have h := Real.sin_two_mul ((n : ℝ) * x / N)
      have h2 : 2 * ((n : ℝ) * x / N) = ((2 * n : ℕ) : ℝ) * x / N := by push_cast; ring
      rw [h2] at h; linarith
    rw [heq, intervalIntegral.integral_const_mul, integral_sin_mode_zero hN (by omega : 1 ≤ 2 * n), mul_zero]
  · let d : ℕ := if n ≤ k then k - n else n - k
    have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
    let sgn : ℝ := if n ≤ k then -1 else 1
    have heq : (fun x : ℝ => sin ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) =
        fun x => (1 / 2 : ℝ) * sin (((n + k : ℕ) : ℝ) * x / N) + (sgn / 2) * sin ((d : ℝ) * x / N) := funext fun x => by
      have h1 := Real.sin_add ((n : ℝ) * x / N) ((k : ℝ) * x / N)
      have h2 := Real.sin_sub ((n : ℝ) * x / N) ((k : ℝ) * x / N)
      have hadd : (n : ℝ) * x / N + (k : ℝ) * x / N = ((n + k : ℕ) : ℝ) * x / N := by push_cast; ring
      have hsub : sin ((n : ℝ) * x / N - (k : ℝ) * x / N) = sgn * sin ((d : ℝ) * x / N) := by
        dsimp [d, sgn]; split_ifs with hle
        · have hcast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hle
          rw [show (n : ℝ) * x / N - (k : ℝ) * x / N = -(((k - n : ℕ) : ℝ) * x / N) by rw [hcast]; ring,
            Real.sin_neg]; ring
        · have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [show (n : ℝ) * x / N - (k : ℝ) * x / N = ((n - k : ℕ) : ℝ) * x / N by rw [hcast]; ring, one_mul]
      rw [hadd] at h1; rw [hsub] at h2; linarith
    rw [heq, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => (1 / 2 : ℝ) * sin (((n + k : ℕ) : ℝ) * x / N)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => (sgn / 2) * sin ((d : ℝ) * x / N)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_mode_zero hN (by omega : 1 ≤ n + k), integral_sin_mode_zero hN hd1]
    ring

private lemma ennnorm_sq_sum_le {ι : Type*} (T : Finset ι) (u_fn : ι → ℝ≥0∞) :
    (∑ n ∈ T, u_fn n) ^ 2 ≤ (T.card : ℝ≥0∞) * ∑ n ∈ T, u_fn n ^ 2 := by
  by_cases htop : ∃ n ∈ T, u_fn n = ⊤
  · obtain ⟨n, hn, hnt⟩ := htop
    have hcard : (1 : ℝ≥0∞) ≤ T.card := by
      have : 0 < T.card := Finset.card_pos.2 ⟨n, hn⟩; exact_mod_cast this
    have hsum_top : ∑ k ∈ T, u_fn k ^ 2 = ⊤ :=
      eq_top_iff.2 (le_trans (by rw [hnt, ENNReal.top_pow (by decide : 2 ≠ 0)])
        (Finset.single_le_sum (fun _ _ => bot_le) hn))
    rw [hsum_top, ENNReal.mul_top (by intro h0; rw [h0] at hcard; exact absurd hcard (by simp))]
    exact le_top
  · push Not at htop
    have hcoe : ∀ n ∈ T, u_fn n = ((u_fn n).toNNReal : ℝ≥0∞) := fun n hn => (ENNReal.coe_toNNReal (htop n hn)).symm
    have hsum_coe : ∀ (f : ι → NNReal), (∑ n ∈ T, (f n : ℝ≥0∞)) = ((∑ n ∈ T, f n : NNReal) : ℝ≥0∞) := fun f => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have h1 : ∑ n ∈ T, u_fn n = ((∑ n ∈ T, (u_fn n).toNNReal : NNReal) : ℝ≥0∞) := by
      rw [← hsum_coe]; exact Finset.sum_congr rfl hcoe
    have h2 : ∑ n ∈ T, u_fn n ^ 2 = ((∑ n ∈ T, (u_fn n).toNNReal ^ 2 : NNReal) : ℝ≥0∞) := by
      rw [← hsum_coe]; exact Finset.sum_congr rfl fun n hn => by rw [ENNReal.coe_pow, ← hcoe n hn]
    rw [h1, h2, ← ENNReal.coe_pow, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := T) (f := fun n => ((u_fn n).toNNReal : ℝ))

private lemma hmLeRaw_congr_ae {N lo hi : ℝ} {r : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hae : f =ᵐ[cylMeas N lo hi] g) (hg : HmLeRaw N lo hi r g A) :
    HmLeRaw N lo hi r f A := by
  refine ⟨hg.1.congr hae.symm, ?_⟩
  have hsq : hmSqRaw N lo hi r r f = hmSqRaw N lo hi r r g := by
    unfold hmSqRaw; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; unfold weakL2Raw; refine iSup_congr fun ψ => ?_
    congr 2; exact integral_congr_ae (hae.mono fun q hq => by dsimp only; rw [hq])
  rw [hsq]; exact hg.2

private lemma hmLeRaw_finset_sum_le {N lo hi : ℝ} (hNpos : 0 < N) (hlo : 0 < lo) (r : ℕ)
    (T : Finset ℕ) (g : ℕ → ℝ × ℝ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hg : ∀ n ∈ T, HmLeRaw N lo hi r (g n) B) :
    HmLeRaw N lo hi r (fun q => ∑ n ∈ T, g n q) ((T.card : ℝ) * B) := by
  have hint_sum : Integrable (fun q => ∑ n ∈ T, g n q) (cylMeas N lo hi) := by
    have haux : ∀ (U : Finset ℕ), (∀ n ∈ U, n ∈ T) →
        Integrable (fun q => ∑ n ∈ U, g n q) (cylMeas N lo hi) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hU
        simp_rw [Finset.sum_insert ha]
        exact (hg a (hU a (Finset.mem_insert_self a s))).1.add
          (ih fun n hn => hU n (Finset.mem_insert_of_mem hn))
    exact haux T fun _ h => h
  refine ⟨hint_sum, ?_⟩
  have hwl_sum : ∀ i j : ℕ, weakL2Raw N lo hi i j (fun q => ∑ n ∈ T, g n q) ≤
      ∑ n ∈ T, weakL2Raw N lo hi i j (g n) := by
    intro i j; refine iSup_le fun ψ => ?_
    obtain ⟨M_ψ, hM_ψ⟩ := isCylTest_dxy_bounded hNpos hlo ψ.2.1 i j
    have hdxy_m := (isCylTest_dxy_continuous ψ.2.1 i j).aestronglyMeasurable (μ := cylMeas N lo hi)
    have hmul_int : ∀ n ∈ T, Integrable (fun q => g n q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) := fun n hn =>
      ((hg n hn).1.norm.const_mul M_ψ).mono' ((hg n hn).1.aestronglyMeasurable.mul hdxy_m)
        (Eventually.of_forall fun q => by rw [norm_mul, mul_comm M_ψ]; exact mul_le_mul_of_nonneg_left (hM_ψ q) (norm_nonneg _))
    have hrew : (fun q => (∑ n ∈ T, g n q) * dxyRaw i j ψ.1 q) =
        fun q => ∑ n ∈ T, (g n q * dxyRaw i j ψ.1 q) :=
      funext fun q => Finset.sum_mul _ _ _
    have hsum_int : ∀ (U : Finset ℕ), (∀ n ∈ U, n ∈ T) →
        (∫ q, ∑ n ∈ U, g n q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)) =
          ∑ n ∈ U, ∫ q, g n q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi) := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hU
        have hint_rest : Integrable (fun q => ∑ n ∈ s, g n q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) := by
          have : ∀ (V : Finset ℕ), (∀ n ∈ V, n ∈ T) →
              Integrable (fun q => ∑ n ∈ V, g n q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) := by
            intro V; induction V using Finset.induction_on with
            | empty => intro _; simp
            | insert b t hb iht =>
              intro hV; simp_rw [Finset.sum_insert hb]
              exact (hmul_int b (hV b (Finset.mem_insert_self b t))).add
                (iht fun n hn => hV n (Finset.mem_insert_of_mem hn))
          exact this s fun n hn => hU n (Finset.mem_insert_of_mem hn)
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hmul_int a (hU a (Finset.mem_insert_self a s))) hint_rest,
          ih fun n hn => hU n (Finset.mem_insert_of_mem hn)]
    rw [hrew, hsum_int T fun _ h => h]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact Finset.sum_le_sum fun n _ => le_iSup (fun φ : {φ // IsCylTest N lo hi φ ∧
        ∫ q, φ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
      ENNReal.ofReal |∫ q, g n q * dxyRaw i j φ.1 q ∂(cylMeas N lo hi)|) ψ
  unfold hmSqRaw
  calc ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
          weakL2Raw N lo hi i j (fun q => ∑ n ∈ T, g n q) ^ 2
      ≤ ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
          (T.card : ℝ≥0∞) * ∑ n ∈ T, weakL2Raw N lo hi i j (g n) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (by gcongr; exact hwl_sum i j : weakL2Raw N lo hi i j (fun q => ∑ n ∈ T, g n q) ^ 2 ≤
            (∑ n ∈ T, weakL2Raw N lo hi i j (g n)) ^ 2).trans (ennnorm_sq_sum_le T _)
    _ = (T.card : ℝ≥0∞) * ∑ n ∈ T, hmSqRaw N lo hi r r (g n) := by
        simp only [← Finset.mul_sum]; congr 1
        calc ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
                ∑ n ∈ T, weakL2Raw N lo hi i j (g n) ^ 2
            = ∑ i ∈ Finset.range (r + 1), ∑ n ∈ T,
                ∑ j ∈ Finset.range (min r (r - i) + 1), weakL2Raw N lo hi i j (g n) ^ 2 :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ n ∈ T, ∑ i ∈ Finset.range (r + 1),
                ∑ j ∈ Finset.range (min r (r - i) + 1), weakL2Raw N lo hi i j (g n) ^ 2 := Finset.sum_comm
          _ = ∑ n ∈ T, hmSqRaw N lo hi r r (g n) := rfl
    _ ≤ (T.card : ℝ≥0∞) * ∑ _n ∈ T, ENNReal.ofReal (B ^ 2) := by
        gcongr with n hn; exact (hg n hn).2
    _ = ENNReal.ofReal (((T.card : ℝ) * B) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma measurable_real_sign : Measurable (fun y : ℝ => Real.sign y) := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

private lemma gkerConvH1D_continuousOn {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (r : ℕ)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y, y ∉ Ioo (-hi) (-lo) ∪ Ioo lo hi → p y = 0)
    {I : Set ℝ} {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ I) (hκ_pos : ∀ σ ∈ I, 0 < κ σ) :
    ContinuousOn (fun σ => if h : 0 < κ σ then gkerConvH1D hlo hlt r h p hp else 0) I := by
  obtain ⟨C_sub, hCsub_nn, hCsub_bd⟩ := gkerConvH1D_sub_opNorm_le hlo hlt r p hp hp_zero
  intro σ₀ hσ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hκ0 := hκ_pos σ₀ hσ₀
  have hphi_cont : ContinuousWithinAt (fun σ => |(κ σ)⁻¹ - (κ σ₀)⁻¹| + |log (κ σ / κ σ₀)|) I σ₀ :=
    (((hκ_cont σ₀ hσ₀).inv₀ hκ0.ne').sub continuousWithinAt_const).abs.add
      ((((hκ_cont σ₀ hσ₀).div_const (κ σ₀)).log (by positivity)).abs)
  have hphi_0 : |(κ σ₀)⁻¹ - (κ σ₀)⁻¹| + |log (κ σ₀ / κ σ₀)| = 0 := by
    rw [sub_self, abs_zero, div_self hκ0.ne', log_one, abs_zero, add_zero]
  set C_k : ℝ := C_sub + 1
  have hCk_pos : 0 < C_k := by positivity
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousWithinAt_iff.1 hphi_cont (ε / C_k) (div_pos hε hCk_pos)
  refine ⟨δ, hδ, fun σ hσ hdist => ?_⟩
  have hκ1 := hκ_pos σ hσ
  simp only [dist_eq_norm, hκ1, hκ0, ↓reduceDIte]
  have hphi_lt : |(κ σ)⁻¹ - (κ σ₀)⁻¹| + |log (κ σ / κ σ₀)| < ε / C_k := by
    have := hδ_bd hσ hdist
    rw [Real.dist_eq, hphi_0, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have hop_le : ‖gkerConvH1D hlo hlt r hκ1 p hp - gkerConvH1D hlo hlt r hκ0 p hp‖ ≤
      C_sub * (|(κ σ)⁻¹ - (κ σ₀)⁻¹| + |log (κ σ / κ σ₀)|) := by
    rcases le_total (κ σ₀) (κ σ) with hle | hle
    · refine (hCsub_bd hκ0 hκ1 hle).trans (mul_le_mul_of_nonneg_left ?_ hCsub_nn)
      refine add_le_add ?_ (le_abs_self _)
      rw [show (κ σ₀)⁻¹ - (κ σ)⁻¹ = -((κ σ)⁻¹ - (κ σ₀)⁻¹) by ring]
      exact neg_le_abs _
    · rw [norm_sub_rev]
      refine (hCsub_bd hκ1 hκ0 hle).trans (mul_le_mul_of_nonneg_left ?_ hCsub_nn)
      refine add_le_add (le_abs_self _) ?_
      rw [show κ σ₀ / κ σ = (κ σ / κ σ₀)⁻¹ by rw [inv_div], Real.log_inv]
      exact neg_le_abs _
  exact hop_le.trans_lt (calc C_sub * _ ≤ C_k * (|(κ σ)⁻¹ - (κ σ₀)⁻¹| + |log (κ σ / κ σ₀)|) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_k]; linarith) (by positivity)
    _ < C_k * (ε / C_k) := mul_lt_mul_of_pos_left hphi_lt hCk_pos
    _ = ε := mul_div_cancel₀ ε hCk_pos.ne')

/-! ### Section 1: Parameter, `Tuned`, `Coeffs.OK`, and `ApOK` Bridges -/

/-- `GoodShear` implies `S.U` is odd. -/
lemma goodShear_U_odd {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (y : ℝ) :
    S.U (-y) = -S.U y := by
  rw [hS.hU]
  unfold stripU
  have hp_odd : ∀ t, S.P.p (-t) = -S.P.p t := fun t => by
    unfold Profile.p; rw [Real.sign_neg, hS.strip.φ_even]; ring
  have h1 : (∫ t : ℝ, log |(-y) - t| * S.P.p t) = -∫ t : ℝ, log |y - t| * S.P.p t := by
    rw [← integral_neg_eq_self (fun t : ℝ => log |(-y) - t| * S.P.p t) volume, ← integral_neg]
    congr 1; funext t
    rw [show (-y) - (-t) = -(y - t) by ring, abs_neg, hp_odd t]; ring
  rw [h1]; ring

/-- For `L` sufficiently large, `Tuned S L lamf q Pv` forces `(5 / 6) * S.lamC ≤ lamf`,
i.e., `(5 / 4) * S.lamC ≤ (3 / 2) * lamf`. -/
theorem tuned_lamf_ge_five_sixths {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ),
      L₁ ≤ L → Tuned S L lamf q Pv →
      (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set K : Set ℝ := Icc (S.lamC / 2) ((5 / 6 : ℝ) * S.lamC)
  have hK_ne : K.Nonempty := ⟨S.lamC / 2, left_mem_Icc.2 (by linarith)⟩
  have hK_sub : K ⊆ Ioo 0 S.lamC := fun κ hκ => ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hcont : ContinuousOn (fun κ => S.zOf κ 0) K := (zOf_continuousOn hS).mono hK_sub
  obtain ⟨κ₀, hκ₀K, hmin⟩ := isCompact_Icc.exists_isMinOn hK_ne hcont
  have hz_pos : 0 < S.zOf κ₀ 0 := by
    have hΔ : S.Delta κ₀ 0 < 0 :=
      (blocks_crossing hS 0 le_rfl).2.2.2.2.1 κ₀ (hK_sub hκ₀K).1 (hK_sub hκ₀K).2
    have hex : ∃ z q Pv, S.IsCritical κ₀ 0 z q Pv :=
      (critical_iff hS κ₀ 0 (hK_sub hκ₀K).1 le_rfl).2 hΔ
    exact (S.isCritical_choice κ₀ 0 hex).z_pos
  set L₁ : ℝ := max 1 ((S.zOf κ₀ 0)⁻¹ + 1)
  refine ⟨L₁, le_max_left _ _, fun L lamf q Pv hL hT => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL_inv_lt : (L ^ 12)⁻¹ < S.zOf κ₀ 0 := by
    have hL_gt : (S.zOf κ₀ 0)⁻¹ < L := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hL)
    have hL12 : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL12_gt : (S.zOf κ₀ 0)⁻¹ < L ^ 12 := lt_of_lt_of_le hL_gt hL12
    have hL12_pos : 0 < L ^ 12 := by positivity
    rw [inv_lt_comm₀ hL12_pos hz_pos]; exact hL12_gt
  have hz_eq : S.zOf lamf 0 = (L ^ 12)⁻¹ :=
    zOf_eq hS lamf 0 (by linarith [hT.near]) le_rfl hT.crit
  by_contra hlt
  push Not at hlt
  have hmem : lamf ∈ K := ⟨hT.near, by linarith⟩
  have hle : S.zOf κ₀ 0 ≤ S.zOf lamf 0 := hmin hmem
  linarith

/-- Every frequency `n ∈ Ap` for `ApOK S lv lamf N Ap` satisfies `2 * n ≤ 3 * N` once
`(5 / 4) * S.lamC ≤ (3 / 2) * lamf` and `0 < lv.h lamf`. -/
lemma apOK_low_freq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {N : ℕ} {Ap : Finset ℕ} (hN : 1 ≤ N) (hLpos : 0 < lv.L)
    (hlamf_lo : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf)
    (hAp : ApOK S lv lamf N Ap) :
    ∀ n ∈ Ap, 2 * n ≤ 3 * N := by
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (by positivity)
  intro n hn
  obtain ⟨hn1, hsig⟩ := hAp n hn
  have hsig_pos : 0 < S.sigma (lamf * (n : ℝ) / N) 0 := lt_of_lt_of_le hh_pos hsig
  have hκ_pos : 0 < lamf * (n : ℝ) / N := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); positivity
  have hκ_lt : lamf * (n : ℝ) / N < S.lamC := by
    by_contra hge
    push Not at hge
    have hΔ : 0 ≤ S.Delta (lamf * (n : ℝ) / N) 0 := by
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq]; exact le_of_eq (blocks_crossing hS 0 le_rfl).2.1.symm
      · exact ((blocks_crossing hS 0 le_rfl).2.2.2.2.2 _ hgt).le
    have hno : ¬ ∃ z q Pv, S.IsCritical (lamf * (n : ℝ) / N) 0 z q Pv := by
      rw [critical_iff hS _ 0 hκ_pos le_rfl]; linarith
    have hz0 : S.zOf (lamf * (n : ℝ) / N) 0 = 0 := by
      unfold Shear.zOf; simp [hno]
    have hs0 : S.sigma (lamf * (n : ℝ) / N) 0 = 0 := by
      unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have h2n : (2 : ℝ) * (n : ℝ) < 3 * (N : ℝ) := by
    have h1 : lamf * (n : ℝ) < S.lamC * (N : ℝ) := (div_lt_iff₀ hNpos).1 hκ_lt
    have h2 : (5 / 6 : ℝ) * S.lamC ≤ lamf := by linarith
    have h3 : (5 / 6 : ℝ) * S.lamC * (n : ℝ) ≤ lamf * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
    nlinarith
  have : (2 * n : ℕ) < 3 * N := by exact_mod_cast h2n
  omega

/-- For `L` sufficiently large, `L ^ C ≤ ε * exp (log L ^ 2)` (so `Q = exp ((log L)^2)` dominates
every polynomial in `L`). -/
lemma rpow_le_mul_Q {L C_pow ε : ℝ} (hε : 0 < ε) (hL : exp (|C_pow| + |log ε| + 1) ≤ L) :
    L ^ C_pow ≤ ε * exp (log L ^ 2) := by
  have h1 : 1 ≤ L := le_trans (one_le_exp (by positivity)) hL
  have hLpos : 0 < L := by linarith
  have ht : |C_pow| + |log ε| + 1 ≤ log L := by
    calc |C_pow| + |log ε| + 1 = log (exp (|C_pow| + |log ε| + 1)) := (log_exp _).symm
      _ ≤ log L := log_le_log (exp_pos _) hL
  set t := log L
  have ht0 : 0 ≤ t := by linarith [abs_nonneg C_pow, abs_nonneg (log ε)]
  have hkey : t * C_pow ≤ log ε + t ^ 2 := by
    have hCle := le_abs_self C_pow
    have hεle := neg_abs_le (log ε)
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht), mul_nonneg ht0 (sub_nonneg.2 hCle),
      mul_nonneg (by linarith [abs_nonneg C_pow, abs_nonneg (log ε)] : (0 : ℝ) ≤ t - 1)
        (abs_nonneg (log ε))]
  calc L ^ C_pow = exp (t * C_pow) := rpow_def_of_pos hLpos C_pow
    _ ≤ exp (log ε + t ^ 2) := exp_le_exp.mpr hkey
    _ = ε * exp (t ^ 2) := by rw [exp_add, exp_log hε]

/-- Full coefficient/level bridge: for `L₀ ≤ lv.L`, `LevelOK lv`, `Tuned`, and `cf.OK`, all
hypotheses of `earlyHighSol` (`C_lam_pow = 3000`, `C_B_pow = 1500`) hold on `Icc cf.s0 (lv.se lamf)`! -/
theorem coeffs_ok_high_hyp {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ Q_min : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (hQmin : 2 ≤ Q_min) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
      Q_min ≤ lv.Q ∧ 2 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 0 < lv.h lamf ∧
      cf.s0 < lv.se lamf ∧ lv.se lamf < 0 ∧ lv.se lamf - cf.s0 ≤ lv.Q ^ 2 ∧
      ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧
      ContinuousOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
      AntitoneOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧
      AntitoneOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf),
        0 < cf.lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ cf.B s ∧ cf.B s ≤ lv.Q ^ (1500 : ℝ)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s ∧ lv.omega lamf α₀ s ≤ 1) ∧
      MonotoneOn (lv.omega lamf α₀) (Icc cf.s0 (lv.se lamf)) := by
  obtain ⟨L₁, hL1_ge, hlamf_56⟩ := tuned_lamf_ge_five_sixths hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set Cr_pos : ℝ := max Cr 1
  have hCr_pos : 0 < Cr_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Choose `L₀` so `Q_min ≤ Q`, `Cr_pos * l^11 ≤ Q`, `S(lamf) < cr * Q * l^11`, `L ≤ Q`!
  set L_a : ℝ := exp (|log Q_min| + 2)
  set L_b : ℝ := exp (|(9 : ℝ)| + |log (Cr_pos⁻¹)| + 2)
  set L_c : ℝ := exp (|(16 : ℝ)| + |log (cr * (S.lamC / 2) / 2)| + 2)
  set L₀ : ℝ := max (max 2 L₁) (max (max L_a L_b) (max L_c (exp 2)))
  refine ⟨L₀, (le_max_left 2 L₁).trans (le_max_left _ _), fun lv lamf q Pv cf hL hlv hT hcf => ?_⟩
  have hL2 : 2 ≤ lv.L := ((le_max_left 2 L₁).trans (le_max_left _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hL_L1 : L₁ ≤ lv.L := ((le_max_right 2 L₁).trans (le_max_left _ _)).trans hL
  have hlamf_ge := hlamf_56 lv.L lamf q Pv hL_L1 hT
  have hlamf_pos : 0 < lamf := by linarith
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (by positivity)
  have hlogL_ge2 : 2 ≤ log lv.L := by
    have h := ((le_max_right L_c (exp 2)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
    calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
      _ ≤ log lv.L := log_le_log (exp_pos 2) h
  have hQ_ge_L : lv.L ≤ lv.Q := by
    rw [hlv.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by nlinarith)
  have hQ_ge_min : Q_min ≤ lv.Q := by
    have h1 := ((le_max_left L_a L_b).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
    have h2 : |log Q_min| + 2 ≤ log lv.L := by
      calc |log Q_min| + 2 = log L_a := (log_exp _).symm
        _ ≤ log lv.L := log_le_log (exp_pos _) h1
    have hQmin_pos : 0 < Q_min := by linarith
    rw [hlv.Q_eq]
    calc Q_min = exp (log Q_min) := (exp_log hQmin_pos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by
          have hle := le_abs_self (log Q_min)
          nlinarith [abs_nonneg (log Q_min)])
  have hQ2 : 2 ≤ lv.Q := hQmin.trans hQ_ge_min
  have hQpos : 0 < lv.Q := by linarith
  have hl_pos : 0 < lv.l := by rw [hlv.l_eq]; exact rpow_pos_of_pos hLpos _
  have hl_ge1 : 1 ≤ lv.l := by rw [hlv.l_eq]; exact one_le_rpow hL1 (by norm_num)
  -- `lv.l ^ 11 = lv.L ^ (44/5) ≤ lv.L ^ 9`
  have hl11_le : lv.l ^ 11 ≤ lv.L ^ (9 : ℝ) := by
    rw [hlv.l_eq, ← rpow_natCast (lv.L ^ (4 / 5 : ℝ)) 11, ← rpow_mul hLpos.le]
    exact rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hCr_l11_le_Q : Cr_pos * lv.l ^ 11 ≤ lv.Q := by
    have h1 : exp (|(9 : ℝ)| + |log (Cr_pos⁻¹)| + 1) ≤ lv.L := by
      have h := ((le_max_right L_a L_b).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
      exact (exp_le_exp.2 (by linarith)).trans h
    have h2 := rpow_le_mul_Q (inv_pos.2 hCr_pos) h1
    rw [← hlv.Q_eq] at h2
    calc Cr_pos * lv.l ^ 11 ≤ Cr_pos * lv.L ^ (9 : ℝ) := mul_le_mul_of_nonneg_left hl11_le hCr_pos.le
      _ ≤ Cr_pos * (Cr_pos⁻¹ * lv.Q) := mul_le_mul_of_nonneg_left h2 hCr_pos.le
      _ = lv.Q := by field_simp [hCr_pos.ne']
  -- Bound `lv.S lamf = (log Q)^2 / h(lamf) = (log L)^4 * L^12 / lamf < cr * Q * l^11`
  have hS_pos : 0 < lv.S lamf := by
    unfold Level.S
    have hlogQ : 0 < log lv.Q := by rw [hlv.Q_eq, log_exp]; positivity
    exact div_pos (sq_pos_of_pos hlogQ) hh_pos
  have hse_neg : lv.se lamf < 0 := by unfold Level.se; linarith
  have hS_lt : lv.S lamf < cr * lv.Q * lv.l ^ 11 := by
    have hlogL_le : log lv.L ≤ lv.L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hlogQ_eq : log lv.Q = log lv.L ^ 2 := by rw [hlv.Q_eq, log_exp]
    have hS_le : lv.S lamf ≤ lv.L ^ (16 : ℝ) / (S.lamC / 2) := by
      unfold Level.S Level.h
      rw [hlogQ_eq, div_div_eq_mul_div]
      have hnum : (log lv.L ^ 2) ^ 2 * lv.L ^ 12 ≤ lv.L ^ (16 : ℝ) := by
        have h4 : (log lv.L ^ 2) ^ 2 ≤ lv.L ^ 4 := by
          have : (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
          rw [this]; exact pow_le_pow_left₀ (by linarith) hlogL_le 4
        have h16 : lv.L ^ 4 * lv.L ^ 12 = lv.L ^ (16 : ℝ) := by
          rw [← pow_add, ← rpow_natCast]; norm_num
        rw [← h16]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
      exact div_le_div₀ (by positivity) hnum (by positivity) hT.near
    have h1 : exp (|(16 : ℝ)| + |log (cr * (S.lamC / 2) / 2)| + 1) ≤ lv.L := by
      have h := ((le_max_left L_c (exp 2)).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
      exact (exp_le_exp.2 (by linarith)).trans h
    have h2 := rpow_le_mul_Q (show 0 < cr * (S.lamC / 2) / 2 by positivity) h1
    rw [← hlv.Q_eq] at h2
    have h3 : lv.S lamf ≤ (cr / 2) * lv.Q := by
      calc lv.S lamf ≤ lv.L ^ (16 : ℝ) / (S.lamC / 2) := hS_le
        _ ≤ (cr * (S.lamC / 2) / 2 * lv.Q) / (S.lamC / 2) := div_le_div_of_nonneg_right h2 (by positivity)
        _ = (cr / 2) * lv.Q := by field_simp [hlc.ne']
    have h4 : (cr / 2) * lv.Q < cr * lv.Q := by nlinarith
    have h5 : cr * lv.Q ≤ cr * lv.Q * lv.l ^ 11 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl_ge1)
    linarith
  have hs0_lt_se : cf.s0 < lv.se lamf := by
    unfold Level.se; linarith [hcf.s0_lower, hS_lt]
  have hlen_le : lv.se lamf - cf.s0 ≤ lv.Q ^ 2 := by
    have h1 : -cf.s0 ≤ Cr_pos * lv.Q * lv.l ^ 11 :=
      hcf.s0_upper.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left Cr 1) hQpos.le) (by positivity))
    calc lv.se lamf - cf.s0 ≤ -cf.s0 := by linarith
      _ ≤ Cr_pos * lv.Q * lv.l ^ 11 := h1
      _ = lv.Q * (Cr_pos * lv.l ^ 11) := by ring
      _ ≤ lv.Q * lv.Q := mul_le_mul_of_nonneg_left hCr_l11_le_Q hQpos.le
      _ = lv.Q ^ 2 := by ring
  have hI_sub : Icc cf.s0 (lv.se lamf) ⊆ Icc cf.s0 0 := fun s hs => ⟨hs.1, hs.2.trans hse_neg.le⟩
  -- Prove `cf.lam` is strictly positive and antitone on `Icc cf.s0 0` via integrating factor!
  have hlam_cont0 : ContinuousOn cf.lam (Icc cf.s0 0) := fun s hs =>
    (hcf.lam_deriv s hs).continuousWithinAt
  have heta_nn : ∀ s ∈ Icc cf.s0 0, 0 ≤ cf.eta s := fun s hs =>
    le_trans (div_nonneg (mul_nonneg hcr.le (Real.sqrt_nonneg _)) (by positivity)) (hcf.eta_bd s hs).1
  have hlam_pos0 : ∀ s ∈ Icc cf.s0 0, 0 < cf.lam s := by
    -- Integrating factor `g(s) = cf.lam s * exp (∫_{cf.s0}^s cf.eta)` has derivative `0` on `Ioo cf.s0 0`!
    let E : ℝ → ℝ := fun s => ∫ u in cf.s0..s, cf.eta u
    have hE_int : ∀ s ∈ Icc cf.s0 0, IntervalIntegrable cf.eta volume cf.s0 s := fun s hs =>
      (hcf.eta_cont.mono (by rw [uIcc_of_le hs.1]; exact fun t ht => ⟨ht.1, ht.2.trans hs.2⟩)).intervalIntegrable
    have hE_cont : ContinuousOn E (Icc cf.s0 0) := fun s hs => by
      obtain ⟨sM, _, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨cf.s0, left_mem_Icc.2 (hs0_lt_se.trans hse_neg).le⟩
        hcf.eta_cont.abs
      set M : ℝ := |cf.eta sM| + 1
      have hM_pos : 0 < M := by positivity
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM_pos, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hdiff : E t - E s = ∫ u in s..t, cf.eta u := by
        dsimp [E]
        have h1' := intervalIntegral.integral_add_adjacent_intervals (hE_int s hs)
          ((hcf.eta_cont.mono (fun u hu => by
            rw [Set.mem_uIcc] at hu
            rcases hu with ⟨a, b⟩ | ⟨a, b⟩
            · exact ⟨hs.1.trans a, b.trans ht.2⟩
            · exact ⟨ht.1.trans a, b.trans hs.2⟩)).intervalIntegrable)
        linarith
      rw [hdiff]
      have hbd : |∫ u in s..t, cf.eta u| ≤ M * |t - s| := by
        have hbd' := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := s) (b := t)
          fun u hu => by
            have huI : u ∈ Icc cf.s0 0 := by
              have hu' := Set.uIoc_subset_uIcc hu; rw [Set.mem_uIcc] at hu'
              rcases hu' with ⟨a, b⟩ | ⟨a, b⟩
              · exact ⟨hs.1.trans a, b.trans ht.2⟩
              · exact ⟨ht.1.trans a, b.trans hs.2⟩
            rw [Real.norm_eq_abs]; exact (hM huI).trans (by dsimp [M]; linarith)
        rw [Real.norm_eq_abs] at hbd'
        exact hbd'
      exact hbd.trans_lt (by
        calc M * |t - s| < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
          _ = ε := mul_div_cancel₀ ε hM_pos.ne')
    have hE_deriv : ∀ s ∈ Ioo cf.s0 0, HasDerivAt E (cf.eta s) s := fun s hs =>
      intervalIntegral.integral_hasDerivAt_right (hE_int s (Ioo_subset_Icc_self hs))
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hcf.eta_cont.mono Ioo_subset_Icc_self) s hs)
        (hcf.eta_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    let g : ℝ → ℝ := fun s => cf.lam s * exp (E s)
    have hg_cont : ContinuousOn g (Icc cf.s0 0) := hlam_cont0.mul (Real.continuous_exp.comp_continuousOn hE_cont)
    have hg_deriv : ∀ s ∈ interior (Icc cf.s0 0), HasDerivAt g 0 s := fun s hs => by
      rw [interior_Icc] at hs
      have hlam_d : HasDerivAt cf.lam (-(cf.eta s * cf.lam s)) s :=
        (hcf.lam_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have h1 := hlam_d.mul (hE_deriv s hs).exp
      convert h1 using 1; ring
    have hg_mono : MonotoneOn g (Icc cf.s0 0) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg_cont
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hg_deriv s hs).deriv])
    have hg_anti : AntitoneOn g (Icc cf.s0 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg_cont
        (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hg_deriv s hs).deriv])
    have hg_const : ∀ s ∈ Icc cf.s0 0, g s = g cf.s0 := fun s hs =>
      le_antisymm (hg_anti (left_mem_Icc.2 (hs0_lt_se.trans hse_neg).le) hs hs.1)
        (hg_mono (left_mem_Icc.2 (hs0_lt_se.trans hse_neg).le) hs hs.1)
    intro s hs
    have hgs := hg_const s hs
    have hg0 : g cf.s0 = lv.Q ^ (3000 : ℝ) := by
      dsimp only [g, E]; rw [intervalIntegral.integral_same, exp_zero, mul_one, hcf.lam_s0]; norm_cast
    have hexp_pos : 0 < exp (E s) := exp_pos _
    have hmul_pos : 0 < cf.lam s * exp (E s) := by
      change 0 < g s; rw [hgs, hg0]; positivity
    exact pos_of_mul_pos_left hmul_pos hexp_pos.le
  have hlam_anti0 : AntitoneOn cf.lam (Icc cf.s0 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hlam_cont0
      (fun s hs => by
        rw [interior_Icc] at hs
        exact ((hcf.lam_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hds : HasDerivAt cf.lam (-(cf.eta s * cf.lam s)) s :=
          (hcf.lam_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        rw [hds.deriv]
        have h1 := heta_nn s (Ioo_subset_Icc_self hs)
        have h2 := (hlam_pos0 s (Ioo_subset_Icc_self hs)).le
        nlinarith)
  have hB_anti0 : AntitoneOn cf.B (Icc cf.s0 0) := fun s₁ hs₁ s₂ hs₂ hle => by
    have hdec := (hcf.B_decr s₁ s₂ hs₁.1 hle hs₂.2).1
    have hint_nn : 0 ≤ ∫ u in s₁..s₂, cf.eta u * cf.B u :=
      intervalIntegral.integral_nonneg hle fun u hu =>
        mul_nonneg (heta_nn u ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩)
          (le_trans (div_nonneg (mul_nonneg hcr.le (Real.sqrt_nonneg _)) hQpos.le)
            (hcf.B_bd u ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩).1)
    nlinarith
  refine ⟨hQ_ge_min, hQ2, hQ_ge_L, hh_pos, hs0_lt_se, hse_neg, hlen_le,
    hlam_cont0.mono hI_sub, hcf.B_cont.mono hI_sub,
    hlam_anti0.mono hI_sub, hB_anti0.mono hI_sub, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs0 : s ∈ Icc cf.s0 0 := hI_sub hs
    have hge_lamf : lamf ≤ cf.lam s := by
      rw [← hcf.lam_0]; exact hlam_anti0 hs0 (right_mem_Icc.2 (hs0_lt_se.trans hse_neg).le) hs0.2
    have hle_Q : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := by
      have h1 := hlam_anti0 (left_mem_Icc.2 (hs0_lt_se.trans hse_neg).le) hs0 hs0.1
      rw [hcf.lam_s0] at h1; exact_mod_cast h1
    exact ⟨hlam_pos0 s hs0, by linarith, hle_Q⟩
  · intro s hs
    have hs0 : s ∈ Icc cf.s0 0 := hI_sub hs
    have hB0 : 0 ≤ cf.B s :=
      le_trans (div_nonneg (mul_nonneg hcr.le (Real.sqrt_nonneg _)) hQpos.le) (hcf.B_bd s hs0).1
    have hlam_le : cf.lam s ≤ lv.Q ^ (3000 : ℝ) := by
      have h1 := hlam_anti0 (left_mem_Icc.2 (hs0_lt_se.trans hse_neg).le) hs0 hs0.1
      rw [hcf.lam_s0] at h1; exact_mod_cast h1
    have hsqrt_le : √(cf.lam s) ≤ lv.Q ^ (1500 : ℝ) := by
      calc √(cf.lam s) ≤ √(lv.Q ^ (3000 : ℝ)) := Real.sqrt_le_sqrt hlam_le
        _ = (lv.Q ^ (3000 : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = lv.Q ^ (1500 : ℝ) := by rw [← rpow_mul hQpos.le]; norm_num
    have hCr_le_Q : Cr ≤ lv.Q :=
      (le_max_left Cr 1).trans ((le_mul_of_one_le_right hCr_pos.le (one_le_pow₀ hl_ge1)).trans hCr_l11_le_Q)
    have hB_le : cf.B s ≤ lv.Q ^ (1500 : ℝ) := by
      calc cf.B s ≤ Cr * √(cf.lam s) / lv.Q := (hcf.B_bd s hs0).2
        _ ≤ lv.Q * lv.Q ^ (1500 : ℝ) / lv.Q :=
            div_le_div_of_nonneg_right
              (mul_le_mul hCr_le_Q hsqrt_le (Real.sqrt_nonneg _) hQpos.le) hQpos.le
        _ = lv.Q ^ (1500 : ℝ) := by field_simp [hQpos.ne']
    exact ⟨hB0, hB_le⟩
  · intro s hs
    have h := lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hh_pos.le hs.2
    exact ⟨(exp_pos _).le.trans h.1, h.2⟩
  · exact (lv.omega_mono lamf α₀ hh_pos.le).monotoneOn _

/-! ### Section 2: `projL`/`projH` Algebra, Measurability, Reflection Covariance, & `hmLeRaw_avg` -/

/-- Low horizontal frequency mask `{n | 2 * n ≤ 3 * N}` (`|k| ≤ 3/2`). -/
def lowSet (N : ℕ) : Set ℕ := {n : ℕ | 2 * n ≤ 3 * N}

/-- High horizontal frequency mask `{n | 3 * N < 2 * n}` (`|k| > 3/2`). -/
def highSet (N : ℕ) : Set ℕ := {n : ℕ | 3 * N < 2 * n}

lemma highSet_eq_compl (N : ℕ) : highSet N = (lowSet N)ᶜ := by
  ext n; simp [lowSet, highSet]

lemma lowSet_bound (N : ℕ) (hN : 1 ≤ N) : ∀ n ∈ lowSet N, (n : ℝ) / N ≤ 3 / 2 := fun n hn => by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [div_le_iff₀ hNpos]
  have : (2 : ℝ) * n ≤ 3 * N := by exact_mod_cast hn
  linarith

/-- Orthogonal low-frequency projection `P_l` (`|k| ≤ 3/2`). -/
def projL (N : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := cylProj N (lowSet N) f

/-- Orthogonal high-frequency projection `P_H` (`|k| > 3/2`). -/
def projH (N : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := cylProj N (highSet N) f

/-- Exact finite-sum representation of `projL N f`. -/
lemma projL_eq_finset_sum {N : ℕ} (_hN : 1 ≤ N) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    projL N f q = ∑ n ∈ Finset.range (3 * N / 2 + 1),
      if n = 0 then cylMode0 N f q.2
      else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
           cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N) := by
  unfold projL cylProj
  rw [tsum_eq_sum (s := Finset.range (3 * N / 2 + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hmem : n ∈ lowSet N := by
      have := Finset.mem_range.1 hn; show 2 * n ≤ 3 * N; omega
    simp [hmem]
  · intro n hn
    have hnot : n ∉ lowSet N := by
      intro hmem; apply hn; exact Finset.mem_range.2 (by show n < 3 * N / 2 + 1; change 2 * n ≤ 3 * N at hmem; omega)
    simp [hnot]

/-- Exact `HmLeRaw` averaging with **constant 1** (using `(a + b)^2 / 4 ≤ (a^2 + b^2) / 2`)! -/
lemma hmLeRaw_avg {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) {m : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (_hA : 0 ≤ A) (hf : HmLeRaw N lo hi m f A) (hg : HmLeRaw N lo hi m g A) :
    HmLeRaw N lo hi m (fun p => (1 / 2 : ℝ) * (f p + g p)) A := by
  refine ⟨(hf.1.add hg.1).const_mul (1 / 2), ?_⟩
  have hterm : ∀ i j : ℕ, weakL2Raw N lo hi i j (fun p => (1 / 2 : ℝ) * (f p + g p)) ^ 2 ≤
      ENNReal.ofReal (1 / 2 : ℝ) * (weakL2Raw N lo hi i j f ^ 2 + weakL2Raw N lo hi i j g ^ 2) := by
    intro i j
    have h1 : weakL2Raw N lo hi i j (fun p => (1 / 2 : ℝ) * (f p + g p)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * (weakL2Raw N lo hi i j f + weakL2Raw N lo hi i j g) := by
      refine iSup_le fun ψ => ?_
      have hsplit : (∫ q, ((1 / 2 : ℝ) * (f q + g q)) * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)) =
          (1 / 2 : ℝ) * ((∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)) +
            ∫ q, g q * dxyRaw i j ψ.1 q ∂(cylMeas N lo hi)) := by
        obtain ⟨M, hM⟩ := isCylTest_dxy_bounded hN hlo ψ.2.1 i j
        have hdxy_m : AEStronglyMeasurable (dxyRaw i j ψ.1) (cylMeas N lo hi) :=
          (isCylTest_dxy_continuous ψ.2.1 i j).aestronglyMeasurable
        have hfψ : Integrable (fun q => f q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) :=
          (hf.1.norm.const_mul M).mono' (hf.1.aestronglyMeasurable.mul hdxy_m)
            (Eventually.of_forall fun q => by
              rw [norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM q) (norm_nonneg _))
        have hgψ : Integrable (fun q => g q * dxyRaw i j ψ.1 q) (cylMeas N lo hi) :=
          (hg.1.norm.const_mul M).mono' (hg.1.aestronglyMeasurable.mul hdxy_m)
            (Eventually.of_forall fun q => by
              rw [norm_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM q) (norm_nonneg _))
        have heq : (fun q => ((1 / 2 : ℝ) * (f q + g q)) * dxyRaw i j ψ.1 q) =
            fun q => (1 / 2 : ℝ) * (f q * dxyRaw i j ψ.1 q + g q * dxyRaw i j ψ.1 q) :=
          funext fun q => by ring
        rw [heq, integral_const_mul, integral_add hfψ hgψ]
      rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.ofReal_mul (by norm_num)]
      gcongr
      refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (le_iSup (fun φ : {φ // IsCylTest N lo hi φ ∧ ∫ q, φ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
          ENNReal.ofReal |∫ q, f q * dxyRaw i j φ.1 q ∂(cylMeas N lo hi)|) ψ)
        (le_iSup (fun φ : {φ // IsCylTest N lo hi φ ∧ ∫ q, φ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
          ENNReal.ofReal |∫ q, g q * dxyRaw i j φ.1 q ∂(cylMeas N lo hi)|) ψ)
    have hsq := pow_le_pow_left h1 2
    refine hsq.trans ?_
    rw [mul_pow]
    have h2 : ∀ a b : ℝ≥0∞, ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * (a + b) ^ 2 ≤
        ENNReal.ofReal (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := fun a b => by
      cases a using ENNReal.recTopCoe with
      | top => simp [ENNReal.top_pow]
      | coe a =>
        cases b using ENNReal.recTopCoe with
        | top => simp [ENNReal.top_pow]
        | coe b =>
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add a.coe_nonneg b.coe_nonneg,
            ← ENNReal.ofReal_pow (add_nonneg a.coe_nonneg b.coe_nonneg),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_pow a.coe_nonneg, ← ENNReal.ofReal_pow b.coe_nonneg,
            ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))])
    exact h2 _ _
  unfold hmSqRaw
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        weakL2Raw N lo hi i j (fun p => (1 / 2 : ℝ) * (f p + g p)) ^ 2
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
          ENNReal.ofReal (1 / 2 : ℝ) * (weakL2Raw N lo hi i j f ^ 2 + weakL2Raw N lo hi i j g ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ENNReal.ofReal (1 / 2 : ℝ) * (hmSqRaw N lo hi m m f + hmSqRaw N lo hi m m g) := by
        unfold hmSqRaw
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (A ^ 2) + ENNReal.ofReal (A ^ 2)) := by
        gcongr; exact hf.2; exact hg.2
    _ = ENNReal.ofReal (A ^ 2) := by
        rw [← ENNReal.ofReal_add (sq_nonneg A) (sq_nonneg A), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

/-- Core `projL` / `projH` regularity, splitting, and `HmLeRaw` bounds (`m ≥ 2`). -/
theorem projLH_basic {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hc : ContinuousOn f (univ ×ˢ symE lo hi))
    (hhm : HmLeRaw (N : ℝ) lo hi m f A) :
    PerXRaw (N : ℝ) (projL N f) ∧ ContinuousOn (projL N f) (univ ×ˢ symE lo hi) ∧
    HmLeRaw (N : ℝ) lo hi m (projL N f) (((m + 1 : ℕ) : ℝ) * A) ∧
    PerXRaw (N : ℝ) (projH N f) ∧ ContinuousOn (projH N f) (univ ×ˢ symE lo hi) ∧
    HmLeRaw (N : ℝ) lo hi m (projH N f) (((m + 1 : ℕ) : ℝ) * A) ∧
    (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, projL N f q + projH N f q = f q) := by
  have hL := cylProj_properties hlo hlt hN hm (lowSet N) hA hper hc hhm
  have hH := cylProj_properties hlo hlt hN hm (highSet N) hA hper hc hhm
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hhmL : HmLeRaw (N : ℝ) lo hi m (projL N f) (((m + 1 : ℕ) : ℝ) * A) :=
    hmLeRaw_of_forall_weakL2Raw hA
      (continuousOn_integrable_cylMeas hNpos hlo hL.2.1)
      (fun i j hij => hL.2.2.2.1 i j hij)
  have hhmH : HmLeRaw (N : ℝ) lo hi m (projH N f) (((m + 1 : ℕ) : ℝ) * A) :=
    hmLeRaw_of_forall_weakL2Raw hA
      (continuousOn_integrable_cylMeas hNpos hlo hH.2.1)
      (fun i j hij => hH.2.2.2.1 i j hij)
  exact ⟨hL.1, hL.2.1, hhmL, hH.1, hH.2.1, hhmH, fun q hq => by
    unfold projL projH; rw [highSet_eq_compl]; exact hL.2.2.1 q hq⟩

/-- Pointwise Fourier-mode orthogonality for `projL` and `projH`:
`projL N f` is `LowFreq` and `projH N f` is `HighFreq`, and each is a projection on `H^2`! -/
theorem projLH_freq_and_idem {P : Profile} (hP : P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hc : ContinuousOn f (univ ×ˢ P.E))
    (hhm : HmLeRaw (N : ℝ) P.lo P.hi m f A) :
    LowFreq N P (projL N f) ∧ HighFreq N P (projH N f) ∧
    (LowFreq N P f → ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, projL N f q = f q ∧ projH N f q = 0) ∧
    (HighFreq N P f → ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, projL N f q = 0 ∧ projH N f q = f q) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπN : (0 : ℝ) < π * N := by positivity
  -- Orthogonality of trig modes on `[0, 2πN]`
  have hmode_projL : ∀ y ∈ P.E,
      (∫ x in (0 : ℝ)..(2 * π * N), projL N f (x, y)) = (2 * π * N) * cylMode0 N f y ∧
      (∀ k : ℕ, 1 ≤ k →
        fcos N k (projL N f) y = (if 2 * k ≤ 3 * N then fcos N k f y else 0) ∧
        fsin N k (projL N f) y = (if 2 * k ≤ 3 * N then fsin N k f y else 0)) := by
    intro y hy
    have hsum : ∀ x, projL N f (x, y) = ∑ n ∈ Finset.range (3 * N / 2 + 1),
        if n = 0 then cylMode0 N f y
        else cylModeC N f n y * cos ((n : ℝ) * x / N) +
             cylModeS N f n y * sin ((n : ℝ) * x / N) := fun x => projL_eq_finset_sum hN f (x, y)
    have h0 : (∫ x in (0 : ℝ)..(2 * π * N), projL N f (x, y)) = (2 * π * N) * cylMode0 N f y := by
      simp_rw [hsum]
      rw [intervalIntegral_finset_sum _ (fun n _ => by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ↓reduceIte]
          exact (by fun_prop : Continuous fun x : ℝ => cylModeC N f n y * cos ((n : ℝ) * x / N) +
            cylModeS N f n y * sin ((n : ℝ) * x / N)).intervalIntegrable _ _)]
      rw [Finset.sum_eq_single 0]
      · simp [intervalIntegral.integral_const, smul_eq_mul]
      · intro n _ hn0
        simp only [hn0, ↓reduceIte]
        have hi1 : IntervalIntegrable (fun x => cylModeC N f n y * cos ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun x => cylModeS N f n y * sin ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          integral_cos_mode_zero hN (Nat.pos_of_ne_zero hn0),
          integral_sin_mode_zero hN (Nat.pos_of_ne_zero hn0)]
        ring
      · intro h0; exfalso; exact h0 (Finset.mem_range.2 (by omega))
    refine ⟨h0, fun k hk => ⟨?_, ?_⟩⟩
    · unfold fcos
      simp_rw [hsum, Finset.sum_mul]
      rw [intervalIntegral_finset_sum _ (fun n _ => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · simp only [hn, ↓reduceIte]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
      by_cases hkle : 2 * k ≤ 3 * N
      · rw [ite_eq_left hkle, Finset.sum_eq_single k]
        · have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte]
          have hrew : (fun x => (cylModeC N f k y * cos ((k : ℝ) * x / N) +
              cylModeS N f k y * sin ((k : ℝ) * x / N)) * cos ((k : ℝ) * x / N)) =
              fun x => cylModeC N f k y * (cos ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
                cylModeS N f k y * (sin ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N)) := funext fun x => by ring
          rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_cos_eq hN hk, integral_sin_cos_zero hN hk hk]
          unfold cylModeC; field_simp [hπN.ne']; ring
        · intro n _ hnk
          by_cases hn0 : n = 0
          · simp only [hn0, ↓reduceIte, intervalIntegral.integral_const_mul,
              integral_cos_mode_zero hN hk, mul_zero]
          · simp only [hn0, ↓reduceIte]
            have hrew : (fun x => (cylModeC N f n y * cos ((n : ℝ) * x / N) +
                cylModeS N f n y * sin ((n : ℝ) * x / N)) * cos ((k : ℝ) * x / N)) =
                fun x => cylModeC N f n y * (cos ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
                  cylModeS N f n y * (sin ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) := funext fun x => by ring
            rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
                ((by fun_prop : Continuous _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              integral_cos_cos_ne hN (Nat.pos_of_ne_zero hn0) hk hnk,
              integral_sin_cos_zero hN (Nat.pos_of_ne_zero hn0) hk]; ring
        · intro hnot; exfalso; exact hnot (Finset.mem_range.2 (by omega))
      · rw [ite_eq_right hkle, Finset.sum_eq_zero, mul_zero]
        intro n hn
        have hnk : n ≠ k := by have := Finset.mem_range.1 hn; omega
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, intervalIntegral.integral_const_mul,
            integral_cos_mode_zero hN hk, mul_zero]
        · simp only [hn0, ↓reduceIte]
          have hrew : (fun x => (cylModeC N f n y * cos ((n : ℝ) * x / N) +
              cylModeS N f n y * sin ((n : ℝ) * x / N)) * cos ((k : ℝ) * x / N)) =
              fun x => cylModeC N f n y * (cos ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
                cylModeS N f n y * (sin ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) := funext fun x => by ring
          rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_cos_cos_ne hN (Nat.pos_of_ne_zero hn0) hk hnk,
            integral_sin_cos_zero hN (Nat.pos_of_ne_zero hn0) hk]; ring
    · unfold fsin
      simp_rw [hsum, Finset.sum_mul]
      rw [intervalIntegral_finset_sum _ (fun n _ => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · simp only [hn, ↓reduceIte]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
      by_cases hkle : 2 * k ≤ 3 * N
      · rw [ite_eq_left hkle, Finset.sum_eq_single k]
        · have hk0 : k ≠ 0 := by omega
          simp only [hk0, ↓reduceIte]
          have hrew : (fun x => (cylModeC N f k y * cos ((k : ℝ) * x / N) +
              cylModeS N f k y * sin ((k : ℝ) * x / N)) * sin ((k : ℝ) * x / N)) =
              fun x => cylModeC N f k y * (sin ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
                cylModeS N f k y * (sin ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := funext fun x => by ring
          rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_sin_cos_zero hN hk hk, integral_sin_sin_eq hN hk]
          unfold cylModeS; field_simp [hπN.ne']; ring
        · intro n _ hnk
          by_cases hn0 : n = 0
          · simp only [hn0, ↓reduceIte, intervalIntegral.integral_const_mul,
              integral_sin_mode_zero hN hk, mul_zero]
          · simp only [hn0, ↓reduceIte]
            have hrew : (fun x => (cylModeC N f n y * cos ((n : ℝ) * x / N) +
                cylModeS N f n y * sin ((n : ℝ) * x / N)) * sin ((k : ℝ) * x / N)) =
                fun x => cylModeC N f n y * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
                  cylModeS N f n y * (sin ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := funext fun x => by ring
            rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
                ((by fun_prop : Continuous _).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              integral_sin_cos_zero hN hk (Nat.pos_of_ne_zero hn0),
              integral_sin_sin_ne hN (Nat.pos_of_ne_zero hn0) hk hnk]; ring
        · intro hnot; exfalso; exact hnot (Finset.mem_range.2 (by omega))
      · rw [ite_eq_right hkle, Finset.sum_eq_zero, mul_zero]
        intro n hn
        have hnk : n ≠ k := by have := Finset.mem_range.1 hn; omega
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, intervalIntegral.integral_const_mul,
            integral_sin_mode_zero hN hk, mul_zero]
        · simp only [hn0, ↓reduceIte]
          have hrew : (fun x => (cylModeC N f n y * cos ((n : ℝ) * x / N) +
              cylModeS N f n y * sin ((n : ℝ) * x / N)) * sin ((k : ℝ) * x / N)) =
              fun x => cylModeC N f n y * (sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
                cylModeS N f n y * (sin ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := funext fun x => by ring
          rw [hrew, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_sin_cos_zero hN hk (Nat.pos_of_ne_zero hn0),
            integral_sin_sin_ne hN (Nat.pos_of_ne_zero hn0) hk hnk]; ring
  have hbasic := projLH_basic hlo hlt hN hm hA hper hc hhm
  have hsplit := hbasic.2.2.2.2.2.2
  have hLowL : LowFreq N P (projL N f) := fun n hn y hy => by
    have h := (hmode_projL y hy).2 n (by omega)
    have hnot : ¬ 2 * n ≤ 3 * N := by omega
    simp [hnot] at h; exact h
  have hHighH : HighFreq N P (projH N f) := fun y hy => by
    have hH_eq : ∀ x, projH N f (x, y) = f (x, y) - projL N f (x, y) := fun x =>
      eq_sub_of_add_eq' (hsplit (x, y) ⟨mem_univ _, hy⟩)
    have hci_f : Continuous (fun x => f (x, y)) :=
      continuousOn_univ.1 (hc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨mem_univ _, hy⟩)
    have hci_L : Continuous (fun x => projL N f (x, y)) :=
      continuousOn_univ.1 (hbasic.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ => ⟨mem_univ _, hy⟩)
    refine ⟨?_, fun n hn1 hnle => ⟨?_, ?_⟩⟩
    · simp_rw [hH_eq]
      rw [intervalIntegral.integral_sub (hci_f.intervalIntegrable _ _) (hci_L.intervalIntegrable _ _),
        (hmode_projL y hy).1]
      unfold cylMode0; field_simp [hπN.ne']; ring
    · unfold fcos; simp_rw [hH_eq, sub_mul]
      rw [intervalIntegral.integral_sub
          ((show Continuous fun x : ℝ => f (x, y) * cos ((n : ℝ) * x / N) from hci_f.mul (by fun_prop)).intervalIntegrable _ _)
          ((show Continuous fun x : ℝ => projL N f (x, y) * cos ((n : ℝ) * x / N) from hci_L.mul (by fun_prop)).intervalIntegrable _ _),
        mul_sub]
      have h := ((hmode_projL y hy).2 n hn1).1
      simp [hnle] at h
      change fcos N n f y - fcos N n (projL N f) y = 0; linarith
    · unfold fsin; simp_rw [hH_eq, sub_mul]
      rw [intervalIntegral.integral_sub
          ((show Continuous fun x : ℝ => f (x, y) * sin ((n : ℝ) * x / N) from hci_f.mul (by fun_prop)).intervalIntegrable _ _)
          ((show Continuous fun x : ℝ => projL N f (x, y) * sin ((n : ℝ) * x / N) from hci_L.mul (by fun_prop)).intervalIntegrable _ _),
        mul_sub]
      have h := ((hmode_projL y hy).2 n hn1).2
      simp [hnle] at h
      change fsin N n f y - fsin N n (projL N f) y = 0; linarith
  refine ⟨hLowL, hHighH, fun hLf q hq => ?_, fun hHf q hq => ?_⟩
  · have hH0 : projH N f q = 0 := by
      unfold projH cylProj
      have h0 : (fun n : ℕ => if n ∈ highSet N then
          if n = 0 then cylMode0 N f q.2
          else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
               cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)
        else 0) = fun _ => 0 := by
        funext n
        by_cases hn : n ∈ highSet N
        · have hn_gt : 3 * N < 2 * n := hn
          have hn0 : n ≠ 0 := by omega
          simp only [hn, hn0, ↓reduceIte]
          have h := hLf n hn_gt q.2 hq.2
          have hc0 : cylModeC N f n q.2 = 0 := h.1
          have hs0 : cylModeS N f n q.2 = 0 := h.2
          rw [hc0, hs0]; ring
        · simp [hn]
      rw [h0, tsum_zero]
    exact ⟨by linarith [hsplit q hq], hH0⟩
  · have hL0 : projL N f q = 0 := by
      rw [projL_eq_finset_sum hN]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnle : 2 * n ≤ 3 * N := by have := Finset.mem_range.1 hn; omega
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte]
        unfold cylMode0; rw [(hHf q.2 hq.2).1, mul_zero]
      · simp only [hn0, ↓reduceIte]
        have h := (hHf q.2 hq.2).2 n (Nat.pos_of_ne_zero hn0) hnle
        have hc0 : cylModeC N f n q.2 = 0 := h.1
        have hs0 : cylModeS N f n q.2 = 0 := h.2
        rw [hc0, hs0]; ring
    exact ⟨hL0, by linarith [hsplit q hq]⟩

/-- Linearity of `projL` and `projH` on continuous functions (pointwise on `univ ×ˢ P.E`). -/
lemma projLH_linear {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ} (hAf : 0 ≤ Af) (hAg : 0 ≤ Ag)
    (hpf : PerXRaw (N : ℝ) f) (hcf : ContinuousOn f (univ ×ˢ P.E)) (hhf : HmLeRaw (N : ℝ) P.lo P.hi m f Af)
    (hpg : PerXRaw (N : ℝ) g) (hcg : ContinuousOn g (univ ×ˢ P.E)) (hhg : HmLeRaw (N : ℝ) P.lo P.hi m g Ag)
    (t : ℝ) (q : ℝ × ℝ) (hq : q ∈ (univ : Set ℝ) ×ˢ P.E) :
    projL N (fun a => f a + t * g a) q = projL N f q + t * projL N g q ∧
    projH N (fun a => f a + t * g a) q = projH N f q + t * projH N g q := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hci_f : Continuous (fun x => f (x, q.2)) :=
    continuousOn_univ.1 (hcf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hq.2⟩)
  have hci_g : Continuous (fun x => g (x, q.2)) :=
    continuousOn_univ.1 (hcg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hq.2⟩)
  have hL : projL N (fun a => f a + t * g a) q = projL N f q + t * projL N g q := by
    rw [projL_eq_finset_sum hN, projL_eq_finset_sum hN, projL_eq_finset_sum hN,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]
      unfold cylMode0
      rw [intervalIntegral.integral_add (hci_f.intervalIntegrable _ _) ((hci_g.const_mul t).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]; ring
    · simp only [hn0, ↓reduceIte]
      have hC : cylModeC N (fun a => f a + t * g a) n q.2 = cylModeC N f n q.2 + t * cylModeC N g n q.2 := by
        unfold cylModeC
        have heq : (fun x => (f (x, q.2) + t * g (x, q.2)) * cos ((n : ℝ) * x / N)) =
            fun x => f (x, q.2) * cos ((n : ℝ) * x / N) + t * (g (x, q.2) * cos ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => f (x, q.2) * cos ((n : ℝ) * x / N) from hci_f.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => t * (g (x, q.2) * cos ((n : ℝ) * x / N)) from continuous_const.mul (hci_g.mul (by fun_prop))).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]; ring
      have hS : cylModeS N (fun a => f a + t * g a) n q.2 = cylModeS N f n q.2 + t * cylModeS N g n q.2 := by
        unfold cylModeS
        have heq : (fun x => (f (x, q.2) + t * g (x, q.2)) * sin ((n : ℝ) * x / N)) =
            fun x => f (x, q.2) * sin ((n : ℝ) * x / N) + t * (g (x, q.2) * sin ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => f (x, q.2) * sin ((n : ℝ) * x / N) from hci_f.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => t * (g (x, q.2) * sin ((n : ℝ) * x / N)) from continuous_const.mul (hci_g.mul (by fun_prop))).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]; ring
      rw [hC, hS]; ring
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hcomb_hm := hmLeRaw_add hlo hAf (by positivity : 0 ≤ |t| * Ag)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hhf.1)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (hmLeRaw_smul t hAg hhg).1)
    hhf (hmLeRaw_smul t hAg hhg)
  have hcomb_per : PerXRaw (N : ℝ) (fun a => f a + t * g a) := fun a => by
    change f (a.1 + 2 * π * N, a.2) + t * g (a.1 + 2 * π * N, a.2) = _; rw [hpf a, hpg a]
  have hcomb_c : ContinuousOn (fun a => f a + t * g a) (univ ×ˢ P.E) :=
    hcf.add (continuousOn_const.mul hcg)
  have hs1 := (projLH_basic hlo hlt hN hm hAf hpf hcf hhf).2.2.2.2.2.2 q hq
  have hs2 := (projLH_basic hlo hlt hN hm hAg hpg hcg hhg).2.2.2.2.2.2 q hq
  have hs3 := (projLH_basic hlo hlt hN hm (by positivity) hcomb_per hcomb_c hcomb_hm).2.2.2.2.2.2 q hq
  change projL N (fun a => f a + t * g a) q + projH N (fun a => f a + t * g a) q = f q + t * g q at hs3
  rw [hL] at hs3
  have hs2' := congrArg (t * ·) hs2
  exact ⟨hL, by linarith⟩

/-- Time-measurability of `projL` and `projH` on any measurable set `I`. -/
lemma aestronglyMeasurable_projLH {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {I : Set ℝ} (hI : MeasurableSet I) {F : ℝ → ℝ × ℝ → ℝ}
    (hF_ok : ∀ s ∈ I, ∃ A ≥ 0, PerXRaw (N : ℝ) (F s) ∧ ContinuousOn (F s) (univ ×ˢ P.E) ∧ HmLeRaw (N : ℝ) P.lo P.hi m (F s) A)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict I))
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => projL N (F s) q) (volume.restrict I) ∧
    AEStronglyMeasurable (fun s => projH N (F s) q) (volume.restrict I) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hL : AEStronglyMeasurable (fun s => projL N (F s) q) (volume.restrict I) := by
    have hfun : (fun s => projL N (F s) q) = fun s => ∑ n ∈ Finset.range (3 * N / 2 + 1),
        if n = 0 then cylMode0 N (F s) q.2
        else cylModeC N (F s) n q.2 * cos ((n : ℝ) * q.1 / N) +
             cylModeS N (F s) n q.2 * sin ((n : ℝ) * q.1 / N) :=
      funext fun s => projL_eq_finset_sum hN (F s) q
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range (3 * N / 2 + 1)) fun n _ => ?_
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte]
      unfold cylMode0
      refine (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N) hI
        (fun s hs => by
          obtain ⟨_, _, _, hc, _⟩ := hF_ok s hs
          exact hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hq⟩)
        (fun x _ => hF_meas (x, q.2) hq)).const_mul _
    · simp only [hn0, ↓reduceIte]
      have hC : AEStronglyMeasurable (fun s => cylModeC N (F s) n q.2) (volume.restrict I) := by
        unfold cylModeC
        refine (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N) hI
          (fun s hs => by
            obtain ⟨_, _, _, hc, _⟩ := hF_ok s hs
            exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hq⟩).mul
              (by fun_prop : Continuous fun x : ℝ => cos ((n : ℝ) * x / N)).continuousOn)
          (fun x _ => (hF_meas (x, q.2) hq).mul aestronglyMeasurable_const)).const_mul _
      have hS : AEStronglyMeasurable (fun s => cylModeS N (F s) n q.2) (volume.restrict I) := by
        unfold cylModeS
        refine (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N) hI
          (fun s hs => by
            obtain ⟨_, _, _, hc, _⟩ := hF_ok s hs
            exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hq⟩).mul
              (by fun_prop : Continuous fun x : ℝ => sin ((n : ℝ) * x / N)).continuousOn)
          (fun x _ => (hF_meas (x, q.2) hq).mul aestronglyMeasurable_const)).const_mul _
      exact (hC.mul aestronglyMeasurable_const).add (hS.mul aestronglyMeasurable_const)
  have hH : AEStronglyMeasurable (fun s => projH N (F s) q) (volume.restrict I) := by
    refine ((hF_meas q hq).sub hL).congr ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    obtain ⟨A, hA, hp, hc, hhm⟩ := hF_ok s hs
    have hsp := (projLH_basic hP.lo_pos hP.lo_lt_hi hN hm hA hp hc hhm).2.2.2.2.2.2 q ⟨mem_univ _, hq⟩
    change F s q - projL N (F s) q = projH N (F s) q
    linarith
  exact ⟨hL, hH⟩

/-- Reflection `reflFnRaw` is an exact isometry on `HmLeRaw`, preserves `PerXRaw` and `ContinuousOn`,
and satisfies `dxRaw (reflFnRaw f) p = dxRaw f (-p)`. -/
lemma reflFnRaw_basic {lo hi : ℝ} (_hlo : 0 < lo) (_hlt : lo < hi) {N m : ℕ} (_hN : 1 ≤ N)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hc : ContinuousOn f (univ ×ˢ symE lo hi))
    (hhm : HmLeRaw (N : ℝ) lo hi m f A) :
    PerXRaw (N : ℝ) (reflFnRaw f) ∧ ContinuousOn (reflFnRaw f) (univ ×ˢ symE lo hi) ∧
    HmLeRaw (N : ℝ) lo hi m (reflFnRaw f) A := by
  have hper_r : PerXRaw (N : ℝ) (reflFnRaw f) := fun q => by
    unfold reflFnRaw
    have hneg : (-(q.1 + 2 * π * (N : ℝ)), -q.2) = (-q.1 - 2 * π * (N : ℝ), -q.2) := by ring_nf
    have h1 := hper (-q.1 - 2 * π * (N : ℝ), -q.2)
    have h2 : -q.1 - 2 * π * (N : ℝ) + 2 * π * (N : ℝ) = -q.1 := by ring
    rw [h2] at h1
    change -f (-(q.1 + 2 * π * (N : ℝ)), -q.2) = -f (-q.1, -q.2)
    rw [hneg, h1]
  have hc_r : ContinuousOn (reflFnRaw f) (univ ×ˢ symE lo hi) :=
    (hc.comp continuous_neg.continuousOn fun q hq => ⟨mem_univ _, by
      change -q.2 ∈ symE lo hi; unfold symE at hq ⊢; simpa [abs_neg] using hq.2⟩).neg
  exact ⟨hper_r, hc_r, hmLeRaw_reflFnRaw hper hhm⟩

/-- Fourier modes under `reflFnRaw`: `cylMode0` flips sign, `fcos` flips sign & negates `y`,
`fsin` preserves sign & negates `y`! -/
lemma cylModes_reflFnRaw {N : ℕ} (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} (hper : PerXRaw (N : ℝ) f) (y : ℝ) :
    cylMode0 N (reflFnRaw f) y = -cylMode0 N f (-y) ∧
    (∀ n : ℕ, cylModeC N (reflFnRaw f) n y = -cylModeC N f n (-y) ∧
              cylModeS N (reflFnRaw f) n y = cylModeS N f n (-y)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hper_x : ∀ x, f (x + 2 * π * N, -y) = f (x, -y) := fun x => hper (x, -y)
  have hper_sub : ∀ x, f (2 * π * N - x, -y) = f (-x, -y) := fun x => by
    have := hper (-x, -y); convert this using 2; ring
  have h0 : cylMode0 N (reflFnRaw f) y = -cylMode0 N f (-y) := by
    unfold cylMode0 reflFnRaw
    have heq : (fun x => -f (-(x, y))) = fun x => -f (2 * π * N - x, -y) :=
      funext fun x => by change -f (-x, -y) = _; rw [hper_sub x]
    rw [heq, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun t => f (t, -y)) (2 * π * N)]
    simp
  refine ⟨h0, fun n => ⟨?_, ?_⟩⟩
  · unfold cylModeC reflFnRaw
    have heq : (fun x => -f (-(x, y)) * cos ((n : ℝ) * x / N)) =
        fun x => -(f (2 * π * N - x, -y) * cos ((n : ℝ) * (2 * π * N - x) / N)) := funext fun x => by
      have harg : (n : ℝ) * (2 * π * N - x) / N = -(n : ℝ) * x / N + (n : ℕ) * (2 * π) := by
        field_simp [hNpos.ne']; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, show -(n : ℝ) * x / N = -((n : ℝ) * x / N) by ring,
        Real.cos_neg]
      change -f (-x, -y) * _ = _; rw [hper_sub x]; ring
    rw [heq, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun t => f (t, -y) * cos ((n : ℝ) * t / N)) (2 * π * N)]
    simp
  · unfold cylModeS reflFnRaw
    have heq : (fun x => -f (-(x, y)) * sin ((n : ℝ) * x / N)) =
        fun x => f (2 * π * N - x, -y) * sin ((n : ℝ) * (2 * π * N - x) / N) := funext fun x => by
      have harg : (n : ℝ) * (2 * π * N - x) / N = -(n : ℝ) * x / N + (n : ℕ) * (2 * π) := by
        field_simp [hNpos.ne']; ring
      rw [harg, Real.sin_add_nat_mul_two_pi, show -(n : ℝ) * x / N = -((n : ℝ) * x / N) by ring,
        Real.sin_neg]
      change -f (-x, -y) * _ = _; rw [hper_sub x]; ring
    rw [heq, intervalIntegral.integral_comp_sub_left (fun t => f (t, -y) * sin ((n : ℝ) * t / N)) (2 * π * N)]
    simp

/-- `projL`, `projH`, `LowFreq`, `HighFreq`, `flatL`, `ProjEq`, `ranP`, and `liftZ` under `reflFnRaw`! -/
lemma projLH_reflFnRaw {N : ℕ} (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} (hper : PerXRaw (N : ℝ) f) (q : ℝ × ℝ) :
    projL N (reflFnRaw f) q = reflFnRaw (projL N f) q ∧
    projH N (reflFnRaw f) q = reflFnRaw (projH N f) q := by
  have hterm : ∀ (S : Set ℕ), cylProj N S (reflFnRaw f) q = reflFnRaw (cylProj N S f) q := fun S => by
    unfold cylProj reflFnRaw
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ S
    · simp only [hn, ↓reduceIte]
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte]; exact (cylModes_reflFnRaw hN hper q.2).1
      · simp only [hn0, ↓reduceIte]
        have hm := (cylModes_reflFnRaw hN hper q.2).2 n
        change cylModeC N (reflFnRaw f) n q.2 * cos ((n : ℝ) * q.1 / N) +
            cylModeS N (reflFnRaw f) n q.2 * sin ((n : ℝ) * q.1 / N) =
          -(cylModeC N f n (-q.2) * cos ((n : ℝ) * (-q.1) / N) +
            cylModeS N f n (-q.2) * sin ((n : ℝ) * (-q.1) / N))
        rw [hm.1, hm.2, show (n : ℝ) * (-q.1) / N = -((n : ℝ) * q.1 / N) by ring, Real.cos_neg, Real.sin_neg]; ring
    · simp [hn]
  exact ⟨hterm (lowSet N), hterm (highSet N)⟩

lemma lowFreq_reflFnRaw {P : Profile} {N : ℕ} (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} (hper : PerXRaw (N : ℝ) f)
    (hL : LowFreq N P f) : LowFreq N P (reflFnRaw f) := fun n hn y hy => by
  have hneg_y : -y ∈ P.E := by unfold Profile.E at hy ⊢; simpa [abs_neg] using hy
  have hm := (cylModes_reflFnRaw hN hper y).2 n
  have h0 := hL n hn (-y) hneg_y
  exact ⟨by change cylModeC N (reflFnRaw f) n y = 0; rw [hm.1]; exact neg_eq_zero.2 h0.1,
         by change cylModeS N (reflFnRaw f) n y = 0; rw [hm.2]; exact h0.2⟩

lemma flatL_reflFnRaw (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (B : ℝ)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hc : ContinuousOn f (univ ×ˢ S.P.E))
    (hhm : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 f A)
    {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B (reflFnRaw f) q = reflFnRaw (flatL ϱ S.P lam B f) q := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hr := reflFnRaw_basic hlo hlt hN hA hper hc hhm
  have hq_neg : -q.2 ∈ S.P.E := by unfold Profile.E at hq ⊢; simpa [abs_neg] using hq
  rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlam B hA hr.1 hr.2.1 hr.2.2 hq]
  change _ = -flatL ϱ S.P lam B f (-q.1, -q.2)
  rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlam B hA hper hc hhm hq_neg, ← tsum_neg]
  have hUB_odd : ∀ y, S.UB B (-y) = -S.UB B y := fun y => by
    unfold Shear.UB; rw [goodShear_U_odd hS y]; ring
  have hp_odd : ∀ y, S.P.p (-y) = -S.P.p y := fun y => by
    unfold Profile.p; rw [Real.sign_neg, hS.strip.φ_even]; ring
  have hsym : S.P.E = Neg.neg ⁻¹' S.P.E := by ext t; simp [Profile.E, abs_neg]
  have hint_neg : ∀ (κ : ℝ) (g : ℝ → ℝ),
      (∫ y' in S.P.E, gker κ (q.2 - y') * (S.P.p y' * g (-y'))) =
      -∫ y' in S.P.E, gker κ ((-q.2) - y') * (S.P.p y' * g y') := fun κ g => by
    have h1 : (∫ y' in S.P.E, gker κ (q.2 - y') * (S.P.p y' * g (-y'))) =
        ∫ y' in Neg.neg ⁻¹' S.P.E, gker κ (q.2 - (-y')) * (S.P.p (-y') * g (-(-y'))) := by
      have hmeasE : MeasurableSet S.P.E := measurableSet_symE hlo
      rw [← integral_indicator hmeasE, ← integral_indicator (hsym ▸ hmeasE)]
      have h := integral_neg_eq_self (fun t => S.P.E.indicator (fun u => gker κ (q.2 - u) * (S.P.p u * g (-u))) t) volume
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [Set.indicator]
      by_cases ht : t ∈ Neg.neg ⁻¹' S.P.E
      · have ht' : -t ∈ S.P.E := ht
        simp [ht']
      · have ht' : -t ∉ S.P.E := ht
        simp [ht']
    rw [h1, ← hsym, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y' _ => ?_
    have hg_ev : gker κ (q.2 - (-y')) = gker κ ((-q.2) - y') := by
      have h : q.2 - (-y') = -((-q.2) - y') := by ring
      rw [h]; exact gker_even κ _
    rw [hg_ev, hp_odd y', neg_neg]; ring
  refine tsum_congr fun n => ?_
  by_cases hn0 : n = 0
  · simp [hn0]
  · simp only [hn0, ↓reduceIte]
    have hC_eq : cylModeC N (reflFnRaw f) n = fun y => -cylModeC N f n (-y) :=
      funext fun y => (cylModes_reflFnRaw hN hper y).2 n |>.1
    have hS_eq : cylModeS N (reflFnRaw f) n = fun y => cylModeS N f n (-y) :=
      funext fun y => (cylModes_reflFnRaw hN hper y).2 n |>.2
    rw [hC_eq, hS_eq]
    have hI_S := hint_neg (lam * (n : ℝ) / N) (cylModeS N f n)
    have hI_C : (∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * (-cylModeC N f n (-y')))) =
        ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) ((-q.2) - y') * (S.P.p y' * cylModeC N f n y') := by
      have heq : (fun y' => gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * (-cylModeC N f n (-y')))) =
          fun y' => -(gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N f n (-y'))) :=
        funext fun y' => by ring
      rw [heq, integral_neg, hint_neg (lam * (n : ℝ) / N) (cylModeC N f n), neg_neg]
    rw [hI_S, hI_C, show S.UB B q.2 = -S.UB B (-q.2) by rw [hUB_odd]; ring,
      show (n : ℝ) * (-q.1) / N = -((n : ℝ) * q.1 / N) by ring, Real.cos_neg, Real.sin_neg]
    ring

/-- `ProjEq`, `ranP`, and `liftZ` under `reflFnRaw` and `(α, β) ↦ (α, -β)`! -/
lemma projEq_reflFnRaw {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ}
    {f : ℝ × ℝ → ℝ} (hper : PerXRaw (N : ℝ) f) {α β : ℕ → ℝ}
    (hP : ProjEq S lamf N Ap f α (fun n => -β n)) :
    ProjEq S lamf N Ap (reflFnRaw f) α β := by
  have hlo := hS.strip.lo_pos
  have hsym : S.P.E = Neg.neg ⁻¹' S.P.E := by ext t; simp [Profile.E, abs_neg]
  have hneg_int : ∀ g : ℝ → ℝ, (∫ y in S.P.E, g (-y)) = ∫ y in S.P.E, g y := fun g => by
    have hmeasE : MeasurableSet S.P.E := measurableSet_symE hlo
    rw [← integral_indicator hmeasE, ← integral_indicator hmeasE]
    have h := integral_neg_eq_self (fun y => S.P.E.indicator g y) volume
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S.P.E
    · have hy' : -y ∈ S.P.E := by unfold Profile.E at hy ⊢; simpa [abs_neg] using hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : -y ∉ S.P.E := by unfold Profile.E at hy ⊢; simpa [abs_neg] using hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  intro n hn
  have hC_eq : fcos N n (reflFnRaw f) = fun y => -fcos N n f (-y) :=
    funext fun y => (cylModes_reflFnRaw hN hper y).2 n |>.1
  have hS_eq : fsin N n (reflFnRaw f) = fun y => fsin N n f (-y) :=
    funext fun y => (cylModes_reflFnRaw hN hper y).2 n |>.2
  have hpP_a : S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (reflFnRaw f)) =
      S.pairP (S.pOf (lamf * n / N) 0) (fcos N n f) := by
    unfold Shear.pairP; rw [hC_eq, ← hneg_int]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    dsimp only; rw [abs_neg, Real.sign_neg, hS.strip.φ_even, neg_neg]; ring
  have hpQ_b : S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (reflFnRaw f)) =
      S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n f) := by
    unfold Shear.pairQ; rw [hS_eq, ← hneg_int]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    dsimp only; rw [abs_neg, hS.strip.φ_even, neg_neg]
  have hpP_b : S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (reflFnRaw f)) =
      -S.pairP (S.pOf (lamf * n / N) 0) (fsin N n f) := by
    unfold Shear.pairP; rw [hS_eq, ← hneg_int, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    dsimp only; rw [abs_neg, Real.sign_neg, hS.strip.φ_even, neg_neg]; ring
  have hpQ_a : S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (reflFnRaw f)) =
      -S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n f) := by
    unfold Shear.pairQ; rw [hC_eq, ← hneg_int, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
    dsimp only; rw [abs_neg, hS.strip.φ_even, neg_neg]; ring
  obtain ⟨hRe, hIm⟩ := hP n hn
  refine ⟨?_, ?_⟩
  · unfold Shear.growRe at hRe ⊢; rw [hpP_a, hpQ_b]; exact hRe
  · unfold Shear.growIm at hIm ⊢; rw [hpP_b, hpQ_a]; linarith

lemma liftZ_reflFnRaw {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ) (q : ℝ × ℝ) :
    reflFnRaw (liftZ S lamf N Ap α (fun n => -β n)) q = liftZ S lamf N Ap α β q := by
  unfold reflFnRaw liftZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpar := waveF_parity S (goodShear_U_odd hS) (lamf * n / N)
    (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) q.2
  change -((S.zOf (lamf * n / N) 0)⁻¹ *
    ((α n * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) (-q.2) -
      (-β n) * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) (-q.2)) * cos (n * (-q.1) / N) -
     ((-β n) * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) (-q.2) +
      α n * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) (-q.2)) * sin (n * (-q.1) / N))) = _
  rw [hpar.1, hpar.2, show (n : ℝ) * (-q.1) / N = -((n : ℝ) * q.1 / N) by ring,
    Real.cos_neg, Real.sin_neg]
  ring

lemma hmLe0_ranP_neg_beta {S : Shear} {c C : ℝ} (_hS : GoodShear S c C)
    {lamf : ℝ} {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ} {α β : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) A) :
    HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α (fun n => -β n)) A := by
  have heq : ranP S lamf N Ap α (fun n => -β n) = fun q => (-1 : ℝ) * reflFnRaw (ranP S lamf N Ap α β) q := by
    funext q; unfold reflFnRaw ranP
    rw [neg_mul, one_mul, neg_neg]
    refine Finset.sum_congr rfl fun n _ => ?_
    change _ = (α n * S.qOf (lamf * n / N) 0 |-q.2| -
      β n * (Real.sign (-q.2) * S.pOf (lamf * n / N) 0 |-q.2|)) * cos (n * (-q.1) / N) -
      (β n * S.qOf (lamf * n / N) 0 |-q.2| +
      α n * (Real.sign (-q.2) * S.pOf (lamf * n / N) 0 |-q.2|)) * sin (n * (-q.1) / N)
    rw [abs_neg, Real.sign_neg, show (n : ℝ) * (-q.1) / N = -((n : ℝ) * q.1 / N) by ring,
      Real.cos_neg, Real.sin_neg]; ring
  have hper : PerXRaw (N : ℝ) (ranP S lamf N Ap α β) := fun q => by
    unfold ranP; refine Finset.sum_congr rfl fun n _ => ?_
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have harg : (n : ℝ) * (q.1 + 2 * π * N) / N = (n : ℝ) * q.1 / N + (n : ℕ) * (2 * π) := by
      field_simp [hNpos.ne']
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [heq]
  have h1 := hmLeRaw_smul (-1 : ℝ) hA (hmLeRaw_reflFnRaw hper h)
  rw [abs_neg, abs_one, one_mul] at h1
  exact h1

/-! ### Section 3: Low-Frequency `HmContOn` and Symmetrized `earlylow` Wrapper -/

/-- Single-mode `HmLeRaw` bound: for any `u, v ∈ H1D lo hi r` and `n : ℕ`, the function
`q ↦ H1D.derivRep u 0 q.2 * cos (n * q.1 / N) + H1D.derivRep v 0 q.2 * sin (n * q.1 / N)`
satisfies `HmLeRaw r` with constant `((r + 1) : ℝ) * C_d * (max 1 (n / N))^r * √(2 * π * N) * (‖u‖ + ‖v‖)`
where `C_d := ∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖`. -/
lemma hmLeRaw_single_trig_H1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (n : ℕ) (u v : H1D lo hi r) :
    HmLeRaw (N : ℝ) lo hi r
      (fun q => H1D.derivRep lo hi r u 0 q.2 * cos ((n : ℝ) * q.1 / N) +
                H1D.derivRep lo hi r v 0 q.2 * sin ((n : ℝ) * q.1 / N))
      (((r + 1 : ℕ) : ℝ) * ((∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖) *
        (max 1 ((n : ℝ) / N)) ^ r * √(2 * π * N) * (‖u‖ + ‖v‖))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set C_d : ℝ := ∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖
  have hCd_nn : 0 ≤ C_d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set K_n : ℝ := max 1 ((n : ℝ) / N)
  have hKn1 : 1 ≤ K_n := le_max_left _ _
  have hKn_pos : 0 < K_n := by linarith
  have hcont_u : ContinuousOn (H1D.derivRep lo hi r u 0) (symE lo hi) :=
    H1D.derivRep_continuousOn hlo hlt r u 0 (by omega)
  have hcont_v : ContinuousOn (H1D.derivRep lo hi r v 0) (symE lo hi) :=
    H1D.derivRep_continuousOn hlo hlt r v 0 (by omega)
  set f : ℝ × ℝ → ℝ := fun q =>
    H1D.derivRep lo hi r u 0 q.2 * cos ((n : ℝ) * q.1 / N) +
    H1D.derivRep lo hi r v 0 q.2 * sin ((n : ℝ) * q.1 / N)
  have hf_cont : ContinuousOn f (univ ×ˢ symE lo hi) :=
    ((hcont_u.comp (continuous_snd.continuousOn (s := univ ×ˢ symE lo hi)) (fun _ hq => hq.2)).mul
      (Continuous.continuousOn (by fun_prop : Continuous fun q : ℝ × ℝ => cos ((n : ℝ) * q.1 / N)))).add
      ((hcont_v.comp (continuous_snd.continuousOn (s := univ ×ˢ symE lo hi)) (fun _ hq => hq.2)).mul
        (Continuous.continuousOn (by fun_prop : Continuous fun q : ℝ × ℝ => sin ((n : ℝ) * q.1 / N))))
  have hB_nn : 0 ≤ C_d * K_n ^ r * √(2 * π * N) * (‖u‖ + ‖v‖) := by positivity
  refine hmLeRaw_of_forall_weakL2Raw hB_nn (continuousOn_integrable_cylMeas hNpos hlo hf_cont) fun i j hij => ?_
  refine iSup_le fun ψ => ?_
  -- Integrate by parts `i` times in `x` and `j` times in `y` via `trigDerivPair` + `H1D.ibp`!
  have hmeas_E := measurableSet_symE (hi := hi) hlo
  obtain ⟨M_ψ, hM_ψ⟩ := isCylTest_dxy_bounded hNpos hlo ψ.2.1 i j
  have hprod_int : Integrable (fun q => f q * dxyRaw i j ψ.1 q) (cylMeas (N : ℝ) lo hi) :=
    ((continuousOn_integrable_cylMeas hNpos hlo hf_cont).norm.const_mul M_ψ).mono'
      ((continuousOn_integrable_cylMeas hNpos hlo hf_cont).aestronglyMeasurable.mul
        (isCylTest_dxy_continuous ψ.2.1 i j).aestronglyMeasurable)
      (Eventually.of_forall fun q => by
        rw [norm_mul, mul_comm M_ψ]; exact mul_le_mul_of_nonneg_left (hM_ψ q) (norm_nonneg _))
  -- Apply Fubini (`integral_prod_symm`) to integrate `x` first, then `y`!
  have hfub : (∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ y in symE lo hi, ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * dxyRaw i j ψ.1 (x, y) := by
    unfold cylMeas
    rw [MeasureTheory.integral_prod_symm _ hprod_int]
    refine setIntegral_congr_fun hmeas_E fun y _ => ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
  -- Integrate by parts `i` times in `x`, then `j` times in `y`!
  have hibp_x : ∀ y ∈ symE lo hi,
      (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * dxyRaw i j ψ.1 (x, y)) =
      (-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..(2 * π * N),
        ((trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).1 *
          cos (((n : ℝ) / N) * x) +
         (trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).2 *
          sin (((n : ℝ) / N) * x)) *
        iteratedDeriv j (fun t => ψ.1 (x, t)) y := fun y _ => by
    -- Split `dxyRaw i j ψ = dxyRaw i 0 (∂_y^j ψ)` via `dxyRaw_succ_y` induction!
    have hsplit_y : ∀ (j' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ →
        (∀ q, dxyRaw i j' φ q = dxyRaw i 0 (fun p => iteratedDeriv j' (fun t => φ (p.1, t)) p.2) q) ∧
        IsCylTest (N : ℝ) lo hi (fun p => iteratedDeriv j' (fun t => φ (p.1, t)) p.2) := by
      intro j'
      induction j' with
      | zero => intro φ hφ; exact ⟨fun q => by simp [iteratedDeriv_zero], by simpa [iteratedDeriv_zero] using hφ⟩
      | succ j' ih =>
        intro φ hφ
        have h1 := ih (fun p => deriv (fun t => φ (p.1, t)) p.2) (isCylTest_deriv_y hφ)
        have hiter : (fun p : ℝ × ℝ => iteratedDeriv j' (fun t => deriv (fun s => φ (p.1, s)) t) p.2) =
            fun p : ℝ × ℝ => iteratedDeriv (j' + 1) (fun t => φ (p.1, t)) p.2 :=
          funext fun p => by rw [iteratedDeriv_succ']
        exact ⟨fun q => by rw [dxyRaw_succ_y i j' hφ.1 q, h1.1 q, hiter], hiter ▸ h1.2⟩
    have hψj := hsplit_y j ψ.1 ψ.2.1
    have hrew : ∀ x, f (x, y) * dxyRaw i j ψ.1 (x, y) =
        (H1D.derivRep lo hi r u 0 y * cos (((n : ℝ) / N) * x) +
         H1D.derivRep lo hi r v 0 y * sin (((n : ℝ) / N) * x)) *
        dxyRaw i 0 (fun p => iteratedDeriv j (fun t => ψ.1 (p.1, t)) p.2) (x, y) := fun x => by
      rw [hψj.1 (x, y)]; dsimp only [f]
      rw [show (n : ℝ) * x / N = ((n : ℝ) / N) * x by ring]
    simp_rw [hrew]
    -- Apply `i`-fold `x`-IBP directly!
    have hix : ∀ (i' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ → ∀ a b : ℝ,
        (∫ x in (0 : ℝ)..(2 * π * N), (a * cos (((n : ℝ) / N) * x) + b * sin (((n : ℝ) / N) * x)) *
          dxyRaw i' 0 φ (x, y)) =
        (-1 : ℝ) ^ i' * ∫ x in (0 : ℝ)..(2 * π * N),
          ((trigDerivPair ((n : ℝ) / N) i' (a, b)).1 * cos (((n : ℝ) / N) * x) +
           (trigDerivPair ((n : ℝ) / N) i' (a, b)).2 * sin (((n : ℝ) / N) * x)) * φ (x, y) := by
      intro i'
      induction i' with
      | zero => intro φ _ a b; simp [dxyRaw_zero_zero, trigDerivPair]
      | succ i' ih =>
        intro φ hφ a b
        have hstep : ∀ x, dxyRaw (i' + 1) 0 φ (x, y) =
            dxyRaw i' 0 (fun p => deriv (fun t => φ (t, p.2)) p.1) (x, y) := fun x =>
          dxyRaw_succ_x i' hφ.1 (x, y)
        simp_rw [hstep]
        rw [ih _ (isCylTest_deriv_x hφ) a b]
        set p := trigDerivPair ((n : ℝ) / N) i' (a, b)
        have hibp := ibp_per_one (N := (N : ℝ))
          (u := fun x => p.1 * cos (((n : ℝ) / N) * x) + p.2 * sin (((n : ℝ) / N) * x))
          (u' := fun x => (((n : ℝ) / N) * p.2) * cos (((n : ℝ) / N) * x) +
            (-(((n : ℝ) / N) * p.1)) * sin (((n : ℝ) / N) * x))
          (φ := fun x => φ (x, y))
          (fun x => hasDerivAt_trigPair ((n : ℝ) / N) p.1 p.2 x)
          (by fun_prop)
          (by
            have harg : ((n : ℝ) / N) * (2 * π * N) = 0 + (n : ℕ) * (2 * π) := by field_simp [hNpos.ne']; ring
            rw [harg, mul_zero, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi])
          (hφ.1.comp (contDiff_id.prodMk contDiff_const))
          (by simpa using hφ.2.1 (0, y))
        have hcomm : ∀ (k : ℝ) (r' : ℕ) (a' b' : ℝ),
            (((k * (trigDerivPair k r' (a', b')).2), -(k * (trigDerivPair k r' (a', b')).1)) : ℝ × ℝ) =
              trigDerivPair k (r' + 1) (a', b') := by
          intro k r'; induction r' with
          | zero => intro a' b'; rfl
          | succ r' ihr => intro a' b'; exact ihr (k * b') (-(k * a'))
        rw [hibp, ← hcomm ((n : ℝ) / N) i' a b]
        simp only [p, pow_succ]; ring
    exact hix i _ hψj.2 (H1D.derivRep lo hi r u 0 y) (H1D.derivRep lo hi r v 0 y)
  -- Now swap back (`x` outer, `y` inner) and integrate by parts `j` times in `y` via `H1D.ibp`!
  have htdp_lin : ∀ (i' : ℕ), ∃ (c11 c12 c21 c22 : ℝ),
      |c11| ≤ ((n : ℝ) / N) ^ i' ∧ |c12| ≤ ((n : ℝ) / N) ^ i' ∧
      |c21| ≤ ((n : ℝ) / N) ^ i' ∧ |c22| ≤ ((n : ℝ) / N) ^ i' ∧
      (∀ a b : ℝ,
        (trigDerivPair ((n : ℝ) / N) i' (a, b)).1 = c11 * a + c12 * b ∧
        (trigDerivPair ((n : ℝ) / N) i' (a, b)).2 = c21 * a + c22 * b) := by
    intro i'
    induction i' with
    | zero => exact ⟨1, 0, 0, 1, by simp, by simp, by simp, by simp, fun a b => by simp [trigDerivPair]⟩
    | succ i' ih =>
      obtain ⟨c11, c12, c21, c22, h11, h12, h21, h22, hlin⟩ := ih
      have hcomm : ∀ (k : ℝ) (r' : ℕ) (a' b' : ℝ),
          trigDerivPair k (r' + 1) (a', b') =
            (k * (trigDerivPair k r' (a', b')).2, -(k * (trigDerivPair k r' (a', b')).1)) := by
        intro k r'; induction r' with
        | zero => intro a' b'; rfl
        | succ r' ihr => intro a' b'; exact ihr (k * b') (-(k * a'))
      have hk_nn : 0 ≤ (n : ℝ) / N := by positivity
      refine ⟨((n : ℝ) / N) * c21, ((n : ℝ) / N) * c22, -(((n : ℝ) / N) * c11), -(((n : ℝ) / N) * c12),
        ?_, ?_, ?_, ?_, fun a b => ?_⟩
      · rw [abs_mul, abs_of_nonneg hk_nn, pow_succ']; exact mul_le_mul_of_nonneg_left h21 hk_nn
      · rw [abs_mul, abs_of_nonneg hk_nn, pow_succ']; exact mul_le_mul_of_nonneg_left h22 hk_nn
      · rw [abs_neg, abs_mul, abs_of_nonneg hk_nn, pow_succ']; exact mul_le_mul_of_nonneg_left h11 hk_nn
      · rw [abs_neg, abs_mul, abs_of_nonneg hk_nn, pow_succ']; exact mul_le_mul_of_nonneg_left h12 hk_nn
      · rw [hcomm, (hlin a b).1, (hlin a b).2]; constructor <;> ring
  obtain ⟨c11, c12, c21, c22, h11, h12, h21, h22, hlin⟩ := htdp_lin i
  -- Express `|∫ f * dxy ψ|` using `H1D.ibp` on `u` and `v`!
  have h1d_test : ∀ x : ℝ, IsTest1D lo hi (fun t => ψ.1 (x, t)) := fun x =>
    ⟨ψ.2.1.1.comp (contDiff_const.prodMk contDiff_id), by
      obtain ⟨δ, hδ, hz⟩ := ψ.2.1.2.2; exact ⟨δ, hδ, fun y hy => hz (x, y) hy⟩⟩
  have hibp_all : (∫ q, f q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) lo hi)) =
      (-1 : ℝ) ^ (i + j) * ∫ q,
        ((c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2) * cos (((n : ℝ) / N) * q.1) +
         (c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2) * sin (((n : ℝ) / N) * q.1)) *
        ψ.1 q ∂(cylMeas (N : ℝ) lo hi) := by
    rw [hfub, setIntegral_congr_fun hmeas_E fun y hy => hibp_x y hy, integral_const_mul]
    -- Swap `y` and `x` via `integral_prod` / `integral_prod_symm`!
    set G1 : ℝ × ℝ → ℝ := fun q =>
      ((c11 * H1D.derivRep lo hi r u 0 q.2 + c12 * H1D.derivRep lo hi r v 0 q.2) * cos (((n : ℝ) / N) * q.1) +
       (c21 * H1D.derivRep lo hi r u 0 q.2 + c22 * H1D.derivRep lo hi r v 0 q.2) * sin (((n : ℝ) / N) * q.1)) *
      iteratedDeriv j (fun t => ψ.1 (q.1, t)) q.2
    have hG1_cont : ContinuousOn G1 (univ ×ˢ symE lo hi) := by
      have hψj_cont : Continuous (fun q : ℝ × ℝ => iteratedDeriv j (fun t => ψ.1 (q.1, t)) q.2) := by
        have heq : (fun q : ℝ × ℝ => iteratedDeriv j (fun t => ψ.1 (q.1, t)) q.2) = dxyRaw 0 j ψ.1 := by
          funext q
          -- `dxyRaw 0 j ψ q = iteratedDeriv j (fun t => ψ (q.1, t)) q.2`
          have h : ∀ j' (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ →
              dxyRaw 0 j' φ q = iteratedDeriv j' (fun t => φ (q.1, t)) q.2 := by
            intro j'; induction j' generalizing q with
            | zero => intro φ _; simp [dxyRaw_zero_zero, iteratedDeriv_zero]
            | succ j' ih =>
              intro φ hφ
              rw [dxyRaw_succ_y 0 j' hφ.1 q, ih q _ (isCylTest_deriv_y hφ), iteratedDeriv_succ']
          exact (h j ψ.1 ψ.2.1).symm
        rw [heq]; exact isCylTest_dxy_continuous ψ.2.1 0 j
      have hu_snd : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep lo hi r u 0 q.2) (univ ×ˢ symE lo hi) :=
        hcont_u.comp continuous_snd.continuousOn fun _ h => h.2
      have hv_snd : ContinuousOn (fun q : ℝ × ℝ => H1D.derivRep lo hi r v 0 q.2) (univ ×ˢ symE lo hi) :=
        hcont_v.comp continuous_snd.continuousOn fun _ h => h.2
      exact ((((continuousOn_const.mul hu_snd).add (continuousOn_const.mul hv_snd)).mul
          (by fun_prop : Continuous fun q : ℝ × ℝ => cos (((n : ℝ) / N) * q.1)).continuousOn).add
        (((continuousOn_const.mul hu_snd).add (continuousOn_const.mul hv_snd)).mul
          (by fun_prop : Continuous fun q : ℝ × ℝ => sin (((n : ℝ) / N) * q.1)).continuousOn)).mul hψj_cont.continuousOn
    have hG1_int : Integrable G1 (cylMeas (N : ℝ) lo hi) :=
      continuousOn_integrable_cylMeas hNpos hlo hG1_cont
    have hswap1 : (∫ y in symE lo hi, ∫ x in (0 : ℝ)..(2 * π * N),
        ((trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).1 *
          cos (((n : ℝ) / N) * x) +
         (trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).2 *
          sin (((n : ℝ) / N) * x)) * iteratedDeriv j (fun t => ψ.1 (x, t)) y) =
        ∫ x in Ioc (0 : ℝ) (2 * π * N), ∫ y in symE lo hi, G1 (x, y) := by
      have h1 : (∫ y in symE lo hi, ∫ x in (0 : ℝ)..(2 * π * N),
          ((trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).1 *
            cos (((n : ℝ) / N) * x) +
           (trigDerivPair ((n : ℝ) / N) i (H1D.derivRep lo hi r u 0 y, H1D.derivRep lo hi r v 0 y)).2 *
            sin (((n : ℝ) / N) * x)) * iteratedDeriv j (fun t => ψ.1 (x, t)) y) =
          ∫ y in symE lo hi, ∫ x in Ioc (0 : ℝ) (2 * π * N), G1 (x, y) := by
        refine setIntegral_congr_fun hmeas_E fun y _ => ?_
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
        dsimp only [G1]; rw [(hlin _ _).1, (hlin _ _).2]
      rw [h1, ← MeasureTheory.integral_prod_symm _ hG1_int, MeasureTheory.integral_prod _ hG1_int]
    -- Apply `H1D.ibp` in `y` for each fixed `x`!
    have hibp_y : ∀ x : ℝ, (∫ y in symE lo hi, G1 (x, y)) =
        (-1 : ℝ) ^ j * ∫ y in symE lo hi,
          ((c11 * H1D.derivRep lo hi r u j y + c12 * H1D.derivRep lo hi r v j y) * cos (((n : ℝ) / N) * x) +
           (c21 * H1D.derivRep lo hi r u j y + c22 * H1D.derivRep lo hi r v j y) * sin (((n : ℝ) / N) * x)) *
          ψ.1 (x, y) := fun x => by
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      have hu_ibp := H1D.ibp hlo hlt r u j (by omega) (h1d_test x)
      have hv_ibp := H1D.ibp hlo hlt r v j (by omega) (h1d_test x)
      have hcu : IntegrableOn (fun y => H1D.derivRep lo hi r u 0 y * iteratedDeriv j (fun t => ψ.1 (x, t)) y) (symE lo hi) volume :=
        (hcont_u.mul ((h1d_test x).1.continuous_iteratedDeriv j (by simp)).continuousOn).integrableOn_compact (isCompact_symE hlo)
      have hcv : IntegrableOn (fun y => H1D.derivRep lo hi r v 0 y * iteratedDeriv j (fun t => ψ.1 (x, t)) y) (symE lo hi) volume :=
        (hcont_v.mul ((h1d_test x).1.continuous_iteratedDeriv j (by simp)).continuousOn).integrableOn_compact (isCompact_symE hlo)
      have hdu : IntegrableOn (fun y => H1D.derivRep lo hi r u j y * ψ.1 (x, y)) (symE lo hi) volume := by
        have h1 := (H1D.derivRep_memLp hlo hlt r u j (by omega)).integrable one_le_two
        obtain ⟨M0, hM0⟩ := isCylTest_dxy_bounded hNpos hlo ψ.2.1 0 0
        exact (h1.norm.const_mul M0).mono' (h1.aestronglyMeasurable.mul (h1d_test x).1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_mul, mul_comm M0]; exact mul_le_mul_of_nonneg_left (by simpa [dxyRaw_zero_zero] using hM0 (x, y)) (norm_nonneg _))
      have hdv : IntegrableOn (fun y => H1D.derivRep lo hi r v j y * ψ.1 (x, y)) (symE lo hi) volume := by
        have h1 := (H1D.derivRep_memLp hlo hlt r v j (by omega)).integrable one_le_two
        obtain ⟨M0, hM0⟩ := isCylTest_dxy_bounded hNpos hlo ψ.2.1 0 0
        exact (h1.norm.const_mul M0).mono' (h1.aestronglyMeasurable.mul (h1d_test x).1.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            rw [norm_mul, mul_comm M0]; exact mul_le_mul_of_nonneg_left (by simpa [dxyRaw_zero_zero] using hM0 (x, y)) (norm_nonneg _))
      set α_x : ℝ := c11 * cos (((n : ℝ) / N) * x) + c21 * sin (((n : ℝ) / N) * x)
      set β_x : ℝ := c12 * cos (((n : ℝ) / N) * x) + c22 * sin (((n : ℝ) / N) * x)
      have hL_eq : (fun y => G1 (x, y)) = fun y =>
          α_x * (H1D.derivRep lo hi r u 0 y * iteratedDeriv j (fun t => ψ.1 (x, t)) y) +
          β_x * (H1D.derivRep lo hi r v 0 y * iteratedDeriv j (fun t => ψ.1 (x, t)) y) :=
        funext fun y => by dsimp only [G1, α_x, β_x]; ring
      have hR_eq : (fun y =>
          ((c11 * H1D.derivRep lo hi r u j y + c12 * H1D.derivRep lo hi r v j y) * cos (((n : ℝ) / N) * x) +
           (c21 * H1D.derivRep lo hi r u j y + c22 * H1D.derivRep lo hi r v j y) * sin (((n : ℝ) / N) * x)) * ψ.1 (x, y)) =
          fun y => α_x * (H1D.derivRep lo hi r u j y * ψ.1 (x, y)) + β_x * (H1D.derivRep lo hi r v j y * ψ.1 (x, y)) :=
        funext fun y => by dsimp only [α_x, β_x]; ring
      rw [hL_eq, hR_eq, integral_add (hcu.const_mul α_x) (hcv.const_mul β_x),
        integral_const_mul, integral_const_mul, hu_ibp, hv_ibp,
        integral_add (hdu.const_mul α_x) (hdv.const_mul β_x), integral_const_mul, integral_const_mul]
      ring
    -- Reassemble into `cylMeas` integral via `integral_prod`!
    set G2 : ℝ × ℝ → ℝ := fun q =>
      ((c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2) * cos (((n : ℝ) / N) * q.1) +
       (c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2) * sin (((n : ℝ) / N) * q.1)) *
      ψ.1 q
    have hG2_int : Integrable G2 (cylMeas (N : ℝ) lo hi) := by
      have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
      have huL2 := H1D.derivRep_memLp hlo hlt r u j (by omega)
      have hvL2 := H1D.derivRep_memLp hlo hlt r v j (by omega)
      have hu_i := huL2.integrable one_le_two
      have hv_i := hvL2.integrable one_le_two
      have h_int_y : Integrable (fun y => (|c11| + |c21|) * |H1D.derivRep lo hi r u j y| +
          (|c12| + |c22|) * |H1D.derivRep lo hi r v j y|) (volume.restrict (symE lo hi)) :=
        (hu_i.norm.const_mul _).add (hv_i.norm.const_mul _)
      obtain ⟨M0, hM0⟩ := isCylTest_dxy_bounded hNpos hlo ψ.2.1 0 0
      have hdom : Integrable (fun q : ℝ × ℝ => M0 * ((|c11| + |c21|) * |H1D.derivRep lo hi r u j q.2| +
          (|c12| + |c22|) * |H1D.derivRep lo hi r v j q.2|)) (cylMeas (N : ℝ) lo hi) := by
        have hconst : Integrable (fun _ : ℝ => M0) (volume.restrict (Ioc 0 (2 * π * N))) := integrable_const M0
        exact hconst.mul_prod h_int_y
      have hG2_meas : AEStronglyMeasurable G2 (cylMeas (N : ℝ) lo hi) := by
        have hu_m : AEStronglyMeasurable (fun q : ℝ × ℝ => H1D.derivRep lo hi r u j q.2) (cylMeas (N : ℝ) lo hi) :=
          hu_i.aestronglyMeasurable.comp_snd
        have hv_m : AEStronglyMeasurable (fun q : ℝ × ℝ => H1D.derivRep lo hi r v j q.2) (cylMeas (N : ℝ) lo hi) :=
          hv_i.aestronglyMeasurable.comp_snd
        exact ((((aestronglyMeasurable_const.mul hu_m).add (aestronglyMeasurable_const.mul hv_m)).mul
            (by fun_prop : Continuous _).aestronglyMeasurable).add
          (((aestronglyMeasurable_const.mul hu_m).add (aestronglyMeasurable_const.mul hv_m)).mul
            (by fun_prop : Continuous _).aestronglyMeasurable)).mul ψ.2.1.1.continuous.aestronglyMeasurable
      refine hdom.mono' hG2_meas (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hψ0 : |ψ.1 q| ≤ M0 := by simpa [dxyRaw_zero_zero] using hM0 q
      have hcs : |(c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2) * cos (((n : ℝ) / N) * q.1) +
          (c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2) * sin (((n : ℝ) / N) * q.1)| ≤
          (|c11| + |c21|) * |H1D.derivRep lo hi r u j q.2| + (|c12| + |c22|) * |H1D.derivRep lo hi r v j q.2| := by
        have hc1 : |cos (((n : ℝ) / N) * q.1)| ≤ 1 := abs_cos_le_one _
        have hs1 : |sin (((n : ℝ) / N) * q.1)| ≤ 1 := abs_sin_le_one _
        calc _ ≤ |c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2| * |cos _| +
                |c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2| * |sin _| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ (|c11| * |H1D.derivRep lo hi r u j q.2| + |c12| * |H1D.derivRep lo hi r v j q.2|) * 1 +
              (|c21| * |H1D.derivRep lo hi r u j q.2| + |c22| * |H1D.derivRep lo hi r v j q.2|) * 1 := by
              refine add_le_add (mul_le_mul ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) hc1 (abs_nonneg _) (by positivity))
                (mul_le_mul ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) hs1 (abs_nonneg _) (by positivity))
          _ = _ := by ring
      calc _ ≤ ((|c11| + |c21|) * |H1D.derivRep lo hi r u j q.2| + (|c12| + |c22|) * |H1D.derivRep lo hi r v j q.2|) * M0 :=
            mul_le_mul hcs hψ0 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hswap1, setIntegral_congr_fun measurableSet_Ioc fun x _ => hibp_y x, integral_const_mul,
      ← MeasureTheory.integral_prod _ hG2_int, pow_add]
    change (-1 : ℝ) ^ i * ((-1 : ℝ) ^ j * ∫ z, G2 z ∂(cylMeas (N : ℝ) lo hi)) =
      (-1 : ℝ) ^ i * (-1 : ℝ) ^ j * ∫ z, G2 z ∂(cylMeas (N : ℝ) lo hi)
    ring
  -- Bound by Cauchy–Schwarz in `L²(cylMeas)` using `(p.1)^2 + (p.2)^2 = (n/N)^{2i} * (u_j^2 + v_j^2)`!
  rw [hibp_all, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have htdp_sq : ∀ (k : ℝ) (i' : ℕ) (a b : ℝ),
      (trigDerivPair k i' (a, b)).1 ^ 2 + (trigDerivPair k i' (a, b)).2 ^ 2 = k ^ (2 * i') * (a ^ 2 + b ^ 2) := by
    intro k i'; induction i' with
    | zero => intro a b; simp [trigDerivPair]
    | succ i' ih =>
      intro a b
      have hcomm : ∀ (r' : ℕ) (a' b' : ℝ),
          trigDerivPair k (r' + 1) (a', b') =
            (k * (trigDerivPair k r' (a', b')).2, -(k * (trigDerivPair k r' (a', b')).1)) := by
        intro r'; induction r' with
        | zero => intro a' b'; rfl
        | succ r' ihr => intro a' b'; exact ihr (k * b') (-(k * a'))
      rw [hcomm, show 2 * (i' + 1) = 2 * i' + 2 by omega, pow_add]
      nlinarith [ih a b]
  set H_fn : ℝ × ℝ → ℝ := fun q =>
    (c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2) * cos (((n : ℝ) / N) * q.1) +
    (c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2) * sin (((n : ℝ) / N) * q.1)
  have hH_sq : ∀ q : ℝ × ℝ, H_fn q ^ 2 ≤
      ((n : ℝ) / N) ^ (2 * i) * (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2) := fun q => by
    have h1 : (c11 * H1D.derivRep lo hi r u j q.2 + c12 * H1D.derivRep lo hi r v j q.2) ^ 2 +
        (c21 * H1D.derivRep lo hi r u j q.2 + c22 * H1D.derivRep lo hi r v j q.2) ^ 2 =
        ((n : ℝ) / N) ^ (2 * i) * (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2) := by
      have h := hlin (H1D.derivRep lo hi r u j q.2) (H1D.derivRep lo hi r v j q.2)
      rw [← h.1, ← h.2]; exact htdp_sq ((n : ℝ) / N) i _ _
    have hcs : ∀ a b θ : ℝ, (a * cos θ + b * sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 := fun a b θ => by
      have hcs2 := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (a * sin θ - b * cos θ)]
    exact (hcs _ _ _).trans_eq h1
  have huL2 := H1D.derivRep_memLp hlo hlt r u j (by omega)
  have hvL2 := H1D.derivRep_memLp hlo hlt r v j (by omega)
  have hH_L2 : MemLp H_fn 2 (cylMeas (N : ℝ) lo hi) := by
    have hH_meas : AEStronglyMeasurable H_fn (cylMeas (N : ℝ) lo hi) := by
      have hu_m : AEStronglyMeasurable (fun q : ℝ × ℝ => H1D.derivRep lo hi r u j q.2) (cylMeas (N : ℝ) lo hi) :=
        huL2.aestronglyMeasurable.comp_snd
      have hv_m : AEStronglyMeasurable (fun q : ℝ × ℝ => H1D.derivRep lo hi r v j q.2) (cylMeas (N : ℝ) lo hi) :=
        hvL2.aestronglyMeasurable.comp_snd
      exact (((aestronglyMeasurable_const.mul hu_m).add (aestronglyMeasurable_const.mul hv_m)).mul
          (by fun_prop : Continuous _).aestronglyMeasurable).add
        (((aestronglyMeasurable_const.mul hu_m).add (aestronglyMeasurable_const.mul hv_m)).mul
          (by fun_prop : Continuous _).aestronglyMeasurable)
    have hsq_int : Integrable (fun q => H_fn q ^ 2) (cylMeas (N : ℝ) lo hi) := by
      have hdom_y : Integrable (fun y => ((n : ℝ) / N) ^ (2 * i) *
          (H1D.derivRep lo hi r u j y ^ 2 + H1D.derivRep lo hi r v j y ^ 2)) (volume.restrict (symE lo hi)) :=
        (huL2.integrable_sq.add hvL2.integrable_sq).const_mul _
      have hdom : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * (((n : ℝ) / N) ^ (2 * i) *
          (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2))) (cylMeas (N : ℝ) lo hi) :=
        (integrable_const (1 : ℝ)).mul_prod hdom_y
      exact hdom.mono' (hH_meas.pow 2) (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]; exact hH_sq q)
    exact (memLp_two_iff_integrable_sq hH_meas).2 hsq_int
  have hψ_L2 : MemLp ψ.1 2 (cylMeas (N : ℝ) lo hi) :=
    (memLp_two_iff_integrable_sq ψ.2.1.1.continuous.aestronglyMeasurable).2
      (continuousOn_integrable_cylMeas hNpos hlo (ψ.2.1.1.continuous.pow 2).continuousOn)
  have hcs_L2 : |∫ q, H_fn q * ψ.1 q ∂(cylMeas (N : ℝ) lo hi)| ≤
      √(∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) * √(∫ q, ψ.1 q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) := by
    have hinner := abs_real_inner_le_norm (hH_L2.toLp H_fn) (hψ_L2.toLp ψ.1)
    have hL : ⟪hH_L2.toLp H_fn, hψ_L2.toLp ψ.1⟫_ℝ = ∫ q, H_fn q * ψ.1 q ∂(cylMeas (N : ℝ) lo hi) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hH_L2.coeFn_toLp, hψ_L2.coeFn_toLp] with q h1 h2
      simp only [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hN1 : ‖hH_L2.toLp H_fn‖ = √(∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hH_L2.coeFn_toLp] with q h1
      simp only [RCLike.inner_apply, conj_trivial, h1, sq]
    have hN2 : ‖hψ_L2.toLp ψ.1‖ = √(∫ q, ψ.1 q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hψ_L2.coeFn_toLp] with q h1
      simp only [RCLike.inner_apply, conj_trivial, h1, sq]
    rwa [hL, hN1, hN2] at hinner
  have hH_norm : √(∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤ C_d * K_n ^ r * √(2 * π * N) * (‖u‖ + ‖v‖) := by
    have hdom_y : Integrable (fun y => ((n : ℝ) / N) ^ (2 * i) *
        (H1D.derivRep lo hi r u j y ^ 2 + H1D.derivRep lo hi r v j y ^ 2)) (volume.restrict (symE lo hi)) :=
      (huL2.integrable_sq.add hvL2.integrable_sq).const_mul _
    have hdom : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * (((n : ℝ) / N) ^ (2 * i) *
        (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2))) (cylMeas (N : ℝ) lo hi) :=
      (integrable_const (1 : ℝ)).mul_prod hdom_y
    have hint_le : (∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤
        (2 * π * N) * ((n : ℝ) / N) ^ (2 * i) * (‖H1D.derivL2CLM hlo hlt r j u‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j v‖ ^ 2) := by
      have h1 : (∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤
          ∫ q, (1 : ℝ) * (((n : ℝ) / N) ^ (2 * i) *
            (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2)) ∂(cylMeas (N : ℝ) lo hi) :=
        integral_mono hH_L2.integrable_sq hdom fun q => by rw [one_mul]; exact hH_sq q
      have hprod_eval : (∫ q, (1 : ℝ) * (((n : ℝ) / N) ^ (2 * i) *
          (H1D.derivRep lo hi r u j q.2 ^ 2 + H1D.derivRep lo hi r v j q.2 ^ 2)) ∂(cylMeas (N : ℝ) lo hi)) =
          (2 * π * N) * (((n : ℝ) / N) ^ (2 * i) *
            ((∫ y in symE lo hi, H1D.derivRep lo hi r u j y ^ 2) + ∫ y in symE lo hi, H1D.derivRep lo hi r v j y ^ 2)) := by
        unfold cylMeas
        rw [MeasureTheory.integral_prod_mul (f := fun _ : ℝ => (1 : ℝ))
            (g := fun y : ℝ => ((n : ℝ) / N) ^ (2 * i) *
              (H1D.derivRep lo hi r u j y ^ 2 + H1D.derivRep lo hi r v j y ^ 2)),
          integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one,
          integral_const_mul, integral_add huL2.integrable_sq hvL2.integrable_sq]
      have hu_norm : (∫ y in symE lo hi, H1D.derivRep lo hi r u j y ^ 2) = ‖H1D.derivL2CLM hlo hlt r j u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j (by omega) u] with y hy
        simp only [RCLike.inner_apply, conj_trivial, hy, sq]
      have hv_norm : (∫ y in symE lo hi, H1D.derivRep lo hi r v j y ^ 2) = ‖H1D.derivL2CLM hlo hlt r j v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r j (by omega) v] with y hy
        simp only [RCLike.inner_apply, conj_trivial, hy, sq]
      rw [hprod_eval, hu_norm, hv_norm] at h1; linarith
    have hj_op : ‖H1D.derivL2CLM hlo hlt r j‖ ≤ C_d :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    have hu_le : ‖H1D.derivL2CLM hlo hlt r j u‖ ≤ C_d * ‖u‖ :=
      ((H1D.derivL2CLM hlo hlt r j).le_opNorm u).trans (mul_le_mul_of_nonneg_right hj_op (norm_nonneg _))
    have hv_le : ‖H1D.derivL2CLM hlo hlt r j v‖ ≤ C_d * ‖v‖ :=
      ((H1D.derivL2CLM hlo hlt r j).le_opNorm v).trans (mul_le_mul_of_nonneg_right hj_op (norm_nonneg _))
    have hpow_le : ((n : ℝ) / N) ^ (2 * i) ≤ K_n ^ (2 * r) := by
      calc ((n : ℝ) / N) ^ (2 * i) ≤ K_n ^ (2 * i) := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
        _ ≤ K_n ^ (2 * r) := pow_le_pow_right₀ hKn1 (by omega)
    have hsq_all : (∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤ (C_d * K_n ^ r * √(2 * π * N) * (‖u‖ + ‖v‖)) ^ 2 := by
      have hsum_sq : ‖H1D.derivL2CLM hlo hlt r j u‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j v‖ ^ 2 ≤ (C_d * (‖u‖ + ‖v‖)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        have h0 : 0 ≤ 2 * C_d ^ 2 * ‖u‖ * ‖v‖ := by positivity
        nlinarith
      calc (∫ q, H_fn q ^ 2 ∂(cylMeas (N : ℝ) lo hi))
          ≤ (2 * π * N) * ((n : ℝ) / N) ^ (2 * i) * (‖H1D.derivL2CLM hlo hlt r j u‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j v‖ ^ 2) := hint_le
        _ ≤ (2 * π * N) * K_n ^ (2 * r) * (C_d * (‖u‖ + ‖v‖)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hsum_sq (by positivity) (by positivity)
        _ = (C_d * K_n ^ r * √(2 * π * N) * (‖u‖ + ‖v‖)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2]; ring
    exact (Real.sqrt_le_sqrt hsq_all).trans_eq (Real.sqrt_sq hB_nn)
  have hψ_le1 : √(∫ q, ψ.1 q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) ≤ 1 :=
    (Real.sqrt_le_sqrt ψ.2.2).trans_eq Real.sqrt_one
  exact hcs_L2.trans ((mul_le_mul hH_norm hψ_le1 (Real.sqrt_nonneg _) hB_nn).trans_eq (mul_one _))

private lemma exists_H1D_modes_all {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {C_rev : ℝ} (hCrev_nn : 0 ≤ C_rev)
    (hCrev_bd : ∀ u : H1D lo hi r, ‖u‖ ≤ C_rev * ∑ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖)
    {g : ℝ × ℝ → ℝ} {Ag : ℝ} (hAg : 0 ≤ Ag)
    (hgc : ContinuousOn g (univ ×ˢ symE lo hi)) (hghm : HmLeRaw (N : ℝ) lo hi r g Ag) :
    ∃ (u₀ : H1D lo hi r) (u v : ℕ → H1D lo hi r),
      (∀ y ∈ symE lo hi, H1D.derivRep lo hi r u₀ 0 y = cylMode0 N g y) ∧
      (∀ n ≥ 1, ∀ y ∈ symE lo hi,
        H1D.derivRep lo hi r (u n) 0 y = cylModeC N g n y ∧
        H1D.derivRep lo hi r (v n) 0 y = cylModeS N g n y) ∧
      ‖u₀‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(2 * π * N) ∧
      (∀ n ≥ 1, ‖u n‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(π * N) ∧
                ‖v n‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(π * N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨u₀', u', v', _, hu0_pt, huv_info, hi0_bd, _⟩ :=
    exists_H1D_modes_of_hmLeJ hN hlo hlt hAg hgc hghm
  have hrr : min r r = r := min_self r
  let Iincl := H1D.inclCLM hlo hlt (le_of_eq hrr.symm)
  let u₀ : H1D lo hi r := Iincl u₀'
  let u : ℕ → H1D lo hi r := fun n => Iincl (u' n)
  let v : ℕ → H1D lo hi r := fun n => Iincl (v' n)
  have hnorm_u0 : ‖u₀‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(2 * π * N) := by
    have h1 : ∀ j ≤ r, ‖H1D.derivL2CLM hlo hlt r j u₀‖ ≤ Ag / √(2 * π * N) := fun j hj => by
      rw [show H1D.derivL2CLM hlo hlt r j u₀ = H1D.derivL2CLM hlo hlt (min r r) j u₀' from
        H1D.derivL2CLM_inclCLM hlo hlt (le_of_eq hrr.symm) j hj u₀']
      obtain ⟨_, hle0⟩ := hi0_bd j (by simpa using hj)
      have htsum_nn : 0 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖ ^ 2 :=
        tsum_nonneg fun n => by split_ifs <;> positivity
      have hsq : (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min r r) j u₀'‖ ^ 2 ≤ Ag ^ 2 := by
        have : 0 ≤ (π * N) * ∑' n : ℕ, if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖ ^ 2 :=
          mul_nonneg (by positivity) htsum_nn
        linarith
      have hsq2 : ‖H1D.derivL2CLM hlo hlt (min r r) j u₀'‖ ^ 2 ≤ (Ag / √(2 * π * N)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]; linarith
      exact le_of_sq_le_sq hsq2 (by positivity)
    exact (hCrev_bd u₀).trans
      ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => h1 j.1 (Nat.lt_succ_iff.1 j.2)) hCrev_nn).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
  have hnorm_uv : ∀ n ≥ 1, ‖u n‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(π * N) ∧
      ‖v n‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Ag / √(π * N) := fun n hn => by
    have h1 : ∀ j ≤ r, ‖H1D.derivL2CLM hlo hlt r j (u n)‖ ≤ Ag / √(π * N) ∧
        ‖H1D.derivL2CLM hlo hlt r j (v n)‖ ≤ Ag / √(π * N) := fun j hj => by
      rw [show H1D.derivL2CLM hlo hlt r j (u n) = H1D.derivL2CLM hlo hlt (min r r) j (u' n) from
            H1D.derivL2CLM_inclCLM hlo hlt (le_of_eq hrr.symm) j hj (u' n),
          show H1D.derivL2CLM hlo hlt r j (v n) = H1D.derivL2CLM hlo hlt (min r r) j (v' n) from
            H1D.derivL2CLM_inclCLM hlo hlt (le_of_eq hrr.symm) j hj (v' n)]
      obtain ⟨hs0, hle0⟩ := hi0_bd j (by simpa using hj)
      have hterm : ‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖ ^ 2 ≤
          ∑' k : ℕ, if k = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min r r) j (u' k)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min r r) j (v' k)‖ ^ 2 := by
        have := hs0.le_tsum n (fun k _ => by split_ifs <;> positivity)
        simpa [show n ≠ 0 by omega] using this
      have hsq : (π * N) * (‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖ ^ 2) ≤ Ag ^ 2 := by
        have hu0_nn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min r r) j u₀'‖ ^ 2 := by positivity
        have h2 := mul_le_mul_of_nonneg_left hterm (by positivity : (0 : ℝ) ≤ π * N)
        linarith
      constructor
      · have : ‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖ ^ 2 ≤ (Ag / √(π * N)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ π * N) (sq_nonneg ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖)]
        exact le_of_sq_le_sq this (by positivity)
      · have : ‖H1D.derivL2CLM hlo hlt (min r r) j (v' n)‖ ^ 2 ≤ (Ag / √(π * N)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ π * N) (sq_nonneg ‖H1D.derivL2CLM hlo hlt (min r r) j (u' n)‖)]
        exact le_of_sq_le_sq this (by positivity)
    exact ⟨(hCrev_bd (u n)).trans
        ((mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => (h1 j.1 (Nat.lt_succ_iff.1 j.2)).1) hCrev_nn).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring)),
      (hCrev_bd (v n)).trans
        ((mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => (h1 j.1 (Nat.lt_succ_iff.1 j.2)).2) hCrev_nn).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring))⟩
  refine ⟨u₀, u, v, ?_, ?_, hnorm_u0, hnorm_uv⟩
  · intro y hy
    rw [(H1D.inclCLM_derivRep hlo hlt (le_of_eq hrr.symm) u₀' 0 (Nat.zero_le _)).2 (by omega) y hy]
    exact hu0_pt (by omega) y hy
  · intro n hn y hy
    rw [(H1D.inclCLM_derivRep hlo hlt (le_of_eq hrr.symm) (u' n) 0 (Nat.zero_le _)).2 (by omega) y hy,
        (H1D.inclCLM_derivRep hlo hlt (le_of_eq hrr.symm) (v' n) 0 (Nat.zero_le _)).2 (by omega) y hy]
    exact (huv_info n hn).2.2 (by omega) y hy

/-- **`LowFreq + MildSol → HmContOn`:** any low-frequency mild solution of
`f_s = flatL (lam s) (B s) f + F` with `f, F` uniformly bounded in `HmLeRaw r` (`r ≥ 4`)
and `lam, B` continuous on `Icc s₀ s_e` is Lipschitz — hence `HmContOn` — in `H^r`! -/
theorem hmContOn_of_mildSol_lowFreq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 4 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e)) (hB_cont : ContinuousOn B (Icc s₀ s_e))
    (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {f F : ℝ → ℝ × ℝ → ℝ} {Af AF : ℝ} (hAf : 0 ≤ Af) (hAF : 0 ≤ AF)
    (hf_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (f s))
    (hf_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (f s) (univ ×ˢ S.P.E))
    (hf_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (f s) Af)
    (hf_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => f s q) (volume.restrict (Icc s₀ s_e)))
    (hf_low : ∀ s ∈ Icc s₀ s_e, LowFreq N S.P (f s))
    (hF_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (F s))
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (hF_low : ∀ s ∈ Icc s₀ s_e, LowFreq N S.P (F s))
    (hmild : MildSol S.P (Icc s₀ s_e) (fun s u p => flatL ϱ S.P (lam s) (B s) u p + F s p) f) :
    ∀ s₁ ∈ Icc s₀ s_e, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc s₀ s_e, |s - s₁| < δ →
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => f s p - f s₁ p) ε := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  -- Compactness bounds on `lam` and `|B|` on `Icc s₀ s_e`
  have hI_ne : (Icc s₀ s_e).Nonempty := ⟨s₀, left_mem_Icc.2 hs⟩
  obtain ⟨s_lam_max, hs_lm, hlam_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hlam_cont
  obtain ⟨s_B_max, hs_Bm, hB_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hB_cont.abs
  set M_lam : ℝ := lam s_lam_max + 1
  set M_B : ℝ := |B s_B_max| + 1
  have hMlam_pos : 0 < M_lam := by have := hlam_pos s_lam_max hs_lm; linarith
  have hMB_pos : 0 < M_B := by positivity
  -- Smooth `C^r` bounds for `S.U`, `y ↦ y`, `S.P.p` on `S.P.E`
  have hp_cd : ContDiff ℝ ∞ S.P.p := profileP_contDiff hS.strip
  have hp_z : ∀ y, y ∉ Ioo (-S.P.hi) (-S.P.lo) ∪ Ioo S.P.lo S.P.hi → S.P.p y = 0 := profileP_zero_outside hS.strip
  obtain ⟨C_rev, hCrev_nn, hCrev_bd⟩ := H1D.norm_le_sum_derivL2 hlo hlt r
  set C_d : ℝ := ∑ k ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r k‖
  have hCd_nn : 0 ≤ C_d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Modewise `H1D r` lifts for `f σ` and `F σ` (`σ ∈ Icc s₀ s_e`)
  have hmode_f := fun σ (hσ : σ ∈ Icc s₀ s_e) =>
    exists_H1D_modes_all hlo hlt hN (by omega) hCrev_nn hCrev_bd hAf (hf_cont σ hσ) (hf_hm σ hσ)
  have hmode_F := fun σ (hσ : σ ∈ Icc s₀ s_e) =>
    exists_H1D_modes_all hlo hlt hN (by omega) hCrev_nn hCrev_bd hAF (hF_cont σ hσ) (hF_hm σ hσ)
  -- Define `H1D r`-valued RHS modes `g0 σ`, `gC n σ`, `gS n σ` on `Icc s₀ s_e` (`1 ≤ n ≤ 3N/2`)!
  let g0 : ℝ → H1D S.P.lo S.P.hi r := fun σ =>
    if hσ : σ ∈ Icc s₀ s_e then (hmode_F σ hσ).choose else 0
  let gC : ℕ → ℝ → H1D S.P.lo S.P.hi r := fun n σ =>
    if hσ : σ ∈ Icc s₀ s_e then
      if hn : 1 ≤ n then
        -((lam σ * (n : ℝ) / N) • graphOpSingle hS r
            (div_pos (mul_pos (hlam_pos σ hσ) (Nat.cast_pos (α := ℝ) (n := n) |>.2 (by omega))) hNpos)
            (B σ) ((hmode_f σ hσ).choose_spec.choose_spec.choose n)) +
          (hmode_F σ hσ).choose_spec.choose n
      else 0
    else 0
  let gS : ℕ → ℝ → H1D S.P.lo S.P.hi r := fun n σ =>
    if hσ : σ ∈ Icc s₀ s_e then
      if hn : 1 ≤ n then
        ((lam σ * (n : ℝ) / N) • graphOpSingle hS r
            (div_pos (mul_pos (hlam_pos σ hσ) (Nat.cast_pos (α := ℝ) (n := n) |>.2 (by omega))) hNpos)
            (B σ) ((hmode_f σ hσ).choose_spec.choose n)) +
          (hmode_F σ hσ).choose_spec.choose_spec.choose n
      else 0
    else 0
  -- Uniform norm bound `M_g` on `g0`, `gC n`, `gS n` for `1 ≤ n ≤ 3N/2` and `σ ∈ Icc s₀ s_e`!
  have hU_cd : ContDiff ℝ ∞ S.U := by rw [hS.hU]; exact stripU_contDiff hS.strip
  set L_U : H1D S.P.lo S.P.hi r →L[ℝ] H1D S.P.lo S.P.hi r := H1D.mulSmoothCLM hlo hlt r S.U hU_cd
  set L_id : H1D S.P.lo S.P.hi r →L[ℝ] H1D S.P.lo S.P.hi r := H1D.mulSmoothCLM hlo hlt r (fun t : ℝ => t) contDiff_id
  obtain ⟨C_gk, hCgk_nn, hCgk_bd⟩ := gkerConvH1D_opNorm_le hlo hlt r S.P.p hp_cd hp_z
  have hmul_UB_eq : ∀ (B_v : ℝ) (w : H1D S.P.lo S.P.hi r),
      H1D.mulSmoothCLM hlo hlt r (S.UB B_v) (stripUB_contDiff hS B_v) w = L_U w + B_v • L_id w := fun B_v w => by
    refine H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_
    have hm0 : ∀ (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a),
        H1D.derivRep S.P.lo S.P.hi r (H1D.mulSmoothCLM hlo hlt r a ha w) 0 y =
        a y * H1D.derivRep S.P.lo S.P.hi r w 0 y := fun a ha => by
      simpa using (H1D.mulSmoothCLM_derivRep hlo hlt r a ha w 0 (Nat.zero_le _)).2 (by omega) y hy
    rw [H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hy,
      H1D.derivRep_smul_pt hlo r B_v _ (by omega) hy,
      hm0 (S.UB B_v) (stripUB_contDiff hS B_v), hm0 S.U hU_cd, hm0 (fun t => t) contDiff_id]
    simp only [Shear.UB]; ring
  set C_op : ℝ := ‖L_U‖ + ‖L_id‖ + C_gk + 1
  have hCop_pos : 0 < C_op := by dsimp [C_op]; positivity
  have hOp_bd : ∀ (κ B_v : ℝ) (hκ : 0 < κ) (w : H1D S.P.lo S.P.hi r),
      ‖κ • graphOpSingle hS r hκ B_v w‖ ≤ C_op * (κ + 1) * (1 + |B_v|) * ‖w‖ := fun κ B_v hκ w => by
    have hsp : κ • graphOpSingle hS r hκ B_v w =
        κ • (L_U w + B_v • L_id w) - κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd w := by
      change κ • (H1D.mulSmoothCLM hlo hlt r (S.UB B_v) (stripUB_contDiff hS B_v) w -
        gkerConvH1D hlo hlt r hκ S.P.p hp_cd w) = _
      rw [hmul_UB_eq B_v w, smul_sub]
    rw [hsp]
    have h1 : ‖κ • (L_U w + B_v • L_id w)‖ ≤ κ * (‖L_U‖ + |B_v| * ‖L_id‖) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      calc κ * ‖L_U w + B_v • L_id w‖
          ≤ κ * (‖L_U w‖ + ‖B_v • L_id w‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hκ.le
        _ ≤ κ * (‖L_U‖ * ‖w‖ + |B_v| * (‖L_id‖ * ‖w‖)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (L_U.le_opNorm w) ?_) hκ.le
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (L_id.le_opNorm w) (abs_nonneg _)
        _ = κ * (‖L_U‖ + |B_v| * ‖L_id‖) * ‖w‖ := by ring
    have h2 : ‖κ • gkerConvH1D hlo hlt r hκ S.P.p hp_cd w‖ ≤ C_gk * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      calc κ * ‖gkerConvH1D hlo hlt r hκ S.P.p hp_cd w‖
          ≤ κ * (‖gkerConvH1D hlo hlt r hκ S.P.p hp_cd‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((gkerConvH1D hlo hlt r hκ S.P.p hp_cd).le_opNorm w) hκ.le
        _ ≤ κ * (C_gk * κ⁻¹ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCgk_bd hκ) (norm_nonneg _)) hκ.le
        _ = C_gk * ‖w‖ := by field_simp [hκ.ne']
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hcoeff : κ * (‖L_U‖ + |B_v| * ‖L_id‖) + C_gk ≤ C_op * (κ + 1) * (1 + |B_v|) := by
      dsimp [C_op]
      nlinarith [norm_nonneg L_U, norm_nonneg L_id, abs_nonneg B_v, hCgk_nn,
        mul_nonneg hκ.le (abs_nonneg B_v), mul_nonneg (norm_nonneg L_U) (abs_nonneg B_v),
        mul_nonneg (norm_nonneg L_id) (abs_nonneg B_v), mul_nonneg hCgk_nn (abs_nonneg B_v)]
    calc κ * (‖L_U‖ + |B_v| * ‖L_id‖) * ‖w‖ + C_gk * ‖w‖
        = (κ * (‖L_U‖ + |B_v| * ‖L_id‖) + C_gk) * ‖w‖ := by ring
      _ ≤ C_op * (κ + 1) * (1 + |B_v|) * ‖w‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  set M_g : ℝ := C_op * (M_lam * (3 / 2 : ℝ) + 1) * (1 + M_B) * (C_rev * ((r + 1 : ℕ) : ℝ) * Af / √(π * N)) +
    C_rev * ((r + 1 : ℕ) : ℝ) * AF / √(π * N) + C_rev * ((r + 1 : ℕ) : ℝ) * AF / √(2 * π * N) + 1
  have hMg_pos : 0 < M_g := by dsimp [M_g]; positivity
  -- Pointwise norm bounds on `g0`, `gC n`, `gS n` for `n ∈ Finset.range (3 * N / 2 + 1)`
  have hg0_bd : ∀ σ ∈ Icc s₀ s_e, ‖g0 σ‖ ≤ M_g := fun σ hσ => by
    simp only [g0, hσ, ↓reduceDIte]
    exact (hmode_F σ hσ).choose_spec.choose_spec.choose_spec.2.2.1.trans (by dsimp [M_g]; linarith [show 0 ≤ C_op * (M_lam * (3 / 2 : ℝ) + 1) * (1 + M_B) * (C_rev * ((r + 1 : ℕ) : ℝ) * Af / √(π * N)) by positivity, show 0 ≤ C_rev * ((r + 1 : ℕ) : ℝ) * AF / √(π * N) by positivity])
  have hgCS_bd : ∀ n ∈ Finset.range (3 * N / 2 + 1), 1 ≤ n → ∀ σ ∈ Icc s₀ s_e,
      ‖gC n σ‖ ≤ M_g ∧ ‖gS n σ‖ ≤ M_g := fun n hn hn1 σ hσ => by
    have hn_le : (n : ℝ) / N ≤ 3 / 2 := by
      have h2n : 2 * n ≤ 3 * N := by have := Finset.mem_range.1 hn; omega
      have h2n' : (2 : ℝ) * (n : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
      rw [div_le_iff₀ hNpos]; linarith
    have hlam_le : lam σ ≤ M_lam := (hlam_max hσ).trans (by dsimp [M_lam]; linarith)
    have hB_le : |B σ| ≤ M_B := (hB_max hσ).trans (by dsimp [M_B]; linarith)
    have hκ_le : lam σ * (n : ℝ) / N ≤ M_lam * (3 / 2 : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul hlam_le hn_le (by positivity) hMlam_pos.le
    have hκ : 0 < lam σ * (n : ℝ) / N := div_pos (mul_pos (hlam_pos σ hσ) (Nat.cast_pos.2 (by omega))) hNpos
    have hOp_n : ∀ w : H1D S.P.lo S.P.hi r, ‖w‖ ≤ C_rev * ((r + 1 : ℕ) : ℝ) * Af / √(π * N) →
        ‖(lam σ * (n : ℝ) / N) • graphOpSingle hS r hκ (B σ) w‖ ≤
          C_op * (M_lam * (3 / 2 : ℝ) + 1) * (1 + M_B) * (C_rev * ((r + 1 : ℕ) : ℝ) * Af / √(π * N)) := fun w hw =>
      (hOp_bd _ (B σ) hκ w).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCop_pos.le)
        (by linarith) (by positivity) (by positivity)) hw (norm_nonneg _) (by positivity))
    have hfv := ((hmode_f σ hσ).choose_spec.choose_spec.choose_spec.2.2.2 n hn1)
    have hFv := ((hmode_F σ hσ).choose_spec.choose_spec.choose_spec.2.2.2 n hn1)
    constructor
    · simp only [gC, hσ, hn1, ↓reduceDIte]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have h1 := hOp_n _ hfv.2
      have h2 := hFv.1
      exact (add_le_add h1 h2).trans (by dsimp only [M_g]; linarith [show 0 ≤ C_rev * ((r + 1 : ℕ) : ℝ) * AF / √(2 * π * N) by positivity])
    · simp only [gS, hσ, hn1, ↓reduceDIte]
      refine (norm_add_le _ _).trans ?_
      have h1 := hOp_n _ hfv.1
      have h2 := hFv.2
      exact (add_le_add h1 h2).trans (by dsimp only [M_g]; linarith [show 0 ≤ C_rev * ((r + 1 : ℕ) : ℝ) * AF / √(2 * π * N) by positivity])
  -- Pointwise identities `H1D.derivRep (g0/gC/gS σ) 0 y` and `AEStronglyMeasurable` in `H1D r`!
  have hg0_pt : ∀ σ ∈ Icc s₀ s_e, ∀ y ∈ S.P.E, H1D.derivRep S.P.lo S.P.hi r (g0 σ) 0 y = cylMode0 N (F σ) y := fun σ hσ y hy => by
    simp only [g0, hσ, ↓reduceDIte]; exact (hmode_F σ hσ).choose_spec.choose_spec.choose_spec.1 y hy
  have hgCS_pt : ∀ n ≥ 1, ∀ σ ∈ Icc s₀ s_e, ∀ y ∈ S.P.E,
      H1D.derivRep S.P.lo S.P.hi r (gC n σ) 0 y =
        (lam σ * (n : ℝ) / N) * (-S.UB (B σ) y * cylModeS N (f σ) n y +
          ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * cylModeS N (f σ) n y')) +
        cylModeC N (F σ) n y ∧
      H1D.derivRep S.P.lo S.P.hi r (gS n σ) 0 y =
        (lam σ * (n : ℝ) / N) * (S.UB (B σ) y * cylModeC N (f σ) n y -
          ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * cylModeC N (f σ) n y')) +
        cylModeS N (F σ) n y := fun n hn1 σ hσ y hy => by
    have hκ : 0 < lam σ * (n : ℝ) / N := div_pos (mul_pos (hlam_pos σ hσ) (Nat.cast_pos.2 (by omega))) hNpos
    have hgs_pt : ∀ (w : H1D S.P.lo S.P.hi r) (fw : ℝ → ℝ),
        (∀ y' ∈ S.P.E, H1D.derivRep S.P.lo S.P.hi r w 0 y' = fw y') →
        H1D.derivRep S.P.lo S.P.hi r (graphOpSingle hS r hκ (B σ) w) 0 y =
          S.UB (B σ) y * fw y - ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * fw y') := fun w fw hfw => by
      have h1 : graphOpSingle hS r hκ (B σ) w =
          H1D.mulSmoothCLM hlo hlt r (S.UB (B σ)) (stripUB_contDiff hS (B σ)) w +
          (-1 : ℝ) • gkerConvH1D hlo hlt r hκ S.P.p hp_cd w := by
        change H1D.mulSmoothCLM hlo hlt r (S.UB (B σ)) (stripUB_contDiff hS (B σ)) w -
          gkerConvH1D hlo hlt r hκ S.P.p hp_cd w = _; simp [sub_eq_add_neg]
      rw [h1, H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hy,
        H1D.derivRep_smul_pt hlo r (-1) _ (by omega) hy]
      have hm1 := (H1D.mulSmoothCLM_derivRep hlo hlt r (S.UB (B σ)) (stripUB_contDiff hS (B σ)) w 0 (Nat.zero_le _)).2 (by omega) y hy
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        iteratedDeriv_zero] at hm1
      have hm2 := (gkerConvH1D_derivRep hlo hlt r hκ S.P.p hp_cd hp_z w 0 (Nat.zero_le _)).2 (by omega) y hy
      have hcongr : (∫ t in symE S.P.lo S.P.hi, gkerRaw (lam σ * (n : ℝ) / N) (y - t) *
          H1D.derivRep S.P.lo S.P.hi r (H1D.mulSmoothCLM hlo hlt r S.P.p hp_cd w) 0 t) =
          ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * fw y') := by
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun t ht => ?_
        have hpt_t := (H1D.mulSmoothCLM_derivRep hlo hlt r S.P.p hp_cd w 0 (Nat.zero_le _)).2 (by omega) t ht
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
          iteratedDeriv_zero] at hpt_t
        rw [hpt_t, hfw t ht]; rfl
      rw [hm1, hfw y hy, hm2, hcongr]; ring
    have hfv := (hmode_f σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1
    have hFv := (hmode_F σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1
    constructor
    · simp only [gC, hσ, hn1, ↓reduceDIte]
      rw [H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hy]
      have hneg : -((lam σ * (n : ℝ) / N) • graphOpSingle hS r hκ (B σ) ((hmode_f σ hσ).choose_spec.choose_spec.choose n)) =
          (-(lam σ * (n : ℝ) / N)) • graphOpSingle hS r hκ (B σ) ((hmode_f σ hσ).choose_spec.choose_spec.choose n) := by simp
      rw [hneg, H1D.derivRep_smul_pt hlo r _ _ (by omega) hy,
        hgs_pt _ (cylModeS N (f σ) n) (fun y' hy' => (hfv y' hy').2), (hFv y hy).1]; ring
    · simp only [gS, hσ, hn1, ↓reduceDIte]
      rw [H1D.derivRep_add_pt hlo hlt r _ _ (r := 0) (by omega) hy,
        H1D.derivRep_smul_pt hlo r _ _ (by omega) hy,
        hgs_pt _ (cylModeC N (f σ) n) (fun y' hy' => (hfv y' hy').1), (hFv y hy).2]
  -- Measurability of `g0`, `gC n`, `gS n` on `Icc s₀ s_e` via `aestronglyMeasurable_H1D_of_pointwise`!
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Icc s₀ s_e)) := by
    refine aestronglyMeasurable_H1D_of_pointwise hlo hlt (by omega) measurableSet_Icc fun y hy => ?_
    refine AEStronglyMeasurable.congr ?_ (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ; exact (hg0_pt σ hσ y hy).symm)
    unfold cylMode0
    exact (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N)
      measurableSet_Icc (fun σ hσ => (hF_cont σ hσ).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩)
      (fun x _ => hF_meas (x, y) hy)).const_mul _
  have hgCS_meas : ∀ n ≥ 1,
      AEStronglyMeasurable (gC n) (volume.restrict (Icc s₀ s_e)) ∧
      AEStronglyMeasurable (gS n) (volume.restrict (Icc s₀ s_e)) := fun n hn1 => by
    have hC_meas : ∀ (g_fn : ℝ → ℝ × ℝ → ℝ),
        (∀ σ ∈ Icc s₀ s_e, ContinuousOn (g_fn σ) (univ ×ˢ S.P.E)) →
        (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun σ => g_fn σ q) (volume.restrict (Icc s₀ s_e))) →
        ∀ y ∈ S.P.E, AEStronglyMeasurable (fun σ => cylModeC N (g_fn σ) n y) (volume.restrict (Icc s₀ s_e)) ∧
          AEStronglyMeasurable (fun σ => cylModeS N (g_fn σ) n y) (volume.restrict (Icc s₀ s_e)) := fun g_fn hgc hgm y hy => by
      refine ⟨?_, ?_⟩
      · unfold cylModeC
        exact (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N)
          measurableSet_Icc (fun σ hσ => ((hgc σ hσ).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (by fun_prop : Continuous _).continuousOn)
          (fun x _ => (hgm (x, y) hy).mul aestronglyMeasurable_const)).const_mul _
      · unfold cylModeS
        exact (aestronglyMeasurable_intervalIntegral_of_caratheodory (by positivity : (0 : ℝ) ≤ 2 * π * N)
          measurableSet_Icc (fun σ hσ => ((hgc σ hσ).comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy⟩).mul
            (by fun_prop : Continuous _).continuousOn)
          (fun x _ => (hgm (x, y) hy).mul aestronglyMeasurable_const)).const_mul _
    -- Convolution `σ ↦ ∫ y' in S.P.E, gker (lam σ * n / N) (y - y') * (S.P.p y' * mode σ y')` is measurable via
    -- `aestronglyMeasurable_intervalIntegral_of_caratheodory` on `Icc (-hi) (-lo)` and `Icc lo hi`?
    -- Wait: `gker κ (y - y')` has a log singularity at `y' = y`! Instead, use `gkerRaw` = pointwise limit of bounded cutoffs
    -- `min (gker κ (y - y')) M`? EVEN SIMPLER: `gker` is continuous away from `y' = y`, AND on `Icc s₀ s_e`,
    -- `f σ` is a finite sum of modes, and `σ ↦ (hmode_f σ).u n : ℝ → H1D r` is `AEStronglyMeasurable` by
    -- `aestronglyMeasurable_H1D_of_pointwise`! AND `κ ↦ gkerConvH1D κ` is CONTINUOUS in `κ > 0` in operator norm
    -- (`derivL2_kappa_gkerConv_sub_le` from `EarlyAllHigh3.lean`!!)!
    -- Let's use `H1D`-valued measurability directly — ZERO Carathéodory on singular kernels!!
    let u_f : ℝ → H1D S.P.lo S.P.hi r := fun σ =>
      if hσ : σ ∈ Icc s₀ s_e then (hmode_f σ hσ).choose_spec.choose n else 0
    let v_f : ℝ → H1D S.P.lo S.P.hi r := fun σ =>
      if hσ : σ ∈ Icc s₀ s_e then (hmode_f σ hσ).choose_spec.choose_spec.choose n else 0
    let u_F : ℝ → H1D S.P.lo S.P.hi r := fun σ =>
      if hσ : σ ∈ Icc s₀ s_e then (hmode_F σ hσ).choose_spec.choose n else 0
    let v_F : ℝ → H1D S.P.lo S.P.hi r := fun σ =>
      if hσ : σ ∈ Icc s₀ s_e then (hmode_F σ hσ).choose_spec.choose_spec.choose n else 0
    have huf_m : AEStronglyMeasurable u_f (volume.restrict (Icc s₀ s_e)) :=
      aestronglyMeasurable_H1D_of_pointwise hlo hlt (by omega) measurableSet_Icc fun y hy =>
        (hC_meas f hf_cont hf_meas y hy).1.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
          simp only [u_f, hσ, ↓reduceDIte]; exact ((hmode_f σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1 y hy).1.symm)
    have hvf_m : AEStronglyMeasurable v_f (volume.restrict (Icc s₀ s_e)) :=
      aestronglyMeasurable_H1D_of_pointwise hlo hlt (by omega) measurableSet_Icc fun y hy =>
        (hC_meas f hf_cont hf_meas y hy).2.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
          simp only [v_f, hσ, ↓reduceDIte]; exact ((hmode_f σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1 y hy).2.symm)
    have huF_m : AEStronglyMeasurable u_F (volume.restrict (Icc s₀ s_e)) :=
      aestronglyMeasurable_H1D_of_pointwise hlo hlt (by omega) measurableSet_Icc fun y hy =>
        (hC_meas F hF_cont hF_meas y hy).1.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
          simp only [u_F, hσ, ↓reduceDIte]; exact ((hmode_F σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1 y hy).1.symm)
    have hvF_m : AEStronglyMeasurable v_F (volume.restrict (Icc s₀ s_e)) :=
      aestronglyMeasurable_H1D_of_pointwise hlo hlt (by omega) measurableSet_Icc fun y hy =>
        (hC_meas F hF_cont hF_meas y hy).2.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
          simp only [v_F, hσ, ↓reduceDIte]; exact ((hmode_F σ hσ).choose_spec.choose_spec.choose_spec.2.1 n hn1 y hy).2.symm)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos (α := ℝ).2 (by omega)
    have hOp_cont : ContinuousOn (fun σ : ℝ =>
        if h : 0 < lam σ then
          (lam σ * (n : ℝ) / N) • graphOpSingle hS r (div_pos (mul_pos h hn_pos) hNpos) (B σ)
        else 0) (Icc s₀ s_e) := by
      have h1 : ContinuousOn (fun σ => (lam σ * (n : ℝ) / N) • L_U + (lam σ * (n : ℝ) / N * B σ) • L_id) (Icc s₀ s_e) :=
        (((hlam_cont.mul continuousOn_const).div_const _).smul continuousOn_const).add
          ((((hlam_cont.mul continuousOn_const).div_const _).mul hB_cont).smul continuousOn_const)
      have hgk_cont : ContinuousOn (fun σ =>
          if h : 0 < lam σ * (n : ℝ) / N then
            gkerConvH1D hlo hlt r h S.P.p hp_cd
          else 0) (Icc s₀ s_e) :=
        gkerConvH1D_continuousOn hlo hlt r S.P.p hp_cd hp_z
          ((hlam_cont.mul continuousOn_const).div_const _)
          (fun σ hσ => div_pos (mul_pos (hlam_pos σ hσ) hn_pos) hNpos)
      have h2 : ContinuousOn (fun σ =>
          if h : 0 < lam σ then
            (lam σ * (n : ℝ) / N) • gkerConvH1D hlo hlt r (div_pos (mul_pos h hn_pos) hNpos) S.P.p hp_cd
          else 0) (Icc s₀ s_e) := by
        have hsc : ContinuousOn (fun σ => lam σ * (n : ℝ) / N) (Icc s₀ s_e) :=
          (hlam_cont.mul continuousOn_const).div_const (N : ℝ)
        refine (hsc.smul hgk_cont).congr fun σ hσ => ?_
        have hκ1 : 0 < lam σ * (n : ℝ) / N := div_pos (mul_pos (hlam_pos σ hσ) hn_pos) hNpos
        change (if h : 0 < lam σ then (lam σ * (n : ℝ) / N) • gkerConvH1D hlo hlt r (div_pos (mul_pos h hn_pos) hNpos) S.P.p hp_cd else 0) =
          (lam σ * (n : ℝ) / N) • (if h : 0 < lam σ * (n : ℝ) / N then gkerConvH1D hlo hlt r h S.P.p hp_cd else 0)
        simp only [hlam_pos σ hσ, hκ1, ↓reduceDIte]
      refine (h1.sub h2).congr fun σ hσ => ?_
      rw [Pi.sub_apply]
      simp only [hlam_pos σ hσ, ↓reduceDIte]
      refine ContinuousLinearMap.ext fun w => ?_
      have hκ1 : 0 < lam σ * (n : ℝ) / N := div_pos (mul_pos (hlam_pos σ hσ) hn_pos) hNpos
      have hsub_op : ((lam σ * (n : ℝ) / N) • graphOpSingle hS r hκ1 (B σ)) w =
          (lam σ * (n : ℝ) / N) • (L_U w + (B σ) • L_id w) -
          (lam σ * (n : ℝ) / N) • gkerConvH1D hlo hlt r hκ1 S.P.p hp_cd w := by
        change (lam σ * (n : ℝ) / N) • (H1D.mulSmoothCLM hlo hlt r (S.UB (B σ)) (stripUB_contDiff hS (B σ)) w -
          gkerConvH1D hlo hlt r hκ1 S.P.p hp_cd w) = _
        rw [hmul_UB_eq (B σ) w, smul_sub]
      change ((lam σ * (n : ℝ) / N) • graphOpSingle hS r hκ1 (B σ)) w =
        ((lam σ * (n : ℝ) / N) • L_U w + (lam σ * (n : ℝ) / N * B σ) • L_id w) -
        (lam σ * (n : ℝ) / N) • gkerConvH1D hlo hlt r hκ1 S.P.p hp_cd w
      rw [hsub_op, smul_add, smul_smul]
    have hOp_meas : AEStronglyMeasurable (fun σ : ℝ =>
        if h : 0 < lam σ then
          (lam σ * (n : ℝ) / N) • graphOpSingle hS r (div_pos (mul_pos h hn_pos) hNpos) (B σ)
        else 0) (volume.restrict (Icc s₀ s_e)) :=
      hOp_cont.aestronglyMeasurable measurableSet_Icc
    have hclm_app : ∀ (v : ℝ → H1D S.P.lo S.P.hi r), AEStronglyMeasurable v (volume.restrict (Icc s₀ s_e)) →
        AEStronglyMeasurable (fun σ =>
          (if h : 0 < lam σ then
            (lam σ * (n : ℝ) / N) • graphOpSingle hS r (div_pos (mul_pos h hn_pos) hNpos) (B σ)
          else 0) (v σ)) (volume.restrict (Icc s₀ s_e)) := fun v hv =>
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hOp_meas.prodMk hv)
    constructor
    · refine ((hclm_app v_f hvf_m).neg.add huF_m).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
      dsimp only [Pi.add_apply, Pi.neg_apply, gC, v_f, u_F]
      simp only [hσ, hn1, hlam_pos σ hσ, ↓reduceDIte]; rfl
    · refine ((hclm_app u_f huf_m).add hvF_m).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
      dsimp only [Pi.add_apply, gS, u_f, v_F]
      simp only [hσ, hn1, hlam_pos σ hσ, ↓reduceDIte]; rfl
  -- For any `s₁, s ∈ Icc s₀ s_e`, express `f s - f s₁` as a finite trig sum of `H1D r` Bochner integrals!
  have hI_lip : ∀ s₁ ∈ Icc s₀ s_e, ∀ s ∈ Icc s₀ s_e,
      HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun p => f s p - f s₁ p)
        (((3 * N / 2 + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (C_d * (3 / 2 : ℝ) ^ r * √(2 * π * N) * (2 * M_g * |s - s₁|)))) := by
    intro s₁ hs₁ s hs₂
    have huIcc_sub : uIcc s₁ s ⊆ Icc s₀ s_e := by
      intro σ hσ; rw [Set.mem_uIcc] at hσ
      rcases hσ with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨hs₁.1.trans a, b.trans hs₂.2⟩
      · exact ⟨hs₂.1.trans a, b.trans hs₁.2⟩
    have hint_g0 : IntervalIntegrable g0 volume s₁ s :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_g))
        (hg0_meas.mono_measure (Measure.restrict_mono (Set.uIoc_subset_uIcc.trans huIcc_sub) le_rfl))
        (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with σ hσ
          exact hg0_bd σ (huIcc_sub (Set.uIoc_subset_uIcc hσ)))
    have hint_gCS : ∀ n ∈ Finset.range (3 * N / 2 + 1), 1 ≤ n →
        IntervalIntegrable (gC n) volume s₁ s ∧ IntervalIntegrable (gS n) volume s₁ s := fun n hn hn1 => by
      have hm := hgCS_meas n hn1
      refine ⟨?_, ?_⟩
      · exact (intervalIntegrable_const (c := M_g)).mono_fun'
          (hm.1.mono_measure (Measure.restrict_mono (Set.uIoc_subset_uIcc.trans huIcc_sub) le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with σ hσ
              exact (hgCS_bd n hn hn1 σ (huIcc_sub (Set.uIoc_subset_uIcc hσ))).1)
      · exact (intervalIntegrable_const (c := M_g)).mono_fun'
          (hm.2.mono_measure (Measure.restrict_mono (Set.uIoc_subset_uIcc.trans huIcc_sub) le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with σ hσ
              exact (hgCS_bd n hn hn1 σ (huIcc_sub (Set.uIoc_subset_uIcc hσ))).2)
    set I0 : H1D S.P.lo S.P.hi r := ∫ σ in s₁..s, g0 σ
    set IC : ℕ → H1D S.P.lo S.P.hi r := fun n => ∫ σ in s₁..s, gC n σ
    set IS : ℕ → H1D S.P.lo S.P.hi r := fun n => ∫ σ in s₁..s, gS n σ
    have hI0_bd : ‖I0‖ ≤ M_g * |s - s₁| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => hg0_bd σ (huIcc_sub (Set.uIoc_subset_uIcc hσ))
    have hICS_bd : ∀ n ∈ Finset.range (3 * N / 2 + 1), 1 ≤ n →
        ‖IC n‖ ≤ M_g * |s - s₁| ∧ ‖IS n‖ ≤ M_g * |s - s₁| := fun n hn hn1 =>
      ⟨intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ =>
          (hgCS_bd n hn hn1 σ (huIcc_sub (Set.uIoc_subset_uIcc hσ))).1,
       intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ =>
          (hgCS_bd n hn hn1 σ (huIcc_sub (Set.uIoc_subset_uIcc hσ))).2⟩
    -- Pointwise identity on `univ ×ˢ S.P.E`: `f s q - f s₁ q = ∑_{n=0}^{3N/2} mode_n(q)`!
    have hpt_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E,
        f s q - f s₁ q =
          ∑ n ∈ Finset.range (3 * N / 2 + 1),
            if n = 0 then H1D.derivRep S.P.lo S.P.hi r I0 0 q.2 * cos ((0 : ℕ) * q.1 / N) +
                H1D.derivRep S.P.lo S.P.hi r 0 0 q.2 * sin ((0 : ℕ) * q.1 / N)
            else H1D.derivRep S.P.lo S.P.hi r (IC n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
                 H1D.derivRep S.P.lo S.P.hi r (IS n) 0 q.2 * sin ((n : ℝ) * q.1 / N) := by
      intro q hq
      have hm_q := (hmild s₁ hs₁ s hs₂ q hq.2).2
      rw [hm_q]
      -- Expand `flatL (f σ) q + F σ q` as the exact finite sum over `Finset.range (3 * N / 2 + 1)`!
      have hintegrand : ∀ σ ∈ uIcc s₁ s,
          flatL ϱ S.P (lam σ) (B σ) (f σ) q + F σ q =
          ∑ n ∈ Finset.range (3 * N / 2 + 1),
            if n = 0 then H1D.derivRep S.P.lo S.P.hi r (g0 σ) 0 q.2 * cos ((0 : ℕ) * q.1 / N) +
                H1D.derivRep S.P.lo S.P.hi r 0 0 q.2 * sin ((0 : ℕ) * q.1 / N)
            else H1D.derivRep S.P.lo S.P.hi r (gC n σ) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
                 H1D.derivRep S.P.lo S.P.hi r (gS n σ) 0 q.2 * sin ((n : ℝ) * q.1 / N) := by
        intro σ hσ_u
        have hσ := huIcc_sub hσ_u
        have hF_eq : F σ q = projL N (F σ) q :=
          ((projLH_freq_and_idem hS.strip hN (by omega : 2 ≤ r) hAF (hF_per σ hσ) (hF_cont σ hσ)
            (hF_hm σ hσ)).2.2.1 (hF_low σ hσ) q hq).1.symm
        have hfl_eq : flatL ϱ S.P (lam σ) (B σ) (f σ) q =
            ∑ n ∈ Finset.range (3 * N / 2 + 1), if n = 0 then (0 : ℝ) else
              (((lam σ * (n : ℝ) / N) * (-S.UB (B σ) q.2 * cylModeS N (f σ) n q.2 +
                  ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (f σ) n y'))) *
                  cos ((n : ℝ) * q.1 / N) +
               ((lam σ * (n : ℝ) / N) * (S.UB (B σ) q.2 * cylModeC N (f σ) n q.2 -
                  ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (f σ) n y'))) *
                  sin ((n : ℝ) * q.1 / N)) := by
          rw [flatL_eq_tsum_of_hm4 ϱ hS hN (hlam_pos σ hσ) (B σ) hAf (hf_per σ hσ) (hf_cont σ hσ)
            (hmLeRaw_mono_order hr (hf_hm σ hσ)) hq.2]
          refine tsum_eq_sum fun n hn => ?_
          have hgt : 3 * N < 2 * n := by
            have : ¬ n < 3 * N / 2 + 1 := fun h => hn (Finset.mem_range.2 h); omega
          have hn0 : n ≠ 0 := by omega
          simp only [hn0, ↓reduceIte]
          have h0 : ∀ y' ∈ S.P.E, cylModeC N (f σ) n y' = 0 ∧ cylModeS N (f σ) n y' = 0 :=
            fun y' hy' => hf_low σ hσ n hgt y' hy'
          rw [(h0 q.2 hq.2).1, (h0 q.2 hq.2).2]
          have hi1 : (∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (f σ) n y')) = 0 := by
            calc ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (f σ) n y')
                = ∫ _y' in S.P.E, (0 : ℝ) := setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => by
                    rw [(h0 y' hy').2, mul_zero, mul_zero]
              _ = 0 := by simp
          have hi2 : (∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (f σ) n y')) = 0 := by
            calc ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (f σ) n y')
                = ∫ _y' in S.P.E, (0 : ℝ) := setIntegral_congr_fun (measurableSet_symE hlo) fun y' hy' => by
                    rw [(h0 y' hy').1, mul_zero, mul_zero]
              _ = 0 := by simp
          rw [hi1, hi2]; ring
        rw [hF_eq, projL_eq_finset_sum hN, hfl_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, cos_zero, sin_zero, mul_one, mul_zero,
            zero_add, add_zero]
          exact (hg0_pt σ hσ q.2 hq.2).symm
        · simp only [hn0, ↓reduceIte]
          have hpt := hgCS_pt n (Nat.pos_of_ne_zero hn0) σ hσ q.2 hq.2
          rw [hpt.1, hpt.2]; ring
      rw [intervalIntegral.integral_congr hintegrand]
      have hterm_int : ∀ n ∈ Finset.range (3 * N / 2 + 1),
          IntervalIntegrable (fun σ =>
            if n = 0 then H1D.derivRep S.P.lo S.P.hi r (g0 σ) 0 q.2 * cos ((0 : ℕ) * q.1 / N) +
                H1D.derivRep S.P.lo S.P.hi r 0 0 q.2 * sin ((0 : ℕ) * q.1 / N)
            else H1D.derivRep S.P.lo S.P.hi r (gC n σ) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
                 H1D.derivRep S.P.lo S.P.hi r (gS n σ) 0 q.2 * sin ((n : ℝ) * q.1 / N)) volume s₁ s := fun n hn => by
        set ev := H1D.evalCLM hlo hlt r 0 (by omega) q.2 hq.2
        by_cases hn0 : n = 0
        · simp only [hn0, ↓reduceIte]
          have h1 : IntervalIntegrable (fun σ => ev (g0 σ)) volume s₁ s :=
            ⟨ev.integrable_comp hint_g0.1, ev.integrable_comp hint_g0.2⟩
          exact (h1.mul_const _).add intervalIntegrable_const
        · simp only [hn0, ↓reduceIte]
          have hCS := hint_gCS n hn (Nat.pos_of_ne_zero hn0)
          have h1 : IntervalIntegrable (fun σ => ev (gC n σ)) volume s₁ s :=
            ⟨ev.integrable_comp hCS.1.1, ev.integrable_comp hCS.1.2⟩
          have h2 : IntervalIntegrable (fun σ => ev (gS n σ)) volume s₁ s :=
            ⟨ev.integrable_comp hCS.2.1, ev.integrable_comp hCS.2.2⟩
          exact (h1.mul_const _).add (h2.mul_const _)
      rw [intervalIntegral_finset_sum _ hterm_int]
      refine Finset.sum_congr rfl fun n hn => ?_
      set ev := H1D.evalCLM hlo hlt r 0 (by omega) q.2 hq.2
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, Nat.cast_zero, zero_mul, zero_div, cos_zero, sin_zero, mul_one, mul_zero, add_zero]
        change (∫ σ in s₁..s, ev (g0 σ)) = ev I0
        exact ev.intervalIntegral_comp_comm hint_g0
      · simp only [hn0, ↓reduceIte]
        have hCS := hint_gCS n hn (Nat.pos_of_ne_zero hn0)
        have h1 : IntervalIntegrable (fun σ => ev (gC n σ)) volume s₁ s :=
          ⟨ev.integrable_comp hCS.1.1, ev.integrable_comp hCS.1.2⟩
        have h2 : IntervalIntegrable (fun σ => ev (gS n σ)) volume s₁ s :=
          ⟨ev.integrable_comp hCS.2.1, ev.integrable_comp hCS.2.2⟩
        change (∫ σ in s₁..s, ev (gC n σ) * cos ((n : ℝ) * q.1 / N) + ev (gS n σ) * sin ((n : ℝ) * q.1 / N)) =
          ev (IC n) * cos ((n : ℝ) * q.1 / N) + ev (IS n) * sin ((n : ℝ) * q.1 / N)
        rw [intervalIntegral.integral_add (h1.mul_const _) (h2.mul_const _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        exact congrArg₂ (· + ·) (congrArg (· * _) (ev.intervalIntegral_comp_comm hCS.1))
          (congrArg (· * _) (ev.intervalIntegral_comp_comm hCS.2))
    -- Apply `hmLeRaw_single_trig_H1D` to each mode and sum via Minkowski on `Finset`!
    set B_one : ℝ := ((r + 1 : ℕ) : ℝ) * (C_d * (3 / 2 : ℝ) ^ r * √(2 * π * N) * (2 * M_g * |s - s₁|))
    let termFn : ℕ → ℝ × ℝ → ℝ := fun n q =>
      if n = 0 then H1D.derivRep S.P.lo S.P.hi r I0 0 q.2 * cos ((0 : ℕ) * q.1 / N) +
          H1D.derivRep S.P.lo S.P.hi r 0 0 q.2 * sin ((0 : ℕ) * q.1 / N)
      else H1D.derivRep S.P.lo S.P.hi r (IC n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
           H1D.derivRep S.P.lo S.P.hi r (IS n) 0 q.2 * sin ((n : ℝ) * q.1 / N)
    have hsum_hm : ∀ (T : Finset ℕ), (∀ n ∈ T, n ∈ Finset.range (3 * N / 2 + 1)) →
        HmLeRaw (N : ℝ) S.P.lo S.P.hi r (fun q => ∑ n ∈ T, termFn n q) ((T.card : ℝ) * B_one) := by
      intro T hT
      have hterm_hm : ∀ n ∈ T, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (termFn n) B_one := fun n hn => by
        have hn_rg := hT n hn
        have hn_le : max 1 ((n : ℝ) / N) ≤ 3 / 2 := by
          have h2n : 2 * n ≤ 3 * N := by have := Finset.mem_range.1 hn_rg; omega
          have h2n' : (2 : ℝ) * (n : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2n
          refine max_le (by norm_num) ?_
          rw [div_le_iff₀ hNpos]; linarith
        by_cases hn0 : n = 0
        · have h1 := hmLeRaw_single_trig_H1D hlo hlt hN (by omega : 1 ≤ r) 0 I0 0
          have h1' : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (termFn n)
              (((r + 1 : ℕ) : ℝ) * (C_d * max 1 ((0 : ℕ) / (N : ℝ)) ^ r * √(2 * π * N) *
                (‖I0‖ + ‖(0 : H1D S.P.lo S.P.hi r)‖))) := by
            simpa only [termFn, hn0, ↓reduceIte] using h1
          have hmax : (max (1 : ℝ) ((0 : ℕ) / (N : ℝ))) ^ r ≤ (3 / 2 : ℝ) ^ r := by
            simp only [Nat.cast_zero, zero_div, max_eq_left zero_le_one]
            exact pow_le_pow_left₀ zero_le_one (by norm_num) r
          have hnorm : ‖I0‖ + ‖(0 : H1D S.P.lo S.P.hi r)‖ ≤ 2 * M_g * |s - s₁| := by
            rw [norm_zero, add_zero]; linarith [hI0_bd, mul_nonneg hMg_pos.le (abs_nonneg (s - s₁))]
          have hle : ((r + 1 : ℕ) : ℝ) * (C_d * max 1 ((0 : ℕ) / (N : ℝ)) ^ r * √(2 * π * N) *
              (‖I0‖ + ‖(0 : H1D S.P.lo S.P.hi r)‖)) ≤ B_one :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hCd_nn) (Real.sqrt_nonneg _))
                hnorm (by positivity) (by positivity)) (Nat.cast_nonneg _)
          exact hmLeRaw_mono_bound (by positivity) hle h1'
        · have h1 := hmLeRaw_single_trig_H1D hlo hlt hN (by omega : 1 ≤ r) n (IC n) (IS n)
          have h1' : HmLeRaw (N : ℝ) S.P.lo S.P.hi r (termFn n)
              (((r + 1 : ℕ) : ℝ) * (C_d * max 1 ((n : ℝ) / N) ^ r * √(2 * π * N) * (‖IC n‖ + ‖IS n‖))) := by
            simpa only [termFn, hn0, ↓reduceIte] using h1
          have hmax : (max 1 ((n : ℝ) / N)) ^ r ≤ (3 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hn_le r
          have hCS := hICS_bd n hn_rg (Nat.pos_of_ne_zero hn0)
          have hnorm : ‖IC n‖ + ‖IS n‖ ≤ 2 * M_g * |s - s₁| := by linarith
          have hle : ((r + 1 : ℕ) : ℝ) * (C_d * max 1 ((n : ℝ) / N) ^ r * √(2 * π * N) * (‖IC n‖ + ‖IS n‖)) ≤ B_one :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hCd_nn) (Real.sqrt_nonneg _))
                hnorm (by positivity) (by positivity)) (Nat.cast_nonneg _)
          exact hmLeRaw_mono_bound (by positivity) hle h1'
      exact hmLeRaw_finset_sum_le hNpos hlo r T termFn B_one (by dsimp [B_one]; positivity) hterm_hm
    have hfull := hsum_hm (Finset.range (3 * N / 2 + 1)) fun _ h => h
    rw [Finset.card_range] at hfull
    -- Transfer `hfull` to `fun p => f s p - f s₁ p` (agreeing everywhere on `univ ×ˢ S.P.E`)!
    have hae : (fun p => f s p - f s₁ p) =ᵐ[cylMeas (N : ℝ) S.P.lo S.P.hi]
        (fun q => ∑ n ∈ Finset.range (3 * N / 2 + 1), termFn n q) := by
      have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi =
          volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact hpt_eq q ⟨mem_univ _, hq.2⟩
    exact hmLeRaw_congr_ae hae hfull
  -- Conclude `HmContOn`!
  set C_lip : ℝ := ((3 * N / 2 + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (C_d * (3 / 2 : ℝ) ^ r * √(2 * π * N) * (2 * M_g))) + 1
  have hClip_pos : 0 < C_lip :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hCd_nn
        (pow_nonneg (by norm_num) _)) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) hMg_pos.le)))) one_pos
  intro s₁ hs₁ ε hε
  refine ⟨ε / C_lip, div_pos hε hClip_pos, fun s hs₂ hdist => ?_⟩
  refine hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hCd_nn
      (pow_nonneg (by norm_num) _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) hMg_pos.le) (abs_nonneg _))))) ?_ (hI_lip s₁ hs₁ s hs₂)
  calc ((3 * N / 2 + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (C_d * (3 / 2 : ℝ) ^ r * √(2 * π * N) * (2 * M_g * |s - s₁|)))
      = (((3 * N / 2 + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (C_d * (3 / 2 : ℝ) ^ r * √(2 * π * N) * (2 * M_g)))) * |s - s₁| := by ring
    _ ≤ C_lip * |s - s₁| := mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith) (abs_nonneg _)
    _ ≤ C_lip * (ε / C_lip) := mul_le_mul_of_nonneg_left hdist.le hClip_pos.le
    _ = ε := mul_div_cancel₀ ε hClip_pos.ne'

private lemma timeI_mem_Icc {a b τ : ℝ} (hab : a ≤ b) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    timeI a b τ ∈ Icc a b := by
  unfold timeI; exact ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩

/-- **Reflection-symmetrized wrapper of `Passage.earlylow`** (producing exact reflection covariance
and `HmContOn (m - 1)` on top of all `Passage.earlylow` properties, with `0 ≤ A₁ → 0 ≤ A₂ →`!). -/
theorem earlylow_sym (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Cm L₀ : ℝ, 2 ≤ L₀ ∧ 0 ≤ Cm ∧ ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ SolL : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        -- (1) Exact reflection covariance (unconditional!)
        (∀ cf F α β s p,
          reflFnRaw (SolL cf F α β s) p = SolL cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p) ∧
        -- (2) Standard `earlylow` properties + `HmContOn (m - 1)` for `F, F' ∈ Src (m - 1) ∩ LowFreq`
        (∀ cf ∈ 𝒦, ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s) ∧ LowFreq N S.P (F' s)) →
          (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            SolL cf (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
              (fun n => β n + t * β' n) s p = SolL cf F α β s p + t * SolL cf F' α' β' s p) ∧
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β) ∧
          (∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < δ →
            HmLe N S.P (m - 1) (fun p => SolL cf F α β s p - SolL cf F α β s₁ p) ε) ∧
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (SolL cf F α β s)) ∧
          MildSol S.P (Icc cf.s0 (lv.se lamf))
            (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p + F s p) (SolL cf F α β) ∧
          ProjEq S lamf N Ap (SolL cf F α β (lv.se lamf)) α β ∧
          ∀ (i : ℕ) (A₁ A₂ : ℝ), 2 ≤ i → i ≤ m → 0 ≤ A₁ → 0 ≤ A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
            HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β)
              (lv.Q ^ Cm * (A₁ + A₂)) ∧
            HmLe N S.P i (fun p => SolL cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
              (lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂)) ∧
        -- (3) Sequential continuity in `(cf, F, α, β)`
        ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
          (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (i : ℕ) (A : ℝ),
          (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf → 3 ≤ i → i ≤ m → 0 ≤ A →
          (∀ n, Src N S.P 2 (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) ∧
            (∀ s ∈ Icc (cn n).s0 (lv.se lamf), LowFreq N S.P (Fn n s)) ∧
            WHmLe N S.P i (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) A) →
          Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s)) →
          UnifHmTendsto N S.P (i - 1)
            (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) →
          (∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧
            Tendsto (fun n => βn n k) atTop (𝓝 (β k))) →
          UnifHmTendsto N S.P (i - 1)
            (fun n τ => SolL (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => SolL cf F α β (timeI cf.s0 (lv.se lamf) τ)) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  obtain ⟨Cm_raw, L0_raw, hlow⟩ := SQG.earlylow ϱ hS cr Cr α₀ hcr hα₀ m
  obtain ⟨L0_c, hL0c_ge, hcoeffs⟩ := coeffs_ok_high_hyp hS cr Cr α₀ 2 hcr hα₀ le_rfl
  refine ⟨max Cm_raw 0, max (max 2 L0_c) L0_raw, (le_max_left 2 L0_c).trans (le_max_left _ _),
    le_max_right _ _, fun lv lamf q Pv N Ap 𝒦 hL hlv hT hN hAp h𝒦 hcomp => ?_⟩
  have hL_raw : L0_raw ≤ lv.L := (le_max_right _ _).trans hL
  have hL_c : L0_c ≤ lv.L := ((le_max_right 2 L0_c).trans (le_max_left _ _)).trans hL
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨Sol0, hSol0_main, hSol0_cont⟩ := hlow lv lamf q Pv N Ap 𝒦 hL_raw hlv hT hN hAp h𝒦 hcomp
  let SolL : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ :=
    fun cf F α β s p => (1 / 2 : ℝ) * (Sol0 cf F α β s p +
      reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) p)
  have hQ_ge2 : ∀ cf ∈ 𝒦, 2 ≤ lv.Q ∧ lv.L ≤ lv.Q := fun cf hcf =>
    let hc := hcoeffs lv lamf q Pv cf hL_c hlv hT (h𝒦 cf hcf); ⟨hc.2.1, hc.2.2.1⟩
  -- Helper: `Src r F → Src r (reflFnRaw ∘ F)`
  have hSrc_refl : ∀ {r : ℕ} {I : Set ℝ} {wt : ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ},
      (∀ s ∈ I, 0 ≤ wt s) → Src N S.P r I wt F → Src N S.P r I wt (fun σ => reflFnRaw (F σ)) := by
    intro r I wt F hwt hF
    obtain ⟨A, hA_bd⟩ := hF.bdd
    have hA_abs : ∀ s ∈ I, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) (|A| * wt s) := fun s hs => by
      have h1 := hA_bd s hs
      refine ⟨h1.1, h1.2.trans_eq ?_⟩
      congr 1; rw [mul_pow, mul_pow, sq_abs]
    refine ⟨fun s hs => (reflFnRaw_basic hlo hlt hN (mul_nonneg (abs_nonneg A) (hwt s hs))
        (hF.per s hs) (hF.cont s hs) (hA_abs s hs)).1,
      fun s hs => (reflFnRaw_basic hlo hlt hN (mul_nonneg (abs_nonneg A) (hwt s hs))
        (hF.per s hs) (hF.cont s hs) (hA_abs s hs)).2.1,
      fun p hp => (hF.meas (-p) (by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp)).neg,
      ⟨|A|, fun s hs => (reflFnRaw_basic hlo hlt hN (mul_nonneg (abs_nonneg A) (hwt s hs))
        (hF.per s hs) (hF.cont s hs) (hA_abs s hs)).2.2⟩⟩
  have hSrc_mono : ∀ {r₁ r₂ : ℕ} {I : Set ℝ} {wt : ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ},
      r₁ ≤ r₂ → Src N S.P r₂ I wt F → Src N S.P r₁ I wt F := fun hle hF =>
    ⟨hF.per, hF.cont, hF.meas, let ⟨A, hA⟩ := hF.bdd; ⟨A, fun s hs => hmLeRaw_mono_order hle (hA s hs)⟩⟩
  refine ⟨SolL, ?_, ?_, ?_⟩
  · -- (1) Exact reflection covariance
    intro cf F α β s p
    have hrr : (fun σ => reflFnRaw (reflFnRaw (F σ))) = F := funext fun σ => funext fun q => by simp [reflFnRaw]
    have hbb : (fun n => -(-β n)) = β := funext fun n => neg_neg (β n)
    unfold SolL reflFnRaw; simp only [hbb]; ring
  · -- (2) Main properties at `cf ∈ 𝒦`
    intro cf hcf F F' α β α' β' hF hF' hLow
    have hcf_hi := hcoeffs lv lamf q Pv cf hL_c hlv hT (h𝒦 cf hcf)
    have hQpos : 0 < lv.Q := by linarith [hcf_hi.2.1]
    have hQ1 : 1 ≤ lv.Q := by linarith [hcf_hi.2.1]
    have hL1 : 1 ≤ lv.L := by linarith [hL_c, hL0c_ge]
    have hwt_nn : ∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s := fun s hs => (hcf_hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1
    have hF2 : Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F := hSrc_mono (by omega) hF
    have hF'2 : Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' := hSrc_mono (by omega) hF'
    have hFr2 : Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (F σ)) := hSrc_refl hwt_nn hF2
    have hF'r2 : Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (F' σ)) := hSrc_refl hwt_nn hF'2
    have hLow_r : ∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (reflFnRaw (F s)) ∧ LowFreq N S.P (reflFnRaw (F' s)) := fun s hs =>
      ⟨lowFreq_reflFnRaw hN (hF.per s hs) (hLow s hs).1, lowFreq_reflFnRaw hN (hF'.per s hs) (hLow s hs).2⟩
    have h1 := hSol0_main cf hcf F F' α β α' β' hF2 hF'2 hLow
    have h2 := hSol0_main cf hcf (fun σ => reflFnRaw (F σ)) (fun σ => reflFnRaw (F' σ))
      α (fun n => -β n) α' (fun n => -β' n) hFr2 hF'r2 hLow_r
    -- Bound on `ranP α β` in `HmLe 0`: finite sum of `L²(Eplus)` functions `qOf, pOf`!
    have hranP_ex : ∃ A₂ ≥ 0, HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) A₂ := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (symE S.P.lo S.P.hi)) := isFiniteMeasure_symE hlo
      have : IsFiniteMeasure (cylMeas (N : ℝ) S.P.lo S.P.hi) := by unfold cylMeas; infer_instance
      have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus := by
        change symE S.P.lo S.P.hi = _; rw [symE_eq_union hlo]; rfl
      have hcomp_abs : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.Eplus) →
          MemLp (fun y : ℝ => g |y|) 2 (volume.restrict S.P.E) := fun g hg => by
        rw [hE_eq]
        have hneg_ml : MemLp (fun y : ℝ => g |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
          have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by
            ext y; simp [Profile.Eplus]
          have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
          have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) = volume.restrict S.P.Eplus := by
            rw [← hpre]; exact (hmp.restrict_preimage_emb hme S.P.Eplus).map_eq
          have hg' : MemLp g 2 (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))) := hmap.symm ▸ hg
          have h1 : MemLp (fun y : ℝ => g (-y)) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
            (memLp_map_measure_iff hg'.aestronglyMeasurable continuous_neg.aemeasurable).1 hg'
          refine h1.ae_eq ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.2 hlo))]
        have hpos_ml : MemLp (fun y : ℝ => g |y|) 2 (volume.restrict S.P.Eplus) := by
          refine hg.ae_eq ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
        have hsq : IntegrableOn (fun y : ℝ => (g |y|) ^ 2) (Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus) volume :=
          (show IntegrableOn _ _ _ from hneg_ml.integrable_sq).union hpos_ml.integrable_sq
        have hmeas : AEStronglyMeasurable (fun y : ℝ => g |y|) (volume.restrict (Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus)) := by
          refine AEStronglyMeasurable.mono_measure ?_ (Measure.restrict_union_le _ _)
          exact AEStronglyMeasurable.add_measure hneg_ml.aestronglyMeasurable hpos_ml.aestronglyMeasurable
        exact (memLp_two_iff_integrable_sq hmeas).2 hsq
      have hterm_ml : ∀ n ∈ Ap, MemLp (fun p : ℝ × ℝ =>
          (α n * S.qOf (lamf * n / N) 0 |p.2| -
            β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * cos (n * p.1 / N) -
          (β n * S.qOf (lamf * n / N) 0 |p.2| +
            α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * sin (n * p.1 / N))
          2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun n hn => by
        have hh_pos := hcf_hi.2.2.2.1
        have hsig_pos : 0 < S.sigma (lamf * n / N) 0 := lt_of_lt_of_le hh_pos (hAp n hn).2
        have hcrit : ∃ z q Pv, S.IsCritical (lamf * n / N) 0 z q Pv := by
          by_contra hno
          have hz0 : S.zOf (lamf * n / N) 0 = 0 := by unfold Shear.zOf; simp [hno]
          have hs0 : S.sigma (lamf * n / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
          linarith
        have hcr := S.isCritical_choice (lamf * n / N) 0 hcrit
        have hq_E := hcomp_abs _ hcr.q_L2
        have hp_E := hcomp_abs _ hcr.P_L2
        have hsp_E : MemLp (fun y : ℝ => Real.sign y * S.pOf (lamf * n / N) 0 |y|) 2 (volume.restrict S.P.E) := by
          have hsign_m : AEStronglyMeasurable (fun y : ℝ => Real.sign y) (volume.restrict S.P.E) :=
            measurable_real_sign.aestronglyMeasurable
          refine hp_E.mono (hsign_m.mul hp_E.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hs1 : |Real.sign y| ≤ 1 := by
            unfold Real.sign; split_ifs <;> norm_num
          exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)).trans_eq (one_mul _)
        have hlift : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.E) →
            MemLp (fun p : ℝ × ℝ => g p.2) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun g hg => by
          have hsq : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (g p.2 ^ 2)) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
            (integrable_const (1 : ℝ)).mul_prod hg.integrable_sq
          have hm_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
            hg.aestronglyMeasurable.comp_snd
          refine (memLp_two_iff_integrable_sq hm_snd).2 ?_
          simpa only [one_mul] using hsq
        have hq_cyl := hlift _ hq_E
        have hsp_cyl := hlift _ hsp_E
        have hmul_trig : ∀ (g : ℝ × ℝ → ℝ) (w : ℝ × ℝ → ℝ), MemLp g 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) →
            Continuous w → (∀ p, |w p| ≤ 1) → MemLp (fun p => g p * w p) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          fun g w hg hw hwb => hg.mono (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable)
            (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact (mul_le_mul_of_nonneg_left (hwb p) (abs_nonneg _)).trans_eq (mul_one _))
        exact (hmul_trig _ (fun p => cos (n * p.1 / N)) ((hq_cyl.const_mul (α n)).sub (hsp_cyl.const_mul (β n)))
            (by fun_prop) fun _ => abs_cos_le_one _).sub
          (hmul_trig _ (fun p => sin (n * p.1 / N)) ((hq_cyl.const_mul (β n)).add (hsp_cyl.const_mul (α n)))
            (by fun_prop) fun _ => abs_sin_le_one _)
      have hran_ml : MemLp (ranP S lamf N Ap α β) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        have haux : ∀ (U : Finset ℕ), (∀ n ∈ U, n ∈ Ap) →
            MemLp (fun p : ℝ × ℝ => ∑ n ∈ U,
              ((α n * S.qOf (lamf * n / N) 0 |p.2| -
                β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * cos (n * p.1 / N) -
              (β n * S.qOf (lamf * n / N) 0 |p.2| +
                α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * sin (n * p.1 / N)))
              2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          intro U
          induction U using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hU
            simp_rw [Finset.sum_insert ha]
            exact (hterm_ml a (hU a (Finset.mem_insert_self a s))).add
              (ih fun n hn => hU n (Finset.mem_insert_of_mem hn))
        exact haux Ap fun _ h => h
      refine ⟨‖hran_ml.toLp (ranP S lamf N Ap α β)‖, norm_nonneg _, hran_ml.integrable one_le_two, ?_⟩
      change hmSqRaw (N : ℝ) S.P.lo S.P.hi 0 0 (ranP S lamf N Ap α β) ≤ ENNReal.ofReal (‖hran_ml.toLp _‖ ^ 2)
      unfold hmSqRaw; simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
      have hwl : weakL2Raw (N : ℝ) S.P.lo S.P.hi 0 0 (ranP S lamf N Ap α β) ≤ ENNReal.ofReal ‖hran_ml.toLp _‖ := by
        refine iSup_le fun ψ => ENNReal.ofReal_le_ofReal ?_
        have hψ_ml : MemLp ψ.1 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          (memLp_two_iff_integrable_sq ψ.2.1.1.continuous.aestronglyMeasurable).2
            (continuousOn_integrable_cylMeas hNpos hlo (ψ.2.1.1.continuous.pow 2).continuousOn)
        have hinner := abs_real_inner_le_norm (hran_ml.toLp (ranP S lamf N Ap α β)) (hψ_ml.toLp ψ.1)
        have hL : ⟪hran_ml.toLp (ranP S lamf N Ap α β), hψ_ml.toLp ψ.1⟫_ℝ =
            ∫ p, ranP S lamf N Ap α β p * dxyRaw 0 0 ψ.1 p ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hran_ml.coeFn_toLp, hψ_ml.coeFn_toLp] with p h1' h2'
          simp only [RCLike.inner_apply, conj_trivial, h1', h2', dxyRaw_zero_zero]; ring
        have hψ_le1 : ‖hψ_ml.toLp ψ.1‖ ≤ 1 := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : (∫ p, ⟪(hψ_ml.toLp ψ.1) p, (hψ_ml.toLp ψ.1) p⟫_ℝ ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
              ∫ p, ψ.1 p ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
            refine integral_congr_ae ?_
            filter_upwards [hψ_ml.coeFn_toLp] with p hp; simp [hp, sq]
          rw [heq]; exact (Real.sqrt_le_sqrt ψ.2.2).trans_eq Real.sqrt_one
        rw [hL] at hinner
        exact hinner.trans ((mul_le_mul_of_nonneg_left hψ_le1 (norm_nonneg _)).trans_eq (mul_one _))
      exact (pow_le_pow_left hwl 2).trans_eq (by rw [← ENNReal.ofReal_pow (norm_nonneg _)])
    -- Helper: `(i, A₁, A₂)` weighted bound & alignment bound on `SolL`!
    have hbounds_all : ∀ (i : ℕ) (A₁ A₂ : ℝ), 2 ≤ i → i ≤ m → 0 ≤ A₁ → 0 ≤ A₂ →
        WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
        HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
        WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β)
          (lv.Q ^ max Cm_raw 0 * (A₁ + A₂)) ∧
        HmLe N S.P i (fun p => SolL cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
          (lv.Q ^ max Cm_raw 0 * A₁ + lv.L ^ max Cm_raw 0 / lv.Q * A₂) := by
      intro i A₁ A₂ hi2 him hA₁ hA₂ hFA₁ hranA₂
      have hFr_A₁ : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (F σ)) A₁ :=
        fun s hs => (reflFnRaw_basic hlo hlt hN (mul_nonneg hA₁ (hwt_nn s hs))
          (hF.per s hs) (hF.cont s hs) (hFA₁ s hs)).2.2
      have hran_neg : HmLe N S.P 0 (ranP S lamf N Ap α (fun n => -β n)) A₂ :=
        hmLe0_ranP_neg_beta hS hN hA₂ hranA₂
      have hb1 := h1.2.2.2.2.2 i A₁ A₂ hi2 him hA₁ hA₂ hFA₁ hranA₂
      have hb2 := h2.2.2.2.2.2 i A₁ A₂ hi2 him hA₁ hA₂ hFr_A₁ hran_neg
      have hQ_pow : lv.Q ^ Cm_raw ≤ lv.Q ^ max Cm_raw 0 := rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
      have hL_pow : lv.L ^ Cm_raw ≤ lv.L ^ max Cm_raw 0 := rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
      have hQ_raw_nn : 0 ≤ lv.Q ^ Cm_raw := (rpow_pos_of_pos hQpos Cm_raw).le
      have hL_raw_nn : 0 ≤ lv.L ^ Cm_raw := (rpow_pos_of_pos (by linarith : 0 < lv.L) Cm_raw).le
      refine ⟨fun s hs => ?_, ?_⟩
      · have hwt_s : 0 ≤ lv.omega lamf α₀ s := hwt_nn s hs
        have h2r := (reflFnRaw_basic hlo hlt hN (mul_nonneg (mul_nonneg hQ_raw_nn (add_nonneg hA₁ hA₂)) hwt_s)
          (h2.2.1.per s hs) (h2.2.1.cont s hs) (hb2.1 s hs)).2.2
        have havg := hmLeRaw_avg hNpos hlo (mul_nonneg (mul_nonneg hQ_raw_nn (add_nonneg hA₁ hA₂)) hwt_s) (hb1.1 s hs) h2r
        exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hQ_raw_nn (add_nonneg hA₁ hA₂)) hwt_s)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_pow (by linarith)) hwt_s) havg
      · have hse_mem : lv.se lamf ∈ Icc cf.s0 (lv.se lamf) := right_mem_Icc.2 hcf_hi.2.2.2.2.1.le
        have hlift_per : PerXRaw (N : ℝ) (liftZ S lamf N Ap α (fun n => -β n)) := fun q => by
          unfold liftZ; refine Finset.sum_congr rfl fun n _ => ?_
          have harg : (n : ℝ) * (q.1 + 2 * π * N) / N = (n : ℝ) * q.1 / N + (n : ℕ) * (2 * π) := by
            field_simp [hNpos.ne']
          rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
        have hdiff_per : PerXRaw (N : ℝ) (fun p => Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf) p -
            liftZ S lamf N Ap α (fun n => -β n) p) := fun q => by
          change Sol0 _ _ _ _ _ (q.1 + 2 * π * N, q.2) - liftZ _ _ _ _ _ _ (q.1 + 2 * π * N, q.2) = _
          rw [h2.2.1.per _ hse_mem q, hlift_per q]
        have h2r := hmLeRaw_reflFnRaw hdiff_per hb2.2
        have h2r_eq : reflFnRaw (fun p => Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf) p -
            liftZ S lamf N Ap α (fun n => -β n) p) =
            fun p => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) p -
              liftZ S lamf N Ap α β p := funext fun p => by
          rw [← liftZ_reflFnRaw hS lamf N Ap α β p]; unfold reflFnRaw; ring
        rw [h2r_eq] at h2r
        have havg := hmLeRaw_avg hNpos hlo (by positivity : 0 ≤ lv.Q ^ Cm_raw * A₁ + lv.L ^ Cm_raw / lv.Q * A₂) hb1.2 h2r
        have heq_f : (fun p => (1 / 2 : ℝ) * ((Sol0 cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p) +
            (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) p - liftZ S lamf N Ap α β p))) =
            fun p => SolL cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p := funext fun p => by dsimp [SolL]; ring
        rw [heq_f] at havg
        exact hmLeRaw_mono_bound (by positivity)
          (add_le_add (mul_le_mul_of_nonneg_right hQ_pow hA₁)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL_pow hQpos.le) hA₂)) havg
    -- Assemble all properties of `SolL`!
    obtain ⟨A₁_raw, hFA1_raw⟩ := hF.bdd
    set A₁_0 : ℝ := |A₁_raw|
    have hFA1_0 : WHmLe N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁_0 := fun s hs => by
      have h := hFA1_raw s hs
      exact ⟨h.1, h.2.trans_eq (by congr 1; rw [mul_pow, mul_pow, sq_abs])⟩
    obtain ⟨A₂_0, hA2_0_nn, hran_0⟩ := hranP_ex
    have hSolL_whm := (hbounds_all (m - 1) A₁_0 A₂_0 (by omega) (by omega) (abs_nonneg _) hA2_0_nn hFA1_0 hran_0).1
    have hSolL_per : ∀ s ∈ Icc cf.s0 (lv.se lamf), PerX N (SolL cf F α β s) := fun s hs q => by
      dsimp only [SolL]
      have hp1 := h1.2.1.per s hs q
      have hp2 : PerXRaw (N : ℝ) (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s)) := fun p => by
        have hneg : (-(p.1 + 2 * π * (N : ℝ)), -p.2) = (-p.1 - 2 * π * (N : ℝ), -p.2) := by ring_nf
        have h2p := h2.2.1.per s hs (-p.1 - 2 * π * (N : ℝ), -p.2)
        have hadd : -p.1 - 2 * π * (N : ℝ) + 2 * π * (N : ℝ) = -p.1 := by ring
        dsimp only at h2p; rw [hadd] at h2p
        change -Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s (-(p.1 + 2 * π * (N : ℝ)), -p.2) =
          -Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s (-p.1, -p.2)
        rw [hneg, h2p]
      change (1 / 2 : ℝ) * (Sol0 cf F α β s (q.1 + 2 * π * N, q.2) + _) = _
      rw [hp1, hp2 q]
    have hSolL_cont : ∀ s ∈ Icc cf.s0 (lv.se lamf), ContinuousOn (SolL cf F α β s) (univ ×ˢ S.P.E) := fun s hs =>
      continuousOn_const.mul ((h1.2.1.cont s hs).add
        (((h2.2.1.cont s hs).comp (continuous_neg.continuousOn (s := univ ×ˢ S.P.E)) fun q hq => ⟨mem_univ _, by
          unfold Profile.E at hq ⊢; simpa [abs_neg] using hq.2⟩).neg))
    have hSolL_meas : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        AEStronglyMeasurable (fun s => SolL cf F α β s p) (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun p hp =>
      (((h1.2.1.meas p hp).add ((h2.2.1.meas (-p) (by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp)).neg))).const_mul _
    have hSolL_src : Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β) :=
      ⟨hSolL_per, hSolL_cont, hSolL_meas, ⟨_, hSolL_whm⟩⟩
    have hSolL_low : ∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (SolL cf F α β s) := fun s hs n hn y hy => by
      have hL1 := h1.2.2.1 s hs n hn y hy
      have hL2 := lowFreq_reflFnRaw hN (h2.2.1.per s hs) (h2.2.2.1 s hs) n hn y hy
      have hc1 : Continuous (fun x => Sol0 cf F α β s (x, y)) :=
        continuousOn_univ.1 ((h1.2.1.cont s hs).comp ((continuous_id.prodMk continuous_const).continuousOn (s := univ))
          fun _ _ => Set.mk_mem_prod (mem_univ _) hy)
      have hc2 : Continuous (fun x => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y)) :=
        continuousOn_univ.1 ((((h2.2.1.cont s hs).comp (continuous_neg.continuousOn (s := univ ×ˢ S.P.E)) fun q hq =>
          Set.mk_mem_prod (mem_univ _) (by
            unfold Profile.E at hq ⊢
            change S.P.lo ≤ |-q.2| ∧ |-q.2| ≤ S.P.hi
            simpa [abs_neg] using hq.2)).neg).comp
          ((continuous_id.prodMk continuous_const).continuousOn (s := univ)) fun _ _ => Set.mk_mem_prod (mem_univ _) hy)
      refine ⟨?_, ?_⟩
      · unfold fcos SolL
        have heq : (fun x => (1 / 2 : ℝ) * (Sol0 cf F α β s (x, y) +
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y)) * cos ((n : ℝ) * x / N)) =
            fun x => (1 / 2 : ℝ) * (Sol0 cf F α β s (x, y) * cos ((n : ℝ) * x / N) +
              reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * cos ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => Sol0 cf F α β s (x, y) * cos ((n : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * cos ((n : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _)]
        have h10 : (∫ x in (0 : ℝ)..(2 * π * N), Sol0 cf F α β s (x, y) * cos ((n : ℝ) * x / N)) = 0 := by
          have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega); positivity)
          exact (mul_eq_zero.1 hL1.1).resolve_left hπN
        have h20 : (∫ x in (0 : ℝ)..(2 * π * N),
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * cos ((n : ℝ) * x / N)) = 0 := by
          have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega); positivity)
          exact (mul_eq_zero.1 hL2.1).resolve_left hπN
        rw [h10, h20]; ring
      · unfold fsin SolL
        have heq : (fun x => (1 / 2 : ℝ) * (Sol0 cf F α β s (x, y) +
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y)) * sin ((n : ℝ) * x / N)) =
            fun x => (1 / 2 : ℝ) * (Sol0 cf F α β s (x, y) * sin ((n : ℝ) * x / N) +
              reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * sin ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => Sol0 cf F α β s (x, y) * sin ((n : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * sin ((n : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _)]
        have h10 : (∫ x in (0 : ℝ)..(2 * π * N), Sol0 cf F α β s (x, y) * sin ((n : ℝ) * x / N)) = 0 := by
          have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega); positivity)
          exact (mul_eq_zero.1 hL1.2).resolve_left hπN
        have h20 : (∫ x in (0 : ℝ)..(2 * π * N),
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s) (x, y) * sin ((n : ℝ) * x / N)) = 0 := by
          have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega); positivity)
          exact (mul_eq_zero.1 hL2.2).resolve_left hπN
        rw [h10, h20]; ring
    have hSolL_mild : MildSol S.P (Icc cf.s0 (lv.se lamf))
        (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p + F s p) (SolL cf F α β) := by
      intro s₁ hs₁ s₂ hs₂ p hp
      have hp_neg : (-p).2 ∈ S.P.E := by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp
      have hm1 := h1.2.2.2.1 s₁ hs₁ s₂ hs₂ p hp
      have hm2 := h2.2.2.2.1 s₁ hs₁ s₂ hs₂ (-p) hp_neg
      have hFr_A₁ : WHmLe N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (F σ)) A₁_0 :=
        fun s hs => hmLeRaw_reflFnRaw (hF.per s hs) (hFA1_0 s hs)
      have hb1_4 := (h1.2.2.2.2.2 (m - 1) A₁_0 A₂_0 (by omega) (by omega) (abs_nonneg _) hA2_0_nn hFA1_0 hran_0).1
      have hb2_4 := (h2.2.2.2.2.2 (m - 1) A₁_0 A₂_0 (by omega) (by omega) (abs_nonneg _) hA2_0_nn hFr_A₁ (hmLe0_ranP_neg_beta hS hN hA2_0_nn hran_0)).1
      have hcongr_rhs : ∀ σ ∈ uIcc s₁ s₂,
          flatL ϱ S.P (cf.lam σ) (cf.B σ) (SolL cf F α β σ) p + F σ p =
          (1 / 2 : ℝ) * ((flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol0 cf F α β σ) p + F σ p) +
            (-(flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) (-p) +
              reflFnRaw (F σ) (-p)))) := fun σ hσ_u => by
        have hσ : σ ∈ Icc cf.s0 (lv.se lamf) := by
          rw [Set.mem_uIcc] at hσ_u
          rcases hσ_u with ⟨a, b⟩ | ⟨a, b⟩
          · exact ⟨hs₁.1.trans a, b.trans hs₂.2⟩
          · exact ⟨hs₂.1.trans a, b.trans hs₁.2⟩
        have hlam_σ := (hcf_hi.2.2.2.2.2.2.2.2.2.2.2.1 σ hσ).1
        have hA_nn : 0 ≤ lv.Q ^ Cm_raw * (A₁_0 + A₂_0) * lv.omega lamf α₀ σ := by
          have : 0 < lv.Q ^ Cm_raw := rpow_pos_of_pos hQpos Cm_raw; have := hwt_nn σ hσ; positivity
        have hhm1_4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (Sol0 cf F α β σ) _ := hmLeRaw_mono_order (by omega) (hb1_4 σ hσ)
        have hhm2_4 : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) _ :=
          hmLeRaw_mono_order (by omega) (hb2_4 σ hσ)
        have h2r := reflFnRaw_basic hlo hlt hN hA_nn (h2.2.1.per σ hσ) (h2.2.1.cont σ hσ) hhm2_4
        have hfl_lin := flatL_linear_of_hm4 ϱ hS hN hlam_σ (cf.B σ) hA_nn hA_nn
          (h1.2.1.per σ hσ) (h1.2.1.cont σ hσ) hhm1_4 h2r.1 h2r.2.1 h2r.2.2 (1 : ℝ) hp
        have hfl_sm : flatL ϱ S.P (cf.lam σ) (cf.B σ) (SolL cf F α β σ) p =
            (1 / 2 : ℝ) * flatL ϱ S.P (cf.lam σ) (cf.B σ)
              (fun a => Sol0 cf F α β σ a + 1 * reflFnRaw (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) a) p := by
          have h0_hm : HmLeRaw (N : ℝ) S.P.lo S.P.hi 4 (fun _ => (0 : ℝ)) 0 := by
            have := hmLeRaw_smul (0 : ℝ) hA_nn hhm1_4; simpa only [zero_mul, abs_zero] using this
          have hmeas_eq : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
            rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
          have hadd_hm := hmLeRaw_add hlo hA_nn hA_nn
            (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hhm1_4.1)
            (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2r.2.2.1) hhm1_4 h2r.2.2
          have hadd_per : PerXRaw (N : ℝ) (fun a => Sol0 cf F α β σ a + reflFnRaw (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) a) := fun a => by
            change Sol0 _ _ _ _ _ (a.1 + 2 * π * N, a.2) + _ = _; rw [h1.2.1.per σ hσ a, h2r.1 a]
          have hadd_c := (h1.2.1.cont σ hσ).add h2r.2.1
          have hlin0 := flatL_linear_of_hm4 ϱ hS hN hlam_σ (cf.B σ) le_rfl (by positivity)
            (fun _ => rfl) continuousOn_const h0_hm hadd_per hadd_c hadd_hm (1 / 2 : ℝ) hp
          have hfl0 : flatL ϱ S.P (cf.lam σ) (cf.B σ) (fun _ => (0 : ℝ)) p = 0 := by
            rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlam_σ (cf.B σ) le_rfl (fun _ => rfl) continuousOn_const h0_hm hp]
            have hzero : (fun n : ℕ => if n = 0 then (0 : ℝ) else
                ((cf.lam σ * (n : ℝ) / N) * (-S.UB (cf.B σ) p.2 * cylModeS N (fun _ => (0 : ℝ)) n p.2 +
                    ∫ y' in S.P.E, gker (cf.lam σ * (n : ℝ) / N) (p.2 - y') * (S.P.p y' * cylModeS N (fun _ => (0 : ℝ)) n y'))) *
                    cos ((n : ℝ) * p.1 / N) +
                 ((cf.lam σ * (n : ℝ) / N) * (S.UB (cf.B σ) p.2 * cylModeC N (fun _ => (0 : ℝ)) n p.2 -
                    ∫ y' in S.P.E, gker (cf.lam σ * (n : ℝ) / N) (p.2 - y') * (S.P.p y' * cylModeC N (fun _ => (0 : ℝ)) n y'))) *
                    sin ((n : ℝ) * p.1 / N)) = fun _ => 0 := by
              funext n
              by_cases hn0 : n = 0
              · simp [hn0]
              · simp only [hn0, ↓reduceIte]
                have hC0 : cylModeC N (fun _ => (0 : ℝ)) n = fun _ => 0 := funext fun y => by simp [cylModeC]
                have hS0 : cylModeS N (fun _ => (0 : ℝ)) n = fun _ => 0 := funext fun y => by simp [cylModeS]
                rw [hC0, hS0]; simp
            rw [hzero, tsum_zero]
          have hsol_eq : SolL cf F α β σ = fun a => (0 : ℝ) + (1 / 2 : ℝ) *
              (Sol0 cf F α β σ a + reflFnRaw (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) a) :=
            funext fun a => by dsimp [SolL]; ring
          have h1_eq : (fun a => Sol0 cf F α β σ a + 1 * reflFnRaw (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) a) =
              fun a => Sol0 cf F α β σ a + reflFnRaw (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) a :=
            funext fun a => by ring
          rw [hsol_eq, h1_eq, hlin0, hfl0, zero_add]
        have hfl_r := flatL_reflFnRaw ϱ hS hN hlam_σ (cf.B σ) hA_nn (h2.2.1.per σ hσ) (h2.2.1.cont σ hσ) hhm2_4 hp
        rw [hfl_sm, hfl_lin, one_mul, hfl_r]
        unfold reflFnRaw; simp only [neg_neg]; ring
      have hm2_neg : IntervalIntegrable (fun σ => -(flatL ϱ S.P (cf.lam σ) (cf.B σ)
          (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) (-p) + reflFnRaw (F σ) (-p))) volume s₁ s₂ :=
        hm2.1.neg
      have hint_rhs : IntervalIntegrable (fun σ =>
          (1 / 2 : ℝ) * ((flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol0 cf F α β σ) p + F σ p) +
            (-(flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol0 cf (fun τ => reflFnRaw (F τ)) α (fun n => -β n) σ) (-p) +
              reflFnRaw (F σ) (-p))))) volume s₁ s₂ :=
        (hm1.1.add hm2_neg).const_mul (1 / 2)
      refine ⟨hint_rhs.congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with σ hσ
          exact (hcongr_rhs σ (Set.uIoc_subset_uIcc hσ)).symm), ?_⟩
      rw [intervalIntegral.integral_congr hcongr_rhs, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hm1.1 hm2_neg, intervalIntegral.integral_neg, ← hm1.2, ← hm2.2]
      dsimp only [SolL, reflFnRaw]; ring
    have hSolL_hmCont : ∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ ε > 0, ∃ δ > 0,
        ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < δ →
          HmLe N S.P (m - 1) (fun p => SolL cf F α β s p - SolL cf F α β s₁ p) ε :=
      hmContOn_of_mildSol_lowFreq ϱ hS hN (by omega) hcf_hi.2.2.2.2.1.le
        hcf_hi.2.2.2.2.2.2.2.1 hcf_hi.2.2.2.2.2.2.2.2.1
        (fun s hs => (hcf_hi.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1)
        (by positivity : 0 ≤ lv.Q ^ max Cm_raw 0 * (A₁_0 + A₂_0)) (abs_nonneg A₁_raw)
        hSolL_per hSolL_cont
        (fun s hs => hmLeRaw_mono_bound (mul_nonneg (by positivity) (hwt_nn s hs))
          ((mul_le_mul_of_nonneg_left (hcf_hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).2 (by positivity)).trans_eq (mul_one _))
          (hSolL_whm s hs))
        hSolL_meas hSolL_low hF.per hF.cont
        (fun s hs => hmLeRaw_mono_bound (mul_nonneg (abs_nonneg _) (hwt_nn s hs))
          ((mul_le_mul_of_nonneg_left (hcf_hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).2 (abs_nonneg _)).trans_eq (mul_one _))
          (hFA1_0 s hs))
        hF.meas (fun s hs => (hLow s hs).1) hSolL_mild
    have hSolL_proj : ProjEq S lamf N Ap (SolL cf F α β (lv.se lamf)) α β := by
      have hse_mem : lv.se lamf ∈ Icc cf.s0 (lv.se lamf) := right_mem_Icc.2 hcf_hi.2.2.2.2.1.le
      have hP1 := h1.2.2.2.2.1
      have hP2 := projEq_reflFnRaw hS hN (h2.2.1.per _ hse_mem) h2.2.2.2.2.1
      intro n hn
      have hc1 : ContinuousOn (Sol0 cf F α β (lv.se lamf)) (univ ×ˢ S.P.E) := h1.2.1.cont _ hse_mem
      have hc2 : ContinuousOn (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))) (univ ×ˢ S.P.E) :=
        ((h2.2.1.cont _ hse_mem).comp continuous_neg.continuousOn fun q hq => ⟨mem_univ _, by
          unfold Profile.E at hq ⊢; simpa [abs_neg] using hq.2⟩).neg
      have hfcos_avg : ∀ y ∈ S.P.E, fcos N n (SolL cf F α β (lv.se lamf)) y =
          (1 / 2 : ℝ) * (fcos N n (Sol0 cf F α β (lv.se lamf)) y +
            fcos N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))) y) := fun y hy => by
        unfold fcos SolL
        have h1c : Continuous (fun x => Sol0 cf F α β (lv.se lamf) (x, y)) :=
          continuousOn_univ.1 (hc1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have h2c : Continuous (fun x => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y)) :=
          continuousOn_univ.1 (hc2.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have heq : (fun x => (1 / 2 : ℝ) * (Sol0 cf F α β (lv.se lamf) (x, y) +
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y)) * cos ((n : ℝ) * x / N)) =
            fun x => (1 / 2 : ℝ) * (Sol0 cf F α β (lv.se lamf) (x, y) * cos ((n : ℝ) * x / N) +
              reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y) * cos ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => Sol0 cf F α β (lv.se lamf) (x, y) * cos ((n : ℝ) * x / N) from h1c.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y) * cos ((n : ℝ) * x / N) from h2c.mul (by fun_prop)).intervalIntegrable _ _)]; ring
      have hfsin_avg : ∀ y ∈ S.P.E, fsin N n (SolL cf F α β (lv.se lamf)) y =
          (1 / 2 : ℝ) * (fsin N n (Sol0 cf F α β (lv.se lamf)) y +
            fsin N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))) y) := fun y hy => by
        unfold fsin SolL
        have h1c : Continuous (fun x => Sol0 cf F α β (lv.se lamf) (x, y)) :=
          continuousOn_univ.1 (hc1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have h2c : Continuous (fun x => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y)) :=
          continuousOn_univ.1 (hc2.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have heq : (fun x => (1 / 2 : ℝ) * (Sol0 cf F α β (lv.se lamf) (x, y) +
            reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y)) * sin ((n : ℝ) * x / N)) =
            fun x => (1 / 2 : ℝ) * (Sol0 cf F α β (lv.se lamf) (x, y) * sin ((n : ℝ) * x / N) +
              reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y) * sin ((n : ℝ) * x / N)) :=
          funext fun x => by ring
        rw [heq, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            ((show Continuous fun x : ℝ => Sol0 cf F α β (lv.se lamf) (x, y) * sin ((n : ℝ) * x / N) from h1c.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x : ℝ => reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf)) (x, y) * sin ((n : ℝ) * x / N) from h2c.mul (by fun_prop)).intervalIntegrable _ _)]; ring
      -- Linearity of `pairP` and `pairQ` on bounded continuous modes `fcos`, `fsin`!
      have hsig_pos : 0 < S.sigma (lamf * n / N) 0 := lt_of_lt_of_le hcf_hi.2.2.2.1 (hAp n hn).2
      have hcrit : ∃ z q Pv, S.IsCritical (lamf * n / N) 0 z q Pv := by
        by_contra hno
        have hz0 : S.zOf (lamf * n / N) 0 = 0 := by unfold Shear.zOf; simp [hno]
        have hs0 : S.sigma (lamf * n / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
        linarith
      have hcr := S.isCritical_choice (lamf * n / N) 0 hcrit
      have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus := by
        change symE S.P.lo S.P.hi = _; rw [symE_eq_union hlo]; rfl
      have hint_abs : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.Eplus) →
          Integrable (fun y => g |y|) (volume.restrict S.P.E) := fun g hg => by
        have : IsFiniteMeasure (volume.restrict S.P.Eplus) :=
          ⟨by rw [Measure.restrict_apply_univ]; unfold Profile.Eplus; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
        have hg_i : Integrable g (volume.restrict S.P.Eplus) := hg.integrable one_le_two
        have hpos_i : IntegrableOn (fun y : ℝ => g |y|) S.P.Eplus volume := by
          refine hg_i.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
        rw [hE_eq]
        refine IntegrableOn.union ?_ hpos_i
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by
          ext y; simp [Profile.Eplus]
        have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
        have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) = volume.restrict S.P.Eplus := by
          rw [← hpre]; exact (hmp.restrict_preimage_emb hme S.P.Eplus).map_eq
        have hg_i' : Integrable g (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))) := hmap.symm ▸ hg_i
        have hneg_i : Integrable (fun y : ℝ => g (-y)) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
          (integrable_map_measure hg_i'.aestronglyMeasurable continuous_neg.aemeasurable).1 hg_i'
        refine hneg_i.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.2 hlo))]
      have hmode_bdd : ∀ (u : ℝ × ℝ → ℝ), ContinuousOn u (univ ×ˢ S.P.E) →
          ∃ M ≥ 0, ∀ y ∈ S.P.E, |fcos N n u y| ≤ M ∧ |fsin N n u y| ≤ M := fun u hu => by
        have hcomp_box : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := isCompact_Icc.prod (isCompact_symE hlo)
        obtain ⟨M0, hM0⟩ := hcomp_box.exists_bound_of_continuousOn (hu.mono fun q hq => ⟨mem_univ _, hq.2⟩)
        refine ⟨2 * max M0 0, by positivity, fun y hy => ?_⟩
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
        have hbd_c : |fcos N n u y| ≤ 2 * max M0 0 := by
          unfold fcos; rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < π * N)]
          have hint_le : |∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * cos ((n : ℝ) * x / N)| ≤
              max M0 0 * (2 * π * N) := by
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N)
              (C := max M0 0) (f := fun x => u (x, y) * cos ((n : ℝ) * x / N)) (fun x hx => by
                rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans
                  ((mul_one _).le.trans ((hM0 (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩).trans (le_max_left _ _))))
            rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at h1; exact h1
          calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * cos ((n : ℝ) * x / N)|
              ≤ (π * N)⁻¹ * (max M0 0 * (2 * π * N)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = 2 * max M0 0 := by field_simp [Real.pi_ne_zero, hNpos.ne']
        have hbd_s : |fsin N n u y| ≤ 2 * max M0 0 := by
          unfold fsin; rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < π * N)]
          have hint_le : |∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * sin ((n : ℝ) * x / N)| ≤
              max M0 0 * (2 * π * N) := by
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N)
              (C := max M0 0) (f := fun x => u (x, y) * sin ((n : ℝ) * x / N)) (fun x hx => by
                rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans
                  ((mul_one _).le.trans ((hM0 (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩).trans (le_max_left _ _))))
            rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at h1; exact h1
          calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * sin ((n : ℝ) * x / N)|
              ≤ (π * N)⁻¹ * (max M0 0 * (2 * π * N)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
            _ = 2 * max M0 0 := by field_simp [Real.pi_ne_zero, hNpos.ne']
        exact ⟨hbd_c, hbd_s⟩
      have hmode_cont : ∀ (u : ℝ × ℝ → ℝ), ContinuousOn u (univ ×ˢ S.P.E) →
          ContinuousOn (fcos N n u) S.P.E ∧ ContinuousOn (fsin N n u) S.P.E := fun u hu => by
        -- Standard continuous parameter-dependent integral on compact `[0, 2πN]`
        have hcomp_box : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := isCompact_Icc.prod (isCompact_symE hlo)
        have huc := hcomp_box.uniformContinuousOn_of_continuous (hu.mono fun q hq => ⟨mem_univ _, hq.2⟩)
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
        have haux : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
            ContinuousOn (fun y => (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), u (x, y) * w x) S.P.E := fun w hw hwb => by
          intro y₀ hy₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
          obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity)
          refine ⟨δ, hδ, fun y hy hdy => ?_⟩
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < π * N)]
          have hi1 : IntervalIntegrable (fun x => u (x, y) * w x) volume 0 (2 * π * N) :=
            ((continuousOn_univ.1 (hu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw).intervalIntegrable _ _
          have hi0 : IntervalIntegrable (fun x => u (x, y₀) * w x) volume 0 (2 * π * N) :=
            ((continuousOn_univ.1 (hu.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy₀⟩)).mul hw).intervalIntegrable _ _
          rw [← intervalIntegral.integral_sub hi1 hi0]
          have hle : |∫ x in (0 : ℝ)..(2 * π * N), (u (x, y) * w x - u (x, y₀) * w x)| ≤ (ε / 3) * (2 * π * N) := by
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := ε / 3)
              (f := fun x => u (x, y) * w x - u (x, y₀) * w x) (fun x hx => by
                rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
                rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
                have hd : dist (x, y) (x, y₀) < δ := by
                  rw [Prod.dist_eq, dist_self]; exact max_lt hδ hdy
                have hdu := hδu (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩ (x, y₀) ⟨⟨hx.1.le, hx.2⟩, hy₀⟩ hd
                rw [Real.dist_eq] at hdu
                exact (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans hdu.le))
            rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at h1; exact h1
          calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), (u (x, y) * w x - u (x, y₀) * w x)|
              ≤ (π * N)⁻¹ * ((ε / 3) * (2 * π * N)) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = 2 * ε / 3 := by field_simp [Real.pi_ne_zero, hNpos.ne']
            _ < ε := by linarith
        exact ⟨haux (fun x => cos ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_cos_le_one _),
               haux (fun x => sin ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_sin_le_one _)⟩
      have hpair_avg : ∀ (a₁ a₂ b₁ b₂ : ℝ → ℝ),
          ContinuousOn a₁ S.P.E → ContinuousOn a₂ S.P.E → ContinuousOn b₁ S.P.E → ContinuousOn b₂ S.P.E →
          S.pairP (S.pOf (lamf * n / N) 0) (fun y => (1 / 2 : ℝ) * (a₁ y + a₂ y)) =
            (1 / 2 : ℝ) * (S.pairP (S.pOf (lamf * n / N) 0) a₁ + S.pairP (S.pOf (lamf * n / N) 0) a₂) ∧
          S.pairQ (S.qOf (lamf * n / N) 0) (fun y => (1 / 2 : ℝ) * (b₁ y + b₂ y)) =
            (1 / 2 : ℝ) * (S.pairQ (S.qOf (lamf * n / N) 0) b₁ + S.pairQ (S.qOf (lamf * n / N) 0) b₂) := by
        intro a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2
        have hφ_c : ContinuousOn S.P.φ S.P.E := hS.strip.φ_smooth.continuous.continuousOn
        have hintP : ∀ w : ℝ → ℝ, ContinuousOn w S.P.E →
            Integrable (fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * w y) (volume.restrict S.P.E) := fun w hw => by
          obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn (hφ_c.mul hw)
          have hp_i := hint_abs _ hcr.P_L2
          have hsign_m : AEStronglyMeasurable (fun y : ℝ => Real.sign y) (volume.restrict S.P.E) :=
            measurable_real_sign.aestronglyMeasurable
          refine (hp_i.norm.const_mul (max M 0)).mono'
            (((hp_i.aestronglyMeasurable.mul hsign_m).mul (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul
              (hw.aestronglyMeasurable (measurableSet_symE hlo))) ?_
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have hs1 : |Real.sign y| ≤ 1 := by unfold Real.sign; split_ifs <;> norm_num
          have hφw : |S.P.φ y| * |w y| ≤ max M 0 := by
            rw [← abs_mul]; exact (hM y hy).trans (le_max_left _ _)
          calc |S.pOf (lamf * n / N) 0 (|y|)| * |Real.sign y| * |S.P.φ y| * |w y|
              = |S.pOf (lamf * n / N) 0 (|y|)| * |Real.sign y| * (|S.P.φ y| * |w y|) := by ring
            _ ≤ |S.pOf (lamf * n / N) 0 (|y|)| * 1 * max M 0 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)) hφw (by positivity) (by positivity)
            _ = max M 0 * ‖S.pOf (lamf * n / N) 0 (|y|)‖ := by rw [Real.norm_eq_abs]; ring
        have hintQ : ∀ w : ℝ → ℝ, ContinuousOn w S.P.E →
            Integrable (fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y * w y) (volume.restrict S.P.E) := fun w hw => by
          obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn (hφ_c.mul hw)
          have hq_i := hint_abs _ hcr.q_L2
          refine (hq_i.norm.const_mul (max M 0)).mono'
            ((hq_i.aestronglyMeasurable.mul (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul
              (hw.aestronglyMeasurable (measurableSet_symE hlo))) ?_
          filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hφw : |S.P.φ y| * |w y| ≤ max M 0 := by
            rw [← abs_mul]; exact (hM y hy).trans (le_max_left _ _)
          calc |S.qOf (lamf * n / N) 0 (|y|)| * |S.P.φ y| * |w y|
              = |S.qOf (lamf * n / N) 0 (|y|)| * (|S.P.φ y| * |w y|) := by ring
            _ ≤ |S.qOf (lamf * n / N) 0 (|y|)| * max M 0 := mul_le_mul_of_nonneg_left hφw (abs_nonneg _)
            _ = max M 0 * ‖S.qOf (lamf * n / N) 0 (|y|)‖ := by rw [Real.norm_eq_abs]; ring
        refine ⟨?_, ?_⟩
        · unfold Shear.pairP
          have heq : (fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * ((1 / 2 : ℝ) * (a₁ y + a₂ y))) =
              fun y => (1 / 2 : ℝ) * (S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * a₁ y +
                S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * a₂ y) := funext fun y => by ring
          rw [heq, integral_const_mul, integral_add (hintP a₁ ha1) (hintP a₂ ha2)]
        · unfold Shear.pairQ
          have heq : (fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y * ((1 / 2 : ℝ) * (b₁ y + b₂ y))) =
              fun y => (1 / 2 : ℝ) * (S.qOf (lamf * n / N) 0 |y| * S.P.φ y * b₁ y +
                S.qOf (lamf * n / N) 0 |y| * S.P.φ y * b₂ y) := funext fun y => by ring
          rw [heq, integral_const_mul, integral_add (hintQ b₁ hb1) (hintQ b₂ hb2)]
      have hmc1 := hmode_cont _ hc1
      have hmc2 := hmode_cont _ hc2
      have hpa := hpair_avg _ _ _ _ hmc1.1 hmc2.1 hmc1.2 hmc2.2
      have hpb := hpair_avg _ _ _ _ hmc1.2 hmc2.2 hmc1.1 hmc2.1
      have hP_c : S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (SolL cf F α β (lv.se lamf))) =
          (1 / 2 : ℝ) * (S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (Sol0 cf F α β (lv.se lamf))) +
            S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))))) := by
        rw [← hpa.1]; unfold Shear.pairP
        exact setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hfcos_avg y hy]
      have hQ_s : S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (SolL cf F α β (lv.se lamf))) =
          (1 / 2 : ℝ) * (S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (Sol0 cf F α β (lv.se lamf))) +
            S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))))) := by
        rw [← hpa.2]; unfold Shear.pairQ
        exact setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hfsin_avg y hy]
      have hP_s : S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (SolL cf F α β (lv.se lamf))) =
          (1 / 2 : ℝ) * (S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (Sol0 cf F α β (lv.se lamf))) +
            S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))))) := by
        rw [← hpb.1]; unfold Shear.pairP
        exact setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hfsin_avg y hy]
      have hQ_c : S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (SolL cf F α β (lv.se lamf))) =
          (1 / 2 : ℝ) * (S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (Sol0 cf F α β (lv.se lamf))) +
            S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (reflFnRaw (Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) (lv.se lamf))))) := by
        rw [← hpb.2]; unfold Shear.pairQ
        exact setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hfcos_avg y hy]
      refine ⟨?_, ?_⟩
      · unfold Shear.growRe; rw [hP_c, hQ_s]
        have ha1 := (hP1 n hn).1; have ha2 := (hP2 n hn).1
        unfold Shear.growRe at ha1 ha2; linarith
      · unfold Shear.growIm; rw [hP_s, hQ_c]
        have hb1 := (hP1 n hn).2; have hb2 := (hP2 n hn).2
        unfold Shear.growIm at hb1 hb2; linarith
    refine ⟨?_, hSolL_src, hSolL_hmCont, hSolL_low, hSolL_mild, hSolL_proj, hbounds_all⟩
    -- Linearity of `SolL`
    intro t s hs p hp
    have hp_neg : (-p).2 ∈ S.P.E := by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp
    have hl1 := h1.1 t s hs p hp
    have hl2 := h2.1 t s hs (-p) hp_neg
    have hF_r_eq : (fun σ => reflFnRaw (fun q => F σ q + t * F' σ q)) =
        fun σ q => reflFnRaw (F σ) q + t * reflFnRaw (F' σ) q :=
      funext fun σ => funext fun q => by unfold reflFnRaw; ring
    have hβ_eq : (fun n => -(β n + t * β' n)) = fun n => (-β n) + t * (-β' n) := funext fun n => by ring
    dsimp only [SolL, reflFnRaw]
    rw [hF_r_eq, hβ_eq, hl1, hl2]; ring
  · -- (3) Sequential continuity of `SolL`!
    intro cn cf Fn F αn βn α β i A hcn hcf hc_lim hi3 him hA hFn hF hFlow hF_lim hαβ
    have hlim1 := hSol0_cont cn cf Fn F αn βn α β i A hcn hcf hc_lim hi3 him hFn hF hFlow hF_lim hαβ
    have hwt_nn : ∀ c' ∈ 𝒦, ∀ s ∈ Icc c'.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s := fun c' hc' s hs =>
      ((hcoeffs lv lamf q Pv c' hL_c hlv hT (h𝒦 c' hc')).2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1
    have hFn_r : ∀ n, Src N S.P 2 (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (Fn n σ)) ∧
        (∀ s ∈ Icc (cn n).s0 (lv.se lamf), LowFreq N S.P (reflFnRaw (Fn n s))) ∧
        WHmLe N S.P i (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (Fn n σ)) A := fun n =>
      ⟨hSrc_refl (hwt_nn (cn n) (hcn n)) (hFn n).1,
       fun s hs => lowFreq_reflFnRaw hN ((hFn n).1.per s hs) ((hFn n).2.1 s hs),
       fun s hs => hmLeRaw_reflFnRaw ((hFn n).1.per s hs) ((hFn n).2.2 s hs)⟩
    have hF_r : Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (fun σ => reflFnRaw (F σ)) :=
      hSrc_refl (hwt_nn cf hcf) hF
    have hFlow_r : ∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (reflFnRaw (F s)) := fun s hs =>
      lowFreq_reflFnRaw hN (hF.per s hs) (hFlow s hs)
    have hF_lim_r : UnifHmTendsto N S.P (i - 1)
        (fun n τ => reflFnRaw (Fn n (timeI (cn n).s0 (lv.se lamf) τ)))
        (fun τ => reflFnRaw (F (timeI cf.s0 (lv.se lamf) τ))) := fun ε hε => by
      obtain ⟨n₀, hn₀⟩ := hF_lim ε hε
      refine ⟨n₀, fun n hn τ hτ => ?_⟩
      have h1 := hn₀ n hn τ hτ
      have hsn_le := (hcoeffs lv lamf q Pv (cn n) hL_c hlv hT (h𝒦 _ (hcn n))).2.2.2.2.1.le
      have hs_le := (hcoeffs lv lamf q Pv cf hL_c hlv hT (h𝒦 _ hcf)).2.2.2.2.1.le
      have htn : timeI (cn n).s0 (lv.se lamf) τ ∈ Icc (cn n).s0 (lv.se lamf) := timeI_mem_Icc hsn_le hτ
      have ht : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) := timeI_mem_Icc hs_le hτ
      have hper_d : PerXRaw (N : ℝ) (fun p => Fn n (timeI (cn n).s0 (lv.se lamf) τ) p - F (timeI cf.s0 (lv.se lamf) τ) p) :=
        fun p => by change Fn n _ (p.1 + 2 * π * N, p.2) - F _ (p.1 + 2 * π * N, p.2) = _; rw [(hFn n).1.per _ htn p, hF.per _ ht p]
      have hr := hmLeRaw_reflFnRaw hper_d h1
      have heq : reflFnRaw (fun p => Fn n (timeI (cn n).s0 (lv.se lamf) τ) p - F (timeI cf.s0 (lv.se lamf) τ) p) =
          fun p => reflFnRaw (Fn n (timeI (cn n).s0 (lv.se lamf) τ)) p - reflFnRaw (F (timeI cf.s0 (lv.se lamf) τ)) p :=
        funext fun p => by unfold reflFnRaw; ring
      rwa [heq] at hr
    have hαβ_r : ∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧
        Tendsto (fun n => -βn n k) atTop (𝓝 (-β k)) := fun k hk =>
      ⟨(hαβ k hk).1, (hαβ k hk).2.neg⟩
    have hlim2 := hSol0_cont cn cf (fun n σ => reflFnRaw (Fn n σ)) (fun σ => reflFnRaw (F σ))
      αn (fun n k => -βn n k) α (fun k => -β k) i A hcn hcf hc_lim hi3 him hFn_r hF_r hFlow_r hF_lim_r hαβ_r
    intro ε hε
    obtain ⟨n1, hn1⟩ := hlim1 ε hε
    obtain ⟨n2, hn2⟩ := hlim2 ε hε
    refine ⟨max n1 n2, fun n hn τ hτ => ?_⟩
    have h1 := hn1 n ((le_max_left _ _).trans hn) τ hτ
    have h2 := hn2 n ((le_max_right _ _).trans hn) τ hτ
    have hsn_le := (hcoeffs lv lamf q Pv (cn n) hL_c hlv hT (h𝒦 _ (hcn n))).2.2.2.2.1.le
    have hs_le := (hcoeffs lv lamf q Pv cf hL_c hlv hT (h𝒦 _ hcf)).2.2.2.2.1.le
    have htn : timeI (cn n).s0 (lv.se lamf) τ ∈ Icc (cn n).s0 (lv.se lamf) := timeI_mem_Icc hsn_le hτ
    have ht : timeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 (lv.se lamf) := timeI_mem_Icc hs_le hτ
    have hper_s2 : PerXRaw (N : ℝ) (fun p =>
        Sol0 (cn n) (fun σ => reflFnRaw (Fn n σ)) (αn n) (fun k => -βn n k) (timeI (cn n).s0 (lv.se lamf) τ) p -
        Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun k => -β k) (timeI cf.s0 (lv.se lamf) τ) p) := fun p => by
      have hp_n := (hSol0_main (cn n) (hcn n) _ _ (αn n) (fun k => -βn n k) (αn n) (fun k => -βn n k)
        (hFn_r n).1 (hFn_r n).1 (fun s hs => ⟨(hFn_r n).2.1 s hs, (hFn_r n).2.1 s hs⟩)).2.1.per _ htn p
      have hp_0 := (hSol0_main cf hcf _ _ α (fun k => -β k) α (fun k => -β k)
        hF_r hF_r (fun s hs => ⟨hFlow_r s hs, hFlow_r s hs⟩)).2.1.per _ ht p
      change Sol0 _ _ _ _ _ (p.1 + 2 * π * N, p.2) - Sol0 _ _ _ _ _ (p.1 + 2 * π * N, p.2) = _
      rw [hp_n, hp_0]
    have h2r := hmLeRaw_reflFnRaw hper_s2 h2
    have havg := hmLeRaw_avg hNpos hlo hε.le h1 h2r
    have heq : (fun p => (1 / 2 : ℝ) * ((Sol0 (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ) p -
          Sol0 cf F α β (timeI cf.s0 (lv.se lamf) τ) p) +
        reflFnRaw (fun q => Sol0 (cn n) (fun σ => reflFnRaw (Fn n σ)) (αn n) (fun k => -βn n k) (timeI (cn n).s0 (lv.se lamf) τ) q -
          Sol0 cf (fun σ => reflFnRaw (F σ)) α (fun k => -β k) (timeI cf.s0 (lv.se lamf) τ) q) p)) =
        fun p => SolL (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ) p -
          SolL cf F α β (timeI cf.s0 (lv.se lamf) τ) p := funext fun p => by dsimp [SolL, reflFnRaw]; ring
    rwa [heq] at havg

/-! ### Section 4: Low–High Coupling Operators `coupL` & `coupH` -/

/-- Low-mode coupling forcing `G_L(uL, uH) = P_l(-(c ∂_x uL) - c ∂_x uH + R(uL + uH))`. -/
def coupL (N : ℕ) (csm cr : ℝ → ℝ × ℝ → ℝ) (R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (uL uH : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  projL N (fun q => -((csm s q + cr s q) * dxRaw (uL s) q) -
    (csm s q + cr s q) * dxRaw (uH s) q + R s (fun a => uL s a + uH s a) q) p

/-- High-mode coupling forcing `G_H(uL, uH) = P_H(-(c ∂_x uL) + R(uL + uH))`. -/
def coupH (N : ℕ) (csm cr : ℝ → ℝ × ℝ → ℝ) (R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (uL uH : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  projH N (fun q => -((csm s q + cr s q) * dxRaw (uL s) q) + R s (fun a => uL s a + uH s a) q) p

/-- **Zero-derivative-loss `H^i` coupling bound (`i ∈ {m - 1, m}`, `m ≥ 8`)** (`sqg.tex` l.1935–1940):
for `uL ∈ LowFreq ∩ H^i` and `uH ∈ HighFreq ∩ H^i`, BOTH `coupL` and `coupH` are bounded in `H^i`
by `C_coup * ε * (A_L + A_H)`, uniform in `N ≥ 1`, with `PerX`, `ContinuousOn`, `LowFreq`/`HighFreq`,
and `AEStronglyMeasurable` in time! -/
theorem coupLH_bounds {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m) :
    ∃ C_coup > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {I : Set ℝ}, MeasurableSet I → ∀ {ε : ℝ}, 0 ≤ ε →
      ∀ {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ},
      (∀ s ∈ I, PerX N (csm s) ∧ CmLe P (m + 1) (csm s) ε) →
      (∀ s ∈ I, HmGraph N P m (cr s) ε) →
      (∀ s ∈ I, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
        R s (fun a => f a + t * g a) p = R s f p + t * R s g p) →
      (∀ s ∈ I, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
        ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
        PerX N (R s f) ∧ ContinuousOn (R s f) (univ ×ˢ P.E) ∧ HmLe N P i (R s f) (ε * A)) →
      (∀ p : ℝ × ℝ, p.2 ∈ P.E →
        AEStronglyMeasurable (fun s => csm s p) (volume.restrict I) ∧
        AEStronglyMeasurable (fun s => cr s p) (volume.restrict I) ∧
        ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable (fun s => R s f p) (volume.restrict I)) →
      ∀ {uL uH : ℝ → ℝ × ℝ → ℝ} {i : ℕ}, (i = m - 1 ∨ i = m) →
      ∀ {AL AH : ℝ}, 0 ≤ AL → 0 ≤ AH →
      (∀ s ∈ I, PerX N (uL s)) → (∀ s ∈ I, ContinuousOn (uL s) (univ ×ˢ P.E)) →
      (∀ s ∈ I, HmLe N P i (uL s) AL) → (∀ s ∈ I, LowFreq N P (uL s)) →
      (∀ s ∈ I, PerX N (uH s)) → (∀ s ∈ I, ContinuousOn (uH s) (univ ×ˢ P.E)) →
      (∀ s ∈ I, HmLe N P i (uH s) AH) → (∀ s ∈ I, HighFreq N P (uH s)) →
      (∀ s ∈ I,
        PerX N (coupL N csm cr R uL uH s) ∧ ContinuousOn (coupL N csm cr R uL uH s) (univ ×ˢ P.E) ∧
        LowFreq N P (coupL N csm cr R uL uH s) ∧ HmLe N P i (coupL N csm cr R uL uH s) (C_coup * ε * (AL + AH)) ∧
        PerX N (coupH N csm cr R uL uH s) ∧ ContinuousOn (coupH N csm cr R uL uH s) (univ ×ˢ P.E) ∧
        HighFreq N P (coupH N csm cr R uL uH s) ∧ HmLe N P i (coupH N csm cr R uL uH s) (C_coup * ε * (AL + AH))) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  obtain ⟨C_c1, hCc1_pos, hcomm1⟩ := hmLeRaw_proj_comm_transport hlo hlt (m := m - 1) (by omega) (R := 3 / 2) (by norm_num)
  obtain ⟨C_c2, hCc2_pos, hcomm2⟩ := hmLeRaw_proj_comm_transport hlo hlt (m := m) (by omega) (R := 3 / 2) (by norm_num)
  obtain ⟨C_hm1, hChm1_pos, hmul1⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 2) (by omega)
  obtain ⟨C_sob1, hCsob1_pos, hsob1⟩ := cyl_sobolev_Ck_embedding hlo hlt (m - 3)
  set C_c : ℝ := max C_c1 C_c2
  set C_coup : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3 * (4 * C_c + 2) + 1
  refine ⟨C_coup, by positivity, fun {N} hN {I} _hI {ε} hε {csm cr R} hcsm_bd hcr_bd _hR_lin hR_bd _hpt_meas
    {uL uH i} hi {AL AH} hAL hAH huL_per huL_cont huL_hm huL_low huH_per huH_cont huH_hm huH_high s hs => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hi_ge4 : 4 ≤ i := by omega
  have hi_le_m : i ≤ m := by omega
  have hcomm_i : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ P.E) → HmLeRaw (N : ℝ) P.lo P.hi i f A →
      HmLeRaw (N : ℝ) P.lo P.hi i (projL N (fun q => (csm s q + cr s q) * dxRaw f q)) (C_c * (2 * ε) * A) ∧
      HmLeRaw (N : ℝ) P.lo P.hi i (fun q => (csm s q + cr s q) * dxRaw (projL N f) q) (C_c * (2 * ε) * A) ∧
      HmLeRaw (N : ℝ) P.lo P.hi i
        (fun q => projL N (fun p => (csm s p + cr s p) * dxRaw f p) q -
          (csm s q + cr s q) * dxRaw (projL N f) q) (C_c * (2 * ε) * A) := fun f A hA hp hc hh => by
    have hcsm_cd : ContDiffOn ℝ (i : ℕ) (csm s) (univ ×ˢ P.E) :=
      (hcsm_bd s hs).2.1.of_le (by exact_mod_cast (by omega : i ≤ m + 1))
    have hcsm_b : ∀ k ≤ i, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ k (csm s) (univ ×ˢ P.E) q‖ ≤ ε :=
      fun k hk q hq => (hcsm_bd s hs).2.2 k (by omega) q hq
    have hcr_hm_i : HmLeRaw (N : ℝ) P.lo P.hi i (cr s) ε := hmLeRaw_mono_order hi_le_m (hcr_bd s hs).bound
    rcases hi with rfl | rfl
    · have h := hcomm1 N hN (lowSet N) (lowSet_bound N hN) (csm s) (cr s) f ε ε A hε hε hA
        (hcsm_bd s hs).1 hcsm_cd hcsm_b (hcr_bd s hs).per (hcr_bd s hs).c1.continuousOn hcr_hm_i hp hc hh
      have hle : C_c1 * (ε + ε) * A ≤ C_c * (2 * ε) * A := by
        have : ε + ε = 2 * ε := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hA
      exact ⟨hmLeRaw_mono_bound (by positivity) hle h.1, hmLeRaw_mono_bound (by positivity) hle h.2.1,
        hmLeRaw_mono_bound (by positivity) hle h.2.2⟩
    · have h := hcomm2 N hN (lowSet N) (lowSet_bound N hN) (csm s) (cr s) f ε ε A hε hε hA
        (hcsm_bd s hs).1 hcsm_cd hcsm_b (hcr_bd s hs).per (hcr_bd s hs).c1.continuousOn hcr_hm_i hp hc hh
      have hle : C_c2 * (ε + ε) * A ≤ C_c * (2 * ε) * A := by
        have : ε + ε = 2 * ε := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hA
      exact ⟨hmLeRaw_mono_bound (by positivity) hle h.1, hmLeRaw_mono_bound (by positivity) hle h.2.1,
        hmLeRaw_mono_bound (by positivity) hle h.2.2⟩
  -- `uL + uH` has `PerX`, `ContinuousOn`, `HmLe i (((m + 1) : ℝ) * (AL + AH))`, so `R(uL + uH)` has `PerX`, `ContinuousOn`, `HmLe i`!
  have hsum_per : PerX N (fun a => uL s a + uH s a) := fun a => by
    change uL s (a.1 + 2 * π * N, a.2) + uH s (a.1 + 2 * π * N, a.2) = _; rw [huL_per s hs a, huH_per s hs a]
  have hsum_cont : ContinuousOn (fun a => uL s a + uH s a) (univ ×ˢ P.E) := (huL_cont s hs).add (huH_cont s hs)
  have hsum_hm : HmLe N P i (fun a => uL s a + uH s a) (((i + 1 : ℕ) : ℝ) * (AL + AH)) :=
    hmLeRaw_add hlo hAL hAH
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huL_hm s hs).1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huH_hm s hs).1)
      (huL_hm s hs) (huH_hm s hs)
  have hR_ok := hR_bd s hs i hi (fun a => uL s a + uH s a) (((i + 1 : ℕ) : ℝ) * (AL + AH)) hsum_per hsum_cont hsum_hm
  -- Also `dxRaw (uL s)` and `dxRaw (uH s)` are `PerX`, `ContinuousOn`, and `HmLe (i - 1)` (hence `HmLe 2` for `projLH_basic`!)
  have hsob_uL := hsob1 N (uL s) AL hN hAL (huL_per s hs) (huL_cont s hs) (hmLeRaw_mono_order (by omega) (huL_hm s hs))
  have hsob_uH := hsob1 N (uH s) AH hN hAH (huH_per s hs) (huH_cont s hs) (hmLeRaw_mono_order (by omega) (huH_hm s hs))
  have hcd1_uL : ContDiffOn ℝ (1 : ℕ) (uL s) (univ ×ˢ P.E) :=
    hsob_uL.1.of_le (by exact_mod_cast (by omega : 1 ≤ m - 3))
  have hcd1_uH : ContDiffOn ℝ (1 : ℕ) (uH s) (univ ×ˢ P.E) :=
    hsob_uH.1.of_le (by exact_mod_cast (by omega : 1 ≤ m - 3))
  have hdxL_hm : HmLeRaw (N : ℝ) P.lo P.hi (i - 1) (dxRaw (uL s)) AL :=
    hmLeRaw_dxRaw hNpos hlo hlt (m := i - 1) (huL_per s hs) hcd1_uL
      (show HmLeRaw (N : ℝ) P.lo P.hi (i - 1 + 1) (uL s) AL by
        rw [show i - 1 + 1 = i by omega]; exact huL_hm s hs)
  have hdxH_hm : HmLeRaw (N : ℝ) P.lo P.hi (i - 1) (dxRaw (uH s)) AH :=
    hmLeRaw_dxRaw hNpos hlo hlt (m := i - 1) (huH_per s hs) hcd1_uH
      (show HmLeRaw (N : ℝ) P.lo P.hi (i - 1 + 1) (uH s) AH by
        rw [show i - 1 + 1 = i by omega]; exact huH_hm s hs)
  have hdx_cont_of_c1 : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ (1 : ℕ) g (univ ×ˢ P.E) → ContinuousOn (dxRaw g) (univ ×ˢ P.E) := fun g hg => by
    have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
      rw [hE]
      exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
        (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
        (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
    have hcont_fd : ContinuousOn (fun q => fderivWithin ℝ g (univ ×ˢ P.E) q (1, 0)) (univ ×ˢ P.E) :=
      (hg.continuousOn_fderivWithin huE le_rfl).clm_apply continuousOn_const
    refine hcont_fd.congr fun q hq => ?_
    have hfd := (hg.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hcomp : HasDerivAt (fun x : ℝ => g (x, q.2)) (fderivWithin ℝ g (univ ×ˢ P.E) q (1, 0)) q.1 := by
      have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      have hmaps : MapsTo (fun x : ℝ => (x, q.2)) univ ((univ : Set ℝ) ×ˢ P.E) := fun x _ => ⟨mem_univ x, hq.2⟩
      exact (hfd.comp_hasDerivWithinAt q.1 h1.hasDerivWithinAt hmaps).hasDerivAt univ_mem
    exact hcomp.deriv
  have hdxL_cont : ContinuousOn (dxRaw (uL s)) (univ ×ˢ P.E) := hdx_cont_of_c1 _ hcd1_uL
  have hdxH_cont : ContinuousOn (dxRaw (uH s)) (univ ×ˢ P.E) := hdx_cont_of_c1 _ hcd1_uH
  -- Unprojected integrands `gL, gH` are `PerX`, `ContinuousOn`, and `HmLe (m - 2)` (hence `HmLe 2`!)
  let c_s : ℝ × ℝ → ℝ := fun q => csm s q + cr s q
  have hc_per : PerX N c_s := fun q => by
    change csm s (q.1 + 2 * π * N, q.2) + cr s (q.1 + 2 * π * N, q.2) = _
    rw [(hcsm_bd s hs).1 q, (hcr_bd s hs).per q]
  have hc_cont : ContinuousOn c_s (univ ×ˢ P.E) := (hcsm_bd s hs).2.1.continuousOn.add (hcr_bd s hs).c1.continuousOn
  have hmul_c_hm2 : ∀ (h : ℝ × ℝ → ℝ) (Ah : ℝ), 0 ≤ Ah → PerX N h → ContinuousOn h (univ ×ˢ P.E) →
      HmLeRaw (N : ℝ) P.lo P.hi (m - 2) h Ah →
      ∃ M ≥ 0, HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun q => c_s q * h q) M := fun h Ah hAh hp hc hh => by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε hAh (hcsm_bd s hs).1
      ((hcsm_bd s hs).2.1.of_le (by exact_mod_cast (by omega : m - 2 ≤ m + 1)))
      (fun k hk q hq => (hcsm_bd s hs).2.2 k (by omega) q hq)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hh.1) hh
    have h2 := hmul1 N hN (cr s) h ε Ah hε hAh (hcr_bd s hs).per (hcr_bd s hs).c1.continuousOn
      (hmLeRaw_mono_order (by omega) (hcr_bd s hs).bound) hp hc hh
    have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
    refine ⟨_, ?_, by
      rw [show (fun q => c_s q * h q) = (fun q => csm s q * h q + cr s q * h q) from
        funext fun q => by dsimp [c_s]; ring]
      exact hsum⟩
    positivity
  obtain ⟨M1, hM1, htrL_hm2⟩ := hmul_c_hm2 (dxRaw (uL s)) AL hAL (perXRaw_dxRaw (huL_per s hs)) hdxL_cont (hmLeRaw_mono_order (by omega) hdxL_hm)
  obtain ⟨M2, hM2, htrH_hm2⟩ := hmul_c_hm2 (dxRaw (uH s)) AH hAH (perXRaw_dxRaw (huH_per s hs)) hdxH_cont (hmLeRaw_mono_order (by omega) hdxH_hm)
  have hR_hm2 : HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (R s (fun a => uL s a + uH s a)) (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH))) :=
    hmLeRaw_mono_order (by omega) hR_ok.2.2
  -- Basic `PerX`, `ContinuousOn`, `LowFreq`/`HighFreq` for `coupL` and `coupH` from `projLH_basic` + `projLH_freq_and_idem`!
  let rawL : ℝ × ℝ → ℝ := fun q => -(c_s q * dxRaw (uL s) q) - c_s q * dxRaw (uH s) q + R s (fun a => uL s a + uH s a) q
  let rawH : ℝ × ℝ → ℝ := fun q => -(c_s q * dxRaw (uL s) q) + R s (fun a => uL s a + uH s a) q
  have hrawH_per : PerX N rawH := fun q => by
    change -(c_s (q.1 + 2 * π * N, q.2) * dxRaw (uL s) (q.1 + 2 * π * N, q.2)) + R s _ (q.1 + 2 * π * N, q.2) = _
    rw [hc_per q, perXRaw_dxRaw (huL_per s hs) q, hR_ok.1 q]
  have hrawH_cont : ContinuousOn rawH (univ ×ˢ P.E) := ((hc_cont.mul hdxL_cont).neg).add hR_ok.2.1
  have hrawH_hm2 : ∃ M ≥ 0, HmLeRaw (N : ℝ) P.lo P.hi (m - 2) rawH M := by
    have hn1 := hmLeRaw_smul (-1 : ℝ) hM1 htrL_hm2
    rw [abs_neg, abs_one, one_mul] at hn1
    have hsum := hmLeRaw_add hlo hM1 (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hn1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR_hm2.1) hn1 hR_hm2
    refine ⟨_, ?_, by
      rw [show rawH = (fun q => (-1 : ℝ) * (c_s q * dxRaw (uL s) q) + R s (fun a => uL s a + uH s a) q) from
        funext fun q => by dsimp [rawH]; ring]
      exact hsum⟩
    positivity
  obtain ⟨MH2, hMH2, hrawH_hm2⟩ := hrawH_hm2
  have hrawL_per : PerX N rawL := fun q => by
    change -(c_s (q.1 + 2 * π * N, q.2) * dxRaw (uL s) (q.1 + 2 * π * N, q.2)) -
      c_s (q.1 + 2 * π * N, q.2) * dxRaw (uH s) (q.1 + 2 * π * N, q.2) + R s _ (q.1 + 2 * π * N, q.2) = _
    rw [hc_per q, perXRaw_dxRaw (huL_per s hs) q, perXRaw_dxRaw (huH_per s hs) q, hR_ok.1 q]
  have hrawL_cont : ContinuousOn rawL (univ ×ˢ P.E) := (((hc_cont.mul hdxL_cont).neg).sub (hc_cont.mul hdxH_cont)).add hR_ok.2.1
  have hrawL_hm2 : ∃ M ≥ 0, HmLeRaw (N : ℝ) P.lo P.hi (m - 2) rawL M := by
    have hn2 := hmLeRaw_smul (-1 : ℝ) hM2 htrH_hm2
    rw [abs_neg, abs_one, one_mul] at hn2
    have hsum := hmLeRaw_add hlo hMH2 hM2
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hrawH_hm2.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hn2.1) hrawH_hm2 hn2
    refine ⟨_, ?_, by
      rw [show rawL = (fun q => rawH q + (-1 : ℝ) * (c_s q * dxRaw (uH s) q)) from
        funext fun q => by dsimp [rawL, rawH]; ring]
      exact hsum⟩
    positivity
  obtain ⟨ML2, hML2, hrawL_hm2⟩ := hrawL_hm2
  have hbL := projLH_basic hlo hlt hN (by omega : 2 ≤ m - 2) hML2 hrawL_per hrawL_cont hrawL_hm2
  have hfL := projLH_freq_and_idem hP hN (by omega : 2 ≤ m - 2) hML2 hrawL_per hrawL_cont hrawL_hm2
  have hbH := projLH_basic hlo hlt hN (by omega : 2 ≤ m - 2) hMH2 hrawH_per hrawH_cont hrawH_hm2
  have hfH := projLH_freq_and_idem hP hN (by omega : 2 ≤ m - 2) hMH2 hrawH_per hrawH_cont hrawH_hm2
  -- Sharp `HmLe i` bounds for `coupL` and `coupH` via `hcomm_i`!
  have hcL := hcomm_i (uL s) AL hAL (huL_per s hs) (huL_cont s hs) (huL_hm s hs)
  have hcH := hcomm_i (uH s) AH hAH (huH_per s hs) (huH_cont s hs) (huH_hm s hs)
  have hPR_L := (projLH_basic hlo hlt hN (by omega : 2 ≤ i) (by positivity) hR_ok.1 hR_ok.2.1 hR_ok.2.2).2.2.1
  have hPR_H := (projLH_basic hlo hlt hN (by omega : 2 ≤ i) (by positivity) hR_ok.1 hR_ok.2.1 hR_ok.2.2).2.2.2.2.2.1
  -- Decompose `coupL s = -projL(c dx uL) - projL(c dx uH) + projL(R(uL+uH))` on `univ ×ˢ P.E`!
  have hcoupL_hm : HmLe N P i (coupL N csm cr R uL uH s) (C_coup * ε * (AL + AH)) := by
    have h1 := hmLeRaw_smul (-1 : ℝ) (by positivity) hcL.1
    rw [abs_neg, abs_one, one_mul] at h1
    have h2 := hmLeRaw_smul (-1 : ℝ) (by positivity) hcH.1
    rw [abs_neg, abs_one, one_mul] at h2
    have h12 := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
    have h123 := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h12.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hPR_L.1) h12 hPR_L
    have hae : coupL N csm cr R uL uH s =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        fun q => ((-1 : ℝ) * projL N (fun p => c_s p * dxRaw (uL s) p) q +
          (-1 : ℝ) * projL N (fun p => c_s p * dxRaw (uH s) p) q) +
          projL N (R s (fun a => uL s a + uH s a)) q := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have hq' : q ∈ (univ : Set ℝ) ×ˢ P.E := ⟨mem_univ _, hq.2⟩
      have htrH_per : PerXRaw (N : ℝ) (fun a => c_s a * dxRaw (uH s) a) := fun a => by
        change c_s (a.1 + 2 * π * N, a.2) * dxRaw (uH s) (a.1 + 2 * π * N, a.2) = _
        rw [hc_per a, perXRaw_dxRaw (huH_per s hs) a]
      have htrL_per : PerXRaw (N : ℝ) (fun a => c_s a * dxRaw (uL s) a) := fun a => by
        change c_s (a.1 + 2 * π * N, a.2) * dxRaw (uL s) (a.1 + 2 * π * N, a.2) = _
        rw [hc_per a, perXRaw_dxRaw (huL_per s hs) a]
      have hlin1 := (projLH_linear hP hN (by omega : 2 ≤ m - 2) hMH2 hM2 hrawH_per hrawH_cont hrawH_hm2
        htrH_per (hc_cont.mul hdxH_cont) htrH_hm2 (-1 : ℝ) q hq').1
      have hlin2 := (projLH_linear hP hN (by omega : 2 ≤ m - 2) (by positivity) hM1 hR_ok.1 hR_ok.2.1 hR_hm2
        htrL_per (hc_cont.mul hdxL_cont) htrL_hm2 (-1 : ℝ) q hq').1
      have heq1 : (fun a => rawH a + (-1 : ℝ) * (c_s a * dxRaw (uH s) a)) = rawL := funext fun a => by dsimp [rawH, rawL]; ring
      have heq2 : (fun a => R s (fun b => uL s b + uH s b) a + (-1 : ℝ) * (c_s a * dxRaw (uL s) a)) = rawH := funext fun a => by dsimp [rawH]; ring
      rw [heq1] at hlin1; rw [heq2] at hlin2
      change projL N rawL q = _
      rw [hlin1, hlin2]; ring
    have hcongr : HmLeRaw (N : ℝ) P.lo P.hi i (coupL N csm cr R uL uH s)
        (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL + C_c * (2 * ε) * AH) +
          ((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH))))) := by
      refine ⟨h123.1.congr hae.symm, ?_⟩
      have hsq : hmSqRaw (N : ℝ) P.lo P.hi i i (coupL N csm cr R uL uH s) =
          hmSqRaw (N : ℝ) P.lo P.hi i i (fun q => -1 * projL N (fun p => c_s p * dxRaw (uL s) p) q +
            -1 * projL N (fun p => c_s p * dxRaw (uH s) p) q + projL N (R s (fun a => uL s a + uH s a)) q) := by
        unfold hmSqRaw; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; unfold weakL2Raw; refine iSup_congr fun ψ => ?_
        congr 2; exact integral_congr_ae (hae.mono fun q hq => by dsimp only; rw [hq])
      rw [hsq]; exact h123.2
    refine hmLeRaw_mono_bound (by positivity) ?_ hcongr
    have hi_le : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show i + 1 ≤ m + 1 by omega)
    have hrew : ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL + C_c * (2 * ε) * AH) +
        ((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH)))) =
        (((i + 1 : ℕ) : ℝ) ^ 2 * (2 * C_c) + ((i + 1 : ℕ) : ℝ) ^ 3) * ε * (AL + AH) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε) (add_nonneg hAL hAH)
    have h1' : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      calc ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hi_le 2
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hge1 (by norm_num)
    have h2' : ((i + 1 : ℕ) : ℝ) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hi_le 3
    have hCc_pos : 0 < C_c := lt_of_lt_of_le hCc1_pos (le_max_left _ _)
    dsimp [C_coup]; nlinarith
  -- Decompose `coupH s = [P_l, c ∂_x] uL + P_H(R(uL+uH))` on `univ ×ˢ P.E` (using `projL uL = uL`!)
  have hcoupH_hm : HmLe N P i (coupH N csm cr R uL uH s) (C_coup * ε * (AL + AH)) := by
    have hcomm_L := hcL.2.2
    have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hcomm_L.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hPR_H.1) hcomm_L hPR_H
    have hae : coupH N csm cr R uL uH s =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        fun q => (projL N (fun p => c_s p * dxRaw (uL s) p) q - c_s q * dxRaw (projL N (uL s)) q) +
          projH N (R s (fun a => uL s a + uH s a)) q := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have hq' : q ∈ (univ : Set ℝ) ×ˢ P.E := ⟨mem_univ _, hq.2⟩
      have htrL_per : PerXRaw (N : ℝ) (fun a => c_s a * dxRaw (uL s) a) := fun a => by
        change c_s (a.1 + 2 * π * N, a.2) * dxRaw (uL s) (a.1 + 2 * π * N, a.2) = _
        rw [hc_per a, perXRaw_dxRaw (huL_per s hs) a]
      have hlin := (projLH_linear hP hN (by omega : 2 ≤ m - 2) (by positivity) hM1 hR_ok.1 hR_ok.2.1 hR_hm2
        htrL_per (hc_cont.mul hdxL_cont) htrL_hm2 (-1 : ℝ) q hq').2
      have heq2 : (fun a => R s (fun b => uL s b + uH s b) a + (-1 : ℝ) * (c_s a * dxRaw (uL s) a)) = rawH := funext fun a => by dsimp [rawH]; ring
      rw [heq2] at hlin
      have hsp := (projLH_basic hlo hlt hN (by omega : 2 ≤ m - 2) hM1
        htrL_per (hc_cont.mul hdxL_cont) htrL_hm2).2.2.2.2.2.2 q hq'
      have huL_idem : ∀ x, projL N (uL s) (x, q.2) = uL s (x, q.2) := fun x =>
        ((projLH_freq_and_idem hP hN (by omega : 2 ≤ i) hAL (huL_per s hs) (huL_cont s hs) (huL_hm s hs)).2.2.1
          (huL_low s hs) (x, q.2) ⟨mem_univ _, hq.2⟩).1
      have hdx_idem : dxRaw (projL N (uL s)) q = dxRaw (uL s) q := by
        unfold dxRaw; congr 1; exact funext huL_idem
      change projH N rawH q = _
      rw [hlin, hdx_idem]; linarith
    have hcongr : HmLeRaw (N : ℝ) P.lo P.hi i (coupH N csm cr R uL uH s)
        (((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL + ((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH))))) := by
      refine ⟨hsum.1.congr hae.symm, ?_⟩
      have hsq : hmSqRaw (N : ℝ) P.lo P.hi i i (coupH N csm cr R uL uH s) =
          hmSqRaw (N : ℝ) P.lo P.hi i i (fun q =>
            projL N (fun p => c_s p * dxRaw (uL s) p) q - c_s q * dxRaw (projL N (uL s)) q +
            projH N (R s (fun a => uL s a + uH s a)) q) := by
        unfold hmSqRaw; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1; unfold weakL2Raw; refine iSup_congr fun ψ => ?_
        congr 2; exact integral_congr_ae (hae.mono fun q hq => by dsimp only; rw [hq])
      rw [hsq]; exact hsum.2
    refine hmLeRaw_mono_bound (by positivity) ?_ hcongr
    have hi_le : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show i + 1 ≤ m + 1 by omega)
    have hCc_pos : 0 < C_c := lt_of_lt_of_le hCc1_pos (le_max_left _ _)
    have hAL_le : AL ≤ AL + AH := le_add_of_nonneg_right hAH
    have h1' : ((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_c) * ε * (AL + AH) := by
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      have hip : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 :=
        hi_le.trans (by calc ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_right₀ hge1 (by norm_num))
      calc ((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL)
          = ((i + 1 : ℕ) : ℝ) * (2 * C_c) * ε * AL := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_c) * ε * (AL + AH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hip (by positivity)) hε) hAL_le hAL (by positivity)
    have h2' : ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH)))) ≤
        ((m + 1 : ℕ) : ℝ) ^ 3 * ε * (AL + AH) := by
      have hrew : ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH)))) =
          ((i + 1 : ℕ) : ℝ) ^ 3 * ε * (AL + AH) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi_le 3) hε) (add_nonneg hAL hAH)
    dsimp [C_coup]
    calc ((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL + ((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH))))
        = ((i + 1 : ℕ) : ℝ) * (C_c * (2 * ε) * AL) + ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) * (ε * (((i + 1 : ℕ) : ℝ) * (AL + AH)))) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_c) * ε * (AL + AH) + ((m + 1 : ℕ) : ℝ) ^ 3 * ε * (AL + AH) := add_le_add h1' h2'
      _ ≤ (((m + 1 : ℕ) : ℝ) ^ 3 * (4 * C_c + 2) + 1) * ε * (AL + AH) := by
          have hnn : 0 ≤ ε * (AL + AH) := mul_nonneg hε (add_nonneg hAL hAH)
          nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * C_c by positivity, show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 by positivity]
  exact ⟨hbL.1, hbL.2.1, hfL.1, hcoupL_hm, hbH.2.2.2.1, hbH.2.2.2.2.1, hfH.2.1, hcoupH_hm⟩

/-- Time-measurability of `coupL` and `coupH` on any measurable set `I` (for `uL, uH` measurable,
continuous, `HmLe (m - 1)` with `m ≥ 8`). -/
lemma aestronglyMeasurable_coupLH {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {I : Set ℝ} (hI : MeasurableSet I) {ε : ℝ} (hε : 0 ≤ ε)
    {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hcsm_bd : ∀ s ∈ I, PerX N (csm s) ∧ CmLe P (m + 1) (csm s) ε)
    (hcr_bd : ∀ s ∈ I, HmGraph N P m (cr s) ε)
    (hR_lin : ∀ s ∈ I, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
      R s (fun a => f a + t * g a) p = R s f p + t * R s g p)
    (hR_bd : ∀ s ∈ I, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
      ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
      PerX N (R s f) ∧ ContinuousOn (R s f) (univ ×ˢ P.E) ∧ HmLe N P i (R s f) (ε * A))
    (hpt_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => csm s p) (volume.restrict I) ∧
      AEStronglyMeasurable (fun s => cr s p) (volume.restrict I) ∧
      ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable (fun s => R s f p) (volume.restrict I))
    {uL uH : ℝ → ℝ × ℝ → ℝ} {AL AH : ℝ} (hAL : 0 ≤ AL) (hAH : 0 ≤ AH)
    (huL_per : ∀ s ∈ I, PerX N (uL s)) (huL_cont : ∀ s ∈ I, ContinuousOn (uL s) (univ ×ˢ P.E))
    (huL_hm : ∀ s ∈ I, HmLe N P (m - 1) (uL s) AL)
    (huL_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => uL s p) (volume.restrict I))
    (huL_hmc : ∀ s₁ ∈ I, ∀ δ > 0, ∃ η > 0, ∀ s ∈ I, |s - s₁| < η → HmLe N P (m - 1) (fun p => uL s p - uL s₁ p) δ)
    (huH_per : ∀ s ∈ I, PerX N (uH s)) (huH_cont : ∀ s ∈ I, ContinuousOn (uH s) (univ ×ˢ P.E))
    (huH_hm : ∀ s ∈ I, HmLe N P (m - 1) (uH s) AH)
    (huH_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => uH s p) (volume.restrict I))
    (huH_hmc : ∀ s₁ ∈ I, ∀ δ > 0, ∃ η > 0, ∀ s ∈ I, |s - s₁| < η → HmLe N P (m - 1) (fun p => uH s p - uH s₁ p) δ)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => coupL N csm cr R uL uH s q) (volume.restrict I) ∧
    AEStronglyMeasurable (fun s => coupH N csm cr R uL uH s q) (volume.restrict I) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨C_sob0, hCsob0_pos, hsob0⟩ := cyl_sobolev_Ck_embedding hlo hlt 0
  obtain ⟨C_sob1, hCsob1_pos, hsob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_hm2, hChm2_pos, hmul2⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 2) (by omega)
  -- Helper: `dxRaw (u s) p` is `AEStronglyMeasurable` in `s` as pointwise limit of difference quotients `(u s (x + 1/(k+1), y) - u s (x, y)) * (k + 1)`!
  have hdx_meas : ∀ (u : ℝ → ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ s ∈ I, PerX N (u s)) → (∀ s ∈ I, ContinuousOn (u s) (univ ×ˢ P.E)) →
      (∀ s ∈ I, HmLe N P (m - 1) (u s) A) →
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => u s p) (volume.restrict I)) →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => dxRaw (u s) p) (volume.restrict I) := fun u A hA hp hc hh hm_u p hpE => by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun k : ℕ => fun s => (u s (p.1 + ((k : ℝ) + 1)⁻¹, p.2) - u s p) * ((k : ℝ) + 1))
      (fun k => ((hm_u (p.1 + ((k : ℝ) + 1)⁻¹, p.2) hpE).sub (hm_u p hpE)).mul aestronglyMeasurable_const) ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    have hcd1 := (hsob1 N (u s) A hN hA (hp s hs) (hc s hs) (hmLeRaw_mono_order (by omega) (hh s hs))).1
    have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
      rw [hE]; exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
        (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
        (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
    have hda : DifferentiableAt ℝ (fun x : ℝ => u s (x, p.2)) p.1 := by
      have hfd := (hcd1.differentiableOn (by simp) p ⟨mem_univ _, hpE⟩).hasFDerivWithinAt
      have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hfd.comp_hasDerivWithinAt p.1 h1.hasDerivWithinAt (fun x _ => Set.mk_mem_prod (mem_univ x) hpE)).hasDerivAt univ_mem).differentiableAt
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hda.hasDerivAt).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        (Eventually.of_forall fun k => Set.mem_compl_singleton_iff.2 (inv_ne_zero (by positivity))))
    refine hsl.congr fun k => ?_
    dsimp only [Function.comp_def, slope_def_field]
    rw [inv_inv, smul_eq_mul, mul_comm]
  -- Key Carathéodory step: `s ↦ R s (uL s + uH s) p` is `AEStronglyMeasurable` on `I` because `s ↦ uL s + uH s`
  -- is continuous into `H^{m-1}` (so approximated pointwise on `I` by piecewise-constant-in-`s` values `u(s_k)`
  -- on dyadic intervals, and `R s (u(s_k)) p` is `AEStronglyMeasurable` in `s` by `hpt_meas`!)!
  have hR_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => R s (fun a => uL s a + uH s a) p) (volume.restrict I) := by
    intro p hpE
    -- For each `k : ℕ`, cover `I` by dyadic intervals `[j / 2^k, (j + 1) / 2^k)` (`j : ℤ`), picking a witness
    -- `rep k j ∈ I ∩ Ico (j / 2^k) ((j + 1) / 2^k)` whenever nonempty!
    let cell : ℕ → ℤ → Set ℝ := fun k j => Ico ((j : ℝ) / (2 : ℝ) ^ k) (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k)
    let g_k : ℕ → ℝ → ℝ := fun k s =>
      let j : ℤ := ⌊s * (2 : ℝ) ^ k⌋
      if h : (I ∩ cell k j).Nonempty then
        R s (fun a => uL h.some a + uH h.some a) p
      else 0
    have hgk_meas : ∀ k : ℕ, AEStronglyMeasurable (g_k k) (volume.restrict I) := fun k => by
      -- `g_k k` agrees on each countable measurable cell `cell k j` with `s ↦ R s (const_fn) p`!
      have hpiece : ∀ j : ℤ, AEStronglyMeasurable (fun s => (cell k j).indicator (g_k k) s) (volume.restrict I) := fun j => by
        by_cases hne : (I ∩ cell k j).Nonempty
        · refine (((hpt_meas p hpE).2.2 (fun a => uL hne.some a + uH hne.some a)).indicator (s := cell k j) measurableSet_Ico).congr ?_
          filter_upwards with s
          by_cases hs : s ∈ cell k j
          · have hj_eq : ⌊s * (2 : ℝ) ^ k⌋ = j := by
              rw [Int.floor_eq_iff]
              have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              constructor
              · exact (div_le_iff₀ h2p).1 hs.1
              · have := (lt_div_iff₀ h2p).1 hs.2; push_cast at this; exact this
            simp only [Set.indicator_of_mem hs, g_k, hj_eq, hne, ↓reduceDIte]
          · simp [Set.indicator_of_notMem hs]
        · refine aestronglyMeasurable_const (b := (0 : ℝ)) |>.congr ?_
          filter_upwards with s
          by_cases hs : s ∈ cell k j
          · have hj_eq : ⌊s * (2 : ℝ) ^ k⌋ = j := by
              rw [Int.floor_eq_iff]
              have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              constructor
              · exact (div_le_iff₀ h2p).1 hs.1
              · have := (lt_div_iff₀ h2p).1 hs.2; push_cast at this; exact this
            simp only [Set.indicator_of_mem hs, g_k, hj_eq, hne, ↓reduceDIte]
          · simp [Set.indicator_of_notMem hs]
      -- Cover `ℝ` by `⋃ j : ℤ, cell k j`, take limit of finite sums `∑ j ∈ Icc (-K) K`!
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun K : ℕ => fun s => ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (cell k j).indicator (g_k k) s)
        (fun K => Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(K : ℤ)) (K : ℤ)) fun j _ => hpiece j) ?_
      filter_upwards with s
      refine tendsto_atTop_of_eventually_const (i₀ := (⌊s * (2 : ℝ) ^ k⌋.natAbs)) fun K hK => ?_
      set j₀ : ℤ := ⌊s * (2 : ℝ) ^ k⌋
      have hs_j0 : s ∈ cell k j₀ := by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        refine ⟨(div_le_iff₀ h2p).2 (Int.floor_le _), (lt_div_iff₀ h2p).2 (by push_cast; exact Int.lt_floor_add_one _)⟩
      have hj0_mem : j₀ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single j₀]
      · simp [Set.indicator_of_mem hs_j0]
      · intro j _ hjj0
        have hnot : s ∉ cell k j := fun hsj => by
          have hj_eq : j₀ = j := by
            rw [Int.floor_eq_iff]; have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            exact ⟨(div_le_iff₀ h2p).1 hsj.1, by have := (lt_div_iff₀ h2p).1 hsj.2; push_cast at this; exact this⟩
          exact hjj0 hj_eq.symm
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd hj0_mem h
    -- Pointwise convergence `g_k k s → R s (uL s + uH s) p` for EVERY `s ∈ I`!
    refine aestronglyMeasurable_of_tendsto_ae atTop hgk_meas ?_
    filter_upwards [ae_restrict_mem hI] with s hs
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set C_d : ℝ := C_sob0 * ε * ((m : ℕ) : ℝ) + 1
    have hCd_pos : 0 < C_d := by positivity
    obtain ⟨ηL, hηL, hL_c⟩ := huL_hmc s hs (δ / (2 * C_d)) (by positivity)
    obtain ⟨ηH, hηH, hH_c⟩ := huH_hmc s hs (δ / (2 * C_d)) (by positivity)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((min ηL ηH)⁻¹)
    refine ⟨k₀, fun k hk => ?_⟩
    set j : ℤ := ⌊s * (2 : ℝ) ^ k⌋
    have hs_cell : s ∈ cell k j := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      exact ⟨(div_le_iff₀ h2p).2 (Int.floor_le _), (lt_div_iff₀ h2p).2 (by push_cast; exact Int.lt_floor_add_one _)⟩
    have hne : (I ∩ cell k j).Nonempty := ⟨s, hs, hs_cell⟩
    set s' := hne.some
    have hs'I : s' ∈ I := hne.some_mem.1
    have hs'c : s' ∈ cell k j := hne.some_mem.2
    have hdist_ss' : |s' - s| < min ηL ηH := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlen : |s' - s| ≤ ((2 : ℝ) ^ k)⁻¹ := by
        have h1 : ((j : ℝ) / (2 : ℝ) ^ k) ≤ s' := hs'c.1
        have h2 : s' < (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k) := hs'c.2
        have h3 : ((j : ℝ) / (2 : ℝ) ^ k) ≤ s := hs_cell.1
        have h4 : s < (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k) := hs_cell.2
        have hdiff : (((j + 1 : ℤ) : ℝ) / (2 : ℝ) ^ k) - ((j : ℝ) / (2 : ℝ) ^ k) = ((2 : ℝ) ^ k)⁻¹ := by
          push_cast; field_simp [h2p.ne']; ring
        rw [abs_le]; constructor <;> linarith
      have hk_gt : (min ηL ηH)⁻¹ < (2 : ℝ) ^ k := by
        have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
        exact lt_of_lt_of_le hk₀ ((Nat.cast_le.2 hk).trans h1.le)
      have hinv : ((2 : ℝ) ^ k)⁻¹ < min ηL ηH := by
        rw [inv_lt_comm₀ h2p (lt_min hηL hηH)]; exact hk_gt
      exact hlen.trans_lt hinv
    have hL_d := hL_c s' hs'I (hdist_ss'.trans_le (min_le_left _ _))
    have hH_d := hH_c s' hs'I (hdist_ss'.trans_le (min_le_right _ _))
    have hsum_d := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hL_d.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hH_d.1) hL_d hH_d
    have hper_d : PerX N (fun a => (uL s' a - uL s a) + (uH s' a - uH s a)) := fun a => by
      change (uL s' (a.1 + 2 * π * N, a.2) - uL s (a.1 + 2 * π * N, a.2)) +
        (uH s' (a.1 + 2 * π * N, a.2) - uH s (a.1 + 2 * π * N, a.2)) = _
      rw [huL_per s' hs'I a, huL_per s hs a, huH_per s' hs'I a, huH_per s hs a]
    have hc_d : ContinuousOn (fun a => (uL s' a - uL s a) + (uH s' a - uH s a)) (univ ×ˢ P.E) :=
      ((huL_cont s' hs'I).sub (huL_cont s hs)).add ((huH_cont s' hs'I).sub (huH_cont s hs))
    have hRd := hR_bd s hs (m - 1) (Or.inl rfl) _ _ hper_d hc_d hsum_d
    have hlin := hR_lin s hs (fun a => uL s a + uH s a) (fun a => (uL s' a - uL s a) + (uH s' a - uH s a)) 1 p hpE
    have hadd_eq : (fun a => (uL s a + uH s a) + 1 * ((uL s' a - uL s a) + (uH s' a - uH s a))) =
        fun a => uL s' a + uH s' a := funext fun a => by ring
    rw [hadd_eq, one_mul] at hlin
    have hdiff_R : g_k k s - R s (fun a => uL s a + uH s a) p =
        R s (fun a => (uL s' a - uL s a) + (uH s' a - uH s a)) p := by
      have hgk_eq : g_k k s = R s (fun a => uL s' a + uH s' a) p := by
        change (if h : (I ∩ cell k j).Nonempty then R s (fun a => uL h.some a + uH h.some a) p else 0) = _
        simp only [hne, ↓reduceDIte]; rfl
      rw [hgk_eq]; linarith
    rw [Real.dist_eq, hdiff_R]
    have hpt_bd := (hsob0 N _ _ hN (by positivity) hRd.1 hRd.2.1 (hmLeRaw_mono_order (by omega) hRd.2.2)).2 0 le_rfl p ⟨mem_univ _, hpE⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hpt_bd
    have hrew : C_sob0 * (ε * (((m - 1 + 1 : ℕ) : ℝ) * (δ / (2 * C_d) + δ / (2 * C_d)))) =
        (C_sob0 * ε * ((m : ℕ) : ℝ)) * (δ / C_d) := by
      have hm1 : (m - 1 + 1 : ℕ) = m := by omega
      rw [hm1]; ring
    rw [hrew] at hpt_bd
    have hlt1 : (C_sob0 * ε * ((m : ℕ) : ℝ)) * (δ / C_d) < δ := by
      calc (C_sob0 * ε * ((m : ℕ) : ℝ)) * (δ / C_d)
          < C_d * (δ / C_d) := mul_lt_mul_of_pos_right (by dsimp [C_d]; linarith) (div_pos hδ hCd_pos)
        _ = δ := mul_div_cancel₀ δ hCd_pos.ne'
    exact hpt_bd.trans_lt hlt1
  -- Combine via `aestronglyMeasurable_projLH`!
  have hrawL_ok : ∀ s ∈ I, ∃ A ≥ 0, PerXRaw (N : ℝ) (fun p =>
      -((csm s p + cr s p) * dxRaw (uL s) p) - (csm s p + cr s p) * dxRaw (uH s) p + R s (fun a => uL s a + uH s a) p) ∧
      ContinuousOn (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) - (csm s p + cr s p) * dxRaw (uH s) p +
        R s (fun a => uL s a + uH s a) p) (univ ×ˢ P.E) ∧
      HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) -
        (csm s p + cr s p) * dxRaw (uH s) p + R s (fun a => uL s a + uH s a) p) A := by
    intro s hs
    have hc_per : PerX N (fun p => csm s p + cr s p) := fun p => by
      change csm s (p.1 + 2 * π * N, p.2) + cr s (p.1 + 2 * π * N, p.2) = _
      rw [(hcsm_bd s hs).1 p, (hcr_bd s hs).per p]
    have hc_c := (hcsm_bd s hs).2.1.continuousOn.add (hcr_bd s hs).c1.continuousOn
    have hdx_c : ∀ (u : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX N u → ContinuousOn u (univ ×ˢ P.E) → HmLe N P (m - 1) u A →
        ContinuousOn (dxRaw u) (univ ×ˢ P.E) ∧ ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E) := fun u A hA hp hc hh => by
      have hcd1 := (hsob1 N u A hN hA hp hc (hmLeRaw_mono_order (by omega) hh)).1
      have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
        have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
        rw [hE]; exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
          (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
          (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
      refine ⟨?_, hcd1⟩
      have hfd_cont : ContinuousOn (fun q => fderivWithin ℝ u (univ ×ˢ P.E) q ((1 : ℝ), (0 : ℝ))) (univ ×ˢ P.E) :=
        (hcd1.continuousOn_fderivWithin huE (by simp)).clm_apply continuousOn_const
      refine hfd_cont.congr fun q hq => ?_
      have hfd := (hcd1.differentiableOn (by simp) q hq).hasFDerivWithinAt
      have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact ((hfd.comp_hasDerivWithinAt q.1 h1.hasDerivWithinAt (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)).hasDerivAt univ_mem).deriv
    have hdxL_ci := hdx_c (uL s) AL hAL (huL_per s hs) (huL_cont s hs) (huL_hm s hs)
    have hdxH_ci := hdx_c (uH s) AH hAH (huH_per s hs) (huH_cont s hs) (huH_hm s hs)
    have hdxL_c := hdxL_ci.1
    have hdxH_c := hdxH_ci.1
    have hdxL_h := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 2) (huL_per s hs) hdxL_ci.2
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 2 + 1) (uL s) AL by rw [show m - 2 + 1 = m - 1 by omega]; exact huL_hm s hs)
    have hdxH_h := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 2) (huH_per s hs) hdxH_ci.2
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 2 + 1) (uH s) AH by rw [show m - 2 + 1 = m - 1 by omega]; exact huH_hm s hs)
    have hmul_c : ∀ (h : ℝ × ℝ → ℝ) (Ah : ℝ), 0 ≤ Ah → PerX N h → ContinuousOn h (univ ×ˢ P.E) →
        HmLeRaw (N : ℝ) P.lo P.hi (m - 2) h Ah → ∃ M ≥ 0, HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun q => (csm s q + cr s q) * h q) M :=
      fun h Ah hAh hp hc hh => by
        have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε hAh (hcsm_bd s hs).1
          ((hcsm_bd s hs).2.1.of_le (by exact_mod_cast (by omega : m - 2 ≤ m + 1)))
          (fun k hk q hq => (hcsm_bd s hs).2.2 k (by omega) q hq)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hh.1) hh
        have h2 := hmul2 N hN (cr s) h ε Ah hε hAh (hcr_bd s hs).per (hcr_bd s hs).c1.continuousOn
          (hmLeRaw_mono_order (by omega) (hcr_bd s hs).bound) hp hc hh
        have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
        refine ⟨_, ?_, by
          rw [show (fun q => (csm s q + cr s q) * h q) = (fun q => csm s q * h q + cr s q * h q) from
            funext fun q => by ring]
          exact hsum⟩
        positivity
    obtain ⟨M1, hM1, h1⟩ := hmul_c _ AL hAL (perXRaw_dxRaw (huL_per s hs)) hdxL_c hdxL_h
    obtain ⟨M2, hM2, h2⟩ := hmul_c _ AH hAH (perXRaw_dxRaw (huH_per s hs)) hdxH_c hdxH_h
    have hsum_u := hmLeRaw_add hlo hAL hAH
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huL_hm s hs).1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huH_hm s hs).1) (huL_hm s hs) (huH_hm s hs)
    have hsum_per : PerX N (fun a => uL s a + uH s a) := fun a => by
      change uL s (a.1 + 2 * π * N, a.2) + uH s (a.1 + 2 * π * N, a.2) = _
      rw [huL_per s hs a, huH_per s hs a]
    have hR_ok := hR_bd s hs (m - 1) (Or.inl rfl) _ _ hsum_per ((huL_cont s hs).add (huH_cont s hs)) hsum_u
    have hn1 := hmLeRaw_smul (-1 : ℝ) hM1 h1; rw [abs_neg, abs_one, one_mul] at hn1
    have hn2 := hmLeRaw_smul (-1 : ℝ) hM2 h2; rw [abs_neg, abs_one, one_mul] at hn2
    have h12 := hmLeRaw_add hlo hM1 hM2 (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hn1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hn2.1) hn1 hn2
    have hR2 := hmLeRaw_mono_order (by omega : m - 2 ≤ m - 1) hR_ok.2.2
    have h123 := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h12.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) h12 hR2
    have h123_eq := h123
    rw [show (fun p => ((-1 : ℝ) * ((csm s p + cr s p) * dxRaw (uL s) p) +
            (-1 : ℝ) * ((csm s p + cr s p) * dxRaw (uH s) p)) + R s (fun a => uL s a + uH s a) p) =
          (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) -
            (csm s p + cr s p) * dxRaw (uH s) p + R s (fun a => uL s a + uH s a) p) from
        funext fun a => by ring] at h123_eq
    refine ⟨_, by positivity, ?_, (((hc_c.mul hdxL_c).neg).sub (hc_c.mul hdxH_c)).add hR_ok.2.1, h123_eq⟩
    intro a
    change -((csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw (uL s) (a.1 + 2 * π * N, a.2)) -
      (csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw (uH s) (a.1 + 2 * π * N, a.2) +
      R s _ (a.1 + 2 * π * N, a.2) = _
    rw [(hcsm_bd s hs).1 a, (hcr_bd s hs).per a, perXRaw_dxRaw (huL_per s hs) a, perXRaw_dxRaw (huH_per s hs) a, hR_ok.1 a]
  have hrawH_ok : ∀ s ∈ I, ∃ A ≥ 0, PerXRaw (N : ℝ) (fun p =>
      -((csm s p + cr s p) * dxRaw (uL s) p) + R s (fun a => uL s a + uH s a) p) ∧
      ContinuousOn (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) + R s (fun a => uL s a + uH s a) p) (univ ×ˢ P.E) ∧
      HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) +
        R s (fun a => uL s a + uH s a) p) A := by
    intro s hs
    have hc_per : PerX N (fun p => csm s p + cr s p) := fun p => by
      change csm s (p.1 + 2 * π * N, p.2) + cr s (p.1 + 2 * π * N, p.2) = _
      rw [(hcsm_bd s hs).1 p, (hcr_bd s hs).per p]
    have hc_c := (hcsm_bd s hs).2.1.continuousOn.add (hcr_bd s hs).c1.continuousOn
    have hcd1 := (hsob1 N (uL s) AL hN hAL (huL_per s hs) (huL_cont s hs) (hmLeRaw_mono_order (by omega) (huL_hm s hs))).1
    have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
      rw [hE]; exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
        (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
        (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
    have hdxL_c : ContinuousOn (dxRaw (uL s)) (univ ×ˢ P.E) :=
      ((hcd1.continuousOn_fderivWithin huE le_rfl).clm_apply continuousOn_const).congr fun q hq => by
        have hfd := (hcd1.differentiableOn (by simp) q hq).hasFDerivWithinAt
        have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        exact ((hfd.comp_hasDerivWithinAt q.1 h1.hasDerivWithinAt (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)).hasDerivAt univ_mem).deriv
    have hdxL_h := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 2) (huL_per s hs) hcd1
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 2 + 1) (uL s) AL by rw [show m - 2 + 1 = m - 1 by omega]; exact huL_hm s hs)
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε hAL (hcsm_bd s hs).1
      ((hcsm_bd s hs).2.1.of_le (by exact_mod_cast (by omega : m - 2 ≤ m + 1)))
      (fun k hk q hq => (hcsm_bd s hs).2.2 k (by omega) q hq)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hdxL_h.1) hdxL_h
    have h2 := hmul2 N hN (cr s) (dxRaw (uL s)) ε AL hε hAL (hcr_bd s hs).per (hcr_bd s hs).c1.continuousOn
      (hmLeRaw_mono_order (by omega) (hcr_bd s hs).bound) (perXRaw_dxRaw (huL_per s hs)) hdxL_c hdxL_h
    have h12 := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
    have htr := hmLeRaw_smul (-1 : ℝ) (by positivity) h12
    rw [abs_neg, abs_one, one_mul, show (fun q => (-1 : ℝ) * (csm s q * dxRaw (uL s) q + cr s q * dxRaw (uL s) q)) =
        (fun q => -((csm s q + cr s q) * dxRaw (uL s) q)) from funext fun a => by ring] at htr
    have hsum_u := hmLeRaw_add hlo hAL hAH
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huL_hm s hs).1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact (huH_hm s hs).1) (huL_hm s hs) (huH_hm s hs)
    have hR_ok := hR_bd s hs (m - 1) (Or.inl rfl) (fun a => uL s a + uH s a) _
      (fun a => by change uL s (a.1 + 2 * π * N, a.2) + uH s (a.1 + 2 * π * N, a.2) = _; rw [huL_per s hs a, huH_per s hs a])
      ((huL_cont s hs).add (huH_cont s hs)) hsum_u
    have hR2 := hmLeRaw_mono_order (by omega : m - 2 ≤ m - 1) hR_ok.2.2
    have hall := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htr.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) htr hR2
    exact ⟨_, by positivity,
      fun a => by
        change -((csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw (uL s) (a.1 + 2 * π * N, a.2)) + R s _ (a.1 + 2 * π * N, a.2) = _
        rw [(hcsm_bd s hs).1 a, (hcr_bd s hs).per a, perXRaw_dxRaw (huL_per s hs) a, hR_ok.1 a],
      ((hc_c.mul hdxL_c).neg).add hR_ok.2.1, hall⟩
  have hmL := (aestronglyMeasurable_projLH hP hN (by omega : 2 ≤ m - 2) hI hrawL_ok
    (fun p hpE =>
      ((((((hpt_meas p hpE).1.add (hpt_meas p hpE).2.1).mul (hdx_meas uL AL hAL huL_per huL_cont huL_hm huL_meas p hpE)).neg).sub
        (((hpt_meas p hpE).1.add (hpt_meas p hpE).2.1).mul (hdx_meas uH AH hAH huH_per huH_cont huH_hm huH_meas p hpE))).add
        (hR_meas p hpE))) hq).1
  have hmH := (aestronglyMeasurable_projLH hP hN (by omega : 2 ≤ m - 2) hI hrawH_ok
    (fun p hpE =>
      (((((hpt_meas p hpE).1.add (hpt_meas p hpE).2.1).mul (hdx_meas uL AL hAL huL_per huL_cont huL_hm huL_meas p hpE)).neg).add
        (hR_meas p hpE))) hq).2
  exact ⟨hmL, hmH⟩

private lemma dxRaw_linear_of_contDiffOn {P : Profile} {u₁ u₂ : ℝ × ℝ → ℝ} (t : ℝ)
    (h1 : ContDiffOn ℝ (1 : ℕ) u₁ (univ ×ˢ P.E)) (h2 : ContDiffOn ℝ (1 : ℕ) u₂ (univ ×ˢ P.E))
    {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    dxRaw (fun q => u₁ q + t * u₂ q) p = dxRaw u₁ p + t * dxRaw u₂ p := by
  have hd : ∀ u : ℝ × ℝ → ℝ, ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E) →
      DifferentiableAt ℝ (fun x : ℝ => u (x, p.2)) p.1 := fun u hu => by
    have hfd := (hu.differentiableOn (by simp) p ⟨mem_univ _, hp⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hfd.comp_hasDerivWithinAt p.1 hline.hasDerivWithinAt
      (fun x _ => Set.mk_mem_prod (mem_univ x) hp)).hasDerivAt univ_mem).differentiableAt
  unfold dxRaw
  have hda1 := hd u₁ h1
  have hda2 := hd u₂ h2
  change deriv (fun x => u₁ (x, p.2) + t * u₂ (x, p.2)) p.1 = _
  rw [deriv_fun_add hda1 (hda2.const_mul t), deriv_const_mul t hda2]

private lemma dxRaw_reflFnRaw_of_contDiffOn {P : Profile} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E)) {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    dxRaw (reflFnRaw u) p = dxRaw u (-p) := by
  have hnp : (-p).2 ∈ P.E := by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp
  have hfd := (hu.differentiableOn (by simp) (-p) ⟨mem_univ _, hnp⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun x : ℝ => (x, -p.2)) ((1 : ℝ), (0 : ℝ)) (-p.1) :=
    (hasDerivAt_id (-p.1)).prodMk (hasDerivAt_const (-p.1) (-p.2))
  have h0 : HasDerivAt (fun x : ℝ => u (x, -p.2)) (fderivWithin ℝ u (univ ×ˢ P.E) (-p) (1, 0)) (-p.1) :=
    (hfd.comp_hasDerivWithinAt (-p.1) hline.hasDerivWithinAt
      (fun x _ => Set.mk_mem_prod (mem_univ x) hnp)).hasDerivAt univ_mem
  have hda : HasDerivAt (fun x : ℝ => u (x, -p.2)) (dxRaw u (-p)) (-p.1) := by
    have hd : deriv (fun x : ℝ => u (x, -p.2)) (-p.1) = fderivWithin ℝ u (univ ×ˢ P.E) (-p) (1, 0) := h0.deriv
    exact h0.congr_deriv hd.symm
  have h1 : HasDerivAt (fun x : ℝ => -u (-x, -p.2)) (-(dxRaw u (-p) * (-1))) p.1 :=
    (hda.comp p.1 (hasDerivAt_neg p.1)).neg
  have hcomp : HasDerivAt (fun x : ℝ => -u (-x, -p.2)) (dxRaw u (-p)) p.1 :=
    h1.congr_deriv (by ring)
  exact hcomp.deriv

/-- **Linearity of `coupL` and `coupH`** at any fixed time `s` with `p.2 ∈ P.E`. -/
theorem coupLH_linear {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {ε : ℝ} (hε : 0 ≤ ε)
    {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {s : ℝ}
    (hcsm_bd : PerX N (csm s) ∧ CmLe P (m + 1) (csm s) ε)
    (hcr_bd : HmGraph N P m (cr s) ε)
    (hR_lin : ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
      R s (fun a => f a + t * g a) p = R s f p + t * R s g p)
    (hR_bd : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f → ContinuousOn f (univ ×ˢ P.E) →
      HmLe N P (m - 1) f A →
      PerX N (R s f) ∧ ContinuousOn (R s f) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (R s f) (ε * A))
    {uL₁ uH₁ uL₂ uH₂ : ℝ → ℝ × ℝ → ℝ} {AL₁ AH₁ AL₂ AH₂ : ℝ}
    (hAL₁ : 0 ≤ AL₁) (hAH₁ : 0 ≤ AH₁) (hAL₂ : 0 ≤ AL₂) (hAH₂ : 0 ≤ AH₂)
    (huL₁ : PerX N (uL₁ s) ∧ ContinuousOn (uL₁ s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uL₁ s) AL₁)
    (huH₁ : PerX N (uH₁ s) ∧ ContinuousOn (uH₁ s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uH₁ s) AH₁)
    (huL₂ : PerX N (uL₂ s) ∧ ContinuousOn (uL₂ s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uL₂ s) AL₂)
    (huH₂ : PerX N (uH₂ s) ∧ ContinuousOn (uH₂ s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uH₂ s) AH₂)
    (t : ℝ) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    coupL N csm cr R (fun σ p => uL₁ σ p + t * uL₂ σ p) (fun σ p => uH₁ σ p + t * uH₂ σ p) s q =
      coupL N csm cr R uL₁ uH₁ s q + t * coupL N csm cr R uL₂ uH₂ s q ∧
    coupH N csm cr R (fun σ p => uL₁ σ p + t * uL₂ σ p) (fun σ p => uH₁ σ p + t * uH₂ σ p) s q =
      coupH N csm cr R uL₁ uH₁ s q + t * coupH N csm cr R uL₂ uH₂ s q := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨_, _, hsob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨_, _, hmul2⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 2) (by omega)
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
    rw [hE]; exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
      (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
      (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
  have hraw_ok : ∀ (uL uH : ℝ × ℝ → ℝ) (AL AH : ℝ), 0 ≤ AL → 0 ≤ AH →
      (PerX N uL ∧ ContinuousOn uL (univ ×ˢ P.E) ∧ HmLe N P (m - 1) uL AL) →
      (PerX N uH ∧ ContinuousOn uH (univ ×ˢ P.E) ∧ HmLe N P (m - 1) uH AH) →
      (ContDiffOn ℝ (1 : ℕ) uL (univ ×ˢ P.E) ∧ ContDiffOn ℝ (1 : ℕ) uH (univ ×ˢ P.E)) ∧
      (∃ M ≥ 0, PerXRaw (N : ℝ) (fun p => -((csm s p + cr s p) * dxRaw uL p) - (csm s p + cr s p) * dxRaw uH p + R s (fun a => uL a + uH a) p) ∧
        ContinuousOn (fun p => -((csm s p + cr s p) * dxRaw uL p) - (csm s p + cr s p) * dxRaw uH p + R s (fun a => uL a + uH a) p) (univ ×ˢ P.E) ∧
        HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun p => -((csm s p + cr s p) * dxRaw uL p) - (csm s p + cr s p) * dxRaw uH p + R s (fun a => uL a + uH a) p) M) ∧
      (∃ M ≥ 0, PerXRaw (N : ℝ) (fun p => -((csm s p + cr s p) * dxRaw uL p) + R s (fun a => uL a + uH a) p) ∧
        ContinuousOn (fun p => -((csm s p + cr s p) * dxRaw uL p) + R s (fun a => uL a + uH a) p) (univ ×ˢ P.E) ∧
        HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun p => -((csm s p + cr s p) * dxRaw uL p) + R s (fun a => uL a + uH a) p) M) := by
    intro uL uH AL AH hAL hAH huL huH
    have hc_per : PerX N (fun p => csm s p + cr s p) := fun p => by
      change csm s (p.1 + 2 * π * N, p.2) + cr s (p.1 + 2 * π * N, p.2) = _; rw [hcsm_bd.1 p, hcr_bd.per p]
    have hc_c := hcsm_bd.2.1.continuousOn.add hcr_bd.c1.continuousOn
    have hcdL := (hsob1 N uL AL hN hAL huL.1 huL.2.1 (hmLeRaw_mono_order (by omega) huL.2.2)).1
    have hcdH := (hsob1 N uH AH hN hAH huH.1 huH.2.1 (hmLeRaw_mono_order (by omega) huH.2.2)).1
    have hdx_c : ∀ u, ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E) → ContinuousOn (dxRaw u) (univ ×ˢ P.E) := fun u hcd =>
      ((hcd.continuousOn_fderivWithin huE (by simp)).clm_apply continuousOn_const).congr fun p hp => by
        have hfd := (hcd.differentiableOn (by simp) p hp).hasFDerivWithinAt
        have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hfd.comp_hasDerivWithinAt p.1 h1.hasDerivWithinAt (fun x _ => Set.mk_mem_prod (mem_univ x) hp.2)).hasDerivAt univ_mem).deriv
    have hdxL_h := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 2) huL.1 hcdL
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 2 + 1) uL AL by rw [show m - 2 + 1 = m - 1 by omega]; exact huL.2.2)
    have hdxH_h := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 2) huH.1 hcdH
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 2 + 1) uH AH by rw [show m - 2 + 1 = m - 1 by omega]; exact huH.2.2)
    have hmul_c : ∀ (h : ℝ × ℝ → ℝ) (Ah : ℝ), 0 ≤ Ah → PerX N h → ContinuousOn h (univ ×ˢ P.E) →
        HmLeRaw (N : ℝ) P.lo P.hi (m - 2) h Ah → ∃ M ≥ 0, HmLeRaw (N : ℝ) P.lo P.hi (m - 2) (fun q => (csm s q + cr s q) * h q) M :=
      fun h Ah hAh hp hc hh => by
        have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε hAh hcsm_bd.1
          (hcsm_bd.2.1.of_le (by exact_mod_cast (by omega : m - 2 ≤ m + 1)))
          (fun k hk p hp => hcsm_bd.2.2 k (by omega) p hp)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hh.1) hh
        have h2 := hmul2 N hN (cr s) h ε Ah hε hAh hcr_bd.per hcr_bd.c1.continuousOn
          (hmLeRaw_mono_order (by omega) hcr_bd.bound) hp hc hh
        have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
          (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
        have hsum' := hsum
        rw [show (fun p => csm s p * h p + cr s p * h p) = (fun p => (csm s p + cr s p) * h p) from funext fun a => by ring] at hsum'
        exact ⟨_, by positivity, hsum'⟩
    obtain ⟨M1, hM1, hm1⟩ := hmul_c (dxRaw uL) AL hAL (perXRaw_dxRaw huL.1) (hdx_c uL hcdL) hdxL_h
    obtain ⟨M2, hM2, hm2⟩ := hmul_c (dxRaw uH) AH hAH (perXRaw_dxRaw huH.1) (hdx_c uH hcdH) hdxH_h
    have hsum_u := hmLeRaw_add hlo hAL hAH
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact huL.2.2.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact huH.2.2.1) huL.2.2 huH.2.2
    have hR_ok := hR_bd (fun a => uL a + uH a) _ (fun a => by change uL (a.1 + 2 * π * N, a.2) + uH (a.1 + 2 * π * N, a.2) = _; rw [huL.1 a, huH.1 a])
      (huL.2.1.add huH.2.1) hsum_u
    have hR2 := hmLeRaw_mono_order (by omega : m - 2 ≤ m - 1) hR_ok.2.2
    have hm1n := hmLeRaw_smul (-1 : ℝ) hM1 hm1; rw [abs_neg, abs_one, one_mul] at hm1n
    have hm2n := hmLeRaw_smul (-1 : ℝ) hM2 hm2; rw [abs_neg, abs_one, one_mul] at hm2n
    have h12 := hmLeRaw_add hlo hM1 hM2
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm1n.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm2n.1) hm1n hm2n
    have hL123 := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h12.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) h12 hR2
    rw [show (fun p => ((-1 : ℝ) * ((csm s p + cr s p) * dxRaw uL p) + (-1 : ℝ) * ((csm s p + cr s p) * dxRaw uH p)) + R s (fun a => uL a + uH a) p) =
        (fun p => -((csm s p + cr s p) * dxRaw uL p) - (csm s p + cr s p) * dxRaw uH p + R s (fun a => uL a + uH a) p) from funext fun a => by ring] at hL123
    have hH13 := hmLeRaw_add hlo hM1 (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm1n.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) hm1n hR2
    rw [show (fun p => (-1 : ℝ) * ((csm s p + cr s p) * dxRaw uL p) + R s (fun a => uL a + uH a) p) =
        (fun p => -((csm s p + cr s p) * dxRaw uL p) + R s (fun a => uL a + uH a) p) from funext fun a => by ring] at hH13
    refine ⟨⟨hcdL, hcdH⟩,
      ⟨_, by positivity, fun a => by
        change -((csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw uL (a.1 + 2 * π * N, a.2)) -
          (csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw uH (a.1 + 2 * π * N, a.2) + R s _ (a.1 + 2 * π * N, a.2) = _
        rw [hcsm_bd.1 a, hcr_bd.per a, perXRaw_dxRaw huL.1 a, perXRaw_dxRaw huH.1 a, hR_ok.1 a],
        (((hc_c.mul (hdx_c uL hcdL)).neg).sub (hc_c.mul (hdx_c uH hcdH))).add hR_ok.2.1, hL123⟩,
      ⟨_, by positivity, fun a => by
        change -((csm s (a.1 + 2 * π * N, a.2) + cr s (a.1 + 2 * π * N, a.2)) * dxRaw uL (a.1 + 2 * π * N, a.2)) + R s _ (a.1 + 2 * π * N, a.2) = _
        rw [hcsm_bd.1 a, hcr_bd.per a, perXRaw_dxRaw huL.1 a, hR_ok.1 a],
        ((hc_c.mul (hdx_c uL hcdL)).neg).add hR_ok.2.1, hH13⟩⟩
  obtain ⟨⟨hcdL1, hcdH1⟩, ⟨ML1, hML1, hL1p, hL1c, hL1h⟩, ⟨MH1, hMH1, hH1p, hH1c, hH1h⟩⟩ :=
    hraw_ok (uL₁ s) (uH₁ s) AL₁ AH₁ hAL₁ hAH₁ huL₁ huH₁
  obtain ⟨⟨hcdL2, hcdH2⟩, ⟨ML2, hML2, hL2p, hL2c, hL2h⟩, ⟨MH2, hMH2, hH2p, hH2c, hH2h⟩⟩ :=
    hraw_ok (uL₂ s) (uH₂ s) AL₂ AH₂ hAL₂ hAH₂ huL₂ huH₂
  have hcongr_proj : ∀ (S_set : Set ℕ) (f g : ℝ × ℝ → ℝ), (∀ x, f (x, q.2) = g (x, q.2)) →
      cylProj N S_set f q = cylProj N S_set g q := fun S_set f g hfg => by
    have h0 : cylMode0 N f q.2 = cylMode0 N g q.2 := by unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => hfg x
    have hC : ∀ n, cylModeC N f n q.2 = cylModeC N g n q.2 := fun n => by unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    have hS : ∀ n, cylModeS N f n q.2 = cylModeS N g n q.2 := fun n => by unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    unfold cylProj; refine tsum_congr fun n => ?_
    split_ifs with h1 h2
    · exact h0
    · rw [hC n, hS n]
    · rfl
  have hlinL := (projLH_linear hP hN (by omega : 2 ≤ m - 2) hML1 hML2 hL1p hL1c hL1h hL2p hL2c hL2h t q ⟨mem_univ _, hq⟩).1
  have hlinH := (projLH_linear hP hN (by omega : 2 ≤ m - 2) hMH1 hMH2 hH1p hH1c hH1h hH2p hH2c hH2h t q ⟨mem_univ _, hq⟩).2
  constructor
  · change projL N _ q = projL N _ q + t * projL N _ q
    rw [← hlinL]; unfold projL
    refine hcongr_proj (lowSet N) _ _ fun x => ?_
    have hdxL := dxRaw_linear_of_contDiffOn t hcdL1 hcdL2 (p := (x, q.2)) hq
    have hdxH := dxRaw_linear_of_contDiffOn t hcdH1 hcdH2 (p := (x, q.2)) hq
    have hR := hR_lin (fun a => uL₁ s a + uH₁ s a) (fun a => uL₂ s a + uH₂ s a) t (x, q.2) hq
    have harg : (fun a => (uL₁ s a + t * uL₂ s a) + (uH₁ s a + t * uH₂ s a)) =
        fun a => (uL₁ s a + uH₁ s a) + t * (uL₂ s a + uH₂ s a) := funext fun a => by ring
    dsimp only; rw [hdxL, hdxH, harg, hR]; ring
  · change projH N _ q = projH N _ q + t * projH N _ q
    rw [← hlinH]; unfold projH
    refine hcongr_proj (highSet N) _ _ fun x => ?_
    have hdxL := dxRaw_linear_of_contDiffOn t hcdL1 hcdL2 (p := (x, q.2)) hq
    have hR := hR_lin (fun a => uL₁ s a + uH₁ s a) (fun a => uL₂ s a + uH₂ s a) t (x, q.2) hq
    have harg : (fun a => (uL₁ s a + t * uL₂ s a) + (uH₁ s a + t * uH₂ s a)) =
        fun a => (uL₁ s a + uH₁ s a) + t * (uL₂ s a + uH₂ s a) := funext fun a => by ring
    dsimp only; rw [hdxL, harg, hR]; ring

/-- **Reflection covariance of `coupL` and `coupH`** under odd transport `c(-p) = -c(p)` and
`R`-reflection covariance (`EarlyPertReflSymm`). -/
theorem coupLH_reflFnRaw {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {s : ℝ}
    (hc_odd : ∀ p : ℝ × ℝ, csm s (-p) = -csm s p ∧ cr s (-p) = -cr s p)
    (hR_symm : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E → R s (reflFnRaw f) p = reflFnRaw (R s f) p)
    {uL uH : ℝ → ℝ × ℝ → ℝ} {AL AH : ℝ} (hAL : 0 ≤ AL) (hAH : 0 ≤ AH)
    (huL : PerX N (uL s) ∧ ContinuousOn (uL s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uL s) AL)
    (huH : PerX N (uH s) ∧ ContinuousOn (uH s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (uH s) AH)
    (hrawL_per : PerX N (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) -
      (csm s p + cr s p) * dxRaw (uH s) p + R s (fun a => uL s a + uH s a) p))
    (hrawH_per : PerX N (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) +
      R s (fun a => uL s a + uH s a) p))
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    coupL N csm cr R (fun σ => reflFnRaw (uL σ)) (fun σ => reflFnRaw (uH σ)) s q =
      reflFnRaw (coupL N csm cr R uL uH s) q ∧
    coupH N csm cr R (fun σ => reflFnRaw (uL σ)) (fun σ => reflFnRaw (uH σ)) s q =
      reflFnRaw (coupH N csm cr R uL uH s) q := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨_, _, hsob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  have hcdL := (hsob1 N (uL s) AL hN hAL huL.1 huL.2.1 (hmLeRaw_mono_order (by omega) huL.2.2)).1
  have hcdH := (hsob1 N (uH s) AH hN hAH huH.1 huH.2.1 (hmLeRaw_mono_order (by omega) huH.2.2)).1
  have hsum_hm := hmLeRaw_add hlo hAL hAH
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact huL.2.2.1)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact huH.2.2.1) huL.2.2 huH.2.2
  have hsum_gr : HmGraph N P (m - 1) (fun a => uL s a + uH s a) (((m - 1 + 1 : ℕ) : ℝ) * (AL + AH)) :=
    ⟨fun a => by change uL s (a.1 + 2 * π * N, a.2) + uH s (a.1 + 2 * π * N, a.2) = _; rw [huL.1 a, huH.1 a],
     hcdL.add hcdH, hsum_hm⟩
  have hcongr_proj : ∀ (S_set : Set ℕ) (f g : ℝ × ℝ → ℝ), (∀ x, f (x, q.2) = g (x, q.2)) →
      cylProj N S_set f q = cylProj N S_set g q := fun S_set f g hfg => by
    have h0 : cylMode0 N f q.2 = cylMode0 N g q.2 := by unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => hfg x
    have hC : ∀ n, cylModeC N f n q.2 = cylModeC N g n q.2 := fun n => by unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    have hS : ∀ n, cylModeS N f n q.2 = cylModeS N g n q.2 := fun n => by unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    unfold cylProj; refine tsum_congr fun n => ?_
    split_ifs with h1 h2
    · exact h0
    · rw [hC n, hS n]
    · rfl
  have harg : (fun a => reflFnRaw (uL s) a + reflFnRaw (uH s) a) = reflFnRaw (fun a => uL s a + uH s a) :=
    funext fun a => by unfold reflFnRaw; ring
  have hrawL_per' : PerXRaw (N : ℝ) (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) -
      (csm s p + cr s p) * dxRaw (uH s) p + R s (fun a => uL s a + uH s a) p) := hrawL_per
  have hrawH_per' : PerXRaw (N : ℝ) (fun p => -((csm s p + cr s p) * dxRaw (uL s) p) +
      R s (fun a => uL s a + uH s a) p) := hrawH_per
  constructor
  · change projL N _ q = reflFnRaw (projL N _) q
    rw [← (projLH_reflFnRaw hN hrawL_per' q).1]; unfold projL
    refine hcongr_proj (lowSet N) _ _ fun x => ?_
    have hdxL := dxRaw_reflFnRaw_of_contDiffOn hcdL (p := (x, q.2)) hq
    have hdxH := dxRaw_reflFnRaw_of_contDiffOn hcdH (p := (x, q.2)) hq
    have hR := hR_symm _ _ hsum_gr (x, q.2) hq
    have hc1 := (hc_odd (x, q.2)).1; have hc2 := (hc_odd (x, q.2)).2
    dsimp only; rw [hdxL, hdxH, harg, hR]; unfold reflFnRaw; dsimp only; rw [hc1, hc2]; ring
  · change projH N _ q = reflFnRaw (projH N _) q
    rw [← (projLH_reflFnRaw hN hrawH_per' q).2]; unfold projH
    refine hcongr_proj (highSet N) _ _ fun x => ?_
    have hdxL := dxRaw_reflFnRaw_of_contDiffOn hcdL (p := (x, q.2)) hq
    have hR := hR_symm _ _ hsum_gr (x, q.2) hq
    have hc1 := (hc_odd (x, q.2)).1; have hc2 := (hc_odd (x, q.2)).2
    dsimp only; rw [hdxL, harg, hR]; unfold reflFnRaw; dsimp only; rw [hc1, hc2]; ring

/-- **Sequential continuity of `projL`/`projH` in `UnifHmTendsto r`** (`r ≥ 2`). -/
theorem projLH_unifHmTendsto {P : Profile} (hP : P.IsStrip) {N r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hfn_ok : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, PerX N (fn n τ) ∧ ContinuousOn (fn n τ) (univ ×ˢ P.E) ∧ HmLe N P r (fn n τ) A)
    (hf_ok : ∀ τ ∈ Icc (0 : ℝ) 1, PerX N (f τ) ∧ ContinuousOn (f τ) (univ ×ˢ P.E) ∧ HmLe N P r (f τ) A)
    (htend : UnifHmTendsto N P r fn f) :
    UnifHmTendsto N P r (fun n τ => projL N (fn n τ)) (fun τ => projL N (f τ)) ∧
    UnifHmTendsto N P r (fun n τ => projH N (fn n τ)) (fun τ => projH N (f τ)) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hC_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  constructor <;> (
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := htend (ε / (((r + 1 : ℕ) : ℝ) + 1)) (div_pos hε hC_pos)
    refine ⟨n₀, fun n hn τ hτ => ?_⟩
    have hdiff := hn₀ n hn τ hτ
    have hdp : PerXRaw (N : ℝ) (fun p => fn n τ p - f τ p) := fun p => by
      change fn n τ (p.1 + 2 * π * N, p.2) - f τ (p.1 + 2 * π * N, p.2) = _
      rw [(hfn_ok n τ hτ).1 p, (hf_ok τ hτ).1 p]
    have hdc : ContinuousOn (fun p => fn n τ p - f τ p) (univ ×ˢ P.E) := (hfn_ok n τ hτ).2.1.sub (hf_ok τ hτ).2.1
    have hbp := projLH_basic hlo hlt hN hr (by positivity) hdp hdc hdiff
    have hae : (fun p => projL N (fn n τ) p - projL N (f τ) p) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        projL N (fun p => fn n τ p - f τ p) ∧
        (fun p => projH N (fn n τ) p - projH N (f τ) p) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
        projH N (fun p => fn n τ p - f τ p) := by
      rw [hmeas_eq]
      constructor
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
        have hlin := (projLH_linear hP hN hr hA hA (hfn_ok n τ hτ).1 (hfn_ok n τ hτ).2.1 (hfn_ok n τ hτ).2.2
          (hf_ok τ hτ).1 (hf_ok τ hτ).2.1 (hf_ok τ hτ).2.2 (-1 : ℝ) p ⟨mem_univ _, hp.2⟩).1
        rw [show (fun a => fn n τ a + (-1 : ℝ) * f τ a) = (fun a => fn n τ a - f τ a) from funext fun a => by ring] at hlin
        linarith
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with p hp
        have hlin := (projLH_linear hP hN hr hA hA (hfn_ok n τ hτ).1 (hfn_ok n τ hτ).2.1 (hfn_ok n τ hτ).2.2
          (hf_ok τ hτ).1 (hf_ok τ hτ).2.1 (hf_ok τ hτ).2.2 (-1 : ℝ) p ⟨mem_univ _, hp.2⟩).2
        rw [show (fun a => fn n τ a + (-1 : ℝ) * f τ a) = (fun a => fn n τ a - f τ a) from funext fun a => by ring] at hlin
        linarith)
  · have htr := hmLeRaw_congr_ae hae.1 hbp.2.2.1
    refine hmLeRaw_mono_bound (by positivity) ?_ htr
    have hrew : ((r + 1 : ℕ) : ℝ) * (ε / (((r + 1 : ℕ) : ℝ) + 1)) = ε * (((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + 1)) := by ring
    rw [hrew]; exact (mul_le_mul_of_nonneg_left ((div_le_one hC_pos).2 (by linarith)) hε.le).trans_eq (mul_one _)
  · have htr := hmLeRaw_congr_ae hae.2 hbp.2.2.2.2.2.1
    refine hmLeRaw_mono_bound (by positivity) ?_ htr
    have hrew : ((r + 1 : ℕ) : ℝ) * (ε / (((r + 1 : ℕ) : ℝ) + 1)) = ε * (((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + 1)) := by ring
    rw [hrew]; exact (mul_le_mul_of_nonneg_left ((div_le_one hC_pos).2 (by linarith)) hε.le).trans_eq (mul_one _)

private lemma coupLH_raw_m2 {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    {C_hm : ℝ} (hChm_pos : 0 < C_hm)
    (hmul : ∀ (N' : ℕ), 1 ≤ N' → ∀ (g f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ), 0 ≤ A₁ → 0 ≤ A₂ →
      PerXRaw (N' : ℝ) g → ContinuousOn g (univ ×ˢ symE P.lo P.hi) → HmLeRaw (N' : ℝ) P.lo P.hi (m - 1) g A₁ →
      PerXRaw (N' : ℝ) f → ContinuousOn f (univ ×ˢ symE P.lo P.hi) → HmLeRaw (N' : ℝ) P.lo P.hi (m - 1) f A₂ →
      HmLeRaw (N' : ℝ) P.lo P.hi (m - 1) (fun q => g q * f q) (C_hm * A₁ * A₂))
    {uL uH cs' cr' Rval : ℝ × ℝ → ℝ}
    (huLp : PerX N uL) (hdxLc : ContinuousOn (dxRaw uL) (univ ×ˢ P.E)) (hdxLh : HmLe N P (m - 1) (dxRaw uL) B)
    (huHp : PerX N uH) (hdxHc : ContinuousOn (dxRaw uH) (univ ×ˢ P.E)) (hdxHh : HmLe N P (m - 1) (dxRaw uH) B)
    (hcs' : PerX N cs' ∧ CmLe P (m + 1) cs' ε) (hcr' : HmGraph N P m cr' ε)
    {MR : ℝ} (hMR : 0 ≤ MR)
    (hR' : PerX N Rval ∧ ContinuousOn Rval (univ ×ˢ P.E) ∧ HmLe N P (m - 1) Rval MR) :
    (PerX N (fun p => -((cs' p + cr' p) * dxRaw uL p) - (cs' p + cr' p) * dxRaw uH p + Rval p) ∧
      ContinuousOn (fun p => -((cs' p + cr' p) * dxRaw uL p) - (cs' p + cr' p) * dxRaw uH p + Rval p) (univ ×ˢ P.E) ∧
      ∃ M ≥ 0, HmLe N P (m - 2) (fun p => -((cs' p + cr' p) * dxRaw uL p) - (cs' p + cr' p) * dxRaw uH p + Rval p) M) ∧
    (PerX N (fun p => -((cs' p + cr' p) * dxRaw uL p) + Rval p) ∧
      ContinuousOn (fun p => -((cs' p + cr' p) * dxRaw uL p) + Rval p) (univ ×ˢ P.E) ∧
      ∃ M ≥ 0, HmLe N P (m - 2) (fun p => -((cs' p + cr' p) * dxRaw uL p) + Rval p) M) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hcc : ContinuousOn (fun p => cs' p + cr' p) (univ ×ˢ P.E) := hcs'.2.1.continuousOn.add hcr'.c1.continuousOn
  have hmul_c : ∀ h : ℝ × ℝ → ℝ, PerX N h → ContinuousOn h (univ ×ˢ P.E) → HmLe N P (m - 1) h B →
      ∃ M ≥ 0, HmLe N P (m - 2) (fun p => (cs' p + cr' p) * h p) M := fun h hp hc hh => by
    have h1 := hmLeRaw_mul_cm hN1 hlo hlt hε hB hcs'.1 (hcs'.2.1.of_le (by exact_mod_cast (by omega : m - 1 ≤ m + 1)))
      (fun k hk p hp' => hcs'.2.2 k (by omega) p hp') (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hh.1) hh
    have h2 := hmul N hN cr' h ε B hε hB hcr'.per hcr'.c1.continuousOn (hmLeRaw_mono_order (by omega) hcr'.bound) hp hc hh
    have hs' := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
    rw [show (fun p => cs' p * h p + cr' p * h p) = (fun p => (cs' p + cr' p) * h p) from funext fun p => by ring] at hs'
    exact ⟨_, by positivity, hmLeRaw_mono_order (by omega) hs'⟩
  obtain ⟨M1, hM1, hm1⟩ := hmul_c _ (perXRaw_dxRaw huLp) hdxLc hdxLh
  obtain ⟨M2, hM2, hm2⟩ := hmul_c _ (perXRaw_dxRaw huHp) hdxHc hdxHh
  have hm1n := hmLeRaw_smul (-1 : ℝ) hM1 hm1; rw [abs_neg, abs_one, one_mul] at hm1n
  have hm2n := hmLeRaw_smul (-1 : ℝ) hM2 hm2; rw [abs_neg, abs_one, one_mul] at hm2n
  have h12 := hmLeRaw_add hlo hM1 hM2 (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm1n.1)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm2n.1) hm1n hm2n
  have hR2 := hmLeRaw_mono_order (by omega : m - 2 ≤ m - 1) hR'.2.2
  have h123 := hmLeRaw_add hlo (by positivity) hMR (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h12.1)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) h12 hR2
  rw [show (fun p => ((-1 : ℝ) * ((cs' p + cr' p) * dxRaw uL p) + (-1 : ℝ) * ((cs' p + cr' p) * dxRaw uH p)) + Rval p) =
      (fun p => -((cs' p + cr' p) * dxRaw uL p) - (cs' p + cr' p) * dxRaw uH p + Rval p) from funext fun p => by ring] at h123
  have h13 := hmLeRaw_add hlo hM1 hMR (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hm1n.1)
    (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hR2.1) hm1n hR2
  rw [show (fun p => (-1 : ℝ) * ((cs' p + cr' p) * dxRaw uL p) + Rval p) =
      (fun p => -((cs' p + cr' p) * dxRaw uL p) + Rval p) from funext fun p => by ring] at h13
  exact ⟨⟨fun p => by
      change -((cs' (p.1 + 2 * π * N, p.2) + cr' (p.1 + 2 * π * N, p.2)) * dxRaw uL (p.1 + 2 * π * N, p.2)) -
        (cs' (p.1 + 2 * π * N, p.2) + cr' (p.1 + 2 * π * N, p.2)) * dxRaw uH (p.1 + 2 * π * N, p.2) + Rval (p.1 + 2 * π * N, p.2) = _
      rw [hcs'.1 p, hcr'.per p, perXRaw_dxRaw huLp p, perXRaw_dxRaw huHp p, hR'.1 p],
    (((hcc.mul hdxLc).neg).sub (hcc.mul hdxHc)).add hR'.2.1, ⟨_, by positivity, h123⟩⟩,
    ⟨fun p => by
      change -((cs' (p.1 + 2 * π * N, p.2) + cr' (p.1 + 2 * π * N, p.2)) * dxRaw uL (p.1 + 2 * π * N, p.2)) + Rval (p.1 + 2 * π * N, p.2) = _
      rw [hcs'.1 p, hcr'.per p, perXRaw_dxRaw huLp p, hR'.1 p],
    ((hcc.mul hdxLc).neg).add hR'.2.1, ⟨_, by positivity, h13⟩⟩⟩

/-- **Sequential continuity of `coupL` and `coupH` in `UnifHmTendsto (m - 1)`** (`sqg.tex` l.2204):
given converging perturbations `(csm_n, cr_n, R_n) → (csm, cr, R)` (in `C^{m-1} × H^{m-1}` + strong
`H^{m-1}` on `H^m ∩ C(H^{m-1})` curves) and converging `(uL_n, uH_n) → (uL, uH)` in `H^{m-1}`
whose limit `(uL, uH)` is bounded in `H^m` and continuous in `H^{m-1}`, both `coupL` and `coupH`
converge uniformly on `τ ∈ [0, 1]` in `H^{m-1}`! -/
theorem coupLH_unifHmTendsto {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {se : ℝ} {s0n : ℕ → ℝ} {s0 : ℝ}
    (hs0n : ∀ n, s0n n ≤ se) (hs0 : s0 ≤ se)
    {ε : ℝ} (hε : 0 ≤ ε)
    {csm_n cr_n : ℕ → ℝ → ℝ × ℝ → ℝ} {R_n : ℕ → ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    {csm cr : ℝ → ℝ × ℝ → ℝ} {R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hcsm_n_bd : ∀ n, ∀ s ∈ Icc (s0n n) se, PerX N (csm_n n s) ∧ CmLe P (m + 1) (csm_n n s) ε)
    (hcr_n_bd : ∀ n, ∀ s ∈ Icc (s0n n) se, HmGraph N P m (cr_n n s) ε)
    (hR_n_lin : ∀ n, ∀ s ∈ Icc (s0n n) se, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
      R_n n s (fun a => f a + t * g a) p = R_n n s f p + t * R_n n s g p)
    (hR_n_bd : ∀ n, ∀ s ∈ Icc (s0n n) se, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
      ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
      PerX N (R_n n s f) ∧ ContinuousOn (R_n n s f) (univ ×ˢ P.E) ∧ HmLe N P i (R_n n s f) (ε * A))
    (hcsm_bd : ∀ s ∈ Icc s0 se, PerX N (csm s) ∧ CmLe P (m + 1) (csm s) ε)
    (hcr_bd : ∀ s ∈ Icc s0 se, HmGraph N P m (cr s) ε)
    (hR_bd : ∀ s ∈ Icc s0 se, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
      ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
      PerX N (R s f) ∧ ContinuousOn (R s f) (univ ×ˢ P.E) ∧ HmLe N P i (R s f) (ε * A))
    (hpt_c : ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m - 1) (fun p => csm_n n (timeI (s0n n) se τ) p - csm (timeI s0 se τ) p) δ ∧
      HmLe N P (m - 1) (fun p => cr_n n (timeI (s0n n) se τ) p - cr (timeI s0 se τ) p) δ)
    (hpt_R : ∀ (g : ℝ → ℝ × ℝ → ℝ) (B : ℝ),
      (∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N P m (g τ) B) →
      (∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ δ > 0, ∃ η > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₁| < η →
        HmLe N P (m - 1) (fun p => g τ p - g τ₁ p) δ) →
      ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
        HmLe N P (m - 1) (fun p => R_n n (timeI (s0n n) se τ) (g τ) p - R (timeI s0 se τ) (g τ) p) δ)
    {uLn uHn : ℕ → ℝ → ℝ × ℝ → ℝ} {uL uH : ℝ → ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (huLn_ok : ∀ n, ∀ s ∈ Icc (s0n n) se, PerX N (uLn n s) ∧ ContinuousOn (uLn n s) (univ ×ˢ P.E) ∧
      HmLe N P (m - 1) (uLn n s) B ∧ LowFreq N P (uLn n s))
    (huHn_ok : ∀ n, ∀ s ∈ Icc (s0n n) se, PerX N (uHn n s) ∧ ContinuousOn (uHn n s) (univ ×ˢ P.E) ∧
      HmLe N P (m - 1) (uHn n s) B ∧ HighFreq N P (uHn n s))
    (huL_ok : ∀ s ∈ Icc s0 se, PerX N (uL s) ∧ ContinuousOn (uL s) (univ ×ˢ P.E) ∧
      HmLe N P m (uL s) B ∧ LowFreq N P (uL s))
    (huH_ok : ∀ s ∈ Icc s0 se, PerX N (uH s) ∧ ContinuousOn (uH s) (univ ×ˢ P.E) ∧
      HmLe N P m (uH s) B ∧ HighFreq N P (uH s))
    (huL_hmc : ∀ s₁ ∈ Icc s0 se, ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc s0 se, |s - s₁| < η →
      HmLe N P (m - 1) (fun p => uL s p - uL s₁ p) δ)
    (huH_hmc : ∀ s₁ ∈ Icc s0 se, ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc s0 se, |s - s₁| < η →
      HmLe N P (m - 1) (fun p => uH s p - uH s₁ p) δ)
    (htendL : UnifHmTendsto N P (m - 1) (fun n τ => uLn n (timeI (s0n n) se τ)) (fun τ => uL (timeI s0 se τ)))
    (htendH : UnifHmTendsto N P (m - 1) (fun n τ => uHn n (timeI (s0n n) se τ)) (fun τ => uH (timeI s0 se τ))) :
    UnifHmTendsto N P (m - 1)
      (fun n τ => coupL N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) (timeI (s0n n) se τ))
      (fun τ => coupL N csm cr R uL uH (timeI s0 se τ)) ∧
    UnifHmTendsto N P (m - 1)
      (fun n τ => coupH N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) (timeI (s0n n) se τ))
      (fun τ => coupH N csm cr R uL uH (timeI s0 se τ)) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨C_coup, hCcoup_pos, hcoup⟩ := coupLH_bounds hP hm
  obtain ⟨_, _, hsob1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_hm, hChm_pos, hmul⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  have huE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hlo
    rw [hE]; exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
      (fun h' => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h').mono subset_union_left)
      (fun h' => (uniqueDiffOn_Icc hlt y h').mono subset_union_right))
  -- Build the fixed limit curve `g τ := uL (timeI s0 se τ) + uH (timeI s0 se τ)` in `H^m ∩ C(H^{m-1})`:
  let g : ℝ → ℝ × ℝ → ℝ := fun τ p => uL (timeI s0 se τ) p + uH (timeI s0 se τ) p
  have hg_gr : ∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N P m (g τ) (((m + 1 : ℕ) : ℝ) * (B + B)) := fun τ hτ => by
    have hs := timeI_mem_Icc hs0 hτ
    have hL := huL_ok (timeI s0 se τ) hs; have hH := huH_ok (timeI s0 se τ) hs
    have hcdL := (hsob1 N _ B hN hB hL.1 hL.2.1 (hmLeRaw_mono_order (by omega) hL.2.2.1)).1
    have hcdH := (hsob1 N _ B hN hB hH.1 hH.2.1 (hmLeRaw_mono_order (by omega) hH.2.2.1)).1
    exact ⟨fun p => by change uL _ (p.1 + 2 * π * N, p.2) + uH _ (p.1 + 2 * π * N, p.2) = _; rw [hL.1 p, hH.1 p],
      hcdL.add hcdH,
      hmLeRaw_add hlo hB hB (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hL.2.2.1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hH.2.2.1.1) hL.2.2.1 hH.2.2.1⟩
  have hg_hmc : ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ δ > 0, ∃ η > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₁| < η →
      HmLe N P (m - 1) (fun p => g τ p - g τ₁ p) δ := fun τ₁ hτ₁ δ hδ => by
    have hs₁ := timeI_mem_Icc hs0 hτ₁
    have hm1_pos : (0 : ℝ) < (m - 1 + 1 : ℕ) := by positivity
    obtain ⟨ηL, hηL_pos, hηL⟩ := huL_hmc (timeI s0 se τ₁) hs₁ (δ / (2 * ((m - 1 + 1 : ℕ) : ℝ))) (by positivity)
    obtain ⟨ηH, hηH_pos, hηH⟩ := huH_hmc (timeI s0 se τ₁) hs₁ (δ / (2 * ((m - 1 + 1 : ℕ) : ℝ))) (by positivity)
    set len : ℝ := se - s0 + 1
    have hlen_pos : 0 < len := by dsimp [len]; linarith
    refine ⟨min ηL ηH / len, div_pos (lt_min hηL_pos hηH_pos) hlen_pos, fun τ hτ hdist => ?_⟩
    have hs := timeI_mem_Icc hs0 hτ
    have hts : |timeI s0 se τ - timeI s0 se τ₁| < min ηL ηH := by
      have heq : timeI s0 se τ - timeI s0 se τ₁ = (se - s0) * (τ - τ₁) := by unfold timeI; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith)]
      calc (se - s0) * |τ - τ₁| ≤ len * |τ - τ₁| := mul_le_mul_of_nonneg_right (by dsimp [len]; linarith) (abs_nonneg _)
        _ < len * (min ηL ηH / len) := mul_lt_mul_of_pos_left hdist hlen_pos
        _ = min ηL ηH := mul_div_cancel₀ _ hlen_pos.ne'
    have h1 := hηL _ hs (lt_of_lt_of_le hts (min_le_left _ _))
    have h2 := hηH _ hs (lt_of_lt_of_le hts (min_le_right _ _))
    have hadd := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
    have hrew : (fun p => (uL (timeI s0 se τ) p - uL (timeI s0 se τ₁) p) +
        (uH (timeI s0 se τ) p - uH (timeI s0 se τ₁) p)) = fun p => g τ p - g τ₁ p := funext fun p => by dsimp [g]; ring
    rw [hrew] at hadd
    refine hmLeRaw_mono_bound (by positivity) ?_ hadd
    have : ((m - 1 + 1 : ℕ) : ℝ) * (δ / (2 * ((m - 1 + 1 : ℕ) : ℝ)) + δ / (2 * ((m - 1 + 1 : ℕ) : ℝ))) = δ := by
      field_simp [hm1_pos.ne']; ring
    linarith
  -- Master bound helper for `coupL` and `coupH` differences simultaneously!
  set K_fac : ℝ := ((m - 1 + 1 : ℕ) : ℝ) * 2 ^ (m - 1) + C_hm + 1
  have hKf_pos : 0 < K_fac := by dsimp [K_fac]; positivity
  set M_tot : ℝ := ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (2 * C_coup * (ε + 1) + 4 * K_fac * (B + 1) + 4) + 1
  have hMtot_pos : 0 < M_tot := by dsimp [M_tot]; positivity
  have hboth : ∀ γ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe N P (m - 1) (fun p => coupL N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) (timeI (s0n n) se τ) p -
        coupL N csm cr R uL uH (timeI s0 se τ) p) γ ∧
      HmLe N P (m - 1) (fun p => coupH N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) (timeI (s0n n) se τ) p -
        coupH N csm cr R uL uH (timeI s0 se τ) p) γ := by
    intro γ hγ
    set δ : ℝ := γ / M_tot
    have hδ : 0 < δ := div_pos hγ hMtot_pos
    obtain ⟨n₁, hn₁⟩ := htendL δ hδ
    obtain ⟨n₂, hn₂⟩ := htendH δ hδ
    obtain ⟨n₃, hn₃⟩ := hpt_c δ hδ
    obtain ⟨n₄, hn₄⟩ := hpt_R g _ hg_gr hg_hmc δ hδ
    refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn τ hτ => ?_⟩
    have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn4 : n₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    set sn : ℝ := timeI (s0n n) se τ
    set s : ℝ := timeI s0 se τ
    have hsn : sn ∈ Icc (s0n n) se := timeI_mem_Icc (hs0n n) hτ
    have hs : s ∈ Icc s0 se := timeI_mem_Icc hs0 hτ
    have hLn := huLn_ok n sn hsn; have hHn := huHn_ok n sn hsn
    have hL := huL_ok s hs; have hH := huH_ok s hs
    have hL_m1 : HmLe N P (m - 1) (uL s) B := hmLeRaw_mono_order (by omega) hL.2.2.1
    have hH_m1 : HmLe N P (m - 1) (uH s) B := hmLeRaw_mono_order (by omega) hH.2.2.1
    -- Term 1: `coup(pt_n; uLn - uL, uHn - uH)` bounded by `C_coup * ε * (2 * δ)` via `coupLH_bounds` on `{sn}`!
    let ΔuL : ℝ → ℝ × ℝ → ℝ := fun _ p => uLn n sn p - uL s p
    let ΔuH : ℝ → ℝ × ℝ → ℝ := fun _ p => uHn n sn p - uH s p
    have hΔL_low : LowFreq N P (ΔuL sn) := fun k hk y hy => by
      have hc1 : Continuous fun x => uLn n sn (x, y) := continuousOn_univ.1 (hLn.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hc2 : Continuous fun x => uL s (x, y) := continuousOn_univ.1 (hL.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have h1 := hLn.2.2.2 k hk y hy; have h2 := hL.2.2.2 k hk y hy
      have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      constructor
      · unfold fcos ΔuL
        rw [show (fun x => (uLn n sn (x, y) - uL s (x, y)) * cos ((k : ℝ) * x / N)) =
            (fun x => uLn n sn (x, y) * cos ((k : ℝ) * x / N) - uL s (x, y) * cos ((k : ℝ) * x / N)) from funext fun _ => by ring,
          intervalIntegral.integral_sub ((show Continuous fun x => uLn n sn (x, y) * cos ((k : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => uL s (x, y) * cos ((k : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _),
          (mul_eq_zero.1 h1.1).resolve_left hπN, (mul_eq_zero.1 h2.1).resolve_left hπN]; ring
      · unfold fsin ΔuL
        rw [show (fun x => (uLn n sn (x, y) - uL s (x, y)) * sin ((k : ℝ) * x / N)) =
            (fun x => uLn n sn (x, y) * sin ((k : ℝ) * x / N) - uL s (x, y) * sin ((k : ℝ) * x / N)) from funext fun _ => by ring,
          intervalIntegral.integral_sub ((show Continuous fun x => uLn n sn (x, y) * sin ((k : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => uL s (x, y) * sin ((k : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _),
          (mul_eq_zero.1 h1.2).resolve_left hπN, (mul_eq_zero.1 h2.2).resolve_left hπN]; ring
    have hΔH_high : HighFreq N P (ΔuH sn) := by
      have hc1 : ∀ y ∈ P.E, Continuous fun x => uHn n sn (x, y) := fun y hy =>
        continuousOn_univ.1 (hHn.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hc2 : ∀ y ∈ P.E, Continuous fun x => uH s (x, y) := fun y hy =>
        continuousOn_univ.1 (hH.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      intro y hy
      refine ⟨?_, fun k hk1 hk2 => ?_⟩
      · change ∫ x in (0 : ℝ)..(2 * π * N), (uHn n sn (x, y) - uH s (x, y)) = 0
        rw [intervalIntegral.integral_sub ((hc1 y hy).intervalIntegrable _ _) ((hc2 y hy).intervalIntegrable _ _),
          (hHn.2.2.2 y hy).1, (hH.2.2.2 y hy).1, sub_zero]
      · have h1 := (hHn.2.2.2 y hy).2 k hk1 hk2; have h2 := (hH.2.2.2 y hy).2 k hk1 hk2
        have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        constructor
        · unfold fcos ΔuH
          rw [show (fun x => (uHn n sn (x, y) - uH s (x, y)) * cos ((k : ℝ) * x / N)) =
              (fun x => uHn n sn (x, y) * cos ((k : ℝ) * x / N) - uH s (x, y) * cos ((k : ℝ) * x / N)) from funext fun _ => by ring,
            intervalIntegral.integral_sub ((show Continuous fun x => uHn n sn (x, y) * cos ((k : ℝ) * x / N) from (hc1 y hy).mul (by fun_prop)).intervalIntegrable _ _)
              ((show Continuous fun x => uH s (x, y) * cos ((k : ℝ) * x / N) from (hc2 y hy).mul (by fun_prop)).intervalIntegrable _ _),
            (mul_eq_zero.1 h1.1).resolve_left hπN, (mul_eq_zero.1 h2.1).resolve_left hπN]; ring
        · unfold fsin ΔuH
          rw [show (fun x => (uHn n sn (x, y) - uH s (x, y)) * sin ((k : ℝ) * x / N)) =
              (fun x => uHn n sn (x, y) * sin ((k : ℝ) * x / N) - uH s (x, y) * sin ((k : ℝ) * x / N)) from funext fun _ => by ring,
            intervalIntegral.integral_sub ((show Continuous fun x => uHn n sn (x, y) * sin ((k : ℝ) * x / N) from (hc1 y hy).mul (by fun_prop)).intervalIntegrable _ _)
              ((show Continuous fun x => uH s (x, y) * sin ((k : ℝ) * x / N) from (hc2 y hy).mul (by fun_prop)).intervalIntegrable _ _),
            (mul_eq_zero.1 h1.2).resolve_left hπN, (mul_eq_zero.1 h2.2).resolve_left hπN]; ring
    have hT1 := hcoup hN (measurableSet_singleton sn) hε
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hcsm_n_bd n sn hsn)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hcr_n_bd n sn hsn)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hR_n_lin n sn hsn)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hR_n_bd n sn hsn)
      (fun _ _ => by
        have hzero : (volume : Measure ℝ).restrict {sn} = 0 := Measure.restrict_eq_zero.2 Real.volume_singleton
        rw [hzero]; exact ⟨aestronglyMeasurable_zero_measure _, aestronglyMeasurable_zero_measure _, fun _ => aestronglyMeasurable_zero_measure _⟩)
      (uL := ΔuL) (uH := ΔuH) (i := m - 1) (Or.inl rfl) hδ.le hδ.le
      (fun _ ht p => by rw [mem_singleton_iff.1 ht]; change uLn n sn (p.1 + 2 * π * N, p.2) - uL s (p.1 + 2 * π * N, p.2) = _; rw [hLn.1 p, hL.1 p])
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hLn.2.1.sub hL.2.1)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hn₁ n hn1 τ hτ)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hΔL_low)
      (fun _ ht p => by rw [mem_singleton_iff.1 ht]; change uHn n sn (p.1 + 2 * π * N, p.2) - uH s (p.1 + 2 * π * N, p.2) = _; rw [hHn.1 p, hH.1 p])
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hHn.2.1.sub hH.2.1)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hn₂ n hn2 τ hτ)
      (fun _ ht => by rw [mem_singleton_iff.1 ht]; exact hΔH_high)
      sn (mem_singleton sn)
    -- Term 2: `projL/projH (-(Δc) ∂_x uL - (Δc) ∂_x uH + (ΔR)(uL + uH))` bounded in `H^{m-1}`!
    let Δcsm : ℝ × ℝ → ℝ := fun p => csm_n n sn p - csm s p
    let Δcr : ℝ × ℝ → ℝ := fun p => cr_n n sn p - cr s p
    let ΔR : ℝ × ℝ → ℝ := fun p => R_n n sn (g τ) p - R s (g τ) p
    have hΔcsm_per : PerX N Δcsm := fun p => by
      change csm_n n sn (p.1 + 2 * π * N, p.2) - csm s (p.1 + 2 * π * N, p.2) = _
      rw [(hcsm_n_bd n sn hsn).1 p, (hcsm_bd s hs).1 p]
    have hΔcr_per : PerX N Δcr := fun p => by
      change cr_n n sn (p.1 + 2 * π * N, p.2) - cr s (p.1 + 2 * π * N, p.2) = _
      rw [(hcr_n_bd n sn hsn).per p, (hcr_bd s hs).per p]
    have hΔcr_c : ContinuousOn Δcr (univ ×ˢ P.E) := (hcr_n_bd n sn hsn).c1.continuousOn.sub (hcr_bd s hs).c1.continuousOn
    have hΔc := hn₃ n hn3 τ hτ
    have hΔR_hm : HmLe N P (m - 1) ΔR δ := hn₄ n hn4 τ hτ
    have hcdL := (hsob1 N (uL s) B hN hB hL.1 hL.2.1 (hmLeRaw_mono_order (by omega) hL.2.2.1)).1
    have hcdH := (hsob1 N (uH s) B hN hB hH.1 hH.2.1 (hmLeRaw_mono_order (by omega) hH.2.2.1)).1
    have hdx_c : ∀ u, ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ P.E) → ContinuousOn (dxRaw u) (univ ×ˢ P.E) := fun u hcd =>
      ((hcd.continuousOn_fderivWithin huE (by simp)).clm_apply continuousOn_const).congr fun p hp => by
        have hfd := (hcd.differentiableOn (by simp) p hp).hasFDerivWithinAt
        have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hfd.comp_hasDerivWithinAt p.1 h1.hasDerivWithinAt (fun x _ => Set.mk_mem_prod (mem_univ x) hp.2)).hasDerivAt univ_mem).deriv
    have hdxL_h : HmLe N P (m - 1) (dxRaw (uL s)) B := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 1) hL.1 hcdL
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 1 + 1) (uL s) B by rw [show m - 1 + 1 = m by omega]; exact hL.2.2.1)
    have hdxH_h : HmLe N P (m - 1) (dxRaw (uH s)) B := hmLeRaw_dxRaw hNpos hlo hlt (m := m - 1) hH.1 hcdH
      (show HmLeRaw (N : ℝ) P.lo P.hi (m - 1 + 1) (uH s) B by rw [show m - 1 + 1 = m by omega]; exact hH.2.2.1)
    have hmul_Δc : ∀ (h : ℝ × ℝ → ℝ), PerX N h → ContinuousOn h (univ ×ˢ P.E) → HmLe N P (m - 1) h B →
        HmLe N P (m - 1) (fun p => (Δcsm p + Δcr p) * h p) (((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B)) := fun h hp hc hh => by
      have h1 := hmLeRaw_mul_cm hN1 hlo hlt hδ.le hB hΔcsm_per hΔc.1.1 hΔc.1.2
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hh.1) hh
      have h2 := hmul N hN Δcr h δ B hδ.le hB hΔcr_per hΔcr_c hΔc.2 hp hc hh
      have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact h2.1) h1 h2
      rw [show (fun p => Δcsm p * h p + Δcr p * h p) = (fun p => (Δcsm p + Δcr p) * h p) from funext fun p => by ring] at hsum
      refine hmLeRaw_mono_bound (by positivity) ?_ hsum
      dsimp [K_fac]
      have : ((m - 1 + 1 : ℕ) : ℝ) * 2 ^ (m - 1) * δ * B + C_hm * δ * B ≤
          (((m - 1 + 1 : ℕ) : ℝ) * 2 ^ (m - 1) + C_hm + 1) * δ * B := by nlinarith [mul_nonneg hδ.le hB]
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have htrL := hmul_Δc (dxRaw (uL s)) (perXRaw_dxRaw hL.1) (hdx_c _ hcdL) hdxL_h
    have htrH := hmul_Δc (dxRaw (uH s)) (perXRaw_dxRaw hH.1) (hdx_c _ hcdH) hdxH_h
    have htrLn := hmLeRaw_smul (-1 : ℝ) (by positivity) htrL; rw [abs_neg, abs_one, one_mul] at htrLn
    have htrHn := hmLeRaw_smul (-1 : ℝ) (by positivity) htrH; rw [abs_neg, abs_one, one_mul] at htrHn
    have htrLH := hmLeRaw_add hlo (by positivity) (by positivity)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htrLn.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htrHn.1) htrLn htrHn
    have hrawL_h := hmLeRaw_add hlo (by positivity) hδ.le
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htrLH.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hΔR_hm.1) htrLH hΔR_hm
    have hrawH_h := hmLeRaw_add hlo (by positivity) hδ.le
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact htrLn.1)
      (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hΔR_hm.1) htrLn hΔR_hm
    have hg_ok := hg_gr τ hτ
    have hRn_g := hR_n_bd n sn hsn (m - 1) (Or.inl rfl) (g τ) _ hg_ok.per hg_ok.c1.continuousOn (hmLeRaw_mono_order (by omega) hg_ok.bound)
    have hR_g := hR_bd s hs (m - 1) (Or.inl rfl) (g τ) _ hg_ok.per hg_ok.c1.continuousOn (hmLeRaw_mono_order (by omega) hg_ok.bound)
    have hΔR_per : PerX N ΔR := fun p => by
      change R_n n sn (g τ) (p.1 + 2 * π * N, p.2) - R s (g τ) (p.1 + 2 * π * N, p.2) = _
      rw [hRn_g.1 p, hR_g.1 p]
    have hΔR_c : ContinuousOn ΔR (univ ×ˢ P.E) := hRn_g.2.1.sub hR_g.2.1
    have hΔc_c : ContinuousOn (fun p => Δcsm p + Δcr p) (univ ×ˢ P.E) := hΔc.1.1.continuousOn.add hΔcr_c
    have hΔc_per : PerX N (fun p => Δcsm p + Δcr p) := fun p => by
      change Δcsm (p.1 + 2 * π * N, p.2) + Δcr (p.1 + 2 * π * N, p.2) = _; rw [hΔcsm_per p, hΔcr_per p]
    have hT2L := (projLH_basic hlo hlt hN (by omega : 2 ≤ m - 1) (by positivity)
      (fun p => by
        change (-1 : ℝ) * ((Δcsm (p.1 + 2 * π * N, p.2) + Δcr (p.1 + 2 * π * N, p.2)) * dxRaw (uL s) (p.1 + 2 * π * N, p.2)) +
          (-1 : ℝ) * ((Δcsm (p.1 + 2 * π * N, p.2) + Δcr (p.1 + 2 * π * N, p.2)) * dxRaw (uH s) (p.1 + 2 * π * N, p.2)) + ΔR (p.1 + 2 * π * N, p.2) = _
        rw [hΔcsm_per p, hΔcr_per p, perXRaw_dxRaw hL.1 p, perXRaw_dxRaw hH.1 p, hΔR_per p]; rfl)
      (((continuousOn_const.mul (hΔc_c.mul (hdx_c _ hcdL))).add (continuousOn_const.mul (hΔc_c.mul (hdx_c _ hcdH)))).add hΔR_c)
      hrawL_h).2.2.1
    have hT2H := (projLH_basic hlo hlt hN (by omega : 2 ≤ m - 1) (by positivity)
      (fun p => by
        change (-1 : ℝ) * ((Δcsm (p.1 + 2 * π * N, p.2) + Δcr (p.1 + 2 * π * N, p.2)) * dxRaw (uL s) (p.1 + 2 * π * N, p.2)) + ΔR (p.1 + 2 * π * N, p.2) = _
        rw [hΔcsm_per p, hΔcr_per p, perXRaw_dxRaw hL.1 p, hΔR_per p]; rfl)
      ((continuousOn_const.mul (hΔc_c.mul (hdx_c _ hcdL))).add hΔR_c)
      hrawH_h).2.2.2.2.2.1
    -- Pointwise identity on `univ ×ˢ P.E`: `coup(pt_n; uLn, uHn) - coup(pt; uL, uH) = T1 + T2`!
    have hpt_id : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        coupL N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) sn q - coupL N csm cr R uL uH s q =
          coupL N (csm_n n) (cr_n n) (R_n n) ΔuL ΔuH sn q +
            projL N (fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) +
              (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uH s) p) + ΔR p) q ∧
        coupH N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) sn q - coupH N csm cr R uL uH s q =
          coupH N (csm_n n) (cr_n n) (R_n n) ΔuL ΔuH sn q +
            projH N (fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) + ΔR p) q := by
      intro q hq
      have hlin := coupLH_linear hP hN hm hε (hcsm_n_bd n sn hsn) (hcr_n_bd n sn hsn) (hR_n_lin n sn hsn)
        (fun f A => hR_n_bd n sn hsn (m - 1) (Or.inl rfl) f A)
        (uL₁ := fun _ => uLn n sn) (uH₁ := fun _ => uHn n sn) (uL₂ := fun _ => uL s) (uH₂ := fun _ => uH s)
        hB hB hB hB ⟨hLn.1, hLn.2.1, hLn.2.2.1⟩ ⟨hHn.1, hHn.2.1, hHn.2.2.1⟩ ⟨hL.1, hL.2.1, hL_m1⟩ ⟨hH.1, hH.2.1, hH_m1⟩ (-1 : ℝ) hq
      have hargL : (fun σ p => uLn n sn p + (-1 : ℝ) * uL s p) = ΔuL := funext fun _ => funext fun p => by dsimp [ΔuL]; ring
      have hargH : (fun σ p => uHn n sn p + (-1 : ℝ) * uH s p) = ΔuH := funext fun _ => funext fun p => by dsimp [ΔuH]; ring
      rw [hargL, hargH] at hlin
      have hraw_diff : ∀ (fn f : ℝ × ℝ → ℝ),
          PerX N fn → ContinuousOn fn (univ ×ˢ P.E) → (∃ M ≥ 0, HmLe N P (m - 2) fn M) →
          PerX N f → ContinuousOn f (univ ×ˢ P.E) → (∃ M ≥ 0, HmLe N P (m - 2) f M) →
          projL N fn q - projL N f q = projL N (fun p => fn p - f p) q ∧
          projH N fn q - projH N f q = projH N (fun p => fn p - f p) q := by
        intro fn f hfp hfc ⟨Mn, hMn, hfh⟩ hgp hgc ⟨M, hM, hgh⟩
        have h1 := projLH_linear hP hN (by omega : 2 ≤ m - 2) hMn hM hfp hfc hfh hgp hgc hgh (-1 : ℝ) q ⟨mem_univ _, hq⟩
        rw [show (fun p => fn p + (-1 : ℝ) * f p) = (fun p => fn p - f p) from funext fun p => by ring] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hrm_n := coupLH_raw_m2 hP hN hm hε hB hChm_pos hmul hL.1 (hdx_c _ hcdL) hdxL_h hH.1 (hdx_c _ hcdH) hdxH_h
        (hcsm_n_bd n sn hsn) (hcr_n_bd n sn hsn) (by positivity) hRn_g
      have hrm_0 := coupLH_raw_m2 hP hN hm hε hB hChm_pos hmul hL.1 (hdx_c _ hcdL) hdxL_h hH.1 (hdx_c _ hcdH) hdxH_h
        (hcsm_bd s hs) (hcr_bd s hs) (by positivity) hR_g
      have hdL := (hraw_diff _ _ hrm_n.1.1 hrm_n.1.2.1 hrm_n.1.2.2 hrm_0.1.1 hrm_0.1.2.1 hrm_0.1.2.2).1
      have hdH := (hraw_diff _ _ hrm_n.2.1 hrm_n.2.2.1 hrm_n.2.2.2 hrm_0.2.1 hrm_0.2.2.1 hrm_0.2.2.2).2
      have heqL : (fun p => (-((csm_n n sn p + cr_n n sn p) * dxRaw (uL s) p) - (csm_n n sn p + cr_n n sn p) * dxRaw (uH s) p + R_n n sn (g τ) p) -
          (-((csm s p + cr s p) * dxRaw (uL s) p) - (csm s p + cr s p) * dxRaw (uH s) p + R s (g τ) p)) =
          fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) + (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uH s) p) + ΔR p :=
        funext fun p => by dsimp [Δcsm, Δcr, ΔR]; ring
      have heqH : (fun p => (-((csm_n n sn p + cr_n n sn p) * dxRaw (uL s) p) + R_n n sn (g τ) p) -
          (-((csm s p + cr s p) * dxRaw (uL s) p) + R s (g τ) p)) =
          fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) + ΔR p :=
        funext fun p => by dsimp [Δcsm, Δcr, ΔR]; ring
      rw [heqL] at hdL; rw [heqH] at hdH
      have hlinL := hlin.1; have hlinH := hlin.2
      unfold coupL at hlinL ⊢; unfold coupH at hlinH ⊢
      exact ⟨by dsimp [g] at hdL; linarith, by dsimp [g] at hdH; linarith⟩
    -- Combine `T1` + `T2` in `HmLe (m - 1)` and bound by `M_tot * δ = γ`!
    have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 + 1 by omega)
    have hpow_le : ∀ k ≤ 5, ((m - 1 + 1 : ℕ) : ℝ) ^ k ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 := fun k hk =>
      pow_le_pow_right₀ hm1_ge1 hk
    constructor
    · have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hT1.2.2.2.1.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hT2L.1) hT1.2.2.2.1 hT2L
      have hae : (fun p => coupL N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) sn p - coupL N csm cr R uL uH s p) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
          (fun p => coupL N (csm_n n) (cr_n n) (R_n n) ΔuL ΔuH sn p +
            projL N (fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) + (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uH s) p) + ΔR p) p) := by
        rw [hmeas_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact (hpt_id q hq.2).1
      have htr := hmLeRaw_congr_ae hae hsum
      refine hmLeRaw_mono_bound (by positivity) ?_ htr
      have hm1 := hpow_le 1 (by omega); have hm3 := hpow_le 3 (by omega)
      rw [pow_one] at hm1
      have hle_M : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ) +
          ((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B) +
            ((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B)) + δ))) ≤ M_tot * δ := by
        have h1 : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ)) ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (2 * C_coup * (ε + 1)) * δ := by
          have : 2 * C_coup * ε * δ ≤ 2 * C_coup * (ε + 1) * δ := by nlinarith [hCcoup_pos, hδ]
          have := mul_le_mul hm1 this (by positivity) (by positivity); linarith
        have h2 : ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (2 * K_fac * δ * B) ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (4 * K_fac * (B + 1)) * δ := by
          have hKδ : 0 ≤ K_fac * δ := mul_nonneg hKf_pos.le hδ.le
          have : 2 * K_fac * δ * B ≤ 4 * K_fac * (B + 1) * δ := by nlinarith [mul_nonneg hKδ hB]
          have := mul_le_mul_of_nonneg_left this (pow_nonneg (Nat.cast_nonneg (m - 1 + 1)) 5); linarith
        have h3 : ((m - 1 + 1 : ℕ) : ℝ) ^ 3 * δ ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * 4 * δ := by
          have h3a := mul_le_mul_of_nonneg_right hm3 hδ.le
          have h3b : 0 ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * δ := mul_nonneg (pow_nonneg (Nat.cast_nonneg (m - 1 + 1)) 5) hδ.le
          linarith
        have hexp : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ) +
            ((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B) +
              ((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B)) + δ))) =
            ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ)) + ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (2 * K_fac * δ * B) +
            ((m - 1 + 1 : ℕ) : ℝ) ^ 3 * δ := by ring
        rw [hexp]; dsimp [M_tot]; linarith
      exact hle_M.trans_eq (mul_div_cancel₀ γ hMtot_pos.ne')
    · have hsum := hmLeRaw_add hlo (by positivity) (by positivity)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hT1.2.2.2.2.2.2.2.1)
        (by show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hT2H.1) hT1.2.2.2.2.2.2.2 hT2H
      have hae : (fun p => coupH N (csm_n n) (cr_n n) (R_n n) (uLn n) (uHn n) sn p - coupH N csm cr R uL uH s p) =ᵐ[cylMeas (N : ℝ) P.lo P.hi]
          (fun p => coupH N (csm_n n) (cr_n n) (R_n n) ΔuL ΔuH sn p +
            projH N (fun p => (-1 : ℝ) * ((Δcsm p + Δcr p) * dxRaw (uL s) p) + ΔR p) p) := by
        rw [hmeas_eq]; filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        exact (hpt_id q hq.2).2
      have htr := hmLeRaw_congr_ae hae hsum
      refine hmLeRaw_mono_bound (by positivity) ?_ htr
      have hm1 := hpow_le 1 (by omega); have hm3 := hpow_le 3 (by omega); have hm4 := hpow_le 4 (by omega)
      rw [pow_one] at hm1
      have hle_M : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ) +
          ((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B) + δ))) ≤ M_tot * δ := by
        have h1 : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ)) ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (2 * C_coup * (ε + 1)) * δ := by
          have : 2 * C_coup * ε * δ ≤ 2 * C_coup * (ε + 1) * δ := by nlinarith [hCcoup_pos, hδ]
          have := mul_le_mul hm1 this (by positivity) (by positivity); linarith
        have h2 : ((m - 1 + 1 : ℕ) : ℝ) ^ 4 * (K_fac * δ * B) ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * (4 * K_fac * (B + 1)) * δ := by
          have hKδ : 0 ≤ K_fac * δ := mul_nonneg hKf_pos.le hδ.le
          have : K_fac * δ * B ≤ 4 * K_fac * (B + 1) * δ := by nlinarith [mul_nonneg hKδ hB]
          have := mul_le_mul hm4 this (by positivity) (pow_nonneg (Nat.cast_nonneg (m - 1 + 1)) 5); linarith
        have h3 : ((m - 1 + 1 : ℕ) : ℝ) ^ 3 * δ ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * 4 * δ := by
          have h3a := mul_le_mul_of_nonneg_right hm3 hδ.le
          have h3b : 0 ≤ ((m - 1 + 1 : ℕ) : ℝ) ^ 5 * δ := mul_nonneg (pow_nonneg (Nat.cast_nonneg (m - 1 + 1)) 5) hδ.le
          linarith
        have hexp : ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ) +
            ((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (((m - 1 + 1 : ℕ) : ℝ) * (K_fac * δ * B) + δ))) =
            ((m - 1 + 1 : ℕ) : ℝ) * (C_coup * ε * (δ + δ)) + ((m - 1 + 1 : ℕ) : ℝ) ^ 4 * (K_fac * δ * B) +
            ((m - 1 + 1 : ℕ) : ℝ) ^ 3 * δ := by ring
        rw [hexp]; dsimp [M_tot]; linarith
      exact hle_M.trans_eq (mul_div_cancel₀ γ hMtot_pos.ne')
  exact ⟨fun γ hγ => let ⟨n₀, hn₀⟩ := hboth γ hγ; ⟨n₀, fun n hn τ hτ => (hn₀ n hn τ hτ).1⟩,
    fun γ hγ => let ⟨n₀, hn₀⟩ := hboth γ hγ; ⟨n₀, fun n hn τ hτ => (hn₀ n hn τ hτ).2⟩⟩

end SQG.Cyl


