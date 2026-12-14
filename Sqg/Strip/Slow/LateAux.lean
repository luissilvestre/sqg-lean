/-
Auxiliary analytic lemmas for the late periodic slow problem `(B5.3)` (`sqg.tex` §12,
lines 2345–2369):
1. `WienerPer` truncation, derivative, symmetry (`IsRealPer`/`IsOddPer`), frequency support
   closedness, continuous evaluation `wienerPerEvalCLM`, and `C¹` regularity for analytic-strip
   curves (`ρ > 0`) via `jetCurveParam_c1`.
2. Exact late periodic Banach-space RHS operator `lateRHS` in `WienerPer N ρ (JetC i P.lo P.hi)`
   with `lateRHS_isReal`, `lateRHS_isOdd`, `lateRHS_norm_zero`, `lateRHS_lip`,
   `lateRHS_sub_params`, joint continuity of `(σ, lam) ↦ potOpPer ... lam (Zx σ) (Z σ)`,
   and exact physical-space evaluation `lateRHS_eval` matching `graphF`.

Compiled via `lake env lean -o .lake/build/lib/lean/Sqg/Strip/Slow/LateAux.olean`
(do NOT run `lake build` per #66).
-/
import Sqg.Strip.Slow.PotBridge
import Sqg.Strip.Slow.Contraction

open MeasureTheory Filter Topology Real Set
open Complex (I)
open scoped ContDiff ENNReal Classical FourierTransform

noncomputable section

namespace SQG.Slow

/-! ### Section 1: `WienerPer` truncation, derivative, symmetry, and closedness helpers -/

lemma wienerPerTrunc_zero {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ) :
    wienerPerTrunc Λ (0 : WienerPer N ρ F) = 0 := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero F 1 (perWeightMeasure N ρ)) k
  rw [wienerPerTrunc_apply, h0]; simp

lemma wienerPerTrunc_sub {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a b : WienerPer N ρ F) :
    wienerPerTrunc Λ (a - b) = wienerPerTrunc Λ a - wienerPerTrunc Λ b := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_sub a b) k
  have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_sub (wienerPerTrunc Λ a) (wienerPerTrunc Λ b)) k
  rw [wienerPerTrunc_apply, h1, Pi.sub_apply, h2, Pi.sub_apply,
    wienerPerTrunc_apply, wienerPerTrunc_apply]
  split_ifs <;> simp

lemma wienerPerTrunc_eq_self_of_hasFreqSupport {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ Λ : ℝ}
    {a : WienerPer N ρ F} (ha : HasFreqSupportPer N Λ a) :
    wienerPerTrunc Λ a = a := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [wienerPerTrunc_apply]
  split_ifs with hle
  · rfl
  · exact (ha k (lt_of_not_ge hle)).symm

lemma wienerPerTrunc_hasFreqSupport {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a : WienerPer N ρ F) :
    HasFreqSupportPer N Λ (wienerPerTrunc Λ a) := by
  intro k hk
  rw [wienerPerTrunc_apply, ite_eq_right (fun hle => (not_le.2 hk hle).elim)]

lemma wienerPerTrunc_isReal {i N : ℕ} {lo hi ρ : ℝ} (Λ : ℝ)
    {a : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) :
    IsRealPer (wienerPerTrunc Λ a) := by
  intro k
  rw [wienerPerTrunc_apply, wienerPerTrunc_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs
  · exact ha k
  · ext m y; simp [JetC.conjJet]

lemma wienerPerTrunc_isOdd {i N : ℕ} {lo hi ρ : ℝ} (Λ : ℝ)
    {a : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a) :
    IsOddPer (wienerPerTrunc Λ a) := by
  intro k
  rw [wienerPerTrunc_apply, wienerPerTrunc_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs
  · exact ha k
  · ext m y; simp [JetC.negJet]

lemma wienerPerTrunc_continuous {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ) :
    Continuous (wienerPerTrunc Λ : WienerPer N ρ F → WienerPer N ρ F) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← wienerPerTrunc_sub, NNReal.coe_one, one_mul]
  exact wienerPerTrunc_norm_le Λ (a - b)

lemma wienerPerDeriv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℕ} {ρ : ℝ} (Λ : ℝ) :
    wienerPerDeriv N Λ (0 : WienerPer N ρ F) = 0 := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h0 := (ae_perWeight_iff _).1 (Lp.coeFn_zero F 1 (perWeightMeasure N ρ)) k
  rw [wienerPerDeriv_apply, h0]; simp

lemma wienerPerDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℕ} {ρ : ℝ} (Λ : ℝ)
    (a b : WienerPer N ρ F) :
    wienerPerDeriv N Λ (a - b) = wienerPerDeriv N Λ a - wienerPerDeriv N Λ b := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_sub a b) k
  have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_sub (wienerPerDeriv N Λ a) (wienerPerDeriv N Λ b)) k
  rw [wienerPerDeriv_apply, h1, Pi.sub_apply, h2, Pi.sub_apply,
    wienerPerDeriv_apply, wienerPerDeriv_apply]
  split_ifs <;> simp [smul_sub]

lemma wienerPerDeriv_hasFreqSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : ℕ} {ρ : ℝ} (Λ : ℝ) (a : WienerPer N ρ F) :
    HasFreqSupportPer N Λ (wienerPerDeriv N Λ a) := by
  intro k hk
  rw [wienerPerDeriv_apply, ite_eq_right (fun hle => (not_le.2 hk hle).elim)]

lemma hasFreqSupportPer_zero {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ) :
    HasFreqSupportPer N Λ (0 : WienerPer N ρ F) := by
  intro k _
  exact (ae_perWeight_iff _).1 (Lp.coeFn_zero F 1 (perWeightMeasure N ρ)) k

lemma hasFreqSupportPer_add {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ Λ : ℝ}
    {a b : WienerPer N ρ F} (ha : HasFreqSupportPer N Λ a) (hb : HasFreqSupportPer N Λ b) :
    HasFreqSupportPer N Λ (a + b) := by
  intro k hk
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) k
  rw [h1, Pi.add_apply, ha k hk, hb k hk, add_zero]

lemma hasFreqSupportPer_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {ρ Λ : ℝ}
    (c : ℝ) {a : WienerPer N ρ F} (ha : HasFreqSupportPer N Λ a) :
    HasFreqSupportPer N Λ (c • a) := by
  intro k hk
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a) k
  rw [h1, Pi.smul_apply, ha k hk, smul_zero]

lemma hasFreqSupportPer_mono {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ Λ₁ Λ₂ : ℝ}
    (h : Λ₁ ≤ Λ₂) {a : WienerPer N ρ F} (ha : HasFreqSupportPer N Λ₁ a) :
    HasFreqSupportPer N Λ₂ a :=
  fun k hk => ha k (lt_of_le_of_lt h hk)

lemma isClosed_hasFreqSupportPer {F : Type*} [NormedAddCommGroup F] {N : ℕ} {ρ : ℝ} (Λ : ℝ) :
    IsClosed {a : WienerPer N ρ F | HasFreqSupportPer N Λ a} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u a hu htend k hk
  have hterm : Tendsto (fun n => (u n : ℤ → F) k) atTop (𝓝 ((a : ℤ → F) k)) := by
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    have hexp_pos : 0 < exp (ρ * |(k : ℝ) / N|) := exp_pos _
    obtain ⟨n₀, hn₀⟩ := htend (ε * exp (ρ * |(k : ℝ) / N|)) (mul_pos hε hexp_pos)
    refine ⟨n₀, fun n hn => ?_⟩
    have hd := hn₀ n hn
    rw [dist_eq_norm] at hd ⊢
    have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub (u n) a) k
    have hle : exp (ρ * |(k : ℝ) / N|) * ‖(u n : ℤ → F) k - (a : ℤ → F) k‖ ≤ ‖u n - a‖ := by
      rw [wienerPer_norm_eq, perNorm]
      have hsum := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp (u n - a)))
      have hk_le := Summable.le_tsum hsum k (fun j _ => by positivity)
      simpa only [hsub, Pi.sub_apply] using hk_le
    have hlt := lt_of_le_of_lt hle hd
    exact (mul_lt_mul_iff_right₀ hexp_pos).1 (by linarith only [hlt])
  exact tendsto_nhds_unique hterm (tendsto_const_nhds.congr fun n => (hu n k hk).symm)

lemma isRealPer_sub {i N : ℕ} {lo hi ρ : ℝ} {a b : WienerPer N ρ (JetC i lo hi)}
    (ha : IsRealPer a) (hb : IsRealPer b) : IsRealPer (a - b) := by
  rw [isRealPer_iff_conjFlipPer] at ha hb ⊢
  rw [map_sub, ha, hb]

lemma isOddPer_sub {i N : ℕ} {lo hi ρ : ℝ} {a b : WienerPer N ρ (JetC i lo hi)}
    (ha : IsOddPer a) (hb : IsOddPer b) : IsOddPer (a - b) := by
  rw [isOddPer_iff_negFlipPer] at ha hb ⊢
  rw [map_sub, ha, hb]; abel

lemma mulJetConstPer_isReal {i N : ℕ} {lo hi ρ : ℝ} {g : JetC i lo hi} (hg : JetC.conjJet g = g)
    {a : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) :
    IsRealPer (mulJetConstPer g a) := by
  rw [isRealPer_iff_conjFlipPer] at ha ⊢
  rw [conjFlipPer_mulJetConstPer, hg, ha]

lemma mulJetConstPer_isOdd_of_odd_even {i N : ℕ} {lo hi ρ : ℝ} {g : JetC i lo hi}
    (hg : JetC.negJet g = -g) {a : WienerPer N ρ (JetC i lo hi)} (ha : IsEvenPer a) :
    IsOddPer (mulJetConstPer g a) := by
  rw [isOddPer_iff_negFlipPer]
  rw [isEvenPer_iff_negFlipPer] at ha
  rw [negFlipPer_mulJetConstPer, hg, ha, mulJetConstPer_neg_left]

lemma wienerPerConv_isReal {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    {a b : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) (hb : IsRealPer b) :
    IsRealPer (wienerPerConv hρ a b) := by
  rw [isRealPer_iff_conjFlipPer] at ha hb ⊢
  rw [conjFlipPer_conv, ha, hb]

lemma wienerPerConv_isOdd_of_odd_even {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    {a b : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a) (hb : IsEvenPer b) :
    IsOddPer (wienerPerConv hρ a b) := by
  rw [isOddPer_iff_negFlipPer] at ha ⊢
  rw [isEvenPer_iff_negFlipPer] at hb
  rw [negFlipPer_conv, ha, hb, show -a = (-1 : ℂ) • a by simp, wienerPerConv_smul_left]; simp

/-! ### Section 2: `wienerPerEvalCLM` and `C¹` regularity of analytic-strip `WienerPer` curves -/

/-- Evaluation `a ↦ wienerPerEval a x` as a continuous `ℝ`-linear map `WienerPer N ρ F →L[ℝ] F`
of norm `≤ 1` (for `0 ≤ ρ`). -/
def wienerPerEvalCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    WienerPer N ρ F →L[ℝ] F :=
  LinearMap.mkContinuous
    ({ toFun := fun a => wienerPerEval a x
       map_add' := fun a b => by
         unfold wienerPerEval
         have ha : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • (a : ℤ → F) k) := by
           refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
             (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))))
           rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
           exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
         have hb : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • (b : ℤ → F) k) := by
           refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
             (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))))
           rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
           exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
         rw [← ha.tsum_add hb]
         refine tsum_congr fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) k
         rw [h1, Pi.add_apply, smul_add]
       map_smul' := fun c a => by
         simp only [RingHom.id_apply]
         unfold wienerPerEval
         rw [← tsum_const_smul'' c]
         refine tsum_congr fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a) k
         rw [h1, Pi.smul_apply, smul_comm] } : WienerPer N ρ F →ₗ[ℝ] F)
    1 (fun a => by
      change ‖wienerPerEval a x‖ ≤ 1 * ‖a‖
      rw [one_mul, wienerPer_norm_eq, perNorm]
      have hsum := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
      have hnsum : Summable (fun k : ℤ => ‖Complex.exp (↑(x * (k : ℝ) / N) * I) • (a : ℤ → F) k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) hsum
      refine (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum (fun k => ?_) hsum)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))

lemma wienerPerEvalCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) (a : WienerPer N ρ F) :
    wienerPerEvalCLM hρ x a = wienerPerEval a x := rfl

lemma wienerPerEval_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a : WienerPer N ρ F) (x : ℝ) :
    ‖wienerPerEval a x‖ ≤ ‖a‖ := by
  have h1 := (wienerPerEvalCLM hρ x).le_opNorm a
  have h2 : ‖wienerPerEvalCLM (F := F) (N := N) hρ x‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖wienerPerEval a x‖ ≤ ‖wienerPerEvalCLM (F := F) (N := N) hρ x‖ * ‖a‖ := h1
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = ‖a‖ := one_mul _

lemma wienerPerEval_intervalIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} {ρ a b : ℝ} (hρ : 0 ≤ ρ) {g : ℝ → WienerPer N ρ F}
    (hg : IntervalIntegrable g volume a b) (x : ℝ) :
    wienerPerEval (∫ s in a..b, g s) x = ∫ s in a..b, wienerPerEval (g s) x :=
  ((wienerPerEvalCLM hρ x).intervalIntegral_comp_comm hg).symm

lemma wienerPerEval_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {s : Set ℝ} {t x : ℝ}
    {Z : ℝ → WienerPer N ρ F} {R : WienerPer N ρ F}
    (hZ : HasDerivWithinAt Z R s t) :
    HasDerivWithinAt (fun σ => wienerPerEval (Z σ) x) (wienerPerEval R x) s t := by
  have h1 := (wienerPerEvalCLM hρ x).hasFDerivAt.comp_hasDerivWithinAt t hZ
  exact h1

/-- Joint continuity of `(t, x) ↦ wienerPerEval (G t) x` on `Icc a b ×ˢ univ` for any continuous
curve `G : Icc a b → WienerPer N ρ F` with `0 < N` and `0 < ρ` (no band-limit needed!). -/
lemma contOn_wienerPerEval_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b)
    {G : ℝ → WienerPer N ρ F} (hG : ContinuousOn G (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ => wienerPerEval (G p.1) p.2) (Icc a b ×ˢ univ) := by
  obtain ⟨t_m, _, hG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hG.norm
  set MG : ℝ := ‖G t_m‖ + 1
  have hMG_nn : 0 ≤ MG := by positivity
  intro ⟨t₁, x₁⟩ ⟨ht₁, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hG t₁ ht₁) (ε / 2) (by positivity)
  set δ₂ : ℝ := ε / (2 * ((1 / ρ) * MG + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun ⟨t₂, x₂⟩ ⟨ht₂, _⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hG2_le : ‖G t₂‖ ≤ MG := (hG_max ht₂).trans (by linarith only [])
  have hcd := wienerPerEval_contDiff_and_bound hN hρ (G t₂)
  have hlip_x : ‖wienerPerEval (G t₂) x₂ - wienerPerEval (G t₂) x₁‖ ≤ ((1 / ρ) * MG) * |x₂ - x₁| := by
    have hconv : Convex ℝ (uIcc x₁ x₂) := convex_uIcc x₁ x₂
    have hdiff : ∀ x ∈ uIcc x₁ x₂,
        HasDerivWithinAt (wienerPerEval (G t₂)) (deriv (wienerPerEval (G t₂)) x) (uIcc x₁ x₂) x :=
      fun x _ => (hcd.1.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    have hbd : ∀ x ∈ uIcc x₁ x₂, ‖deriv (wienerPerEval (G t₂)) x‖ ≤ (1 / ρ) * MG := fun x _ => by
      have h1 := hcd.2 1 x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hG2_le (by positivity))
    simpa only [Real.norm_eq_abs] using
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd left_mem_uIcc right_mem_uIcc
  have hp1 : ‖wienerPerEval (G t₂) x₂ - wienerPerEval (G t₂) x₁‖ < ε / 2 := by
    have hx : |x₂ - x₁| < δ₂ := by
      simpa only [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
    calc ‖wienerPerEval (G t₂) x₂ - wienerPerEval (G t₂) x₁‖
        ≤ ((1 / ρ) * MG) * |x₂ - x₁| := hlip_x
      _ ≤ ((1 / ρ) * MG + 1) * |x₂ - x₁| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ((1 / ρ) * MG + 1) * δ₂ := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε / 2 := by dsimp only [δ₂]; field_simp
  have hp2 : ‖wienerPerEval (G t₂) x₁ - wienerPerEval (G t₁) x₁‖ < ε / 2 := by
    have hsub : wienerPerEval (G t₂) x₁ - wienerPerEval (G t₁) x₁ = wienerPerEval (G t₂ - G t₁) x₁ :=
      ((wienerPerEvalCLM hρ.le x₁).map_sub (G t₂) (G t₁)).symm
    rw [hsub]
    exact (wienerPerEval_norm_le hρ.le _ x₁).trans_lt (by
      simpa [dist_eq_norm] using h1 ht₂ (hdist.1.trans_le (min_le_left _ _)))
  rw [dist_eq_norm]
  have htri : wienerPerEval (G t₂) x₂ - wienerPerEval (G t₁) x₁ =
      (wienerPerEval (G t₂) x₂ - wienerPerEval (G t₂) x₁) +
      (wienerPerEval (G t₂) x₁ - wienerPerEval (G t₁) x₁) := by abel
  rw [htri]; exact (norm_add_le _ _).trans_lt (by linarith only [hp1, hp2])

/-- Joint continuity of `(t, x) ↦ deriv (wienerPerEval (G t)) x` on `Icc a b ×ˢ univ` for any
continuous curve `G : Icc a b → WienerPer N ρ F` with `0 < N` and `0 < ρ` (no band-limit needed!). -/
lemma contOn_wienerPerEval_deriv_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) {ρ a b : ℝ} (hρ : 0 < ρ) (hab : a ≤ b)
    {G : ℝ → WienerPer N ρ F} (hG : ContinuousOn G (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (wienerPerEval (G p.1)) p.2) (Icc a b ×ˢ univ) := by
  obtain ⟨t_m, _, hG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hG.norm
  set MG : ℝ := ‖G t_m‖ + 1
  have hMG_nn : 0 ≤ MG := by positivity
  intro ⟨t₁, x₁⟩ ⟨ht₁, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hG t₁ ht₁) (ε * ρ / 2) (by positivity)
  set δ₂ : ℝ := ε / (2 * ((2 / ρ ^ 2) * MG + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun ⟨t₂, x₂⟩ ⟨ht₂, _⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hG2_le : ‖G t₂‖ ≤ MG := (hG_max ht₂).trans (by linarith only [])
  have hcd2 := wienerPerEval_contDiff_and_bound hN hρ (G t₂)
  have hlip_x : ‖deriv (wienerPerEval (G t₂)) x₂ - deriv (wienerPerEval (G t₂)) x₁‖ ≤
      ((2 / ρ ^ 2) * MG) * |x₂ - x₁| := by
    have hconv : Convex ℝ (uIcc x₁ x₂) := convex_uIcc x₁ x₂
    have hcd_der : ContDiff ℝ (⊤ : ℕ∞) (deriv (wienerPerEval (G t₂))) :=
      (contDiff_infty_iff_deriv.1 hcd2.1).2
    have hdiff : ∀ x ∈ uIcc x₁ x₂,
        HasDerivWithinAt (deriv (wienerPerEval (G t₂))) (deriv (deriv (wienerPerEval (G t₂))) x) (uIcc x₁ x₂) x :=
      fun x _ => (hcd_der.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    have hbd : ∀ x ∈ uIcc x₁ x₂, ‖deriv (deriv (wienerPerEval (G t₂))) x‖ ≤ (2 / ρ ^ 2) * MG := fun x _ => by
      have h2 := hcd2.2 2 x
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h2
      have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [hfac] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hG2_le (by positivity))
    simpa only [Real.norm_eq_abs] using
      hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd left_mem_uIcc right_mem_uIcc
  have hp1 : ‖deriv (wienerPerEval (G t₂)) x₂ - deriv (wienerPerEval (G t₂)) x₁‖ < ε / 2 := by
    have hx : |x₂ - x₁| < δ₂ := by
      simpa only [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
    calc ‖deriv (wienerPerEval (G t₂)) x₂ - deriv (wienerPerEval (G t₂)) x₁‖
        ≤ ((2 / ρ ^ 2) * MG) * |x₂ - x₁| := hlip_x
      _ ≤ ((2 / ρ ^ 2) * MG + 1) * |x₂ - x₁| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ((2 / ρ ^ 2) * MG + 1) * δ₂ := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε / 2 := by dsimp only [δ₂]; field_simp
  have hp2 : ‖deriv (wienerPerEval (G t₂)) x₁ - deriv (wienerPerEval (G t₁)) x₁‖ < ε / 2 := by
    have hcd1 := wienerPerEval_contDiff_and_bound hN hρ (G t₁)
    have hfun : wienerPerEval (G t₂ - G t₁) = fun x => wienerPerEval (G t₂) x - wienerPerEval (G t₁) x :=
      funext fun x => (wienerPerEvalCLM hρ.le x).map_sub (G t₂) (G t₁)
    have hsub : deriv (wienerPerEval (G t₂)) x₁ - deriv (wienerPerEval (G t₁)) x₁ =
        deriv (wienerPerEval (G t₂ - G t₁)) x₁ := by
      rw [hfun]
      exact (deriv_sub (hcd2.1.differentiable (by simp) x₁) (hcd1.1.differentiable (by simp) x₁)).symm
    rw [hsub]
    have h1d := (wienerPerEval_contDiff_and_bound hN hρ (G t₂ - G t₁)).2 1 x₁
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one] at h1d
    have hdist_lt : ‖G t₂ - G t₁‖ < ε * ρ / 2 := by
      simpa [dist_eq_norm] using h1 ht₂ (hdist.1.trans_le (min_le_left _ _))
    calc ‖deriv (wienerPerEval (G t₂ - G t₁)) x₁‖
        ≤ (1 / ρ) * ‖G t₂ - G t₁‖ := h1d
      _ < (1 / ρ) * (ε * ρ / 2) := mul_lt_mul_of_pos_left hdist_lt (by positivity)
      _ = ε / 2 := by field_simp [hρ.ne']
  rw [dist_eq_norm]
  have htri : deriv (wienerPerEval (G t₂)) x₂ - deriv (wienerPerEval (G t₁)) x₁ =
      (deriv (wienerPerEval (G t₂)) x₂ - deriv (wienerPerEval (G t₂)) x₁) +
      (deriv (wienerPerEval (G t₂)) x₁ - deriv (wienerPerEval (G t₁)) x₁) := by abel
  rw [htri]; exact (norm_add_le _ _).trans_lt (by linarith only [hp1, hp2])

/-- Single polymorphic bundle of the 5 `wienerPerEval` hypotheses needed by `jetCurveParam_c1`,
for ANY `C¹` curve `Z : [0, b] → WienerPer N ρ F` with `0 < N` and `0 < ρ`! -/
lemma wienerPer_c1_bundle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {N : ℕ} (hN : 0 < N) {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    {Z R : ℝ → WienerPer N ρ F}
    (hR_cont : ContinuousOn R (Icc 0 b))
    (hZ_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt Z (R t) (Icc 0 b) t) :
    ContinuousOn (fun p : ℝ × ℝ => wienerPerEval (Z p.1) p.2) (Icc 0 b ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => wienerPerEval (R p.1) p.2) (Icc 0 b ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (wienerPerEval (Z p.1)) p.2) (Icc 0 b ×ˢ univ) ∧
    (∀ t ∈ Icc 0 b, ∀ x : ℝ,
      HasDerivWithinAt (fun σ => wienerPerEval (Z σ) x) (wienerPerEval (R t) x) (Icc 0 b) t) ∧
    (∀ t ∈ Icc 0 b, ∀ x : ℝ,
      HasDerivAt (wienerPerEval (Z t)) (deriv (wienerPerEval (Z t)) x) x) := by
  have hZ_cont : ContinuousOn Z (Icc 0 b) := fun t ht => (hZ_deriv t ht).continuousWithinAt
  exact ⟨contOn_wienerPerEval_curve hN hρ hb hZ_cont,
    contOn_wienerPerEval_curve hN hρ hb hR_cont,
    contOn_wienerPerEval_deriv_curve hN hρ hb hZ_cont,
    fun t ht _x => wienerPerEval_hasDerivWithinAt hρ.le (hZ_deriv t ht),
    fun t _ x => ((wienerPerEval_contDiff_and_bound hN hρ (Z t)).1.differentiable (by simp) x).hasDerivAt⟩

/-- Generic `C¹` regularity of `(t, (x, y)) ↦ evalPerGraph (Z t) (x, y)` for ANY `C¹` curve
`Z : [0, b] → WienerPer N ρ (JetC i lo hi)` with `0 < N`, `0 < ρ` (no band-limit needed!). -/
theorem wienerPer_curve_c1 {i N : ℕ} (hi1 : 1 ≤ i) (hN : 0 < N) {lo hi ρ b : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 < ρ) (hb : 0 < b)
    (Z R : ℝ → WienerPer N ρ (JetC i lo hi))
    (hR_cont : ContinuousOn R (Icc 0 b))
    (hZ_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt Z (R t) (Icc 0 b) t) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalPerGraph (Z a.1) a.2)
      (Icc 0 b ×ˢ (univ ×ˢ Eset lo hi)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wienerPer_c1_bundle hN hρ hb.le hR_cont hZ_deriv
  exact jetCurveParam_c1 hi1 hlo hlt hb
    (fun t x => wienerPerEval (Z t) x)
    (fun t x => wienerPerEval (R t) x)
    (fun t x => deriv (wienerPerEval (Z t)) x)
    h1 h2 h3 h4 h5

/-! ### Section 3: Late periodic Banach-space RHS `lateRHS` (`(e:slowlate)` / `graphF`) -/

/-- Exact late periodic Banach-space RHS `𝓕(Z)` in `WienerPer N ρ (JetC i P.lo P.hi)` realizing
`graphF ϱ (some d) P lam Bhat Φ Z` where `Φ = nuInv • perField2D (V0.1, V0.2)`:
`-(lam * Bhat) * (y + Z) * Z_x + lam * potOpPer(Z_x, Z) + nuInv * fieldCompPer(f2, Z) - (lam * nuInv) * fieldCompPer(f1, Z) * Z_x`.
Truncates `u` to `Λmax` first so it is globally Lipschitz on `{‖u‖ ≤ R}` even before symmetry
invariance is established. -/
def lateRHS {i N : ℕ} {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    (d Λmax Λ₂ lam Bhat nuInv : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (u : WienerPer N ρ (JetC i P.lo P.hi)) : WienerPer N ρ (JetC i P.lo P.hi) :=
  let Z := wienerPerTrunc Λmax u
  let Zx := wienerPerDeriv N Λmax Z
  (-(lam * Bhat)) • (mulJetConstPer JetC.coordY Zx + wienerPerConv hρ Z Zx) +
    lam • potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx Z +
    nuInv • fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ Z -
    (lam * nuInv) • wienerPerConv hρ (fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ Z) Zx

/-- `lateRHS` preserves `IsRealPer`. -/
theorem lateRHS_isReal {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {d Λ₂ lam : ℝ} (hd1 : 1 ≤ d) (hΛ₂ : 0 ≤ Λ₂) (hlam : 0 < lam)
    (Λmax Bhat nuInv : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    {u : WienerPer N ρ (JetC i P.lo P.hi)} (hu : IsRealPer u)
    (hZ_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖wienerPerTrunc Λmax u‖ ≤ 1 / 2) :
    IsRealPer (lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u) := by
  unfold lateRHS
  have hZ : IsRealPer (wienerPerTrunc Λmax u) := wienerPerTrunc_isReal Λmax hu
  have hZx : IsRealPer (wienerPerDeriv N Λmax (wienerPerTrunc Λmax u)) := wienerPerDeriv_isReal hZ
  refine isRealPer_sub (isRealPer_add (isRealPer_add ?_ ?_) ?_) ?_
  · exact isRealPer_rsmul _ (isRealPer_add (mulJetConstPer_isReal JetC.conjJet_coordY hZx)
      (wienerPerConv_isReal hρ hZ hZx))
  · exact isRealPer_rsmul _ (potOpPer_isReal hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hd1 Λmax lam hZx hZ hZ_pot)
  · exact isRealPer_rsmul _ (fieldCompPer_isReal hρ ϱ hRb hΛ₀ hf2 hlam hN hΛ₂ hZ)
  · exact isRealPer_rsmul _ (wienerPerConv_isReal hρ (fieldCompPer_isReal hρ ϱ hRb hΛ₀ hf1 hlam hN hΛ₂ hZ) hZx)

/-- `lateRHS` preserves `IsOddPer` when `f1, f2` are odd on `sqrSet (2 * Rb)`. -/
theorem lateRHS_isOdd {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {d Λ₂ lam : ℝ} (hd1 : 1 ≤ d) (hΛ₂ : 0 ≤ Λ₂) (hlam : 0 < lam)
    (Λmax Bhat nuInv : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (hf1_odd : ∀ p ∈ sqrSet (2 * Rb), f1 (-p) = -f1 p)
    (hf2_odd : ∀ p ∈ sqrSet (2 * Rb), f2 (-p) = -f2 p)
    {u : WienerPer N ρ (JetC i P.lo P.hi)} (hu : IsOddPer u)
    (hZ_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖wienerPerTrunc Λmax u‖ ≤ 1 / 2) :
    IsOddPer (lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u) := by
  unfold lateRHS
  have hZ : IsOddPer (wienerPerTrunc Λmax u) := wienerPerTrunc_isOdd Λmax hu
  have hZx : IsEvenPer (wienerPerDeriv N Λmax (wienerPerTrunc Λmax u)) := wienerPerDeriv_isEven_of_isOdd hZ
  have hp_odd : ∀ y : ℝ, P.p (-y) = -P.p y := fun y => by simp [Profile.p, Real.sign_neg, hP.φ_even]
  refine isOddPer_sub (isOddPer_add (isOddPer_add ?_ ?_) ?_) ?_
  · exact isOddPer_rsmul _ (isOddPer_add (mulJetConstPer_isOdd_of_odd_even JetC.negJet_coordY hZx)
      (wienerPerConv_isOdd_of_odd_even hρ hZ hZx))
  · exact isOddPer_rsmul _ (potOpPer_isOdd hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hp_odd hd1 Λmax lam hZx hZ hZ_pot)
  · exact isOddPer_rsmul _ (fieldCompPer_isOdd hρ ϱ hRb hΛ₀ hf2 hf2_odd hlam hN hΛ₂ hZ)
  · exact isOddPer_rsmul _ (wienerPerConv_isOdd_of_odd_even hρ
      (fieldCompPer_isOdd hρ ϱ hRb hΛ₀ hf1 hf1_odd hlam hN hΛ₂ hZ) hZx)

private lemma profJet_bdd_Icc (i : ℕ) {lo hi : ℝ} (hhi : 0 < hi)
    (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) :
    ∃ C_p ≥ 0, ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p := by
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : -2 * hi ≤ 2 * hi))
    (profJet_continuous (i := i) (lo := lo) (hi := hi) p hp).norm.continuousOn
  exact ⟨‖profJet i lo hi p hp s₀‖, norm_nonneg _, fun s hs => hmax hs⟩

/-- Norm of `lateRHS` at `u = 0` (only `nuInv • fieldCompPer ... f2 0` survives!). -/
theorem lateRHS_norm_zero {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {d Λ₂ lam : ℝ} (hd1 : 1 ≤ d) (hΛ₂ : 0 ≤ Λ₂) (hlam : 0 < lam)
    (Λmax Bhat nuInv : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb))) :
    ‖lateRHS (i := i) hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 0‖ ≤
      |nuInv| * (exp (ρ * Λ₂ + 2 * π * Λ₀) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
        ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2 u : ℂ)) w‖) := by
  have hpot0 : potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam
      (0 : WienerPer N ρ (JetC i P.lo P.hi)) 0 = 0 := by
    have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
    obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_bdd_Icc i hhi P.p (profile_p_contDiff hP)
    have hbd := (potOpPer_summable_and_norm_le (N := N) hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hCp_nn hCp hd1 Λmax lam 0 0 (by simp)).2
    rw [norm_zero, mul_zero] at hbd
    exact norm_eq_zero.1 (le_antisymm hbd (norm_nonneg _))
  have hconv0 : ∀ A : WienerPer N ρ (JetC i P.lo P.hi), wienerPerConv hρ A 0 = 0 := fun A => by
    have h := wienerPerConv_norm_le hρ A 0
    rw [norm_zero, mul_zero] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  have hmul0 : mulJetConstPer (JetC.coordY : JetC i P.lo P.hi) (0 : WienerPer N ρ (JetC i P.lo P.hi)) = 0 := by
    have h := mulJetConstPer_norm_le (JetC.coordY : JetC i P.lo P.hi) (0 : WienerPer N ρ (JetC i P.lo P.hi))
    rw [norm_zero, mul_zero] at h
    exact norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  have heq : lateRHS (i := i) hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 0 =
      nuInv • fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ 0 := by
    unfold lateRHS
    dsimp only
    rw [wienerPerTrunc_zero, wienerPerDeriv_zero, hmul0, hconv0, hpot0, hconv0]
    simp
  rw [heq, norm_smul, Real.norm_eq_abs]
  have h1 := fieldCompPer_norm_le hρ ϱ hRb hΛ₀ hf2 hlam hN hΛ₂ (0 : WienerPer N ρ (JetC i P.lo P.hi))
  simp only [norm_zero, add_zero, mul_one] at h1
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Uniform Lipschitz bound for `lateRHS` in `u` on `{‖u‖ ≤ R}`! -/
theorem lateRHS_lip {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi), ‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C_p)
    {d Λmax Λ₂ lam R Bhat nuInv Fbox : ℝ} (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hΛ₂ : 0 ≤ Λ₂)
    (hlam : 0 < lam) (hFbox : 0 ≤ Fbox)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (hf1_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f1 u : ℂ)) w‖) ≤ Fbox)
    (hf2_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2 u : ℂ)) w‖) ≤ Fbox)
    (hR_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * R ≤ 1 / 2)
    {u₁ u₂ : WienerPer N ρ (JetC i P.lo P.hi)} (hu₁ : ‖u₁‖ ≤ R) (hu₂ : ‖u₂‖ ≤ R) :
    ‖lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u₁ -
        lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u₂‖ ≤
      (|lam * Bhat| * ((P.hi + 1) + 2 * R) * Λmax +
        lam * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          (16 * diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam +
            192 * (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * R) * Λmax +
        |nuInv| * ((2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) *
          (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox) +
        (lam * |nuInv|) * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) *
          (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox * Λmax * (1 + 2 * π * Λ₀ * R))) *
        ‖u₁ - u₂‖ := by
  have hR_nn : 0 ≤ R := (norm_nonneg u₁).trans hu₁
  have hhi_nn : 0 ≤ P.hi := (hP.lo_pos.trans hP.lo_lt_hi).le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set Z₁ := wienerPerTrunc Λmax u₁
  set Z₂ := wienerPerTrunc Λmax u₂
  set Zx₁ := wienerPerDeriv N Λmax Z₁
  set Zx₂ := wienerPerDeriv N Λmax Z₂
  have hZ1_le : ‖Z₁‖ ≤ R := (wienerPerTrunc_norm_le Λmax u₁).trans hu₁
  have hZ2_le : ‖Z₂‖ ≤ R := (wienerPerTrunc_norm_le Λmax u₂).trans hu₂
  have hZ_diff : ‖Z₁ - Z₂‖ ≤ ‖u₁ - u₂‖ := by
    rw [← wienerPerTrunc_sub]; exact wienerPerTrunc_norm_le Λmax _
  have hZx1_le : ‖Zx₁‖ ≤ Λmax * R :=
    (wienerPerDeriv_norm_le hΛmax Z₁).trans (mul_le_mul_of_nonneg_left hZ1_le hΛmax)
  have hZx2_le : ‖Zx₂‖ ≤ Λmax * R :=
    (wienerPerDeriv_norm_le hΛmax Z₂).trans (mul_le_mul_of_nonneg_left hZ2_le hΛmax)
  have hZx_diff : ‖Zx₁ - Zx₂‖ ≤ Λmax * ‖u₁ - u₂‖ := by
    rw [← wienerPerDeriv_sub]
    exact (wienerPerDeriv_norm_le hΛmax _).trans (mul_le_mul_of_nonneg_left hZ_diff hΛmax)
  set A1 := (-(lam * Bhat)) • (mulJetConstPer JetC.coordY Zx₁ + wienerPerConv hρ Z₁ Zx₁)
  set A2 := (-(lam * Bhat)) • (mulJetConstPer JetC.coordY Zx₂ + wienerPerConv hρ Z₂ Zx₂)
  set B1 := lam • potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx₁ Z₁
  set B2 := lam • potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx₂ Z₂
  set C1 := nuInv • fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ Z₁
  set C2 := nuInv • fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ Z₂
  set D1 := (lam * nuInv) • wienerPerConv hρ (fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ Z₁) Zx₁
  set D2 := (lam * nuInv) • wienerPerConv hρ (fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ Z₂) Zx₂
  have hsplit : lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u₁ -
      lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u₂ =
      (A1 - A2) + ((B1 - B2) + ((C1 - C2) - (D1 - D2))) := by
    change (A1 + B1 + C1 - D1) - (A2 + B2 + C2 - D2) = _; abel
  rw [hsplit]
  have hA : ‖A1 - A2‖ ≤ |lam * Bhat| * ((P.hi + 1) + 2 * R) * Λmax * ‖u₁ - u₂‖ := by
    dsimp only [A1, A2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
    have hinner : (mulJetConstPer JetC.coordY Zx₁ + wienerPerConv hρ Z₁ Zx₁) -
        (mulJetConstPer JetC.coordY Zx₂ + wienerPerConv hρ Z₂ Zx₂) =
        mulJetConstPer JetC.coordY (Zx₁ - Zx₂) +
        (wienerPerConv hρ (Z₁ - Z₂) Zx₁ + wienerPerConv hρ Z₂ (Zx₁ - Zx₂)) := by
      rw [mulJetConstPer_sub_right, wienerPerConv_sub_left, wienerPerConv_sub_right]; abel
    rw [hinner]
    have h1 : ‖mulJetConstPer (JetC.coordY : JetC i P.lo P.hi) (Zx₁ - Zx₂)‖ ≤ (P.hi + 1) * (Λmax * ‖u₁ - u₂‖) :=
      (mulJetConstPer_norm_le _ _).trans (mul_le_mul (JetC.coordY_norm_le (hhi := hhi_nn)) hZx_diff (norm_nonneg _) (by positivity))
    have h2 : ‖wienerPerConv hρ (Z₁ - Z₂) Zx₁‖ ≤ ‖u₁ - u₂‖ * (Λmax * R) :=
      (wienerPerConv_norm_le hρ _ _).trans (mul_le_mul hZ_diff hZx1_le (norm_nonneg _) (norm_nonneg _))
    have h3 : ‖wienerPerConv hρ Z₂ (Zx₁ - Zx₂)‖ ≤ R * (Λmax * ‖u₁ - u₂‖) :=
      (wienerPerConv_norm_le hρ _ _).trans (mul_le_mul hZ2_le hZx_diff (norm_nonneg _) hR_nn)
    have htot := (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
    refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans_eq (by ring)
  have hB : ‖B1 - B2‖ ≤ lam * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
      (16 * diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam +
        192 * (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * R) * Λmax * ‖u₁ - u₂‖ := by
    dsimp only [B1, B2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    set P11 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx₁ Z₁
    set P21 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx₂ Z₁
    set P22 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam Zx₂ Z₂
    have hM := (diffPerFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax lam).le
    have hZ1_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖Z₁‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hZ1_le hM).trans hR_pot
    have h1 : ‖P11 - P21‖ ≤ 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * (Λmax * ‖u₁ - u₂‖) := by
      rw [show P11 - P21 = potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam (Zx₁ - Zx₂) Z₁ from
        potOpPer_sub_F hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) hd1 Λmax lam Zx₁ Zx₂ Z₁ hZ1_pot]
      refine (potOpPer_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
        hCp_nn hCp hd1 Λmax lam (Zx₁ - Zx₂) Z₁ hZ1_pot).2.trans ?_
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      exact mul_le_mul_of_nonneg_left hZx_diff (by positivity)
    have h2 : ‖P21 - P22‖ ≤ 192 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * (Λmax * R) * ‖u₁ - u₂‖ := by
      refine (potOpPer_lip_Z hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
        hCp_nn hCp hd1 Λmax lam Zx₂ Z₁ Z₂ hZ1_le hZ2_le hR_pot).trans ?_
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hZx2_le (by positivity)) hZ_diff (norm_nonneg _) (by positivity)
    have htri : P11 - P22 = (P11 - P21) + (P21 - P22) := by abel
    rw [htri]
    have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
    refine (mul_le_mul_of_nonneg_left htot hlam.le).trans_eq (by ring)
  set Pf : ℝ := exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox
  have hPf_nn : 0 ≤ Pf := by positivity
  have hC : ‖C1 - C2‖ ≤ |nuInv| * ((2 * π * Λ₀) * Pf) * ‖u₁ - u₂‖ := by
    dsimp only [C1, C2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hfc : ‖fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ Z₁ - fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ Z₂‖ ≤
        (2 * π * Λ₀) * Pf * ‖u₁ - u₂‖ := by
      refine (fieldCompPer_lip_Z hρ ϱ hRb hΛ₀ hf2 hlam hN hΛ₂ hZ1_le hZ2_le).trans ?_
      dsimp only [Pf]
      have hmul : (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2 u : ℂ)) w‖) ≤
          (2 * π * Λ₀) * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox) := by
        have h1 := mul_le_mul_of_nonneg_left hf2_box
          (show 0 ≤ (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) by positivity)
        exact h1.trans_eq (by ring)
      exact mul_le_mul hmul hZ_diff (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hfc (abs_nonneg _)).trans_eq (by ring)
  have hD : ‖D1 - D2‖ ≤ (lam * |nuInv|) * (Pf * Λmax * (1 + 2 * π * Λ₀ * R)) * ‖u₁ - u₂‖ := by
    dsimp only [D1, D2]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    set F1 := fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ Z₁
    set F2 := fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ Z₂
    have htri : wienerPerConv hρ F1 Zx₁ - wienerPerConv hρ F2 Zx₂ =
        wienerPerConv hρ F1 (Zx₁ - Zx₂) + wienerPerConv hρ (F1 - F2) Zx₂ := by
      rw [wienerPerConv_sub_right, wienerPerConv_sub_left]; abel
    rw [htri]
    have hF1_le : ‖F1‖ ≤ Pf := by
      refine (fieldCompPer_norm_le hρ ϱ hRb hΛ₀ hf1 hlam hN hΛ₂ Z₁).trans ?_
      dsimp only [Pf]
      have hexp : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z₁‖)) ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) :=
        exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hZ1_le]) (by positivity)) _)
      have h1 : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z₁‖)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) ≤
          exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) := by gcongr
      exact mul_le_mul h1 hf1_box (integral_nonneg fun _ => norm_nonneg _) (by positivity)
    have hF_diff : ‖F1 - F2‖ ≤ (2 * π * Λ₀) * Pf * ‖u₁ - u₂‖ := by
      refine (fieldCompPer_lip_Z hρ ϱ hRb hΛ₀ hf1 hlam hN hΛ₂ hZ1_le hZ2_le).trans ?_
      dsimp only [Pf]
      have hmul : (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f1 u : ℂ)) w‖) ≤
          (2 * π * Λ₀) * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox) := by
        have h1 := mul_le_mul_of_nonneg_left hf1_box
          (show 0 ≤ (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) by positivity)
        exact h1.trans_eq (by ring)
      exact mul_le_mul hmul hZ_diff (norm_nonneg _) (by positivity)
    have h1 : ‖wienerPerConv hρ F1 (Zx₁ - Zx₂)‖ ≤ Pf * (Λmax * ‖u₁ - u₂‖) :=
      (wienerPerConv_norm_le hρ _ _).trans (mul_le_mul hF1_le hZx_diff (norm_nonneg _) hPf_nn)
    have h2 : ‖wienerPerConv hρ (F1 - F2) Zx₂‖ ≤ ((2 * π * Λ₀) * Pf * ‖u₁ - u₂‖) * (Λmax * R) :=
      (wienerPerConv_norm_le hρ _ _).trans (mul_le_mul hF_diff hZx2_le (norm_nonneg _) (by positivity))
    have htot : ‖wienerPerConv hρ F1 (Zx₁ - Zx₂) + wienerPerConv hρ (F1 - F2) Zx₂‖ ≤
        Pf * Λmax * (1 + 2 * π * Λ₀ * R) * ‖u₁ - u₂‖ :=
      ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)
  have h1 := norm_add_le (A1 - A2) ((B1 - B2) + ((C1 - C2) - (D1 - D2)))
  have h2 := norm_add_le (B1 - B2) ((C1 - C2) - (D1 - D2))
  have h3 := norm_sub_le (C1 - C2) (D1 - D2)
  have hrhs_eq :
      |lam * Bhat| * ((P.hi + 1) + 2 * R) * Λmax * ‖u₁ - u₂‖ +
        lam * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          (16 * diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam +
            192 * (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * R) * Λmax * ‖u₁ - u₂‖ +
        |nuInv| * ((2 * π * Λ₀) * Pf) * ‖u₁ - u₂‖ +
        (lam * |nuInv|) * (Pf * Λmax * (1 + 2 * π * Λ₀ * R)) * ‖u₁ - u₂‖ =
      (|lam * Bhat| * ((P.hi + 1) + 2 * R) * Λmax +
        lam * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          (16 * diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam +
            192 * (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * R) * Λmax +
        |nuInv| * ((2 * π * Λ₀) * Pf) +
        (lam * |nuInv|) * (Pf * Λmax * (1 + 2 * π * Λ₀ * R))) * ‖u₁ - u₂‖ := by ring
  linarith [hA, hB, hC, hD, h1, h2, h3, hrhs_eq]

private lemma cutField2D_fourier_box_sub_le (ϱ : GevreyBump) {Rb Λ₀ M : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hM : 0 ≤ M)
    {g₁ g₂ : ℝ × ℝ → ℝ}
    (hsup : ∀ p ∈ sqrSet (2 * Rb), |g₁ p - g₂ p| ≤ M) :
    (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => g₁ p - g₂ p) u : ℂ)) w‖) ≤
      (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by
  have hbox_vol : volume.real (freqBox2D Λ₀) = 4 * Λ₀ ^ 2 := by
    rw [freqBox2D_eq_preimage]
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbox_fin : volume (freqBox2D Λ₀) < ⊤ := by
    rw [freqBox2D_eq_preimage, volume_preserving_e2Prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  calc (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => g₁ p - g₂ p) u : ℂ)) w‖)
      ≤ ‖∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => g₁ p - g₂ p) u : ℂ)) w‖‖ :=
        le_abs_self _
    _ ≤ (16 * Rb ^ 2 * M) * volume.real (freqBox2D Λ₀) :=
        norm_setIntegral_le_of_norm_le_const hbox_fin fun w _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_fourier_cutField2D_le_sup ϱ hRb hM hsup w
    _ = (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := by rw [hbox_vol]; ring

/-- Parameter perturbation bound for `lateRHS` at fixed `u` (varying `lam, Bhat, nuInv, f1, f2`),
keeping the `lam`-perturbation of `potOpPer` and `fieldCompPer` explicit so both `Gb_cont` and
uniform `Gb_tendsto` follow cleanly! -/
theorem lateRHS_sub_params {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi), ‖profJet i P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C_p)
    {d Λmax Λ₂ R lam₁ lam₂ B₁ B₂ ν₁ ν₂ Fbox M₁ M₂ : ℝ}
    (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hΛ₂ : 0 ≤ Λ₂)
    (hlam1 : 0 < lam₁) (hlam2 : 0 < lam₂) (hFbox : 0 ≤ Fbox) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {f1₁ f1₂ f2₁ f2₂ : ℝ × ℝ → ℝ}
    (hf1₁ : ContinuousOn f1₁ (sqrSet (2 * Rb))) (hf1₂ : ContinuousOn f1₂ (sqrSet (2 * Rb)))
    (hf2₁ : ContinuousOn f2₁ (sqrSet (2 * Rb))) (hf2₂ : ContinuousOn f2₂ (sqrSet (2 * Rb)))
    (hf1₂_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f1₂ u : ℂ)) w‖) ≤ Fbox)
    (hf2₂_box : (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f2₂ u : ℂ)) w‖) ≤ Fbox)
    (hsup1 : ∀ p ∈ sqrSet (2 * Rb), |f1₁ p - f1₂ p| ≤ M₁)
    (hsup2 : ∀ p ∈ sqrSet (2 * Rb), |f2₁ p - f2₂ p| ≤ M₂)
    (hR_pot2 : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam₂ * R ≤ 1 / 2)
    {u : WienerPer N ρ (JetC i P.lo P.hi)} (hu : ‖u‖ ≤ R) :
    let Z := wienerPerTrunc Λmax u
    let Zx := wienerPerDeriv N Λmax Z
    ‖lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam₁ B₁ ν₁ hf1₁ hf2₁ u -
        lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam₂ B₂ ν₂ hf1₂ hf2₂ u‖ ≤
      |lam₁ * B₁ - lam₂ * B₂| * (((P.hi + 1) + R) * (Λmax * R)) +
      lam₁ * ‖potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam₁ Zx Z -
        potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam₂ Zx Z‖ +
      |lam₁ - lam₂| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam₂ * (Λmax * R)) +
      |ν₁| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₂)) +
        ‖fieldCompPer hρ ϱ hRb hΛ₀ hf2₂ lam₁ hN Λ₂ Z - fieldCompPer hρ ϱ hRb hΛ₀ hf2₂ lam₂ hN Λ₂ Z‖) +
      |ν₁ - ν₂| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox) +
      (lam₁ * |ν₁|) * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁)) +
        ‖fieldCompPer hρ ϱ hRb hΛ₀ hf1₂ lam₁ hN Λ₂ Z - fieldCompPer hρ ϱ hRb hΛ₀ hf1₂ lam₂ hN Λ₂ Z‖) * (Λmax * R) +
      |lam₁ * ν₁ - lam₂ * ν₂| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) *
        (2 * Λ₂ + 1 / (N : ℝ)) * Fbox * (Λmax * R)) := by
  dsimp only
  have hR_nn : 0 ≤ R := (norm_nonneg u).trans hu
  have hhi_nn : 0 ≤ P.hi := (hP.lo_pos.trans hP.lo_lt_hi).le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set Z := wienerPerTrunc Λmax u
  set Zx := wienerPerDeriv N Λmax Z
  have hZ_le : ‖Z‖ ≤ R := (wienerPerTrunc_norm_le Λmax u).trans hu
  have hZx_le : ‖Zx‖ ≤ Λmax * R :=
    (wienerPerDeriv_norm_le hΛmax Z).trans (mul_le_mul_of_nonneg_left hZ_le hΛmax)
  have hZ_pot2 : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam₂ * ‖Z‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hZ_le (diffPerFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax lam₂).le).trans hR_pot2
  have hbox_sub : ∀ {g₁ g₂ : ℝ × ℝ → ℝ} {M : ℝ}, 0 ≤ M →
      (∀ p ∈ sqrSet (2 * Rb), |g₁ p - g₂ p| ≤ M) →
      (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => g₁ p - g₂ p) u : ℂ)) w‖) ≤
        (4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M) := fun hM hsup =>
    cutField2D_fourier_box_sub_le ϱ hRb hΛ₀ hM hsup
  -- Split `lateRHS₁ - lateRHS₂` into 4 pieces
  set Q1 := mulJetConstPer JetC.coordY Zx + wienerPerConv hρ Z Zx
  set P1 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam₁ Zx Z
  set P2 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam₂ Zx Z
  set C11 := fieldCompPer hρ ϱ hRb hΛ₀ hf2₁ lam₁ hN Λ₂ Z
  set C12 := fieldCompPer hρ ϱ hRb hΛ₀ hf2₂ lam₁ hN Λ₂ Z
  set C22 := fieldCompPer hρ ϱ hRb hΛ₀ hf2₂ lam₂ hN Λ₂ Z
  set D11 := fieldCompPer hρ ϱ hRb hΛ₀ hf1₁ lam₁ hN Λ₂ Z
  set D12 := fieldCompPer hρ ϱ hRb hΛ₀ hf1₂ lam₁ hN Λ₂ Z
  set D22 := fieldCompPer hρ ϱ hRb hΛ₀ hf1₂ lam₂ hN Λ₂ Z
  have hsplit : lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam₁ B₁ ν₁ hf1₁ hf2₁ u -
      lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam₂ B₂ ν₂ hf1₂ hf2₂ u =
      (-(lam₁ * B₁ - lam₂ * B₂)) • Q1 +
      ((lam₁ • (P1 - P2) + (lam₁ - lam₂) • P2) +
       ((ν₁ • ((C11 - C12) + (C12 - C22)) + (ν₁ - ν₂) • C22) -
        ((lam₁ * ν₁) • wienerPerConv hρ ((D11 - D12) + (D12 - D22)) Zx +
          (lam₁ * ν₁ - lam₂ * ν₂) • wienerPerConv hρ D22 Zx))) := by
    change ((-(lam₁ * B₁)) • Q1 + lam₁ • P1 + ν₁ • C11 - (lam₁ * ν₁) • wienerPerConv hρ D11 Zx) -
      ((-(lam₂ * B₂)) • Q1 + lam₂ • P2 + ν₂ • C22 - (lam₂ * ν₂) • wienerPerConv hρ D22 Zx) = _
    rw [wienerPerConv_add_left, wienerPerConv_sub_left, wienerPerConv_sub_left]
    module
  rw [hsplit]
  have hQ1 : ‖(-(lam₁ * B₁ - lam₂ * B₂)) • Q1‖ ≤ |lam₁ * B₁ - lam₂ * B₂| * (((P.hi + 1) + R) * (Λmax * R)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ‖mulJetConstPer (JetC.coordY : JetC i P.lo P.hi) Zx‖ ≤ (P.hi + 1) * (Λmax * R) :=
      (mulJetConstPer_norm_le _ _).trans (mul_le_mul (JetC.coordY_norm_le (hhi := hhi_nn)) hZx_le (norm_nonneg _) (by positivity))
    have h2 : ‖wienerPerConv hρ Z Zx‖ ≤ R * (Λmax * R) :=
      (wienerPerConv_norm_le hρ _ _).trans (mul_le_mul hZ_le hZx_le (norm_nonneg _) hR_nn)
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hP_bd : ‖lam₁ • (P1 - P2) + (lam₁ - lam₂) • P2‖ ≤
      lam₁ * ‖P1 - P2‖ + |lam₁ - lam₂| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam₂ * (Λmax * R)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam1]
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      have hM := (diffPerFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax lam₂).le
      exact (potOpPer_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
        hCp_nn hCp hd1 Λmax lam₂ Zx Z hZ_pot2).2.trans (mul_le_mul_of_nonneg_left hZx_le (by positivity))
  have hexp_Z : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) :=
    exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith only [hZ_le]) (by positivity)) _)
  have hC11_12 : ‖C11 - C12‖ ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) *
      (2 * Λ₂ + 1 / (N : ℝ)) * ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₂)) := by
    dsimp only [C11, C12]
    rw [fieldCompPer_sub_f hρ ϱ hRb hΛ₀ hf2₁ hf2₂ hlam1 hN hΛ₂ Z]
    refine (fieldCompPer_norm_le hρ ϱ hRb hΛ₀ (hf2₁.sub hf2₂) hlam1 hN hΛ₂ Z).trans ?_
    have h1 : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) ≤
        exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) := by gcongr
    exact mul_le_mul h1 (hbox_sub hM₂ hsup2) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hC22_bd : ‖C22‖ ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) *
      (2 * Λ₂ + 1 / (N : ℝ)) * Fbox := by
    refine (fieldCompPer_norm_le hρ ϱ hRb hΛ₀ hf2₂ hlam2 hN hΛ₂ Z).trans ?_
    have h1 : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) ≤
        exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) := by gcongr
    exact mul_le_mul h1 hf2₂_box (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hD11_12 : ‖D11 - D12‖ ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) *
      (2 * Λ₂ + 1 / (N : ℝ)) * ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁)) := by
    dsimp only [D11, D12]
    rw [fieldCompPer_sub_f hρ ϱ hRb hΛ₀ hf1₁ hf1₂ hlam1 hN hΛ₂ Z]
    refine (fieldCompPer_norm_le hρ ϱ hRb hΛ₀ (hf1₁.sub hf1₂) hlam1 hN hΛ₂ Z).trans ?_
    have h1 : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) ≤
        exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) := by gcongr
    exact mul_le_mul h1 (hbox_sub hM₁ hsup1) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hD22_bd : ‖D22‖ ≤ exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) *
      (2 * Λ₂ + 1 / (N : ℝ)) * Fbox := by
    refine (fieldCompPer_norm_le hρ ϱ hRb hΛ₀ hf1₂ hlam2 hN hΛ₂ Z).trans ?_
    have h1 : exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) ≤
        exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) := by gcongr
    exact mul_le_mul h1 hf1₂_box (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have hC_bd : ‖ν₁ • ((C11 - C12) + (C12 - C22)) + (ν₁ - ν₂) • C22‖ ≤
      |ν₁| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₂)) + ‖C12 - C22‖) +
      |ν₁ - ν₂| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * Fbox) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hC11_12 le_rfl)) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hC22_bd (abs_nonneg _)
  have hD_bd : ‖(lam₁ * ν₁) • wienerPerConv hρ ((D11 - D12) + (D12 - D22)) Zx +
      (lam₁ * ν₁ - lam₂ * ν₂) • wienerPerConv hρ D22 Zx‖ ≤
      (lam₁ * |ν₁|) * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₁ * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ((4 * Λ₀ ^ 2) * (16 * Rb ^ 2 * M₁)) + ‖D12 - D22‖) * (Λmax * R) +
      |lam₁ * ν₁ - lam₂ * ν₂| * (exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam₂ * Rb / π) *
        (2 * Λ₂ + 1 / (N : ℝ)) * Fbox * (Λmax * R)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam1]
      have hcv := (wienerPerConv_norm_le hρ ((D11 - D12) + (D12 - D22)) Zx).trans
        (mul_le_mul ((norm_add_le _ _).trans (add_le_add hD11_12 le_rfl)) hZx_le (norm_nonneg _) (by positivity))
      exact (mul_le_mul_of_nonneg_left hcv (by positivity)).trans_eq (by ring)
    · rw [norm_smul, Real.norm_eq_abs]
      have hcv := (wienerPerConv_norm_le hρ D22 Zx).trans (mul_le_mul hD22_bd hZx_le (norm_nonneg _) (by positivity))
      exact mul_le_mul_of_nonneg_left hcv (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hQ1 ((norm_add_le _ _).trans (add_le_add hP_bd ((norm_sub_le _ _).trans (add_le_add hC_bd hD_bd))))).trans_eq ?_
  ring

/-- Joint continuity of `(σ, lam) ↦ potOpPer ... lam (wienerPerDeriv N Λmax (wienerPerTrunc Λmax (Z σ)))
(wienerPerTrunc Λmax (Z σ))` on `Icc 0 1 ×ˢ Icc (-Lmax) Lmax` for any continuous curve
`Z : C(Icc 0 1, WienerPer N ρ (JetC i P.lo P.hi))` with `diffPerFactor ... Λmax Lmax * ‖Z‖ ≤ 1 / 2`.
By compactness this gives uniform continuity in `lam` uniformly over `σ ∈ Icc 0 1`! -/
theorem potOpPer_joint_continuousOn {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip)
    {ρ d Λmax Lmax R : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump)
    (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hLmax : 0 ≤ Lmax)
    (Z : C(Icc (0 : ℝ) 1, WienerPer N ρ (JetC i P.lo P.hi)))
    (hZ_bd : ∀ σ : Icc (0 : ℝ) 1, ‖Z σ‖ ≤ R)
    (hR_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax Lmax * R ≤ 1 / 2) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        let z := wienerPerTrunc Λmax (Z (clamp01 p.1))
        potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax p.2
          (wienerPerDeriv N Λmax z) z)
      (Icc 0 1 ×ˢ Icc (-Lmax) Lmax) := by
  have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_bdd_Icc i hhi P.p (profile_p_contDiff hP)
  have hR_nn : 0 ≤ R := (norm_nonneg (Z ⟨0, le_rfl, zero_le_one⟩)).trans (hZ_bd _)
  set Mmax := diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax Lmax
  have hMmax : 0 ≤ Mmax := (diffPerFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax Lmax).le
  have hM_le : ∀ lam ∈ Icc (-Lmax) Lmax, diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam ≤ Mmax := fun lam hlam => by
    dsimp only [Mmax]; unfold diffPerFactor
    have habs : |lam| ≤ Lmax := abs_le.2 hlam
    rw [abs_of_nonneg hLmax]
    have hC := (jetDiffConst_pos i hP.lo_pos hP.lo_lt_hi).le
    gcongr
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)
  have hlog : 0 ≤ log d := Real.log_nonneg hd1
  have hCpot : 0 ≤ Cpot := by positivity
  set Lz : ℝ := Cpot * (16 * Mmax + 192 * Mmax ^ 2 * R) * Λmax
  have hLz_nn : 0 ≤ Lz := by positivity
  have hZ_cont : Continuous (fun σ : ℝ => Z (clamp01 σ)) :=
    Z.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  intro ⟨σ₀, lam₀⟩ ⟨hσ₀, hlam₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set z₀ := wienerPerTrunc Λmax (Z (clamp01 σ₀))
  set zx₀ := wienerPerDeriv N Λmax z₀
  have hz₀_pot : Mmax * ‖z₀‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ((wienerPerTrunc_norm_le Λmax _).trans (hZ_bd _)) hMmax).trans hR_pot
  have hcont_lam := potOpPer_continuousOn_lam hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
    hd1 hLmax zx₀ z₀ hz₀_pot lam₀ hlam₀
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 hcont_lam (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hZ_cont.continuousAt (ε / (2 * (Lz + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨σ, lam⟩ ⟨hσ, hlam⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  set z := wienerPerTrunc Λmax (Z (clamp01 σ))
  set zx := wienerPerDeriv N Λmax z
  have hz_le : ‖z‖ ≤ R := (wienerPerTrunc_norm_le Λmax _).trans (hZ_bd _)
  have hz₀_le : ‖z₀‖ ≤ R := (wienerPerTrunc_norm_le Λmax _).trans (hZ_bd _)
  have hMl : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam ≤ Mmax := hM_le lam hlam
  have hMl_nn : 0 ≤ diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam :=
    (diffPerFactor_pos i hP.lo_pos hP.lo_lt_hi Λmax lam).le
  have hR_pot_l : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * R ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hMl hR_nn).trans hR_pot
  have hz_pot_l : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖z‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hz_le hMl_nn).trans hR_pot_l
  have hdiff_z : ‖z - z₀‖ ≤ ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by
    dsimp only [z, z₀]; rw [← wienerPerTrunc_sub]; exact wienerPerTrunc_norm_le Λmax _
  have hdiff_zx : ‖zx - zx₀‖ ≤ Λmax * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by
    dsimp only [zx, zx₀]; rw [← wienerPerDeriv_sub]
    exact (wienerPerDeriv_norm_le hΛmax _).trans (mul_le_mul_of_nonneg_left hdiff_z hΛmax)
  have hzx₀_le : ‖zx₀‖ ≤ Λmax * R :=
    (wienerPerDeriv_norm_le hΛmax z₀).trans (mul_le_mul_of_nonneg_left hz₀_le hΛmax)
  -- Triangle inequality: `(z, lam) → (z₀, lam) → (z₀, lam₀)`
  set Pzz := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam zx z
  set P0z := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam zx₀ z
  set P00 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam zx₀ z₀
  set Q00 := potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam₀ zx₀ z₀
  have hp1 : ‖Pzz - P0z‖ ≤ 16 * Cpot * Mmax * Λmax * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by
    have hsubF : Pzz - P0z = potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam (zx - zx₀) z :=
      potOpPer_sub_F hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) hd1 Λmax lam zx zx₀ z hz_pot_l
    rw [hsubF]
    have hbd := (potOpPer_summable_and_norm_le hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hCp_nn hCp hd1 Λmax lam (zx - zx₀) z hz_pot_l).2
    have hstep : 16 * Cpot * diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖zx - zx₀‖ ≤
        16 * Cpot * Mmax * (Λmax * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖) := by gcongr
    exact hbd.trans (hstep.trans_eq (by ring))
  have hp2 : ‖P0z - P00‖ ≤ 192 * Cpot * Mmax ^ 2 * (Λmax * R) * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by
    have hbd := potOpPer_lip_Z hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP)
      hCp_nn hCp hd1 Λmax lam zx₀ z z₀ hz_le hz₀_le hR_pot_l
    have hstep : 192 * Cpot * (diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam) ^ 2 * ‖zx₀‖ * ‖z - z₀‖ ≤
        192 * Cpot * Mmax ^ 2 * (Λmax * R) * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by gcongr
    exact hbd.trans hstep
  have hpart1 : ‖Pzz - P00‖ < ε / 2 := by
    have htri : Pzz - P00 = (Pzz - P0z) + (P0z - P00) := by abel
    have hnorm_lt : ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ < ε / (2 * (Lz + 1)) := by
      simpa [dist_eq_norm] using h2 (hdist.1.trans_le (min_le_right _ _))
    calc ‖Pzz - P00‖ ≤ ‖Pzz - P0z‖ + ‖P0z - P00‖ := by rw [htri]; exact norm_add_le _ _
      _ ≤ Lz * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := by dsimp only [Lz]; linarith only [hp1, hp2]
      _ ≤ (Lz + 1) * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Lz + 1) * (ε / (2 * (Lz + 1))) := mul_lt_mul_of_pos_left hnorm_lt (by positivity)
      _ = ε / 2 := by field_simp
  have hpart2 : ‖P00 - Q00‖ < ε / 2 := by
    simpa [dist_eq_norm] using h1 hlam (hdist.2.trans_le (min_le_left _ _))
  calc dist Pzz Q00 = ‖Pzz - Q00‖ := dist_eq_norm _ _
    _ = ‖(Pzz - P00) + (P00 - Q00)‖ := by congr 1; abel
    _ ≤ ‖Pzz - P00‖ + ‖P00 - Q00‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

/-- Exact physical-space evaluation of `lateRHS` at `q` (`q.2 ∈ P.E`) for real band-limited `u`:
equals `graphF ϱ (some d) P lam Bhat Φ (evalPerGraph u) q` when `Φ = nuInv • perField2D (f1, f2)`! -/
theorem lateRHS_eval {i N : ℕ} (hi1 : 1 ≤ i) {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    {d Λmax Λ₂ lam : ℝ} (hd1 : 1 ≤ d) (hΛmax : 0 ≤ Λmax) (hΛ₂ : 0 ≤ Λ₂) (hlam : 0 < lam)
    (Bhat nuInv : ℝ)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContinuousOn f1 (sqrSet (2 * Rb)))
    (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    {u : WienerPer N ρ (JetC i P.lo P.hi)}
    (hu_real : IsRealPer u) (hu_supp : HasFreqSupportPer N Λmax u)
    (hu_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λmax lam * ‖u‖ ≤ 1 / 2)
    (hKd_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let velK := Kd ϱ d (physScalar P lam (evalPerGraph u)) (q.1 / lam, q.2 + evalPerGraph u q)
      let Zx := fun p : ℝ × ℝ => deriv (fun x => evalPerGraph u (x, p.2)) p.1
      velK.2 - lam * velK.1 * Zx q =
        lam * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
          (ϱ.toFun (r / d) / (2 * π *
            √(r ^ 2 + (q.2 - y' + (evalPerGraph u q - evalPerGraph u (q.1 - lam * r, y'))) ^ 2))) *
            P.p y' * (Zx (q.1 - lam * r, y') - Zx q))
    (Φ : ℝ × ℝ → ℝ × ℝ)
    (hΦ : ∀ p : ℝ × ℝ, Φ p =
      (nuInv * perField2D ϱ hRb hΛ₀ hf1 lam hN Λ₂ p,
       nuInv * perField2D ϱ hRb hΛ₀ hf2 lam hN Λ₂ p))
    (q : ℝ × ℝ) (hq : q.2 ∈ P.E) :
    evalPerGraph (lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u) q =
      graphF ϱ (some d) P lam Bhat Φ (evalPerGraph u) q := by
  have hu_tr : wienerPerTrunc Λmax u = u := wienerPerTrunc_eq_self_of_hasFreqSupport hu_supp
  unfold lateRHS
  rw [hu_tr]
  set ux := wienerPerDeriv N Λmax u
  have hux_real : IsRealPer ux := wienerPerDeriv_isReal hu_real
  have hF1_real : IsRealPer (fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ u) :=
    fieldCompPer_isReal hρ ϱ hRb hΛ₀ hf1 hlam hN hΛ₂ hu_real
  have hZx_eq : evalPerGraph ux q = deriv (fun x => evalPerGraph u (x, q.2)) q.1 :=
    (evalPerGraph_deriv_x hρ hΛmax u hu_supp hq).symm
  rw [evalPerGraph_sub hρ, evalPerGraph_add hρ, evalPerGraph_add hρ,
    evalPerGraph_smul hρ, evalPerGraph_smul hρ, evalPerGraph_smul hρ, evalPerGraph_smul hρ,
    evalPerGraph_add hρ]
  have hpiece1 : evalPerGraph (mulJetConstPer JetC.coordY ux) q =
      q.2 * deriv (fun x => evalPerGraph u (x, q.2)) q.1 := by
    unfold evalPerGraph
    rw [jetCurveEval_of_mem _ hq, mulJetConstPer_eval_zero hρ JetC.coordY ux q.1 ⟨q.2, hq⟩]
    have hcy : (JetC.coordY : JetC i P.lo P.hi).val 0 ⟨q.2, hq⟩ = (q.2 : ℂ) := by simp [JetC.coordY]
    rw [hcy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← jetCurveEval_of_mem (wienerPerEval ux) hq]; exact congrArg (q.2 * ·) hZx_eq
  have hpiece2 : evalPerGraph (wienerPerConv hρ u ux) q =
      evalPerGraph u q * deriv (fun x => evalPerGraph u (x, q.2)) q.1 := by
    unfold evalPerGraph
    rw [jetCurveEval_of_mem _ hq, wienerPerEval_conv hρ u ux q.1, JetC.mulJet_val_zero,
      Complex.mul_re, isRealPer_eval_im_zero hρ hu_real q.1 ⟨q.2, hq⟩,
      isRealPer_eval_im_zero hρ hux_real q.1 ⟨q.2, hq⟩, mul_zero, sub_zero,
      ← jetCurveEval_of_mem (wienerPerEval u) hq, ← jetCurveEval_of_mem (wienerPerEval ux) hq]
    exact congrArg (evalPerGraph u q * ·) hZx_eq
  have hpiece3 : lam * evalPerGraph (potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λmax lam ux u) q =
      (Kd ϱ d (physScalar P lam (evalPerGraph u)) (q.1 / lam, q.2 + evalPerGraph u q)).2 -
        lam * (Kd ϱ d (physScalar P lam (evalPerGraph u)) (q.1 / lam, q.2 + evalPerGraph u q)).1 *
          deriv (fun x => evalPerGraph u (x, q.2)) q.1 :=
    (late_Kd_combo_eq_potOpPer ϱ hP hi1 hρ hΛmax hd1 hu_supp hu_real hu_pot hKd_eq q hq).symm
  have hpiece4 : evalPerGraph (fieldCompPer hρ ϱ hRb hΛ₀ hf2 lam hN Λ₂ u) q =
      perField2D ϱ hRb hΛ₀ hf2 lam hN Λ₂ (q.1, q.2 + evalPerGraph u q) := by
    unfold evalPerGraph
    rw [jetCurveEval_of_mem _ hq, jetCurveEval_of_mem _ hq]
    exact fieldCompPer_eval_zero hρ ϱ hRb hΛ₀ hf2 hlam hN hΛ₂ hu_real q.1 ⟨q.2, hq⟩
  have hpiece5 : evalPerGraph (wienerPerConv hρ (fieldCompPer hρ ϱ hRb hΛ₀ hf1 lam hN Λ₂ u) ux) q =
      perField2D ϱ hRb hΛ₀ hf1 lam hN Λ₂ (q.1, q.2 + evalPerGraph u q) *
        deriv (fun x => evalPerGraph u (x, q.2)) q.1 := by
    unfold evalPerGraph
    rw [jetCurveEval_of_mem _ hq, wienerPerEval_conv hρ _ ux q.1, JetC.mulJet_val_zero,
      Complex.mul_re, isRealPer_eval_im_zero hρ hF1_real q.1 ⟨q.2, hq⟩,
      isRealPer_eval_im_zero hρ hux_real q.1 ⟨q.2, hq⟩, mul_zero, sub_zero,
      fieldCompPer_eval_zero hρ ϱ hRb hΛ₀ hf1 hlam hN hΛ₂ hu_real q.1 ⟨q.2, hq⟩,
      ← jetCurveEval_of_mem (wienerPerEval u) hq, ← jetCurveEval_of_mem (wienerPerEval ux) hq]
    exact congrArg (perField2D ϱ hRb hΛ₀ hf1 lam hN Λ₂ (q.1, q.2 + evalPerGraph u q) * ·) hZx_eq
  rw [hpiece1, hpiece2, hpiece3, hpiece4, hpiece5]
  unfold graphF graphRHS graphC graphA selfVel
  simp only [hΦ]
  ring

end SQG.Slow
