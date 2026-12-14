/-
Copyright (c) 2026. All rights reserved.

# Section 13.2 Global Mollified Solver & Unmollified Limit (`GlobalSolve.lean`)

Assembles the local backward nonlinear Picard solver (`picard_step_solve`, `Picard.lean`) with the
exact weighted energy inequality (`mollified_backscalar_energy_ineq`, `WeightedEnergy.lean`) and
subinterval Riccati bootstrap (`backward_riccati_bootstrap_on`) into:
1. `mollified_global_solve`: global backward solution `u_ε` on `[0, t0]` for any `ε > 0`, obtained
   by backward time-marching in uniform steps `≤ δ_glob(ε)` with derivative ladder
   `N_j = (m + 2) + 4 * (K - j)`, gluing via `hasDerivWithinAt_glue_Icc`, and closing the
   uniform-in-`ε` Riccati bootstrap `scalarEnergy lv F t0 m t (u_ε t) ≤ R`.
2. `backscalar_abstract_solve`: passes `ε_n = 2^{-(n+1)} → 0` via the uniform-in-`ε` `L²` Gronwall
   Cauchy estimate (`O(ε_n + ε_l)`), `cauchy_L2_Hk_limit` (`N = m ≥ 6`), integral-form DCT +
   clamped FTC for the unmollified PDE, and `contDiffOn_one_of_partials` for `ContDiffOn ℝ 1`.

Zero `sorry`, strictly standard Lean axioms, no `Slow`/`GraphCm` imports (#66).
-/
import Sqg.Strip.BackScalar.Picard

open scoped ContDiff
open Real Set MeasureTheory Filter Topology

namespace SQG.BackScalar

/-! ### Part 1: Elementary `HkPlaneLe` & Approximation Helpers -/

private lemma integrable_fin_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun z => ∑ i ∈ s, f i z) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fin_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ z, (∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_fin_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma L2_add_sqrt_le {f g : ℝ × ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hg_m : AEStronglyMeasurable g volume)
    (hf : Integrable (fun z => (f z) ^ 2) volume) (hg : Integrable (fun z => (g z) ^ 2) volume) :
    Integrable (fun z => (f z + g z) ^ 2) volume ∧
    √(∫ z, (f z + g z) ^ 2) ≤ √(∫ z, (f z) ^ 2) + √(∫ z, (g z) ^ 2) := by
  have hdom : Integrable (fun z => 2 * (f z) ^ 2 + 2 * (g z) ^ 2) volume :=
    (hf.const_mul 2).add (hg.const_mul 2)
  have hint : Integrable (fun z => (f z + g z) ^ 2) volume :=
    hdom.mono' ((hf_m.add hg_m).pow 2) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (f z - g z)])
  have hmul : Integrable (fun z => f z * g z) volume :=
    ((hf.add hg).const_mul (1 / 2)).mono' (hf_m.mul hg_m) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|f z| - |g z|), abs_mul (f z) (g z), sq_abs (f z), sq_abs (g z)])
  have hcs := abs_integral_mul_le_L2 hf_m hg_m hf hg
  have hexp : ∫ z, (f z + g z) ^ 2 = (∫ z, (f z) ^ 2) + 2 * (∫ z, f z * g z) + ∫ z, (g z) ^ 2 := by
    have hfun : (fun z => (f z + g z) ^ 2) = fun z => ((f z) ^ 2 + 2 * (f z * g z)) + (g z) ^ 2 :=
      funext fun z => by ring
    have h1 := integral_add (hf.add (hmul.const_mul 2)) hg
    have h2 := integral_add hf (hmul.const_mul 2)
    dsimp only [Pi.add_apply] at h1 h2
    rw [hfun, h1, h2, integral_const_mul]
  refine ⟨hint, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  rw [hexp, add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  linarith [le_abs_self (∫ z, f z * g z)]

private lemma HkPlaneLe_mono_order {k n : ℕ} {M : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : HkPlaneLe n f M) (hkn : k ≤ n) : HkPlaneLe k f M :=
  ⟨hf.1.of_le (by exact_mod_cast hkn), fun i hi => hf.2 i (hi.trans hkn)⟩

private lemma HkPlaneLe_mono_bound {k : ℕ} {M₁ M₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : HkPlaneLe k f M₁) (hM1 : 0 ≤ M₁) (hM12 : M₁ ≤ M₂) : HkPlaneLe k f M₂ :=
  ⟨hf.1, fun i hi => ⟨(hf.2 i hi).1, (hf.2 i hi).2.trans (pow_le_pow_left₀ hM1 hM12 2)⟩⟩

private lemma HkPlaneLe_add {k : ℕ} {M₁ M₂ : ℝ} {f g : ℝ × ℝ → ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hf : HkPlaneLe k f M₁) (hg : HkPlaneLe k g M₂) :
    HkPlaneLe k (fun z => f z + g z) (2 * (M₁ + M₂)) := by
  have hsm : ContDiff ℝ k (fun z => f z + g z) := hf.1.add hg.1
  refine ⟨hsm, fun i hi => ?_⟩
  have hfi := hf.2 i hi
  have hgi := hg.2 i hi
  have hpt : ∀ z, ‖iteratedFDeriv ℝ i (fun w => f w + g w) z‖ ^ 2 ≤
      2 * ‖iteratedFDeriv ℝ i f z‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ i g z‖ ^ 2 := fun z => by
    have hadd : iteratedFDeriv ℝ i (fun w => f w + g w) z =
        iteratedFDeriv ℝ i f z + iteratedFDeriv ℝ i g z :=
      iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by exact_mod_cast hi))
        (hg.1.contDiffAt.of_le (by exact_mod_cast hi))
    rw [hadd]
    have hn := norm_add_le (iteratedFDeriv ℝ i f z) (iteratedFDeriv ℝ i g z)
    nlinarith [sq_nonneg (‖iteratedFDeriv ℝ i f z‖ - ‖iteratedFDeriv ℝ i g z‖),
      norm_nonneg (iteratedFDeriv ℝ i f z + iteratedFDeriv ℝ i g z)]
  have hdom := (hfi.1.const_mul 2).add (hgi.1.const_mul 2)
  have hint : Integrable (fun z => ‖iteratedFDeriv ℝ i (fun w => f w + g w) z‖ ^ 2) volume :=
    hdom.mono' (((hsm.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
  have hia := integral_add (hfi.1.const_mul 2) (hgi.1.const_mul 2)
  dsimp only [Pi.add_apply]
  rw [hia, integral_const_mul, integral_const_mul]
  nlinarith [hfi.2, hgi.2, mul_nonneg hM1 hM2]

private lemma HkPlaneLe_sub {k : ℕ} {M₁ M₂ : ℝ} {f g : ℝ × ℝ → ℝ}
    (hM1 : 0 ≤ M₁) (hM2 : 0 ≤ M₂) (hf : HkPlaneLe k f M₁) (hg : HkPlaneLe k g M₂) :
    HkPlaneLe k (fun z => f z - g z) (2 * (M₁ + M₂)) := by
  have hg_neg : HkPlaneLe k (fun z => -g z) M₂ := by
    refine ⟨hg.1.neg, fun i hi => ?_⟩
    have heq : (fun z => ‖iteratedFDeriv ℝ i (fun w => -g w) z‖ ^ 2) =
        fun z => ‖iteratedFDeriv ℝ i g z‖ ^ 2 := funext fun z => by
      change ‖iteratedFDeriv ℝ i (-g) z‖ ^ 2 = _
      rw [iteratedFDeriv_neg_apply, norm_neg]
    rw [heq]; exact hg.2 i hi
  simpa only [sub_eq_add_neg] using HkPlaneLe_add hM1 hM2 hf hg_neg

/-- `H^r` approximation rate for `mollifyAux ϱ ε f - f` using `H^{r+1}` norm of `f`! -/
private lemma mollifyAux_Hk_sub_self_le (ϱ : GevreyBump) {ε B M : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (r : ℕ) {f : ℝ × ℝ → ℝ}
    (hf_bd : ∀ i ≤ r + 1, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (hf_H : HkPlaneLe (r + 1) f M) :
    HkPlaneLe r (fun z => SQG.FinishAux.mollifyAux ϱ ε f z - f z)
      (2 * (2 : ℝ) ^ r * ((r : ℝ) + 1) * ε * M) := by
  have hf_bd0 : ∀ z, |f z| ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf_bd 0 (Nat.zero_le _) z
  obtain ⟨_, _, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  have hJ_sm : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε f) := (hsm_bd hε hB hf_H.1.continuous hf_bd0).1
  have hdiff_sm : ContDiff ℝ r (fun z => SQG.FinishAux.mollifyAux ϱ ε f z - f z) :=
    (hJ_sm.of_le (by simp)).sub (hf_H.1.of_le (by exact_mod_cast Nat.le_succ r))
  have hD_le : ∀ a b, a + b ≤ r →
      Integrable (fun z => (Dxy a b (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z) ^ 2) volume ∧
      ∫ z, (Dxy a b (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z) ^ 2 ≤ (2 * ε * M) ^ 2 := by
    intro a b hab
    have hcomm := Dxy_mollifyAux_commute ϱ hε hB a b (hf_H.1.of_le (by exact_mod_cast (by omega : a + b ≤ r + 1)))
      (fun i hi z => hf_bd i (by omega) z)
    have hD_sub : Dxy a b (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) =
        fun z => SQG.FinishAux.mollifyAux ϱ ε (Dxy a b f) z - Dxy a b f z := by
      have hsub_eq : (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) =
          fun w => SQG.FinishAux.mollifyAux ϱ ε f w + (-1 : ℝ) * f w := funext fun w => by ring
      rw [hsub_eq, Dxy_add a b (hJ_sm.of_le (by simp))
        (contDiff_const.mul (hf_H.1.of_le (by exact_mod_cast (by omega : a + b ≤ r + 1)))),
        Dxy_const_mul a b (-1) (hf_H.1.of_le (by exact_mod_cast (by omega : a + b ≤ r + 1))), hcomm]
      funext z; ring
    rw [hD_sub]
    have hDf_sm : ContDiff ℝ 1 (Dxy a b f) :=
      contDiff_Dxy a b 1 (hf_H.1.of_le (by exact_mod_cast (by omega : 1 + a + b ≤ r + 1)))
    have hDf_bd : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i (Dxy a b f) z‖ ≤ B := fun i hi z =>
      (norm_iteratedFDeriv_Dxy_le a b i (hf_H.1.of_le (by exact_mod_cast (by omega : i + a + b ≤ r + 1))) z).trans
        (hf_bd (i + a + b) (by omega) z)
    have hDf'_pt : ∀ z, ‖fderiv ℝ (Dxy a b f) z‖ ^ 2 ≤ ‖iteratedFDeriv ℝ (1 + a + b) f z‖ ^ 2 := fun z => by
      rw [← norm_iteratedFDeriv_one]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_iteratedFDeriv_Dxy_le a b 1 (hf_H.1.of_le (by exact_mod_cast (by omega : 1 + a + b ≤ r + 1))) z) 2
    have hDf'_int : Integrable (fun z => ‖fderiv ℝ (Dxy a b f) z‖ ^ 2) volume :=
      (hf_H.2 (1 + a + b) (by omega)).1.mono'
        (((hDf_sm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hDf'_pt z)
    have hDf'_L2 : ∫ z, ‖fderiv ℝ (Dxy a b f) z‖ ^ 2 ≤ M ^ 2 :=
      (integral_mono hDf'_int (hf_H.2 (1 + a + b) (by omega)).1 hDf'_pt).trans (hf_H.2 (1 + a + b) (by omega)).2
    obtain ⟨hint, hle⟩ := mollifyAux_sub_self_L2_le ϱ hε hB hDf_sm hDf_bd hDf'_int
    refine ⟨hint, hle.trans ?_⟩
    calc (2 * ε) ^ 2 * ∫ z, ‖fderiv ℝ (Dxy a b f) z‖ ^ 2
        ≤ (2 * ε) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hDf'_L2 (sq_nonneg _)
      _ = (2 * ε * M) ^ 2 := by ring
  refine ⟨hdiff_sm, fun j hj => ?_⟩
  have hsum_int : Integrable (fun z => ∑ a ∈ Finset.range (j + 1),
      (Dxy a (j - a) (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z) ^ 2) volume :=
    integrable_fin_sum _ fun a ha => (hD_le a (j - a) (by have := Finset.mem_range.mp ha; omega)).1
  have hsm_j : ContDiff ℝ j (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) :=
    hdiff_sm.of_le (by exact_mod_cast hj)
  have hint_j : Integrable (fun z => ‖iteratedFDeriv ℝ j (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z‖ ^ 2) volume :=
    (hsum_int.const_mul ((4 : ℝ) ^ j)).mono'
      (((hsm_j.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_j z)
  refine ⟨hint_j, ?_⟩
  have h4j : (4 : ℝ) ^ j ≤ ((2 : ℝ) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hj
  have hj1 : (j : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
    have : (j : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
    nlinarith
  calc ∫ z, ‖iteratedFDeriv ℝ j (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ j * ∑ a ∈ Finset.range (j + 1),
          (Dxy a (j - a) (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z) ^ 2 :=
        integral_mono hint_j (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_j)
    _ = (4 : ℝ) ^ j * ∑ a ∈ Finset.range (j + 1),
          ∫ z, (Dxy a (j - a) (fun w => SQG.FinishAux.mollifyAux ϱ ε f w - f w) z) ^ 2 := by
        rw [integral_const_mul]
        congr 1
        exact integral_fin_sum _ fun a ha =>
          (hD_le a (j - a) (by have := Finset.mem_range.mp ha; omega)).1
    _ ≤ (4 : ℝ) ^ j * ∑ _a ∈ Finset.range (j + 1), (2 * ε * M) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
          (hD_le a (j - a) (by have := Finset.mem_range.mp ha; omega)).2) (by positivity)
    _ = ((4 : ℝ) ^ j * ((j : ℝ) + 1)) * (2 * ε * M) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((2 : ℝ) ^ r) ^ 2 * ((r : ℝ) + 1) ^ 2) * (2 * ε * M) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4j hj1 (by positivity) (by positivity)) (sq_nonneg _)
    _ = (2 * (2 : ℝ) ^ r * ((r : ℝ) + 1) * ε * M) ^ 2 := by ring

/-- Uniform `C¹` bound on `Kd ϱ d w` from `H³` norm of `w` (independent of `d ≥ 2` and mollification)! -/
private lemma Kd_C1_of_H3 (ϱ : GevreyBump) {C_K d B M : ℝ} (hCK : 0 < C_K)
    (hKd_Linf : ∀ {d B A : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ A → ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ 3 v →
      (∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i v z‖ ≤ B) → HkPlaneLe 2 v A → ∀ z, ‖Kd ϱ d v z‖ ≤ C_K * A)
    (hd : 2 ≤ d) (hB : 0 ≤ B) (hM : 0 ≤ M) {w : ℝ × ℝ → ℝ}
    (hw_sm : ContDiff ℝ 4 w) (hw_bd : ∀ i ≤ 4, ∀ z, ‖iteratedFDeriv ℝ i w z‖ ≤ B)
    (hw_H3 : HkPlaneLe 3 w M) :
    (∀ z, ‖Kd ϱ d w z‖ ≤ C_K * M) ∧ (∀ z, ‖fderiv ℝ (Kd ϱ d w) z‖ ≤ 2 * C_K * M) := by
  have hd0 : 0 < d := by linarith
  have h0 : ∀ z, ‖Kd ϱ d w z‖ ≤ C_K * M :=
    hKd_Linf hd hB hM (hw_sm.of_le (by norm_num)) (fun i hi z => hw_bd i (by omega) z)
      (HkPlaneLe_mono_order hw_H3 (by omega))
  have hD_H2 : ∀ a b, a + b = 1 → HkPlaneLe 2 (Dxy a b w) M := fun a b hab => by
    have hsm : ContDiff ℝ 2 (Dxy a b w) := contDiff_Dxy a b 2 (hw_sm.of_le (by exact_mod_cast (by omega : 2 + a + b ≤ 4)))
    refine ⟨hsm, fun i hi => ?_⟩
    have hpt : ∀ z, ‖iteratedFDeriv ℝ i (Dxy a b w) z‖ ^ 2 ≤ ‖iteratedFDeriv ℝ (i + a + b) w z‖ ^ 2 := fun z =>
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_iteratedFDeriv_Dxy_le a b i (hw_sm.of_le (by exact_mod_cast (by omega : i + a + b ≤ 4))) z) 2
    have hint : Integrable (fun z => ‖iteratedFDeriv ℝ i (Dxy a b w) z‖ ^ 2) volume :=
      (hw_H3.2 (i + a + b) (by omega)).1.mono'
        (((hsm.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    exact ⟨hint, (integral_mono hint (hw_H3.2 (i + a + b) (by omega)).1 hpt).trans (hw_H3.2 (i + a + b) (by omega)).2⟩
  have hpx_bd : ∀ z, ‖Kd ϱ d (Dxy 1 0 w) z‖ ≤ C_K * M :=
    hKd_Linf hd hB hM (contDiff_Dxy 1 0 3 hw_sm)
      (fun i hi z => (norm_iteratedFDeriv_Dxy_le 1 0 i (hw_sm.of_le (by exact_mod_cast (by omega : i + 1 + 0 ≤ 4))) z).trans
        (hw_bd (i + 1 + 0) (by omega) z))
      (hD_H2 1 0 rfl)
  have hpy_bd : ∀ z, ‖Kd ϱ d (Dxy 0 1 w) z‖ ≤ C_K * M :=
    hKd_Linf hd hB hM (contDiff_Dxy 0 1 3 hw_sm)
      (fun i hi z => (norm_iteratedFDeriv_Dxy_le 0 1 i (hw_sm.of_le (by exact_mod_cast (by omega : i + 0 + 1 ≤ 4))) z).trans
        (hw_bd (i + 0 + 1) (by omega) z))
      (hD_H2 0 1 rfl)
  obtain ⟨_, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ 1
  have hKd_sm : ContDiff ℝ 1 (Kd ϱ d w) :=
    (hKd_core d B w hd (hw_sm.of_le (by norm_num)) (fun i hi z => hw_bd i (by omega) z)).1
  have hcx := Dxy_Kd_commute ϱ hd0 hB 1 0 (hw_sm.of_le (by norm_num)) (fun i hi z => hw_bd i (by omega) z)
  have hcy := Dxy_Kd_commute ϱ hd0 hB 0 1 (hw_sm.of_le (by norm_num)) (fun i hi z => hw_bd i (by omega) z)
  refine ⟨h0, fun z => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  have h10 : fderiv ℝ (Kd ϱ d w) z (1, 0) = Kd ϱ d (Dxy 1 0 w) z := by
    have hdiff := hKd_sm.differentiable one_ne_zero z
    have hfst := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    have h1 := congrFun hcx.1 z
    have h2 := congrFun hcx.2 z
    simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq, partialX] at h1 h2
    ext
    · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (fderiv ℝ (Kd ϱ d w) z (1, 0)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hfst]; exact h1
    · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (fderiv ℝ (Kd ϱ d w) z (1, 0)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hsnd]; exact h2
  have h01 : fderiv ℝ (Kd ϱ d w) z (0, 1) = Kd ϱ d (Dxy 0 1 w) z := by
    have hdiff := hKd_sm.differentiable one_ne_zero z
    have hfst := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
    have h1 := congrFun hcy.1 z
    have h2 := congrFun hcy.2 z
    simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq, partialY] at h1 h2
    ext
    · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (fderiv ℝ (Kd ϱ d w) z (0, 1)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hfst]; exact h1
    · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (fderiv ℝ (Kd ϱ d w) z (0, 1)) = _
      rw [← ContinuousLinearMap.comp_apply, ← hsnd]; exact h2
  rw [h10, h01]
  have hv1 : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le v
  calc ‖v.1 • Kd ϱ d (Dxy 1 0 w) z + v.2 • Kd ϱ d (Dxy 0 1 w) z‖
      ≤ ‖v.1 • Kd ϱ d (Dxy 1 0 w) z‖ + ‖v.2 • Kd ϱ d (Dxy 0 1 w) z‖ := norm_add_le _ _
    _ = |v.1| * ‖Kd ϱ d (Dxy 1 0 w) z‖ + |v.2| * ‖Kd ϱ d (Dxy 0 1 w) z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (C_K * M) + ‖v‖ * (C_K * M) := add_le_add
        (mul_le_mul hv1 (hpx_bd z) (norm_nonneg _) (norm_nonneg v))
        (mul_le_mul hv2 (hpy_bd z) (norm_nonneg _) (norm_nonneg v))
    _ = 2 * C_K * M * ‖v‖ := by ring

/-! ### Part 2: Global Mollified Backward Solver (`mollified_global_solve`) -/

/-- Gluing step for `mollified_global_solve`: combines a new backward Picard piece `u_new` on
`Icc t₁ t_mid` with an existing solution `u_cur` on `Icc t_mid t0` (`u_new t_mid = u_cur t_mid`),
establishing smoothness, joint continuity, `H^{N_next}` bounds, exact mollified PDE on `Icc t₁ t0`,
and the Riccati energy bound `scalarEnergy ≤ R` on `Icc t₁ t0`! -/
private lemma mollified_glue_and_bootstrap (ϱ : GevreyBump) {m N_next : ℕ} (_hm4 : 4 ≤ m) (hNm : m + 2 ≤ N_next)
    {C_a C_β C_ε : ℝ} (hCa : 0 < C_a) (hCβ : 0 < C_β) (hCε : 0 < C_ε)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (_hold : OldHyp K τ_p lv M F b0) (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (_hl0 : 0 ≤ lv.l)
    (_hL2_Q610 : lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ))
    {t0 t₁ t_mid d ε M_bS M_Vbg M_nu M_We M_Fsrc δT R B_new M_new B_cur M_cur : ℝ}
    (_ht0_pos : 0 < t0) (_ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht1_lt : t₁ < t_mid) (ht_le : t_mid ≤ t0)
    (_hd : 2 ≤ d) (_hε : 0 < ε) (hMbS : 0 ≤ M_bS) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu)
    (hMWe : 0 ≤ M_We) (hMFsrc : 0 ≤ M_Fsrc) (hR : 0 < R)
    (hBnew : 0 ≤ B_new) (hMnew : 0 ≤ M_new) (_hBcur : 0 ≤ B_cur) (hMcur : 0 ≤ M_cur)
    (_hbS_bd : ∀ s ∈ Icc 0 t0, |Frame.bStar M F s| ≤ M_bS)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src u_new u_cur : ℝ → ℝ × ℝ → ℝ}
    (_hν_c : ContinuousOn ν (Icc 0 t0)) (_hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (_hVbg_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (V_bg s))
    (_hVbg_jc : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V_bg a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (_hVbg_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (_hWe_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 2 : ℕ) (W_e s))
    (_hWe_jc : ∀ r ≤ m + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (_hWe_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (_hF_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (F_src s))
    (_hF_jc : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (F_src a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (_hF_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc)
    (_hF_Hm : ∀ s ∈ Icc 0 t0, HkPlaneLe m (F_src s) M_Fsrc)
    (hE_core : ∀ {t₁' t₂' B_u M_u : ℝ}, 0 ≤ t₁' → t₁' < t₂' → t₂' ≤ t0 → 0 ≤ B_u → 0 ≤ M_u →
      ∀ {u : ℝ → ℝ × ℝ → ℝ},
      (∀ s ∈ Icc t₁' t₂', ContDiff ℝ (m + 2 : ℕ) (u s)) →
      (∀ r ≤ m + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc t₁' t₂' ×ˢ univ)) →
      (∀ s ∈ Icc t₁' t₂', ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u) →
      (∀ s ∈ Icc t₁' t₂', HkPlaneLe (m + 1) (u s) M_u) →
      (∀ s ∈ Icc t₁' t₂', ∀ z : ℝ × ℝ,
        let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
        HasDerivWithinAt (fun σ => u σ z)
          (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
            fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁' t₂') s) →
      let N : ℝ → ℝ := fun s => scalarEnergy lv F t0 m s (u s)
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
      let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
      let ε_m : ℝ := C_ε * lv.L * M_Fsrc
      ContinuousOn N (Icc t₁' t₂') ∧ ∀ t ∈ Icc t₁' t₂', N t ≤ N t₂' + ∫ s in t..t₂', (a_m * N s + β_m * (N s) ^ 2 + ε_m))
    (hboot :
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
      let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
      let ε_m : ℝ := C_ε * lv.L * M_Fsrc
      (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (t0 * a_m) < R)
    (hglue : u_new t_mid = u_cur t_mid)
    (hcur_end_E : scalarEnergy lv F t0 m t0 (u_cur t0) ≤ δT)
    (hnew_sm : ∀ t ∈ Icc t₁ t_mid, ContDiff ℝ N_next (u_new t))
    (hnew_bd : ∀ t ∈ Icc t₁ t_mid, ∀ r ≤ N_next, ∀ z, ‖iteratedFDeriv ℝ r (u_new t) z‖ ≤ B_new)
    (hnew_jc : ∀ r ≤ N_next, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_new a.1) a.2) (Icc t₁ t_mid ×ˢ univ))
    (hnew_H : ∀ t ∈ Icc t₁ t_mid, HkPlaneLe N_next (u_new t) M_new)
    (hnew_pde : ∀ s ∈ Icc t₁ t_mid, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_new s)) q
      HasDerivWithinAt (fun σ => u_new σ z)
        (-(fderiv ℝ (u_new s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t_mid) s)
    (hcur_sm : ∀ t ∈ Icc t_mid t0, ContDiff ℝ N_next (u_cur t))
    (hcur_bd : ∀ t ∈ Icc t_mid t0, ∀ r ≤ N_next, ∀ z, ‖iteratedFDeriv ℝ r (u_cur t) z‖ ≤ B_cur)
    (hcur_jc : ∀ r ≤ N_next, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_cur a.1) a.2) (Icc t_mid t0 ×ˢ univ))
    (hcur_H : ∀ t ∈ Icc t_mid t0, HkPlaneLe N_next (u_cur t) M_cur)
    (hcur_pde : t_mid < t0 → ∀ s ∈ Icc t_mid t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_cur s)) q
      HasDerivWithinAt (fun σ => u_cur σ z)
        (-(fderiv ℝ (u_cur s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t_mid t0) s) :
    let u_next : ℝ → ℝ × ℝ → ℝ := fun t => if t ≤ t_mid then u_new t else u_cur t
    let B_next : ℝ := max B_new B_cur
    let M_next : ℝ := max M_new M_cur
    0 ≤ B_next ∧ 0 ≤ M_next ∧
    u_next t0 = u_cur t0 ∧
    (∀ t ∈ Icc t₁ t0, ContDiff ℝ N_next (u_next t)) ∧
    (∀ t ∈ Icc t₁ t0, ∀ r ≤ N_next, ∀ z, ‖iteratedFDeriv ℝ r (u_next t) z‖ ≤ B_next) ∧
    (∀ r ≤ N_next, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_next a.1) a.2) (Icc t₁ t0 ×ˢ univ)) ∧
    (∀ t ∈ Icc t₁ t0, HkPlaneLe N_next (u_next t) M_next) ∧
    (∀ s ∈ Icc t₁ t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_next s)) q
      HasDerivWithinAt (fun σ => u_next σ z)
        (-(fderiv ℝ (u_next s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t0) s) ∧
    (∀ t ∈ Icc t₁ t0, scalarEnergy lv F t0 m t (u_next t) ≤ R) := by
  intro u_next B_next M_next
  have hBnext_nn : 0 ≤ B_next := le_max_of_le_left hBnew
  have hMnext_nn : 0 ≤ M_next := le_max_of_le_left hMnew
  have hu_t0 : u_next t0 = u_cur t0 := by
    dsimp [u_next]; split_ifs with hle
    · rw [← le_antisymm ht_le hle]; exact hglue
    · rfl
  have hu_sm : ∀ t ∈ Icc t₁ t0, ContDiff ℝ N_next (u_next t) := fun t ht => by
    dsimp [u_next]; split_ifs with hle
    · exact hnew_sm t ⟨ht.1, hle⟩
    · exact hcur_sm t ⟨le_of_not_ge hle, ht.2⟩
  have hu_bd : ∀ t ∈ Icc t₁ t0, ∀ r ≤ N_next, ∀ z, ‖iteratedFDeriv ℝ r (u_next t) z‖ ≤ B_next := fun t ht r hr z => by
    dsimp [u_next, B_next]; split_ifs with hle
    · exact (hnew_bd t ⟨ht.1, hle⟩ r hr z).trans (le_max_left _ _)
    · exact (hcur_bd t ⟨le_of_not_ge hle, ht.2⟩ r hr z).trans (le_max_right _ _)
  have hu_H : ∀ t ∈ Icc t₁ t0, HkPlaneLe N_next (u_next t) M_next := fun t ht => by
    dsimp [u_next, M_next]; split_ifs with hle
    · exact HkPlaneLe_mono_bound (hnew_H t ⟨ht.1, hle⟩) hMnew (le_max_left _ _)
    · exact HkPlaneLe_mono_bound (hcur_H t ⟨le_of_not_ge hle, ht.2⟩) hMcur (le_max_right _ _)
  have hu_jc : ∀ r ≤ N_next, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_next a.1) a.2) (Icc t₁ t0 ×ˢ univ) := by
    intro r hr
    have hL : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_next a.1) a.2) (Icc t₁ t_mid ×ˢ univ) :=
      (hnew_jc r hr).congr fun a ha => by simp [u_next, ha.1.2]
    have hR' : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_next a.1) a.2) (Icc t_mid t0 ×ˢ univ) :=
      (hcur_jc r hr).congr fun a ha => by
        dsimp [u_next]; split_ifs with hle
        · rw [le_antisymm hle ha.1.1, hglue]
        · rfl
    have hunion : (Icc t₁ t_mid ×ˢ (univ : Set (ℝ × ℝ))) ∪ (Icc t_mid t0 ×ˢ univ) = Icc t₁ t0 ×ˢ univ := by
      rw [← Set.union_prod, Icc_union_Icc_eq_Icc ht1_lt.le ht_le]
    rw [← hunion]
    exact hL.union_of_isClosed hR' (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  have hu_pde : ∀ s ∈ Icc t₁ t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_next s)) q
      HasDerivWithinAt (fun σ => u_next σ z)
        (-(fderiv ℝ (u_next s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t0) s := by
    rcases lt_or_eq_of_le ht_le with hlt | rfl
    · intro s hs z
      let f' : ℝ → ℝ := fun τ =>
        -(fderiv ℝ (u_new τ) z (affFieldCLM M F τ z + V_bg τ z +
            ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_new τ)) z)) -
          fderiv ℝ (W_e τ) z (ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_new τ)) z) + F_src τ z
      let g' : ℝ → ℝ := fun τ =>
        -(fderiv ℝ (u_cur τ) z (affFieldCLM M F τ z + V_bg τ z +
            ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_cur τ)) z)) -
          fderiv ℝ (W_e τ) z (ν τ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_cur τ)) z) + F_src τ z
      have hgl_z : u_new t_mid z = u_cur t_mid z := congrFun hglue z
      have hgl'_z : f' t_mid = g' t_mid := by dsimp only [f', g']; rw [hglue]
      have hglued := hasDerivWithinAt_glue_Icc ht1_lt hlt hgl_z hgl'_z
        (fun τ hτ => hnew_pde τ hτ z) (fun τ hτ => hcur_pde hlt τ hτ z) s hs
      have hfun_eq : (fun σ => u_next σ z) = fun σ => if σ ≤ t_mid then u_new σ z else u_cur σ z :=
        funext fun σ => by dsimp only [u_next]; split_ifs <;> rfl
      have hrhs_eq : (if s ≤ t_mid then f' s else g' s) =
          (-(fderiv ℝ (u_next s) z (affFieldCLM M F s z + V_bg s z +
              ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_next s)) z)) -
            fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_next s)) z) + F_src s z) := by
        dsimp only [u_next, f', g']; split_ifs <;> rfl
      dsimp only
      rw [hfun_eq, ← hrhs_eq]
      exact hglued
    · intro s hs z
      have hfun_eq : ∀ σ ∈ Icc t₁ t_mid, u_next σ z = u_new σ z := fun σ hσ => by
        simp [u_next, hσ.2]
      have h1 := (hnew_pde s hs z).congr hfun_eq (hfun_eq s hs)
      simpa only [u_next, hs.2, ite_true] using h1
  -- Apply `hE_core` + `backward_riccati_bootstrap_on` on `Icc t₁ t0`!
  have ht1_lt_t0 : t₁ < t0 := lt_of_lt_of_le ht1_lt ht_le
  obtain ⟨hN_cont, hN_ric⟩ := hE_core ht1_nn ht1_lt_t0 le_rfl hBnext_nn hMnext_nn
    (fun s hs => (hu_sm s hs).of_le (by exact_mod_cast hNm))
    (fun r hr => hu_jc r (by omega))
    (fun s hs r hr z => hu_bd s hs r (by omega) z)
    (fun s hs => HkPlaneLe_mono_order (hu_H s hs) (by omega))
    hu_pde
  let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
  let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
  let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
  let ε_m : ℝ := C_ε * lv.L * M_Fsrc
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have ha_nn : 0 ≤ a_m := by
    have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
    dsimp [a_m]; positivity
  have hβ_nn : 0 ≤ β_m := by
    have hW_pos : 0 < W_inv := by
      have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
      dsimp [W_inv]; positivity
    dsimp [β_m]; positivity
  have hε_nn : 0 ≤ ε_m := by dsimp [ε_m]; positivity
  have hboot' : (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (∫ _u in (0 : ℝ)..t0, a_m) < R := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; exact hboot
  have hE_le_R : ∀ t ∈ Icc t₁ t0, scalarEnergy lv F t0 m t (u_next t) ≤ R :=
    backward_riccati_bootstrap_on ht1_nn ht1_lt_t0.le hβ_nn hε_nn hR hN_cont
      (fun t _ => scalarEnergy_nonneg _ _ _ _ _ _) continuousOn_const (fun _ _ => ha_nn)
      (by rw [hu_t0]; exact hcur_end_E) hN_ric hboot'
  exact ⟨hBnext_nn, hMnext_nn, hu_t0, hu_sm, hu_bd, hu_jc, hu_H, hu_pde, hE_le_R⟩

/-- **Global mollified backward solver (`mollified_global_solve`)**:
for any `ε > 0`, constructs a global `C^{m+2} ∩ H^{m+2}` solution `u_ε` on `[0, t0]` to the
mollified backward nonlinear transport PDE with `u_ε t0 = J_ε uT` and UNIFORM-IN-`ε` weighted energy
bound `∀ t ∈ Icc 0 t0, scalarEnergy lv F t0 m t (u_ε t) ≤ R`! -/
theorem mollified_global_solve (ϱ : GevreyBump) (m : ℕ) (hm6 : 6 ≤ m) :
    ∃ (C_a C_β C_ε : ℝ), 0 < C_a ∧ 0 < C_β ∧ 0 < C_ε ∧
    ∀ {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
      OldHyp K τ_p lv M F b0 →
      1 ≤ lv.Q → 1 ≤ lv.L → 0 ≤ lv.l → lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ) →
      ∀ {t0 d ε M_bS M_Vbg M_nu M_We M_Fsrc M_uT R : ℝ},
      0 < t0 → t0 ≤ lv.T → 2 ≤ d → 0 < ε →
      0 ≤ M_bS → 0 ≤ M_Vbg → 0 ≤ M_nu → 0 ≤ M_We → 0 ≤ M_Fsrc → 0 ≤ M_uT → 0 < R →
      (∀ s ∈ Icc 0 t0, |Frame.bStar M F s| ≤ M_bS) →
      ∀ {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ} {uT : ℝ × ℝ → ℝ},
      ContinuousOn ν (Icc 0 t0) → (∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bg a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (V_bg s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W_e a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (W_e s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ m (F_src s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc) →
      (∀ s ∈ Icc 0 t0, HkPlaneLe m (F_src s) M_Fsrc) →
      HkPlaneLe (m + 2) uT M_uT →
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
      let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
      let ε_m : ℝ := C_ε * lv.L * M_Fsrc
      let δT : ℝ := ((m : ℝ) + 1) * lv.L * M_uT
      (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (t0 * a_m) < R →
      ∃ (u : ℝ → ℝ × ℝ → ℝ) (B_out M_out : ℝ), 0 ≤ B_out ∧ 0 ≤ M_out ∧
        u t0 = SQG.FinishAux.mollifyAux ϱ ε uT ∧
        (∀ t ∈ Icc 0 t0, ContDiff ℝ (m + 2 : ℕ) (u t)) ∧
        (∀ t ∈ Icc 0 t0, ∀ r ≤ m + 2, ∀ z, ‖iteratedFDeriv ℝ r (u t) z‖ ≤ B_out) ∧
        (∀ r ≤ m + 2, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc 0 t0 ×ˢ univ)) ∧
        (∀ t ∈ Icc 0 t0, HkPlaneLe (m + 2) (u t) M_out) ∧
        (∀ t ∈ Icc 0 t0, scalarEnergy lv F t0 m t (u t) ≤ R) ∧
        (∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
          let V_bg_ε := mollifyVec ϱ ε (V_bg s)
          let W_e_ε := SQG.FinishAux.mollifyAux ϱ ε (W_e s)
          let F_src_ε := SQG.FinishAux.mollifyAux ϱ ε (F_src s)
          let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
          HasDerivWithinAt (fun σ => u σ z)
            (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg_ε z + V_nl z)) -
              fderiv ℝ W_e_ε z (V_nl z) + F_src_ε z) (Icc 0 t0) s) := by
  obtain ⟨C_a, C_β, C_ε, hCa, hCβ, hCε, hE_ineq⟩ := mollified_backscalar_energy_ineq ϱ m (by omega)
  obtain ⟨C_sob, hCsob_pos, hSob_Cm⟩ := SQG.FinishAux.sobolev2D_Cm_le ϱ
  refine ⟨C_a, C_β, C_ε, hCa, hCβ, hCε, ?_⟩
  intro K τ_p lv M F b0 hold hQ1 hL1 hl0 hL2_Q610
    t0 d ε M_bS M_Vbg M_nu M_We M_Fsrc M_uT R
    ht0_pos ht0_le hd hε hMbS hMVbg hMnu hMWe hMFsrc hMuT hR hbS_bd
    ν V_bg W_e F_src uT hν_c hν_bd hVbg_c hVbg_sm hVbg_bd
    hWe_c hWe_sm hWe_bd hF_c hF_sm hF_bd hF_Hm huT_H W_inv a_m β_m ε_m δT hboot
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hW_inv_pos : 0 < W_inv := by
    have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
    dsimp [W_inv]; positivity
  -- Mollified data `(V_bg_ε, W_e_ε, F_src_ε, uT_ε)` with ZERO constant inflation up to order `m + 1`/`m`!
  let V_bg_ε : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => mollifyVec ϱ ε (V_bg s)
  let W_e_ε : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε (W_e s)
  let F_src_ε : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε (F_src s)
  let uT_ε : ℝ × ℝ → ℝ := SQG.FinishAux.mollifyAux ϱ ε uT
  obtain ⟨hVε_sm, hVε_m1, hVε_N, _⟩ := mollifyVec_package ϱ hε hMVbg hVbg_c hVbg_sm hVbg_bd
  have hWe_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |W_e s z| ≤ M_We := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_bd s hs 0 (Nat.zero_le _) z
  have hF_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |F_src s z| ≤ M_Fsrc := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hF_bd s hs 0 (Nat.zero_le _) z
  have hWε_m1 : ∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e_ε s) z‖ ≤ M_We := fun s hs =>
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε (m + 1) hMWe (hWe_sm s hs) (hWe_bd s hs)).2
  have hFε_m : ∀ s ∈ Icc 0 t0, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src_ε s) z‖ ≤ M_Fsrc := fun s hs =>
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε m hMFsrc (hF_sm s hs) (hF_bd s hs)).2
  have hFε_Hm : ∀ s ∈ Icc 0 t0, HkPlaneLe m (F_src_ε s) M_Fsrc := fun s hs =>
    mollifyAux_HkPlaneLe_of_HkPlaneLe ϱ hε hMFsrc hMFsrc (hF_bd s hs) (hF_Hm s hs)
  -- `uT` bounds & `scalarEnergy ... uT_ε ≤ δT < R`!
  have huT_Cm : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i uT z‖ ≤ C_sob * M_uT := fun i hi z =>
    hSob_Cm m M_uT uT hMuT huT_H.1 (fun j hj => huT_H.2 j hj) i hi z
  have huT_bd0 : ∀ z, |uT z| ≤ C_sob * M_uT := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using huT_Cm 0 (Nat.zero_le _) z
  have huT_L2 : Integrable (fun z => (uT z) ^ 2) volume ∧ ∫ z, (uT z) ^ 2 ≤ M_uT ^ 2 := by
    have h0 := huT_H.2 0 (Nat.zero_le _)
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h0
  have huT_Dxy_L2 : ∀ i j, i + j ≤ m → Integrable (fun z => (Dxy i j uT z) ^ 2) volume := fun i j hij =>
    (huT_H.2 (i + j) (by omega)).1.mono'
      ((contDiff_Dxy i j 0 (huT_H.1.of_le (by exact_mod_cast (by omega : 0 + i + j ≤ m + 2)))).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (Dxy i j uT z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv i j (huT_H.1.of_le (by exact_mod_cast (by omega : i + j ≤ m + 2))) z) 2)
  have huTε_E_le_δT : scalarEnergy lv F t0 m t0 uT_ε ≤ δT :=
    (scalarEnergy_mollifyAux_le ϱ hε (mul_nonneg hCsob_pos.le hMuT) (huT_H.1.of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
      huT_Cm huT_Dxy_L2).trans
      (scalarEnergy_le_of_HkPlaneLe hold hQ1 hL1 hl0 ht0_mem hMuT ⟨ht0_pos.le, le_rfl⟩
        (HkPlaneLe_mono_order huT_H (by omega)))
  have hδT_lt_R : δT < R := by
    have ha_nn : 0 ≤ a_m := by
      have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
      dsimp [a_m]; positivity
    have hβ_nn : 0 ≤ β_m := by dsimp [β_m]; positivity
    have hε_nn : 0 ≤ ε_m := by dsimp [ε_m]; positivity
    have h1 : 1 ≤ exp (t0 * a_m) := one_le_exp (mul_nonneg ht0_pos.le ha_nn)
    have h2 : 0 ≤ t0 * (β_m * R ^ 2 + ε_m) := by positivity
    have hδ_nn : 0 ≤ δT := by dsimp [δT]; positivity
    nlinarith
  -- Uniform `H^m` and `C³` bounds from `scalarEnergy ≤ R`!
  let M_unif : ℝ := (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R
  let B_unif : ℝ := C_sob * M_unif
  have hMunif_nn : 0 ≤ M_unif := by dsimp [M_unif]; positivity
  have hBunif_nn : 0 ≤ B_unif := mul_nonneg hCsob_pos.le hMunif_nn
  have hE_to_H2_C3 : ∀ {s : ℝ}, s ∈ Icc 0 t0 → ∀ {v : ℝ × ℝ → ℝ},
      ContDiff ℝ m v → (∀ i j, i + j ≤ m → Integrable (fun z => (Dxy i j v z) ^ 2) volume) →
      scalarEnergy lv F t0 m s v ≤ R →
      HkPlaneLe 2 v M_unif ∧ (∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i v z‖ ≤ B_unif) := by
    intro s hs v hv_sm hv_D hE
    have hHm : HkPlaneLe m v M_unif :=
      HkPlaneLe_of_scalarEnergy hold hQ1 hL1 hl0 ht0_mem hR.le hs le_rfl hv_sm hv_D hE
    refine ⟨HkPlaneLe_mono_order hHm (by omega), fun i hi z => ?_⟩
    exact hSob_Cm 3 M_unif v hMunif_nn (hHm.1.of_le (by exact_mod_cast (by omega : 3 + 2 ≤ m)))
      (fun j hj => hHm.2 j (by omega)) i hi z
  -- Extract uniform step size `δ_glob > 0` ONCE from `picard_step_solve`!
  obtain ⟨δ_glob, hδ_pos, hpicard⟩ := picard_step_solve ϱ hold ht0_pos ht0_le hd hε
    hMnu hMVbg hMWe hMFsrc hMFsrc hMunif_nn hBunif_nn
  -- Grid parameters: `K_step = ⌈t0 / δ_glob⌉₊ + 1`, `s_j = t0 * (1 - j / K_step)`, `N_j = (m + 2) + 4 * (K_step - j)`!
  let K_step : ℕ := Nat.ceil (t0 / δ_glob) + 1
  have hK_pos : (0 : ℝ) < (K_step : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hstep_le : t0 / (K_step : ℝ) ≤ δ_glob := by
    have h1 : t0 / δ_glob ≤ (K_step : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hK_pos]
    calc t0 = (t0 / δ_glob) * δ_glob := by field_simp [hδ_pos.ne']
      _ ≤ (K_step : ℝ) * δ_glob := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      _ = δ_glob * (K_step : ℝ) := mul_comm _ _
  let s_pt : ℕ → ℝ := fun j => t0 * (1 - (j : ℝ) / (K_step : ℝ))
  let N_ord : ℕ → ℕ := fun j => (m + 2) + 4 * (K_step - j)
  have hs0 : s_pt 0 = t0 := by simp [s_pt]
  have hsK : s_pt K_step = 0 := by dsimp [s_pt]; rw [div_self hK_pos.ne', sub_self, mul_zero]
  have hs_step : ∀ j < K_step, s_pt j - s_pt (j + 1) = t0 / (K_step : ℝ) := fun j _ => by
    dsimp [s_pt]; push_cast; field_simp [hK_pos.ne']; ring
  have hs_bounds : ∀ j ≤ K_step, 0 ≤ s_pt j ∧ s_pt j ≤ t0 := fun j hj => by
    have hj_le : (j : ℝ) ≤ (K_step : ℝ) := by exact_mod_cast hj
    have hdiv_le : (j : ℝ) / (K_step : ℝ) ≤ 1 := (div_le_one hK_pos).mpr hj_le
    have hdiv_nn : 0 ≤ (j : ℝ) / (K_step : ℝ) := div_nonneg (Nat.cast_nonneg _) hK_pos.le
    dsimp [s_pt]
    exact ⟨mul_nonneg ht0_pos.le (sub_nonneg.mpr hdiv_le), by nlinarith⟩
  -- Specialized energy inequality on `[0, t0]` for `(V_bg_ε, W_e_ε, F_src_ε)`!
  obtain ⟨_, _, _, hVε_jc_m⟩ := hVε_N m
  obtain ⟨_, _, hWε_sm_inf, _, hWε_jc_m1⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMWe (m + 1) hWe_c hWe_bd0
  obtain ⟨_, _, hFε_sm_inf, _, hFε_jc_m⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMFsrc m hF_c hF_bd0
  have hE_core : ∀ {t₁' t₂' B_u M_u : ℝ}, 0 ≤ t₁' → t₁' < t₂' → t₂' ≤ t0 → 0 ≤ B_u → 0 ≤ M_u →
      ∀ {u : ℝ → ℝ × ℝ → ℝ},
      (∀ s ∈ Icc t₁' t₂', ContDiff ℝ (m + 2 : ℕ) (u s)) →
      (∀ r ≤ m + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc t₁' t₂' ×ˢ univ)) →
      (∀ s ∈ Icc t₁' t₂', ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (u s) z‖ ≤ B_u) →
      (∀ s ∈ Icc t₁' t₂', HkPlaneLe (m + 1) (u s) M_u) →
      (∀ s ∈ Icc t₁' t₂', ∀ z : ℝ × ℝ,
        let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
        HasDerivWithinAt (fun σ => u σ z)
          (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg_ε s z + V_nl z)) -
            fderiv ℝ (W_e_ε s) z (V_nl z) + F_src_ε s z) (Icc t₁' t₂') s) →
      let N : ℝ → ℝ := fun s => scalarEnergy lv F t0 m s (u s)
      ContinuousOn N (Icc t₁' t₂') ∧ ∀ t ∈ Icc t₁' t₂', N t ≤ N t₂' + ∫ s in t..t₂', (a_m * N s + β_m * (N s) ^ 2 + ε_m) := by
    intro t₁' t₂' B_u M_u ht1' ht12' ht2' hBu hMu u hu_sm hu_jc hu_bd hu_H hu_pde
    have hsub : Icc t₁' t₂' ⊆ Icc 0 t0 := Icc_subset_Icc ht1' ht2'
    exact hE_ineq hold hQ1 hL1 hl0 hL2_Q610 ht0_pos ht0_le ht1' ht12' ht2' hd hε hMbS hMVbg hMnu hMWe hMFsrc hBu hMu
      (fun s hs => hbS_bd s (hsub hs)) (hν_c.mono hsub) (fun s hs => hν_bd s (hsub hs))
      (fun s hs => (hVε_sm s (hsub hs)).of_le (by simp))
      (fun r hr => (hVε_jc_m r hr).mono (Set.prod_mono hsub Subset.rfl))
      (fun s hs r hr z => hVε_m1 s (hsub hs) r hr z)
      (fun s hs => (hWε_sm_inf s (hsub hs)).of_le (by simp))
      (fun r hr => (hWε_jc_m1 r hr).mono (Set.prod_mono hsub Subset.rfl))
      (fun s hs r hr z => hWε_m1 s (hsub hs) r hr z)
      (fun s hs => (hFε_sm_inf s (hsub hs)).of_le (by simp))
      (fun r hr => (hFε_jc_m r hr).mono (Set.prod_mono hsub Subset.rfl))
      (fun s hs r hr z => hFε_m s (hsub hs) r hr z)
      (fun s hs => hFε_Hm s (hsub hs))
      hu_sm hu_jc hu_bd hu_H hu_pde
  -- Backward induction `j = 0, 1, ..., K_step`!
  have hVbg3 : BoundedVel t0 3 M_Vbg V_bg_ε := by
    obtain ⟨_, _, _, hjc3⟩ := hVε_N 3
    exact ⟨hMVbg, fun s hs => (hVε_sm s hs).of_le (by simp), hjc3, fun s hs r hr z => hVε_m1 s hs r (by omega) z⟩
  have hFε_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src_ε a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hFε_jc_m 0 (Nat.zero_le _))).congr fun a _ => by dsimp only [F_src_ε]; simp [iteratedFDeriv_zero_apply]
  have hind : ∀ j : ℕ, j ≤ K_step →
      ∃ (u : ℝ → ℝ × ℝ → ℝ) (B_j M_j : ℝ), 0 ≤ B_j ∧ 0 ≤ M_j ∧
        u t0 = uT_ε ∧
        (∀ t ∈ Icc (s_pt j) t0, ContDiff ℝ (N_ord j : ℕ) (u t)) ∧
        (∀ t ∈ Icc (s_pt j) t0, ∀ r ≤ N_ord j, ∀ z, ‖iteratedFDeriv ℝ r (u t) z‖ ≤ B_j) ∧
        (∀ r ≤ N_ord j, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc (s_pt j) t0 ×ˢ univ)) ∧
        (∀ t ∈ Icc (s_pt j) t0, HkPlaneLe (N_ord j) (u t) M_j) ∧
        (∀ t ∈ Icc (s_pt j) t0, scalarEnergy lv F t0 m t (u t) ≤ R) ∧
        (s_pt j < t0 → ∀ s ∈ Icc (s_pt j) t0, ∀ z : ℝ × ℝ,
          let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
          HasDerivWithinAt (fun σ => u σ z)
            (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg_ε s z + V_nl z)) -
              fderiv ℝ (W_e_ε s) z (V_nl z) + F_src_ε s z) (Icc (s_pt j) t0) s) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨CK, hCK_nn, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
      obtain ⟨huTε_sm, huTε_bd⟩ := hsm_bd hε (mul_nonneg hCsob_pos.le hMuT) huT_H.1.continuous huT_bd0
      let B_0 : ℝ := ∑ r ∈ Finset.range (N_ord 0 + 1), CK r * (ε⁻¹ ^ r) * (C_sob * M_uT)
      have hB0_nn : 0 ≤ B_0 := Finset.sum_nonneg fun r _ => by
        have := hCK_nn r; positivity
      obtain ⟨C_L2, hCL2_nn, hL2_Hm⟩ := mollifyAux_L2_to_Hm ϱ hε (N_ord 0)
      have huTε_H0 : HkPlaneLe (N_ord 0) uT_ε (C_L2 * M_uT) :=
        HkPlaneLe_mono_bound (hL2_Hm huT_H.1.continuous huT_bd0 huT_L2.1)
          (mul_nonneg hCL2_nn (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hMuT, huT_L2.2⟩) hCL2_nn)
      refine ⟨fun _ => uT_ε, B_0, C_L2 * M_uT, hB0_nn, mul_nonneg hCL2_nn hMuT, rfl,
        fun _ _ => huTε_sm.of_le (by simp),
        fun _ _ r hr z => (huTε_bd r z).trans (by
          dsimp only [B_0]
          exact Finset.single_le_sum (f := fun k => CK k * (ε⁻¹ ^ k) * (C_sob * M_uT))
            (fun k _ => by have := hCK_nn k; positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))),
        fun r _ => (huTε_sm.continuous_iteratedFDeriv (by simp)).comp_continuousOn continuousOn_snd,
        fun _ _ => huTε_H0,
        fun t ht => by rw [hs0] at ht; rw [le_antisymm ht.2 ht.1]; exact huTε_E_le_δT.trans hδT_lt_R.le,
        fun hlt => absurd (hs0 ▸ hlt) (lt_irrefl _)⟩
    | succ j ih =>
      intro hj1
      have hj_lt : j < K_step := Nat.lt_of_succ_le hj1
      obtain ⟨u_cur, B_cur, M_cur, hBcur, hMcur, hcur_t0, hcur_sm, hcur_bd, hcur_jc, hcur_H, hcur_E, hcur_pde⟩ :=
        ih (Nat.le_of_lt hj_lt)
      have hs1_nn : 0 ≤ s_pt (j + 1) := (hs_bounds (j + 1) hj1).1
      have hsj_le : s_pt j ≤ t0 := (hs_bounds j (Nat.le_of_lt hj_lt)).2
      have hdt_eq : s_pt j - s_pt (j + 1) = t0 / (K_step : ℝ) := hs_step j hj_lt
      have hs_lt : s_pt (j + 1) < s_pt j := by linarith [div_pos ht0_pos hK_pos]
      have hdt_le : s_pt j - s_pt (j + 1) ≤ δ_glob := hdt_eq.le.trans hstep_le
      -- Order `r_j := N_ord j - 1`: `r_j + 1 = N_ord j`, `r_j - 3 = N_ord (j + 1)`, `4 ≤ r_j`!
      let r_j : ℕ := N_ord j - 1
      have hrj_ge4 : 4 ≤ r_j := by dsimp [r_j, N_ord]; omega
      have hrj_p1 : r_j + 1 = N_ord j := by dsimp [r_j, N_ord]; omega
      have hrj_m3 : r_j - 3 = N_ord (j + 1) := by dsimp [r_j, N_ord]; omega
      -- Extract higher-order mollified bounds at order `r_j`!
      obtain ⟨B_Vbg_r, hBVbg_r, hVε_bdr, hVε_jcr⟩ := hVε_N (r_j + 1)
      have hVbg_r : BoundedVel t0 (r_j + 1) B_Vbg_r V_bg_ε :=
        ⟨hBVbg_r, fun s hs => (hVε_sm s hs).of_le (by simp), hVε_jcr, hVε_bdr⟩
      obtain ⟨B_We_r, hBWe_r, _, hWε_bdr, hWε_jcr⟩ :=
        mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMWe (r_j + 2) hWe_c hWe_bd0
      obtain ⟨B_F_r, hBF_r, _, hFε_bdr, _⟩ :=
        mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMFsrc (r_j + 1) hF_c hF_bd0
      obtain ⟨C_Fr, hCFr_nn, hF_L2_Hr⟩ := mollifyAux_L2_to_Hm ϱ hε r_j
      have hFε_Hr : ∀ s ∈ Icc 0 t0, HkPlaneLe r_j (F_src_ε s) (C_Fr * M_Fsrc) := fun s hs => by
        have hF0 := (hF_Hm s hs).2 0 (Nat.zero_le _)
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at hF0
        exact HkPlaneLe_mono_bound (hF_L2_Hr (hF_sm s hs).continuous (hF_bd0 s hs) hF0.1)
          (mul_nonneg hCFr_nn (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hMFsrc, hF0.2⟩) hCFr_nn)
      -- Uniform `H²` and `C³` bounds on `u_cur (s_pt j)` from `scalarEnergy ≤ R`!
      have hsj_mem : s_pt j ∈ Icc (s_pt j) t0 := ⟨le_rfl, hsj_le⟩
      have hcur_Dxy_j : ∀ a b, a + b ≤ m → Integrable (fun z => (Dxy a b (u_cur (s_pt j)) z) ^ 2) volume := fun a b hab =>
        ((hcur_H (s_pt j) hsj_mem).2 (a + b) (by dsimp [N_ord]; omega)).1.mono'
          ((contDiff_Dxy a b 0 ((hcur_sm (s_pt j) hsj_mem).of_le (by exact_mod_cast (by dsimp [N_ord]; omega : 0 + a + b ≤ N_ord j)))).continuous.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (Dxy a b (u_cur (s_pt j)) z)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_Dxy_le_norm_iteratedFDeriv a b ((hcur_sm (s_pt j) hsj_mem).of_le (by exact_mod_cast (by dsimp [N_ord]; omega : a + b ≤ N_ord j))) z) 2)
      obtain ⟨hu_end_H2, hu_end_C3⟩ := hE_to_H2_C3 (hs_bounds j (Nat.le_of_lt hj_lt))
        ((hcur_sm (s_pt j) hsj_mem).of_le (by exact_mod_cast (by dsimp [N_ord]; omega : m ≤ N_ord j)))
        hcur_Dxy_j (hcur_E (s_pt j) hsj_mem)
      -- Call `picard_step_solve` on `Icc (s_pt (j + 1)) (s_pt j)`!
      obtain ⟨u_new, B_new, M_new, hBnew, hMnew, hnew_end, hnew_sm, hnew_bd, hnew_jc, hnew_H, hnew_pde⟩ :=
        hpicard hs1_nn hs_lt hsj_le hdt_le hrj_ge4 hBVbg_r hBWe_r hBF_r (mul_nonneg hCFr_nn hMFsrc) hBcur hMcur
          hν_c hν_bd hVbg3 hVbg_r
          (fun s hs => (hWε_sm_inf s hs).of_le (by simp))
          (fun r hr => hWε_jcr r (by omega))
          (fun s hs r hr z => hWε_m1 s hs r (by omega) z)
          hWε_bdr
          hFε_c0 (fun s hs => (hFε_sm_inf s hs).of_le (by simp))
          (fun s hs r hr z => hFε_m s hs r (by omega) z)
          hFε_bdr
          (fun s hs => HkPlaneLe_mono_order (hFε_Hm s hs) (by omega))
          hFε_Hr
          (hrj_p1 ▸ hcur_sm (s_pt j) hsj_mem)
          hu_end_C3
          (fun r hr z => hcur_bd (s_pt j) hsj_mem r (by omega) z)
          hu_end_H2
          (HkPlaneLe_mono_order (hcur_H (s_pt j) hsj_mem) (by omega))
      rw [hrj_m3] at hnew_sm hnew_bd hnew_jc hnew_H
      have hN_mono : N_ord (j + 1) ≤ N_ord j := by dsimp [N_ord]; omega
      -- Glue `u_new` and `u_cur` via `mollified_glue_and_bootstrap`!
      obtain ⟨hBnext, hMnext, hnext_t0, hnext_sm, hnext_bd, hnext_jc, hnext_H, hnext_pde, hnext_E⟩ :=
        mollified_glue_and_bootstrap ϱ (by omega : 4 ≤ m) (by dsimp [N_ord]; omega : m + 2 ≤ N_ord (j + 1))
          hCa hCβ hCε hold hQ1 hL1 hl0 hL2_Q610 ht0_pos ht0_le hs1_nn hs_lt hsj_le hd hε
          hMbS hMVbg hMnu hMWe hMFsrc hR hBnew hMnew hBcur hMcur hbS_bd
          hν_c hν_bd
          (fun s hs => (hVε_sm s hs).of_le (by simp)) hVε_jc_m hVε_m1
          (fun s hs => (hWε_sm_inf s hs).of_le (by simp)) hWε_jc_m1 hWε_m1
          (fun s hs => (hFε_sm_inf s hs).of_le (by simp)) hFε_jc_m hFε_m hFε_Hm
          hE_core hboot hnew_end (by rw [hcur_t0]; exact huTε_E_le_δT)
          hnew_sm hnew_bd hnew_jc hnew_H hnew_pde
          (fun t ht => (hcur_sm t ht).of_le (by exact_mod_cast hN_mono))
          (fun t ht r hr z => hcur_bd t ht r (hr.trans hN_mono) z)
          (fun r hr => hcur_jc r (hr.trans hN_mono))
          (fun t ht => HkPlaneLe_mono_order (hcur_H t ht) hN_mono)
          hcur_pde
      exact ⟨fun t => if t ≤ s_pt j then u_new t else u_cur t, max B_new B_cur, max M_new M_cur,
        hBnext, hMnext, hnext_t0.trans hcur_t0, hnext_sm, hnext_bd, hnext_jc, hnext_H, hnext_E,
        fun _ => hnext_pde⟩
  -- Specialize induction at `j = K_step` (`s_pt K_step = 0`, `N_ord K_step = m + 2`)!
  obtain ⟨u, B_out, M_out, hBout, hMout, hu_t0, hu_sm, hu_bd, hu_jc, hu_H, hu_E, hu_pde⟩ := hind K_step le_rfl
  rw [hsK] at hu_sm hu_bd hu_jc hu_H hu_E hu_pde
  have hNK : N_ord K_step = m + 2 := by simp [N_ord]
  rw [hNK] at hu_sm hu_bd hu_jc hu_H
  exact ⟨u, B_out, M_out, hBout, hMout, hu_t0, hu_sm, hu_bd, hu_jc, hu_H, hu_E, hu_pde ht0_pos⟩

/-! ### Part 3: Uniform-in-`ε` `L²` Cauchy Estimate & Unmollified Limit (`backscalar_abstract_solve`) -/

/-- Per-slice `L²` bound on the difference forcing `g_diff s` for `mollified_diff_L2_bound`! -/
private lemma mollified_diff_g_L2 (ϱ : GevreyBump)
    {d M_Vbg M_nu M_We M_Fsrc M_unif B_unif C_cz ε₁ ε₂ : ℝ}
    (hd : 2 ≤ d) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu) (hMWe : 0 ≤ M_We)
    (hMFsrc : 0 ≤ M_Fsrc) (hMunif : 0 ≤ M_unif) (hBunif : 0 ≤ B_unif) (hCcz_pos : 0 < C_cz)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hCZ : ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d → ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) → Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧ ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C_cz * ∫ z, (u z) ^ 2)
    {ν_s : ℝ} (hν_bd : |ν_s| ≤ M_nu)
    {V_s : ℝ × ℝ → ℝ × ℝ} {W_s F_s u1_s u2_s : ℝ × ℝ → ℝ}
    (hV1_sm : ContDiff ℝ ∞ (mollifyVec ϱ ε₁ V_s)) (hV2_sm : ContDiff ℝ ∞ (mollifyVec ϱ ε₂ V_s))
    (hV1_err : ∀ z, ‖mollifyVec ϱ ε₁ V_s z - V_s z‖ ≤ ε₁ * M_Vbg)
    (hV2_err : ∀ z, ‖mollifyVec ϱ ε₂ V_s z - V_s z‖ ≤ ε₂ * M_Vbg)
    (hW_sm : ContDiff ℝ 2 W_s) (hW_bd : ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r W_s z‖ ≤ M_We)
    (hW2_fd_bd : ∀ z, ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z‖ ≤ M_We)
    (hF_sm : ContDiff ℝ 1 F_s) (hF_bd : ∀ r ≤ 1, ∀ z, ‖iteratedFDeriv ℝ r F_s z‖ ≤ M_Fsrc)
    (hF_H1 : HkPlaneLe 1 F_s M_Fsrc)
    (hu1_sm : ContDiff ℝ 4 u1_s) (hu2_sm : ContDiff ℝ 4 u2_s)
    (hu1_bd : ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r u1_s z‖ ≤ B_unif)
    (hu2_bd : ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r u2_s z‖ ≤ B_unif)
    (hu1_H3 : HkPlaneLe 3 u1_s M_unif) (hu2_H3 : HkPlaneLe 3 u2_s M_unif)
    (hJu1_sm : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε₁ u1_s))
    (hJu2_sm : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε₂ u2_s)) :
    let Vnl1 := fun z => ν_s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε₁ u1_s) z
    let Vnl2 := fun z => ν_s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε₂ u2_s) z
    let g_s : ℝ × ℝ → ℝ := fun z =>
      -(fderiv ℝ u2_s z (mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z)) -
      fderiv ℝ u2_s z (Vnl1 z - Vnl2 z) -
      (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z) (Vnl1 z) -
      fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z) +
      (SQG.FinishAux.mollifyAux ϱ ε₁ F_s z - SQG.FinishAux.mollifyAux ϱ ε₂ F_s z)
    let B_err : ℝ := M_Vbg * M_unif + (B_unif + M_We) * (M_nu * √C_cz * (2 * M_unif)) +
      2 * M_We * (M_nu * √C_cz * M_unif) + 2 * M_Fsrc
    Integrable (fun z => (g_s z) ^ 2) volume ∧
    √(∫ z, (g_s z) ^ 2) ≤ (B_unif + M_We) * M_nu * √C_cz * √(∫ z, (u1_s z - u2_s z) ^ 2) + B_err * (ε₁ + ε₂) := by
  intro Vnl1 Vnl2 g_s B_err
  have hd0 : 0 < d := by linarith
  let Ju1 := SQG.FinishAux.mollifyAux ϱ ε₁ u1_s
  let Ju2 := SQG.FinishAux.mollifyAux ϱ ε₂ u2_s
  have hJu1_bd4 : ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r Ju1 z‖ ≤ B_unif :=
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 4 hBunif hu1_sm hu1_bd).2
  have hJu2_bd4 : ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r Ju2 z‖ ≤ B_unif :=
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 4 hBunif hu2_sm hu2_bd).2
  have hW1_fd_c : Continuous (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s)) :=
    ((SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 2 hMWe hW_sm hW_bd).1.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuous
  have hW2_fd_c : Continuous (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s)) :=
    ((SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 2 hMWe hW_sm hW_bd).1.fderiv_right (m := (0 : WithTop ℕ∞)) (by simp)).continuous
  have hF1_c : Continuous (SQG.FinishAux.mollifyAux ϱ ε₁ F_s) :=
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 1 hMFsrc hF_sm hF_bd).1.continuous
  have hF2_c : Continuous (SQG.FinishAux.mollifyAux ϱ ε₂ F_s) :=
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 1 hMFsrc hF_sm hF_bd).1.continuous
  obtain ⟨_, hKd0⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ 0
  have hVnl1_c : Continuous Vnl1 :=
    ((hKd0 d B_unif Ju1 hd (hJu1_sm.of_le (by simp)) (fun i hi z => hJu1_bd4 i (by omega) z)).1.continuous).const_smul ν_s
  have hVnl2_c : Continuous Vnl2 :=
    ((hKd0 d B_unif Ju2 hd (hJu2_sm.of_le (by simp)) (fun i hi z => hJu2_bd4 i (by omega) z)).1.continuous).const_smul ν_s
  have hJu1_H3 : HkPlaneLe 3 Ju1 M_unif :=
    mollifyAux_HkPlaneLe_of_HkPlaneLe ϱ hε₁ hBunif hMunif (fun i hi z => hu1_bd i (by omega) z) hu1_H3
  have hΔu_L2 : Integrable (fun z => (u1_s z - u2_s z) ^ 2) volume := by
    have h1 : Integrable (fun z => (u1_s z) ^ 2) volume := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hu1_H3.2 0 (Nat.zero_le _)).1
    have h2 : Integrable (fun z => (u2_s z) ^ 2) volume := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hu2_H3.2 0 (Nat.zero_le _)).1
    exact ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      ((hu1_sm.continuous.sub hu2_sm.continuous).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u1_s z + u2_s z)])
  have hu2_c1 : Continuous (fderiv ℝ u2_s) :=
    (hu2_sm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 4)).continuous
  let a1 : ℝ × ℝ → ℝ := fun z => -(fderiv ℝ u2_s z (mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z))
  have ha1_c : Continuous a1 := (hu2_c1.clm_apply (hV1_sm.continuous.sub hV2_sm.continuous)).neg
  have ha1_L2 : Integrable (fun z => (a1 z) ^ 2) volume ∧ √(∫ z, (a1 z) ^ 2) ≤ M_Vbg * M_unif * (ε₁ + ε₂) := by
    have hV_diff : ∀ z, ‖mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z‖ ≤ (ε₁ + ε₂) * M_Vbg := fun z => by
      calc ‖mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z‖
          = ‖(mollifyVec ϱ ε₁ V_s z - V_s z) - (mollifyVec ϱ ε₂ V_s z - V_s z)‖ := by abel_nf
        _ ≤ ‖mollifyVec ϱ ε₁ V_s z - V_s z‖ + ‖mollifyVec ϱ ε₂ V_s z - V_s z‖ := norm_sub_le _ _
        _ ≤ ε₁ * M_Vbg + ε₂ * M_Vbg := add_le_add (hV1_err z) (hV2_err z)
        _ = (ε₁ + ε₂) * M_Vbg := by ring
    have hfd_L2 : Integrable (fun z => ‖fderiv ℝ u2_s z‖ ^ 2) volume ∧ ∫ z, ‖fderiv ℝ u2_s z‖ ^ 2 ≤ M_unif ^ 2 := by
      simpa [norm_iteratedFDeriv_one] using hu2_H3.2 1 (by omega)
    have hpt : ∀ z, (a1 z) ^ 2 ≤ ((ε₁ + ε₂) * M_Vbg) ^ 2 * ‖fderiv ℝ u2_s z‖ ^ 2 := fun z => by
      dsimp [a1]; rw [neg_sq, ← sq_abs]
      have h1 : |fderiv ℝ u2_s z (mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z)| ≤ ((ε₁ + ε₂) * M_Vbg) * ‖fderiv ℝ u2_s z‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ u2_s z).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left (hV_diff z) (norm_nonneg _)).trans (by rw [mul_comm]))
      calc |fderiv ℝ u2_s z (mollifyVec ϱ ε₁ V_s z - mollifyVec ϱ ε₂ V_s z)| ^ 2
          ≤ (((ε₁ + ε₂) * M_Vbg) * ‖fderiv ℝ u2_s z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ((ε₁ + ε₂) * M_Vbg) ^ 2 * ‖fderiv ℝ u2_s z‖ ^ 2 := by ring
    have hint : Integrable (fun z => (a1 z) ^ 2) volume :=
      (hfd_L2.1.const_mul _).mono' (ha1_c.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, Real.sqrt_le_iff.mpr ⟨by positivity, (integral_mono hint (hfd_L2.1.const_mul _) hpt).trans ?_⟩⟩
    rw [integral_const_mul]
    calc ((ε₁ + ε₂) * M_Vbg) ^ 2 * ∫ z, ‖fderiv ℝ u2_s z‖ ^ 2
        ≤ ((ε₁ + ε₂) * M_Vbg) ^ 2 * M_unif ^ 2 := mul_le_mul_of_nonneg_left hfd_L2.2 (sq_nonneg _)
      _ = (M_Vbg * M_unif * (ε₁ + ε₂)) ^ 2 := by ring
  have hVnl_diff_L2 : Integrable (fun z => ‖Vnl1 z - Vnl2 z‖ ^ 2) volume ∧
      √(∫ z, ‖Vnl1 z - Vnl2 z‖ ^ 2) ≤ M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂)) := by
    have hJ_sub_pt : ∀ z, Vnl1 z - Vnl2 z = ν_s • Kd ϱ d (fun w => Ju1 w - Ju2 w) z := fun z => by
      dsimp [Vnl1, Vnl2, Ju1, Ju2]
      rw [Kd_sub ϱ hd0 hBunif hBunif (hJu1_sm.of_le (by simp)) (hJu2_sm.of_le (by simp))
        (fun q => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu1_bd4 0 (Nat.zero_le _) q,
          by simpa [norm_iteratedFDeriv_one] using hJu1_bd4 1 (by omega) q⟩)
        (fun q => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu2_bd4 0 (Nat.zero_le _) q,
          by simpa [norm_iteratedFDeriv_one] using hJu2_bd4 1 (by omega) q⟩) z, smul_sub]
    have hfd1_int : Integrable (fun z => ‖fderiv ℝ u1_s z‖ ^ 2) volume ∧ ∫ z, ‖fderiv ℝ u1_s z‖ ^ 2 ≤ M_unif ^ 2 := by
      simpa [norm_iteratedFDeriv_one] using hu1_H3.2 1 (by omega)
    have hfd2_int : Integrable (fun z => ‖fderiv ℝ u2_s z‖ ^ 2) volume ∧ ∫ z, ‖fderiv ℝ u2_s z‖ ^ 2 ≤ M_unif ^ 2 := by
      simpa [norm_iteratedFDeriv_one] using hu2_H3.2 1 (by omega)
    obtain ⟨he1_int, he1_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₁ hBunif (hu1_sm.of_le (by norm_num))
      (fun i hi z => hu1_bd i (by omega) z) hfd1_int.1
    obtain ⟨he2_int, he2_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₂ hBunif (hu2_sm.of_le (by norm_num))
      (fun i hi z => hu2_bd i (by omega) z) hfd2_int.1
    have hJdiff_eq : (fun z => Ju1 z - Ju2 z) = fun z => (u1_s z - u2_s z) + (Ju1 z - u1_s z) + (-(Ju2 z - u2_s z)) :=
      funext fun z => by ring
    have he1_c : Continuous (fun z => Ju1 z - u1_s z) := hJu1_sm.continuous.sub hu1_sm.continuous
    have he2_c : Continuous (fun z => -(Ju2 z - u2_s z)) := (hJu2_sm.continuous.sub hu2_sm.continuous).neg
    have hΔ_c : Continuous (fun z => u1_s z - u2_s z) := hu1_sm.continuous.sub hu2_sm.continuous
    have htri1 := L2_add_sqrt_le hΔ_c.aestronglyMeasurable he1_c.aestronglyMeasurable hΔu_L2 he1_int
    have htri2 := L2_add_sqrt_le (hΔ_c.add he1_c).aestronglyMeasurable he2_c.aestronglyMeasurable htri1.1 (by simpa only [neg_sq] using he2_int)
    dsimp only [Pi.add_apply] at htri2
    have hJdiff_L2_int : Integrable (fun z => (Ju1 z - Ju2 z) ^ 2) volume := by
      simp_rw [congrFun hJdiff_eq]; exact htri2.1
    have hJdiff_sqrt : √(∫ z, (Ju1 z - Ju2 z) ^ 2) ≤ √(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂) := by
      simp_rw [congrFun hJdiff_eq]
      have hs1 : √(∫ z, (Ju1 z - u1_s z) ^ 2) ≤ 2 * ε₁ * M_unif := Real.sqrt_le_iff.mpr ⟨by positivity,
        he1_le.trans (by calc (2 * ε₁) ^ 2 * ∫ z, ‖fderiv ℝ u1_s z‖ ^ 2 ≤ (2 * ε₁) ^ 2 * M_unif ^ 2 := mul_le_mul_of_nonneg_left hfd1_int.2 (sq_nonneg _)
          _ = (2 * ε₁ * M_unif) ^ 2 := by ring)⟩
      have hs2 : √(∫ z, (-(Ju2 z - u2_s z)) ^ 2) ≤ 2 * ε₂ * M_unif := by
        simp only [neg_sq]
        exact Real.sqrt_le_iff.mpr ⟨by positivity,
          he2_le.trans (by calc (2 * ε₂) ^ 2 * ∫ z, ‖fderiv ℝ u2_s z‖ ^ 2 ≤ (2 * ε₂) ^ 2 * M_unif ^ 2 := mul_le_mul_of_nonneg_left hfd2_int.2 (sq_nonneg _)
            _ = (2 * ε₂ * M_unif) ^ 2 := by ring)⟩
      linarith [htri1.2, htri2.2]
    obtain ⟨hCZ_int, hCZ_le⟩ := hCZ d (fun w => Ju1 w - Ju2 w) hd0 ((hJu1_sm.of_le (by simp)).sub (hJu2_sm.of_le (by simp)))
      ⟨2 * B_unif, fun q => ⟨(abs_sub _ _).trans (by
          have h1 : |Ju1 q| ≤ B_unif := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu1_bd4 0 (Nat.zero_le _) q
          have h2 : |Ju2 q| ≤ B_unif := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu2_bd4 0 (Nat.zero_le _) q
          linarith),
        by have hfd : fderiv ℝ (fun w => Ju1 w - Ju2 w) q = fderiv ℝ Ju1 q - fderiv ℝ Ju2 q :=
             ((hJu1_sm.of_le (by simp)).differentiable one_ne_zero q |>.hasFDerivAt.sub
               ((hJu2_sm.of_le (by simp)).differentiable one_ne_zero q |>.hasFDerivAt)).fderiv
           rw [hfd]
           have h1 : ‖fderiv ℝ Ju1 q‖ ≤ B_unif := by simpa [norm_iteratedFDeriv_one] using hJu1_bd4 1 (by omega) q
           have h2 : ‖fderiv ℝ Ju2 q‖ ≤ B_unif := by simpa [norm_iteratedFDeriv_one] using hJu2_bd4 1 (by omega) q
           exact (norm_sub_le _ _).trans (by linarith)⟩⟩
      hJdiff_L2_int
    have heq_sq : (fun z => ‖Vnl1 z - Vnl2 z‖ ^ 2) = fun z => ν_s ^ 2 * ‖Kd ϱ d (fun w => Ju1 w - Ju2 w) z‖ ^ 2 :=
      funext fun z => by rw [hJ_sub_pt z, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq_sq]
    refine ⟨hCZ_int.const_mul _, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    rw [integral_const_mul]
    have hnu2 : ν_s ^ 2 ≤ M_nu ^ 2 := by rw [← sq_abs ν_s]; exact pow_le_pow_left₀ (abs_nonneg _) hν_bd 2
    have hJdiff_sq : ∫ z, (Ju1 z - Ju2 z) ^ 2 ≤ (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂)) ^ 2 := by
      rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hJdiff_sqrt 2
    calc ν_s ^ 2 * ∫ z, ‖Kd ϱ d (fun w => Ju1 w - Ju2 w) z‖ ^ 2
        ≤ M_nu ^ 2 * (C_cz * ∫ z, (Ju1 z - Ju2 z) ^ 2) := mul_le_mul hnu2 hCZ_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ M_nu ^ 2 * (C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJdiff_sq hCcz_pos.le) (sq_nonneg _)
      _ = (M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hCcz_pos.le]; ring
  let a2 : ℝ × ℝ → ℝ := fun z => -(fderiv ℝ u2_s z (Vnl1 z - Vnl2 z)) -
    fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z)
  have ha2_c : Continuous a2 := ((hu2_c1.clm_apply (hVnl1_c.sub hVnl2_c)).neg).sub (hW2_fd_c.clm_apply (hVnl1_c.sub hVnl2_c))
  have ha2_L2 : Integrable (fun z => (a2 z) ^ 2) volume ∧
      √(∫ z, (a2 z) ^ 2) ≤ (B_unif + M_We) * M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂)) := by
    have hpt : ∀ z, (a2 z) ^ 2 ≤ (B_unif + M_We) ^ 2 * ‖Vnl1 z - Vnl2 z‖ ^ 2 := fun z => by
      dsimp [a2]
      have hu2_1 : ‖fderiv ℝ u2_s z‖ ≤ B_unif := by simpa [norm_iteratedFDeriv_one] using hu2_bd 1 (by omega) z
      have h1 : |-(fderiv ℝ u2_s z (Vnl1 z - Vnl2 z)) - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z)| ≤
          (B_unif + M_We) * ‖Vnl1 z - Vnl2 z‖ := by
        have ha := abs_sub (-(fderiv ℝ u2_s z (Vnl1 z - Vnl2 z))) (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z))
        rw [abs_neg] at ha
        have hp1 : |fderiv ℝ u2_s z (Vnl1 z - Vnl2 z)| ≤ B_unif * ‖Vnl1 z - Vnl2 z‖ := by
          rw [← Real.norm_eq_abs]; exact ((fderiv ℝ u2_s z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hu2_1 (norm_nonneg _))
        have hp2 : |fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z)| ≤ M_We * ‖Vnl1 z - Vnl2 z‖ := by
          rw [← Real.norm_eq_abs]; exact ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hW2_fd_bd z) (norm_nonneg _))
        linarith
      rw [← sq_abs]
      calc |-(fderiv ℝ u2_s z (Vnl1 z - Vnl2 z)) - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z (Vnl1 z - Vnl2 z)| ^ 2
          ≤ ((B_unif + M_We) * ‖Vnl1 z - Vnl2 z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (B_unif + M_We) ^ 2 * ‖Vnl1 z - Vnl2 z‖ ^ 2 := by ring
    have hint : Integrable (fun z => (a2 z) ^ 2) volume :=
      (hVnl_diff_L2.1.const_mul _).mono' (ha2_c.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, Real.sqrt_le_iff.mpr ⟨by positivity, (integral_mono hint (hVnl_diff_L2.1.const_mul _) hpt).trans ?_⟩⟩
    rw [integral_const_mul]
    have hsq : ∫ z, ‖Vnl1 z - Vnl2 z‖ ^ 2 ≤ (M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂))) ^ 2 := by
      rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hVnl_diff_L2.2 2
    calc (B_unif + M_We) ^ 2 * ∫ z, ‖Vnl1 z - Vnl2 z‖ ^ 2
        ≤ (B_unif + M_We) ^ 2 * (M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = ((B_unif + M_We) * M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂))) ^ 2 := by ring
  let a3 : ℝ × ℝ → ℝ := fun z =>
    -((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z) (Vnl1 z))
  have ha3_c : Continuous a3 := ((hW1_fd_c.sub hW2_fd_c).clm_apply hVnl1_c).neg
  have ha3_L2 : Integrable (fun z => (a3 z) ^ 2) volume ∧ √(∫ z, (a3 z) ^ 2) ≤ 2 * M_We * (M_nu * √C_cz * M_unif) * (ε₁ + ε₂) := by
    have hW_diff : ∀ z, ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z -
        fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z‖ ≤ 2 * (ε₁ + ε₂) * M_We := fun z => by
      calc ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z‖
          = ‖(fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z - fderiv ℝ W_s z) -
              (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z - fderiv ℝ W_s z)‖ := by abel_nf
        _ ≤ ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z - fderiv ℝ W_s z‖ +
            ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z - fderiv ℝ W_s z‖ := norm_sub_le _ _
        _ ≤ 2 * ε₁ * M_We + 2 * ε₂ * M_We := add_le_add
            (fderiv_mollifyAux_sub_self_le ϱ hε₁ hMWe hW_sm hW_bd z)
            (fderiv_mollifyAux_sub_self_le ϱ hε₂ hMWe hW_sm hW_bd z)
        _ = 2 * (ε₁ + ε₂) * M_We := by ring
    have hJu1_L2 : Integrable (fun z => (Ju1 z) ^ 2) volume ∧ ∫ z, (Ju1 z) ^ 2 ≤ M_unif ^ 2 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using hJu1_H3.2 0 (Nat.zero_le _)
    obtain ⟨hV1_CZ_int, hV1_CZ_le⟩ := hCZ d Ju1 hd0 (hJu1_sm.of_le (by simp))
      ⟨B_unif, fun q => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu1_bd4 0 (Nat.zero_le _) q,
        by simpa [norm_iteratedFDeriv_one] using hJu1_bd4 1 (by omega) q⟩⟩ hJu1_L2.1
    have hVnl1_L2_int : Integrable (fun z => ‖Vnl1 z‖ ^ 2) volume := by
      have heq : (fun z => ‖Vnl1 z‖ ^ 2) = fun z => ν_s ^ 2 * ‖Kd ϱ d Ju1 z‖ ^ 2 := funext fun z => by
        dsimp [Vnl1, Ju1]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq]; exact hV1_CZ_int.const_mul _
    have hVnl1_L2_le : ∫ z, ‖Vnl1 z‖ ^ 2 ≤ (M_nu * √C_cz * M_unif) ^ 2 := by
      have heq : (fun z => ‖Vnl1 z‖ ^ 2) = fun z => ν_s ^ 2 * ‖Kd ϱ d Ju1 z‖ ^ 2 := funext fun z => by
        dsimp [Vnl1, Ju1]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [heq, integral_const_mul]
      have hnu2 : ν_s ^ 2 ≤ M_nu ^ 2 := by rw [← sq_abs ν_s]; exact pow_le_pow_left₀ (abs_nonneg _) hν_bd 2
      calc ν_s ^ 2 * ∫ z, ‖Kd ϱ d Ju1 z‖ ^ 2
          ≤ M_nu ^ 2 * (C_cz * ∫ z, (Ju1 z) ^ 2) := mul_le_mul hnu2 hV1_CZ_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
        _ ≤ M_nu ^ 2 * (C_cz * M_unif ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJu1_L2.2 hCcz_pos.le) (sq_nonneg _)
        _ = (M_nu * √C_cz * M_unif) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hCcz_pos.le]; ring
    have hpt : ∀ z, (a3 z) ^ 2 ≤ (2 * (ε₁ + ε₂) * M_We) ^ 2 * ‖Vnl1 z‖ ^ 2 := fun z => by
      dsimp [a3]; rw [neg_sq, ← sq_abs]
      have h1 : |(fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z) (Vnl1 z)| ≤ (2 * (ε₁ + ε₂) * M_We) * ‖Vnl1 z‖ := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hW_diff z) (norm_nonneg _))
      calc |(fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ W_s) z -
            fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ W_s) z) (Vnl1 z)| ^ 2
          ≤ ((2 * (ε₁ + ε₂) * M_We) * ‖Vnl1 z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (2 * (ε₁ + ε₂) * M_We) ^ 2 * ‖Vnl1 z‖ ^ 2 := by ring
    have hint : Integrable (fun z => (a3 z) ^ 2) volume :=
      (hVnl1_L2_int.const_mul _).mono' (ha3_c.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, Real.sqrt_le_iff.mpr ⟨by positivity, (integral_mono hint (hVnl1_L2_int.const_mul _) hpt).trans ?_⟩⟩
    rw [integral_const_mul]
    calc (2 * (ε₁ + ε₂) * M_We) ^ 2 * ∫ z, ‖Vnl1 z‖ ^ 2
        ≤ (2 * (ε₁ + ε₂) * M_We) ^ 2 * (M_nu * √C_cz * M_unif) ^ 2 := mul_le_mul_of_nonneg_left hVnl1_L2_le (sq_nonneg _)
      _ = (2 * M_We * (M_nu * √C_cz * M_unif) * (ε₁ + ε₂)) ^ 2 := by ring
  let a4 : ℝ × ℝ → ℝ := fun z => SQG.FinishAux.mollifyAux ϱ ε₁ F_s z - SQG.FinishAux.mollifyAux ϱ ε₂ F_s z
  have ha4_c : Continuous a4 := hF1_c.sub hF2_c
  have ha4_L2 : Integrable (fun z => (a4 z) ^ 2) volume ∧ √(∫ z, (a4 z) ^ 2) ≤ 2 * M_Fsrc * (ε₁ + ε₂) := by
    have hF'_L2 : Integrable (fun z => ‖fderiv ℝ F_s z‖ ^ 2) volume ∧ ∫ z, ‖fderiv ℝ F_s z‖ ^ 2 ≤ M_Fsrc ^ 2 := by
      simpa [norm_iteratedFDeriv_one] using hF_H1.2 1 le_rfl
    obtain ⟨h1_int, h1_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₁ hMFsrc hF_sm hF_bd hF'_L2.1
    obtain ⟨h2_int, h2_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₂ hMFsrc hF_sm hF_bd hF'_L2.1
    have hc1 : Continuous (fun z => SQG.FinishAux.mollifyAux ϱ ε₁ F_s z - F_s z) := hF1_c.sub hF_sm.continuous
    have hc2 : Continuous (fun z => -(SQG.FinishAux.mollifyAux ϱ ε₂ F_s z - F_s z)) := (hF2_c.sub hF_sm.continuous).neg
    have htri := L2_add_sqrt_le hc1.aestronglyMeasurable hc2.aestronglyMeasurable h1_int (by simpa only [neg_sq] using h2_int)
    have ha4_eq : a4 = fun z => (SQG.FinishAux.mollifyAux ϱ ε₁ F_s z - F_s z) + (-(SQG.FinishAux.mollifyAux ϱ ε₂ F_s z - F_s z)) :=
      funext fun z => by dsimp [a4]; ring
    rw [ha4_eq]
    refine ⟨htri.1, htri.2.trans ?_⟩
    have hs1 : √(∫ z, (SQG.FinishAux.mollifyAux ϱ ε₁ F_s z - F_s z) ^ 2) ≤ 2 * ε₁ * M_Fsrc :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1_le.trans (by
        calc (2 * ε₁) ^ 2 * ∫ z, ‖fderiv ℝ F_s z‖ ^ 2 ≤ (2 * ε₁) ^ 2 * M_Fsrc ^ 2 := mul_le_mul_of_nonneg_left hF'_L2.2 (sq_nonneg _)
          _ = (2 * ε₁ * M_Fsrc) ^ 2 := by ring)⟩
    have hs2 : √(∫ z, (-(SQG.FinishAux.mollifyAux ϱ ε₂ F_s z - F_s z)) ^ 2) ≤ 2 * ε₂ * M_Fsrc := by
      simp only [neg_sq]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2_le.trans (by
        calc (2 * ε₂) ^ 2 * ∫ z, ‖fderiv ℝ F_s z‖ ^ 2 ≤ (2 * ε₂) ^ 2 * M_Fsrc ^ 2 := mul_le_mul_of_nonneg_left hF'_L2.2 (sq_nonneg _)
          _ = (2 * ε₂ * M_Fsrc) ^ 2 := by ring)⟩
    linarith
  have h12 := L2_add_sqrt_le ha1_c.aestronglyMeasurable ha2_c.aestronglyMeasurable ha1_L2.1 ha2_L2.1
  have h123 := L2_add_sqrt_le (ha1_c.add ha2_c).aestronglyMeasurable ha3_c.aestronglyMeasurable h12.1 ha3_L2.1
  have h1234 := L2_add_sqrt_le ((ha1_c.add ha2_c).add ha3_c).aestronglyMeasurable ha4_c.aestronglyMeasurable h123.1 ha4_L2.1
  dsimp only [Pi.add_apply] at h123 h1234
  have hgeq : g_s = fun z => ((a1 z + a2 z) + a3 z) + a4 z := funext fun z => by dsimp only [g_s, a1, a2, a3, a4]; ring
  rw [hgeq]
  refine ⟨h1234.1, ?_⟩
  calc √(∫ z, (((a1 z + a2 z) + a3 z) + a4 z) ^ 2)
      ≤ √(∫ z, (a1 z) ^ 2) + √(∫ z, (a2 z) ^ 2) + √(∫ z, (a3 z) ^ 2) + √(∫ z, (a4 z) ^ 2) := by
        linarith [h12.2, h123.2, h1234.2]
    _ ≤ M_Vbg * M_unif * (ε₁ + ε₂) +
        (B_unif + M_We) * M_nu * √C_cz * (√(∫ z, (u1_s z - u2_s z) ^ 2) + 2 * M_unif * (ε₁ + ε₂)) +
        2 * M_We * (M_nu * √C_cz * M_unif) * (ε₁ + ε₂) + 2 * M_Fsrc * (ε₁ + ε₂) := by
        linarith [ha1_L2.2, ha2_L2.2, ha3_L2.2, ha4_L2.2]
    _ = (B_unif + M_We) * M_nu * √C_cz * √(∫ z, (u1_s z - u2_s z) ^ 2) + B_err * (ε₁ + ε₂) := by
        dsimp only [B_err]; ring

/-- Generic `L²` Gronwall on `Icc 0 t0` when `√(∫ (g s)²) ≤ L_g * √(∫ (v s)²) + E_g`! -/
private lemma transport_L2_gronwall_linear_rhs (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 M_chi B_V B_v M_v B_g M_g_crude L_g E_g C_end : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    (hMchi : 0 ≤ M_chi) (hBV : 0 ≤ B_V) (hBv : 0 ≤ B_v) (hMv : 0 ≤ M_v)
    (hBg : 0 ≤ B_g) (hMg : 0 ≤ M_g_crude) (hLg : 0 ≤ L_g) (hEg : 0 ≤ E_g) (hCend : 0 ≤ C_end)
    (hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi)
    {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 1 (V_bd s))
    (hV_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bd a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hV_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, ‖V_bd s z‖ ≤ B_V)
    (hV_bd1 : ∀ s ∈ Icc 0 t0, ∀ z, ‖fderiv ℝ (V_bd s) z‖ ≤ B_V)
    {v g : ℝ → ℝ × ℝ → ℝ}
    (hv_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hv_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (v a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hv_bd : ∀ s ∈ Icc 0 t0, ∀ z, |v s z| ≤ B_v ∧ ‖fderiv ℝ (v s) z‖ ≤ B_v)
    (hv_H1 : ∀ s ∈ Icc 0 t0, HkPlaneLe 1 (v s) M_v)
    (hv_end : √(∫ z, (v t0 z) ^ 2) ≤ C_end)
    (hg_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hg_bd : ∀ s ∈ Icc 0 t0, ∀ z, |g s z| ≤ B_g)
    (hg_L2_crude : ∀ s ∈ Icc 0 t0, Integrable (fun z => (g s z) ^ 2) volume ∧ ∫ z, (g s z) ^ 2 ≤ M_g_crude ^ 2)
    (hg_L2_tight : ∀ s ∈ Icc 0 t0, Integrable (fun z => (g s z) ^ 2) volume ∧
      √(∫ z, (g s z) ^ 2) ≤ L_g * √(∫ z, (v s z) ^ 2) + E_g)
    (hpde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => v σ z)
        (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z) (Icc 0 t0) s) :
    ∀ t ∈ Icc 0 t0, √(∫ z, (v t z) ^ 2) ≤ (C_end + t0 * E_g) * exp ((M_chi + B_V + L_g) * t0) := by
  obtain ⟨hE_c, hE_id⟩ := weighted_transport_L2_energy ϱ hold ht0_pos ht0_le le_rfl ht0_pos.le le_rfl
    hBV hBv hMv hBg hMg (w := fun _ => (1 : ℝ)) (w' := fun _ => (0 : ℝ))
    (fun s _ => hasDerivWithinAt_const s (Icc 0 t0) (1 : ℝ)) continuousOn_const
    hV_sm hV_c0 hV_bd0 hV_bd1 hv_c0 hv_c1 hv_bd hv_H1 hg_c0 hg_bd hg_L2_crude hpde
  let N : ℝ → ℝ := fun s => √(∫ z, (v s z) ^ 2)
  have hN_c : ContinuousOn N (Icc 0 t0) := ContinuousOn.sqrt (by simpa only [one_mul] using hE_c)
  have hsq_ineq : ∀ t ∈ Icc 0 t0,
      (N t) ^ 2 ≤ (N t0) ^ 2 + 2 * ∫ s in t..t0, N s * ((M_chi + B_V + L_g) * N s + E_g) := by
    intro t ht
    obtain ⟨hR_ii, hE_eq⟩ := hE_id t ht
    have hNt_sq : (N t) ^ 2 = ∫ z, (v t z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hNt0_sq : (N t0) ^ 2 = ∫ z, (v t0 z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hpt : ∀ s ∈ Icc t t0,
        -((0 + 2 * Frame.chi M F s * 1) * (∫ z, (v s z) ^ 2) +
          1 * (∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
          2 * 1 * (∫ z, v s z * g s z)) ≤ 2 * N s * ((M_chi + B_V + L_g) * N s + E_g) := by
      intro s hs
      have hs0 : s ∈ Icc 0 t0 := ⟨ht.1.trans hs.1, hs.2⟩
      have hv_L2 : Integrable (fun z => (v s z) ^ 2) volume := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using ((hv_H1 s hs0).2 0 (Nat.zero_le _)).1
      have hdiv_le : ∀ z, |partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z| ≤ 2 * B_V := fun z => by
        have hx : |partialX (fun q => (V_bd s q).1) z| ≤ B_V := by
          have h : HasFDerivAt (fun q => (V_bd s q).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ (V_bd s) z)) z :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z ((hV_sm s hs0).differentiable one_ne_zero z).hasFDerivAt
          have hfst1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_fst_le w
          have hn : ‖fderiv ℝ (fun q => (V_bd s q).1) z‖ ≤ B_V := by
            rw [h.fderiv]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul_of_nonneg_right hfst1 (norm_nonneg _)).trans
                (by rw [one_mul]; exact hV_bd1 s hs0 z))
          have hp : |fderiv ℝ (fun q => (V_bd s q).1) z (1, 0)| ≤ ‖fderiv ℝ (fun q => (V_bd s q).1) z‖ := by
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ (fun q => (V_bd s q).1) z).le_opNorm (1, 0)).trans (by simp [Prod.norm_def])
          exact hp.trans hn
        have hy : |partialY (fun q => (V_bd s q).2) z| ≤ B_V := by
          have h : HasFDerivAt (fun q => (V_bd s q).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (V_bd s) z)) z :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z ((hV_sm s hs0).differentiable one_ne_zero z).hasFDerivAt
          have hsnd1 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_snd_le w
          have hn : ‖fderiv ℝ (fun q => (V_bd s q).2) z‖ ≤ B_V := by
            rw [h.fderiv]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul_of_nonneg_right hsnd1 (norm_nonneg _)).trans
                (by rw [one_mul]; exact hV_bd1 s hs0 z))
          have hp : |fderiv ℝ (fun q => (V_bd s q).2) z (0, 1)| ≤ ‖fderiv ℝ (fun q => (V_bd s q).2) z‖ := by
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ (fun q => (V_bd s q).2) z).le_opNorm (0, 1)).trans (by simp [Prod.norm_def])
          exact hp.trans hn
        exact (abs_add_le _ _).trans (by linarith)
      have hdiv_int : |∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2| ≤
          2 * B_V * ∫ z, (v s z) ^ 2 := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom := hv_L2.const_mul (2 * B_V)
        have hc_div : Continuous (fun z => partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) :=
          (contDiff_partialX (n := 0) ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm s hs0))).continuous.add
            (contDiff_partialY (n := 0) ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm s hs0))).continuous
        have hint_n : Integrable (fun z => ‖(partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2‖) volume :=
          hdom.mono' ((hc_div.mul ((hv_H1 s hs0).1.continuous.pow 2)).norm).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
              exact mul_le_mul_of_nonneg_right (hdiv_le z) (sq_nonneg _))
        calc ∫ z, ‖(partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2‖
            ≤ ∫ z, (2 * B_V) * (v s z) ^ 2 := integral_mono hint_n hdom fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
              exact mul_le_mul_of_nonneg_right (hdiv_le z) (sq_nonneg _)
          _ = 2 * B_V * ∫ z, (v s z) ^ 2 := integral_const_mul _ _
      have hg_s_c : Continuous (g s) :=
        hg_c0.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs0, mem_univ _⟩
      obtain ⟨hg_int, hg_sq⟩ := hg_L2_tight s hs0
      have hcs_vg : |∫ z, v s z * g s z| ≤ N s * (L_g * N s + E_g) :=
        (abs_integral_mul_le_L2 (hv_H1 s hs0).1.continuous.aestronglyMeasurable hg_s_c.aestronglyMeasurable hv_L2 hg_int).trans
          (mul_le_mul_of_nonneg_left hg_sq (Real.sqrt_nonneg _))
      have hNs_sq : (N s) ^ 2 = ∫ z, (v s z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hchi_term : -(2 * Frame.chi M F s * ∫ z, (v s z) ^ 2) ≤ 2 * M_chi * ∫ z, (v s z) ^ 2 := by
        have h1 := (neg_le_abs (Frame.chi M F s)).trans (hchi_bd s hs0)
        have h2 : 0 ≤ ∫ z, (v s z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        nlinarith
      have hdiv_term : -(∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) ≤
          2 * B_V * ∫ z, (v s z) ^ 2 := (neg_le_abs _).trans hdiv_int
      have hvg_term : -(2 * ∫ z, v s z * g s z) ≤ 2 * (N s * (L_g * N s + E_g)) := by
        linarith [neg_le_abs (∫ z, v s z * g s z)]
      rw [← hNs_sq] at hchi_term hdiv_term ⊢
      nlinarith
    have hU_ii : IntervalIntegrable (fun s => 2 * N s * ((M_chi + B_V + L_g) * N s + E_g)) volume t t0 :=
      (((continuousOn_const.mul hN_c).mul ((continuousOn_const.mul hN_c).add continuousOn_const)).mono
        (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hsub : (N t) ^ 2 - (N t0) ^ 2 = ∫ s in t..t0, -(
        (0 + 2 * Frame.chi M F s * 1) * (∫ z, (v s z) ^ 2) +
        1 * (∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
        2 * 1 * (∫ z, v s z * g s z)) := by
      rw [intervalIntegral.integral_neg, hNt_sq, hNt0_sq]
      dsimp only at hE_eq; rw [one_mul, one_mul] at hE_eq; linarith
    have hint_le := intervalIntegral.integral_mono_on ht.2 hR_ii.neg hU_ii hpt
    dsimp only [Pi.neg_apply] at hint_le
    rw [← hsub] at hint_le
    rw [← intervalIntegral.integral_const_mul]
    have heq_rhs : (fun s => 2 * (N s * ((M_chi + B_V + L_g) * N s + E_g))) =
        fun s => 2 * N s * ((M_chi + B_V + L_g) * N s + E_g) := funext fun s => by ring
    rw [heq_rhs]; linarith
  have hlin := sqrt_integral_gronwall_le ht0_pos.le (Real.sqrt_nonneg _) hN_c (fun _ _ => Real.sqrt_nonneg _)
    ((continuousOn_const.mul hN_c).add continuousOn_const)
    (fun s _ => add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hEg) hsq_ineq
  have hgron := linear_gronwall_Icc ht0_pos.le hCend (by linarith) hEg hN_c (fun _ _ => Real.sqrt_nonneg _) hv_end hlin
  intro t ht
  simpa only [sub_zero] using hgron t ht

/-- `L²` Gronwall stability between two mollified global solutions `u₁` (at `ε₁ > 0`) and
`u₂` (at `ε₂ > 0`), with constant `C_cauchy` **100% independent of `ε₁, ε₂`**! -/
private lemma mollified_diff_L2_bound (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 d M_chi M_Vbg M_nu M_We M_Fsrc M_uT M_unif B_unif C_cz C_K : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (hd : 2 ≤ d)
    (hMchi : 0 ≤ M_chi) (hMVbg : 0 ≤ M_Vbg) (hMnu : 0 ≤ M_nu) (hMWe : 0 ≤ M_We)
    (hMFsrc : 0 ≤ M_Fsrc) (hMuT : 0 ≤ M_uT) (hMunif : 0 ≤ M_unif) (hBunif : 0 ≤ B_unif)
    (hCcz_pos : 0 < C_cz) (hCK_pos : 0 < C_K)
    (hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi)
    (hCZ : ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d → ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) → Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧ ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C_cz * ∫ z, (u z) ^ 2)
    (hKd_Linf : ∀ {d B A : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ A → ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ 3 v →
      (∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i v z‖ ≤ B) → HkPlaneLe 2 v A → ∀ z, ‖Kd ϱ d v z‖ ≤ C_K * A)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ} {uT : ℝ × ℝ → ℝ}
    (hν_c : ContinuousOn ν (Icc 0 t0)) (hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (hVbg_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bg a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hVbg_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 2 (V_bg s))
    (hVbg_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (hWe_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W_e a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 2 (W_e s))
    (hWe_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hF_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hF_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 1 (F_src s))
    (hF_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 1, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc)
    (hF_H1 : ∀ s ∈ Icc 0 t0, HkPlaneLe 1 (F_src s) M_Fsrc)
    (huT_H1 : HkPlaneLe 1 uT M_uT) (huT_bd : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i uT z‖ ≤ B_unif + M_uT)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {u₁ u₂ : ℝ → ℝ × ℝ → ℝ}
    (hu1_t0 : u₁ t0 = SQG.FinishAux.mollifyAux ϱ ε₁ uT)
    (hu2_t0 : u₂ t0 = SQG.FinishAux.mollifyAux ϱ ε₂ uT)
    (hu1_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ 4 (u₁ t)) (hu2_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ 4 (u₂ t))
    (hu1_jc : ∀ r ≤ 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u₁ a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hu2_jc : ∀ r ≤ 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u₂ a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hu1_bd : ∀ t ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (u₁ t) z‖ ≤ B_unif)
    (hu2_bd : ∀ t ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (u₂ t) z‖ ≤ B_unif)
    (hu1_H3 : ∀ t ∈ Icc 0 t0, HkPlaneLe 3 (u₁ t) M_unif)
    (hu2_H3 : ∀ t ∈ Icc 0 t0, HkPlaneLe 3 (u₂ t) M_unif)
    (hu1_pde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε₁ (u₁ s)) q
      HasDerivWithinAt (fun σ => u₁ σ z)
        (-(fderiv ℝ (u₁ s) z (affFieldCLM M F s z + mollifyVec ϱ ε₁ (V_bg s) z + V_nl z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z (V_nl z) +
          SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z) (Icc 0 t0) s)
    (hu2_pde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε₂ (u₂ s)) q
      HasDerivWithinAt (fun σ => u₂ σ z)
        (-(fderiv ℝ (u₂ s) z (affFieldCLM M F s z + mollifyVec ϱ ε₂ (V_bg s) z + V_nl z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (V_nl z) +
          SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z) (Icc 0 t0) s) :
    let B_Vtot : ℝ := M_Vbg + 2 * M_nu * C_K * M_unif
    let A_rate : ℝ := M_chi + B_Vtot + (B_unif + M_We) * M_nu * √C_cz
    let B_err : ℝ := M_Vbg * M_unif + (B_unif + M_We) * (M_nu * √C_cz * (2 * M_unif)) +
      2 * M_We * (M_nu * √C_cz * M_unif) + 2 * M_Fsrc
    ∀ t ∈ Icc 0 t0,
      ∫ z, (u₁ t z - u₂ t z) ^ 2 ≤ ((2 * M_uT + t0 * B_err) * exp (A_rate * t0) * (ε₁ + ε₂)) ^ 2 := by
  intro B_Vtot A_rate B_err
  have hd0 : 0 < d := by linarith
  have hBVtot_nn : 0 ≤ B_Vtot := by dsimp [B_Vtot]; positivity
  have hArate_nn : 0 ≤ A_rate := by dsimp [A_rate]; positivity
  have hBerr_nn : 0 ≤ B_err := by dsimp [B_err]; positivity
  -- Mollification packages for `V_bg`, `W_e`, `F_src` at `ε₁` and `ε₂`!
  obtain ⟨hV1_sm, hV1_bd, hV1_N, hV1_err⟩ := mollifyVec_package ϱ hε₁ hMVbg hVbg_c hVbg_sm hVbg_bd
  obtain ⟨hV2_sm, hV2_bd, hV2_N, hV2_err⟩ := mollifyVec_package ϱ hε₂ hMVbg hVbg_c hVbg_sm hVbg_bd
  obtain ⟨_, _, _, hV1_jc0⟩ := hV1_N 0
  obtain ⟨_, _, _, hV2_jc0⟩ := hV2_N 0
  have hV1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => mollifyVec ϱ ε₁ (V_bg a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
      (hV1_jc0 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hV2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => mollifyVec ϱ ε₂ (V_bg a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
      (hV2_jc0 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hWe_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |W_e s z| ≤ M_We := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_bd s hs 0 (Nat.zero_le _) z
  have hF_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |F_src s z| ≤ M_Fsrc := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hF_bd s hs 0 (Nat.zero_le _) z
  obtain ⟨_, _, _, _, hW1_jc1⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₁ hMWe 1 hWe_c hWe_bd0
  obtain ⟨_, _, _, _, hW2_jc1⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₂ hMWe 1 hWe_c hWe_bd0
  obtain ⟨_, _, _, _, hF1_jc0⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₁ hMFsrc 0 hF_c hF_bd0
  obtain ⟨_, _, _, _, hF2_jc0⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₂ hMFsrc 0 hF_c hF_bd0
  have hW1_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e a.1)) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn (hW1_jc1 1 le_rfl)).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  have hW2_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e a.1)) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn (hW2_jc1 1 le_rfl)).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  have hF1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε₁ (F_src a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hF1_jc0 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hF2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε₂ (F_src a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hF2_jc0 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  -- Joint continuity of `u₁, u₂, ∇u₁, ∇u₂` and `J_{ε₁} u₁, J_{ε₂} u₂`!
  have hu1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u₁ a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hu1_jc 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hu2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u₂ a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hu2_jc 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hu1_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u₁ a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn (hu1_jc 1 le_rfl)).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  have hu2_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u₂ a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn (hu2_jc 1 le_rfl)).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  have hu1_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |u₁ s z| ≤ B_unif := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu1_bd s hs 0 (Nat.zero_le _) z
  have hu2_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |u₂ s z| ≤ B_unif := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu2_bd s hs 0 (Nat.zero_le _) z
  -- Properties of `J_{ε₁} u₁` and `J_{ε₂} u₂` and `V_nl_1`, `V_nl_2`!
  let Ju1 : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε₁ (u₁ s)
  let Ju2 : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε₂ (u₂ s)
  let Vnl1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => ν s • Kd ϱ d (Ju1 s) z
  let Vnl2 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => ν s • Kd ϱ d (Ju2 s) z
  let Vtot1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => mollifyVec ϱ ε₁ (V_bg s) z + Vnl1 s z
  obtain ⟨BJ1, hBJ1_nn, hJu1_sm, hJu1_bd_hi, hJu1_jc⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₁ hBunif 3 hu1_c0 hu1_bd0
  obtain ⟨BJ2, hBJ2_nn, hJu2_sm, hJu2_bd_hi, hJu2_jc⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε₂ hBunif 3 hu2_c0 hu2_bd0
  have hJu1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Ju1 a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hJu1_jc 0 (Nat.zero_le _))).congr fun a _ => by dsimp only [Ju1]; simp [iteratedFDeriv_zero_apply]
  have hJu2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Ju2 a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hJu2_jc 0 (Nat.zero_le _))).congr fun a _ => by dsimp only [Ju2]; simp [iteratedFDeriv_zero_apply]
  obtain ⟨_, _, hKd1_sm, _, hKd1_jc⟩ := Kd_joint_cont_and_Cm ϱ hd hBJ1_nn 1 hJu1_c0
    (fun s hs => (hJu1_sm s hs).of_le (by simp)) hJu1_bd_hi
  obtain ⟨_, _, _, _, hKd2_jc⟩ := Kd_joint_cont_and_Cm ϱ hd hBJ2_nn 1 hJu2_c0
    (fun s hs => (hJu2_sm s hs).of_le (by simp)) hJu2_bd_hi
  have hVnl1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vnl1 a.1 a.2) (Icc 0 t0 ×ˢ univ) := by
    have h0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (Ju1 a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
        (hKd1_jc 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
    exact (hν_c.comp continuousOn_fst fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1).smul h0
  have hVnl2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vnl2 a.1 a.2) (Icc 0 t0 ×ˢ univ) := by
    have h0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (Ju2 a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
        (hKd2_jc 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
    exact (hν_c.comp continuousOn_fst fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1).smul h0
  have hJu1_bd4 : ∀ s ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (Ju1 s) z‖ ≤ B_unif := fun s hs =>
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 4 hBunif (hu1_sm s hs) (hu1_bd s hs)).2
  have hJu2_bd4 : ∀ s ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (Ju2 s) z‖ ≤ B_unif := fun s hs =>
    (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 4 hBunif (hu2_sm s hs) (hu2_bd s hs)).2
  have hJu1_H3 : ∀ s ∈ Icc 0 t0, HkPlaneLe 3 (Ju1 s) M_unif := fun s hs =>
    mollifyAux_HkPlaneLe_of_HkPlaneLe ϱ hε₁ hBunif hMunif (fun i hi z => hu1_bd s hs i (by omega) z) (hu1_H3 s hs)
  have hJu2_H3 : ∀ s ∈ Icc 0 t0, HkPlaneLe 3 (Ju2 s) M_unif := fun s hs =>
    mollifyAux_HkPlaneLe_of_HkPlaneLe ϱ hε₂ hBunif hMunif (fun i hi z => hu2_bd s hs i (by omega) z) (hu2_H3 s hs)
  -- Uniform `C¹` bound `B_Vtot` on `Vtot1` (independent of `ε₁`!)
  have hVnl1_C1 : ∀ s ∈ Icc 0 t0, (∀ z, ‖Vnl1 s z‖ ≤ M_nu * C_K * M_unif) ∧
      (∀ z, ‖fderiv ℝ (Vnl1 s) z‖ ≤ 2 * M_nu * C_K * M_unif) := fun s hs => by
    obtain ⟨h0, h1⟩ := Kd_C1_of_H3 ϱ hCK_pos hKd_Linf hd hBunif hMunif
      ((hJu1_sm s hs).of_le (by simp)) (hJu1_bd4 s hs) (hJu1_H3 s hs)
    refine ⟨fun z => ?_, fun z => ?_⟩
    · dsimp [Vnl1]; rw [norm_smul, Real.norm_eq_abs]
      calc |ν s| * ‖Kd ϱ d (Ju1 s) z‖ ≤ M_nu * (C_K * M_unif) := mul_le_mul (hν_bd s hs) (h0 z) (norm_nonneg _) hMnu
        _ = M_nu * C_K * M_unif := by ring
    · change ‖fderiv ℝ (ν s • Kd ϱ d (Ju1 s)) z‖ ≤ _
      rw [fderiv_const_smul ((hKd1_sm s hs).differentiable (by norm_num) z), norm_smul, Real.norm_eq_abs]
      calc |ν s| * ‖fderiv ℝ (Kd ϱ d (Ju1 s)) z‖ ≤ M_nu * (2 * C_K * M_unif) :=
            mul_le_mul (hν_bd s hs) (h1 z) (norm_nonneg _) hMnu
        _ = 2 * M_nu * C_K * M_unif := by ring
  have hVnl2_C0 : ∀ s ∈ Icc 0 t0, ∀ z, ‖Vnl2 s z‖ ≤ M_nu * C_K * M_unif := fun s hs z => by
    obtain ⟨h0, _⟩ := Kd_C1_of_H3 ϱ hCK_pos hKd_Linf hd hBunif hMunif
      ((hJu2_sm s hs).of_le (by simp)) (hJu2_bd4 s hs) (hJu2_H3 s hs)
    dsimp [Vnl2]; rw [norm_smul, Real.norm_eq_abs]
    calc |ν s| * ‖Kd ϱ d (Ju2 s) z‖ ≤ M_nu * (C_K * M_unif) := mul_le_mul (hν_bd s hs) (h0 z) (norm_nonneg _) hMnu
      _ = M_nu * C_K * M_unif := by ring
  have hVtot1_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 1 (Vtot1 s) := fun s hs =>
    ((hV1_sm s hs).of_le (by simp)).add (ContDiff.const_smul (ν s) ((hKd1_sm s hs).of_le (by exact_mod_cast (by omega : 1 ≤ 1 + 1))))
  have hVtot1_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, ‖Vtot1 s z‖ ≤ B_Vtot := fun s hs z => by
    have h1 : ‖mollifyVec ϱ ε₁ (V_bg s) z‖ ≤ M_Vbg := by
      simpa [norm_iteratedFDeriv_zero] using hV1_bd s hs 0 (Nat.zero_le _) z
    have h2 := (hVnl1_C1 s hs).1 z
    refine (norm_add_le _ _).trans ?_
    dsimp [B_Vtot]; nlinarith [mul_nonneg hMnu (mul_nonneg hCK_pos.le hMunif)]
  have hVtot1_bd1 : ∀ s ∈ Icc 0 t0, ∀ z, ‖fderiv ℝ (Vtot1 s) z‖ ≤ B_Vtot := fun s hs z => by
    have h1 : ‖fderiv ℝ (mollifyVec ϱ ε₁ (V_bg s)) z‖ ≤ M_Vbg := by
      simpa [norm_iteratedFDeriv_one] using hV1_bd s hs 1 (by omega) z
    have hfd : fderiv ℝ (Vtot1 s) z = fderiv ℝ (mollifyVec ϱ ε₁ (V_bg s)) z + fderiv ℝ (Vnl1 s) z :=
      (((hV1_sm s hs).of_le (by simp)).differentiable one_ne_zero z |>.hasFDerivAt.add
        (((hKd1_sm s hs).of_le (by norm_num)).const_smul (ν s) |>.differentiable one_ne_zero z |>.hasFDerivAt)).fderiv
    rw [hfd]
    exact (norm_add_le _ _).trans (add_le_add h1 ((hVnl1_C1 s hs).2 z))
  -- Difference `Δu = u₁ - u₂` and RHS `g_diff`!
  let Δu : ℝ → ℝ × ℝ → ℝ := fun s z => u₁ s z - u₂ s z
  let g_diff : ℝ → ℝ × ℝ → ℝ := fun s z =>
    -(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)) -
    fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z) -
    (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z) (Vnl1 s z) -
    fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z - Vnl2 s z) +
    (SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z - SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z)
  have hΔu_pde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => Δu σ z)
        (-(fderiv ℝ (Δu s) z (affFieldCLM M F s z + Vtot1 s z)) + g_diff s z) (Icc 0 t0) s := by
    intro s hs z
    have hsub := (hu1_pde s hs z).sub (hu2_pde s hs z)
    have hfd_sub : fderiv ℝ (Δu s) z = fderiv ℝ (u₁ s) z - fderiv ℝ (u₂ s) z :=
      ((hu1_sm s hs).differentiable (by norm_num) z |>.hasFDerivAt.sub
        ((hu2_sm s hs).differentiable (by norm_num) z |>.hasFDerivAt)).fderiv
    have heq :
        (-(fderiv ℝ (u₁ s) z (affFieldCLM M F s z + mollifyVec ϱ ε₁ (V_bg s) z + Vnl1 s z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z (Vnl1 s z) + SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z) -
        (-(fderiv ℝ (u₂ s) z (affFieldCLM M F s z + mollifyVec ϱ ε₂ (V_bg s) z + Vnl2 s z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl2 s z) + SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z) =
        -(fderiv ℝ (Δu s) z (affFieldCLM M F s z + Vtot1 s z)) + g_diff s z := by
      dsimp only [Vtot1, g_diff]
      rw [hfd_sub]
      change _ = -((fderiv ℝ (u₁ s) z (affFieldCLM M F s z + (mollifyVec ϱ ε₁ (V_bg s) z + Vnl1 s z))) -
        (fderiv ℝ (u₂ s) z (affFieldCLM M F s z + (mollifyVec ϱ ε₁ (V_bg s) z + Vnl1 s z)))) +
        (-(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)) -
          fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z) -
          (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z (Vnl1 s z) -
            fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z - Vnl2 s z) +
          (SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z - SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z))
      simp only [map_add, map_sub]; ring
    rwa [heq] at hsub
  -- Continuity, pointwise bound, and `L²` bound for `g_diff`!
  have hg_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g_diff a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((((hu2_c1.clm_apply (hV1_c0.sub hV2_c0)).neg.sub (hu2_c1.clm_apply (hVnl1_c0.sub hVnl2_c0))).sub
      ((hW1_fd_c.sub hW2_fd_c).clm_apply hVnl1_c0)).sub
      (hW2_fd_c.clm_apply (hVnl1_c0.sub hVnl2_c0))).add (hF1_c0.sub hF2_c0)
  let B_g : ℝ := B_unif * (2 * M_Vbg) + (B_unif + M_We) * (2 * M_nu * C_K * M_unif) +
    (2 * M_We) * (M_nu * C_K * M_unif) + 2 * M_Fsrc
  have hBg_nn : 0 ≤ B_g := by dsimp [B_g]; positivity
  have hW1_fd_bd : ∀ s ∈ Icc 0 t0, ∀ z, ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z‖ ≤ M_We := fun s hs z => by
    simpa [norm_iteratedFDeriv_one] using
      (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 2 hMWe (hWe_sm s hs) (hWe_bd s hs)).2 1 (by omega) z
  have hW2_fd_bd : ∀ s ∈ Icc 0 t0, ∀ z, ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z‖ ≤ M_We := fun s hs z => by
    simpa [norm_iteratedFDeriv_one] using
      (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 2 hMWe (hWe_sm s hs) (hWe_bd s hs)).2 1 (by omega) z
  have hg_bd : ∀ s ∈ Icc 0 t0, ∀ z, |g_diff s z| ≤ B_g := fun s hs z => by
    have hV1_0 : ‖mollifyVec ϱ ε₁ (V_bg s) z‖ ≤ M_Vbg := by
      simpa [norm_iteratedFDeriv_zero] using hV1_bd s hs 0 (Nat.zero_le _) z
    have hV2_0 : ‖mollifyVec ϱ ε₂ (V_bg s) z‖ ≤ M_Vbg := by
      simpa [norm_iteratedFDeriv_zero] using hV2_bd s hs 0 (Nat.zero_le _) z
    have hF1_0 : |SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z| ≤ M_Fsrc := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₁ 1 hMFsrc (hF_sm s hs) (hF_bd s hs)).2 0 (Nat.zero_le _) z
    have hF2_0 : |SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z| ≤ M_Fsrc := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε₂ 1 hMFsrc (hF_sm s hs) (hF_bd s hs)).2 0 (Nat.zero_le _) z
    have hu2_1 : ‖fderiv ℝ (u₂ s) z‖ ≤ B_unif := by
      simpa [norm_iteratedFDeriv_one] using hu2_bd s hs 1 (by omega) z
    have ht1 : |fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)| ≤ B_unif * (2 * M_Vbg) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (u₂ s) z).le_opNorm _).trans
        (mul_le_mul hu2_1 ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hBunif)
    have hVnl_diff : ‖Vnl1 s z - Vnl2 s z‖ ≤ 2 * M_nu * C_K * M_unif :=
      (norm_sub_le _ _).trans (by linarith [(hVnl1_C1 s hs).1 z, hVnl2_C0 s hs z])
    have ht2 : |fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z)| ≤ B_unif * (2 * M_nu * C_K * M_unif) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (u₂ s) z).le_opNorm _).trans (mul_le_mul hu2_1 hVnl_diff (norm_nonneg _) hBunif)
    have ht3 : |(fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z -
        fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z) (Vnl1 s z)| ≤ (2 * M_We) * (M_nu * C_K * M_unif) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z -
        fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z).le_opNorm _).trans
        (mul_le_mul ((norm_sub_le _ _).trans (by linarith [hW1_fd_bd s hs z, hW2_fd_bd s hs z]))
          ((hVnl1_C1 s hs).1 z) (norm_nonneg _) (by linarith))
    have ht4 : |fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z - Vnl2 s z)| ≤ M_We * (2 * M_nu * C_K * M_unif) := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z).le_opNorm _).trans
        (mul_le_mul (hW2_fd_bd s hs z) hVnl_diff (norm_nonneg _) hMWe)
    have ht5 : |SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z - SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z| ≤ 2 * M_Fsrc :=
      (abs_sub _ _).trans (by linarith)
    dsimp only [g_diff, B_g]
    have htri := abs_add_le
      (-(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)) -
        fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z) -
        (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z) (Vnl1 s z) -
        fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z - Vnl2 s z))
      (SQG.FinishAux.mollifyAux ϱ ε₁ (F_src s) z - SQG.FinishAux.mollifyAux ϱ ε₂ (F_src s) z)
    have htri2 := abs_sub
      (-(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)) -
        fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z) -
        (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z) (Vnl1 s z))
      (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z (Vnl1 s z - Vnl2 s z))
    have htri3 := abs_sub
      (-(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)) -
        fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z))
      ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₁ (W_e s)) z - fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε₂ (W_e s)) z) (Vnl1 s z))
    have htri4 := abs_sub
      (-(fderiv ℝ (u₂ s) z (mollifyVec ϱ ε₁ (V_bg s) z - mollifyVec ϱ ε₂ (V_bg s) z)))
      (fderiv ℝ (u₂ s) z (Vnl1 s z - Vnl2 s z))
    rw [abs_neg] at htri4
    linarith
  -- Quantitative `L²` bound on `g_diff s` via `mollified_diff_g_L2`!
  have hg_L2_tight : ∀ s ∈ Icc 0 t0,
      Integrable (fun z => (g_diff s z) ^ 2) volume ∧
      √(∫ z, (g_diff s z) ^ 2) ≤ (B_unif + M_We) * M_nu * √C_cz * √(∫ z, (Δu s z) ^ 2) + B_err * (ε₁ + ε₂) := fun s hs =>
    mollified_diff_g_L2 ϱ hd hMVbg hMnu hMWe hMFsrc hMunif hBunif hCcz_pos hε₁ hε₂ hCZ (hν_bd s hs)
      (hV1_sm s hs) (hV2_sm s hs) (hV1_err s hs) (hV2_err s hs) (hWe_sm s hs) (hWe_bd s hs)
      (hW2_fd_bd s hs) (hF_sm s hs) (hF_bd s hs) (hF_H1 s hs)
      (hu1_sm s hs) (hu2_sm s hs) (hu1_bd s hs) (hu2_bd s hs) (hu1_H3 s hs) (hu2_H3 s hs)
      (hJu1_sm s hs) (hJu2_sm s hs)
  -- Uniform crude `L²` bound `M_g_crude` for `weighted_transport_L2_energy`!
  let M_g_crude : ℝ := (B_unif + M_We) * M_nu * √C_cz * (2 * M_unif) + B_err * (ε₁ + ε₂)
  have hMg_crude_nn : 0 ≤ M_g_crude := by dsimp [M_g_crude]; positivity
  have hg_L2_crude : ∀ s ∈ Icc 0 t0, Integrable (fun z => (g_diff s z) ^ 2) volume ∧ ∫ z, (g_diff s z) ^ 2 ≤ M_g_crude ^ 2 := fun s hs => by
    obtain ⟨hint, hsq⟩ := hg_L2_tight s hs
    have hΔ_le : √(∫ z, (Δu s z) ^ 2) ≤ 2 * M_unif := by
      have h1 : Integrable (fun z => (u₁ s z) ^ 2) volume ∧ ∫ z, (u₁ s z) ^ 2 ≤ M_unif ^ 2 := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hu1_H3 s hs).2 0 (Nat.zero_le _)
      have h2 : Integrable (fun z => (u₂ s z) ^ 2) volume ∧ ∫ z, (u₂ s z) ^ 2 ≤ M_unif ^ 2 := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hu2_H3 s hs).2 0 (Nat.zero_le _)
      have htri := L2_add_sqrt_le (hu1_sm s hs).continuous.aestronglyMeasurable
        (continuous_neg.comp (hu2_sm s hs).continuous).aestronglyMeasurable h1.1
        (by simpa only [Function.comp_apply, neg_sq] using h2.1)
      have htri2 : √(∫ z, (u₁ s z + -u₂ s z) ^ 2) ≤ √(∫ z, (u₁ s z) ^ 2) + √(∫ z, (-u₂ s z) ^ 2) := htri.2
      have heq : (fun z => (Δu s z) ^ 2) = fun z => (u₁ s z + -u₂ s z) ^ 2 := funext fun z => by dsimp [Δu]; ring
      rw [heq]
      have hs1 : √(∫ z, (u₁ s z) ^ 2) ≤ M_unif := Real.sqrt_le_iff.mpr ⟨hMunif, h1.2⟩
      have hs2 : √(∫ z, (-u₂ s z) ^ 2) ≤ M_unif := by simpa only [neg_sq] using Real.sqrt_le_iff.mpr ⟨hMunif, h2.2⟩
      linarith [htri2]
    refine ⟨hint, ?_⟩
    rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hΔ_le (by positivity)) le_rfl)) 2
  -- Terminal `L²` bound `√(∫ (Δu t0)²) ≤ 2 * M_uT * (ε₁ + ε₂)`!
  have hterm_le : √(∫ z, (Δu t0 z) ^ 2) ≤ 2 * M_uT * (ε₁ + ε₂) := by
    have huT'_L2 : Integrable (fun z => ‖fderiv ℝ uT z‖ ^ 2) volume ∧ ∫ z, ‖fderiv ℝ uT z‖ ^ 2 ≤ M_uT ^ 2 := by
      simpa [norm_iteratedFDeriv_one] using huT_H1.2 1 le_rfl
    obtain ⟨h1_int, h1_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₁ (add_nonneg hBunif hMuT) huT_H1.1 huT_bd huT'_L2.1
    obtain ⟨h2_int, h2_le⟩ := mollifyAux_sub_self_L2_le ϱ hε₂ (add_nonneg hBunif hMuT) huT_H1.1 huT_bd huT'_L2.1
    obtain ⟨_, _, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    have huT_bd0 : ∀ z, |uT z| ≤ B_unif + M_uT := fun z => by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using huT_bd 0 (Nat.zero_le _) z
    have hc1 : Continuous (fun z => SQG.FinishAux.mollifyAux ϱ ε₁ uT z - uT z) :=
      (hsm_bd hε₁ (add_nonneg hBunif hMuT) huT_H1.1.continuous huT_bd0).1.continuous.sub huT_H1.1.continuous
    have hc2 : Continuous (fun z => -(SQG.FinishAux.mollifyAux ϱ ε₂ uT z - uT z)) :=
      ((hsm_bd hε₂ (add_nonneg hBunif hMuT) huT_H1.1.continuous huT_bd0).1.continuous.sub huT_H1.1.continuous).neg
    have htri := L2_add_sqrt_le hc1.aestronglyMeasurable hc2.aestronglyMeasurable h1_int (by simpa only [neg_sq] using h2_int)
    have heq : (fun z => (Δu t0 z) ^ 2) = fun z => ((SQG.FinishAux.mollifyAux ϱ ε₁ uT z - uT z) +
        (-(SQG.FinishAux.mollifyAux ϱ ε₂ uT z - uT z))) ^ 2 := funext fun z => by
      dsimp [Δu]; rw [hu1_t0, hu2_t0]; ring
    rw [heq]
    have hs1 : √(∫ z, (SQG.FinishAux.mollifyAux ϱ ε₁ uT z - uT z) ^ 2) ≤ 2 * ε₁ * M_uT :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1_le.trans (by
        calc (2 * ε₁) ^ 2 * ∫ z, ‖fderiv ℝ uT z‖ ^ 2 ≤ (2 * ε₁) ^ 2 * M_uT ^ 2 := mul_le_mul_of_nonneg_left huT'_L2.2 (sq_nonneg _)
          _ = (2 * ε₁ * M_uT) ^ 2 := by ring)⟩
    have hs2 : √(∫ z, (-(SQG.FinishAux.mollifyAux ϱ ε₂ uT z - uT z)) ^ 2) ≤ 2 * ε₂ * M_uT := by
      simp only [neg_sq]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2_le.trans (by
        calc (2 * ε₂) ^ 2 * ∫ z, ‖fderiv ℝ uT z‖ ^ 2 ≤ (2 * ε₂) ^ 2 * M_uT ^ 2 := mul_le_mul_of_nonneg_left huT'_L2.2 (sq_nonneg _)
          _ = (2 * ε₂ * M_uT) ^ 2 := by ring)⟩
    linarith [htri.2]
  -- Apply `weighted_transport_L2_energy` (`w ≡ 1`) + `sqrt_integral_gronwall_le` + `linear_gronwall_Icc`!
  have hΔu_H1 : ∀ s ∈ Icc 0 t0, HkPlaneLe 1 (Δu s) (2 * (M_unif + M_unif)) := fun s hs =>
    HkPlaneLe_sub hMunif hMunif (HkPlaneLe_mono_order (hu1_H3 s hs) (by omega)) (HkPlaneLe_mono_order (hu2_H3 s hs) (by omega))
  have hΔu_bd : ∀ s ∈ Icc 0 t0, ∀ z, |Δu s z| ≤ 2 * B_unif ∧ ‖fderiv ℝ (Δu s) z‖ ≤ 2 * B_unif := fun s hs z => by
    refine ⟨(abs_sub _ _).trans (by linarith [hu1_bd0 s hs z, hu2_bd0 s hs z]), ?_⟩
    have hfd : fderiv ℝ (Δu s) z = fderiv ℝ (u₁ s) z - fderiv ℝ (u₂ s) z :=
      ((hu1_sm s hs).differentiable (by norm_num) z |>.hasFDerivAt.sub
        ((hu2_sm s hs).differentiable (by norm_num) z |>.hasFDerivAt)).fderiv
    rw [hfd]
    have h1 : ‖fderiv ℝ (u₁ s) z‖ ≤ B_unif := by simpa [norm_iteratedFDeriv_one] using hu1_bd s hs 1 (by omega) z
    have h2 : ‖fderiv ℝ (u₂ s) z‖ ≤ B_unif := by simpa [norm_iteratedFDeriv_one] using hu2_bd s hs 1 (by omega) z
    exact (norm_sub_le _ _).trans (by linarith)
  have hΔu_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (Δu a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    (hu1_c1.sub hu2_c1).congr fun a ha =>
      ((hu1_sm a.1 ha.1).differentiable (by norm_num) a.2 |>.hasFDerivAt.sub
        ((hu2_sm a.1 ha.1).differentiable (by norm_num) a.2 |>.hasFDerivAt)).fderiv
  have hgron := transport_L2_gronwall_linear_rhs ϱ hold ht0_pos ht0_le
    hMchi hBVtot_nn (by linarith) (by linarith) hBg_nn hMg_crude_nn (by positivity) (by positivity) (by positivity)
    hchi_bd hVtot1_sm (hV1_c0.add hVnl1_c0) hVtot1_bd0 hVtot1_bd1 (hu1_c0.sub hu2_c0) hΔu_c1 hΔu_bd hΔu_H1
    hterm_le hg_c0 hg_bd hg_L2_crude hg_L2_tight hΔu_pde
  intro t ht
  have h1 := hgron t ht
  have h2 : √(∫ z, (u₁ t z - u₂ t z) ^ 2) ≤ (2 * M_uT + t0 * B_err) * exp (A_rate * t0) * (ε₁ + ε₂) :=
    h1.trans (le_of_eq (by dsimp [A_rate]; ring))
  calc ∫ z, (u₁ t z - u₂ t z) ^ 2 = (√(∫ z, (u₁ t z - u₂ t z) ^ 2)) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    _ ≤ ((2 * M_uT + t0 * B_err) * exp (A_rate * t0) * (ε₁ + ε₂)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-- Passage of the unmollified PDE from `u_n` (`ε_n = 2^{-(n+1)} → 0`) to `u_lim` via integral form +
DCT + clamped FTC, plus `ContDiffOn ℝ 1` via `contDiffOn_one_of_partials`! -/
private lemma unmollified_limit_pde (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 d M_nu M_Vbg M_We M_Fsrc B_unif M_unif : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (hd : 2 ≤ d)
    (hMnu : 0 ≤ M_nu) (hMVbg : 0 ≤ M_Vbg) (hMWe : 0 ≤ M_We) (hMFsrc : 0 ≤ M_Fsrc)
    (hBunif : 0 ≤ B_unif) (hMunif : 0 ≤ M_unif)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ}
    (hν_c : ContinuousOn ν (Icc 0 t0)) (hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (hVbg_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bg a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hVbg_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 2 (V_bg s))
    (hVbg_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg)
    (hWe_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W_e a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 2 (W_e s))
    (hWe_jc1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 2, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We)
    (hF_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hF_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ 1 (F_src s))
    (hF_bd : ∀ s ∈ Icc 0 t0, ∀ r ≤ 1, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc)
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_seq n) (hε_tend : Tendsto ε_seq atTop (𝓝 0))
    {u_seq : ℕ → ℝ → ℝ × ℝ → ℝ} {u_lim : ℝ → ℝ × ℝ → ℝ}
    (hu_sm : ∀ n, ∀ t ∈ Icc 0 t0, ContDiff ℝ 4 (u_seq n t))
    (hu_bd : ∀ n, ∀ t ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (u_seq n t) z‖ ≤ B_unif)
    (hu_jc : ∀ n, ∀ r ≤ 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u_seq n a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hu_H3 : ∀ n, ∀ t ∈ Icc 0 t0, HkPlaneLe 3 (u_seq n t) M_unif)
    (hu_pde : ∀ n, ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n s)) q
      HasDerivWithinAt (fun σ => u_seq n σ z)
        (-(fderiv ℝ (u_seq n s) z (affFieldCLM M F s z + mollifyVec ϱ (ε_seq n) (V_bg s) z + V_nl z)) -
          fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e s)) z (V_nl z) +
          SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src s) z) (Icc 0 t0) s)
    (hlim_sm : ∀ t ∈ Icc 0 t0, ContDiff ℝ 3 (u_lim t))
    (hlim_bd : ∀ t ∈ Icc 0 t0, ∀ r ≤ 3, ∀ z, ‖iteratedFDeriv ℝ r (u_lim t) z‖ ≤ B_unif)
    (hlim_unif0 : TendstoUniformlyOn (fun n a => iteratedFDeriv ℝ 0 (u_seq n a.1) a.2)
      (fun a => iteratedFDeriv ℝ 0 (u_lim a.1) a.2) atTop (Icc 0 t0 ×ˢ univ))
    (hlim_unif1 : TendstoUniformlyOn (fun n a => iteratedFDeriv ℝ 1 (u_seq n a.1) a.2)
      (fun a => iteratedFDeriv ℝ 1 (u_lim a.1) a.2) atTop (Icc 0 t0 ×ˢ univ))
    (hlim_jc1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (u_lim a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hlim_H2_conv : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Icc 0 t0, ∀ j ≤ 2,
      Integrable (fun z => ‖iteratedFDeriv ℝ j (u_seq n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) volume ∧
      ∫ z, ‖iteratedFDeriv ℝ j (u_seq n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2 ≤ η ^ 2) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u_lim a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
    (∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (u_lim s) q
      HasDerivWithinAt (fun σ => u_lim σ z)
        (-(fderiv ℝ (u_lim s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc 0 t0) s) := by
  have hd0 : 0 < d := by linarith
  have hsubT : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  obtain ⟨C_K, hCK_pos, hKd_Linf⟩ := Kd_sobolev_Linf_le ϱ
  let Vnl_n : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ := fun n s z => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n s)) z
  let Vnl_lim : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => ν s • Kd ϱ d (u_lim s) z
  let RHS_lim : ℝ → ℝ × ℝ → ℝ := fun s z =>
    -(fderiv ℝ (u_lim s) z (affFieldCLM M F s z + V_bg s z + Vnl_lim s z)) -
      fderiv ℝ (W_e s) z (Vnl_lim s z) + F_src s z
  -- Uniform convergence `Vnl_n → Vnl_lim` on `Icc 0 t0 ×ˢ univ` via `Kd_sobolev_Linf_le`!
  have hVnl_unif : TendstoUniformlyOn (fun n (a : ℝ × (ℝ × ℝ)) => Vnl_n n a.1 a.2)
      (fun a => Vnl_lim a.1 a.2) atTop (Icc 0 t0 ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let η' : ℝ := η / (2 * (M_nu * C_K + 1) * 4)
    have hη'_pos : 0 < η' := by dsimp [η']; positivity
    obtain ⟨N₁, hN₁⟩ := hlim_H2_conv η' hη'_pos
    have hε_small : ∃ N₂ : ℕ, ∀ n ≥ N₂, 24 * ε_seq n * M_unif ≤ η' := by
      have ht := (tendsto_const_nhds (x := 24 * M_unif)).mul hε_tend
      rw [mul_zero] at ht
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht η' hη'_pos
      refine ⟨N₂, fun n hn => ?_⟩
      have h := hN₂ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h
      linarith
    obtain ⟨N₂, hN₂⟩ := hε_small
    rw [Filter.eventually_atTop]
    refine ⟨max N₁ N₂, fun n hn a ha => ?_⟩
    have hn1 : n ≥ N₁ := (le_max_left _ _).trans hn
    have hn2 : n ≥ N₂ := (le_max_right _ _).trans hn
    have hJu_bd : ∀ i ≤ 3, ∀ q, ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1)) q‖ ≤ B_unif :=
      (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 3 hBunif
        ((hu_sm n a.1 ha.1).of_le (by norm_num)) (fun i hi q => hu_bd n a.1 ha.1 i (by omega) q)).2
    have hJu_sm : ContDiff ℝ 3 (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1)) :=
      ((SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 3 hBunif
        ((hu_sm n a.1 ha.1).of_le (by norm_num)) (fun i hi q => hu_bd n a.1 ha.1 i (by omega) q)).1).of_le (by simp)
    have hsub_K : Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1)) a.2 - Kd ϱ d (u_lim a.1) a.2 =
        Kd ϱ d (fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_lim a.1 w) a.2 :=
      (Kd_sub ϱ hd0 hBunif hBunif (hJu_sm.of_le (by norm_num)) ((hlim_sm a.1 ha.1).of_le (by norm_num))
        (fun q => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJu_bd 0 (Nat.zero_le _) q,
          by simpa [norm_iteratedFDeriv_one] using hJu_bd 1 (by omega) q⟩)
        (fun q => ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hlim_bd a.1 ha.1 0 (Nat.zero_le _) q,
          by simpa [norm_iteratedFDeriv_one] using hlim_bd a.1 ha.1 1 (by omega) q⟩) a.2).symm
    have hH2_1 : HkPlaneLe 2 (fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_seq n a.1 w) η' := by
      have h := mollifyAux_Hk_sub_self_le ϱ (hε_pos n) hBunif hMunif 2
        (fun i hi q => hu_bd n a.1 ha.1 i (by omega) q) (hu_H3 n a.1 ha.1)
      have heq : 2 * (2 : ℝ) ^ (2 : ℕ) * (((2 : ℕ) : ℝ) + 1) * ε_seq n * M_unif = 24 * ε_seq n * M_unif := by
        push_cast; ring
      rw [heq] at h
      exact HkPlaneLe_mono_bound h (by have := hε_pos n; positivity) (hN₂ n hn2)
    have hH2_2 : HkPlaneLe 2 (fun w => u_seq n a.1 w - u_lim a.1 w) η' := by
      refine ⟨((hu_sm n a.1 ha.1).of_le (by norm_num)).sub ((hlim_sm a.1 ha.1).of_le (by norm_num)), fun j hj => ?_⟩
      have h := hN₁ n hn1 a.1 ha.1 j hj
      have heq : (fun z => ‖iteratedFDeriv ℝ j (fun w => u_seq n a.1 w - u_lim a.1 w) z‖ ^ 2) =
          fun z => ‖iteratedFDeriv ℝ j (u_seq n a.1) z - iteratedFDeriv ℝ j (u_lim a.1) z‖ ^ 2 := funext fun z => by
        change ‖iteratedFDeriv ℝ j (u_seq n a.1 - u_lim a.1) z‖ ^ 2 = _
        rw [iteratedFDeriv_sub_apply ((hu_sm n a.1 ha.1).contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 4)))
          ((hlim_sm a.1 ha.1).contDiffAt.of_le (by exact_mod_cast (by omega : j ≤ 3)))]
      rw [heq]; exact h
    have hH2_tot : HkPlaneLe 2 (fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_lim a.1 w) (4 * η') := by
      have h := HkPlaneLe_add hη'_pos.le hη'_pos.le hH2_1 hH2_2
      have hfun : (fun w => (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_seq n a.1 w) +
          (u_seq n a.1 w - u_lim a.1 w)) = fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_lim a.1 w :=
        funext fun w => by ring
      rw [hfun, show 2 * (η' + η') = 4 * η' by ring] at h; exact h
    have hK_bd : ‖Kd ϱ d (fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_lim a.1 w) a.2‖ ≤ C_K * (4 * η') :=
      hKd_Linf hd (add_nonneg hBunif hBunif) (by positivity) (hJu_sm.sub (hlim_sm a.1 ha.1))
        (fun i hi q => by
          change ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) - u_lim a.1) q‖ ≤ _
          rw [iteratedFDeriv_sub_apply (hJu_sm.contDiffAt.of_le (by exact_mod_cast hi))
            ((hlim_sm a.1 ha.1).contDiffAt.of_le (by exact_mod_cast hi))]
          exact (norm_sub_le _ _).trans (add_le_add (hJu_bd i hi q) (hlim_bd a.1 ha.1 i hi q)))
        hH2_tot a.2
    rw [dist_comm, dist_eq_norm]
    dsimp only [Vnl_n, Vnl_lim]
    rw [← smul_sub, hsub_K, norm_smul, Real.norm_eq_abs]
    calc |ν a.1| * ‖Kd ϱ d (fun w => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) w - u_lim a.1 w) a.2‖
        ≤ M_nu * (C_K * (4 * η')) := mul_le_mul (hν_bd a.1 ha.1) hK_bd (norm_nonneg _) hMnu
      _ < (M_nu * C_K + 1) * (4 * η') := by nlinarith
      _ = η / 2 := by dsimp [η']; field_simp [(show M_nu * C_K + 1 ≠ 0 by positivity)]
      _ < η := half_lt_self hη
  -- Joint continuity of `Vnl_n` (hence `Vnl_lim`) and `RHS_lim`!
  have hVnl_n_c : ∀ n, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vnl_n n a.1 a.2) (Icc 0 t0 ×ˢ univ) := fun n => by
    have hu_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u_seq n a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
        (hu_jc n 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
    obtain ⟨B_m, hBm, hJ_sm, hJ_bd, hJ_jc⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ (hε_pos n) hBunif 2 hu_c0
      (fun s hs z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_bd n s hs 0 (Nat.zero_le _) z)
    have hJ_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
        (hJ_jc 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
    obtain ⟨_, _, _, _, hK_jc⟩ := Kd_joint_cont_and_Cm ϱ hd hBm 0 hJ_c0 (fun s hs => (hJ_sm s hs).of_le (by simp)) hJ_bd
    have hK_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n a.1)) a.2) (Icc 0 t0 ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
        (hK_jc 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
    exact (hν_c.comp continuousOn_fst fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1).smul hK_c0
  have hVnl_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vnl_lim a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hVnl_unif.continuousOn (Eventually.of_forall hVnl_n_c).frequently
  have hfd_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u_lim a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn hlim_jc1).congr fun a _ => by
      apply ContinuousLinearMap.ext; intro q; simp
  have haff_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => affFieldCLM M F a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    ((continuousOn_affFieldCLM hold).mono hsubT |>.comp continuousOn_fst
      fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1).clm_apply continuousOn_snd
  have hRHS_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => RHS_lim a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    (((hfd_lim_c.clm_apply ((haff_c.add hVbg_c).add hVnl_lim_c)).neg).sub (hWe_jc1.clm_apply hVnl_lim_c)).add hF_c
  -- Integral identity `u_lim t0 z - u_lim t z = ∫ σ in t..t0, RHS_lim σ z` via DCT!
  have hWe_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |W_e s z| ≤ M_We := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hWe_bd s hs 0 (Nat.zero_le _) z
  have hF_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |F_src s z| ≤ M_Fsrc := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hF_bd s hs 0 (Nat.zero_le _) z
  have hint_id : ∀ t ∈ Icc 0 t0, ∀ z : ℝ × ℝ, u_lim t0 z - u_lim t z = ∫ σ in t..t0, RHS_lim σ z := by
    intro t ht z
    let RHS_n : ℕ → ℝ → ℝ := fun n σ =>
      -(fderiv ℝ (u_seq n σ) z (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z)) -
        fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z) +
        SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z
    have hmap : ContinuousOn (fun σ : ℝ => (σ, z)) (Icc 0 t0) := continuousOn_id.prodMk continuousOn_const
    have hRn_c : ∀ n, ContinuousOn (RHS_n n) (Icc 0 t0) := fun n => by
      obtain ⟨_, _, hVn_N, _⟩ := mollifyVec_package ϱ (hε_pos n) hMVbg hVbg_c hVbg_sm hVbg_bd
      obtain ⟨_, _, _, hVn_jc0⟩ := hVn_N 0
      have hVn_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => mollifyVec ϱ (ε_seq n) (V_bg a.1) a.2) (Icc 0 t0 ×ˢ univ) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
          (hVn_jc0 0 le_rfl)).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
      obtain ⟨_, _, _, _, hWn_jc1⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ (hε_pos n) hMWe 1 hWe_c hWe_bd0
      obtain ⟨_, _, _, _, hFn_jc0⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ (hε_pos n) hMFsrc 0 hF_c hF_bd0
      have hfd_n_c : ContinuousOn (fun σ => fderiv ℝ (u_seq n σ) z) (Icc 0 t0) :=
        ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn
          ((hu_jc n 1 le_rfl).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)).congr fun σ _ => by
            apply ContinuousLinearMap.ext; intro q; simp
      have hWn_c : ContinuousOn (fun σ => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z) (Icc 0 t0) :=
        ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn
          ((hWn_jc1 1 le_rfl).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)).congr fun σ _ => by
            apply ContinuousLinearMap.ext; intro q; simp
      have hFn_c : ContinuousOn (fun σ => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z) (Icc 0 t0) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
          ((hFn_jc0 0 le_rfl).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)).congr fun σ _ => by
            simp [iteratedFDeriv_zero_apply]
      have hVnl_nc := (hVnl_n_c n).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩
      exact (((hfd_n_c.clm_apply (((haff_c.comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩).add
        (hVn_c0.comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)).add hVnl_nc)).neg).sub
        (hWn_c.clm_apply hVnl_nc)).add hFn_c
    have hftc_n : ∀ n, u_seq n t0 z - u_seq n t z = ∫ σ in t..t0, RHS_n n σ := fun n => by
      have hu_nc : ContinuousOn (fun σ => u_seq n σ z) (Icc t t0) :=
        fun σ hσ => ((hu_pde n σ ⟨ht.1.trans hσ.1, hσ.2⟩ z).mono (Icc_subset_Icc_left ht.1)).continuousWithinAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hu_nc
        (fun σ hσ => (hu_pde n σ ⟨ht.1.trans hσ.1.le, hσ.2.le⟩ z).hasDerivAt
          (Icc_mem_nhds (ht.1.trans_lt hσ.1) hσ.2))
        (((hRn_c n).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm
    have hpt_u : ∀ σ ∈ Icc 0 t0, Tendsto (fun n => u_seq n σ z) atTop (𝓝 (u_lim σ z)) := fun σ hσ => by
      have h0 := tendsto_of_tendstoUniformlyOn_norm hlim_unif0 (x := (σ, z)) ⟨hσ, mem_univ z⟩
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.tendsto _).comp h0
    have hpt_fd : ∀ σ ∈ Icc 0 t0, Tendsto (fun n => fderiv ℝ (u_seq n σ) z) atTop (𝓝 (fderiv ℝ (u_lim σ) z)) := fun σ hσ => by
      have h1 := tendsto_of_tendstoUniformlyOn_norm hlim_unif1 (x := (σ, z)) ⟨hσ, mem_univ z⟩
      have heq : ∀ f : ℝ × ℝ → ℝ, (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := fun f => by
        apply ContinuousLinearMap.ext; intro q; simp
      simpa [Function.comp_def, heq] using ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.tendsto _).comp h1
    have hpt_RHS : ∀ σ ∈ Icc 0 t0, Tendsto (fun n => RHS_n n σ) atTop (𝓝 (RHS_lim σ z)) := fun σ hσ => by
      have hV := tendsto_of_tendstoUniformlyOn_norm hVnl_unif (x := (σ, z)) ⟨hσ, mem_univ z⟩
      dsimp only at hV
      have hVbg_t : Tendsto (fun n => mollifyVec ϱ (ε_seq n) (V_bg σ) z) atTop (𝓝 (V_bg σ z)) := by
        refine Metric.tendsto_atTop.mpr fun η hη => ?_
        have ht' := (hε_tend.mul (tendsto_const_nhds (x := M_Vbg)))
        rw [zero_mul] at ht'
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht' η hη
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := (mollifyVec_package ϱ (hε_pos n) hMVbg hVbg_c hVbg_sm hVbg_bd).2.2.2 σ hσ z
        have h2 := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h2
        exact h1.trans_lt h2
      have hWe_t : Tendsto (fun n => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z) atTop (𝓝 (fderiv ℝ (W_e σ) z)) := by
        refine Metric.tendsto_atTop.mpr fun η hη => ?_
        have ht' := ((tendsto_const_nhds (x := (2 : ℝ))).mul hε_tend).mul (tendsto_const_nhds (x := M_We))
        rw [mul_zero, zero_mul] at ht'
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht' η hη
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have h1 := fderiv_mollifyAux_sub_self_le ϱ (hε_pos n) hMWe (hWe_sm σ hσ) (hWe_bd σ hσ) z
        have h2 := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h2
        exact h1.trans_lt h2
      have hF_t : Tendsto (fun n => SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z) atTop (𝓝 (F_src σ z)) := by
        refine Metric.tendsto_atTop.mpr fun η hη => ?_
        have ht' := hε_tend.mul (tendsto_const_nhds (x := M_Fsrc))
        rw [zero_mul] at ht'
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht' η hη
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 : |SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z - F_src σ z| ≤ ε_seq n * M_Fsrc := by
          refine SQG.FinishAux.mollifyAux_sub_self_le ϱ (hε_pos n) (hF_sm σ hσ).continuous hMFsrc (hF_bd0 σ hσ)
            (mul_nonneg (hε_pos n).le hMFsrc) fun y hy1 hy2 => ?_
          have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => (hF_sm σ hσ).differentiable one_ne_zero x)
            (fun x _ => by simpa [norm_iteratedFDeriv_one] using hF_bd σ hσ 1 le_rfl x)
            convex_univ (mem_univ z) (mem_univ (z - y))
          rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] at hlip
          have hy_le : ‖y‖ ≤ ε_seq n := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hy1 hy2
          exact hlip.trans ((mul_le_mul_of_nonneg_left hy_le hMFsrc).trans (by rw [mul_comm]))
        have h2 := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h2
        exact h1.trans_lt h2
      have happ : Continuous (fun p : (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ) => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      have h1 : Tendsto (fun n => fderiv ℝ (u_seq n σ) z
          (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z))
          atTop (𝓝 (fderiv ℝ (u_lim σ) z (affFieldCLM M F σ z + V_bg σ z + Vnl_lim σ z))) :=
        (happ.tendsto _).comp ((hpt_fd σ hσ).prodMk_nhds
          (((tendsto_const_nhds (x := affFieldCLM M F σ z)).add hVbg_t).add hV))
      have h2 : Tendsto (fun n => fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z))
          atTop (𝓝 (fderiv ℝ (W_e σ) z (Vnl_lim σ z))) :=
        (happ.tendsto _).comp (hWe_t.prodMk_nhds hV)
      exact ((h1.neg).sub h2).add hF_t
    obtain ⟨M_aff_z, hMaffz⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (haff_c.comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)
    let M_R : ℝ := B_unif * (max M_aff_z 0 + M_Vbg + M_nu * C_K * M_unif) + M_We * (M_nu * C_K * M_unif) + M_Fsrc
    have hMR : ∀ n, ∀ σ ∈ Icc 0 t0, ‖RHS_n n σ‖ ≤ M_R := fun n σ hσ => by
      have hJu_bd : ∀ i ≤ 3, ∀ q, ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n σ)) q‖ ≤ B_unif :=
        (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 3 hBunif
          ((hu_sm n σ hσ).of_le (by norm_num)) (fun i hi q => hu_bd n σ hσ i (by omega) q)).2
      have hJu_sm : ContDiff ℝ 3 (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n σ)) :=
        ((SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 3 hBunif
          ((hu_sm n σ hσ).of_le (by norm_num)) (fun i hi q => hu_bd n σ hσ i (by omega) q)).1).of_le (by simp)
      have hJu_H2 : HkPlaneLe 2 (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n σ)) M_unif :=
        HkPlaneLe_mono_order (mollifyAux_HkPlaneLe_of_HkPlaneLe ϱ (hε_pos n) hBunif hMunif
          (fun i hi q => hu_bd n σ hσ i (by omega) q) (hu_H3 n σ hσ)) (by omega)
      have hVnl_le : ‖Vnl_n n σ z‖ ≤ M_nu * C_K * M_unif := by
        dsimp [Vnl_n]; rw [norm_smul, Real.norm_eq_abs]
        calc |ν σ| * ‖Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u_seq n σ)) z‖
            ≤ M_nu * (C_K * M_unif) := mul_le_mul (hν_bd σ hσ) (hKd_Linf hd hBunif hMunif hJu_sm hJu_bd hJu_H2 z) (norm_nonneg _) hMnu
          _ = M_nu * C_K * M_unif := by ring
      have hVbg_le : ‖mollifyVec ϱ (ε_seq n) (V_bg σ) z‖ ≤ M_Vbg := by
        simpa [norm_iteratedFDeriv_zero] using
          (mollifyVec_package ϱ (hε_pos n) hMVbg hVbg_c hVbg_sm hVbg_bd).2.1 σ hσ 0 (Nat.zero_le _) z
      have hW_le : ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z‖ ≤ M_We := by
        simpa [norm_iteratedFDeriv_one] using
          (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 2 hMWe (hWe_sm σ hσ) (hWe_bd σ hσ)).2 1 (by omega) z
      have hF_le : ‖SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z‖ ≤ M_Fsrc := by
        simpa [norm_iteratedFDeriv_zero] using
          (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ (hε_pos n) 1 hMFsrc (hF_sm σ hσ) (hF_bd σ hσ)).2 0 (Nat.zero_le _) z
      have hu_fd : ‖fderiv ℝ (u_seq n σ) z‖ ≤ B_unif := by
        simpa [norm_iteratedFDeriv_one] using hu_bd n σ hσ 1 (by omega) z
      have haff_le : ‖affFieldCLM M F σ z‖ ≤ max M_aff_z 0 := (hMaffz σ hσ).trans (le_max_left _ _)
      dsimp only [RHS_n, M_R]
      have h1 : ‖fderiv ℝ (u_seq n σ) z (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z)‖ ≤
          B_unif * (max M_aff_z 0 + M_Vbg + M_nu * C_K * M_unif) :=
        ((fderiv ℝ (u_seq n σ) z).le_opNorm _).trans
          (mul_le_mul hu_fd ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add haff_le hVbg_le)) hVnl_le))
            (norm_nonneg _) hBunif)
      have h2 : ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z)‖ ≤ M_We * (M_nu * C_K * M_unif) :=
        ((fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z).le_opNorm _).trans
          (mul_le_mul hW_le hVnl_le (norm_nonneg _) hMWe)
      calc ‖-(fderiv ℝ (u_seq n σ) z (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z)) -
            fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z) +
            SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z‖
          ≤ ‖-(fderiv ℝ (u_seq n σ) z (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z)) -
              fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z)‖ +
            ‖SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src σ) z‖ := norm_add_le _ _
        _ ≤ (‖-(fderiv ℝ (u_seq n σ) z (affFieldCLM M F σ z + mollifyVec ϱ (ε_seq n) (V_bg σ) z + Vnl_n n σ z))‖ +
              ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e σ)) z (Vnl_n n σ z)‖) + M_Fsrc :=
            add_le_add (norm_sub_le _ _) hF_le
        _ ≤ M_R := by
            rw [norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
            rw [Real.norm_eq_abs] at h1 h2
            dsimp [M_R]; linarith [h1, h2]
    let μs : Measure ℝ := volume.restrict (Ioc t t0)
    have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
    have hIoc_sub : Ioc t t0 ⊆ Icc 0 t0 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
    have hint_lim : Tendsto (fun n => ∫ σ in t..t0, RHS_n n σ) atTop (𝓝 (∫ σ in t..t0, RHS_lim σ z)) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      exact tendsto_integral_of_dominated_convergence (fun _ => M_R)
        (fun n => ((hRn_c n).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc) (integrable_const M_R)
        (fun n => by filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ; exact hMR n σ (hIoc_sub hσ))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ; exact hpt_RHS σ (hIoc_sub hσ))
    have hlhs_lim : Tendsto (fun n => u_seq n t0 z - u_seq n t z) atTop (𝓝 (u_lim t0 z - u_lim t z)) :=
      (hpt_u t0 ⟨ht0_pos.le, le_rfl⟩).sub (hpt_u t ht)
    simp_rw [hftc_n] at hlhs_lim
    exact tendsto_nhds_unique hlhs_lim hint_lim
  -- Differentiate `u_lim t z = u_lim t0 z - ∫ σ in t..t0, RHS_lim σ z` via clamped FTC!
  have hlim_pde : ∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ, HasDerivWithinAt (fun σ => u_lim σ z) (RHS_lim s z) (Icc 0 t0) s := by
    intro s hs z
    let g : ℝ → ℝ := fun τ => RHS_lim (clampIcc 0 t0 τ) z
    have hg_cont : Continuous g :=
      hRHS_lim_c.comp_continuous ((continuous_clampIcc 0 t0).prodMk continuous_const)
        fun τ => ⟨clampIcc_mem ht0_pos.le τ, mem_univ z⟩
    have hderiv_int : HasDerivAt (fun τ => ∫ σ in t0..τ, g σ) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t0 s)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hg_cont.continuousAt
    have hderiv_F : HasDerivAt (fun τ => u_lim t0 z + ∫ σ in t0..τ, g σ) (RHS_lim s z) s := by
      have h := hderiv_int.const_add (u_lim t0 z)
      have hgs : g s = RHS_lim s z := by dsimp [g]; rw [clampIcc_eq_self hs]
      rwa [hgs] at h
    have hcongr : ∀ τ ∈ Icc 0 t0, u_lim τ z = u_lim t0 z + ∫ σ in t0..τ, g σ := fun τ hτ => by
      have h1 := hint_id τ hτ z
      have h2 : ∫ σ in t0..τ, g σ = -(∫ σ in τ..t0, RHS_lim σ z) := by
        rw [intervalIntegral.integral_symm τ t0]
        congr 1
        exact intervalIntegral.integral_congr fun σ hσ => by
          rw [uIcc_of_le hτ.2] at hσ
          dsimp [g]; rw [clampIcc_eq_self ⟨hτ.1.trans hσ.1, hσ.2⟩]
      linarith
    exact hderiv_F.hasDerivWithinAt.congr hcongr (hcongr s hs)
  -- `ContDiffOn ℝ 1` via `contDiffOn_one_of_partials`!
  have hlim_cd1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u_lim a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    contDiffOn_one_of_partials ht0_pos hRHS_lim_c hfd_lim_c hlim_pde
      (fun t ht z => ((hlim_sm t ht).differentiable (by norm_num) z).hasFDerivAt)
  exact ⟨hlim_cd1, hlim_pde⟩

/-- **Main abstract backward nonlinear solver (`backscalar_abstract_solve`)**:
solves the UNMOLLIFIED backward nonlinear transport PDE on `[0, t0]` with `u t0 = uT`,
`ContDiffOn ℝ 1`, `HkPlaneLe (m - 3)` bound, and exact `HasDerivWithinAt` on `Icc 0 t0`! -/
theorem backscalar_abstract_solve (ϱ : GevreyBump) (m : ℕ) (hm6 : 6 ≤ m) :
    ∃ (C_a C_β C_ε : ℝ), 0 < C_a ∧ 0 < C_β ∧ 0 < C_ε ∧
    ∀ {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
      OldHyp K τ_p lv M F b0 →
      1 ≤ lv.Q → 1 ≤ lv.L → 0 ≤ lv.l → lv.L ^ 2 ≤ lv.Q ^ (610 : ℝ) →
      ∀ {t0 d M_bS M_Vbg M_nu M_We M_Fsrc M_uT R : ℝ},
      0 < t0 → t0 ≤ lv.T → 2 ≤ d →
      0 ≤ M_bS → 0 ≤ M_Vbg → 0 ≤ M_nu → 0 ≤ M_We → 0 ≤ M_Fsrc → 0 ≤ M_uT → 0 < R →
      (∀ s ∈ Icc 0 t0, |Frame.bStar M F s| ≤ M_bS) →
      ∀ {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ} {uT : ℝ × ℝ → ℝ},
      ContinuousOn ν (Icc 0 t0) → (∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bg a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (V_bg s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V_bg s) z‖ ≤ M_Vbg) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W_e a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (m + 1 : ℕ) (W_e s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (W_e s) z‖ ≤ M_We) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ m (F_src s)) →
      (∀ s ∈ Icc 0 t0, ∀ r ≤ m, ∀ z, ‖iteratedFDeriv ℝ r (F_src s) z‖ ≤ M_Fsrc) →
      (∀ s ∈ Icc 0 t0, HkPlaneLe m (F_src s) M_Fsrc) →
      HkPlaneLe (m + 2) uT M_uT →
      let W_inv : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ m
      let a_m : ℝ := C_a * (M_bS * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) + lv.Q ^ (610 : ℝ) * (M_Vbg + M_nu * M_We))
      let β_m : ℝ := C_β * M_nu * (lv.L * exp (|K.C| * lv.l)) * W_inv ^ 2
      let ε_m : ℝ := C_ε * lv.L * M_Fsrc
      let δT : ℝ := ((m : ℝ) + 1) * lv.L * M_uT
      (δT + t0 * (β_m * R ^ 2 + ε_m)) * exp (t0 * a_m) < R →
      ∃ u : ℝ → ℝ × ℝ → ℝ,
        u t0 = uT ∧
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
        (∀ t ∈ Icc 0 t0, HkPlaneLe (m - 3) (u t)
          ((2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R)) ∧
        (∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
          let V_nl := fun q => ν s • Kd ϱ d (u s) q
          HasDerivWithinAt (fun σ => u σ z)
            (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
              fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc 0 t0) s) := by
  obtain ⟨C_a, C_β, C_ε, hCa, hCβ, hCε, hglob⟩ := mollified_global_solve ϱ m hm6
  obtain ⟨C_sob, hCsob_pos, hSob_Cm⟩ := SQG.FinishAux.sobolev2D_Cm_le ϱ
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := Kd_L2_bound_global ϱ
  obtain ⟨C_K, hCK_pos, hKd_Linf⟩ := Kd_sobolev_Linf_le ϱ
  refine ⟨C_a, C_β, C_ε, hCa, hCβ, hCε, ?_⟩
  intro K τ_p lv M F b0 hold hQ1 hL1 hl0 hL2_Q610
    t0 d M_bS M_Vbg M_nu M_We M_Fsrc M_uT R
    ht0_pos ht0_le hd hMbS hMVbg hMnu hMWe hMFsrc hMuT hR hbS_bd
    ν V_bg W_e F_src uT hν_c hν_bd hVbg_c hVbg_sm hVbg_bd
    hWe_c hWe_jc1 hWe_sm hWe_bd hF_c hF_sm hF_bd hF_Hm huT_H W_inv a_m β_m ε_m δT hboot
  have ht0_mem : t0 ∈ Icc 0 lv.T := ⟨ht0_pos.le, ht0_le⟩
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hW_inv_pos : 0 < W_inv := by
    have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
    dsimp [W_inv]; positivity
  let M_unif : ℝ := (2 : ℝ) ^ m * ((m : ℝ) + 1) * (lv.L * exp (|K.C| * lv.l)) * W_inv * R
  let B_unif : ℝ := C_sob * max M_unif M_uT
  have hMunif_nn : 0 ≤ M_unif := by dsimp [M_unif]; positivity
  have hBunif_nn : 0 ≤ B_unif := mul_nonneg hCsob_pos.le (le_max_of_le_left hMunif_nn)
  -- Sequence `ε_n = (1 / 2) ^ (n + 1) → 0` and corresponding mollified global solutions `u_seq n`!
  let ε_seq : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hε_pos : ∀ n, 0 < ε_seq n := fun n => by dsimp [ε_seq]; positivity
  have hε_tend : Tendsto ε_seq atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hex : ∀ n : ℕ, ∃ u : ℝ → ℝ × ℝ → ℝ,
      u t0 = SQG.FinishAux.mollifyAux ϱ (ε_seq n) uT ∧
      (∀ t ∈ Icc 0 t0, ContDiff ℝ (m + 2 : ℕ) (u t)) ∧
      (∀ r ≤ m + 2, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (u a.1) a.2) (Icc 0 t0 ×ˢ univ)) ∧
      (∀ t ∈ Icc 0 t0, HkPlaneLe m (u t) M_unif) ∧
      (∀ t ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (u t) z‖ ≤ B_unif) ∧
      (∀ s ∈ Icc 0 t0, ∀ z : ℝ × ℝ,
        let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (u s)) q
        HasDerivWithinAt (fun σ => u σ z)
          (-(fderiv ℝ (u s) z (affFieldCLM M F s z + mollifyVec ϱ (ε_seq n) (V_bg s) z + V_nl z)) -
            fderiv ℝ (SQG.FinishAux.mollifyAux ϱ (ε_seq n) (W_e s)) z (V_nl z) +
            SQG.FinishAux.mollifyAux ϱ (ε_seq n) (F_src s) z) (Icc 0 t0) s) := by
    intro n
    obtain ⟨u, _, _, _, _, hu_t0, hu_sm, _, hu_jc, hu_H, hu_E, hu_pde⟩ :=
      hglob hold hQ1 hL1 hl0 hL2_Q610 ht0_pos ht0_le hd (hε_pos n) hMbS hMVbg hMnu hMWe hMFsrc hMuT hR hbS_bd
        hν_c hν_bd hVbg_c hVbg_sm hVbg_bd hWe_c hWe_sm hWe_bd hF_c hF_sm hF_bd hF_Hm huT_H hboot
    have hu_Hm : ∀ t ∈ Icc 0 t0, HkPlaneLe m (u t) M_unif := fun t ht =>
      HkPlaneLe_of_scalarEnergy hold hQ1 hL1 hl0 ht0_mem hR.le ht le_rfl
        ((hu_sm t ht).of_le (by exact_mod_cast (by omega : m ≤ m + 2)))
        (fun i j hij => ((hu_H t ht).2 (i + j) (by omega)).1.mono'
          ((contDiff_Dxy i j 0 ((hu_sm t ht).of_le (by exact_mod_cast (by omega : 0 + i + j ≤ m + 2)))).continuous.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (Dxy i j (u t) z)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_Dxy_le_norm_iteratedFDeriv i j ((hu_sm t ht).of_le (by exact_mod_cast (by omega : i + j ≤ m + 2))) z) 2))
        (hu_E t ht)
    have hu_C4 : ∀ t ∈ Icc 0 t0, ∀ r ≤ 4, ∀ z, ‖iteratedFDeriv ℝ r (u t) z‖ ≤ B_unif := fun t ht r hr z =>
      (hSob_Cm 4 M_unif (u t) hMunif_nn ((hu_Hm t ht).1.of_le (by exact_mod_cast (by omega : 4 + 2 ≤ m)))
        (fun i hi => (hu_Hm t ht).2 i (by omega)) r hr z).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hCsob_pos.le)
    exact ⟨u, hu_t0, hu_sm, hu_jc, hu_Hm, hu_C4, hu_pde⟩
  obtain ⟨u_seq, hu_spec⟩ := Classical.axiomOfChoice hex
  -- Uniform `L²` Cauchy property of `u_seq` via `mollified_diff_L2_bound`!
  obtain ⟨M_chi_raw, hMchi_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_frame_chi hold).mono (Icc_subset_Icc_right ht0_le))
  let M_chi : ℝ := max M_chi_raw 0
  have hMchi_nn : 0 ≤ M_chi := le_max_right _ _
  have hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi := fun s hs =>
    le_trans (by simpa [Real.norm_eq_abs] using hMchi_raw s hs) (le_max_left _ _)
  have huT_bd1 : ∀ i ≤ 1, ∀ z, ‖iteratedFDeriv ℝ i uT z‖ ≤ B_unif + M_uT := fun i hi z => by
    have h1 := hSob_Cm 1 M_uT uT hMuT (huT_H.1.of_le (by exact_mod_cast (by omega : 1 + 2 ≤ m + 2)))
      (fun j hj => huT_H.2 j (by omega)) i hi z
    have h2 : C_sob * M_uT ≤ B_unif := mul_le_mul_of_nonneg_left (le_max_right _ _) hCsob_pos.le
    linarith
  have hu_cauchy : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc 0 t0,
      ∫ z, (u_seq n t z - u_seq l t z) ^ 2 ≤ η ^ 2 := by
    intro η hη
    let B_Vtot : ℝ := M_Vbg + 2 * M_nu * C_K * M_unif
    let A_rate : ℝ := M_chi + B_Vtot + (B_unif + M_We) * M_nu * √C_cz
    let B_err : ℝ := M_Vbg * M_unif + (B_unif + M_We) * (M_nu * √C_cz * (2 * M_unif)) +
      2 * M_We * (M_nu * √C_cz * M_unif) + 2 * M_Fsrc
    let C_c : ℝ := (2 * M_uT + t0 * B_err) * exp (A_rate * t0)
    have hCc_nn : 0 ≤ C_c := by dsimp [C_c, B_err, A_rate, B_Vtot]; positivity
    have htend_c : Tendsto (fun n => 2 * C_c * ε_seq n) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := 2 * C_c)).mul hε_tend
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_c η hη
    refine ⟨N₀, fun n hn l hl t ht => ?_⟩
    have hdiff := mollified_diff_L2_bound ϱ hold ht0_pos ht0_le hd
      hMchi_nn hMVbg hMnu hMWe hMFsrc hMuT hMunif_nn hBunif_nn hCcz_pos hCK_pos hchi_bd hCZ hKd_Linf
      hν_c hν_bd hVbg_c (fun s hs => (hVbg_sm s hs).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1)))
      (fun s hs r hr z => hVbg_bd s hs r (by omega) z)
      hWe_c (fun s hs => (hWe_sm s hs).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1)))
      (fun s hs r hr z => hWe_bd s hs r (by omega) z)
      hF_c (fun s hs => (hF_sm s hs).of_le (by exact_mod_cast (by omega : 1 ≤ m)))
      (fun s hs r hr z => hF_bd s hs r (by omega) z)
      (fun s hs => HkPlaneLe_mono_order (hF_Hm s hs) (by omega))
      (HkPlaneLe_mono_order huT_H (by omega)) huT_bd1 (hε_pos n) (hε_pos l)
      (hu_spec n).1 (hu_spec l).1
      (fun s hs => ((hu_spec n).2.1 s hs).of_le (by exact_mod_cast (by omega : 4 ≤ m + 2)))
      (fun s hs => ((hu_spec l).2.1 s hs).of_le (by exact_mod_cast (by omega : 4 ≤ m + 2)))
      (fun r hr => (hu_spec n).2.2.1 r (by omega))
      (fun r hr => (hu_spec l).2.2.1 r (by omega))
      (hu_spec n).2.2.2.2.1 (hu_spec l).2.2.2.2.1
      (fun s hs => HkPlaneLe_mono_order ((hu_spec n).2.2.2.1 s hs) (by omega))
      (fun s hs => HkPlaneLe_mono_order ((hu_spec l).2.2.2.1 s hs) (by omega))
      (hu_spec n).2.2.2.2.2 (hu_spec l).2.2.2.2.2 t ht
    have hε_le : C_c * (ε_seq n + ε_seq l) ≤ η := by
      have h1 := hN₀ n hn
      have h2 := hN₀ l hl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos l; positivity)] at h2
      linarith
    exact hdiff.trans (pow_le_pow_left₀ (by have := hε_pos n; have := hε_pos l; positivity) hε_le 2)
  -- Pass `n → ∞` via `cauchy_L2_Hk_limit` (at order `N = m ≥ 6`)!
  obtain ⟨u_lim, hu_lim_cd, hu_lim_unif, hu_lim_jc, hu_lim_H, hu_lim_L2⟩ :=
    cauchy_L2_Hk_limit ϱ ht0_pos.le hMunif_nn (by omega : 3 ≤ m)
      (fun n => (hu_spec n).2.2.2.1) (fun n j hj => (hu_spec n).2.2.1 j (by omega)) hu_cauchy
  -- Terminal value `u_lim t0 = uT`!
  have hu_lim_t0 : u_lim t0 = uT := funext fun z => by
    have h0 := tendsto_of_tendstoUniformlyOn_norm (hu_lim_unif 0 (Nat.zero_le _)) (x := (t0, z)) ⟨⟨ht0_pos.le, le_rfl⟩, mem_univ z⟩
    have hpt1 : Tendsto (fun n => u_seq n t0 z) atTop (𝓝 (u_lim t0 z)) := by
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.tendsto _).comp h0
    have hpt2 : Tendsto (fun n => u_seq n t0 z) atTop (𝓝 (uT z)) := by
      simp_rw [fun n => (hu_spec n).1]
      refine Metric.tendsto_atTop.mpr fun η hη => ?_
      have ht' := hε_tend.mul (tendsto_const_nhds (x := B_unif + M_uT))
      rw [zero_mul] at ht'
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht' η hη
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1 : |SQG.FinishAux.mollifyAux ϱ (ε_seq n) uT z - uT z| ≤ ε_seq n * (B_unif + M_uT) := by
        refine SQG.FinishAux.mollifyAux_sub_self_le ϱ (hε_pos n) huT_H.1.continuous (add_nonneg hBunif_nn hMuT)
          (fun q => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using huT_bd1 0 (Nat.zero_le _) q)
          (mul_nonneg (hε_pos n).le (add_nonneg hBunif_nn hMuT)) fun y hy1 hy2 => ?_
        have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun x _ => (huT_H.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))).differentiable one_ne_zero x)
          (fun x _ => by simpa [norm_iteratedFDeriv_one] using huT_bd1 1 le_rfl x)
          convex_univ (mem_univ z) (mem_univ (z - y))
        rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] at hlip
        have hy_le : ‖y‖ ≤ ε_seq n := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hy1 hy2
        exact hlip.trans ((mul_le_mul_of_nonneg_left hy_le (add_nonneg hBunif_nn hMuT)).trans (by rw [mul_comm]))
      have h2 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hε_pos n; positivity)] at h2
      exact h1.trans_lt h2
    exact tendsto_nhds_unique hpt1 hpt2
  have hu_lim_bd3 : ∀ t ∈ Icc 0 t0, ∀ r ≤ 3, ∀ z, ‖iteratedFDeriv ℝ r (u_lim t) z‖ ≤ B_unif := fun t ht r hr z =>
    le_of_tendsto (tendsto_of_tendstoUniformlyOn_norm (hu_lim_unif r (by omega)) (x := (t, z)) ⟨ht, mem_univ z⟩).norm
      (Eventually.of_forall fun n => (hu_spec n).2.2.2.2.1 t ht r (by omega) z)
  obtain ⟨hu_lim_cd1, hu_lim_pde⟩ := unmollified_limit_pde ϱ hold ht0_pos ht0_le hd
    hMnu hMVbg hMWe hMFsrc hBunif_nn hMunif_nn hν_c hν_bd
    hVbg_c (fun s hs => (hVbg_sm s hs).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1)))
    (fun s hs r hr z => hVbg_bd s hs r (by omega) z)
    hWe_c (fun s hs => (hWe_sm s hs).of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))) hWe_jc1
    (fun s hs r hr z => hWe_bd s hs r (by omega) z)
    hF_c (fun s hs => (hF_sm s hs).of_le (by exact_mod_cast (by omega : 1 ≤ m)))
    (fun s hs r hr z => hF_bd s hs r (by omega) z)
    hε_pos hε_tend
    (fun n s hs => ((hu_spec n).2.1 s hs).of_le (by exact_mod_cast (by omega : 4 ≤ m + 2)))
    (fun n => (hu_spec n).2.2.2.2.1)
    (fun n r hr => (hu_spec n).2.2.1 r (by omega))
    (fun n s hs => HkPlaneLe_mono_order ((hu_spec n).2.2.2.1 s hs) (by omega))
    (fun n => (hu_spec n).2.2.2.2.2)
    (fun t ht => (hu_lim_cd t ht).of_le (by exact_mod_cast (by omega : 3 ≤ m - 3)))
    hu_lim_bd3 (hu_lim_unif 0 (Nat.zero_le _)) (hu_lim_unif 1 (by omega)) (hu_lim_jc 1 (by omega))
    (fun η hη => by
      obtain ⟨N₀, hN₀⟩ := hu_lim_L2 η hη
      exact ⟨N₀, fun n hn t ht j hj => hN₀ n hn t ht j (by omega)⟩)
  exact ⟨u_lim, hu_lim_t0, hu_lim_cd1, hu_lim_H, hu_lim_pde⟩

end SQG.BackScalar
