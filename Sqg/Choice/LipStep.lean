/-
Helper lemmas for Lemma 5.1 (`lemma_lip` in `Sqg/Choice/Main.lean`, `sqg.tex` l.907–935):
* `setIntegral_cell_eq_Q_real` and `vel_L2_cell_le` (Parseval `L²` bound on `cell`);
* `integral_cell_ibp_div_free` (integration by parts against divergence-free periodic fields on `cell`);
* `dyadic_annulus_sum_le` (dyadic annulus decomposition of `cell \ disk r₀`);
* `vel_L2_disk_of_hessianmass` (local `L²` velocity bound `‖u‖_{L²(disk r ∩ cell)} ≤ C C_H r² (1 + log⁺(1/r))`);
* `cutoffAt_hasDerivAt_radius`, `testKernel_sp_and_grad_bound`, and `measuredMatrix_deriv_bound`
  (differentiating `M_j^o(t)` in time, applying the transport equation + IBP, and summing over dyadic annuli).
-/
import Sqg.Choice.Telescope

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

open KernelAux _root_.SQG.Repr

/-! ### 1. Torus `L²` velocity bound and integration by parts on `cell` -/

lemma setIntegral_cell_eq_Q_real {f : ℝ × ℝ → ℝ} (hc : Continuous f) (hp : Periodic2 f) :
    ∫ z in cell, f z = ∫ z in Q, f z := by
  have hcC : Continuous (fun z => (f z : ℂ)) := Complex.continuous_ofReal.comp hc
  have hpC : Periodic2 (fun z => (f z : ℂ)) := fun a b =>
    ⟨by simp only [(hp a b).1], by simp only [(hp a b).2]⟩
  have hC := setIntegral_cell_eq_Q hcC hpC
  have hre := congrArg Complex.re hC
  have hi1 : IntegrableOn (fun z => (f z : ℂ)) cell :=
    hcC.continuousOn.integrableOn_compact isCompact_cell
  have hi2 : IntegrableOn (fun z => (f z : ℂ)) Q :=
    hcC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [show Complex.re (∫ z in cell, (f z : ℂ)) = ∫ z in cell, f z by
      simpa using (Complex.reCLM.integral_comp_comm hi1).symm,
    show Complex.re (∫ z in Q, (f z : ℂ)) = ∫ z in Q, f z by
      simpa using (Complex.reCLM.integral_comp_comm hi2).symm] at hre
  exact hre

lemma vel_L2_cell_le {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) (hfp : Periodic2 f) (hu : IsSQGVelocity f u) :
    ∫ z in cell, ‖u z‖ ^ 2 ≤ 2 * ∫ z in cell, (f z) ^ 2 := by
  have hsp : SP f := ⟨hf, hfp⟩
  have hvo := hu.velOf hsp
  have hu1_le : N2 (fun z => (u z).1) ≤ N2 f := by simpa [pdw] using hvo.bound1 []
  have hu2_le : N2 (fun z => (u z).2) ≤ N2 f := by simpa [pdw] using hvo.bound2 []
  have hu_cd := hu.contDiff hsp
  have hu_per : Periodic2 u := hu.2.1
  have hu1_c : Continuous (fun z => (u z).1 ^ 2) := (continuous_fst.comp hu_cd.continuous).pow 2
  have hu2_c : Continuous (fun z => (u z).2 ^ 2) := (continuous_snd.comp hu_cd.continuous).pow 2
  have hf2_c : Continuous (fun z => (f z) ^ 2) := hf.continuous.pow 2
  have hu1_p : Periodic2 (fun z => (u z).1 ^ 2) := fun a b =>
    ⟨by dsimp only; rw [(hu_per a b).1], by dsimp only; rw [(hu_per a b).2]⟩
  have hu2_p : Periodic2 (fun z => (u z).2 ^ 2) := fun a b =>
    ⟨by dsimp only; rw [(hu_per a b).1], by dsimp only; rw [(hu_per a b).2]⟩
  have hf2_p : Periodic2 (fun z => (f z) ^ 2) := fun a b =>
    ⟨by dsimp only; rw [(hfp a b).1], by dsimp only; rw [(hfp a b).2]⟩
  have h1 : ∫ z in cell, (u z).1 ^ 2 ≤ ∫ z in cell, (f z) ^ 2 := by
    rw [setIntegral_cell_eq_Q_real hu1_c hu1_p, setIntegral_cell_eq_Q_real hf2_c hf2_p]
    exact hu1_le
  have h2 : ∫ z in cell, (u z).2 ^ 2 ≤ ∫ z in cell, (f z) ^ 2 := by
    rw [setIntegral_cell_eq_Q_real hu2_c hu2_p, setIntegral_cell_eq_Q_real hf2_c hf2_p]
    exact hu2_le
  have hpt : ∀ z ∈ cell, ‖u z‖ ^ 2 ≤ (u z).1 ^ 2 + (u z).2 ^ 2 := fun z _ => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |(u z).1| |(u z).2| with hle | hle
    · rw [max_eq_right hle, sq_abs]; nlinarith [sq_nonneg (u z).1]
    · rw [max_eq_left hle, sq_abs]; nlinarith [sq_nonneg (u z).2]
  have hint_lhs : IntegrableOn (fun z => ‖u z‖ ^ 2) cell :=
    (hu_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell
  have hint_rhs : IntegrableOn (fun z => (u z).1 ^ 2 + (u z).2 ^ 2) cell :=
    (hu1_c.add hu2_c).continuousOn.integrableOn_compact isCompact_cell
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_cell hpt
  rw [integral_add (hu1_c.continuousOn.integrableOn_compact isCompact_cell)
    (hu2_c.continuousOn.integrableOn_compact isCompact_cell)] at hmono
  linarith

lemma integral_cell_ibp_div_free {φ P : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hφ : SP φ) (hP : SP P) (hu_sm : ContDiff ℝ ∞ u) (hu_per : Periodic2 u)
    (hdiv : ∀ z, (fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2 = 0) :
    ∫ y in cell, φ y * (-(fderiv ℝ P y (u y))) = ∫ y in cell, (fderiv ℝ φ y (u y)) * P y := by
  have hu1 : SP (fun z => (u z).1) := ⟨contDiff_fst.comp hu_sm, hu_per.comp Prod.fst⟩
  have hu2 : SP (fun z => (u z).2) := ⟨contDiff_snd.comp hu_sm, hu_per.comp Prod.snd⟩
  have hdiv_pd : ∀ y, pd true (fun z => (u z).1) y + pd false (fun z => (u z).2) y = 0 := by
    intro y
    have hdiff : DifferentiableAt ℝ u y := hu_sm.differentiable (by simp) y
    have e1 : pd true (fun z => (u z).1) y = (fderiv ℝ u y (1, 0)).1 := by
      unfold pd; rw [hdiff.hasFDerivAt.fst.fderiv]; rfl
    have e2 : pd false (fun z => (u z).2) y = (fderiv ℝ u y (0, 1)).2 := by
      unfold pd; rw [hdiff.hasFDerivAt.snd.fderiv]; rfl
    rw [e1, e2]; exact hdiv y
  have hdecomp : ∀ {f : ℝ × ℝ → ℝ}, SP f → ∀ y,
      fderiv ℝ f y (u y) = (u y).1 * pd true f y + (u y).2 * pd false f y := by
    intro f _ y
    have hv : u y = (u y).1 • ((1, 0) : ℝ × ℝ) + (u y).2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hlhs_sp : SP (fun y => φ y * (-(fderiv ℝ P y (u y)))) := by
    have heq : (fun y => φ y * (-(fderiv ℝ P y (u y)))) =
        fun y => φ y * (-( (u y).1 * pd true P y + (u y).2 * pd false P y )) :=
      funext fun y => by rw [hdecomp hP y]
    rw [heq]; exact hφ.mul ((hu1.mul (hP.pd true)).add (hu2.mul (hP.pd false))).neg
  have hrhs_sp : SP (fun y => (fderiv ℝ φ y (u y)) * P y) := by
    have heq : (fun y => (fderiv ℝ φ y (u y)) * P y) =
        fun y => ((u y).1 * pd true φ y + (u y).2 * pd false φ y) * P y :=
      funext fun y => by rw [hdecomp hφ y]
    rw [heq]; exact ((hu1.mul (hφ.pd true)).add (hu2.mul (hφ.pd false))).mul hP
  rw [setIntegral_cell_eq_Q_real hlhs_sp.continuous hlhs_sp.per,
    setIntegral_cell_eq_Q_real hrhs_sp.continuous hrhs_sp.per]
  -- On `Q`, `pd true (φ * P * u₁) + pd false (φ * P * u₂) = (∇φ·u) P + φ (∇P·u) + φ P (div u)`
  have hi1 := integral_pd ((hφ.mul hP).mul hu1) true
  have hi2 := integral_pd ((hφ.mul hP).mul hu2) false
  have hsum0 : ∫ y in Q, (pd true (fun z => (φ z * P z) * (u z).1) y +
      pd false (fun z => (φ z * P z) * (u z).2) y) = 0 := by
    rw [integral_add (((hφ.mul hP).mul hu1).pd true).integrableOn
      (((hφ.mul hP).mul hu2).pd false).integrableOn, hi1, hi2, add_zero]
  have hpt : ∀ y, pd true (fun z => (φ z * P z) * (u z).1) y +
      pd false (fun z => (φ z * P z) * (u z).2) y =
      (fderiv ℝ φ y (u y)) * P y - φ y * (-(fderiv ℝ P y (u y))) := by
    intro y
    have h1 := congrFun (pd_mul (hφ.mul hP) hu1 true) y
    have h2 := congrFun (pd_mul hφ hP true) y
    have h3 := congrFun (pd_mul (hφ.mul hP) hu2 false) y
    have h4 := congrFun (pd_mul hφ hP false) y
    rw [h1, h2, h3, h4, hdecomp hφ y, hdecomp hP y]
    have hd0 := hdiv_pd y
    linear_combination (φ y * P y) * hd0
  simp_rw [hpt] at hsum0
  rw [integral_sub hrhs_sp.integrableOn hlhs_sp.integrableOn] at hsum0
  linarith

/-! ### 2. Dyadic annulus summation on `cell` -/

lemma cell_subset_disk_five : cell ⊆ disk 5 := by
  intro y hy
  have h1 : |y.1| ≤ π := abs_le.2 hy.1
  have h2 : |y.2| ≤ π := abs_le.2 hy.2
  show √(y.1 ^ 2 + y.2 ^ 2) < 5
  rw [Real.sqrt_lt' (by norm_num)]
  have s1 : y.1 ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have s2 : y.2 ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hpi : π < 3.15 := pi_lt_d2
  nlinarith [pi_pos]

lemma measurableSet_annulus_elen (a b : ℝ) :
    MeasurableSet ({y : ℝ × ℝ | y ∈ cell ∧ a ≤ elen y ∧ elen y < b}) := by
  have he : Measurable elen :=
    Real.continuous_sqrt.measurable.comp
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
  exact measurableSet_cell.inter ((measurableSet_le measurable_const he).inter
    (measurableSet_lt he measurable_const))

lemma five_le_two_pow_ceil_mul {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (5 : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (log (5 / r₀) / log 2) + 1) * r₀ := by
  set M : ℕ := Nat.ceil (log (5 / r₀) / log 2) + 1
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hceil : log (5 / r₀) / log 2 ≤ (M : ℝ) := by
    have h1 : log (5 / r₀) / log 2 ≤ (Nat.ceil (log (5 / r₀) / log 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (log (5 / r₀) / log 2) : ℝ) ≤ (M : ℝ) := by
      simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hmul : log (5 / r₀) ≤ (M : ℝ) * log 2 := (div_le_iff₀ hlog2).1 hceil
  have hexp : 5 / r₀ ≤ (2 : ℝ) ^ M := by
    calc 5 / r₀ = exp (log (5 / r₀)) := (exp_log (by positivity)).symm
      _ ≤ exp ((M : ℝ) * log 2) := exp_le_exp.2 hmul
      _ = (2 : ℝ) ^ (M : ℝ) := by rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      _ = (2 : ℝ) ^ M := rpow_natCast 2 M
  exact (div_le_iff₀ hr₀).1 hexp

/-- Partition `cell \ disk r₀` into `M` dyadic annuli
`A_m = {y ∈ cell | 2^m r₀ ≤ elen y < 2^{m+1} r₀}` whenever `5 ≤ 2^M r₀`. -/
lemma dyadic_annulus_sum_le {r₀ : ℝ} (hr₀ : 0 < r₀) {M : ℕ} (h2M : (5 : ℝ) ≤ (2 : ℝ) ^ M * r₀)
    {g : ℝ × ℝ → ℝ} (hg_int : IntegrableOn g cell) (hg_nn : ∀ y ∈ cell, 0 ≤ g y)
    {B : ℕ → ℝ}
    (hB : ∀ m : ℕ, ∫ y in {y : ℝ × ℝ | y ∈ cell ∧ (2 : ℝ) ^ m * r₀ ≤ elen y ∧
        elen y < (2 : ℝ) ^ (m + 1) * r₀}, g y ≤ B m) :
    ∫ y in cell \ disk r₀, g y ≤ ∑ m ∈ Finset.range M, B m := by
  set A : ℕ → Set (ℝ × ℝ) := fun m =>
    {y : ℝ × ℝ | y ∈ cell ∧ (2 : ℝ) ^ m * r₀ ≤ elen y ∧ elen y < (2 : ℝ) ^ (m + 1) * r₀}
  have hcov : cell \ disk r₀ ⊆ ⋃ m ∈ Finset.range M, A m := by
    intro y hy
    have hge : r₀ ≤ elen y := not_lt.1 hy.2
    have hlt5 : elen y < 5 := cell_subset_disk_five hy.1
    have hltM : elen y < (2 : ℝ) ^ M * r₀ := lt_of_lt_of_le hlt5 h2M
    have hne : ∃ k : ℕ, elen y < (2 : ℝ) ^ k * r₀ := ⟨M, hltM⟩
    let k := Nat.find hne
    have hk_lt : elen y < (2 : ℝ) ^ k * r₀ := Nat.find_spec hne
    have hk_le : k ≤ M := Nat.find_min' hne hltM
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hk_lt
      linarith
    have hmin : (2 : ℝ) ^ (k - 1) * r₀ ≤ elen y :=
      not_lt.1 (Nat.find_min hne (show k - 1 < k by omega))
    have hmax : elen y < (2 : ℝ) ^ (k - 1 + 1) * r₀ := by
      rwa [show k - 1 + 1 = k by omega]
    exact mem_biUnion (Finset.mem_range.2 (show k - 1 < M by omega)) ⟨hy.1, hmin, hmax⟩
  have hsub_cell : ∀ m, A m ⊆ cell := fun _ _ hy => hy.1
  have hsub_union : (⋃ m ∈ Finset.range M, A m) ⊆ cell :=
    iUnion₂_subset fun m _ => hsub_cell m
  have hmeas_union : MeasurableSet (⋃ m ∈ Finset.range M, A m) :=
    MeasurableSet.biUnion (Finset.range M).countable_toSet fun m _ => measurableSet_annulus_elen _ _
  have hmono : ∫ y in cell \ disk r₀, g y ≤ ∫ y in ⋃ m ∈ Finset.range M, A m, g y :=
    setIntegral_mono_set (hg_int.mono_set hsub_union)
      ((ae_restrict_iff' hmeas_union).2
        (Eventually.of_forall fun y hy => hg_nn y (hsub_union hy)))
      (Eventually.of_forall hcov)
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ) A := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right hpow hr₀.le
      linarith [hy₁.2.2, hy₂.2.1]
    · have hpow : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_right hpow hr₀.le
      linarith [hy₂.2.2, hy₁.2.1]
  have hbi : ∫ y in ⋃ m ∈ Finset.range M, A m, g y = ∑ m ∈ Finset.range M, ∫ y in A m, g y :=
    integral_biUnion_finset (Finset.range M) (fun m _ => measurableSet_annulus_elen _ _)
      hdisj (fun m _ => hg_int.mono_set (hsub_cell m))
  exact hmono.trans (hbi.le.trans (Finset.sum_le_sum fun m _ => hB m))

lemma dyadic_M_bound {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1) :
    ((Nat.ceil (log (5 / r₀) / log 2) + 1 : ℕ) : ℝ) ≤ 6 * (1 + max (log (1 / r₀)) 0) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ log 2 := by
    have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
      have habs := abs_le.1 h1
      linarith
    have := Real.log_le_log (exp_pos _) h2
    rwa [Real.log_exp] at this
  have hlog5 : log 5 ≤ 2 := by
    have h5 : (5 : ℝ) ≤ exp 2 := by
      have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h2 : (5 : ℝ) ≤ (2.5 : ℝ) ^ 2 := by norm_num
      have h25 : (2.5 : ℝ) ≤ exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at h
        linarith
      calc (5 : ℝ) ≤ (2.5 : ℝ) ^ 2 := h2
        _ ≤ (exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h25 2
        _ = exp 2 := by rw [← exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h5
    rwa [Real.log_exp] at this
  have hlog_split : log (5 / r₀) = log 5 + log (1 / r₀) := by
    rw [show (5 : ℝ) / r₀ = 5 * (1 / r₀) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog_nn : 0 ≤ log (1 / r₀) := Real.log_nonneg (by rw [one_le_div hr₀]; exact hr₀_le)
  have hceil_lt : (Nat.ceil (log (5 / r₀) / log 2) : ℝ) < log (5 / r₀) / log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)])
      (by linarith))
  have hdiv_le : log (5 / r₀) / log 2 ≤ 2 * (2 + log (1 / r₀)) := by
    rw [div_le_iff₀ (by linarith)]
    have hnn : 0 ≤ 2 + log (1 / r₀) := by linarith
    have : 2 * (2 + log (1 / r₀)) * (1 / 2 : ℝ) ≤ 2 * (2 + log (1 / r₀)) * log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (by positivity)
    linarith
  have hmax_eq : max (log (1 / r₀)) 0 = log (1 / r₀) := max_eq_left hlog_nn
  push_cast
  rw [hmax_eq]
  linarith

/-! ### 3. Local `L²` velocity bound from `(e:hessianmass)` -/

/-- If `θ` is smooth, periodic, even, and satisfies `(e:hessianmass)` on disks of radius
`r ∈ [r_min / 4, 5]`, then `u = velOf θ` satisfies
`‖u‖_{L²(disk r ∩ cell)} ≤ C_u * C_H * r² * (1 + log⁺(1 / r))` for all `r ∈ [r_min / 4, 5]`. -/
lemma vel_L2_disk_of_hessianmass :
    ∃ C_u : ℝ, 1 ≤ C_u ∧ ∀ (ϱ : GevreyBump) {r_min C_H : ℝ},
      0 < r_min → r_min ≤ 1 → 0 ≤ C_H →
      ∀ {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ},
      ContDiff ℝ ∞ θ → Periodic2 θ → (∀ z, θ (-z) = θ z) → IsSQGVelocity θ u →
      (∀ r, r_min / 4 ≤ r → r ≤ 5 → √(∫ y in disk r ∩ cell, (θ y) ^ 2) ≤ C_H * r ^ 2) →
      √(∫ y in cell, (θ y) ^ 2) ≤ C_H →
      ∀ r, r_min / 4 ≤ r → r ≤ 5 →
        √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2) ≤ C_u * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) := by
  obtain ⟨Ck, hCk, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  set C_u : ℝ := 128 + 192 * Ck ^ 3
  refine ⟨C_u, by
    have : 1 ≤ Ck ^ 3 := one_le_pow₀ hCk
    simp only [C_u]; linarith,
    fun ϱ {r_min C_H} hrmin hrmin1 hCH {θ u} hθ_sm hθ_per hθ_even hu_vel hloc hglob r hr_lo hr_hi => ?_⟩
  have hr_pos : 0 < r := by linarith
  have hlog_nn : 0 ≤ max (log (1 / r)) 0 := le_max_right _ _
  have hu_sm : ContDiff ℝ ∞ u := hu_vel.contDiff ⟨hθ_sm, hθ_per⟩
  by_cases hbig : 1 / 8 ≤ r
  · -- Large radius `r ≥ 1/8`: global Parseval bound suffices
    have hint_cell : IntegrableOn (fun y => ‖u y‖ ^ 2) cell :=
      (hu_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell
    have hmono : ∫ y in disk r ∩ cell, ‖u y‖ ^ 2 ≤ ∫ y in cell, ‖u y‖ ^ 2 :=
      setIntegral_mono_set hint_cell (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall inter_subset_right)
    have hL2 := vel_L2_cell_le hθ_sm hθ_per hu_vel
    have hsq : √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2) ≤ 2 * C_H := by
      calc √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2)
          ≤ √(2 * ∫ y in cell, (θ y) ^ 2) := Real.sqrt_le_sqrt (hmono.trans hL2)
        _ = √2 * √(∫ y in cell, (θ y) ^ 2) := Real.sqrt_mul zero_le_two _
        _ ≤ 2 * C_H := mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hglob
            (Real.sqrt_nonneg _) zero_le_two
    have h128 : 2 ≤ C_u * r ^ 2 := by
      have h1 : (1 / 64 : ℝ) ≤ r ^ 2 := by nlinarith
      have h2 : 128 ≤ C_u := by
        have : 1 ≤ Ck ^ 3 := one_le_pow₀ hCk
        simp only [C_u]; linarith
      nlinarith
    calc √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2) ≤ 2 * C_H := hsq
      _ ≤ (C_u * r ^ 2) * C_H := mul_le_mul_of_nonneg_right h128 hCH
      _ = C_u * C_H * r ^ 2 * 1 := by ring
      _ ≤ C_u * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · -- Small radius `r_min / 4 ≤ r < 1 / 8`: split `θ = θ_in + θ_out` with cutoff at radius `8 * r`
    push Not at hbig
    have h8r_pos : 0 < 8 * r := by linarith
    have h8r_le1 : 8 * r ≤ 1 := by linarith
    have hψ := cutoffAt_isCutoff ϱ h8r_pos h8r_le1
    set ψ : ℝ × ℝ → ℝ := cutoffAt ϱ (8 * r)
    set θ_in : ℝ × ℝ → ℝ := fun y => (1 - ψ y) * θ y
    set θ_out : ℝ × ℝ → ℝ := fun y => ψ y * θ y
    have hψ_even : ∀ y, ψ (-y) = ψ y := fun y => by
      have hwrap_neg : ∀ s, |wrap (-s)| = |wrap s| := fun s => by
        by_cases hpi : |wrap s| = π
        · have h1' : wrap (-s) ∈ Icc (-π) π := abs_le.1 (abs_wrap_le_pi _)
          have hodd_k : ∃ k : ℤ, wrap (-s) + wrap s = 2 * π * k :=
            ⟨-(round (s / (2 * π)) + round (-s / (2 * π))), by unfold wrap; push_cast; ring⟩
          obtain ⟨k, hk⟩ := hodd_k
          rcases eq_or_eq_neg_of_abs_eq hpi with hs | hs
          · rw [hs] at hk
            have hk0 : k = 0 ∨ k = 1 := by
              have hki1 : (0 : ℤ) ≤ k := by exact_mod_cast (by nlinarith [h1'.1, pi_pos] : (0 : ℝ) ≤ k)
              have hki2 : k ≤ 1 := by exact_mod_cast (by nlinarith [h1'.2, pi_pos] : (k : ℝ) ≤ 1)
              omega
            rcases hk0 with rfl | rfl
            · simp at hk; rw [show wrap (-s) = -π by linarith, abs_neg, abs_of_pos pi_pos, hpi]
            · simp at hk; rw [show wrap (-s) = π by linarith, abs_of_pos pi_pos, hpi]
          · rw [hs] at hk
            have hk0 : k = 0 ∨ k = -1 := by
              have hki1 : (-1 : ℤ) ≤ k := by exact_mod_cast (by nlinarith [h1'.1, pi_pos] : (-1 : ℝ) ≤ k)
              have hki2 : k ≤ 0 := by exact_mod_cast (by nlinarith [h1'.2, pi_pos] : (k : ℝ) ≤ 0)
              omega
            rcases hk0 with rfl | rfl
            · simp at hk; rw [show wrap (-s) = π by linarith, abs_of_pos pi_pos, hpi]
            · simp at hk; rw [show wrap (-s) = -π by linarith, abs_neg, abs_of_pos pi_pos, hpi]
        · have hlt : |wrap s| < π := lt_of_le_of_ne (abs_wrap_le_pi s) hpi
          set k : ℤ := round (s / (2 * π))
          have hlt' : |(-s) - 2 * π * (-k : ℤ)| < π := by
            push_cast
            rw [show -s - 2 * π * -(k : ℝ) = -(s - 2 * π * (k : ℝ)) by ring, abs_neg]; exact hlt
          rw [wrap_eq_sub_of_abs_sub_lt_pi hlt']; push_cast
          rw [show -s - 2 * π * -(k : ℝ) = -wrap s by unfold wrap; ring, abs_neg]
      have htd : tdist2 (-y) = tdist2 y := by
        unfold tdist2; simp only [Prod.fst_neg, Prod.snd_neg]
        rw [← sq_abs (wrap (-y.1)), ← sq_abs (wrap (-y.2)), hwrap_neg y.1, hwrap_neg y.2, sq_abs, sq_abs]
      simp only [ψ, cutoffAt, htd]
    have hθin_sm : ContDiff ℝ ∞ θ_in := (contDiff_const.sub hψ.smooth).mul hθ_sm
    have hθout_sm : ContDiff ℝ ∞ θ_out := hψ.smooth.mul hθ_sm
    have hθin_per : Periodic2 θ_in := fun a b =>
      ⟨by dsimp only [θ_in]; rw [(hψ.periodic a b).1, (hθ_per a b).1],
       by dsimp only [θ_in]; rw [(hψ.periodic a b).2, (hθ_per a b).2]⟩
    have hθout_per : Periodic2 θ_out := fun a b =>
      ⟨by dsimp only [θ_out]; rw [(hψ.periodic a b).1, (hθ_per a b).1],
       by dsimp only [θ_out]; rw [(hψ.periodic a b).2, (hθ_per a b).2]⟩
    have hθout_even : ∀ y, θ_out (-y) = θ_out y := fun y => by
      simp only [θ_out, hψ_even y, hθ_even y]
    set u_in := velOf θ_in
    set u_out := velOf θ_out
    have hu_split : ∀ y, u y = u_in y + u_out y := by
      have hsum : θ = fun y => θ_in y + θ_out y := funext fun y => by simp only [θ_in, θ_out]; ring
      have hv_sum := isSQGVelocity_add hθin_sm.continuous hθout_sm.continuous
        (velOf_spec hθin_sm hθin_per) (velOf_spec hθout_sm hθout_per)
      rw [← hsum] at hv_sum
      exact congrFun (hu_vel.unique hv_sum)
    have huin_sm : ContDiff ℝ ∞ u_in := (velOf_spec hθin_sm hθin_per).contDiff ⟨hθin_sm, hθin_per⟩
    have huout_sm : ContDiff ℝ ∞ u_out := (velOf_spec hθout_sm hθout_per).contDiff ⟨hθout_sm, hθout_per⟩
    -- 1) Near part `u_in`: Parseval `L²` bound
    have hnear_L2 : √(∫ y in disk r ∩ cell, ‖u_in y‖ ^ 2) ≤ 128 * C_H * r ^ 2 := by
      have hint_in : IntegrableOn (fun y => ‖u_in y‖ ^ 2) cell :=
        (huin_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell
      have hmono := setIntegral_mono_set hint_in (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (inter_subset_right : disk r ∩ cell ⊆ cell))
      have hL2 := vel_L2_cell_le hθin_sm hθin_per (velOf_spec hθin_sm hθin_per)
      -- `θ_in` vanishes on `cell \ disk (8 * r)` and `|1 - ψ| ≤ 1`
      have hθin_le : ∫ y in cell, (θ_in y) ^ 2 ≤ ∫ y in disk (8 * r) ∩ cell, (θ y) ^ 2 := by
        have hmeas_d : MeasurableSet (disk (8 * r)) := measurableSet_disk (8 * r)
        have hpt : ∀ y ∈ cell, (θ_in y) ^ 2 ≤ (disk (8 * r)).indicator (fun z => (θ z) ^ 2) y := by
          intro y hy
          by_cases hd : y ∈ disk (8 * r)
          · rw [indicator_of_mem hd]
            dsimp only [θ_in]; rw [mul_pow]
            have h1 : (1 - ψ y) ^ 2 ≤ 1 := by have hr := hψ.range y; nlinarith
            exact mul_le_of_le_one_left (sq_nonneg _) h1
          · rw [indicator_of_notMem hd]
            have hψ1 := cutoffAt_eq_one_outside_disk ϱ h8r_pos hy (not_lt.1 hd)
            simp [θ_in, ψ, hψ1]
        have hint1 : IntegrableOn (fun y => (θ_in y) ^ 2) cell :=
          (hθin_sm.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell
        have hint2 : IntegrableOn ((disk (8 * r)).indicator (fun z => (θ z) ^ 2)) cell :=
          ((hθ_sm.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).indicator hmeas_d
        have hm := setIntegral_mono_on hint1 hint2 measurableSet_cell hpt
        rwa [setIntegral_indicator hmeas_d, inter_comm] at hm
      have hloc8 := hloc (8 * r) (by linarith) (by linarith)
      calc √(∫ y in disk r ∩ cell, ‖u_in y‖ ^ 2)
          ≤ √(2 * ∫ y in disk (8 * r) ∩ cell, (θ y) ^ 2) :=
            Real.sqrt_le_sqrt (hmono.trans (hL2.trans (mul_le_mul_of_nonneg_left hθin_le zero_le_two)))
        _ = √2 * √(∫ y in disk (8 * r) ∩ cell, (θ y) ^ 2) := Real.sqrt_mul zero_le_two _
        _ ≤ 2 * (C_H * (8 * r) ^ 2) :=
            mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) hloc8
              (Real.sqrt_nonneg _) zero_le_two
        _ = 128 * C_H * r ^ 2 := by ring
    -- 2) Far part `u_out`: vanishes at `0`, MVT on `ball 0 r`, dyadic annulus bound on `fderiv`
    have huout_0 : u_out 0 = 0 := velOf_zero_of_even hθout_sm hθout_per hθout_even
    have hθout_van : ∀ y ∈ cell, y ∈ ball (0 : ℝ × ℝ) (4 * r) → θ_out y = 0 := by
      intro y _ hy
      have hψ0 := cutoffAt_zero_on_ball_half ϱ h8r_pos h8r_le1 (by simpa [show 8 * r / 2 = 4 * r by ring] using hy)
      simp [θ_out, ψ, hψ0]
    have hfd_out_bd : ∀ w ∈ ball (0 : ℝ × ℝ) r,
        ‖fderiv ℝ u_out w‖ ≤ 96 * Ck ^ 3 * C_H * (1 + max (log (1 / r)) 0) := by
      intro w hw
      have h4r_pos : 0 < 4 * r := by linarith
      have h4r_le1 : 4 * r ≤ 1 := by linarith
      have hw_half : w ∈ ball (0 : ℝ × ℝ) (4 * r / 2) := by
        rw [mem_ball_zero_iff] at hw ⊢; linarith
      have hder := (iteratedFDeriv_vel_of_zero_near hθout_sm.continuous hθout_per
        (velOf_spec hθout_sm hθout_per) h4r_pos h4r_le1 hθout_van).2 1 w hw_half
      have h1_norm : ‖fderiv ℝ u_out w‖ = ‖iteratedFDeriv ℝ 1 u_out w‖ := by
        rw [norm_iteratedFDeriv_one]
      rw [h1_norm, hder]
      set K := cell \ ball (0 : ℝ × ℝ) (4 * r)
      have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
      have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
      have hker_cont : ContinuousOn (fun y => iteratedFDeriv ℝ 1 velKernel (w - y)) K := by
        have hopen := isOpen_annulus (2 * r)
        have hkc := velKernel_contDiffOn.mono (annulus_subset_offLattice (r := 2 * r) (by linarith))
        have hmaps : MapsTo (fun y : ℝ × ℝ => w - y) K (annulus (2 * r)) := by
          intro y hy
          have hy_ge : 4 * r ≤ ‖y‖ := by
            have : y ∉ ball (0 : ℝ × ℝ) (4 * r) := hy.2
            rwa [mem_ball_zero_iff, not_lt] at this
          have hw_lt : ‖w‖ < r := by rwa [mem_ball_zero_iff] at hw
          have hsub_ge : 3 * r < ‖w - y‖ := by
            have := norm_sub_norm_le y w; rw [norm_sub_rev] at this; linarith
          have hsub_le : ‖w - y‖ < 2 * π := by
            have hy_pi := norm_le_pi_of_mem_cell hy.1
            have := norm_sub_le w y; linarith [pi_gt_three]
          exact ⟨by linarith, hsub_le⟩
        have hkm : ContinuousOn (iteratedFDeriv ℝ 1 velKernel) (annulus (2 * r)) :=
          (hkc.continuousOn_iteratedFDerivWithin (mod_cast le_top) hopen.uniqueDiffOn).congr
            fun z hz => (iteratedFDerivWithin_of_isOpen 1 hopen hz).symm
        exact hkm.comp (continuous_const.sub continuous_id).continuousOn hmaps
      have hpt : ∀ y ∈ K, ‖θ_out y • iteratedFDeriv ℝ 1 velKernel (w - y)‖ ≤
          (Ck ^ 3 / elen y ^ 3) * |θ y| := by
        intro y hy
        rw [norm_smul, Real.norm_eq_abs]
        have hθo : |θ_out y| ≤ |θ y| := by
          dsimp only [θ_out]; rw [abs_mul, abs_of_nonneg (hψ.range y).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ.range y).2
        have hk1 := hkb 1 h4r_pos h4r_le1 (by simpa [show 4 * r / 4 = r by ring] using hw) hy
        simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hk1
        have hstep := mul_le_mul hθo hk1 (norm_nonneg _) (abs_nonneg _)
        linarith
      -- Notice `θ_out y = 0` on `disk (4 * r)`? Wait: on `ball 0 (4 * r)` we already excluded it,
      -- and `K ⊆ cell \ disk (4 * r)`? No, `ball 0 (4 * r) ⊆ disk (4 * √2 * r)` and `disk (4 * r) ⊆ ball 0 (4 * r)`!
      -- YES! `disk (4 * r) ⊆ ball 0 (4 * r)` because `‖y‖ ≤ elen y`!
      -- So `K = cell \ ball 0 (4 * r) ⊆ cell \ disk (4 * r)`!
      have hK_sub : K ⊆ cell \ disk (4 * r) := fun y hy =>
        ⟨hy.1, fun hd => hy.2 (by rw [mem_ball_zero_iff]; exact (norm_le_elen y).trans_lt hd)⟩
      have hg_int : IntegrableOn (fun y => (Ck ^ 3 / elen y ^ 3) * |θ y|) (cell \ disk (4 * r)) := by
        have hcomp_d : IsCompact (cell \ disk (4 * r)) := by
          refine isCompact_cell.diff ?_
          have he : Continuous elen :=
            Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
          exact isOpen_lt he continuous_const
        have hcont : ContinuousOn (fun y => (Ck ^ 3 / elen y ^ 3) * |θ y|) (cell \ disk (4 * r)) := by
          have he : Continuous elen :=
            Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
          refine (continuousOn_const.div (he.continuousOn.pow 3) fun y hy => ?_).mul hθ_sm.continuous.abs.continuousOn
          have hge : 4 * r ≤ elen y := not_lt.1 hy.2
          exact pow_ne_zero 3 (by linarith)
        exact hcont.integrableOn_compact hcomp_d
      have hnorm_le : ‖∫ y in K, θ_out y • iteratedFDeriv ℝ 1 velKernel (w - y)‖ ≤
          ∫ y in cell \ disk (4 * r), (Ck ^ 3 / elen y ^ 3) * |θ y| := by
        have h1 := norm_integral_le_integral_norm
          (f := fun y => θ_out y • iteratedFDeriv ℝ 1 velKernel (w - y)) (μ := volume.restrict K)
        have h2 := setIntegral_mono_on
          (((hθout_sm.continuous.continuousOn.smul hker_cont).norm).integrableOn_compact hK_comp)
          (hg_int.mono_set hK_sub) hK_meas hpt
        have h3 := setIntegral_mono_set hg_int
          (Eventually.of_forall fun y => mul_nonneg (div_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (Real.sqrt_nonneg _) 3)) (abs_nonneg _))
          (Eventually.of_forall hK_sub)
        exact h1.trans (h2.trans h3)
      -- Apply dyadic annulus sum on `cell \ disk (4 * r)`!
      set g_ind : ℝ × ℝ → ℝ := (cell \ disk (4 * r)).indicator (fun y => (Ck ^ 3 / elen y ^ 3) * |θ y|)
      have hg_cell : IntegrableOn g_ind cell := by
        have hmeas_cd : MeasurableSet (cell \ disk (4 * r)) :=
          measurableSet_cell.diff (measurableSet_disk (4 * r))
        rw [← integrable_indicator_iff measurableSet_cell]
        have heq : cell.indicator g_ind = (cell \ disk (4 * r)).indicator (fun y => (Ck ^ 3 / elen y ^ 3) * |θ y|) := by
          funext y
          by_cases h1 : y ∈ cell \ disk (4 * r)
          · simp only [g_ind, indicator_of_mem h1.1, indicator_of_mem h1]
          · by_cases h2 : y ∈ cell
            · simp only [g_ind, indicator_of_mem h2, indicator_of_notMem h1]
            · simp only [g_ind, indicator_of_notMem h2, indicator_of_notMem h1]
        rw [heq, integrable_indicator_iff hmeas_cd]
        exact hg_int
      have hdyad := dyadic_annulus_sum_le (r₀ := 4 * r) h4r_pos (five_le_two_pow_ceil_mul h4r_pos) hg_cell
        (fun y _ => indicator_nonneg (fun z _ => mul_nonneg (div_nonneg (pow_nonneg (by linarith) 3)
          (pow_nonneg (Real.sqrt_nonneg _) 3)) (abs_nonneg _)) y)
        (B := fun _ => 16 * Ck ^ 3 * C_H) (fun m => by
          set rm := (2 : ℝ) ^ m * (4 * r)
          set Am := {y : ℝ × ℝ | y ∈ cell ∧ rm ≤ elen y ∧ elen y < (2 : ℝ) ^ (m + 1) * (4 * r)}
          have hrm_pos : 0 < rm := by positivity
          have h2rm : (2 : ℝ) ^ (m + 1) * (4 * r) = 2 * rm := by simp only [rm, pow_succ]; ring
          have hAm_meas : MeasurableSet Am := measurableSet_annulus_elen _ _
          have hAm_sub_cell : Am ⊆ cell := fun _ hy => hy.1
          have hAm_sub_d : Am ⊆ disk (2 * rm) ∩ cell := fun y hy => ⟨h2rm ▸ hy.2.2, hy.1⟩
          have hAm_fin : volume Am ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono hAm_sub_cell)
              (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell)).ne
          have hpt_m : ∀ y ∈ Am, g_ind y ≤ (Ck ^ 3 / rm ^ 3) * |θ y| := by
            intro y hy
            have hy_mem : y ∈ cell \ disk (4 * r) := ⟨hy.1, fun hd => by
              have h1 : 4 * r ≤ rm := le_mul_of_one_le_left h4r_pos.le (one_le_pow₀ (by norm_num))
              have h2 : elen y < 4 * r := hd
              linarith [hy.2.1]⟩
            dsimp only [g_ind]; rw [indicator_of_mem hy_mem]
            have hdiv : Ck ^ 3 / elen y ^ 3 ≤ Ck ^ 3 / rm ^ 3 :=
              div_le_div_of_nonneg_left (pow_nonneg (by linarith) 3) (pow_pos hrm_pos 3)
                (pow_le_pow_left₀ hrm_pos.le hy.2.1 3)
            exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
          have hθ_abs_Am : IntegrableOn (fun y => |θ y|) Am :=
            (hθ_sm.continuous.abs.continuousOn.integrableOn_compact isCompact_cell).mono_set hAm_sub_cell
          have hθ_sq_Am : IntegrableOn (fun y => (θ y) ^ 2) Am :=
            ((hθ_sm.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set hAm_sub_cell
          have hmono_m := setIntegral_mono_on (hg_cell.mono_set hAm_sub_cell)
            (hθ_abs_Am.const_mul (Ck ^ 3 / rm ^ 3)) hAm_meas hpt_m
          rw [integral_const_mul] at hmono_m
          have hcs := cauchy_schwarz_setIntegral hAm_meas hAm_fin hθ_sq_Am hθ_abs_Am
          have hvol_Am : √(volume.real Am) ≤ 4 * rm := by
            have h1 : volume.real Am ≤ volume.real (disk (2 * rm)) :=
              measureReal_mono (fun _ hy => h2rm ▸ hy.2.2) (volume_disk_ne_top (2 * rm))
            have h2 := volume_disk_le (2 * rm) (by positivity)
            calc √(volume.real Am) ≤ √(4 * (2 * rm) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
              _ = √((4 * rm) ^ 2) := by congr 1; ring
              _ = 4 * rm := Real.sqrt_sq (by positivity)
          have hL2_Am : √(∫ y in Am, (θ y) ^ 2) ≤ 4 * C_H * rm ^ 2 := by
            by_cases h5 : 2 * rm ≤ 5
            · have hmono_sq : ∫ y in Am, (θ y) ^ 2 ≤ ∫ y in disk (2 * rm) ∩ cell, (θ y) ^ 2 :=
                setIntegral_mono_set
                  (((hθ_sm.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
                    (inter_subset_right : disk (2 * rm) ∩ cell ⊆ cell))
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_d)
              have hrm_ge : r_min / 4 ≤ 2 * rm := by
                have : 4 * r ≤ rm := le_mul_of_one_le_left h4r_pos.le (one_le_pow₀ (by norm_num))
                linarith
              calc √(∫ y in Am, (θ y) ^ 2) ≤ √(∫ y in disk (2 * rm) ∩ cell, (θ y) ^ 2) :=
                    Real.sqrt_le_sqrt hmono_sq
                _ ≤ C_H * (2 * rm) ^ 2 := hloc (2 * rm) hrm_ge h5
                _ = 4 * C_H * rm ^ 2 := by ring
            · push Not at h5
              have hmono_sq : ∫ y in Am, (θ y) ^ 2 ≤ ∫ y in cell, (θ y) ^ 2 :=
                setIntegral_mono_set
                  ((hθ_sm.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell)
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_cell)
              have h1 : 1 ≤ 4 * rm ^ 2 := by nlinarith
              calc √(∫ y in Am, (θ y) ^ 2) ≤ √(∫ y in cell, (θ y) ^ 2) := Real.sqrt_le_sqrt hmono_sq
                _ ≤ C_H := hglob
                _ ≤ C_H * (4 * rm ^ 2) := le_mul_of_one_le_right hCH h1
                _ = 4 * C_H * rm ^ 2 := by ring
          have hstep : ∫ y in Am, |θ y| ≤ 16 * C_H * rm ^ 3 := by
            calc ∫ y in Am, |θ y| ≤ (4 * rm) * (4 * C_H * rm ^ 2) :=
                  hcs.trans (mul_le_mul hvol_Am hL2_Am (Real.sqrt_nonneg _) (by positivity))
              _ = 16 * C_H * rm ^ 3 := by ring
          calc ∫ y in Am, g_ind y ≤ (Ck ^ 3 / rm ^ 3) * (16 * C_H * rm ^ 3) :=
                hmono_m.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
            _ = 16 * Ck ^ 3 * C_H := by field_simp)
      have heq_ind : ∫ y in cell \ disk (4 * r), g_ind y =
          ∫ y in cell \ disk (4 * r), (Ck ^ 3 / elen y ^ 3) * |θ y| :=
        setIntegral_congr_fun (measurableSet_cell.diff (measurableSet_disk (4 * r)))
          fun y hy => indicator_of_mem hy _
      rw [heq_ind, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdyad
      have hM_le := dyadic_M_bound h4r_pos h4r_le1
      have hlog_mono : max (log (1 / (4 * r))) 0 ≤ max (log (1 / r)) 0 := by
        apply max_le_max_right 0
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left zero_le_one hr_pos (by linarith))
      calc ‖∫ y in K, θ_out y • iteratedFDeriv ℝ 1 velKernel (w - y)‖
          ≤ ((Nat.ceil (log (5 / (4 * r)) / log 2) + 1 : ℕ) : ℝ) * (16 * Ck ^ 3 * C_H) :=
            hnorm_le.trans hdyad
        _ ≤ (6 * (1 + max (log (1 / (4 * r))) 0)) * (16 * Ck ^ 3 * C_H) :=
            mul_le_mul_of_nonneg_right hM_le (by positivity)
        _ ≤ (6 * (1 + max (log (1 / r)) 0)) * (16 * Ck ^ 3 * C_H) := by gcongr
        _ = 96 * Ck ^ 3 * C_H * (1 + max (log (1 / r)) 0) := by ring
    -- MVT on `ball 0 r` gives pointwise bound on `disk r`, hence `L²` bound on `disk r ∩ cell`
    set B_out : ℝ := 96 * Ck ^ 3 * C_H * (1 + max (log (1 / r)) 0)
    have hBout_nn : 0 ≤ B_out := by positivity
    have huout_pt : ∀ z ∈ disk r, ‖u_out z‖ ≤ B_out * r := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℝ × ℝ) r := by
        rw [mem_ball_zero_iff]; exact (norm_le_elen z).trans_lt hz
      have h0_ball : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := by
        rw [mem_ball_zero_iff, norm_zero]; exact hr_pos
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := ball (0 : ℝ × ℝ) r) (f := u_out) (C := B_out)
        (fun w _ => huout_sm.differentiable (by simp) w) hfd_out_bd (convex_ball 0 r) h0_ball hz_ball
      rw [huout_0, sub_zero, sub_zero] at hmvt
      have hz_le : ‖z‖ ≤ r := (norm_le_elen z).trans hz.le
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_le hBout_nn)
    have hfar_L2 : √(∫ y in disk r ∩ cell, ‖u_out y‖ ^ 2) ≤ 2 * B_out * r ^ 2 := by
      have hmeas_dc : MeasurableSet (disk r ∩ cell) := (measurableSet_disk r).inter measurableSet_cell
      have hfin_dc : volume (disk r ∩ cell) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_right)
          (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) isCompact_cell)).ne
      have hint_out : IntegrableOn (fun y => ‖u_out y‖ ^ 2) (disk r ∩ cell) :=
        ((huout_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
          inter_subset_right
      have hmono := setIntegral_mono_on hint_out (integrableOn_const (C := (B_out * r) ^ 2) (hs := hfin_dc))
        hmeas_dc (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (huout_pt y hy.1) 2)
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hvol : volume.real (disk r ∩ cell) ≤ 4 * r ^ 2 :=
        (measureReal_mono inter_subset_left (volume_disk_ne_top r)).trans (volume_disk_le r hr_pos.le)
      calc √(∫ y in disk r ∩ cell, ‖u_out y‖ ^ 2)
          ≤ √(4 * r ^ 2 * (B_out * r) ^ 2) :=
            Real.sqrt_le_sqrt (hmono.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))
        _ = √((2 * B_out * r ^ 2) ^ 2) := by congr 1; ring
        _ = 2 * B_out * r ^ 2 := Real.sqrt_sq (by positivity)
    -- Triangle inequality in `L²(disk r ∩ cell)`
    have hL2_tri : √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2) ≤
        √(∫ y in disk r ∩ cell, ‖u_in y‖ ^ 2) + √(∫ y in disk r ∩ cell, ‖u_out y‖ ^ 2) := by
      set S := disk r ∩ cell
      have hS_meas : MeasurableSet S := (measurableSet_disk r).inter measurableSet_cell
      have hi1 : IntegrableOn (fun y => ‖u_in y‖ ^ 2) S :=
        ((huin_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set inter_subset_right
      have hi2 : IntegrableOn (fun y => ‖u_out y‖ ^ 2) S :=
        ((huout_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set inter_subset_right
      have hi_cross : IntegrableOn (fun y => ‖u_in y‖ * ‖u_out y‖) S :=
        ((huin_sm.continuous.norm.mul huout_sm.continuous.norm).continuousOn.integrableOn_compact
          isCompact_cell).mono_set inter_subset_right
      have hi_u : IntegrableOn (fun y => ‖u y‖ ^ 2) S :=
        ((hu_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set inter_subset_right
      -- Cauchy–Schwarz for `∫ ‖u_in‖ ‖u_out‖ ≤ √(∫ ‖u_in‖²) √(∫ ‖u_out‖²)`
      have hcs_ab : ∫ y in S, ‖u_in y‖ * ‖u_out y‖ ≤
          √(∫ y in S, ‖u_in y‖ ^ 2) * √(∫ y in S, ‖u_out y‖ ^ 2) := by
        set A := ∫ y in S, ‖u_in y‖ ^ 2
        set B := ∫ y in S, ‖u_out y‖ ^ 2
        set C := ∫ y in S, ‖u_in y‖ * ‖u_out y‖
        have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
        have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
        have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * C + B := fun s => by
          have hpt : ∀ y ∈ S, 0 ≤ s ^ 2 * ‖u_in y‖ ^ 2 + 2 * s * (‖u_in y‖ * ‖u_out y‖) + ‖u_out y‖ ^ 2 :=
            fun y _ => by nlinarith [sq_nonneg (s * ‖u_in y‖ + ‖u_out y‖)]
          have hint_q : IntegrableOn (fun y => s ^ 2 * ‖u_in y‖ ^ 2 + 2 * s * (‖u_in y‖ * ‖u_out y‖) + ‖u_out y‖ ^ 2) S :=
            ((hi1.const_mul (s ^ 2)).add (hi_cross.const_mul (2 * s))).add hi2
          have h0 : 0 ≤ ∫ y in S, (s ^ 2 * ‖u_in y‖ ^ 2 + 2 * s * (‖u_in y‖ * ‖u_out y‖) + ‖u_out y‖ ^ 2) :=
            setIntegral_nonneg hS_meas hpt
          have ha1 := integral_add ((hi1.const_mul (s ^ 2)).add (hi_cross.const_mul (2 * s))) hi2
          have ha2 := integral_add (hi1.const_mul (s ^ 2)) (hi_cross.const_mul (2 * s))
          simp only [Pi.add_apply] at ha1 ha2
          rw [ha1, ha2, integral_const_mul, integral_const_mul] at h0
          exact h0
        have hC2 : C ^ 2 ≤ A * B := by
          by_cases hA0 : A = 0
          · have h1 := hquad (-C)
            have h2 := hquad (-(B + 1))
            -- Wait: if A = 0, then 2 s C + B ≥ 0 for all s ∈ ℝ, so C = 0!
            by_contra hne
            have hC0 : C ≠ 0 := by intro hc; rw [hc, zero_pow two_ne_zero] at hne; exact hne (by positivity)
            have h3 := hquad (-(B + 1) / (2 * C))
            rw [hA0, mul_zero, zero_add] at h3
            have hcancel : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp
            linarith
          · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have h3 := hquad (-C / A)
            have hmul := mul_nonneg h3 hApos.le
            have halg : ((-C / A) ^ 2 * A + 2 * (-C / A) * C + B) * A = A * B - C ^ 2 := by
              field_simp; ring
            linarith
        rw [← Real.sqrt_mul hA]
        exact (le_abs_self C).trans (Real.abs_le_sqrt hC2)
      have hsq_le : ∫ y in S, ‖u y‖ ^ 2 ≤
          (√(∫ y in S, ‖u_in y‖ ^ 2) + √(∫ y in S, ‖u_out y‖ ^ 2)) ^ 2 := by
        have hpt : ∀ y ∈ S, ‖u y‖ ^ 2 ≤ ‖u_in y‖ ^ 2 + 2 * (‖u_in y‖ * ‖u_out y‖) + ‖u_out y‖ ^ 2 := by
          intro y _
          have h1 : ‖u y‖ ≤ ‖u_in y‖ + ‖u_out y‖ := hu_split y ▸ norm_add_le _ _
          have h2 : ‖u y‖ ^ 2 ≤ (‖u_in y‖ + ‖u_out y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith
        have hmono := setIntegral_mono_on hi_u ((hi1.add (hi_cross.const_mul 2)).add hi2) hS_meas hpt
        have ha1 := integral_add (hi1.add (hi_cross.const_mul 2)) hi2
        have ha2 := integral_add hi1 (hi_cross.const_mul 2)
        simp only [Pi.add_apply] at hmono ha1 ha2
        rw [ha1, ha2, integral_const_mul] at hmono
        have hsq1 : √(∫ y in S, ‖u_in y‖ ^ 2) ^ 2 = ∫ y in S, ‖u_in y‖ ^ 2 :=
          Real.sq_sqrt (integral_nonneg fun y => sq_nonneg ‖u_in y‖)
        have hsq2 : √(∫ y in S, ‖u_out y‖ ^ 2) ^ 2 = ∫ y in S, ‖u_out y‖ ^ 2 :=
          Real.sq_sqrt (integral_nonneg fun y => sq_nonneg ‖u_out y‖)
        nlinarith
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    calc √(∫ y in disk r ∩ cell, ‖u y‖ ^ 2)
        ≤ 128 * C_H * r ^ 2 + 2 * B_out * r ^ 2 := hL2_tri.trans (add_le_add hnear_L2 hfar_L2)
      _ = 128 * C_H * r ^ 2 * 1 + 192 * Ck ^ 3 * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) := by
          simp only [B_out]; ring
      _ ≤ 128 * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) +
            192 * Ck ^ 3 * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
      _ = C_u * C_H * r ^ 2 * (1 + max (log (1 / r)) 0) := by simp only [C_u]; ring

/-! ### 4. Cutoff time derivative, test kernel spatial gradient, and `d/dt M^o` bound -/

/-- Uniform bound on `|ϱ'(s) * s|` for a Gevrey bump `ϱ`. -/
lemma exists_bump_deriv_mul_bound (ϱ : GevreyBump) :
    ∃ C_ϱ : ℝ, 1 ≤ C_ϱ ∧ ∀ s : ℝ, |deriv ϱ.toFun s * s| ≤ C_ϱ ∧ |deriv ϱ.toFun s| ≤ C_ϱ := by
  obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
  have hcomp : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hcont : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max B 0) 1, le_max_right _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 1
  · have hmem : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 hs
    have hd : |deriv ϱ.toFun s| ≤ max (max B 0) 1 := by
      have := hB s hmem; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans hd, hd⟩
  · push Not at hs
    have hloc : ϱ.toFun =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {u : ℝ | r0 < |u|} := isOpen_lt continuous_const continuous_abs
      refine Filter.mem_of_superset (hopen.mem_nhds (by show r0 < |s|; linarith)) fun u hu => ?_
      exact hsupp u hu.le
    have hd0 : deriv ϱ.toFun s = 0 := by
      rw [hloc.deriv_eq, deriv_const]
    have hpos : 0 ≤ max (max B 0) 1 := le_trans zero_le_one (le_max_right _ _)
    simp [hd0, hpos]

/-- Time derivative of `s ↦ cutoffAt ϱ (r s) y` when `r` has derivative `r'` at `t`. -/
lemma cutoffAt_hasDerivAt_radius (ϱ : GevreyBump) {r : ℝ → ℝ} {t r' : ℝ}
    (hr_pos : 0 < r t) (hr_deriv : HasDerivAt r r' t) (y : ℝ × ℝ) :
    HasDerivAt (fun s => cutoffAt ϱ (r s) y)
      (2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' / r t)) t := by
  have h1 : HasDerivAt (fun s => tdist2 y / r s ^ 2)
      (tdist2 y * (-(2 * r t * r') / (r t ^ 2) ^ 2)) t := by
    have hsq : HasDerivAt (fun s => r s ^ 2) (2 * r t * r') t := by
      have h := hr_deriv.pow 2
      have heq : (fun s => r s ^ 2) = r ^ 2 := rfl
      rw [heq]; convert h using 1; ring
    have hinv : HasDerivAt (fun s => (r s ^ 2)⁻¹) (-(2 * r t * r') / (r t ^ 2) ^ 2) t :=
      hsq.inv (pow_ne_zero 2 hr_pos.ne')
    have hmul : HasDerivAt (fun s => tdist2 y * (r s ^ 2)⁻¹)
        (tdist2 y * (-(2 * r t * r') / (r t ^ 2) ^ 2)) t :=
      hinv.const_mul (tdist2 y)
    have heq : (fun s => tdist2 y / r s ^ 2) = fun s => tdist2 y * (r s ^ 2)⁻¹ :=
      funext fun s => div_eq_mul_inv _ _
    rwa [heq]
  have h2 : HasDerivAt (fun s => ϱ.toFun (tdist2 y / r s ^ 2))
      (deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y * (-(2 * r t * r') / (r t ^ 2) ^ 2))) t :=
    (ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp t h1
  have h3 : HasDerivAt (fun s => 1 - ϱ.toFun (tdist2 y / r s ^ 2))
      (0 - deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y * (-(2 * r t * r') / (r t ^ 2) ^ 2))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h2
  have hval : 0 - deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y * (-(2 * r t * r') / (r t ^ 2) ^ 2)) =
      2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' / r t) := by
    have := hr_pos.ne'; field_simp; ring
  rw [hval] at h3
  exact h3

/-- The smooth periodic test kernel `φ_{ab}(y) = cutoffAt ϱ r y * (fderiv ℝ velKernel (-y) e_b).a`
vanishes on `ball 0 (r / 2)` and satisfies `‖fderiv ℝ φ_{ab} y‖ ≤ C_φ / elen y ^ 4` on `cell \ ball 0 (r / 2)`. -/
lemma testKernel_sp_and_grad_bound (ϱ : GevreyBump) :
    ∃ C_φ : ℝ, 1 ≤ C_φ ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ (a b : Fin 2),
      let eb : ℝ × ℝ := if b = 0 then (1, 0) else (0, 1)
      let proj : ℝ × ℝ → ℝ := if a = 0 then Prod.fst else Prod.snd
      let φ : ℝ × ℝ → ℝ := fun y => cutoffAt ϱ r y * proj (fderiv ℝ velKernel (-y) eb)
      SP φ ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) (r / 2), φ y = 0) ∧
      (∀ y ∈ cell \ ball (0 : ℝ × ℝ) (r / 2), ‖fderiv ℝ φ y‖ ≤ C_φ / elen y ^ 4) := by
  obtain ⟨Ck, hCk, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  obtain ⟨C_ϱ, hC_ϱ, hϱ_bd⟩ := exists_bump_deriv_mul_bound ϱ
  set C_φ : ℝ := 16 * (C_ϱ + 1) * Ck ^ 4
  refine ⟨C_φ, by
    have : 1 ≤ Ck ^ 4 := one_le_pow₀ hCk
    simp only [C_φ]; nlinarith,
    fun {r} hr hr1 a b => ?_⟩
  intro eb proj φ
  have hψ := cutoffAt_isCutoff ϱ hr hr1
  have hproj_clm : ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, (∀ v, L v = proj v) ∧ ‖L‖ ≤ 1 := by
    by_cases ha : a = 0
    · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun v => by simp [proj, ha],
        ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ⟩
    · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun v => by simp [proj, ha],
        ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ⟩
  obtain ⟨Lproj, hLproj, hLproj_n⟩ := hproj_clm
  have heb_n : ‖eb‖ = 1 := by
    by_cases hb : b = 0 <;> simp [eb, hb, Prod.norm_def]
  have hφ_van : ∀ y ∈ ball (0 : ℝ × ℝ) (r / 2), φ y = 0 := fun y hy => by
    simp [φ, cutoffAt_zero_on_ball_half ϱ hr hr1 hy]
  -- Smoothness of `φ` on `ℝ²`
  have hφ_sm : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy_lat : ∃ m n : ℤ, ‖y - (2 * π * m, 2 * π * n)‖ < r / 2
    · obtain ⟨m, n, hmn⟩ := hy_lat
      have hopen : IsOpen {w : ℝ × ℝ | ‖w - (2 * π * m, 2 * π * n)‖ < r / 2} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have hloc : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset (hopen.mem_nhds hmn) fun w hw => ?_
        have hψ0 : cutoffAt ϱ r w = 0 := by
          have hw' : w - (2 * π * m, 2 * π * n) ∈ ball (0 : ℝ × ℝ) (r / 2) := by
            rwa [mem_ball_zero_iff]
          have hper_int : ∀ (k l : ℤ) (z : ℝ × ℝ), cutoffAt ϱ r (z + (2 * π * k, 2 * π * l)) = cutoffAt ϱ r z := by
            intro k l z
            have h1 : wrap (z.1 + 2 * π * k) = wrap z.1 := by
              unfold wrap
              have hpi : (2 * π : ℝ) ≠ 0 := by positivity
              have hdiv : (z.1 + 2 * π * k) / (2 * π) = z.1 / (2 * π) + k := by field_simp
              rw [hdiv, round_add_intCast]; push_cast; ring
            have h2 : wrap (z.2 + 2 * π * l) = wrap z.2 := by
              unfold wrap
              have hpi : (2 * π : ℝ) ≠ 0 := by positivity
              have hdiv : (z.2 + 2 * π * l) / (2 * π) = z.2 / (2 * π) + l := by field_simp
              rw [hdiv, round_add_intCast]; push_cast; ring
            simp only [cutoffAt, tdist2, Prod.fst_add, Prod.snd_add, h1, h2]
          have hshift := hper_int m n (w - (2 * π * m, 2 * π * n))
          have heq : (w - (2 * π * m, 2 * π * n)) + (2 * π * m, 2 * π * n) = w :=
            sub_add_cancel _ _
          rw [heq] at hshift
          rw [hshift]
          exact cutoffAt_zero_on_ball_half ϱ hr hr1 hw'
        simp [φ, hψ0]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
    · push Not at hy_lat
      have hball_off : Metric.ball (-y) (r / 2) ⊆ offLattice := by
        intro w hw p hp
        have h1 := hy_lat (-p.1) (-p.2)
        have hdist : ‖w - (-y)‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have heq : y - (2 * π * (-p.1 : ℤ), 2 * π * (-p.2 : ℤ)) = w - (-y) := by
          have hx : w.1 = 2 * π * p.1 := congrArg Prod.fst hp
          have hy' : w.2 = 2 * π * p.2 := congrArg Prod.snd hp
          ext
          · dsimp only [Prod.fst_sub, Prod.fst_neg]; rw [hx]; push_cast; ring
          · dsimp only [Prod.snd_sub, Prod.snd_neg]; rw [hy']; push_cast; ring
        rw [heq] at h1; linarith
      have hker_cd : ContDiffAt ℝ ∞ (fun w => fderiv ℝ velKernel (-w)) y := by
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ velKernel) (Metric.ball (-y) (r / 2)) :=
          (velKernel_contDiffOn.mono hball_off).fderiv_of_isOpen isOpen_ball (by simp)
        have hcomp : ContDiffAt ℝ ∞ (fderiv ℝ velKernel) (-y) :=
          hfd.contDiffAt (Metric.ball_mem_nhds (-y) (by positivity))
        exact hcomp.comp y contDiffAt_id.neg
      have hev_cd : ContDiffAt ℝ ∞ (fun w => proj (fderiv ℝ velKernel (-w) eb)) y := by
        have h1 : ContDiffAt ℝ ∞ (fun w => Lproj ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb) (fderiv ℝ velKernel (-w)))) y :=
          (Lproj.contDiff.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb).contDiff).contDiffAt.comp y hker_cd
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        simp [hLproj]
      exact hψ.smooth.contDiffAt.mul hev_cd
  -- Periodicity of `φ`
  have hφ_per : Periodic2 φ := by
    intro x₁ x₂
    have hshift : ∀ (m n : ℤ) (z : ℝ × ℝ),
        fderiv ℝ velKernel (-(z + (2 * π * m, 2 * π * n))) = fderiv ℝ velKernel (-z) := by
      intro m n z
      have h1 := iteratedFDeriv_velKernel_shift_int 1 (-m) (-n) (-z)
      have heq : ((-z).1 + (-m : ℤ) * (2 * π), (-z).2 + (-n : ℤ) * (2 * π)) =
          -(z + (2 * π * m, 2 * π * n)) := by
        ext <;> simp <;> ring
      rw [heq] at h1
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 := congrArg (fun M => M ![v]) h1
      simpa [iteratedFDeriv_one_apply] using h2
    constructor
    · dsimp only [φ]
      rw [(hψ.periodic x₁ x₂).1]
      have h1 := hshift 1 0 (x₁, x₂)
      simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, Prod.mk_add_mk, add_zero] at h1
      rw [h1]
    · dsimp only [φ]
      rw [(hψ.periodic x₁ x₂).2]
      have h1 := hshift 0 1 (x₁, x₂)
      simp only [Int.cast_one, mul_one, Int.cast_zero, mul_zero, Prod.mk_add_mk, add_zero] at h1
      rw [h1]
  refine ⟨⟨hφ_sm, hφ_per⟩, hφ_van, fun y hy => ?_⟩
  -- Gradient bound `‖fderiv ℝ φ y‖ ≤ C_φ / elen y ^ 4` for `y ∈ cell \ ball 0 (r / 2)`
  set K_ab : ℝ × ℝ → ℝ := fun w => proj (fderiv ℝ velKernel (-w) eb)
  have hy_ball_off : Metric.ball (-y) (r / 4) ⊆ offLattice := by
    intro w hw p hp
    have hy_ge : r / 2 ≤ ‖y‖ := by
      have : y ∉ ball (0 : ℝ × ℝ) (r / 2) := hy.2
      rwa [mem_ball_zero_iff, not_lt] at this
    have hdist : ‖w - (-y)‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_y : ‖w + y‖ < r / 4 := by simpa [sub_neg_eq_add] using hdist
    have hx : w.1 = 2 * π * p.1 := congrArg Prod.fst hp
    have hy' : w.2 = 2 * π * p.2 := congrArg Prod.snd hp
    have hm0 : p.1 = 0 := by
      have h1 : |y.1| ≤ π := abs_le.2 hy.1.1
      have h2 : |w.1 + y.1| < r / 4 := (Real.norm_eq_abs _ ▸ norm_fst_le (w + y)).trans_lt hw_y
      have h3 : |2 * π * (p.1 : ℝ)| < π + r / 4 := by
        rw [← hx]
        have := abs_add_le (w.1 + y.1) (-y.1)
        simp only [add_neg_cancel_right, abs_neg] at this
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
      have h4 : |(p.1 : ℝ)| < 1 := by nlinarith [pi_gt_three]
      have h5 : |p.1| < 1 := by exact_mod_cast h4
      have := abs_lt.1 h5; omega
    have hn0 : p.2 = 0 := by
      have h1 : |y.2| ≤ π := abs_le.2 hy.1.2
      have h2 : |w.2 + y.2| < r / 4 := (Real.norm_eq_abs _ ▸ norm_snd_le (w + y)).trans_lt hw_y
      have h3 : |2 * π * (p.2 : ℝ)| < π + r / 4 := by
        rw [← hy']
        have := abs_add_le (w.2 + y.2) (-y.2)
        simp only [add_neg_cancel_right, abs_neg] at this
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
      have h4 : |(p.2 : ℝ)| < 1 := by nlinarith [pi_gt_three]
      have h5 : |p.2| < 1 := by exact_mod_cast h4
      have := abs_lt.1 h5; omega
    have hw0 : w = 0 := by ext <;> simp [hx, hy', hm0, hn0]
    rw [hw0, zero_add] at hw_y; linarith
  have hK_cd : ContDiffAt ℝ ∞ K_ab y := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ velKernel) (Metric.ball (-y) (r / 4)) :=
      (velKernel_contDiffOn.mono hy_ball_off).fderiv_of_isOpen isOpen_ball (by simp)
    have hcomp : ContDiffAt ℝ ∞ (fderiv ℝ velKernel) (-y) :=
      hfd.contDiffAt (Metric.ball_mem_nhds (-y) (by positivity))
    have h1 : ContDiffAt ℝ ∞ (fun w => Lproj ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb) (fderiv ℝ velKernel (-w)))) y :=
      (Lproj.contDiff.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb).contDiff).contDiffAt.comp y
        (hcomp.comp y contDiffAt_id.neg)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [K_ab, hLproj])
  have hprod_fd : fderiv ℝ φ y =
      K_ab y • fderiv ℝ (cutoffAt ϱ r) y + cutoffAt ϱ r y • fderiv ℝ K_ab y := by
    have h1 := (hψ.smooth.differentiable (by simp) y).hasFDerivAt.mul
      (hK_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ φ y = cutoffAt ϱ r y • fderiv ℝ K_ab y + K_ab y • fderiv ℝ (cutoffAt ϱ r) y :=
      h1.fderiv
    rw [h2, add_comm]
  -- Bounds on `|K_ab y|` and `‖fderiv ℝ K_ab y‖` via `iteratedFDeriv_velKernel_sub_bound`
  have h0_ball : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (r / 2 / 4) := by
    rw [mem_ball_zero_iff, norm_zero]; positivity
  have hK1_bd : |K_ab y| ≤ Ck ^ 3 / elen y ^ 3 := by
    have h1 := hkb 1 (r := r / 2) (by positivity) (by linarith) h0_ball hy
    rw [zero_sub, norm_iteratedFDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, mul_one] at h1
    have h2 : |K_ab y| ≤ ‖fderiv ℝ velKernel (-y)‖ := by
      dsimp only [K_ab]; rw [← hLproj]
      calc |Lproj (fderiv ℝ velKernel (-y) eb)| = ‖Lproj (fderiv ℝ velKernel (-y) eb)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖Lproj‖ * ‖fderiv ℝ velKernel (-y) eb‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖fderiv ℝ velKernel (-y)‖ * ‖eb‖) :=
            mul_le_mul hLproj_n (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ = ‖fderiv ℝ velKernel (-y)‖ := by rw [heb_n, mul_one, one_mul]
    exact h2.trans h1
  have hK2_bd : ‖fderiv ℝ K_ab y‖ ≤ 2 * Ck ^ 4 / elen y ^ 4 := by
    have h1 := hkb 2 (r := r / 2) (by positivity) (by linarith) h0_ball hy
    rw [zero_sub] at h1
    simp only [Nat.factorial_two, Nat.cast_ofNat] at h1
    have hfd_K : fderiv ℝ K_ab y =
        (Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)).comp
          ((fderiv ℝ (fderiv ℝ velKernel) (-y)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) := by
      have hfd_vk : ContDiffOn ℝ ∞ (fderiv ℝ velKernel) (Metric.ball (-y) (r / 4)) :=
        (velKernel_contDiffOn.mono hy_ball_off).fderiv_of_isOpen isOpen_ball (by simp)
      have hdiff_vk : DifferentiableAt ℝ (fderiv ℝ velKernel) (-y) :=
        (hfd_vk.contDiffAt (Metric.ball_mem_nhds (-y) (by positivity))).differentiableAt (by simp)
      have hc1 := hdiff_vk.hasFDerivAt.comp y (hasFDerivAt_id y).neg
      have hc2 := (Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)).hasFDerivAt.comp y hc1
      have heq : K_ab = fun w => (Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)) (fderiv ℝ velKernel (-w)) :=
        funext fun w => by simp [K_ab, hLproj]
      rw [heq]; exact hc2.fderiv
    have hn_le : ‖fderiv ℝ K_ab y‖ ≤ ‖iteratedFDeriv ℝ 2 velKernel (-y)‖ := by
      rw [hfd_K]
      have hn1 : ‖Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h_ev : ‖ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
            simpa [heb_n] using ContinuousLinearMap.le_opNorm L eb
        exact (mul_le_mul hLproj_n h_ev (norm_nonneg _) zero_le_one).trans (by norm_num)
      have hn2 : ‖-(ContinuousLinearMap.id ℝ (ℝ × ℝ))‖ ≤ 1 := by
        rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      have hn3 : ‖fderiv ℝ (fderiv ℝ velKernel) (-y)‖ ≤ ‖iteratedFDeriv ℝ 2 velKernel (-y)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
        have h2eq : (fderiv ℝ (fderiv ℝ velKernel) (-y) v) w =
            iteratedFDeriv ℝ 2 velKernel (-y) ![v, w] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [h2eq]
        have hbd := (iteratedFDeriv ℝ 2 velKernel (-y)).le_opNorm ![v, w]
        have hprod : ∏ i : Fin 2, ‖(![v, w] : Fin 2 → ℝ × ℝ) i‖ = ‖v‖ * ‖w‖ := by
          rw [Fin.prod_univ_two]; simp
        rw [hprod] at hbd
        linarith
      calc ‖(Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)).comp
              ((fderiv ℝ (fderiv ℝ velKernel) (-y)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)))‖
          ≤ ‖Lproj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) eb)‖ *
              ‖(fderiv ℝ (fderiv ℝ velKernel) (-y)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ velKernel) (-y)‖ * ‖-(ContinuousLinearMap.id ℝ (ℝ × ℝ))‖) :=
            mul_le_mul hn1 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖iteratedFDeriv ℝ 2 velKernel (-y)‖ * 1) := by gcongr
        _ = ‖iteratedFDeriv ℝ 2 velKernel (-y)‖ := by rw [mul_one, one_mul]
    calc ‖fderiv ℝ K_ab y‖ ≤ ‖iteratedFDeriv ℝ 2 velKernel (-y)‖ := hn_le
      _ ≤ Ck ^ 4 * 2 / elen y ^ 4 := h1
      _ = 2 * Ck ^ 4 / elen y ^ 4 := by ring
  -- Bound `‖fderiv ℝ (cutoffAt ϱ r) y‖ ≤ 4 * C_ϱ / elen y` (vanishes for `elen y > r`!)
  have hψ_grad : ‖fderiv ℝ (cutoffAt ϱ r) y‖ ≤ 4 * C_ϱ / elen y := by
    by_cases hgt : r < elen y
    · -- Outside `disk r`, `cutoffAt ϱ r` is locally constant `1` on a neighborhood of `y`!
      -- Wait: `elen y > r` and `y ∈ cell` implies `tdist2 y = elen y ^ 2 > r ^ 2`, and `ϱ` is supported
      -- in `[-r0, r0]` with `r0 < 1`!
      obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
      have htd_y : tdist2 y = y.1 ^ 2 + y.2 ^ 2 := by
        unfold tdist2
        rw [← sq_abs (wrap y.1), PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.1), sq_abs,
          ← sq_abs (wrap y.2), PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.2), sq_abs]
      have htd_gt : r ^ 2 < tdist2 y := by
        rw [htd_y, show y.1 ^ 2 + y.2 ^ 2 = elen y ^ 2 from (Real.sq_sqrt (by positivity)).symm]
        exact pow_lt_pow_left₀ hgt hr.le (by norm_num)
      -- Use continuity of `tdist2`? Actually `wrap` is continuous away from `±π`, and near `±π`
      -- `|wrap w| ≥ 3/2 > 1 ≥ r`, so `tdist2 w > r^2` on an open neighborhood either way!
      have hloc1 : cutoffAt ϱ r =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        by_cases hmid : |wrap y.1| ≤ 3 / 2 ∧ |wrap y.2| ≤ 3 / 2
        · have hy1 : |y.1| ≤ 3 / 2 := by
            rw [← PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.1)]; exact hmid.1
          have hy2 : |y.2| ≤ 3 / 2 := by
            rw [← PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.2)]; exact hmid.2
          have hopen : IsOpen {w : ℝ × ℝ | r0 * r ^ 2 < w.1 ^ 2 + w.2 ^ 2} :=
            isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
          have hy_mem : r0 * r ^ 2 < y.1 ^ 2 + y.2 ^ 2 := by
            have : r0 * r ^ 2 < r ^ 2 := mul_lt_of_lt_one_left (sq_pos_of_pos hr) hr0
            linarith
          have hnhds : Metric.ball y (1 / 2) ∩ {w : ℝ × ℝ | r0 * r ^ 2 < w.1 ^ 2 + w.2 ^ 2} ∈ 𝓝 y :=
            Filter.inter_mem (Metric.ball_mem_nhds y (by norm_num)) (hopen.mem_nhds hy_mem)
          refine Filter.mem_of_superset hnhds fun w hw => ?_
          have hwb := hw.1
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
            Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hwb
          have hw1 : |w.1| < π := by
            have := abs_sub_abs_le_abs_sub w.1 y.1; linarith [pi_gt_three]
          have hw2 : |w.2| < π := by
            have := abs_sub_abs_le_abs_sub w.2 y.2; linarith [pi_gt_three]
          have htd_w : tdist2 w = w.1 ^ 2 + w.2 ^ 2 := by
            simp [tdist2, wrap_eq_self hw1, wrap_eq_self hw2]
          have hdiv : r0 ≤ |tdist2 w / r ^ 2| := by
            rw [abs_of_nonneg (div_nonneg (by unfold tdist2; positivity) (sq_nonneg r)),
              le_div_iff₀ (sq_pos_of_pos hr), htd_w]
            exact hw.2.le
          simp [cutoffAt, hsupp _ hdiv]
        · have hfar : 3 / 2 < |wrap y.1| ∨ 3 / 2 < |wrap y.2| := by
            by_contra hcon; push Not at hcon; exact hmid hcon
          have hstep : ∀ {x t : ℝ}, 3 / 2 < |wrap x| → |t - x| < 1 / 4 → 1 < |wrap t| := by
            intro x t hx ht
            by_contra hle; push Not at hle
            set m : ℤ := round (t / (2 * π))
            have htm : |t - 2 * π * m| ≤ 1 := hle
            have hxm : |x - 2 * π * m| < π := by
              have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
              rw [this]
              have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
              exact (abs_add_le _ _).trans_lt (by linarith [pi_gt_three])
            have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
            have : |x - 2 * π * m| < 5 / 4 := by
              have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
              rw [this]
              have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
              exact (abs_add_le _ _).trans_lt (by linarith)
            rw [hwx] at hx; linarith
          refine Filter.mem_of_superset (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 4))
            fun w hw => ?_
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
            max_lt_iff] at hw
          have htd : 1 < tdist2 w := by
            unfold tdist2
            rcases hfar with hfx | hfy
            · have hgt := hstep hfx hw.1
              have hsq : 1 < wrap w.1 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (wrap w.1)]
              nlinarith [sq_nonneg (wrap w.2)]
            · have hgt := hstep hfy hw.2
              have hsq : 1 < wrap w.2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (wrap w.2)]
              nlinarith [sq_nonneg (wrap w.1)]
          have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
          have hr2_le : r ^ 2 ≤ 1 := by nlinarith
          have hdiv : r0 ≤ |tdist2 w / r ^ 2| := by
            rw [abs_of_pos (div_pos (by linarith) hr2)]
            have : 1 ≤ tdist2 w / r ^ 2 := (one_le_div hr2).mpr (by linarith)
            linarith
          simp [cutoffAt, hsupp _ hdiv]
      rw [Filter.EventuallyEq.fderiv_eq hloc1, fderiv_const_apply, norm_zero]
      exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
    · push Not at hgt
      -- Inside `elen y ≤ r ≤ 1 < π`, `cutoffAt ϱ r w = 1 - ϱ((w.1² + w.2²)/r²)` on a neighborhood of `y`
      have hy1 : |y.1| ≤ 1 := (Real.norm_eq_abs y.1 ▸ norm_fst_le y).trans ((norm_le_elen y).trans (hgt.trans hr1))
      have hy2 : |y.2| ≤ 1 := (Real.norm_eq_abs y.2 ▸ norm_snd_le y).trans ((norm_le_elen y).trans (hgt.trans hr1))
      have hloc : cutoffAt ϱ r =ᶠ[𝓝 y] fun w : ℝ × ℝ => 1 - ϱ.toFun ((w.1 ^ 2 + w.2 ^ 2) / r ^ 2) := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1)) fun w hw => ?_
        rw [mem_ball, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
          Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hw
        have hw1 : |w.1| < π := by
          have := abs_sub_abs_le_abs_sub w.1 y.1; linarith [pi_gt_three]
        have hw2 : |w.2| < π := by
          have := abs_sub_abs_le_abs_sub w.2 y.2; linarith [pi_gt_three]
        simp [cutoffAt, tdist2, wrap_eq_self hw1, wrap_eq_self hw2]
      rw [Filter.EventuallyEq.fderiv_eq hloc]
      have hq_fd : HasFDerivAt (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) / r ^ 2)
          ((2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
        have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 ^ 2)
            ((2 * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
          have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)).pow 2
          convert h using 1; ext <;> simp [mul_comm]
        have h2 : HasFDerivAt (fun w : ℝ × ℝ => w.2 ^ 2)
            ((2 * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
          have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)).pow 2
          convert h using 1; ext <;> simp [mul_comm]
        have h3 := (h1.add h2).const_mul (r ^ 2)⁻¹
        have h3' : HasFDerivAt (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) / r ^ 2)
            ((r ^ 2)⁻¹ • ((2 * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (2 * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
          refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
          simp only [Pi.add_apply]; ring
        refine h3'.congr_fderiv ?_
        ext <;> simp [div_eq_mul_inv] <;> ring
      have hc_fd : HasFDerivAt (fun w : ℝ × ℝ => 1 - ϱ.toFun ((w.1 ^ 2 + w.2 ^ 2) / r ^ 2))
          (-(deriv ϱ.toFun ((y.1 ^ 2 + y.2 ^ 2) / r ^ 2) •
            ((2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) y := by
        have h := (hasFDerivAt_const (1 : ℝ) y).sub
          ((ϱ.smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y hq_fd)
        have h' : HasFDerivAt (fun w : ℝ × ℝ => 1 - ϱ.toFun ((w.1 ^ 2 + w.2 ^ 2) / r ^ 2))
            (0 - deriv ϱ.toFun ((y.1 ^ 2 + y.2 ^ 2) / r ^ 2) •
              ((2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
          h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        rwa [zero_sub] at h'
      rw [hc_fd.fderiv]
      have hlin_n : ‖-((deriv ϱ.toFun ((y.1 ^ 2 + y.2 ^ 2) / r ^ 2)) •
          ((2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))‖ ≤ 4 * C_ϱ / r := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
        have htri : ‖(2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 4 / r := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have h1 : |2 * y.1 / r ^ 2| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 2 / r := by
            have hy1_r : |y.1| ≤ r := (Real.norm_eq_abs y.1 ▸ norm_fst_le y).trans ((norm_le_elen y).trans hgt)
            have ha : |2 * y.1 / r ^ 2| ≤ 2 / r := by
              rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hr),
                div_le_div_iff₀ (sq_pos_of_pos hr) hr]
              nlinarith
            calc |2 * y.1 / r ^ 2| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
                ≤ |2 * y.1 / r ^ 2| * 1 :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg _)
              _ = |2 * y.1 / r ^ 2| := mul_one _
              _ ≤ 2 / r := ha
          have h2 : |2 * y.2 / r ^ 2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 2 / r := by
            have hy2_r : |y.2| ≤ r := (Real.norm_eq_abs y.2 ▸ norm_snd_le y).trans ((norm_le_elen y).trans hgt)
            have ha : |2 * y.2 / r ^ 2| ≤ 2 / r := by
              rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos hr),
                div_le_div_iff₀ (sq_pos_of_pos hr) hr]
              nlinarith
            calc |2 * y.2 / r ^ 2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
                ≤ |2 * y.2 / r ^ 2| * 1 :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_nonneg _)
              _ = |2 * y.2 / r ^ 2| := mul_one _
              _ ≤ 2 / r := ha
          have hsum := add_le_add h1 h2
          exact hsum.trans_eq (by ring)
        calc |deriv ϱ.toFun ((y.1 ^ 2 + y.2 ^ 2) / r ^ 2)| *
              ‖(2 * y.1 / r ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (2 * y.2 / r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ C_ϱ * (4 / r) := mul_le_mul (hϱ_bd _).2 htri (norm_nonneg _) (by positivity)
          _ = 4 * C_ϱ / r := by ring
      have he_pos : 0 < elen y := by
        have hy_ge : r / 2 ≤ ‖y‖ := by
          have : y ∉ ball (0 : ℝ × ℝ) (r / 2) := hy.2
          rwa [mem_ball_zero_iff, not_lt] at this
        have := norm_le_elen y; linarith
      exact hlin_n.trans (div_le_div_of_nonneg_left (by positivity) he_pos hgt)
  -- Combine product rule terms
  rw [hprod_fd]
  have h1 : ‖K_ab y • fderiv ℝ (cutoffAt ϱ r) y‖ ≤ 4 * C_ϱ * Ck ^ 3 / elen y ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul hK1_bd hψ_grad (norm_nonneg _)
      (div_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (Real.sqrt_nonneg _) 3))
    refine hmul.trans_eq ?_
    have he_pos : 0 < elen y := by
      have hy_ge : r / 2 ≤ ‖y‖ := by
        have : y ∉ ball (0 : ℝ × ℝ) (r / 2) := hy.2
        rwa [mem_ball_zero_iff, not_lt] at this
      have := norm_le_elen y; linarith
    have := he_pos.ne'; field_simp
  have h2 : ‖cutoffAt ϱ r y • fderiv ℝ K_ab y‖ ≤ 2 * Ck ^ 4 / elen y ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ.range y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ.range y).2).trans hK2_bd
  have hCk3_le : Ck ^ 3 ≤ Ck ^ 4 := pow_le_pow_right₀ hCk (by norm_num)
  calc ‖K_ab y • fderiv ℝ (cutoffAt ϱ r) y + cutoffAt ϱ r y • fderiv ℝ K_ab y‖
      ≤ 4 * C_ϱ * Ck ^ 3 / elen y ^ 4 + 2 * Ck ^ 4 / elen y ^ 4 :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 4 * C_ϱ * Ck ^ 4 / elen y ^ 4 + 2 * Ck ^ 4 / elen y ^ 4 := by gcongr
    _ = (4 * C_ϱ + 2) * Ck ^ 4 / elen y ^ 4 := by ring
    _ ≤ C_φ / elen y ^ 4 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.sqrt_nonneg _) 4)
        simp only [C_φ]; nlinarith [pow_nonneg (show 0 ≤ Ck by linarith) 4]

/-- General Cauchy–Schwarz inequality on a measurable set `S`:
`∫_S f * g ≤ √(∫_S f²) * √(∫_S g²)`. -/
lemma cauchy_schwarz_mul_setIntegral {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hS : MeasurableSet S)
    (hf2 : IntegrableOn (fun y => (f y) ^ 2) S)
    (hg2 : IntegrableOn (fun y => (g y) ^ 2) S)
    (hfg : IntegrableOn (fun y => f y * g y) S) :
    ∫ y in S, f y * g y ≤ √(∫ y in S, (f y) ^ 2) * √(∫ y in S, (g y) ^ 2) := by
  set A := ∫ y in S, (f y) ^ 2
  set B := ∫ y in S, (g y) ^ 2
  set C := ∫ y in S, f y * g y
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * C + B := fun s => by
    have hpt : ∀ y ∈ S, 0 ≤ s ^ 2 * (f y) ^ 2 + 2 * s * (f y * g y) + (g y) ^ 2 :=
      fun y _ => by nlinarith [sq_nonneg (s * f y + g y)]
    have h0 : 0 ≤ ∫ y in S, (s ^ 2 * (f y) ^ 2 + 2 * s * (f y * g y) + (g y) ^ 2) :=
      setIntegral_nonneg hS hpt
    have hadd1 := integral_add ((hf2.const_mul (s ^ 2)).add (hfg.const_mul (2 * s))) hg2
    have hadd2 := integral_add (hf2.const_mul (s ^ 2)) (hfg.const_mul (2 * s))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul] at h0
    exact h0
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hne
      have hC0 : C ≠ 0 := by
        intro hc; rw [hc, zero_pow two_ne_zero] at hne; exact hne (by positivity)
      have h3 := hquad (-(B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_add] at h3
      have hcancel : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h3 := hquad (-C / A)
      have hmul := mul_nonneg h3 hApos.le
      have halg : ((-C / A) ^ 2 * A + 2 * (-C / A) * C + B) * A = A * B - C ^ 2 := by
        field_simp; ring
      linarith
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self C).trans (Real.abs_le_sqrt hC2)

/-- Mean value theorem for matrix-valued functions with Frobenius derivative bound. -/
lemma matLipOn_of_deriv_frob_le {M M' : ℝ → Mat2} {K a b : ℝ} (hK : 0 ≤ K)
    (hcont : ContinuousOn M (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ i j : Fin 2, HasDerivAt (fun s => M s i j) (M' t i j) t)
    (hbd : ∀ t ∈ Ioo a b, frob (M' t) ≤ K) :
    MatLipOn M K a b := by
  have hle_case : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
      frob (M t₂ - M t₁) ≤ K * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [frob]
    · set A : Mat2 := M t₂ - M t₁
      set φ : ℝ → ℝ := fun s =>
        A 0 0 * M s 0 0 + A 0 1 * M s 0 1 + A 1 0 * M s 1 0 + A 1 1 * M s 1 1
      have hsub_Icc : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ht₁.1 ht₂.2
      have hsub_Ioo : Ioo t₁ t₂ ⊆ Ioo a b := Ioo_subset_Ioo ht₁.1 ht₂.2
      have hφ_cont : ContinuousOn φ (Icc t₁ t₂) := by
        have hent : ∀ i j : Fin 2, ContinuousOn (fun s => M s i j) (Icc t₁ t₂) := fun i j =>
          ((continuous_apply j).comp (continuous_apply i : Continuous fun X : Mat2 => X i)).comp_continuousOn
            (hcont.mono hsub_Icc)
        exact (((continuousOn_const.mul (hent 0 0)).add (continuousOn_const.mul (hent 0 1))).add
          (continuousOn_const.mul (hent 1 0))).add (continuousOn_const.mul (hent 1 1))
      have hφ_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt φ
          (A 0 0 * M' t 0 0 + A 0 1 * M' t 0 1 + A 1 0 * M' t 1 0 + A 1 1 * M' t 1 1) t := by
        intro t ht
        have htm := hsub_Ioo ht
        exact ((((hderiv t htm 0 0).const_mul (A 0 0)).add
          ((hderiv t htm 0 1).const_mul (A 0 1))).add
          ((hderiv t htm 1 0).const_mul (A 1 0))).add
          ((hderiv t htm 1 1).const_mul (A 1 1))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hlt hφ_cont hφ_deriv
      have hφ_diff : φ t₂ - φ t₁ = frob A ^ 2 := by
        have hsq : frob A ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 :=
          Real.sq_sqrt (by positivity)
        rw [hsq]
        simp only [φ, A, Matrix.sub_apply]; ring
      -- Cauchy–Schwarz in `ℝ⁴`
      have hcs4 : A 0 0 * M' c 0 0 + A 0 1 * M' c 0 1 + A 1 0 * M' c 1 0 + A 1 1 * M' c 1 1 ≤
          frob A * frob (M' c) := by
        set u := A 0 0 * M' c 0 0 + A 0 1 * M' c 0 1 + A 1 0 * M' c 1 0 + A 1 1 * M' c 1 1
        have hcs_sq : u ^ 2 ≤ (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) *
            (M' c 0 0 ^ 2 + M' c 0 1 ^ 2 + M' c 1 0 ^ 2 + M' c 1 1 ^ 2) := by
          nlinarith [sq_nonneg (A 0 0 * M' c 0 1 - A 0 1 * M' c 0 0),
            sq_nonneg (A 0 0 * M' c 1 0 - A 1 0 * M' c 0 0),
            sq_nonneg (A 0 0 * M' c 1 1 - A 1 1 * M' c 0 0),
            sq_nonneg (A 0 1 * M' c 1 0 - A 1 0 * M' c 0 1),
            sq_nonneg (A 0 1 * M' c 1 1 - A 1 1 * M' c 0 1),
            sq_nonneg (A 1 0 * M' c 1 1 - A 1 1 * M' c 1 0)]
        have hprod : frob A * frob (M' c) =
            √((A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) *
              (M' c 0 0 ^ 2 + M' c 0 1 ^ 2 + M' c 1 0 ^ 2 + M' c 1 1 ^ 2)) :=
          (Real.sqrt_mul (by positivity) _).symm
        rw [hprod]
        exact (le_abs_self u).trans (Real.abs_le_sqrt hcs_sq)
      have hdiv_le : frob A ^ 2 / (t₂ - t₁) ≤ frob A * K := by
        rw [← hφ_diff, ← hslope]
        exact hcs4.trans (mul_le_mul_of_nonneg_left (hbd c (hsub_Ioo hc)) (Real.sqrt_nonneg _))
      have hmul_le : frob A ^ 2 ≤ frob A * (K * (t₂ - t₁)) := by
        have h1 := (div_le_iff₀ (sub_pos.2 hlt)).1 hdiv_le
        linarith
      by_cases hA0 : frob A = 0
      · rw [hA0]; exact mul_nonneg hK (sub_nonneg.2 hle)
      · have hApos : 0 < frob A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        nlinarith
  intro t₁ ht₁ t₂ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · have hsym : frob (M t₁ - M t₂) = frob (M t₂ - M t₁) := by
      unfold frob; congr 1
      simp only [Matrix.sub_apply]; ring
    rw [hsym, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact hle_case t₁ ht₁ t₂ ht₂ hle
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    exact hle_case t₂ ht₂ t₁ ht₁ hle

/-- `tdist2` is Borel measurable (since `round : ℝ → ℤ` is monotone). -/
lemma measurable_tdist2 : Measurable tdist2 := by
  have hround_mono : Monotone (fun x : ℝ => (round x : ℝ)) := by
    intro a b hab
    apply Int.cast_le.2
    unfold round
    have hfl : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
    have hcl : ⌈a⌉ ≤ ⌈b⌉ := Int.ceil_mono hab
    rcases eq_or_lt_of_le hfl with heq | hlt
    · have hfr : Int.fract a ≤ Int.fract b := by
        unfold Int.fract; rw [heq]; linarith
      split_ifs with h1 h2 h2
      · exact hfl
      · exact hfl.trans (Int.floor_le_ceil b)
      · linarith
      · exact hcl
    · have hca_le : ⌈a⌉ ≤ ⌊b⌋ := by
        have h1 : ⌈a⌉ ≤ ⌊a⌋ + 1 := Int.ceil_le.2 (by push_cast; exact (Int.lt_floor_add_one a).le)
        omega
      split_ifs
      · exact hfl
      · exact hfl.trans (Int.floor_le_ceil b)
      · exact hca_le
      · exact hcl
  have hround_m : Measurable (fun x : ℝ => (round x : ℝ)) := hround_mono.measurable
  have hw : Measurable wrap := by
    unfold wrap
    exact measurable_id.sub (measurable_const.mul (hround_m.comp (measurable_id.div_const _)))
  exact ((hw.comp measurable_fst).pow_const 2).add ((hw.comp measurable_snd).pow_const 2)

/-- Core Lemma 5.1 derivative estimate: if `P` is transported by `u = velOf θ` on `[t₀, t₁]`,
both `P` and `θ` satisfy `(e:hessianmass)` with constant `C_H`, and `r : [t₀, t₁] → [r_min, 1]`
has derivative `r'` bounded by `|r' t| ≤ R'_max * r t`, then each entry of
`t ↦ measuredMatrix ϱ (r t) (P t)` is differentiable on `(t₀, t₁)` with Frobenius derivative bound
`C_lip * (|r' t / r t| * C_H + C_H ^ 2 * (1 + log⁺(1 / r t)) ^ 2)`. -/
lemma measuredMatrix_deriv_bound (ϱ : GevreyBump) :
    ∃ C_lip : ℝ, 1 ≤ C_lip ∧
      ∀ {t₀ t₁ r_min R'_max C_H : ℝ} {r r' : ℝ → ℝ}
        {P θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ},
      0 < r_min → r_min ≤ 1 → 0 ≤ R'_max → 0 ≤ C_H →
      ContinuousOn r (Icc t₀ t₁) →
      (∀ t ∈ Icc t₀ t₁, r_min ≤ r t ∧ r t ≤ 1) →
      (∀ t ∈ Ioo t₀ t₁, HasDerivAt r (r' t) t ∧ |r' t| ≤ R'_max * r t) →
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) (Icc t₀ t₁ ×ˢ univ) →
      (∀ t ∈ Icc t₀ t₁, Periodic2 (P t)) →
      (∀ t ∈ Ioo t₀ t₁, ∀ y, HasDerivAt (fun s => P s y) (-(fderiv ℝ (P t) y (u t y))) t) →
      (∀ t ∈ Icc t₀ t₁, ContDiff ℝ ∞ (θ t) ∧ Periodic2 (θ t) ∧ (∀ z, θ t (-z) = θ t z) ∧
        IsSQGVelocity (θ t) (u t)) →
      (∀ t ∈ Icc t₀ t₁, ∀ rad, r_min / 4 ≤ rad → rad ≤ 5 →
        √(∫ y in disk rad ∩ cell, (P t y) ^ 2) ≤ C_H * rad ^ 2 ∧
        √(∫ y in disk rad ∩ cell, (θ t y) ^ 2) ≤ C_H * rad ^ 2) →
      (∀ t ∈ Icc t₀ t₁, √(∫ y in cell, (P t y) ^ 2) ≤ C_H ∧
        √(∫ y in cell, (θ t y) ^ 2) ≤ C_H) →
      ∃ M' : ℝ → Mat2,
        (∀ t ∈ Ioo t₀ t₁, ∀ a b : Fin 2,
          HasDerivAt (fun s => measuredMatrix ϱ (r s) (P s) a b) (M' t a b) t) ∧
        (∀ t ∈ Ioo t₀ t₁, frob (M' t) ≤
          C_lip * (|r' t / r t| * C_H + C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2)) := by
  obtain ⟨Ck, hCk, hkb⟩ := iteratedFDeriv_velKernel_sub_bound
  obtain ⟨C_ϱ, hC_ϱ, hϱ_bd⟩ := exists_bump_deriv_mul_bound ϱ
  obtain ⟨C_u, hC_u, hu_L2⟩ := vel_L2_disk_of_hessianmass
  obtain ⟨C_φ, hC_φ, hφ_sp⟩ := testKernel_sp_and_grad_bound ϱ
  set C_lip : ℝ := 2 * max (256 * C_ϱ * Ck ^ 3) (384 * C_φ * C_u)
  refine ⟨C_lip, ?_, fun {t₀ t₁ r_min R'_max C_H r r' P θ u}
      hrmin hrmin1 hR'_nn hCH hr_cont hr_rng hr_deriv hP_sm hP_per hP_trans hθ_all hloc hglob => ?_⟩
  · have h1 : 1 ≤ 256 * C_ϱ * Ck ^ 3 := by
      have : 1 ≤ Ck ^ 3 := one_le_pow₀ hCk
      nlinarith
    simp only [C_lip]
    linarith [le_max_left (256 * C_ϱ * Ck ^ 3) (384 * C_φ * C_u)]
  set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (r_min / 4)
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff isOpen_ball.measurableSet
  have hK_fin : volume K ≠ ⊤ :=
    (IsCompact.measure_lt_top (μ := (volume : Measure (ℝ × ℝ))) hK_comp).ne
  -- Define the explicit derivative matrix `M' t a b`
  set eb : Fin 2 → ℝ × ℝ := fun b => if b = 0 then (1, 0) else (0, 1)
  set proj : Fin 2 → ℝ × ℝ → ℝ := fun a => if a = 0 then Prod.fst else Prod.snd
  set K_ab : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun a b y => proj a (fderiv ℝ velKernel (-y) (eb b))
  set F' : Fin 2 → Fin 2 → ℝ → ℝ × ℝ → ℝ := fun a b t y =>
    (2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)) * P t y * K_ab a b y +
      cutoffAt ϱ (r t) y * (-(fderiv ℝ (P t) y (u t y))) * K_ab a b y
  set M' : ℝ → Mat2 := fun t => Matrix.of fun a b => ∫ y in K, F' a b t y
  have hker_cont : ContinuousOn (fun y => fderiv ℝ velKernel (-y)) K := by
    have hopen := isOpen_annulus (r_min / 8)
    have hk : ContDiffOn ℝ ∞ velKernel (annulus (r_min / 8)) :=
      velKernel_contDiffOn.mono (annulus_subset_offLattice (r := r_min / 8) (by positivity))
    have hsub : MapsTo (fun y : ℝ × ℝ => -y) K (annulus (r_min / 8)) := by
      intro y hy
      have hy1 : ‖y‖ ≤ π := norm_le_pi_of_mem_cell hy.1
      have hy2 : r_min / 4 ≤ ‖y‖ := by simpa [K] using hy.2
      rw [annulus, mem_ofPred_eq, norm_neg]
      exact ⟨by linarith, by linarith [pi_gt_three]⟩
    exact (hk.continuousOn_fderiv_of_isOpen hopen (by simp)).comp continuous_neg.continuousOn hsub
  have hLproj : ∀ a : Fin 2, ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, (∀ v, L v = proj a v) ∧ ‖L‖ ≤ 1 := by
    intro a; by_cases ha : a = 0
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun v => by simp [proj, ha],
        ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ⟩
    · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun v => by simp [proj, ha],
        ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ⟩
  have hKab_cont : ∀ a b : Fin 2, ContinuousOn (K_ab a b) K := by
    intro a b
    obtain ⟨L, hL, _⟩ := hLproj a
    have hcont : ContinuousOn (fun y => L ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (eb b))
        (fderiv ℝ velKernel (-y)))) K :=
      (L.continuous.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (eb b)).continuous).comp_continuousOn
        hker_cont
    exact hcont.congr fun y _ => by simp [K_ab, hL]
  have hP_slice : ∀ t ∈ Icc t₀ t₁, ContDiff ℝ ∞ (P t) := fun t ht =>
    hP_sm.comp_contDiff (contDiff_const.prodMk contDiff_id) fun z => ⟨ht, mem_univ z⟩
  -- Integral formula for `(measuredMatrix ϱ (r s) (P s)) a b` for `s ∈ Icc t₀ t₁`
  have hmeas_eq : ∀ s ∈ Icc t₀ t₁, ∀ a b : Fin 2,
      measuredMatrix ϱ (r s) (P s) a b =
        ∫ y in K, cutoffAt ϱ (r s) y * P s y * K_ab a b y := by
    intro s hs a b
    obtain ⟨L, hL, _⟩ := hLproj a
    set L_ab : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
      L.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (eb b))
    have hjac : measuredMatrix ϱ (r s) (P s) a b =
        L_ab (fderiv ℝ (velOf (fun z => cutoffAt ϱ (r s) z * P s z)) 0) := by
      unfold measuredMatrix jac
      fin_cases a <;> fin_cases b <;> simp [L_ab, hL, proj, eb]
    rw [hjac, measuredMatrix_fderiv_eq ϱ hrmin (hr_rng s hs).1 (hr_rng s hs).2
      (hP_slice s hs) (hP_per s hs)]
    have hint : IntegrableOn (fun y => (cutoffAt ϱ (r s) y * P s y) • fderiv ℝ velKernel (-y)) K :=
      (((cutoffAt_isCutoff ϱ (lt_of_lt_of_le hrmin (hr_rng s hs).1) (hr_rng s hs).2).smooth.continuous.mul
        (hP_slice s hs).continuous).continuousOn.smul hker_cont).integrableOn_compact hK_comp
    rw [← L_ab.integral_comp_comm hint]
    refine setIntegral_congr_fun hK_meas fun y _ => ?_
    simp [L_ab, K_ab, hL, smul_eq_mul]
  refine ⟨M', ?_, ?_⟩
  · -- 1) Entrywise differentiability via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
    intro t ht a b
    have ht_Icc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
    set F : ℝ → ℝ × ℝ → ℝ := fun s y => cutoffAt ϱ (r s) y * P s y * K_ab a b y
    -- Choose `ε > 0` so `ball t ε ⊆ Ioo t₀ t₁`
    set ε : ℝ := min (t - t₀) (t₁ - t)
    have hε : 0 < ε := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
    have hball_sub : Metric.ball t ε ⊆ Ioo t₀ t₁ := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have h1 : |s - t| < t - t₀ := hs.trans_le (min_le_left _ _)
      have h2 : |s - t| < t₁ - t := hs.trans_le (min_le_right _ _)
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    -- Compact bounds on `P`, `∂_t P`, `K_ab` on `Icc t₀ t₁ × K`
    have hIccK_comp : IsCompact (Icc t₀ t₁ ×ˢ K) := isCompact_Icc.prod hK_comp
    obtain ⟨B_K, hB_K⟩ := hK_comp.exists_bound_of_continuousOn (hKab_cont a b)
    obtain ⟨B_P, hB_P⟩ := hIccK_comp.exists_bound_of_continuousOn
      (hP_sm.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    -- Bound on `∂_t P` via `fderivWithin` of `P` on `Icc t₀ t₁ ×ˢ univ`
    have hdtP_bd : ∃ B_dt : ℝ, 0 ≤ B_dt ∧ ∀ s ∈ Ioo t₀ t₁, ∀ y ∈ K,
        |-(fderiv ℝ (P s) y (u s y))| ≤ B_dt := by
      have hP_cd1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
          fderivWithin ℝ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc t₀ t₁ ×ˢ univ) p (1, (0, 0)))
          (Icc t₀ t₁ ×ˢ K) := by
        have huniq : UniqueDiffOn ℝ (Icc t₀ t₁ ×ˢ (univ : Set (ℝ × ℝ))) :=
          (uniqueDiffOn_Icc (lt_trans ht.1 ht.2)).prod uniqueDiffOn_univ
        have hfd := hP_sm.continuousOn_fderivWithin huniq (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn
          hfd).mono (prod_mono Subset.rfl (subset_univ _))
      obtain ⟨B, hB⟩ := hIccK_comp.exists_bound_of_continuousOn hP_cd1
      refine ⟨max B 0, le_max_right _ _, fun s hs y hy => ?_⟩
      have hs_Icc : s ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hs
      have hdt_eq : -(fderiv ℝ (P s) y (u s y)) =
          fderivWithin ℝ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc t₀ t₁ ×ˢ univ) (s, y) (1, (0, 0)) := by
        have hopen_prod : Icc t₀ t₁ ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (s, y) := by
          rw [nhds_prod_eq]
          exact Filter.prod_mem_prod (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
        have hdiff_s : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2)
            (fderivWithin ℝ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc t₀ t₁ ×ˢ univ) (s, y)) (s, y) :=
          (hP_sm.contDiffAt hopen_prod).differentiableAt (by simp) |>.hasFDerivAt.congr_fderiv
            (fderivWithin_of_mem_nhds hopen_prod).symm
        have hcomp : HasDerivAt (fun τ => P τ y)
            (fderivWithin ℝ (fun q : ℝ × (ℝ × ℝ) => P q.1 q.2) (Icc t₀ t₁ ×ˢ univ) (s, y) (1, (0, 0))) s := by
          have hline : HasDerivAt (fun τ : ℝ => (τ, y)) (1, (0 : ℝ × ℝ)) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
          exact hdiff_s.comp_hasDerivAt s hline
        exact (hP_trans s hs y).unique hcomp
      rw [hdt_eq]
      exact (Real.norm_eq_abs _ ▸ hB (s, y) ⟨hs_Icc, hy⟩).trans (le_max_left _ _)
    obtain ⟨B_dt, hB_dt_nn, hB_dt⟩ := hdtP_bd
    set B_dom : ℝ := (2 * C_ϱ * R'_max * max B_P 0 + B_dt) * max B_K 0
    have harg1 : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict K) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun s hs => by
        have hsI := Ioo_subset_Icc_self (hball_sub hs)
        have hcont_s : ContinuousOn (F s) K :=
          (((cutoffAt_isCutoff ϱ (lt_of_lt_of_le hrmin (hr_rng s hsI).1) (hr_rng s hsI).2).smooth.continuous.mul
            (hP_slice s hsI).continuous).continuousOn).mul (hKab_cont a b)
        exact hcont_s.aestronglyMeasurable hK_meas
    have harg2 : Integrable (F t) (volume.restrict K) := by
      have hcont_t : ContinuousOn (F t) K :=
        (((cutoffAt_isCutoff ϱ (lt_of_lt_of_le hrmin (hr_rng t ht_Icc).1) (hr_rng t ht_Icc).2).smooth.continuous.mul
          (hP_slice t ht_Icc).continuous).continuousOn).mul (hKab_cont a b)
      exact hcont_t.integrableOn_compact hK_comp
    have harg3 : AEStronglyMeasurable (F' a b t) (volume.restrict K) := by
      have htd_m : Measurable tdist2 := measurable_tdist2
      have hterm1 : Measurable (fun y =>
          (2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)) *
            P t y) := by
        have hd : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
        exact ((((measurable_const.mul (hd.measurable.comp (htd_m.div_const _))).mul
          (htd_m.div_const _)).mul measurable_const).mul (hP_slice t ht_Icc).continuous.measurable)
      have hterm2 : Continuous (fun y =>
          cutoffAt ϱ (r t) y * (-(fderiv ℝ (P t) y (u t y)))) := by
        have hu_sm := (hθ_all t ht_Icc).2.2.2.contDiff ⟨(hθ_all t ht_Icc).1, (hθ_all t ht_Icc).2.1⟩
        have hfd_P : Continuous (fderiv ℝ (P t)) := (hP_slice t ht_Icc).continuous_fderiv (by simp)
        have hdp : Continuous (fun y => fderiv ℝ (P t) y (u t y)) :=
          isBoundedBilinearMap_apply.continuous.comp (hfd_P.prodMk hu_sm.continuous)
        exact (cutoffAt_isCutoff ϱ (lt_of_lt_of_le hrmin (hr_rng t ht_Icc).1)
          (hr_rng t ht_Icc).2).smooth.continuous.mul hdp.neg
      have hK_m : AEStronglyMeasurable (K_ab a b) (volume.restrict K) :=
        (hKab_cont a b).aestronglyMeasurable hK_meas
      exact (hterm1.aestronglyMeasurable.mul hK_m).add (hterm2.aestronglyMeasurable.mul hK_m)
    have harg4 : ∀ᵐ y ∂(volume.restrict K), ∀ s ∈ Metric.ball t ε, ‖F' a b s y‖ ≤ B_dom := by
      refine (ae_restrict_iff' hK_meas).2 (Eventually.of_forall fun y hy s hs => ?_)
      have hs_oo := hball_sub hs
      have hs_cc := Ioo_subset_Icc_self hs_oo
      have hrs_pos : 0 < r s := lt_of_lt_of_le hrmin (hr_rng s hs_cc).1
      have h1 : |2 * deriv ϱ.toFun (tdist2 y / r s ^ 2) * (tdist2 y / r s ^ 2) * (r' s / r s)| ≤
          2 * C_ϱ * R'_max := by
        rw [show 2 * deriv ϱ.toFun (tdist2 y / r s ^ 2) * (tdist2 y / r s ^ 2) * (r' s / r s) =
            2 * (deriv ϱ.toFun (tdist2 y / r s ^ 2) * (tdist2 y / r s ^ 2)) * (r' s / r s) by ring,
          abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hrs_pos]
        have hrr : |r' s| / r s ≤ R'_max := (div_le_iff₀ hrs_pos).2 (hr_deriv s hs_oo).2
        have hA := (hϱ_bd (tdist2 y / r s ^ 2)).1
        have h2 : 2 * |deriv ϱ.toFun (tdist2 y / r s ^ 2) * (tdist2 y / r s ^ 2)| ≤ 2 * C_ϱ :=
          mul_le_mul_of_nonneg_left hA zero_le_two
        exact mul_le_mul h2 hrr (by positivity) (by positivity)
      have hP_le : |P s y| ≤ max B_P 0 :=
        (Real.norm_eq_abs _ ▸ hB_P (s, y) ⟨hs_cc, hy⟩).trans (le_max_left _ _)
      have hK_le : |K_ab a b y| ≤ max B_K 0 :=
        (Real.norm_eq_abs _ ▸ hB_K y hy).trans (le_max_left _ _)
      have hcut_le : |cutoffAt ϱ (r s) y| ≤ 1 := by
        have hrng := (cutoffAt_isCutoff ϱ hrs_pos (hr_rng s hs_cc).2).range y
        rw [abs_of_nonneg hrng.1]; exact hrng.2
      have hdt_le : |-(fderiv ℝ (P s) y (u s y))| ≤ B_dt := hB_dt s hs_oo y hy
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      have ht1 : |2 * deriv ϱ.toFun (tdist2 y / r s ^ 2) * (tdist2 y / r s ^ 2) * (r' s / r s) *
          P s y * K_ab a b y| ≤ (2 * C_ϱ * R'_max * max B_P 0) * max B_K 0 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul h1 hP_le (abs_nonneg _) (by positivity)) hK_le (abs_nonneg _) (by positivity)
      have ht2 : |cutoffAt ϱ (r s) y * -(fderiv ℝ (P s) y (u s y)) * K_ab a b y| ≤
          B_dt * max B_K 0 := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul ((mul_le_mul hcut_le hdt_le (abs_nonneg _) zero_le_one).trans (by linarith))
          hK_le (abs_nonneg _) (by positivity)
      linarith
    have harg6 : ∀ᵐ y ∂(volume.restrict K), ∀ s ∈ Metric.ball t ε, HasDerivAt (F · y) (F' a b s y) s := by
      refine (ae_restrict_iff' hK_meas).2 (Eventually.of_forall fun y _ s hs => ?_)
      have hs_oo := hball_sub hs
      have hs_cc := Ioo_subset_Icc_self hs_oo
      have hrs_pos : 0 < r s := lt_of_lt_of_le hrmin (hr_rng s hs_cc).1
      have h1 := cutoffAt_hasDerivAt_radius ϱ hrs_pos (hr_deriv s hs_oo).1 y
      have h2 := hP_trans s hs_oo y
      have hprod := (h1.mul h2).mul_const (K_ab a b y)
      convert hprod using 1
      dsimp only [F']; ring
    have hderiv_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict K) (F := F) (F' := F' a b) (x₀ := t) (s := Metric.ball t ε)
      (bound := fun _ => B_dom)
      (Metric.ball_mem_nhds t hε) harg1 harg2 harg3 harg4
      (integrableOn_const (C := B_dom) (hs := hK_fin)) harg6
    have hcongr : (fun s => measuredMatrix ϱ (r s) (P s) a b) =ᶠ[𝓝 t]
        fun s => ∫ y in K, F s y :=
      Filter.mem_of_superset (Metric.ball_mem_nhds t hε) fun s hs =>
        hmeas_eq s (Ioo_subset_Icc_self (hball_sub hs)) a b
    exact hderiv_dom.2.congr_of_eventuallyEq hcongr
  · -- 2) Frobenius bound on `M' t` for `t ∈ Ioo t₀ t₁`
    intro t ht
    have ht_cc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
    have hrt_pos : 0 < r t := lt_of_lt_of_le hrmin (hr_rng t ht_cc).1
    have hrt_le1 : r t ≤ 1 := (hr_rng t ht_cc).2
    have hu_vel := (hθ_all t ht_cc).2.2.2
    have hu_sm := hu_vel.contDiff ⟨(hθ_all t ht_cc).1, (hθ_all t ht_cc).2.1⟩
    have hu_per := hu_vel.2.1
    have hP_t := hP_slice t ht_cc
    have hP_per_t := hP_per t ht_cc
    rw [show C_lip * (|r' t / r t| * C_H + C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2) =
        2 * (C_lip * (|r' t / r t| * C_H + C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2) / 2) by ring]
    refine frob_le_of_entries fun a b => ?_
    simp only [M', Matrix.of_apply]
    set TermA : ℝ × ℝ → ℝ := fun y =>
      (2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)) *
        P t y * K_ab a b y
    set TermB : ℝ × ℝ → ℝ := fun y =>
      cutoffAt ϱ (r t) y * (-(fderiv ℝ (P t) y (u t y))) * K_ab a b y
    have hA_int : IntegrableOn TermA K := by
      have htd_m : Measurable tdist2 := measurable_tdist2
      have hmeas_A : AEStronglyMeasurable TermA (volume.restrict K) := by
        have hd : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
        have h1 : Measurable (fun y =>
            (2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)) * P t y) :=
          ((((measurable_const.mul (hd.measurable.comp (htd_m.div_const _))).mul
            (htd_m.div_const _)).mul measurable_const).mul hP_t.continuous.measurable)
        exact h1.aestronglyMeasurable.mul ((hKab_cont a b).aestronglyMeasurable hK_meas)
      obtain ⟨B_K, hB_K⟩ := hK_comp.exists_bound_of_continuousOn (hKab_cont a b)
      obtain ⟨B_P, hB_P⟩ := hK_comp.exists_bound_of_continuousOn hP_t.continuous.continuousOn
      refine Integrable.mono' (integrableOn_const (C := 2 * C_ϱ * R'_max * max B_P 0 * max B_K 0)
        (hs := hK_fin)) hmeas_A ((ae_restrict_iff' hK_meas).2 (Eventually.of_forall fun y hy => ?_))
      rw [Real.norm_eq_abs]
      dsimp only [TermA]
      rw [abs_mul, abs_mul, show 2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t) =
        2 * (deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2)) * (r' t / r t) by ring,
        abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hrt_pos]
      have hrr : |r' t| / r t ≤ R'_max := (div_le_iff₀ hrt_pos).2 (hr_deriv t ht).2
      have h1 : 2 * |deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2)| * (|r' t| / r t) ≤
          2 * C_ϱ * R'_max :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hϱ_bd _).1 zero_le_two) hrr (by positivity) (by positivity)
      have h2 : |P t y| ≤ max B_P 0 := (Real.norm_eq_abs _ ▸ hB_P y hy).trans (le_max_left _ _)
      have h3 : |K_ab a b y| ≤ max B_K 0 := (Real.norm_eq_abs _ ▸ hB_K y hy).trans (le_max_left _ _)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3 (abs_nonneg _) (by positivity)
    have hB_int : IntegrableOn TermB K := by
      have hfd_P : Continuous (fderiv ℝ (P t)) := hP_t.continuous_fderiv (by simp)
      have hdp : Continuous (fun y => fderiv ℝ (P t) y (u t y)) :=
        isBoundedBilinearMap_apply.continuous.comp (hfd_P.prodMk hu_sm.continuous)
      have hcont : ContinuousOn TermB K :=
        (((cutoffAt_isCutoff ϱ hrt_pos hrt_le1).smooth.continuous.mul hdp.neg).continuousOn).mul
          (hKab_cont a b)
      exact hcont.integrableOn_compact hK_comp
    have hsplit : ∫ y in K, F' a b t y = (∫ y in K, TermA y) + (∫ y in K, TermB y) :=
      integral_add hA_int hB_int
    rw [hsplit]
    -- Bound Term A: `|∫_K TermA| ≤ 256 * C_ϱ * Ck ^ 3 * |r' t / r t| * C_H`
    have hbd_A : |∫ y in K, TermA y| ≤ 256 * C_ϱ * Ck ^ 3 * |r' t / r t| * C_H := by
      set S_A : Set (ℝ × ℝ) := (disk (2 * r t) ∩ cell) \ ball (0 : ℝ × ℝ) (r t / 2)
      have hSA_meas : MeasurableSet S_A :=
        ((measurableSet_disk (2 * r t)).inter measurableSet_cell).diff isOpen_ball.measurableSet
      have hSA_sub_K : S_A ⊆ K := fun y hy =>
        ⟨hy.1.2, fun hb => hy.2 (by
          rw [mem_ball_zero_iff] at hb ⊢; linarith [(hr_rng t ht_cc).1])⟩
      have hSA_fin : volume S_A ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hSA_sub_K) (lt_top_iff_ne_top.2 hK_fin)).ne
      -- `TermA y = 0` for `y ∈ K \ S_A`
      have hA_van : ∀ y ∈ K, y ∉ S_A → TermA y = 0 := by
        intro y hy hnot
        have hderiv0 : deriv ϱ.toFun (tdist2 y / r t ^ 2) = 0 := by
          by_cases hb : y ∈ ball (0 : ℝ × ℝ) (r t / 2)
          · rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hb
            have hw1 : |y.1| < π := by linarith [pi_gt_three]
            have hw2 : |y.2| < π := by linarith [pi_gt_three]
            have htd : tdist2 y = y.1 ^ 2 + y.2 ^ 2 := by
              simp [tdist2, wrap_eq_self hw1, wrap_eq_self hw2]
            have hlt_half : |tdist2 y / r t ^ 2| < 1 / 2 := by
              rw [htd, abs_of_nonneg (by positivity), div_lt_iff₀ (sq_pos_of_pos hrt_pos)]
              have s1 : y.1 ^ 2 < (r t / 2) ^ 2 := by
                rw [← sq_abs]; exact pow_lt_pow_left₀ hb.1 (abs_nonneg _) (by norm_num)
              have s2 : y.2 ^ 2 < (r t / 2) ^ 2 := by
                rw [← sq_abs]; exact pow_lt_pow_left₀ hb.2 (abs_nonneg _) (by norm_num)
              nlinarith
            have hloc : ϱ.toFun =ᶠ[𝓝 (tdist2 y / r t ^ 2)] fun _ => (1 : ℝ) := by
              have hopen : IsOpen {s : ℝ | |s| < 1 / 2} := isOpen_lt continuous_abs continuous_const
              exact Filter.mem_of_superset (hopen.mem_nhds hlt_half) fun s hs => ϱ.one s hs.le
            rw [hloc.deriv_eq, deriv_const]
          · -- `y ∉ ball 0 (r t / 2)` and `y ∈ cell` and `y ∉ S_A` implies `2 * r t ≤ elen y`
            have hge2r : 2 * r t ≤ elen y := by
              by_contra hlt
              push Not at hlt
              exact hnot ⟨⟨hlt, hy.1⟩, hb⟩
            obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
            have htd : tdist2 y = elen y ^ 2 := by
              unfold tdist2 elen
              rw [← sq_abs (wrap y.1), PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.1), sq_abs,
                ← sq_abs (wrap y.2), PeriodizeAux.abs_wrap_eq_of_abs_le_pi (abs_le.2 hy.1.2), sq_abs,
                Real.sq_sqrt (by positivity)]
            have hgt_r0 : r0 < |tdist2 y / r t ^ 2| := by
              rw [htd, abs_of_nonneg (by positivity), lt_div_iff₀ (sq_pos_of_pos hrt_pos)]
              have : 4 * r t ^ 2 ≤ elen y ^ 2 := by nlinarith
              nlinarith [sq_pos_of_pos hrt_pos]
            have hloc : ϱ.toFun =ᶠ[𝓝 (tdist2 y / r t ^ 2)] fun _ => (0 : ℝ) := by
              have hopen : IsOpen {s : ℝ | r0 < |s|} := isOpen_lt continuous_const continuous_abs
              exact Filter.mem_of_superset (hopen.mem_nhds hgt_r0) fun s hs => hsupp s hs.le
            rw [hloc.deriv_eq, deriv_const]
        simp [TermA, hderiv0]
      have hA_eq : ∫ y in K, TermA y = ∫ y in S_A, TermA y :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hK_meas.nullMeasurableSet hSA_sub_K
          (Eventually.of_forall fun y hy => hA_van y hy.1 hy.2)
      rw [hA_eq]
      have hpt_A : ∀ y ∈ S_A, ‖TermA y‖ ≤ (16 * C_ϱ * Ck ^ 3 * |r' t / r t| / r t ^ 3) * |P t y| := by
        intro y hy
        rw [Real.norm_eq_abs]
        dsimp only [TermA]
        rw [abs_mul, abs_mul]
        have h1 : |2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)| ≤
            2 * C_ϱ * |r' t / r t| := by
          rw [show 2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t) =
              2 * (deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2)) * (r' t / r t) by ring,
            abs_mul, abs_mul, abs_of_pos zero_lt_two]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hϱ_bd _).1 zero_le_two)
            (abs_nonneg _)
        have hK_bd : |K_ab a b y| ≤ 8 * Ck ^ 3 / r t ^ 3 := by
          have hy_cd : y ∈ cell \ ball (0 : ℝ × ℝ) (r t / 2) := ⟨hy.1.2, hy.2⟩
          have h0_b : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (r t / 2 / 4) := by
            rw [mem_ball_zero_iff, norm_zero]; positivity
          have hk1 := hkb 1 (r := r t / 2) (by positivity) (by linarith) h0_b hy_cd
          rw [zero_sub, norm_iteratedFDeriv_one] at hk1
          simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hk1
          obtain ⟨L, hL, hLn⟩ := hLproj a
          have heb_n : ‖eb b‖ = 1 := by by_cases hb : b = 0 <;> simp [eb, hb, Prod.norm_def]
          have h2 : |K_ab a b y| ≤ ‖fderiv ℝ velKernel (-y)‖ := by
            dsimp only [K_ab]; rw [← hL]
            calc |L (fderiv ℝ velKernel (-y) (eb b))| = ‖L (fderiv ℝ velKernel (-y) (eb b))‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ‖L‖ * ‖fderiv ℝ velKernel (-y) (eb b)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (‖fderiv ℝ velKernel (-y)‖ * ‖eb b‖) :=
                  mul_le_mul hLn (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
              _ = ‖fderiv ℝ velKernel (-y)‖ := by rw [heb_n, mul_one, one_mul]
          have he_ge : r t / 2 ≤ elen y := by
            have hy_n : r t / 2 ≤ ‖y‖ := by
              have : y ∉ ball (0 : ℝ × ℝ) (r t / 2) := hy.2
              rwa [mem_ball_zero_iff, not_lt] at this
            exact hy_n.trans (norm_le_elen y)
          calc |K_ab a b y| ≤ Ck ^ 3 / elen y ^ 3 := h2.trans hk1
            _ ≤ Ck ^ 3 / (r t / 2) ^ 3 :=
                div_le_div_of_nonneg_left (pow_nonneg (by linarith) 3) (by positivity)
                  (pow_le_pow_left₀ (by positivity) he_ge 3)
            _ = 8 * Ck ^ 3 / r t ^ 3 := by ring
        calc |2 * deriv ϱ.toFun (tdist2 y / r t ^ 2) * (tdist2 y / r t ^ 2) * (r' t / r t)| *
              |P t y| * |K_ab a b y|
            ≤ (2 * C_ϱ * |r' t / r t|) * |P t y| * (8 * Ck ^ 3 / r t ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) hK_bd
                (abs_nonneg _) (by positivity)
          _ = (16 * C_ϱ * Ck ^ 3 * |r' t / r t| / r t ^ 3) * |P t y| := by ring
      have hP_abs_SA : IntegrableOn (fun y => |P t y|) S_A :=
        (hP_t.continuous.abs.continuousOn.integrableOn_compact isCompact_cell).mono_set
          fun _ hy => hy.1.2
      have hP_sq_SA : IntegrableOn (fun y => (P t y) ^ 2) S_A :=
        ((hP_t.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
          fun _ hy => hy.1.2
      have hnorm_A : |∫ y in S_A, TermA y| ≤
          (16 * C_ϱ * Ck ^ 3 * |r' t / r t| / r t ^ 3) * ∫ y in S_A, |P t y| := by
        have h1 := norm_integral_le_integral_norm (f := TermA) (μ := volume.restrict S_A)
        rw [Real.norm_eq_abs] at h1
        have h2 := setIntegral_mono_on (hA_int.mono_set hSA_sub_K).norm
          (hP_abs_SA.const_mul _) hSA_meas hpt_A
        rw [integral_const_mul] at h2
        exact h1.trans h2
      have hcs := cauchy_schwarz_setIntegral hSA_meas hSA_fin hP_sq_SA hP_abs_SA
      have hvol : √(volume.real S_A) ≤ 4 * r t := by
        have h1 : volume.real S_A ≤ volume.real (disk (2 * r t)) :=
          measureReal_mono (fun _ hy => hy.1.1) (volume_disk_ne_top (2 * r t))
        have h2 := volume_disk_le (2 * r t) (by positivity)
        calc √(volume.real S_A) ≤ √(4 * (2 * r t) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
          _ = √((4 * r t) ^ 2) := by congr 1; ring
          _ = 4 * r t := Real.sqrt_sq (by positivity)
      have hL2_P : √(∫ y in S_A, (P t y) ^ 2) ≤ 4 * C_H * r t ^ 2 := by
        have hmono : ∫ y in S_A, (P t y) ^ 2 ≤ ∫ y in disk (2 * r t) ∩ cell, (P t y) ^ 2 :=
          setIntegral_mono_set
            (((hP_t.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
              (inter_subset_right : disk (2 * r t) ∩ cell ⊆ cell))
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall (fun _ hy => hy.1 : S_A ⊆ disk (2 * r t) ∩ cell))
        have hloc_P := (hloc t ht_cc (2 * r t) (by linarith [(hr_rng t ht_cc).1]) (by linarith)).1
        calc √(∫ y in S_A, (P t y) ^ 2) ≤ √(∫ y in disk (2 * r t) ∩ cell, (P t y) ^ 2) :=
              Real.sqrt_le_sqrt hmono
          _ ≤ C_H * (2 * r t) ^ 2 := hloc_P
          _ = 4 * C_H * r t ^ 2 := by ring
      have hint_P : ∫ y in S_A, |P t y| ≤ 16 * C_H * r t ^ 3 := by
        calc ∫ y in S_A, |P t y| ≤ (4 * r t) * (4 * C_H * r t ^ 2) :=
              hcs.trans (mul_le_mul hvol hL2_P (Real.sqrt_nonneg _) (by positivity))
          _ = 16 * C_H * r t ^ 3 := by ring
      calc |∫ y in S_A, TermA y|
          ≤ (16 * C_ϱ * Ck ^ 3 * |r' t / r t| / r t ^ 3) * (16 * C_H * r t ^ 3) :=
            hnorm_A.trans (mul_le_mul_of_nonneg_left hint_P (by positivity))
        _ = 256 * C_ϱ * Ck ^ 3 * |r' t / r t| * C_H := by
            have := hrt_pos.ne'; field_simp; ring
    -- Bound Term B via IBP + dyadic annuli:
    -- `|∫_K TermB| ≤ 384 * C_φ * C_u * C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2`
    have hbd_B : |∫ y in K, TermB y| ≤
        384 * C_φ * C_u * C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2 := by
      set φ : ℝ × ℝ → ℝ := fun y => cutoffAt ϱ (r t) y * K_ab a b y
      obtain ⟨hφ_SP, hφ_van, hφ_grad⟩ := hφ_sp hrt_pos hrt_le1 a b
      -- Rewrite `∫_K TermB = ∫_cell φ * (-(∇P·u))`
      have hB_cell : ∫ y in K, TermB y = ∫ y in cell, φ y * (-(fderiv ℝ (P t) y (u t y))) := by
        have heq_on_K : ∀ y ∈ K, TermB y = φ y * (-(fderiv ℝ (P t) y (u t y))) := fun y _ => by
          simp only [TermB, φ]; ring
        rw [setIntegral_congr_fun hK_meas heq_on_K]
        symm
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_cell.nullMeasurableSet sdiff_subset ?_
        refine Eventually.of_forall fun y hy => ?_
        have hy_b : y ∈ ball (0 : ℝ × ℝ) (r t / 2) := by
          have hy_bmin : y ∈ ball (0 : ℝ × ℝ) (r_min / 4) := by
            by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩
          rw [mem_ball_zero_iff] at hy_bmin ⊢; linarith [(hr_rng t ht_cc).1]
        have hφ0 : φ y = 0 := hφ_van y hy_b
        rw [hφ0, zero_mul]
      rw [hB_cell, integral_cell_ibp_div_free hφ_SP ⟨hP_t, hP_per_t⟩ hu_sm hu_per
        (hu_vel.div_free (hu_sm.of_le (by simp)))]
      -- Now `fderiv ℝ φ y = 0` on `ball 0 (r t / 2)`, so integral restricts to `cell \ ball 0 (r t / 2)`
      set K_t : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) (r t / 2)
      have hKt_meas : MeasurableSet K_t := measurableSet_cell.diff isOpen_ball.measurableSet
      have hKt_sub_d : K_t ⊆ cell \ disk (r t / 2) := fun y hy =>
        ⟨hy.1, fun hd => hy.2 (by rw [mem_ball_zero_iff]; exact (norm_le_elen y).trans_lt hd)⟩
      have hIBP_Kt : ∫ y in cell, (fderiv ℝ φ y (u t y)) * P t y =
          ∫ y in K_t, (fderiv ℝ φ y (u t y)) * P t y := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_cell.nullMeasurableSet sdiff_subset ?_
        refine Eventually.of_forall fun y hy => ?_
        have hy_b : y ∈ ball (0 : ℝ × ℝ) (r t / 2) := by
          by_contra hnot; exact hy.2 ⟨hy.1, hnot⟩
        have hloc0 : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds hy_b) fun w hw => hφ_van w hw
        rw [Filter.EventuallyEq.fderiv_eq hloc0, fderiv_const_apply]
        simp
      rw [hIBP_Kt]
      set g_B : ℝ × ℝ → ℝ :=
        (cell \ disk (r t / 2)).indicator (fun y => (C_φ / elen y ^ 4) * ‖u t y‖ * |P t y|)
      have hgB_int_cd : IntegrableOn (fun y => (C_φ / elen y ^ 4) * ‖u t y‖ * |P t y|)
          (cell \ disk (r t / 2)) := by
        have hcomp_d : IsCompact (cell \ disk (r t / 2)) :=
          isCompact_cell.diff (isOpen_lt (Real.continuous_sqrt.comp
            ((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const)
        have hcont : ContinuousOn (fun y => (C_φ / elen y ^ 4) * ‖u t y‖ * |P t y|)
            (cell \ disk (r t / 2)) := by
          have he : Continuous elen :=
            Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
          refine ((continuousOn_const.div (he.continuousOn.pow 4) fun y hy => ?_).mul
            hu_sm.continuous.norm.continuousOn).mul hP_t.continuous.abs.continuousOn
          have hge : r t / 2 ≤ elen y := not_lt.1 hy.2
          exact pow_ne_zero 4 (by linarith)
        exact hcont.integrableOn_compact hcomp_d
      have hgB_cell : IntegrableOn g_B cell := by
        have hmeas_cd : MeasurableSet (cell \ disk (r t / 2)) :=
          measurableSet_cell.diff (measurableSet_disk (r t / 2))
        rw [← integrable_indicator_iff measurableSet_cell]
        have heq : cell.indicator g_B =
            (cell \ disk (r t / 2)).indicator (fun y => (C_φ / elen y ^ 4) * ‖u t y‖ * |P t y|) := by
          funext y
          by_cases h1 : y ∈ cell \ disk (r t / 2)
          · simp only [g_B, indicator_of_mem h1.1, indicator_of_mem h1]
          · by_cases h2 : y ∈ cell
            · simp only [g_B, indicator_of_mem h2, indicator_of_notMem h1]
            · simp only [g_B, indicator_of_notMem h2, indicator_of_notMem h1]
        rw [heq, integrable_indicator_iff hmeas_cd]
        exact hgB_int_cd
      have hnorm_B : |∫ y in K_t, (fderiv ℝ φ y (u t y)) * P t y| ≤
          ∫ y in cell \ disk (r t / 2), g_B y := by
        have h1 := norm_integral_le_integral_norm
          (f := fun y => (fderiv ℝ φ y (u t y)) * P t y) (μ := volume.restrict K_t)
        rw [Real.norm_eq_abs] at h1
        have hcont_ibp : Continuous (fun y => (fderiv ℝ φ y (u t y)) * P t y) := by
          have hfd_φ : Continuous (fderiv ℝ φ) := hφ_SP.smooth.continuous_fderiv (by simp)
          exact (isBoundedBilinearMap_apply.continuous.comp (hfd_φ.prodMk hu_sm.continuous)).mul
            hP_t.continuous
        have hpt : ∀ y ∈ K_t, ‖(fderiv ℝ φ y (u t y)) * P t y‖ ≤ g_B y := by
          intro y hy
          dsimp only [g_B]
          rw [indicator_of_mem (hKt_sub_d hy), norm_mul, Real.norm_eq_abs]
          have hfd_le : ‖fderiv ℝ φ y (u t y)‖ ≤ (C_φ / elen y ^ 4) * ‖u t y‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hφ_grad y hy) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_right hfd_le (abs_nonneg _)
        have h2 := setIntegral_mono_on
          ((hcont_ibp.norm.continuousOn.integrableOn_compact isCompact_cell).mono_set sdiff_subset)
          (hgB_cell.mono_set sdiff_subset) hKt_meas hpt
        have h3 := setIntegral_mono_set (hgB_cell.mono_set sdiff_subset)
          (Eventually.of_forall fun y => indicator_nonneg
            (fun z _ => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
              (pow_nonneg (Real.sqrt_nonneg _) 4)) (norm_nonneg _)) (abs_nonneg _)) y)
          (Eventually.of_forall hKt_sub_d)
        exact h1.trans (h2.trans h3)
      -- Apply dyadic annulus sum with `r₀ = r t / 2`
      set L_half : ℝ := 1 + max (log (1 / (r t / 2))) 0
      have hLhalf_ge1 : 1 ≤ L_half := by simp only [L_half]; linarith [le_max_right (log (1 / (r t / 2))) 0]
      have hdyad := dyadic_annulus_sum_le (r₀ := r t / 2) (by positivity)
        (five_le_two_pow_ceil_mul (by positivity)) hgB_cell
        (fun y _ => indicator_nonneg (fun z _ => mul_nonneg (mul_nonneg (div_nonneg (by positivity)
          (pow_nonneg (Real.sqrt_nonneg _) 4)) (norm_nonneg _)) (abs_nonneg _)) y)
        (B := fun _ => 16 * C_φ * C_u * C_H ^ 2 * L_half) (fun m => by
          set rm := (2 : ℝ) ^ m * (r t / 2)
          set Am := {y : ℝ × ℝ | y ∈ cell ∧ rm ≤ elen y ∧ elen y < (2 : ℝ) ^ (m + 1) * (r t / 2)}
          have hrm_pos : 0 < rm := by positivity
          have h2rm : (2 : ℝ) ^ (m + 1) * (r t / 2) = 2 * rm := by simp only [rm, pow_succ]; ring
          have hAm_meas : MeasurableSet Am := measurableSet_annulus_elen _ _
          have hAm_sub_cell : Am ⊆ cell := fun _ hy => hy.1
          have hAm_sub_d : Am ⊆ disk (2 * rm) ∩ cell := fun y hy => ⟨h2rm ▸ hy.2.2, hy.1⟩
          have hrm_ge_half : r t / 2 ≤ rm :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
          have hpt_m : ∀ y ∈ Am, g_B y ≤ (C_φ / rm ^ 4) * (‖u t y‖ * |P t y|) := by
            intro y hy
            have hy_mem : y ∈ cell \ disk (r t / 2) := ⟨hy.1, fun hd => by
              have : elen y < r t / 2 := hd; linarith [hy.2.1]⟩
            dsimp only [g_B]
            rw [indicator_of_mem hy_mem]
            have hdiv : C_φ / elen y ^ 4 ≤ C_φ / rm ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos hrm_pos 4)
                (pow_le_pow_left₀ hrm_pos.le hy.2.1 4)
            have hstep := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg (u t y)) (abs_nonneg (P t y)))
            linarith
          have hu_sq_Am : IntegrableOn (fun y => ‖u t y‖ ^ 2) Am :=
            ((hu_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
              hAm_sub_cell
          have hP_sq_Am : IntegrableOn (fun y => |P t y| ^ 2) Am :=
            ((hP_t.continuous.abs.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
              hAm_sub_cell
          have hprod_Am : IntegrableOn (fun y => ‖u t y‖ * |P t y|) Am :=
            ((hu_sm.continuous.norm.mul hP_t.continuous.abs).continuousOn.integrableOn_compact
              isCompact_cell).mono_set hAm_sub_cell
          have hmono_m := setIntegral_mono_on (hgB_cell.mono_set hAm_sub_cell)
            (hprod_Am.const_mul (C_φ / rm ^ 4)) hAm_meas hpt_m
          rw [integral_const_mul] at hmono_m
          have hcs := cauchy_schwarz_mul_setIntegral hAm_meas hu_sq_Am hP_sq_Am hprod_Am
          have hP_Am : √(∫ y in Am, |P t y| ^ 2) ≤ 4 * C_H * rm ^ 2 := by
            simp_rw [sq_abs]
            by_cases h5 : 2 * rm ≤ 5
            · have hmono_sq : ∫ y in Am, (P t y) ^ 2 ≤ ∫ y in disk (2 * rm) ∩ cell, (P t y) ^ 2 :=
                setIntegral_mono_set
                  (((hP_t.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
                    (inter_subset_right : disk (2 * rm) ∩ cell ⊆ cell))
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_d)
              have hrm_ge : r_min / 4 ≤ 2 * rm := by linarith [(hr_rng t ht_cc).1]
              calc √(∫ y in Am, (P t y) ^ 2) ≤ √(∫ y in disk (2 * rm) ∩ cell, (P t y) ^ 2) :=
                    Real.sqrt_le_sqrt hmono_sq
                _ ≤ C_H * (2 * rm) ^ 2 := (hloc t ht_cc (2 * rm) hrm_ge h5).1
                _ = 4 * C_H * rm ^ 2 := by ring
            · push Not at h5
              have hmono_sq : ∫ y in Am, (P t y) ^ 2 ≤ ∫ y in cell, (P t y) ^ 2 :=
                setIntegral_mono_set
                  ((hP_t.continuous.pow 2).continuousOn.integrableOn_compact isCompact_cell)
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_cell)
              have h1 : 1 ≤ 4 * rm ^ 2 := by nlinarith
              calc √(∫ y in Am, (P t y) ^ 2) ≤ √(∫ y in cell, (P t y) ^ 2) := Real.sqrt_le_sqrt hmono_sq
                _ ≤ C_H := (hglob t ht_cc).1
                _ ≤ C_H * (4 * rm ^ 2) := le_mul_of_one_le_right hCH h1
                _ = 4 * C_H * rm ^ 2 := by ring
          have hu_Am : √(∫ y in Am, ‖u t y‖ ^ 2) ≤ 4 * C_u * C_H * rm ^ 2 * L_half := by
            by_cases h5 : 2 * rm ≤ 5
            · have hmono_sq : ∫ y in Am, ‖u t y‖ ^ 2 ≤ ∫ y in disk (2 * rm) ∩ cell, ‖u t y‖ ^ 2 :=
                setIntegral_mono_set
                  (((hu_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell).mono_set
                    (inter_subset_right : disk (2 * rm) ∩ cell ⊆ cell))
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_d)
              have hrm_ge : r_min / 4 ≤ 2 * rm := by linarith [(hr_rng t ht_cc).1]
              have hloc_u := hu_L2 ϱ hrmin hrmin1 hCH (hθ_all t ht_cc).1 (hθ_all t ht_cc).2.1
                (hθ_all t ht_cc).2.2.1 (hθ_all t ht_cc).2.2.2
                (fun rad h1 h2 => (hloc t ht_cc rad h1 h2).2) (hglob t ht_cc).2
                (2 * rm) hrm_ge h5
              have hlog_le : 1 + max (log (1 / (2 * rm))) 0 ≤ L_half := by
                simp only [L_half]
                gcongr
                linarith
              calc √(∫ y in Am, ‖u t y‖ ^ 2) ≤ √(∫ y in disk (2 * rm) ∩ cell, ‖u t y‖ ^ 2) :=
                    Real.sqrt_le_sqrt hmono_sq
                _ ≤ C_u * C_H * (2 * rm) ^ 2 * (1 + max (log (1 / (2 * rm))) 0) := hloc_u
                _ ≤ C_u * C_H * (2 * rm) ^ 2 * L_half :=
                    mul_le_mul_of_nonneg_left hlog_le (by positivity)
                _ = 4 * C_u * C_H * rm ^ 2 * L_half := by ring
            · push Not at h5
              have hmono_sq : ∫ y in Am, ‖u t y‖ ^ 2 ≤ ∫ y in cell, ‖u t y‖ ^ 2 :=
                setIntegral_mono_set
                  ((hu_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_cell)
                  (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hAm_sub_cell)
              have hL2_u := vel_L2_cell_le (hθ_all t ht_cc).1 (hθ_all t ht_cc).2.1
                (hθ_all t ht_cc).2.2.2
              have h1 : 2 ≤ 4 * C_u * rm ^ 2 * L_half := by
                have hrm2 : 1 ≤ rm ^ 2 := by nlinarith
                have h2 : 4 ≤ 4 * C_u * rm ^ 2 := by nlinarith
                nlinarith
              calc √(∫ y in Am, ‖u t y‖ ^ 2) ≤ √(2 * ∫ y in cell, (θ t y) ^ 2) :=
                    Real.sqrt_le_sqrt (hmono_sq.trans hL2_u)
                _ = √2 * √(∫ y in cell, (θ t y) ^ 2) := Real.sqrt_mul zero_le_two _
                _ ≤ 2 * C_H := mul_le_mul (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
                    (hglob t ht_cc).2 (Real.sqrt_nonneg _) zero_le_two
                _ ≤ (4 * C_u * rm ^ 2 * L_half) * C_H := mul_le_mul_of_nonneg_right h1 hCH
                _ = 4 * C_u * C_H * rm ^ 2 * L_half := by ring
          have hstep : ∫ y in Am, ‖u t y‖ * |P t y| ≤ 16 * C_u * C_H ^ 2 * rm ^ 4 * L_half := by
            calc ∫ y in Am, ‖u t y‖ * |P t y|
                ≤ (4 * C_u * C_H * rm ^ 2 * L_half) * (4 * C_H * rm ^ 2) :=
                  hcs.trans (mul_le_mul hu_Am hP_Am (Real.sqrt_nonneg _) (by positivity))
              _ = 16 * C_u * C_H ^ 2 * rm ^ 4 * L_half := by ring
          calc ∫ y in Am, g_B y ≤ (C_φ / rm ^ 4) * (16 * C_u * C_H ^ 2 * rm ^ 4 * L_half) :=
                hmono_m.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
            _ = 16 * C_φ * C_u * C_H ^ 2 * L_half := by
                have := hrm_pos.ne'; field_simp)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hdyad
      have hM_le := dyadic_M_bound (r₀ := r t / 2) (by positivity) (by linarith)
      have hLhalf_le : L_half ≤ 2 * (1 + max (log (1 / r t)) 0) := by
        have hlog_eq : log (1 / (r t / 2)) = log 2 + log (1 / r t) := by
          rw [show 1 / (r t / 2) = 2 * (1 / r t) by ring, Real.log_mul (by norm_num) (by positivity)]
        have hlog2 : log 2 ≤ 1 := by
          have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ exp 1 by linarith [add_one_le_exp (1 : ℝ)])
          rwa [Real.log_exp] at this
        have hmax : max (log (1 / (r t / 2))) 0 ≤ 1 + max (log (1 / r t)) 0 := by
          rw [hlog_eq]
          exact max_le (by linarith [le_max_left (log (1 / r t)) 0])
            (by linarith [le_max_right (log (1 / r t)) 0])
        simp only [L_half]; linarith [le_max_right (log (1 / r t)) 0]
      calc |∫ y in K_t, (fderiv ℝ φ y (u t y)) * P t y|
          ≤ ((Nat.ceil (log (5 / (r t / 2)) / log 2) + 1 : ℕ) : ℝ) *
              (16 * C_φ * C_u * C_H ^ 2 * L_half) := hnorm_B.trans hdyad
        _ ≤ (6 * L_half) * (16 * C_φ * C_u * C_H ^ 2 * L_half) :=
            mul_le_mul_of_nonneg_right hM_le (by positivity)
        _ = 96 * C_φ * C_u * C_H ^ 2 * L_half ^ 2 := by ring
        _ ≤ 96 * C_φ * C_u * C_H ^ 2 * (2 * (1 + max (log (1 / r t)) 0)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLhalf_le 2) (by positivity)
        _ = 384 * C_φ * C_u * C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2 := by ring
    -- Combine Term A and Term B into `C_lip / 2 * (...)`
    have hM1 : 256 * C_ϱ * Ck ^ 3 ≤ C_lip / 2 := by
      simp only [C_lip]
      linarith [le_max_left (256 * C_ϱ * Ck ^ 3) (384 * C_φ * C_u)]
    have hM2 : 384 * C_φ * C_u ≤ C_lip / 2 := by
      simp only [C_lip]
      linarith [le_max_right (256 * C_ϱ * Ck ^ 3) (384 * C_φ * C_u)]
    calc |(∫ y in K, TermA y) + ∫ y in K, TermB y|
        ≤ |∫ y in K, TermA y| + |∫ y in K, TermB y| := abs_add_le _ _
      _ ≤ 256 * C_ϱ * Ck ^ 3 * |r' t / r t| * C_H +
            384 * C_φ * C_u * C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2 := add_le_add hbd_A hbd_B
      _ ≤ (C_lip / 2) * (|r' t / r t| * C_H) +
            (C_lip / 2) * (C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2) := by
          have h1 : 256 * C_ϱ * Ck ^ 3 * |r' t / r t| * C_H =
              (256 * C_ϱ * Ck ^ 3) * (|r' t / r t| * C_H) := by ring
          have h2 : 384 * C_φ * C_u * C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2 =
              (384 * C_φ * C_u) * (C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2) := by ring
          rw [h1, h2]
          exact add_le_add (mul_le_mul_of_nonneg_right hM1 (by positivity))
            (mul_le_mul_of_nonneg_right hM2 (by positivity))
      _ = C_lip * (|r' t / r t| * C_H + C_H ^ 2 * (1 + max (log (1 / r t)) 0) ^ 2) / 2 := by ring

end ChoiceAux

end SQG
