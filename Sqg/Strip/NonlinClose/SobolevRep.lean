/-
Canonical Sobolev representatives (`sobolevRep`) and finite Fourier truncations (`fourierTrunc`)
on the two-strip cylinder `ℝ / (2πNℤ) × P.E`, without requiring `ContinuousOn` a priori.

Main exports (all 100% unconditional, `[propext, Classical.choice, Quot.sound]`):
1. `H1D_exists_of_weak_bounds_int`: 1D `H1D` reconstruction from `IntegrableOn` weak bounds.
2. `exists_H1D_modes_of_hmLe_ae`: horizontal Fourier–`H1D` mode decomposition for arbitrary
   `HmLeRaw (N : ℝ) lo hi m f A` functions (no `ContinuousOn` hypothesis).
3. `ae_eq_of_cylModes_ae_eq`: uniqueness of `L¹` cylinder functions from their horizontal Fourier
   modes (via 1D Fejér kernel from `CylTools`).
4. `sobolevRep`: canonical, uniquely determined, `ℝ`-linear `ContinuousOn (univ ×ˢ P.E)` (and
   `ContDiffOn ℝ (m - 2)`) representative agreeing a.e. with any `f ∈ H^m` (`m ≥ 2`), and
   agreeing pointwise on `univ ×ˢ P.E` whenever `f` is already `PerX N` and `ContinuousOn`.
5. `fourierTrunc`: finite horizontal Fourier truncation `cylProj N (Iic K) (sobolevRep N P f)`,
   which is `PerX N`, `ContDiffOn ℝ (m - 1)` on `univ ×ˢ P.E` (so `P.p * fourierTrunc` satisfies
   `ZeroExt P m`!), bounded in `H^m` by `(m + 1) * A`, and converges in `L²` to `f` at rate
   `N / (K + 1) * A`.
-/
import Sqg.Strip.NonlinClose.CylTools

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. 1D `H1D` reconstruction for integrable functions -/

/-- 1D Riesz + Du Bois-Reymond reconstruction of `u : H1D lo hi j` from weak derivative bounds
on any `IntegrableOn f (symE lo hi) volume` (no `ContinuousOn` hypothesis). -/
theorem H1D_exists_of_weak_bounds_int {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (j : ℕ)
    {f : ℝ → ℝ} (hf_int : IntegrableOn f (symE lo hi) volume)
    {A : Fin (j + 1) → ℝ} (hA : ∀ r, 0 ≤ A r)
    (hweak : ∀ (r : Fin (j + 1)) (φ : ℝ → ℝ), IsTest1D lo hi φ →
      |∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y| ≤ A r * √(∫ y in symE lo hi, φ y ^ 2)) :
    ∃ u : H1D lo hi j,
      ((H1D.derivL2CLM hlo hlt j 0 u : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] f ∧
      ∀ r : Fin (j + 1), ‖H1D.derivL2CLM hlo hlt j r.1 u‖ ≤ A r := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have hint_mul_cont : ∀ {k g : ℝ → ℝ}, IntegrableOn k (symE lo hi) volume → Continuous g →
      IntegrableOn (fun y => k y * g y) (symE lo hi) volume := fun {k g} hk hg => by
    obtain ⟨M, hM⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hg.continuousOn
    refine (hk.norm.const_mul (max M 0)).mono' (hk.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
    have hMy : |g y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
    exact mul_le_mul_of_nonneg_left (hMy.trans (le_max_left _ _)) (abs_nonneg _)
  -- Step 1: For each `r ≤ j`, construct the weak derivative `g r : L2E lo hi` via Riesz representation
  have hg_ex : ∀ r : Fin (j + 1), ∃ g : L2E lo hi, ‖g‖ ≤ A r ∧
      ∀ φ, IsTest1D lo hi φ →
        (∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y) =
          (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, (g : ℝ → ℝ) y * φ y := by
    intro r
    let Λ : (ℝ → ℝ) → ℝ := fun φ => (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y
    have hint_f : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
        IntegrableOn (fun y => f y * iteratedDeriv r.1 φ y) (symE lo hi) volume := fun {φ} hφ =>
      hint_mul_cont hf_int (contDiff_infty_iteratedDeriv_1d hφ r.1).continuous
    have hadd : ∀ φ₁ φ₂, IsTest1D lo hi φ₁ → IsTest1D lo hi φ₂ →
        Λ (fun y => φ₁ y + φ₂ y) = Λ φ₁ + Λ φ₂ := by
      intro φ₁ φ₂ h1 h2
      dsimp only [Λ]
      have hid : iteratedDeriv r.1 (fun y => φ₁ y + φ₂ y) =
          fun y => iteratedDeriv r.1 φ₁ y + iteratedDeriv r.1 φ₂ y := by
        ext y
        exact iteratedDeriv_add (h1.1.contDiffAt.of_le (by simp)) (h2.1.contDiffAt.of_le (by simp))
      rw [hid]
      have hmul : (fun y => f y * (iteratedDeriv r.1 φ₁ y + iteratedDeriv r.1 φ₂ y)) =
          fun y => f y * iteratedDeriv r.1 φ₁ y + f y * iteratedDeriv r.1 φ₂ y := by ext y; ring
      rw [hmul, integral_add (hint_f h1.1) (hint_f h2.1)]; ring
    have hsmul : ∀ (c : ℝ) φ, IsTest1D lo hi φ → Λ (fun y => c * φ y) = c * Λ φ := by
      intro c φ hφ
      dsimp only [Λ]
      have hid : iteratedDeriv r.1 (fun y => c * φ y) = fun y => c * iteratedDeriv r.1 φ y := by
        ext y; exact iteratedDeriv_const_mul c (hφ.1.contDiffAt.of_le (by simp))
      rw [hid]
      have hmul : (fun y => f y * (c * iteratedDeriv r.1 φ y)) =
          fun y => c * (f y * iteratedDeriv r.1 φ y) := by ext y; ring
      rw [hmul, integral_const_mul]; ring
    have hbd : ∀ φ, IsTest1D lo hi φ → |Λ φ| ≤ A r * √(∫ y in symE lo hi, φ y ^ 2) := by
      intro φ hφ
      dsimp only [Λ]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hweak r φ hφ
    obtain ⟨g, hg_norm, hg_eq⟩ := exists_L2E_of_test1D_bound hlo hlt (hA r) Λ hadd hsmul hbd
    refine ⟨g, hg_norm, fun φ hφ => ?_⟩
    have h := hg_eq φ hφ
    dsimp only [Λ] at h
    have hsq1 : ((-1 : ℝ) ^ r.1) * ((-1 : ℝ) ^ r.1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y)
        = ((-1 : ℝ) ^ r.1) * (((-1 : ℝ) ^ r.1) * ∫ y in symE lo hi, f y * iteratedDeriv r.1 φ y) := by
            rw [← mul_assoc, hsq1, one_mul]
      _ = (-1 : ℝ) ^ r.1 * ∫ y in symE lo hi, (g : ℝ → ℝ) y * φ y := by rw [h]
  choose g hg_norm hg_eq using hg_ex
  -- Step 2: Du Bois-Reymond for each `r < j`
  have hc_ex : ∀ r : Fin j, ∃ c : ℝ × ℝ,
      (g ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        H1D.antiderivStep lo c (g ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ → ℝ) := by
    intro r
    set gr : ℝ → ℝ := (g ⟨r.1, Nat.lt_succ_of_lt r.2⟩ : ℝ → ℝ)
    set gr1 : ℝ → ℝ := (g ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ : ℝ → ℝ)
    have hgr_int : IntegrableOn gr (symE lo hi) volume := (Lp.memLp _).integrable one_le_two
    have hgr1_int : IntegrableOn gr1 (symE lo hi) volume := (Lp.memLp _).integrable one_le_two
    set F0 : ℝ → ℝ := H1D.antiderivStep lo (0, 0) gr1
    have hF0_int : IntegrableOn F0 (symE lo hi) volume :=
      (H1D.antiderivStep_continuousOn hlo hlt (0, 0) hgr1_int).integrableOn_compact (isCompact_symE hlo)
    set h : ℝ → ℝ := fun y => gr y - F0 y
    have hh_int : IntegrableOn h (symE lo hi) volume := hgr_int.sub hF0_int
    have horth_E : ∀ φ, IsTest1D lo hi φ → (∫ y in symE lo hi, h y * deriv φ y) = 0 := by
      intro φ hφ
      have h1 := hg_eq ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (deriv φ) hφ.deriv
      have h2 := hg_eq ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ φ hφ
      rw [iteratedDeriv_succ'] at h2
      have hne1 : ((-1 : ℝ) ^ r.1) ≠ 0 := pow_ne_zero r.1 (by norm_num)
      have hrel : (∫ y in symE lo hi, gr y * deriv φ y) = -(∫ y in symE lo hi, gr1 y * φ y) := by
        have heq : (-1 : ℝ) ^ r.1 * (∫ y in symE lo hi, gr y * deriv φ y) =
            (-1 : ℝ) ^ (r.1 + 1) * ∫ y in symE lo hi, gr1 y * φ y := h1.symm.trans h2
        rw [pow_succ] at heq
        have : (-1 : ℝ) ^ r.1 * ((∫ y in symE lo hi, gr y * deriv φ y) + ∫ y in symE lo hi, gr1 y * φ y) = 0 := by
          linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hne1
        · linarith
      have hibp0 : (∫ y in symE lo hi, F0 y * deriv φ y) = -(∫ y in symE lo hi, gr1 y * φ y) :=
        ibp_antiderivStep_symE hlo hlt (0, 0) hgr1_int hφ
      have hsub_eq : (fun y => h y * deriv φ y) = fun y => gr y * deriv φ y - F0 y * deriv φ y := by
        ext y; dsimp [h]; ring
      rw [hsub_eq, integral_sub (hint_mul_cont hgr_int (hφ.1.continuous_deriv (by simp)))
        (hint_mul_cont hF0_int (hφ.1.continuous_deriv (by simp))), hrel, hibp0, sub_self]
    have htest_of_Ioo : ∀ {a b : ℝ}, (a = lo ∧ b = hi ∨ a = -hi ∧ b = -lo) → ∀ (φ : ℝ → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        IsTest1D lo hi φ ∧ (∫ y in a..b, h y * deriv φ y) = ∫ y in symE lo hi, h y * deriv φ y := by
      intro a b hab φ hφ_cd hφ_comp hφ_sub
      have hsub_U : tsupport φ ⊆ Ioo (-hi) (-lo) ∪ Ioo lo hi := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hφ_sub.trans subset_union_right
        · exact hφ_sub.trans subset_union_left
      refine ⟨isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hsub_U, ?_⟩
      have hder_supp : ∀ y, y ∉ Ioo a b → deriv φ y = 0 := by
        intro y hy
        have hnot : y ∉ tsupport φ := fun hmem => hy (hφ_sub hmem)
        have hopen : IsOpen (tsupport φ)ᶜ := isClosed_closure.isOpen_compl
        have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hnot) fun t ht => by
            by_contra hne0; exact ht (subset_tsupport φ hne0)
        rw [hev.deriv_eq, deriv_const]
      have hle_ab : a ≤ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
      rw [intervalIntegral.integral_of_le hle_ab, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator (measurableSet_symE hlo)]
      congr 1; ext y
      by_cases hy : y ∈ Ioo a b
      · have h1 : y ∈ Ioc a b := ⟨hy.1, hy.2.le⟩
        have h2 : y ∈ symE lo hi := by
          rw [symE_eq_union hlo]
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨hy.1.le, hy.2.le⟩
          · exact Or.inl ⟨hy.1.le, hy.2.le⟩
        simp [h1, h2]
      · have hd0 : deriv φ y = 0 := hder_supp y hy
        by_cases h1 : y ∈ Ioc a b <;> by_cases h2 : y ∈ symE lo hi <;> simp [h1, h2, hd0]
    obtain ⟨c₂, hc₂⟩ := du_bois_reymond_Icc hlt
      (hh_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_right))
      (fun φ h1 h2 h3 => by
        obtain ⟨ht, heq⟩ := htest_of_Ioo (Or.inl ⟨rfl, rfl⟩) φ h1 h2 h3
        rw [heq]; exact horth_E φ ht)
    obtain ⟨c₁, hc₁⟩ := du_bois_reymond_Icc (by linarith : -hi < -lo)
      (hh_int.mono_set (by rw [symE_eq_union hlo]; exact subset_union_left))
      (fun φ h1 h2 h3 => by
        obtain ⟨ht, heq⟩ := htest_of_Ioo (Or.inr ⟨rfl, rfl⟩) φ h1 h2 h3
        rw [heq]; exact horth_E φ ht)
    refine ⟨(c₁, c₂), ?_⟩
    rw [symE_eq_union hlo, Measure.restrict_union
      (Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc]
    rw [EventuallyEq, ae_add_measure_iff]
    constructor
    · filter_upwards [hc₁, ae_restrict_mem measurableSet_Icc] with y hy hyIcc
      have hlt0 : ¬ (0 ≤ y) := by linarith [hyIcc.2]
      have h1 : gr y - F0 y = c₁ := hy
      have h2 : H1D.antiderivStep lo (c₁, c₂) gr1 y = c₁ + F0 y := by
        simp [H1D.antiderivStep, F0, hlt0]
      linarith
    · filter_upwards [hc₂, ae_restrict_mem measurableSet_Icc] with y hy hyIcc
      have hge0 : 0 ≤ y := le_trans hlo.le hyIcc.1
      have h1 : gr y - F0 y = c₂ := hy
      have h2 : H1D.antiderivStep lo (c₁, c₂) gr1 y = c₂ + F0 y := by
        simp [H1D.antiderivStep, F0, hge0]
      linarith
  choose c hc_ae using hc_ex
  let u : H1D lo hi j := (g ⟨j, Nat.lt_succ_self j⟩, c)
  have hrep_ae : ∀ (k : ℕ) (hk : k ≤ j),
      H1D.derivRep lo hi j u (j - k) =ᵐ[volume.restrict (symE lo hi)]
        (g ⟨j - k, by omega⟩ : ℝ → ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, H1D.derivRep_top]; exact EventuallyEq.rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hidx : j - (k + 1) + 1 = j - k := by omega
      have hae_next : H1D.derivRep lo hi j u (j - (k + 1) + 1) =ᵐ[volume.restrict (symE lo hi)]
          (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) := by
        have hL : H1D.derivRep lo hi j u (j - (k + 1) + 1) = H1D.derivRep lo hi j u (j - k) :=
          congrArg (H1D.derivRep lo hi j u) hidx
        have hR : (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) = (g ⟨j - k, by omega⟩ : ℝ → ℝ) :=
          congrArg (fun x : Fin (j + 1) => (g x : ℝ → ℝ)) (Fin.ext hidx)
        rw [hL, hR]; exact ih'
      have hstep_ae : H1D.derivRep lo hi j u (j - (k + 1)) =ᵐ[volume.restrict (symE lo hi)]
          H1D.antiderivStep lo (c ⟨j - (k + 1), by omega⟩) (g ⟨j - (k + 1) + 1, by omega⟩ : ℝ → ℝ) := by
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [H1D.derivRep_step lo hi j u (by omega : j - (k + 1) < j)]
        change H1D.antiderivStep lo (c ⟨j - (k + 1), by omega⟩) _ y = _
        dsimp [H1D.antiderivStep]
        by_cases h0 : 0 ≤ y
        · simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).1 h0]
        · have hlt0 : y < 0 := lt_of_not_ge h0
          simp only [h0, ↓reduceIte]
          rw [(intervalIntegral_congr_ae_symE hlo hae_next hy).2 hlt0]
      exact hstep_ae.trans (hc_ae ⟨j - (k + 1), by omega⟩).symm
  have hderiv_eq : ∀ r : Fin (j + 1), H1D.derivL2CLM hlo hlt j r.1 u = g r := by
    intro r
    have hsub : j - (j - r.1) = r.1 := by omega
    have hL : H1D.derivRep lo hi j u (j - (j - r.1)) = H1D.derivRep lo hi j u r.1 :=
      congrArg (H1D.derivRep lo hi j u) hsub
    have hR : (g ⟨j - (j - r.1), by omega⟩ : ℝ → ℝ) = (g r : ℝ → ℝ) :=
      congrArg (fun x : Fin (j + 1) => (g x : ℝ → ℝ)) (Fin.ext hsub)
    have h := hrep_ae (j - r.1) (by omega)
    rw [hL, hR] at h
    refine Lp.ext ?_
    exact (H1D.derivL2CLM_coeFn hlo hlt j r.1 (Nat.lt_succ_iff.1 r.2) u).trans h
  have hg0_eq_f : (g ⟨0, Nat.zero_lt_succ j⟩ : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] f := by
    set U : Set ℝ := Ioo (-hi) (-lo) ∪ Ioo lo hi
    have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
    have hμ_eq : volume.restrict (symE lo hi) = volume.restrict U := volume_restrict_symE_eq_open hlo
    set g0fn : ℝ → ℝ := (g ⟨0, Nat.zero_lt_succ j⟩ : ℝ → ℝ)
    have hintU : IntegrableOn (fun y => g0fn y - f y) U volume := by
      have h1 : IntegrableOn (fun y => g0fn y - f y) (symE lo hi) volume :=
        ((Lp.memLp (g ⟨0, Nat.zero_lt_succ j⟩)).integrable one_le_two).sub hf_int
      unfold IntegrableOn; rwa [← hμ_eq]
    have hzero_U : ∀ᵐ y ∂volume, y ∈ U → g0fn y - f y = 0 := by
      refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hintU.locallyIntegrableOn ?_
      intro φ hφ_cd hφ_comp hφ_sub
      have hφ_test : IsTest1D lo hi φ := isTest1D_of_compact_open hlo hlt hφ_cd hφ_comp hφ_sub
      have h0 := hg_eq ⟨0, Nat.zero_lt_succ j⟩ φ hφ_test
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h0
      have hfull : (∫ y, φ y • (g0fn y - f y)) = ∫ y in symE lo hi, (g0fn y * φ y - f y * φ y) := by
        rw [hμ_eq, ← integral_indicator hU_open.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ U
        · simp [hy, smul_eq_mul]; ring
        · have hφ0 : φ y = 0 := by by_contra hne; exact hy (hφ_sub (subset_tsupport φ hne))
          simp [hy, hφ0]
      have hint_gφ : IntegrableOn (fun y => g0fn y * φ y) (symE lo hi) volume :=
        hint_mul_cont ((Lp.memLp (g ⟨0, Nat.zero_lt_succ j⟩)).integrable one_le_two) hφ_cd.continuous
      have hint_fφ : IntegrableOn (fun y => f y * φ y) (symE lo hi) volume :=
        hint_mul_cont hf_int hφ_cd.continuous
      rw [hfull, integral_sub hint_gφ hint_fφ, h0, sub_self]
    rw [EventuallyEq, hμ_eq, ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hzero_U] with y hy hyU
    linarith [hy hyU]
  refine ⟨u, ?_, fun r => by rw [hderiv_eq r]; exact hg_norm r⟩
  have h0 := hderiv_eq ⟨0, Nat.zero_lt_succ j⟩
  rw [h0]; exact hg0_eq_f

/-! ### 2. Integrability of horizontal Fourier modes & duality bound without `ContinuousOn` -/

lemma integrableOn_cylMode_aux {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) (hw : Continuous w) (c : ℝ) :
    IntegrableOn (fun y => c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x)
      (symE lo hi) volume := by
  have h2πN : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π * N)) hw.continuousOn
  have hfw : Integrable (fun q : ℝ × ℝ => f q * w q.1) (cylMeas (N : ℝ) lo hi) := by
    refine (hf.norm.const_mul (max M 0)).mono'
      (hf.aestronglyMeasurable.mul (hw.comp continuous_fst).aestronglyMeasurable) ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
    have hbd : |w q.1| ≤ max M 0 := by
      have := (hM q.1 (Ioc_subset_Icc_self hq.1)).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have hfub : Integrable (fun y => ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x)
      (volume.restrict (symE lo hi)) := hfw.integral_prod_right
  have heq : (fun y => c * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x) =
      fun y => c * ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), f (x, y) * w x :=
    funext fun _ => by rw [intervalIntegral.integral_of_le h2πN]
  rw [heq]
  exact hfub.const_mul c

private lemma integrable_sum_and_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
    (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    obtain ⟨h2, heq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    refine ⟨(h1.add h2).congr (Eventually.of_forall fun _ => by simp only [Finset.sum_cons, Pi.add_apply]), ?_⟩
    simp_rw [Finset.sum_cons]; rw [integral_add h1 h2, heq]

private lemma intervalIntegrable_sum_and_eq {ι : Type*} (s : Finset ι) {a b : ℝ}
    {G : ι → ℝ → ℝ} (hG : ∀ i ∈ s, IntervalIntegrable (G i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, G i x) volume a b ∧
    (∫ x in a..b, ∑ i ∈ s, G i x) = ∑ i ∈ s, ∫ x in a..b, G i x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons c s hc ih =>
    have h1 := hG c (Finset.mem_cons_self c s)
    obtain ⟨h2, heq⟩ := ih fun i hi => hG i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x => ∑ i ∈ Finset.cons c s hc, G i x) = fun x => G c x + ∑ i ∈ s, G i x :=
      funext fun _ => Finset.sum_cons hc
    rw [hfun]
    refine ⟨h1.add h2, ?_⟩
    rw [intervalIntegral.integral_add h1 h2, heq, Finset.sum_cons]

private lemma continuousOn_sum' {α ι : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun _ => Finset.sum_cons ha
    rw [hfun]; exact h1.add h2

lemma integrableOn_cylMode0 {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) :
    IntegrableOn (cylMode0 N f) (symE lo hi) volume := by
  have h := integrableOn_cylMode_aux (N := N) (w := fun _ => (1 : ℝ)) hlo hf continuous_const (2 * π * (N : ℝ))⁻¹
  exact h.congr (Eventually.of_forall fun _ => by simp [cylMode0])

lemma integrableOn_cylModeC {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) (n : ℕ) :
    IntegrableOn (cylModeC N f n) (symE lo hi) volume :=
  integrableOn_cylMode_aux (N := N) hlo hf (by fun_prop) (π * (N : ℝ))⁻¹

lemma integrableOn_cylModeS {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) (n : ℕ) :
    IntegrableOn (cylModeS N f n) (symE lo hi) volume :=
  integrableOn_cylMode_aux (N := N) hlo hf (by fun_prop) (π * (N : ℝ))⁻¹

/-- Helper: Fubini identity for `∫ f(x, y) * (h(y) * w(x)) d(cylMeas)` with NO `ContinuousOn f`. -/
private lemma integral_cyl_mul_sep {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) {w h : ℝ → ℝ}
    (hw : Continuous w) (hh : Continuous h) :
    (∫ q, f q * (h q.2 * w q.1) ∂(cylMeas (N : ℝ) lo hi)) =
      ∫ y in symE lo hi, (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), f (x, y) * w x) * h y := by
  have h2πN : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hcont : Continuous (fun q : ℝ × ℝ => h q.2 * w q.1) :=
    (hh.comp continuous_snd).mul (hw.comp continuous_fst)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hcont.continuousOn
  have hint : Integrable (fun q : ℝ × ℝ => f q * (h q.2 * w q.1)) (cylMeas (N : ℝ) lo hi) := by
    refine (hf.norm.const_mul (max M 0)).mono'
      (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
    have hbd : |h q.2 * w q.1| ≤ max M 0 := by
      have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  rw [cylMeas, integral_prod_symm _ hint]
  refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
  have hrew : (fun x => f (x, y) * (h y * w x)) = fun x => (f (x, y) * w x) * h y :=
    funext fun _ => by ring
  rw [hrew, integral_mul_const, ← intervalIntegral.integral_of_le h2πN]

private lemma integrable_cyl_mul_cont {N : ℕ} {lo hi : ℝ} (hlo : 0 < lo) {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas (N : ℝ) lo hi)) (hg : Continuous g) :
    Integrable (fun q => f q * g q) (cylMeas (N : ℝ) lo hi) := by
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hg.continuousOn
  refine (hf.norm.const_mul (max M 0)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  rw [hmeas_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max M 0)]
  have hbd : |g q| ≤ max M 0 := by
    have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
    rwa [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)

/-- General `(i, j)` Bessel/Parseval duality bound on the cylinder for ANY `Integrable` `f`
(no `ContinuousOn` hypothesis). -/
theorem mode_duality_bound_ij_int {N M i j : ℕ} (hN : 1 ≤ N)
    {lo hi A : ℝ} (hlo : 0 < lo) (_hlt : lo < hi) (hA : 0 ≤ A)
    {f : ℝ × ℝ → ℝ} (hf_int : Integrable f (cylMeas (N : ℝ) lo hi))
    (hf_weak : weakL2Raw (N : ℝ) lo hi i j f ≤ ENNReal.ofReal A)
    (φ₀ : ℝ → ℝ) (φ ψ : ℕ → ℝ → ℝ)
    (hφ₀ : IsTest1D lo hi φ₀)
    (hφ : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (φ n))
    (hψ : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (ψ n)) :
    |(if i = 0 then (2 * π * N) * ∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ₀ y else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (φ n) y) +
         (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (ψ n) y))| ≤
      A * √((if i = 0 then (2 * π * N) * ∫ y in symE lo hi, φ₀ y ^ 2 else 0) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M,
          ((∫ y in symE lo hi, φ n y ^ 2) + (∫ y in symE lo hi, ψ n y ^ 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have : IsFiniteMeasure (cylMeas (N : ℝ) lo hi) := isFiniteMeasure_cylMeas hlo
  let α : ℕ → ℝ → ℝ := fun n y => (rotPairInv i (φ n y, ψ n y)).1
  let β : ℕ → ℝ → ℝ := fun n y => (rotPairInv i (φ n y, ψ n y)).2
  have hαβ_test : ∀ n ∈ Finset.Icc 1 M, IsTest1D lo hi (α n) ∧ IsTest1D lo hi (β n) := by
    intro n hn
    have hrec : ∀ k : ℕ, IsTest1D lo hi (fun y => (rotPairInv k (φ n y, ψ n y)).1) ∧
        IsTest1D lo hi (fun y => (rotPairInv k (φ n y, ψ n y)).2) := by
      intro k; induction k with
      | zero => exact ⟨hφ n hn, hψ n hn⟩
      | succ k ih =>
        obtain ⟨⟨hcd1, δ1, hδ1, hs1⟩, ⟨hcd2, δ2, hδ2, hs2⟩⟩ := ih
        exact ⟨⟨hcd2.neg, δ2, hδ2, fun y hy => by simp [rotPairInv, hs2 y hy]⟩,
               ⟨hcd1, δ1, hδ1, fun y hy => by simp [rotPairInv, hs1 y hy]⟩⟩
    exact hrec i
  have hδ_ex : ∃ δ > 0, (∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → φ₀ y = 0) ∧
      ∀ n ∈ Finset.Icc 1 M, ∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → α n y = 0 ∧ β n y = 0 := by
    obtain ⟨δ₀, hδ₀, hs₀⟩ := hφ₀.2
    have hmin_set : ∀ (s : Finset ℕ), (∀ n ∈ s, IsTest1D lo hi (α n) ∧ IsTest1D lo hi (β n)) →
        ∃ δ > 0, ∀ n ∈ s, ∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → α n y = 0 ∧ β n y = 0 := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | cons a s ha ih =>
        intro hs
        obtain ⟨δs, hδs, hss⟩ := ih fun n hn => hs n (Finset.mem_cons_of_mem hn)
        obtain ⟨⟨_, δ1, hδ1, hs1⟩, ⟨_, δ2, hδ2, hs2⟩⟩ := hs a (Finset.mem_cons_self a s)
        refine ⟨min δs (min δ1 δ2), lt_min hδs (lt_min hδ1 hδ2), fun n hn y hy => ?_⟩
        rcases Finset.mem_cons.1 hn with rfl | hns
        · exact ⟨hs1 y (hy.elim (fun h => Or.inl (by linarith [min_le_right δs (min δ1 δ2), min_le_left δ1 δ2]))
              (fun h => Or.inr (by linarith [min_le_right δs (min δ1 δ2), min_le_left δ1 δ2]))),
            hs2 y (hy.elim (fun h => Or.inl (by linarith [min_le_right δs (min δ1 δ2), min_le_right δ1 δ2]))
              (fun h => Or.inr (by linarith [min_le_right δs (min δ1 δ2), min_le_right δ1 δ2])))⟩
        · exact hss n hns y (hy.elim (fun h => Or.inl (by linarith [min_le_left δs (min δ1 δ2)]))
            (fun h => Or.inr (by linarith [min_le_left δs (min δ1 δ2)])))
    obtain ⟨δ₁, hδ₁, hs₁⟩ := hmin_set (Finset.Icc 1 M) hαβ_test
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy => hs₀ y (hy.elim (fun h => Or.inl (by linarith [min_le_left δ₀ δ₁]))
        (fun h => Or.inr (by linarith [min_le_left δ₀ δ₁]))),
      fun n hn y hy => hs₁ n hn y (hy.elim (fun h => Or.inl (by linarith [min_le_right δ₀ δ₁]))
        (fun h => Or.inr (by linarith [min_le_right δ₀ δ₁])))⟩
  obtain ⟨δ, hδ, hδ_0, hδ_n⟩ := hδ_ex
  let term0 : ℝ × ℝ → ℝ := fun q => if i = 0 then φ₀ q.2 else 0
  let termN : ℕ → ℝ × ℝ → ℝ := fun n q =>
    α n q.2 * cos ((n : ℝ) * q.1 / N) + β n q.2 * sin ((n : ℝ) * q.1 / N)
  let Ψ : ℝ × ℝ → ℝ := fun q => term0 q + ∑ n ∈ Finset.Icc 1 M, termN n q
  have hterm0_cd : ContDiff ℝ ∞ term0 := by
    by_cases hi0 : i = 0
    · have : term0 = fun q => φ₀ q.2 := funext fun _ => by simp [term0, hi0]
      rw [this]; exact hφ₀.1.comp contDiff_snd
    · have : term0 = fun _ => 0 := funext fun _ => by simp [term0, hi0]
      rw [this]; exact contDiff_const
  have htermN_cd : ∀ n ∈ Finset.Icc 1 M, ContDiff ℝ ∞ (termN n) := fun n hn => by
    have harg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) :=
      (contDiff_const.mul contDiff_fst).div_const _
    exact (((hαβ_test n hn).1.1.comp contDiff_snd).mul (Real.contDiff_cos.comp harg)).add
      (((hαβ_test n hn).2.1.comp contDiff_snd).mul (Real.contDiff_sin.comp harg))
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    hterm0_cd.add (ContDiff.sum fun n hn => htermN_cd n hn)
  have hΨ_per : PerXRaw (N : ℝ) Ψ := fun q => by
    dsimp only [Ψ, term0, termN]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun n _ => ?_)
    have harg : (n : ℝ) * (q.1 + 2 * π * (N : ℝ)) / (N : ℝ) =
        (n : ℝ) * q.1 / (N : ℝ) + (n : ℕ) * (2 * π) := by field_simp
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hΨ_test : IsCylTest (N : ℝ) lo hi Ψ := ⟨hΨ_cd, hΨ_per, δ, hδ, fun q hq => by
    dsimp only [Ψ, term0, termN]
    have h0 : (if i = 0 then φ₀ q.2 else 0) = 0 := by split_ifs; exact hδ_0 q.2 hq; rfl
    rw [h0, zero_add]
    exact Finset.sum_eq_zero fun n hn => by
      obtain ⟨ha, hb⟩ := hδ_n n hn q.2 hq; rw [ha, hb]; ring⟩
  have hΨ_sq_int : Integrable (fun q => Ψ q ^ 2) (cylMeas (N : ℝ) lo hi) :=
    (isCylTest_memLp hlo hΨ_test).integrable_sq
  have hrot_iter : ∀ n ∈ Finset.Icc 1 M, ∀ y,
      (iteratedDeriv j (α n) y, iteratedDeriv j (β n) y) =
        rotPairInv i (iteratedDeriv j (φ n) y, iteratedDeriv j (ψ n) y) := fun n hn => by
    have hrec : ∀ k : ℕ, ∀ y,
        (iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).1) y,
         iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).2) y) =
        rotPairInv k (iteratedDeriv j (φ n) y, iteratedDeriv j (ψ n) y) := by
      intro k; induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        have h1 : iteratedDeriv j (fun t => -(rotPairInv k (φ n t, ψ n t)).2) y =
            -(iteratedDeriv j (fun t => (rotPairInv k (φ n t, ψ n t)).2) y) :=
          iteratedDeriv_neg j (fun t => (rotPairInv k (φ n t, ψ n t)).2) y
        simp only [rotPairInv, h1, ← ih y]
    exact hrec i
  have hdxy_Ψ : ∀ q : ℝ × ℝ, dxyRaw i j Ψ q =
      (if i = 0 then iteratedDeriv j φ₀ q.2 else 0) +
      ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
         iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)) := by
    intro q
    rw [dxyRaw_add i j hterm0_cd (ContDiff.sum fun n hn => htermN_cd n hn) q,
      dxyRaw_finset_sum (Finset.Icc 1 M) i j htermN_cd q]
    congr 1
    · by_cases hi0 : i = 0
      · subst hi0
        have heq : term0 = fun p => φ₀ p.2 := funext fun _ => by simp [term0]
        rw [heq, dxyRaw_const_x 0 j hφ₀.1 q]
      · have heq : term0 = fun _ => 0 := funext fun _ => by simp [term0, hi0]
        have h0c : dxyRaw i j (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
          have := dxyRaw_const_x i j (contDiff_const (c := (0 : ℝ))) q
          simpa [hi0] using this
        rw [heq, h0c]; simp [hi0]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have heq_n : termN n = fun p => α n p.2 * cos (((n : ℝ) / N) * p.1) +
          β n p.2 * sin (((n : ℝ) / N) * p.1) := funext fun p => by simp [termN, div_mul_eq_mul_div]
      rw [heq_n, dxyRaw_trig_mode i j ((n : ℝ) / N) (hαβ_test n hn).1.1 (hαβ_test n hn).2.1 q]
      have hrot := hrot_iter n hn q.2
      have htr := trigDerivPair_rotPairInv ((n : ℝ) / N) i (iteratedDeriv j (φ n) q.2) (iteratedDeriv j (ψ n) q.2)
      have h1 : (trigDerivPair ((n : ℝ) / N) i (iteratedDeriv j (α n) q.2, iteratedDeriv j (β n) q.2)).1 =
          ((n : ℝ) / N) ^ i * iteratedDeriv j (φ n) q.2 := by rw [hrot, htr]
      have h2 : (trigDerivPair ((n : ℝ) / N) i (iteratedDeriv j (α n) q.2, iteratedDeriv j (β n) q.2)).2 =
          ((n : ℝ) / N) ^ i * iteratedDeriv j (ψ n) q.2 := by rw [hrot, htr]
      rw [h1, h2]; simp only [div_mul_eq_mul_div]; ring
  -- Compute `∫ Ψ² dμ` identically to `mode_duality_bound_ij`
  have hΨ_L2_eq : (∫ q, Ψ q ^ 2 ∂(cylMeas (N : ℝ) lo hi)) =
      (if i = 0 then (2 * π * N) * ∫ y in symE lo hi, φ₀ y ^ 2 else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M,
        ((∫ y in symE lo hi, φ n y ^ 2) + (∫ y in symE lo hi, ψ n y ^ 2)) := by
    rw [cylMeas, integral_prod_symm _ hΨ_sq_int]
    have hx_eval : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), Ψ (x, y) ^ 2) =
        (if i = 0 then (2 * π * N) * φ₀ y ^ 2 else 0) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M, (φ n y ^ 2 + ψ n y ^ 2) := fun y => by
      rw [← intervalIntegral.integral_of_le h2πN]
      set c₀ := if i = 0 then φ₀ y else 0
      set Sx : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 M,
        (α n y * cos ((n : ℝ) * x / N) + β n y * sin ((n : ℝ) * x / N))
      have hSx_cont : Continuous Sx := by dsimp [Sx]; fun_prop
      have hexp : ∀ x, Ψ (x, y) ^ 2 = c₀ ^ 2 + 2 * c₀ * Sx x + Sx x ^ 2 := fun x => by
        dsimp only [Ψ, term0, termN, c₀, Sx]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      have hSx_zero : ∫ x in (0 : ℝ)..(2 * π * N), Sx x = 0 := by
        dsimp only [Sx]
        rw [(intervalIntegrable_sum_and_eq (Finset.Icc 1 M) fun n _ =>
          (by fun_prop : Continuous fun x => α n y * cos ((n : ℝ) * x / N) +
            β n y * sin ((n : ℝ) * x / N)).intervalIntegrable _ _).2]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hc := PassageAux.integral_cos_int_div N hN (n : ℤ) (by omega)
        have hs := PassageAux.integral_sin_int_div N hN (n : ℤ)
        simp only [Int.cast_natCast] at hc hs
        rw [hc, hs]; ring
      have hSx_sq := PassageAux.integral_sq_trigSum N hN (Finset.Icc 1 M)
        (fun n hn => (Finset.mem_Icc.1 hn).1) (fun n => α n y) (fun n => β n y)
      rw [hSx_zero, mul_zero, add_zero, hSx_sq]
      refine congrArg₂ (· + ·) (by dsimp [c₀]; split_ifs <;> ring) ?_
      congr 1; exact Finset.sum_congr rfl fun n _ => rotPairInv_norm_sq i (φ n y) (ψ n y)
    simp_rw [hx_eval]
    have hint_0 : IntegrableOn (fun y => if i = 0 then (2 * π * N) * φ₀ y ^ 2 else 0) (symE lo hi) volume := by
      split_ifs
      · exact ((hφ₀.1.continuous.pow 2).const_mul _).continuousOn.integrableOn_compact (isCompact_symE hlo)
      · exact integrableOn_zero
    have hint_n : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y => φ n y ^ 2 + ψ n y ^ 2) (symE lo hi) volume :=
      fun n hn => (((hφ n hn).1.continuous.pow 2).add ((hψ n hn).1.continuous.pow 2)).continuousOn.integrableOn_compact
        (isCompact_symE hlo)
    obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_eq (Finset.Icc 1 M) hint_n
    rw [integral_add hint_0 (hsum_int.const_mul _), integral_const_mul, hsum_eq]
    congr 1
    · split_ifs
      · rw [integral_const_mul]
      · simp
    · congr 1
      refine Finset.sum_congr rfl fun n hn =>
        integral_add (((hφ n hn).1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_symE hlo))
          (((hψ n hn).1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_symE hlo))
  -- Compute `∫ f * dxyRaw i j Ψ dμ` by splitting into finite terms BEFORE Fubini!
  have hfdxy_eq : (∫ q, f q * dxyRaw i j Ψ q ∂(cylMeas (N : ℝ) lo hi)) =
      (if i = 0 then (2 * π * N) * ∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j φ₀ y else 0) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
        ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (φ n) y) +
         (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (ψ n) y)) := by
    let T0 : ℝ × ℝ → ℝ := fun q => f q * (if i = 0 then iteratedDeriv j φ₀ q.2 else 0)
    let Tn : ℕ → ℝ × ℝ → ℝ := fun n q =>
      ((n : ℝ) / N) ^ i *
        (f q * (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N)) +
         f q * (iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)))
    have hsplit_fn : (fun q => f q * dxyRaw i j Ψ q) = fun q => T0 q + ∑ n ∈ Finset.Icc 1 M, Tn n q := by
      ext q; rw [hdxy_Ψ q, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => by dsimp only [Tn]; ring
    have hT0_int : Integrable T0 (cylMeas (N : ℝ) lo hi) := by
      by_cases hi0 : i = 0
      · have : T0 = fun q => f q * iteratedDeriv j φ₀ q.2 := funext fun _ => by simp [T0, hi0]
        rw [this]
        exact integrable_cyl_mul_cont hlo hf_int ((contDiff_infty_iteratedDeriv_1d hφ₀.1 j).continuous.comp continuous_snd)
      · have : T0 = fun _ => 0 := funext fun _ => by simp [T0, hi0]
        rw [this]; exact integrable_zero _ _ _
    have hTn_c : ∀ n ∈ Finset.Icc 1 M,
        Integrable (fun q => f q * (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N))) (cylMeas (N : ℝ) lo hi) :=
      fun n hn => integrable_cyl_mul_cont hlo hf_int
        (((contDiff_infty_iteratedDeriv_1d (hφ n hn).1 j).continuous.comp continuous_snd).mul (by fun_prop))
    have hTn_s : ∀ n ∈ Finset.Icc 1 M,
        Integrable (fun q => f q * (iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N))) (cylMeas (N : ℝ) lo hi) :=
      fun n hn => integrable_cyl_mul_cont hlo hf_int
        (((contDiff_infty_iteratedDeriv_1d (hψ n hn).1 j).continuous.comp continuous_snd).mul (by fun_prop))
    have hTn_int : ∀ n ∈ Finset.Icc 1 M, Integrable (Tn n) (cylMeas (N : ℝ) lo hi) :=
      fun n hn => ((hTn_c n hn).add (hTn_s n hn)).const_mul _
    obtain ⟨hTn_sum_int, hTn_sum_eq⟩ := integrable_sum_and_eq (Finset.Icc 1 M) hTn_int
    rw [hsplit_fn, integral_add hT0_int hTn_sum_int, hTn_sum_eq]
    congr 1
    · by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        have hT0_eq : T0 = fun q => f q * (iteratedDeriv j φ₀ q.2 * (1 : ℝ)) :=
          funext fun _ => by simp [T0, hi0]
        rw [hT0_eq, integral_cyl_mul_sep hlo hf_int continuous_const
          (contDiff_infty_iteratedDeriv_1d hφ₀.1 j).continuous]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
        simp only [cylMode0, mul_one]
        have h2ne : (2 * π * (N : ℝ)) ≠ 0 := by positivity
        field_simp
      · simp only [hi0, ↓reduceIte]
        have hT0_eq : T0 = fun _ => 0 := funext fun _ => by simp [T0, hi0]
        rw [hT0_eq, integral_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [Tn]
      rw [integral_const_mul, integral_add (hTn_c n hn) (hTn_s n hn),
        integral_cyl_mul_sep (w := fun x => cos ((n : ℝ) * x / N)) hlo hf_int (by fun_prop)
          (contDiff_infty_iteratedDeriv_1d (hφ n hn).1 j).continuous,
        integral_cyl_mul_sep (w := fun x => sin ((n : ℝ) * x / N)) hlo hf_int (by fun_prop)
          (contDiff_infty_iteratedDeriv_1d (hψ n hn).1 j).continuous]
      have hC_eq : (∫ y in symE lo hi, (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
            iteratedDeriv j (φ n) y) =
          (π * N) * ∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (φ n) y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
        dsimp only [cylModeC]; have hπne : (π * (N : ℝ)) ≠ 0 := hπN.ne'; field_simp
      have hS_eq : (∫ y in symE lo hi, (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (ψ n) y) =
          (π * N) * ∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (ψ n) y := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_symE hlo) fun y _ => ?_
        dsimp only [cylModeS]; have hπne : (π * (N : ℝ)) ≠ 0 := hπN.ne'; field_simp
      rw [hC_eq, hS_eq]; ring
  have hmain := abs_integral_dxyRaw_le_of_weakL2Raw hA hf_weak hΨ_test hΨ_sq_int
  rwa [hfdxy_eq, hΨ_L2_eq] at hmain

/-! ### 3. Full Fourier–`H1D` mode decomposition without `ContinuousOn` -/

private lemma L2_sum_le_of_duality' {lo hi A : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (g : ι → L2E lo hi)
    (hdual : ∀ φ : ι → ℝ → ℝ, (∀ k ∈ s, IsTest1D lo hi (φ k)) →
      |∑ k ∈ s, w k * ∫ y in symE lo hi, (g k : ℝ → ℝ) y * φ k y| ≤
        A * √(∑ k ∈ s, w k * ∫ y in symE lo hi, φ k y ^ 2)) :
    ∑ k ∈ s, w k * ‖g k‖ ^ 2 ≤ A ^ 2 := by
  let μ := volume.restrict (symE lo hi)
  have : IsFiniteMeasure μ := isFiniteMeasure_symE hlo
  set S := ∑ k ∈ s, w k * ‖g k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)
  suffices hsq : S ≤ A * √S by
    by_cases hS0 : S = 0
    · rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hroot : √S ≤ A := by
        have h1 : √S * √S ≤ A * √S := by rwa [Real.mul_self_sqrt hS_nn]
        exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.2 hS_pos)
      calc S = √S ^ 2 := (Real.sq_sqrt hS_nn).symm
        _ ≤ A ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hroot 2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set W := 1 + ∑ k ∈ s, w k * (‖g k‖ + 1)
  have hW_pos : 0 < W := by
    have : 0 ≤ ∑ k ∈ s, w k * (‖g k‖ + 1) :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (by positivity)
    linarith
  set δ := min 1 (min (ε / (2 * W)) ((ε / (2 * (A + 1))) ^ 2 / (2 * W)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have happ : ∀ k : ι, ∃ φ : ℝ → ℝ, IsTest1D lo hi φ ∧
      ∃ hlp : MemLp φ 2 μ, ‖g k - hlp.toLp φ‖ < δ := fun k =>
    exists_isTest1D_L2_approx hlo hlt (g k) hδ_pos
  choose φ hφ_test hφ_lp hφ_dist using happ
  let v : ι → L2E lo hi := fun k => (hφ_lp k).toLp (φ k)
  have hinner_eq : ∀ k : ι, (∫ y in symE lo hi, (g k : ℝ → ℝ) y * φ k y) = ⟪g k, v k⟫ := fun k => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_lp k).coeFn_toLp] with y hy
    rw [hy]; show (g k : ℝ → ℝ) y * φ k y = φ k y * (g k : ℝ → ℝ) y; ring
  have hnorm_sq_eq : ∀ k : ι, (∫ y in symE lo hi, φ k y ^ 2) = ‖v k‖ ^ 2 := fun k => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_lp k).coeFn_toLp] with y hy
    rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hd := hdual φ (fun k _ => hφ_test k)
  simp_rw [hinner_eq, hnorm_sq_eq] at hd
  have hlow : S - ∑ k ∈ s, w k * ⟪g k, v k⟫ ≤ W * δ := by
    have h1 : S - ∑ k ∈ s, w k * ⟪g k, v k⟫ = ∑ k ∈ s, (w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫) := by
      rw [Finset.sum_sub_distrib]
    rw [h1]
    calc ∑ k ∈ s, (w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫)
        ≤ ∑ k ∈ s, w k * ‖g k‖ * δ := Finset.sum_le_sum fun k hk => by
          have hsub : ‖g k‖ ^ 2 - ⟪g k, v k⟫ = ⟪g k, g k - v k⟫ := by
            rw [inner_sub_right, real_inner_self_eq_norm_sq]
          have hle : ‖g k‖ ^ 2 - ⟪g k, v k⟫ ≤ ‖g k‖ * δ :=
            ((by rw [hsub]; exact le_abs_self _ : ‖g k‖ ^ 2 - ⟪g k, v k⟫ ≤ |⟪g k, g k - v k⟫|)).trans
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hφ_dist k).le (norm_nonneg _)))
          calc w k * ‖g k‖ ^ 2 - w k * ⟪g k, v k⟫ = w k * (‖g k‖ ^ 2 - ⟪g k, v k⟫) := by ring
            _ ≤ w k * (‖g k‖ * δ) := mul_le_mul_of_nonneg_left hle (hw k hk)
            _ = w k * ‖g k‖ * δ := by ring
      _ = (∑ k ∈ s, w k * ‖g k‖) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ W * δ := mul_le_mul_of_nonneg_right (by
          have hle : ∑ k ∈ s, w k * ‖g k‖ ≤ ∑ k ∈ s, w k * (‖g k‖ + 1) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (by linarith) (hw k hk)
          linarith) hδ_pos.le
  have hup : ∑ k ∈ s, w k * ‖v k‖ ^ 2 ≤ S + 2 * W * δ := by
    have hexp : ∑ k ∈ s, w k * (‖g k‖ ^ 2 + (2 * ‖g k‖ + 1) * δ) =
        S + (∑ k ∈ s, w k * (2 * ‖g k‖ + 1)) * δ := by
      rw [Finset.sum_mul, show S = ∑ k ∈ s, w k * ‖g k‖ ^ 2 from rfl, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    calc ∑ k ∈ s, w k * ‖v k‖ ^ 2
        ≤ ∑ k ∈ s, w k * (‖g k‖ ^ 2 + (2 * ‖g k‖ + 1) * δ) := Finset.sum_le_sum fun k hk => by
          have hv_le : ‖v k‖ ≤ ‖g k‖ + δ := by
            have htri := norm_sub_le (g k) (g k - v k); rw [sub_sub_cancel] at htri; linarith [hφ_dist k]
          have hsq : ‖v k‖ ^ 2 ≤ (‖g k‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
          exact mul_le_mul_of_nonneg_left (by nlinarith [hδ_le1, hδ_pos]) (hw k hk)
      _ = S + (∑ k ∈ s, w k * (2 * ‖g k‖ + 1)) * δ := hexp
      _ ≤ S + 2 * W * δ := by
          gcongr
          have hle : ∑ k ∈ s, w k * (2 * ‖g k‖ + 1) ≤ ∑ k ∈ s, 2 * (w k * (‖g k‖ + 1)) :=
            Finset.sum_le_sum fun k hk => by nlinarith [hw k hk]
          rw [← Finset.mul_sum] at hle; linarith
  have hsqrt_le : √(∑ k ∈ s, w k * ‖v k‖ ^ 2) ≤ √S + √(2 * W * δ) :=
    (Real.sqrt_le_sqrt hup).trans (Real.sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [Real.sq_sqrt hS_nn, Real.sq_sqrt (show 0 ≤ 2 * W * δ by positivity),
        Real.sqrt_nonneg S, Real.sqrt_nonneg (2 * W * δ)]⟩)
  have hS_bound : S ≤ A * √S + (W * δ + A * √(2 * W * δ)) := by
    have h1 := (le_abs_self _).trans hd
    have h2 := mul_le_mul_of_nonneg_left hsqrt_le hA
    linarith
  have hW_δ : W * δ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hW_pos.le).trans
      (by field_simp; rfl)
  have hA_δ : A * √(2 * W * δ) ≤ ε / 2 := by
    have h2 : 2 * W * δ ≤ (ε / (2 * (A + 1))) ^ 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans
        (by field_simp; rfl)
    have hrt : √(2 * W * δ) ≤ ε / (2 * (A + 1)) :=
      (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by positivity)])
    calc A * √(2 * W * δ) ≤ A * (ε / (2 * (A + 1))) := mul_le_mul_of_nonneg_left hrt hA
      _ ≤ (A + 1) * (ε / (2 * (A + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- Full horizontal Fourier–`H1D` mode decomposition for ANY `f` with `HmLeRaw (N : ℝ) lo hi m f A`
(no `ContinuousOn` hypothesis!). -/
theorem exists_H1D_modes_of_hmLe_ae {N m : ℕ} (hN : 1 ≤ N)
    {lo hi A : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hA : 0 ≤ A)
    {f : ℝ × ℝ → ℝ} (hf_hm : HmLeRaw (N : ℝ) lo hi m f A) :
    ∃ (u₀ : H1D lo hi m) (u v : ℕ → H1D lo hi m),
      ((H1D.derivL2CLM hlo hlt m 0 u₀ : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
        cylMode0 N f ∧
      (∀ n : ℕ, 1 ≤ n →
        ((H1D.derivL2CLM hlo hlt m 0 (u n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          cylModeC N f n ∧
        ((H1D.derivL2CLM hlo hlt m 0 (v n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
          cylModeS N f n) ∧
      (∀ j ≤ m,
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) ∧
        (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2 +
          (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) ≤ A ^ 2) ∧
      (∀ i j : ℕ, 1 ≤ i → i + j ≤ m →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2)) ∧
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2)) ≤ A ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  have hiter0_fun : ∀ k : ℕ, iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact deriv_const' 0
  have hzero_test : IsTest1D lo hi (fun _ => 0) := ⟨contDiff_const, 1, zero_lt_one, fun _ _ => rfl⟩
  -- Step 1: Extract `u₀`
  obtain ⟨u₀, hu0_ae, _⟩ := H1D_exists_of_weak_bounds_int hlo hlt m (integrableOn_cylMode0 hlo hf_hm.1)
    (A := fun _ => A / √(2 * π * N)) (fun _ => by positivity) (fun r φ₀ hφ₀ => by
      have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
      have hd := mode_duality_bound_ij_int (M := 0) (i := 0) (j := r.1) hN hlo hlt hA hf_hm.1 hw
        φ₀ (fun _ _ => 0) (fun _ _ => 0) hφ₀ (fun _ hn => by simp at hn) (fun _ hn => by simp at hn)
      simp only [↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, mul_zero,
        add_zero] at hd
      rw [abs_mul, abs_of_pos h2πN, Real.sqrt_mul h2πN.le] at hd
      have hpos : 0 < √(2 * π * N) := Real.sqrt_pos.2 h2πN
      have hsq : 2 * π * (N : ℝ) = √(2 * π * N) * √(2 * π * N) := (Real.mul_self_sqrt h2πN.le).symm
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      refine le_of_mul_le_mul_left ?_ hpos
      have hlhs : √(2 * π * N) * (|∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| * √(2 * π * N)) =
          (2 * π * N) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by
        calc √(2 * π * N) * (|∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| * √(2 * π * N))
            = (√(2 * π * N) * √(2 * π * N)) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by ring
          _ = (2 * π * N) * |∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv r.1 φ₀ y| := by rw [← hsq]
      rw [hlhs]; linarith)
  -- Step 2: Extract `u n, v n` for `n ≥ 1`
  have huv_ex : ∀ n : ℕ, 1 ≤ n → ∃ un vn : H1D lo hi m,
      ((H1D.derivL2CLM hlo hlt m 0 un : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] cylModeC N f n ∧
      ((H1D.derivL2CLM hlo hlt m 0 vn : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] cylModeS N f n := by
    intro n hn
    obtain ⟨un, hun_ae, _⟩ := H1D_exists_of_weak_bounds_int hlo hlt m (integrableOn_cylModeC hlo hf_hm.1 n)
      (A := fun _ => A / √(π * N)) (fun _ => by positivity) (fun r φn hφn => by
        have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
        have hd := mode_duality_bound_ij_int (M := n) (i := 0) (j := r.1) hN hlo hlt hA hf_hm.1 hw
          (fun _ => 0) (fun k => if k = n then φn else fun _ => 0) (fun _ _ => 0)
          hzero_test (fun k _ => by split_ifs; exact hφn; exact hzero_test) (fun _ _ => hzero_test)
        have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
        have hsum1 : (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / N) ^ 0 *
            ((∫ y in symE lo hi, cylModeC N f k y * iteratedDeriv r.1 (if k = n then φn else fun _ => 0) y) +
             (∫ y in symE lo hi, cylModeS N f k y * iteratedDeriv r.1 (fun _ => 0) y))) =
            ∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; simp [hkn]
          · intro hnot; exact (hnot hmem).elim
        have hsum2 : (∑ k ∈ Finset.Icc 1 n,
            ((∫ y in symE lo hi, (if k = n then φn else fun _ => 0) y ^ 2) +
             (∫ y in symE lo hi, (0 : ℝ) ^ 2))) = ∫ y in symE lo hi, φn y ^ 2 := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; simp [hkn]
          · intro hnot; exact (hnot hmem).elim
        rw [hsum1, hsum2] at hd
        simp only [↓reduceIte, hiter0_fun r.1, Pi.zero_apply, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
          integral_zero, zero_add] at hd
        rw [abs_mul, abs_of_pos hπN, Real.sqrt_mul hπN.le] at hd
        have hpos : 0 < √(π * N) := Real.sqrt_pos.2 hπN
        have hsq : π * (N : ℝ) = √(π * N) * √(π * N) := (Real.mul_self_sqrt hπN.le).symm
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        refine le_of_mul_le_mul_left ?_ hpos
        have hlhs : √(π * N) * (|∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| * √(π * N)) =
            (π * N) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by
          calc √(π * N) * (|∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| * √(π * N))
              = (√(π * N) * √(π * N)) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by ring
            _ = (π * N) * |∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv r.1 φn y| := by rw [← hsq]
        rw [hlhs]; linarith)
    obtain ⟨vn, hvn_ae, _⟩ := H1D_exists_of_weak_bounds_int hlo hlt m (integrableOn_cylModeS hlo hf_hm.1 n)
      (A := fun _ => A / √(π * N)) (fun _ => by positivity) (fun r ψn hψn => by
        have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := r.1) (by omega) (by omega)
        have hd := mode_duality_bound_ij_int (M := n) (i := 0) (j := r.1) hN hlo hlt hA hf_hm.1 hw
          (fun _ => 0) (fun _ _ => 0) (fun k => if k = n then ψn else fun _ => 0)
          hzero_test (fun _ _ => hzero_test) (fun k _ => by split_ifs; exact hψn; exact hzero_test)
        have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hn, le_rfl⟩
        have hsum1 : (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) / N) ^ 0 *
            ((∫ y in symE lo hi, cylModeC N f k y * iteratedDeriv r.1 (fun _ => 0) y) +
             (∫ y in symE lo hi, cylModeS N f k y * iteratedDeriv r.1 (if k = n then ψn else fun _ => 0) y))) =
            ∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; simp [hkn]
          · intro hnot; exact (hnot hmem).elim
        have hsum2 : (∑ k ∈ Finset.Icc 1 n,
            ((∫ y in symE lo hi, (0 : ℝ) ^ 2) +
             (∫ y in symE lo hi, (if k = n then ψn else fun _ => 0) y ^ 2))) = ∫ y in symE lo hi, ψn y ^ 2 := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; simp [hkn]
          · intro hnot; exact (hnot hmem).elim
        rw [hsum1, hsum2] at hd
        simp only [↓reduceIte, hiter0_fun r.1, Pi.zero_apply, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
          integral_zero, zero_add] at hd
        rw [abs_mul, abs_of_pos hπN, Real.sqrt_mul hπN.le] at hd
        have hpos : 0 < √(π * N) := Real.sqrt_pos.2 hπN
        have hsq : π * (N : ℝ) = √(π * N) * √(π * N) := (Real.mul_self_sqrt hπN.le).symm
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        refine le_of_mul_le_mul_left ?_ hpos
        have hlhs : √(π * N) * (|∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| * √(π * N)) =
            (π * N) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by
          calc √(π * N) * (|∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| * √(π * N))
              = (√(π * N) * √(π * N)) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by ring
            _ = (π * N) * |∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv r.1 ψn y| := by rw [← hsq]
        rw [hlhs]; linarith)
    exact ⟨un, vn, hun_ae, hvn_ae⟩
  let u : ℕ → H1D lo hi m := fun n => if h : 1 ≤ n then (huv_ex n h).choose else 0
  let v : ℕ → H1D lo hi m := fun n => if h : 1 ≤ n then (huv_ex n h).choose_spec.choose else 0
  have hu_ae : ∀ n, 1 ≤ n → ((H1D.derivL2CLM hlo hlt m 0 (u n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      cylModeC N f n := fun n hn => by
    simp only [u, hn, ↓reduceDIte]; exact (huv_ex n hn).choose_spec.choose_spec.1
  have hv_ae : ∀ n, 1 ≤ n → ((H1D.derivL2CLM hlo hlt m 0 (v n) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
      cylModeS N f n := fun n hn => by
    simp only [v, hn, ↓reduceDIte]; exact (huv_ex n hn).choose_spec.choose_spec.2
  have hibp_mode : ∀ (w_mode : ℝ → ℝ) (uw : H1D lo hi m),
      ((H1D.derivL2CLM hlo hlt m 0 uw : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)] w_mode →
      ∀ j ≤ m, ∀ φ, IsTest1D lo hi φ →
        (∫ y in symE lo hi, w_mode y * iteratedDeriv j φ y) =
          (-1 : ℝ) ^ j * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j uw : L2E lo hi) : ℝ → ℝ) y * φ y := by
    intro w_mode uw hae j hj φ hφ
    have h1 := H1D.ibp hlo hlt m uw j hj hφ
    have heq : (∫ y in symE lo hi, w_mode y * iteratedDeriv j φ y) =
        ∫ y in symE lo hi, H1D.derivRep lo hi m uw 0 y * iteratedDeriv j φ y := by
      refine integral_congr_ae ?_
      filter_upwards [hae, H1D.derivL2CLM_coeFn hlo hlt m 0 (Nat.zero_le _) uw] with y h1 h2
      rw [← h1, h2]
    rw [heq, h1]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m j hj uw] with y hy; rw [hy]
  refine ⟨u₀, u, v, hu0_ae, fun n hn => ⟨hu_ae n hn, hv_ae n hn⟩, ?_, ?_⟩
  · -- Case `i = 0`
    intro j hj
    have hfin : ∀ M : ℕ, (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2 +
        (π * N) * ∑ n ∈ Finset.Icc 1 M,
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) ≤ A ^ 2 := by
      intro M
      let s : Finset (ℕ × Bool) := insert (0, false) ((Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool))
      have h0_not : (0, false) ∉ (Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool) := by simp
      let w : ℕ × Bool → ℝ := fun p => if p.1 = 0 then 2 * π * N else π * N
      let g : ℕ × Bool → L2E lo hi := fun p =>
        if p.1 = 0 then H1D.derivL2CLM hlo hlt m j u₀
        else if p.2 = false then H1D.derivL2CLM hlo hlt m j (u p.1)
        else H1D.derivL2CLM hlo hlt m j (v p.1)
      have hsum_eval : (∑ p ∈ s, w p * ‖g p‖ ^ 2) =
          (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2 +
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by simp [w, g]) (Finset.sum_congr rfl fun n hn => ?_)
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        simp [w, g, hn0]; ring
      rw [← hsum_eval]
      refine L2_sum_le_of_duality' hlo hlt hA s w (fun p _ => by dsimp [w]; split_ifs <;> positivity) g ?_
      intro Φ hΦ
      have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm (i := 0) (j := j) (by omega) hj
      have hd := mode_duality_bound_ij_int (M := M) hN hlo hlt hA hf_hm.1 hw
        (Φ (0, false)) (fun n => Φ (n, false)) (fun n => Φ (n, true))
        (hΦ (0, false) (Finset.mem_insert_self _ _))
        (fun n hn => hΦ (n, false) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))
        (fun n hn => hΦ (n, true) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))
      simp only [pow_zero, one_mul] at hd
      have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have hlhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, (g p : ℝ → ℝ) y * Φ p y) =
          (-1 : ℝ) ^ j * ((2 * π * N) * (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j (Φ (0, false)) y) +
            (π * N) * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
               (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product,
          hibp_mode _ u₀ hu0_ae j hj _ (hΦ (0, false) (Finset.mem_insert_self _ _))]
        have hrest : (∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
               (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) =
            (-1 : ℝ) ^ j * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
               (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
          rw [hibp_mode _ (u n) (hu_ae n hn1) j hj _ (hΦ (n, false) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩))),
            hibp_mode _ (v n) (hv_ae n hn1) j hj _ (hΦ (n, true) (Finset.mem_insert_of_mem (Finset.mem_product.2 ⟨hn, by simp⟩)))]
          ring
        rw [hrest]
        have hsum_L : (∑ x ∈ Finset.Icc 1 M, ∑ y ∈ ({false, true} : Finset Bool),
              w (x, y) * ∫ y_1 in symE lo hi, (g (x, y) : ℝ → ℝ) y_1 * Φ (x, y) y_1) =
            (π * N) * ∑ n ∈ Finset.Icc 1 M,
              ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
               (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
          simp [w, g, hn0]; ring
        rw [hsum_L]; simp only [w, g, ↓reduceIte]
        linear_combination -(((2 * π * N) * ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y * Φ (0, false) y) +
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
             (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y))) * hsign
      have hrhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, Φ p y ^ 2) =
          (2 * π * N) * (∫ y in symE lo hi, Φ (0, false) y ^ 2) +
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, Φ (n, false) y ^ 2) + (∫ y in symE lo hi, Φ (n, true) y ^ 2)) := by
        rw [Finset.sum_insert h0_not, Finset.sum_product, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by simp [w]) (Finset.sum_congr rfl fun n hn => ?_)
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        simp [w, hn0]; ring
      rw [hlhs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hrhs]
      simpa only [↓reduceIte] using hd
    let term : ℕ → ℝ := fun n => if n = 0 then 0 else
      ‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2
    have hterm_nn : ∀ n, 0 ≤ term n := fun n => by dsimp [term]; split_ifs <;> positivity
    have hrange_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, term n ≤
        (A ^ 2 - (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2) / (π * N) := fun K => by
      have h1 := hfin K
      have hsub : ∑ n ∈ Finset.range K, term n ≤ ∑ n ∈ Finset.Icc 1 K,
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) := by
        cases K with
        | zero => simp
        | succ K =>
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]; simp only [term, ↓reduceIte, zero_add]
          have hsub_set : Finset.Ico 1 (K + 1) ⊆ Finset.Icc 1 (K + 1) := fun n hn =>
            Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hn).1, (Finset.mem_Ico.1 hn).2.le⟩
          have hcongr : ∑ n ∈ Finset.Ico 1 (K + 1), term n = ∑ n ∈ Finset.Ico 1 (K + 1),
              (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) :=
            Finset.sum_congr rfl fun n hn => by have := (Finset.mem_Ico.1 hn).1; simp [term, show n ≠ 0 by omega]
          rw [hcongr]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ => by positivity
      rw [le_div_iff₀ hπN]; nlinarith [hπN, hsub, h1]
    have hsum := summable_of_sum_range_le hterm_nn hrange_le
    refine ⟨hsum, ?_⟩
    have hts := hsum.tsum_le_of_sum_range_le hrange_le
    rw [le_div_iff₀ hπN] at hts; linarith
  · -- Case `i ≥ 1`
    intro i j hi1 hij
    have hi0 : i ≠ 0 := by omega
    have hj : j ≤ m := by omega
    have hfin : ∀ M : ℕ, (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) ≤ A ^ 2 := by
      intro M
      let s : Finset (ℕ × Bool) := (Finset.Icc 1 M) ×ˢ ({false, true} : Finset Bool)
      let w : ℕ × Bool → ℝ := fun _ => π * N
      let g : ℕ × Bool → L2E lo hi := fun p =>
        (((p.1 : ℝ) / N) ^ i) •
          (if p.2 = false then H1D.derivL2CLM hlo hlt m j (u p.1)
           else H1D.derivL2CLM hlo hlt m j (v p.1))
      have hsum_eval : (∑ p ∈ s, w p * ‖g p‖ ^ 2) =
          (π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) := by
        rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        simp only [w, g, Finset.sum_pair (by decide : false ≠ true), ↓reduceIte,
          Bool.true_eq_false, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) / N) ^ i),
          mul_pow, ← pow_mul, mul_comm i 2]
        ring
      rw [← hsum_eval]
      refine L2_sum_le_of_duality' hlo hlt hA s w (fun _ _ => hπN.le) g ?_
      intro Φ hΦ
      have hw := weakL2Raw_le_of_HmLeJRaw hA hf_hm hij hj
      have hd := mode_duality_bound_ij_int (M := M) hN hlo hlt hA hf_hm.1 hw
        (fun _ => 0) (fun n => Φ (n, false)) (fun n => Φ (n, true))
        hzero_test
        (fun n hn => hΦ (n, false) (Finset.mem_product.2 ⟨hn, by simp⟩))
        (fun n hn => hΦ (n, true) (Finset.mem_product.2 ⟨hn, by simp⟩))
      simp only [hi0, ↓reduceIte, zero_add] at hd
      have hsmul_int : ∀ (c : ℝ) (h : L2E lo hi) (φ : ℝ → ℝ),
          (∫ y in symE lo hi, ((c • h : L2E lo hi) : ℝ → ℝ) y * φ y) =
            c * ∫ y in symE lo hi, (h : ℝ → ℝ) y * φ y := fun c h φ => by
        rw [← integral_const_mul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring
      have hlhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, (g p : ℝ → ℝ) y * Φ p y) =
          (-1 : ℝ) ^ j * ((π * N) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) / N) ^ i *
            ((∫ y in symE lo hi, cylModeC N f n y * iteratedDeriv j (Φ (n, false)) y) +
             (∫ y in symE lo hi, cylModeS N f n y * iteratedDeriv j (Φ (n, true)) y))) := by
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        simp only [w, g, Finset.sum_pair (by decide : false ≠ true), ↓reduceIte, Bool.true_eq_false]
        rw [hsmul_int, hsmul_int,
          hibp_mode _ (u n) (hu_ae n hn1) j hj _ (hΦ (n, false) (Finset.mem_product.2 ⟨hn, by simp⟩)),
          hibp_mode _ (v n) (hv_ae n hn1) j hj _ (hΦ (n, true) (Finset.mem_product.2 ⟨hn, by simp⟩))]
        linear_combination -((π * N) * ((n : ℝ) / N) ^ i *
          ((∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, false) y) +
           (∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y * Φ (n, true) y)) * hsign)
      have hrhs : (∑ p ∈ s, w p * ∫ y in symE lo hi, Φ p y ^ 2) =
          (π * N) * ∑ n ∈ Finset.Icc 1 M,
            ((∫ y in symE lo hi, Φ (n, false) y ^ 2) + (∫ y in symE lo hi, Φ (n, true) y ^ 2)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by simp only [w, Finset.sum_pair (by decide : false ≠ true)]; ring
      rw [hlhs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hrhs]; exact hd
    let term : ℕ → ℝ := fun n => if n = 0 then 0 else ((n : ℝ) / N) ^ (2 * i) *
      (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2)
    have hterm_nn : ∀ n, 0 ≤ term n := fun n => by dsimp [term]; split_ifs <;> positivity
    have hrange_le : ∀ K : ℕ, ∑ n ∈ Finset.range K, term n ≤ A ^ 2 / (π * N) := fun K => by
      have h1 := hfin K
      have hsub : ∑ n ∈ Finset.range K, term n ≤ ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) := by
        cases K with
        | zero => simp
        | succ K =>
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K)]; simp only [term, ↓reduceIte, zero_add]
          have hsub_set : Finset.Ico 1 (K + 1) ⊆ Finset.Icc 1 (K + 1) := fun n hn =>
            Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 hn).1, (Finset.mem_Ico.1 hn).2.le⟩
          have hcongr : ∑ n ∈ Finset.Ico 1 (K + 1), term n = ∑ n ∈ Finset.Ico 1 (K + 1), ((n : ℝ) / N) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) :=
            Finset.sum_congr rfl fun n hn => by have := (Finset.mem_Ico.1 hn).1; simp [term, show n ≠ 0 by omega]
          rw [hcongr]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ => by positivity
      rw [le_div_iff₀ hπN]; nlinarith [hπN, hsub, h1]
    have hsum := summable_of_sum_range_le hterm_nn hrange_le
    refine ⟨hsum, ?_⟩
    have hts := hsum.tsum_le_of_sum_range_le hrange_le
    rw [le_div_iff₀ hπN] at hts; linarith

/-! ### 4. Uniqueness from horizontal Fourier modes via 1D Fejér kernel -/

/-- If `h ∈ L¹(cylMeas N lo hi)` has all horizontal Fourier modes `0` a.e. in `y ∈ symE lo hi`,
then `h =ᵐ[cylMeas N lo hi] 0`. -/
theorem ae_eq_zero_of_cylModes_ae_zero {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} (hlo : 0 < lo) (_hlt : lo < hi)
    {h : ℝ × ℝ → ℝ} (hh_int : Integrable h (cylMeas (N : ℝ) lo hi))
    (h0 : cylMode0 N h =ᵐ[volume.restrict (symE lo hi)] 0)
    (hCS : ∀ n : ℕ, 1 ≤ n →
      cylModeC N h n =ᵐ[volume.restrict (symE lo hi)] 0 ∧
      cylModeS N h n =ᵐ[volume.restrict (symE lo hi)] 0) :
    h =ᵐ[cylMeas (N : ℝ) lo hi] 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  -- Step 1: For any `n : ℕ` and any continuous `a : ℝ → ℝ`, `∫ h * (a(y) * cos/sin(nx/N)) = 0`
  have horth0 : ∀ a : ℝ → ℝ, Continuous a →
      (∫ q, h q * a q.2 ∂(cylMeas (N : ℝ) lo hi)) = 0 := fun a ha => by
    have h1 := integral_cyl_mul_sep (w := fun _ => (1 : ℝ)) (h := a) hlo hh_int continuous_const ha
    simp only [mul_one] at h1
    rw [h1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with y hy
    have hy0 : (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) = 0 := hy
    have hint0 : (∫ x in (0 : ℝ)..(2 * π * N), h (x, y)) = 0 := by
      rcases mul_eq_zero.1 hy0 with hinv | hval
      · exact absurd hinv (inv_ne_zero h2πN.ne')
      · exact hval
    rw [hint0, zero_mul]; rfl
  have horthCS : ∀ (n : ℕ), 1 ≤ n → ∀ a : ℝ → ℝ, Continuous a →
      (∫ q, h q * (a q.2 * cos ((n : ℝ) * q.1 / N)) ∂(cylMeas (N : ℝ) lo hi)) = 0 ∧
      (∫ q, h q * (a q.2 * sin ((n : ℝ) * q.1 / N)) ∂(cylMeas (N : ℝ) lo hi)) = 0 := fun n hn a ha => by
    constructor
    · rw [integral_cyl_mul_sep (w := fun x => cos ((n : ℝ) * x / N)) (h := a) hlo hh_int (by fun_prop) ha]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hCS n hn).1] with y hy
      have hy0 : (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * cos ((n : ℝ) * x / N) = 0 := hy
      have hint0 : (∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * cos ((n : ℝ) * x / N)) = 0 := by
        rcases mul_eq_zero.1 hy0 with hinv | hval
        · exact absurd hinv (inv_ne_zero hπN.ne')
        · exact hval
      rw [hint0, zero_mul]; rfl
    · rw [integral_cyl_mul_sep (w := fun x => sin ((n : ℝ) * x / N)) (h := a) hlo hh_int (by fun_prop) ha]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hCS n hn).2] with y hy
      have hy0 : (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * sin ((n : ℝ) * x / N) = 0 := hy
      have hint0 : (∫ x in (0 : ℝ)..(2 * π * N), h (x, y) * sin ((n : ℝ) * x / N)) = 0 := by
        rcases mul_eq_zero.1 hy0 with hinv | hval
        · exact absurd hinv (inv_ne_zero hπN.ne')
        · exact hval
      rw [hint0, zero_mul]; rfl
  -- Step 2: For any `φ` with `ContDiff ℝ ∞`, `HasCompactSupport`, `tsupport φ ⊆ U`, `∫ φ • h = 0`
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * π * N) ×ˢ (Ioo (-hi) (-lo) ∪ Ioo lo hi)
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
  have hmeas_cyl : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hmeas_U : cylMeas (N : ℝ) lo hi = volume.restrict U := by
    rw [cylMeas, show volume.restrict (Ioc (0 : ℝ) (2 * π * N)) = volume.restrict (Ioo (0 : ℝ) (2 * π * N))
      from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      volume_restrict_symE_eq_open hlo, Measure.prod_restrict, Measure.volume_eq_prod]
  have hh_intU : IntegrableOn h U volume := by
    unfold IntegrableOn; rwa [← hmeas_U]
  have hzero_U : ∀ᵐ q ∂volume, q ∈ U → h q = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_intU.locallyIntegrableOn ?_
    intro φ hφ_cd hφ_comp hφ_sub
    -- Periodize `φ` in `x` with period `2πN` via `toIocMod`
    let ψ : ℝ × ℝ → ℝ := fun q => φ (toIocMod h2πN 0 q.1, q.2)
    have hψ_per : ∀ x y, ψ (x + 2 * π * N, y) = ψ (x, y) := fun x y => by
      dsimp only [ψ]; rw [toIocMod_add_right]
    have hψ_eq_on : ∀ q : ℝ × ℝ, q.1 ∈ Ioc (0 : ℝ) (2 * π * N) → ψ q = φ q := fun q hq => by
      dsimp only [ψ]
      have hq' : q.1 ∈ Ioc (0 : ℝ) (0 + 2 * π * N) := by simpa using hq
      rw [(toIocMod_eq_self h2πN).2 hq']
    -- `ψ` is continuous everywhere on `ℝ²` (since `φ` vanishes near `x = 0` and `x = 2πN`!)
    have hφ_zero_out : ∀ q : ℝ × ℝ, q ∉ U → φ q = 0 := fun q hq => by
      by_contra hne; exact hq (hφ_sub (subset_tsupport φ hne))
    have hψ_cont : Continuous ψ := by
      -- Since `tsupport φ` is compact and `⊆ U`, `∃ δ > 0` such that `φ(x, y) = 0` whenever `x ∉ [δ, 2πN - δ]`
      have hcomp_t : IsCompact (tsupport φ) := hφ_comp
      have hδ_ex : ∃ δ > 0, δ < π * N ∧ ∀ q : ℝ × ℝ, (q.1 ≤ δ ∨ 2 * π * N - δ ≤ q.1) → φ q = 0 := by
        by_cases hemp : (tsupport φ).Nonempty
        · obtain ⟨q₁, hq₁_mem, hq₁_min⟩ := hcomp_t.exists_isMinOn hemp continuous_fst.continuousOn
          obtain ⟨q₂, hq₂_mem, hq₂_max⟩ := hcomp_t.exists_isMaxOn hemp continuous_fst.continuousOn
          have h1pos : 0 < q₁.1 := (hφ_sub hq₁_mem).1.1
          have h2lt : q₂.1 < 2 * π * N := (hφ_sub hq₂_mem).1.2
          refine ⟨min (q₁.1 / 2) ((2 * π * N - q₂.1) / 2), lt_min (by linarith) (by linarith), ?_, fun q hq => ?_⟩
          · have : q₁.1 ≤ q₂.1 := hq₁_min hq₂_mem
            linarith [min_le_left (q₁.1 / 2) ((2 * π * N - q₂.1) / 2),
              min_le_right (q₁.1 / 2) ((2 * π * N - q₂.1) / 2)]
          · by_contra hne
            have hmem : q ∈ tsupport φ := subset_tsupport φ hne
            have hge1 : q₁.1 ≤ q.1 := hq₁_min hmem
            have hle2 : q.1 ≤ q₂.1 := hq₂_max hmem
            rcases hq with h | h
            · linarith [min_le_left (q₁.1 / 2) ((2 * π * N - q₂.1) / 2)]
            · linarith [min_le_right (q₁.1 / 2) ((2 * π * N - q₂.1) / 2)]
        · rw [Set.not_nonempty_iff_eq_empty] at hemp
          refine ⟨π * N / 2, by positivity, by linarith, fun q _ => ?_⟩
          by_contra hne; have : q ∈ tsupport φ := subset_tsupport φ hne; rw [hemp] at this; exact this
      obtain ⟨δ, hδ_pos, hδ_lt, hφ_margin⟩ := hδ_ex
      rw [continuous_iff_continuousAt]
      intro q
      set x₀ := toIocMod h2πN 0 q.1
      let k : ℤ := -toIocDiv h2πN 0 q.1
      have hk : x₀ - q.1 = (k : ℝ) * (2 * π * N) := by simp [k, x₀, zsmul_eq_mul]
      have hx₀_mem := toIocMod_mem_Ioc h2πN 0 q.1
      have hshift_eq : ∀ p : ℝ × ℝ, ψ (p.1 + (k : ℝ) * (2 * π * N), p.2) = ψ p := fun p =>
        (show Function.Periodic (fun t => ψ (t, p.2)) (2 * π * N) from fun t => hψ_per t p.2).int_mul k p.1
      suffices hAt : ContinuousAt ψ (x₀, q.2) by
        have hpt : (q.1 + (k : ℝ) * (2 * π * N), q.2) = (x₀, q.2) := Prod.ext (by linarith) rfl
        have hAt' : ContinuousAt ψ (q.1 + (k : ℝ) * (2 * π * N), q.2) := by rwa [hpt]
        have hcomp := hAt'.comp (f := fun p : ℝ × ℝ => (p.1 + (k : ℝ) * (2 * π * N), p.2))
          ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
        exact hcomp.congr (Eventually.of_forall fun p => hshift_eq p)
      by_cases hmid : δ / 2 < x₀ ∧ x₀ < 2 * π * N - δ / 2
      · have hopen : IsOpen {p : ℝ × ℝ | δ / 2 < p.1 ∧ p.1 < 2 * π * N - δ / 2} :=
          (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
        refine hφ_cd.continuous.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hmid] with p hp
        exact (hψ_eq_on p ⟨by linarith [hp.1], by linarith [hp.2]⟩).symm
      · -- Near the cut `x₀ ≤ δ/2` or `x₀ ≥ 2πN - δ/2`, `ψ = 0` on a whole neighborhood!
        have hnear_zero : ψ =ᶠ[𝓝 (x₀, q.2)] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {p : ℝ × ℝ | |p.1 - x₀| < δ / 2} :=
            isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
          filter_upwards [hopen.mem_nhds (by simp [hδ_pos])] with p hp
          dsimp only [ψ]
          set x' := toIocMod h2πN 0 p.1
          have hx'_mem := toIocMod_mem_Ioc h2πN 0 p.1
          let j : ℤ := -toIocDiv h2πN 0 p.1
          have hj : x' - p.1 = (j : ℝ) * (2 * π * N) := by simp [j, x', zsmul_eq_mul]
          have hdist : |p.1 - x₀| < δ / 2 := hp
          have hp_lo : x₀ - δ / 2 < p.1 := by linarith [(abs_lt.1 hdist).1]
          have hp_hi : p.1 < x₀ + δ / 2 := by linarith [(abs_lt.1 hdist).2]
          apply hφ_margin
          rcases not_and_or.1 hmid with hle | hge
          · push Not at hle
            have hx₀_hi : x₀ ≤ δ / 2 := hle
            have hx₀_lo : 0 < x₀ := hx₀_mem.1
            rcases lt_trichotomy j 0 with hjneg | hj0 | hjpos
            · exfalso
              have hjle : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
              have : x' ≤ p.1 - 2 * π * N := by nlinarith
              linarith [hx'_mem.1]
            · rw [hj0] at hj; simp only [Int.cast_zero, zero_mul] at hj
              exact Or.inl (by linarith)
            · have hjge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
              have : p.1 + 2 * π * N ≤ x' := by nlinarith
              exact Or.inr (by linarith)
          · push Not at hge
            have hx₀_lo : 2 * π * N - δ / 2 ≤ x₀ := hge
            have hx₀_hi : x₀ ≤ 2 * π * N := by linarith [hx₀_mem.2]
            rcases lt_trichotomy j 0 with hjneg | hj0 | hjpos
            · have hjle : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
              have : x' ≤ p.1 - 2 * π * N := by nlinarith
              exact Or.inl (by linarith)
            · rw [hj0] at hj; simp only [Int.cast_zero, zero_mul] at hj
              exact Or.inr (by linarith)
            · exfalso
              have hjge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
              have : p.1 + 2 * π * N ≤ x' := by nlinarith
              linarith [hx'_mem.2]
        exact continuousAt_const.congr hnear_zero.symm
    -- Step 2b: Apply 1D horizontal Fejér smoothing `ψ_K(x, y) = (2π)⁻¹ ∫_{-π}^π fejerK K u * ψ(x - N u, y) du`
    let ψK : ℕ → ℝ × ℝ → ℝ := fun K q =>
      (2 * π)⁻¹ * ∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)
    have hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ, |ψ q| ≤ M := by
      obtain ⟨M, hM⟩ := hφ_comp.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun q => ?_⟩
      dsimp only [ψ]
      by_cases hmem : (toIocMod h2πN 0 q.1, q.2) ∈ tsupport φ
      · have := (hM _ hmem).trans (le_max_left M 0); rwa [Real.norm_eq_abs] at this
      · have h0 : φ (toIocMod h2πN 0 q.1, q.2) = 0 := by
          by_contra hne; exact hmem (subset_tsupport φ hne)
        rw [h0, abs_zero]; exact le_max_right _ _
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hψ_bdd
    have hψK_bd : ∀ K q, |ψK K q| ≤ Mψ := fun K q => by
      dsimp only [ψK]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h1 : |∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)| ≤
          ∫ u in (-π)..π, fejerK K u * Mψ := by
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [pi_pos])).trans ?_
        refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
          (((fejerK_contDiff K).continuous.mul (hψ_cont.comp (by fun_prop))).abs.intervalIntegrable _ _)
          (((fejerK_contDiff K).continuous.mul continuous_const).intervalIntegrable _ _)
          fun u _ => by
            rw [abs_mul, abs_of_nonneg (fejerK_nonneg K u)]
            exact mul_le_mul_of_nonneg_left (hMψ _) (fejerK_nonneg K u)
      calc (2 * π)⁻¹ * |∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)|
          ≤ (2 * π)⁻¹ * ∫ u in (-π)..π, fejerK K u * Mψ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * π)⁻¹ * ((∫ u in (-π)..π, fejerK K u) * Mψ) := by rw [intervalIntegral.integral_mul_const]
        _ = Mψ := by rw [fejerK_integral K]; field_simp [pi_ne_zero]
    -- Each `ψK K` is a finite trig sum in `x` with continuous coefficients in `y`, so `∫ h * ψK K dμ = 0`!
    have hψK_orth : ∀ K : ℕ, (∫ q, h q * ψK K q ∂(cylMeas (N : ℝ) lo hi)) = 0 := by
      intro K
      -- Change variable `t = q.1 - N u` (`u = (q.1 - t) / N`) so `ψK K (x, y) = (2πN)⁻¹ ∫_0^{2πN} fejerK K ((x - t)/N) ψ(t, y) dt`
      have hψK_rew : ∀ q : ℝ × ℝ, ψK K q =
          (2 * π * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), fejerK K ((q.1 - t) / N) * ψ (t, q.2) := by
        intro q
        dsimp only [ψK]
        have hper_int : Function.Periodic (fun u => fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)) (2 * π) := fun u => by
          dsimp only
          rw [fejerK_periodic K u]
          have harg : q.1 - (N : ℝ) * (u + 2 * π) = (q.1 - (N : ℝ) * u) + (-1 : ℤ) * (2 * π * N) := by push_cast; ring
          have hper' : Function.Periodic (fun x => ψ (x, q.2)) (2 * π * N) := fun x => hψ_per x q.2
          rw [harg]
          exact congrArg (fejerK K u * ·) (hper'.int_mul (-1) (q.1 - (N : ℝ) * u))
        have hch1 := intervalIntegral.integral_comp_sub_left
          (f := fun s => fejerK K (s / N) * ψ (q.1 - s, q.2)) q.1 (a := (0 : ℝ)) (b := 2 * π * N)
        have hch1' : (∫ t in (0 : ℝ)..(2 * π * N), fejerK K ((q.1 - t) / N) * ψ (t, q.2)) =
            ∫ s in (q.1 - 2 * π * N)..q.1, fejerK K (s / N) * ψ (q.1 - s, q.2) := by
          simpa only [sub_sub_cancel, sub_zero] using hch1
        have hch2 := intervalIntegral.integral_comp_div
          (f := fun u => fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)) (a := q.1 - 2 * π * N) (b := q.1) (c := (N : ℝ))
        have hsimpl : ∀ s : ℝ, (N : ℝ) * (s / N) = s := fun s => mul_div_cancel₀ s hNpos.ne'
        simp_rw [hsimpl] at hch2
        have hch : (∫ t in (0 : ℝ)..(2 * π * N), fejerK K ((q.1 - t) / N) * ψ (t, q.2)) =
            (N : ℝ) * ∫ u in ((q.1 - 2 * π * N) / N)..(q.1 / N), fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) := by
          rw [hch1', hch2 hNpos.ne', smul_eq_mul]
        have hper_eq : ∫ u in ((q.1 - 2 * π * N) / N)..(q.1 / N),
              fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) =
            ∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) := by
          have hbd1 : (q.1 - 2 * π * N) / N = q.1 / N - 2 * π := by field_simp [hNpos.ne']
          have hshift := hper_int.intervalIntegral_add_eq (q.1 / N - 2 * π) (-π)
          have h1 : (q.1 / N - 2 * π) + 2 * π = q.1 / N := by ring
          have h2 : -π + 2 * π = π := by ring
          rw [h1, h2] at hshift
          rw [hbd1]; exact hshift
        rw [hper_eq] at hch
        have hdiv_eq : (2 * π * (N : ℝ))⁻¹ * ((N : ℝ) * ∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)) =
            (2 * π)⁻¹ * ∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) := by
          field_simp [hNpos.ne', pi_ne_zero]
        rw [← hdiv_eq, hch]
      -- Expand `fejerK K ((x - t) / N)` as a finite sum over `((a, b) ∈ range (K+1) ×ˢ range (K+1))`
      let Sidx : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
      have hfejer_exp : ∀ x t : ℝ, fejerK K ((x - t) / N) =
          ((K + 1 : ℝ))⁻¹ * ∑ p ∈ Sidx,
            (cos (((p.1 : ℝ) - p.2) * x / N) * cos (((p.1 : ℝ) - p.2) * t / N) +
             sin (((p.1 : ℝ) - p.2) * x / N) * sin (((p.1 : ℝ) - p.2) * t / N)) := fun x t => by
        dsimp only [fejerK, Sidx]
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_product]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
        have h1 : cos ((a : ℝ) * ((x - t) / N)) * cos ((b : ℝ) * ((x - t) / N)) +
            sin ((a : ℝ) * ((x - t) / N)) * sin ((b : ℝ) * ((x - t) / N)) =
            cos (((a : ℝ) - b) * x / N - ((a : ℝ) - b) * t / N) := by
          rw [← Real.cos_sub]
          congr 1; ring
        rw [h1, Real.cos_sub]
      -- Each `(a, b)` term splits as `A_p(y) * cos(d x / N) + B_p(y) * sin(d x / N)` with `d = |a - b| : ℕ`!
      let Afun : ℕ × ℕ → ℝ → ℝ := fun p y =>
        (2 * π * (N : ℝ))⁻¹ * ((K + 1 : ℝ))⁻¹ *
          ∫ t in (0 : ℝ)..(2 * π * N), cos (((p.1 : ℝ) - p.2) * t / N) * ψ (t, y)
      let Bfun : ℕ × ℕ → ℝ → ℝ := fun p y =>
        (2 * π * (N : ℝ))⁻¹ * ((K + 1 : ℝ))⁻¹ *
          ∫ t in (0 : ℝ)..(2 * π * N), sin (((p.1 : ℝ) - p.2) * t / N) * ψ (t, y)
      have hAB_cont : ∀ p : ℕ × ℕ, Continuous (Afun p) ∧ Continuous (Bfun p) := fun p => by
        have hmk : ∀ w : ℝ → ℝ, Continuous w →
            Continuous (fun y => ∫ t in (0 : ℝ)..(2 * π * N), w t * ψ (t, y)) := fun w hw => by
          have heq : (fun y => ∫ t in (0 : ℝ)..(2 * π * N), w t * ψ (t, y)) =
              fun y => ∫ t in Ioc (0 : ℝ) (2 * π * N), w t * ψ (t, y) :=
            funext fun _ => intervalIntegral.integral_of_le h2πN.le
          rw [heq]
          obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (s := Icc (0 : ℝ) (2 * π * N)) hw.continuousOn
          refine continuous_iff_continuousAt.2 fun y₀ =>
            MeasureTheory.continuousAt_of_dominated (bound := fun _ => max Mw 0 * Mψ) ?_ ?_ ?_ ?_
          · exact Eventually.of_forall fun y =>
              (hw.mul (hψ_cont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
          · exact Eventually.of_forall fun y => by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs, abs_mul]
              have h1 : |w t| ≤ max Mw 0 := by
                have := (hMw t (Ioc_subset_Icc_self ht)).trans (le_max_left Mw 0)
                rwa [Real.norm_eq_abs] at this
              exact mul_le_mul h1 (hMψ _) (abs_nonneg _) (le_max_right _ _)
          · exact integrableOn_const (measure_Ioc_lt_top.ne)
          · exact Eventually.of_forall fun t =>
              continuousAt_const.mul (hψ_cont.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
        exact ⟨continuous_const.mul (hmk _ (by fun_prop : Continuous fun t => cos (((p.1 : ℝ) - p.2) * t / N))),
          continuous_const.mul (hmk _ (by fun_prop : Continuous fun t => sin (((p.1 : ℝ) - p.2) * t / N)))⟩
      have hψK_sum : ∀ q : ℝ × ℝ, ψK K q = ∑ p ∈ Sidx,
          (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N) +
           Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N)) := fun q => by
        rw [hψK_rew q]
        have hexp : (fun t => fejerK K ((q.1 - t) / N) * ψ (t, q.2)) = fun t =>
            ((K + 1 : ℝ))⁻¹ * ∑ p ∈ Sidx,
              (cos (((p.1 : ℝ) - p.2) * q.1 / N) * (cos (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2)) +
               sin (((p.1 : ℝ) - p.2) * q.1 / N) * (sin (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2))) := by
          ext t; rw [hfejer_exp q.1 t, mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hexp, intervalIntegral.integral_const_mul]
        have hψt : Continuous (fun t => ψ (t, q.2)) := hψ_cont.comp (continuous_id.prodMk continuous_const)
        rw [(intervalIntegrable_sum_and_eq Sidx
          (G := fun p t => cos (((p.1 : ℝ) - p.2) * q.1 / N) * (cos (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2)) +
            sin (((p.1 : ℝ) - p.2) * q.1 / N) * (sin (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2)))
          fun p _ =>
            ((continuous_const.mul ((by fun_prop : Continuous fun t => cos (((p.1 : ℝ) - p.2) * t / N)).mul hψt)).add
              (continuous_const.mul ((by fun_prop : Continuous fun t => sin (((p.1 : ℝ) - p.2) * t / N)).mul hψt))).intervalIntegrable _ _).2]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hadd_p := intervalIntegral.integral_add (μ := volume) (a := (0 : ℝ)) (b := 2 * π * N)
          (f := fun t => cos (((p.1 : ℝ) - p.2) * q.1 / N) * (cos (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2)))
          (g := fun t => sin (((p.1 : ℝ) - p.2) * q.1 / N) * (sin (((p.1 : ℝ) - p.2) * t / N) * ψ (t, q.2)))
          ((continuous_const.mul ((by fun_prop : Continuous fun t => cos (((p.1 : ℝ) - p.2) * t / N)).mul hψt)).intervalIntegrable _ _)
          ((continuous_const.mul ((by fun_prop : Continuous fun t => sin (((p.1 : ℝ) - p.2) * t / N)).mul hψt)).intervalIntegrable _ _)
        rw [hadd_p, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        dsimp only [Afun, Bfun]; ring
      have hterm_zero : ∀ p ∈ Sidx,
          (∫ q, h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N) +
            Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N)) ∂(cylMeas (N : ℝ) lo hi)) = 0 := fun p _ => by
        have hint1 : Integrable (fun q => h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N)))
            (cylMeas (N : ℝ) lo hi) :=
          integrable_cyl_mul_cont hlo hh_int (((hAB_cont p).1.comp continuous_snd).mul
            (by fun_prop : Continuous fun q : ℝ × ℝ => cos (((p.1 : ℝ) - p.2) * q.1 / N)))
        have hint2 : Integrable (fun q => h q * (Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N)))
            (cylMeas (N : ℝ) lo hi) :=
          integrable_cyl_mul_cont hlo hh_int (((hAB_cont p).2.comp continuous_snd).mul
            (by fun_prop : Continuous fun q : ℝ × ℝ => sin (((p.1 : ℝ) - p.2) * q.1 / N)))
        have hsp : (fun q => h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N) +
            Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N))) =
            fun q => h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N)) +
              h q * (Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N)) := funext fun _ => by ring
        rw [hsp, integral_add hint1 hint2]
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · set d : ℕ := p.2 - p.1
          have hd1 : 1 ≤ d := by omega
          have hdiff : ((p.1 : ℝ) - p.2) = -(d : ℝ) := by
            have : (p.2 : ℝ) = (p.1 : ℝ) + (d : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hlt.le).symm
            linarith
          have hcos_eq : (fun q : ℝ × ℝ => h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N))) =
              fun q => h q * (Afun p q.2 * cos ((d : ℝ) * q.1 / N)) := funext fun q => by
            rw [hdiff, neg_mul, neg_div, Real.cos_neg]
          have hsin_eq : (fun q : ℝ × ℝ => h q * (Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N))) =
              fun q => h q * ((-Bfun p q.2) * sin ((d : ℝ) * q.1 / N)) := funext fun q => by
            rw [hdiff, neg_mul, neg_div, Real.sin_neg]; ring
          rw [hcos_eq, hsin_eq, (horthCS d hd1 (Afun p) (hAB_cont p).1).1,
            (horthCS d hd1 (fun y => -Bfun p y) (hAB_cont p).2.neg).2, add_zero]
        · rw [heq, sub_self]
          simp only [zero_mul, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, integral_zero, add_zero]
          exact horth0 (Afun p) (hAB_cont p).1
        · set d : ℕ := p.1 - p.2
          have hd1 : 1 ≤ d := by omega
          have hdiff : ((p.1 : ℝ) - p.2) = (d : ℝ) := by
            have : (p.1 : ℝ) = (p.2 : ℝ) + (d : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hgt.le).symm
            linarith
          simp_rw [hdiff]
          rw [(horthCS d hd1 (Afun p) (hAB_cont p).1).1, (horthCS d hd1 (Bfun p) (hAB_cont p).2).2, add_zero]
      have hfun_eq : (fun q => h q * ψK K q) = fun q => ∑ p ∈ Sidx,
          h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N) +
            Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N)) := funext fun q => by
        rw [hψK_sum q, Finset.mul_sum]
      have hterm_int : ∀ p ∈ Sidx, Integrable (fun q =>
          h q * (Afun p q.2 * cos (((p.1 : ℝ) - p.2) * q.1 / N) +
            Bfun p q.2 * sin (((p.1 : ℝ) - p.2) * q.1 / N))) (cylMeas (N : ℝ) lo hi) := fun p _ =>
        integrable_cyl_mul_cont hlo hh_int
          ((((hAB_cont p).1.comp continuous_snd).mul (by fun_prop : Continuous fun q : ℝ × ℝ => cos (((p.1 : ℝ) - p.2) * q.1 / N))).add
            (((hAB_cont p).2.comp continuous_snd).mul (by fun_prop : Continuous fun q : ℝ × ℝ => sin (((p.1 : ℝ) - p.2) * q.1 / N))))
      rw [hfun_eq, (integrable_sum_and_eq Sidx hterm_int).2]
      exact Finset.sum_eq_zero hterm_zero
    -- Step 2c: Pointwise convergence `ψK K q → ψ q` (standard Fejér approximation)
    have hψK_tendsto : ∀ q : ℝ × ℝ, Tendsto (fun K => ψK K q) atTop (𝓝 (ψ q)) := fun q => by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont_x : ContinuousAt (fun u => ψ (q.1 - (N : ℝ) * u, q.2)) 0 :=
        (hψ_cont.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const)).continuousAt
      rw [Metric.continuousAt_iff] at hcont_x
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_x (ε / 2) (by positivity)
      set δ := min (δ₁ / 2) (π / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_lt_π : δ < π := (min_le_right _ _).trans_lt (by linarith [pi_pos])
      have hsin_pos : 0 < sin (δ / 2) ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 * Mψ + 1) / ((ε / 2) * sin (δ / 2) ^ 2))
      refine ⟨K₀, fun K hK => ?_⟩
      rw [Real.dist_eq]
      have hdiff_eq : ψK K q - ψ q =
          (2 * π)⁻¹ * ∫ u in (-π)..π, fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q) := by
        dsimp only [ψK]
        have hc_sub : ∫ u in (-π)..π, fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q) =
            (∫ u in (-π)..π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2)) -
            (∫ u in (-π)..π, fejerK K u * ψ q) := by
          have heq : (fun u => fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q)) =
              fun u => fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) - fejerK K u * ψ q := funext fun _ => by ring
          rw [heq]
          exact intervalIntegral.integral_sub
            (((fejerK_contDiff K).continuous.mul (hψ_cont.comp (by fun_prop))).intervalIntegrable _ _)
            (((fejerK_contDiff K).continuous.mul continuous_const).intervalIntegrable _ _)
        rw [hc_sub, intervalIntegral.integral_mul_const, fejerK_integral K]
        field_simp [pi_ne_zero]
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
      have hbd_int : ∀ u ∈ Icc (-π) π,
          |fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q)| ≤
            fejerK K u * (ε / 2) + (((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ)) := fun u hu => by
        rw [abs_mul, abs_of_nonneg (fejerK_nonneg K u)]
        by_cases huδ : |u| < δ
        · have hsmall : |ψ (q.1 - (N : ℝ) * u, q.2) - ψ q| ≤ ε / 2 := by
            have hd := hδ₁ (by rw [Real.dist_eq, sub_zero]; exact huδ.trans_le ((min_le_left _ _).trans (by linarith)))
            simpa [Real.dist_eq] using hd.le
          have h1 := mul_le_mul_of_nonneg_left hsmall (fejerK_nonneg K u)
          linarith [show 0 ≤ ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ) by positivity]
        · push Not at huδ
          have htail := fejerK_tail_le K hδ_pos huδ (abs_le.2 hu)
          have hdiff_bd : |ψ (q.1 - (N : ℝ) * u, q.2) - ψ q| ≤ 2 * Mψ :=
            (abs_sub _ _).trans (by linarith [hMψ (q.1 - (N : ℝ) * u, q.2), hMψ q])
          have h1 := mul_le_mul htail hdiff_bd (abs_nonneg _) (by positivity)
          linarith [mul_nonneg (fejerK_nonneg K u) (show 0 ≤ ε / 2 by positivity)]
      have hint_le : |∫ u in (-π)..π, fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q)| ≤
          ∫ u in (-π)..π, (fejerK K u * (ε / 2) + ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ)) :=
        (intervalIntegral.abs_integral_le_integral_abs (by linarith [pi_pos])).trans
          (intervalIntegral.integral_mono_on (by linarith [pi_pos])
            (((fejerK_contDiff K).continuous.mul ((hψ_cont.comp (by fun_prop)).sub continuous_const)).abs.intervalIntegrable _ _)
            ((((fejerK_contDiff K).continuous.mul continuous_const).add continuous_const).intervalIntegrable _ _)
            hbd_int)
      have hrhs_eval : (2 * π)⁻¹ * ∫ u in (-π)..π,
            (fejerK K u * (ε / 2) + ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ)) =
          ε / 2 + ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ) := by
        have hadd := intervalIntegral.integral_add (μ := volume) (a := -π) (b := π)
          (f := fun u => fejerK K u * (ε / 2))
          (g := fun _ => ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ))
          (((fejerK_contDiff K).continuous.mul continuous_const).intervalIntegrable _ _)
          intervalIntegrable_const
        rw [hadd, intervalIntegral.integral_mul_const, fejerK_integral K,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp [pi_ne_zero]; ring
      have htail_lt : ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ) < ε / 2 := by
        have hK_gt : (2 * Mψ + 1) / ((ε / 2) * sin (δ / 2) ^ 2) < (K : ℝ) + 1 :=
          hK₀.trans_le (by have h1 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hK; linarith)
        rw [div_lt_iff₀ (by positivity)] at hK_gt
        rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
        nlinarith
      calc (2 * π)⁻¹ * |∫ u in (-π)..π, fejerK K u * (ψ (q.1 - (N : ℝ) * u, q.2) - ψ q)|
          ≤ (2 * π)⁻¹ * ∫ u in (-π)..π,
              (fejerK K u * (ε / 2) + ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = ε / 2 + ((K + 1 : ℝ) * sin (δ / 2) ^ 2)⁻¹ * (2 * Mψ) := hrhs_eval
        _ < ε := by linarith
    -- Step 2d: Dominated convergence gives `∫ h * ψ dμ = 0`, hence `∫ φ • h = 0`!
    have hψ_cont_K : ∀ K, Continuous (ψK K) := fun K => by
      have heq : ψK K = fun q => (2 * π)⁻¹ * ∫ u in Ioc (-π) π, fejerK K u * ψ (q.1 - (N : ℝ) * u, q.2) :=
        funext fun _ => by dsimp only [ψK]; rw [intervalIntegral.integral_of_le (by linarith [pi_pos])]
      rw [heq]
      refine continuous_const.mul (continuous_iff_continuousAt.2 fun q₀ => ?_)
      obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-π) π) (fejerK_contDiff K).continuous.continuousOn
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max MK 0 * Mψ) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun q =>
          ((fejerK_contDiff K).continuous.mul (hψ_cont.comp (by fun_prop))).aestronglyMeasurable
      · exact Eventually.of_forall fun q => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |fejerK K u| ≤ max MK 0 := by
            have := (hMK u (Ioc_subset_Icc_self hu)).trans (le_max_left MK 0)
            rwa [Real.norm_eq_abs] at this
          exact mul_le_mul h1 (hMψ _) (abs_nonneg _) (le_max_right _ _)
      · exact integrableOn_const (measure_Ioc_lt_top.ne)
      · exact Eventually.of_forall fun u =>
          continuousAt_const.mul (hψ_cont.continuousAt.comp
            ((continuousAt_fst.sub continuousAt_const).prodMk continuousAt_snd))
    have hlim_int : Tendsto (fun K => ∫ q, h q * ψK K q ∂(cylMeas (N : ℝ) lo hi)) atTop
        (𝓝 (∫ q, h q * ψ q ∂(cylMeas (N : ℝ) lo hi))) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun q => Mψ * ‖h q‖) ?_ ?_ ?_ ?_
      · exact fun K => hh_int.aestronglyMeasurable.mul (hψ_cont_K K).aestronglyMeasurable
      · exact hh_int.norm.const_mul Mψ
      · exact fun K => Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Mψ]
          exact mul_le_mul_of_nonneg_left (hψK_bd K q) (abs_nonneg _)
      · exact Eventually.of_forall fun q => (hψK_tendsto q).const_mul (h q)
    have hψ_zero : (∫ q, h q * ψ q ∂(cylMeas (N : ℝ) lo hi)) = 0 :=
      tendsto_nhds_unique hlim_int (by simp only [hψK_orth]; exact tendsto_const_nhds)
    have hfull_eq : (∫ q, φ q • h q) = ∫ q, h q * ψ q ∂(cylMeas (N : ℝ) lo hi) := by
      rw [hmeas_U, ← integral_indicator hU_open.measurableSet]
      congr 1; ext q
      by_cases hq : q ∈ U
      · simp only [hq, indicator_of_mem, smul_eq_mul]
        rw [hψ_eq_on q ⟨hq.1.1, hq.1.2.le⟩]; ring
      · simp [hq, hφ_zero_out q hq]
    rw [hfull_eq, hψ_zero]
  rw [EventuallyEq, hmeas_U, ae_restrict_iff' hU_open.measurableSet]
  exact hzero_U

/-! ### 5. Canonical Sobolev representative `sobolevRep` and finite Fourier truncation `fourierTrunc` -/

/-- Any `f` with `HmLe N P 2 f A` (`1 ≤ N`, `0 ≤ A`, `P.IsStrip`) has a `PerX N`,
`ContinuousOn (univ ×ˢ P.E)` representative vanishing outside `P.E` and agreeing a.e. with `f`. -/
theorem exists_cont_rep_of_hmLe2 {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P 2 f A) :
    ∃ g : ℝ × ℝ → ℝ, PerX (N : ℝ) g ∧ ContinuousOn g (univ ×ˢ P.E) ∧
      (∀ q : ℝ × ℝ, q.2 ∉ P.E → g q = 0) ∧ g =ᵐ[cylMeasure (N : ℝ) P] f := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπN : (0 : ℝ) < π * N := by positivity
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  rw [hmLe_eq_raw] at hf
  obtain ⟨u₀, u, v, hu0_ae, huv_ae, hi0_bd, hi1_bd⟩ := exists_H1D_modes_of_hmLe_ae hN hlo hlt hA hf
  set c1 : ℝ := (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) + √(P.hi - P.lo)
  have hc1_pos : 0 < c1 := by have : 0 < P.hi - P.lo := sub_pos.2 hlt; positivity
  let m0 : ℝ → ℝ := H1D.derivRep P.lo P.hi 2 u₀ 0
  let mC : ℕ → ℝ → ℝ := fun n => H1D.derivRep P.lo P.hi 2 (u n) 0
  let mS : ℕ → ℝ → ℝ := fun n => H1D.derivRep P.lo P.hi 2 (v n) 0
  let term : ℕ → ℝ × ℝ → ℝ := fun n q =>
    if n = 0 then m0 q.2
    else mC n q.2 * cos ((n : ℝ) * q.1 / N) + mS n q.2 * sin ((n : ℝ) * q.1 / N)
  let B0 : ℕ → ℝ := fun n =>
    if n = 0 then c1 * (‖H1D.derivL2CLM hlo hlt 2 0 u₀‖ + ‖H1D.derivL2CLM hlo hlt 2 1 u₀‖)
    else c1 * ((‖H1D.derivL2CLM hlo hlt 2 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt 2 0 (v n)‖) +
               (‖H1D.derivL2CLM hlo hlt 2 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt 2 1 (v n)‖))
  have hB0_sum : Summable B0 := by
    have hpart : ∀ j : ℕ, j ≤ 1 →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt 2 j (u n)‖ + ‖H1D.derivL2CLM hlo hlt 2 j (v n)‖) := fun j hj => by
      obtain ⟨hs0, hle0⟩ := hi0_bd j (by omega)
      obtain ⟨hs1, hle1⟩ := hi1_bd 1 j le_rfl (by omega)
      have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt 2 j u₀‖ ^ 2 := by positivity
      have hw := (weighted_l1_of_weighted_l2 hN 0 hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (by simpa using hs0) (by simpa using hs1)
        (by simpa using (show (π * N) * _ ≤ A ^ 2 by linarith))
        (by simpa using hle1)).1
      simpa using hw
    have htail : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n := by
      have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n) =
          fun n => c1 * ((if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt 2 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt 2 0 (v n)‖) +
            (if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt 2 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt 2 1 (v n)‖)) := by
        ext n; dsimp only [B0]; split_ifs <;> ring
      rw [heq]; exact ((hpart 0 (by omega)).add (hpart 1 (by omega))).mul_left c1
    have h0 : Summable fun n : ℕ => if n = 0 then B0 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [hn0]
    exact (h0.add htail).congr fun n => by by_cases hn : n = 0 <;> simp [hn]
  have hterm_bd : ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi, ‖term n q‖ ≤ B0 n := fun n q hq => by
    rw [Real.norm_eq_abs]; dsimp only [term, B0]
    have hcL : 0 ≤ (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) := by have : 0 < P.hi - P.lo := sub_pos.2 hlt; positivity
    have hsL : 0 ≤ √(P.hi - P.lo) := Real.sqrt_nonneg _
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt 2 u₀ (r := 0) (by omega) hq.2
      have ha := norm_nonneg (H1D.derivL2CLM hlo hlt 2 0 u₀)
      have hb := norm_nonneg (H1D.derivL2CLM hlo hlt 2 1 u₀)
      dsimp only [m0, c1]; nlinarith
    · simp only [hn, ↓reduceIte]
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt 2 (u n) (r := 0) (by omega) hq.2
      have h2 := H1D_abs_derivRep_le_L2 hlo hlt 2 (v n) (r := 0) (by omega) hq.2
      have htri : |mC n q.2 * cos ((n : ℝ) * q.1 / N) + mS n q.2 * sin ((n : ℝ) * q.1 / N)| ≤
          |mC n q.2| + |mS n q.2| := by
        calc _ ≤ |mC n q.2 * cos ((n : ℝ) * q.1 / N)| + |mS n q.2 * sin ((n : ℝ) * q.1 / N)| := abs_add_le _ _
          _ = |mC n q.2| * |cos ((n : ℝ) * q.1 / N)| + |mS n q.2| * |sin ((n : ℝ) * q.1 / N)| := by rw [abs_mul, abs_mul]
          _ ≤ |mC n q.2| * 1 + |mS n q.2| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
          _ = _ := by ring
      have ha1 := norm_nonneg (H1D.derivL2CLM hlo hlt 2 0 (u n))
      have hb1 := norm_nonneg (H1D.derivL2CLM hlo hlt 2 1 (u n))
      have ha2 := norm_nonneg (H1D.derivL2CLM hlo hlt 2 0 (v n))
      have hb2 := norm_nonneg (H1D.derivL2CLM hlo hlt 2 1 (v n))
      dsimp only [mC, mS, c1] at htri ⊢; nlinarith
  have hterm_cont : ∀ n, ContinuousOn (term n) (univ ×ˢ symE P.lo P.hi) := fun n => by
    dsimp only [term]; by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (H1D.derivRep_continuousOn hlo hlt 2 u₀ 0 (by omega)).comp continuous_snd.continuousOn fun p hp => hp.2
    · simp only [hn, ↓reduceIte]
      have harg : Continuous (fun p : ℝ × ℝ => (n : ℝ) * p.1 / (N : ℝ)) := by fun_prop
      have hC := (H1D.derivRep_continuousOn hlo hlt 2 (u n) 0 (by omega)).comp
        (continuous_snd.continuousOn (s := (univ : Set ℝ) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
      have hS := (H1D.derivRep_continuousOn hlo hlt 2 (v n) 0 (by omega)).comp
        (continuous_snd.continuousOn (s := (univ : Set ℝ) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
      exact (hC.mul (Real.continuous_cos.comp harg).continuousOn).add
        (hS.mul (Real.continuous_sin.comp harg).continuousOn)
  let gRaw : ℝ × ℝ → ℝ := fun q => ∑' n, term n q
  let g : ℝ × ℝ → ℝ := fun q => if q.2 ∈ P.E then gRaw q else 0
  have hgRaw_cont : ContinuousOn gRaw (univ ×ˢ symE P.lo P.hi) :=
    continuousOn_tsum hterm_cont hB0_sum hterm_bd
  have hg_per : PerX (N : ℝ) g := fun q => by
    dsimp only [g, gRaw]
    split_ifs with hq
    · refine tsum_congr fun n => ?_
      dsimp only [term]; split_ifs with hn
      · rfl
      · have harg : (n : ℝ) * (q.1 + 2 * π * (N : ℝ)) / (N : ℝ) =
            (n : ℝ) * q.1 / (N : ℝ) + (n : ℕ) * (2 * π) := by field_simp
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · rfl
  have hg_cont : ContinuousOn g (univ ×ˢ P.E) := by
    rw [profile_E_eq_symE]
    refine hgRaw_cont.congr fun q hq => ?_
    have hqE : q.2 ∈ P.E := by rw [profile_E_eq_symE]; exact hq.2
    simp [g, hqE]
  -- Compute Fourier modes of `g` for every `y ∈ symE P.lo P.hi` via dominated convergence on partial sums!
  have hg_mode_aux : ∀ (y : ℝ), y ∈ symE P.lo P.hi → ∀ (w : ℝ → ℝ), Continuous w →
      (∫ x in (0 : ℝ)..(2 * π * N), g (x, y) * w x) =
        ∑' n : ℕ, ∫ x in (0 : ℝ)..(2 * π * N), term n (x, y) * w x := fun y hy w hw => by
    have hyE : y ∈ P.E := by rw [profile_E_eq_symE]; exact hy
    have hg_eq : ∀ x, g (x, y) = ∑' n, term n (x, y) := fun x => by simp [g, gRaw, hyE]
    simp_rw [hg_eq]
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N)) hw.continuousOn
    have hsum_term : ∀ x, HasSum (fun n => term n (x, y) * w x) ((∑' n, term n (x, y)) * w x) := fun x => by
      have hs : Summable fun n => term n (x, y) :=
        Summable.of_norm_bounded hB0_sum fun n => hterm_bd n (x, y) ⟨mem_univ _, hy⟩
      exact hs.hasSum.mul_right (w x)
    have hdom_sum : Summable fun n => (2 * π * N) * (B0 n * max Mw 0) :=
      (hB0_sum.mul_right (max Mw 0)).mul_left (2 * π * N)
    have hts_eq : HasSum (fun n => ∫ x in (0 : ℝ)..(2 * π * N), term n (x, y) * w x)
        (∫ x in (0 : ℝ)..(2 * π * N), (∑' n, term n (x, y)) * w x) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hpart_eq : ∀ K : ℕ, (∑ n ∈ Finset.range K, ∫ x in (0 : ℝ)..(2 * π * N), term n (x, y) * w x) =
            ∫ x in (0 : ℝ)..(2 * π * N), ∑ n ∈ Finset.range K, term n (x, y) * w x := fun K =>
          (intervalIntegrable_sum_and_eq (Finset.range K) fun n _ =>
            (((hterm_cont n).comp_continuous (continuous_id.prodMk continuous_const)
              fun _ => ⟨mem_univ _, hy⟩).mul hw).intervalIntegrable _ _).2.symm
        simp_rw [hpart_eq, intervalIntegral.integral_of_le h2πN.le]
        refine tendsto_integral_of_dominated_convergence (bound := fun _ => (∑' n, B0 n) * max Mw 0) ?_ ?_ ?_ ?_
        · intro K
          have hc : Continuous (fun x => ∑ n ∈ Finset.range K, term n (x, y) * w x) :=
            continuousOn_univ.1 (continuousOn_sum' (Finset.range K) fun n _ =>
              (((hterm_cont n).comp_continuous (continuous_id.prodMk continuous_const)
                fun _ => ⟨mem_univ _, hy⟩).mul hw).continuousOn)
          exact hc.aestronglyMeasurable
        · exact integrableOn_const (measure_Ioc_lt_top.ne)
        · intro K
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hwx : |w x| ≤ max Mw 0 := by
            have := (hMw x (Ioc_subset_Icc_self hx)).trans (le_max_left Mw 0)
            rwa [Real.norm_eq_abs] at this
          calc ‖∑ n ∈ Finset.range K, term n (x, y) * w x‖
              ≤ ∑ n ∈ Finset.range K, ‖term n (x, y) * w x‖ := norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.range K, B0 n * max Mw 0 := Finset.sum_le_sum fun n _ => by
                rw [norm_mul, Real.norm_eq_abs]
                exact mul_le_mul (hterm_bd n (x, y) ⟨mem_univ _, hy⟩) hwx (abs_nonneg _)
                  ((norm_nonneg _).trans (hterm_bd n (x, y) ⟨mem_univ _, hy⟩))
            _ = (∑ n ∈ Finset.range K, B0 n) * max Mw 0 := (Finset.sum_mul _ _ _).symm
            _ ≤ (∑' n, B0 n) * max Mw 0 := mul_le_mul_of_nonneg_right
                (hB0_sum.sum_le_tsum _ fun n _ => (norm_nonneg _).trans (hterm_bd n (0, y) ⟨mem_univ _, hy⟩))
                (le_max_right _ _)
        · exact Eventually.of_forall fun x => (hsum_term x).tendsto_sum_nat
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom_sum
        rw [Real.norm_eq_abs]
        calc |∫ x in (0 : ℝ)..(2 * π * N), term n (x, y) * w x|
            ≤ ∫ x in (0 : ℝ)..(2 * π * N), |term n (x, y) * w x| :=
              intervalIntegral.abs_integral_le_integral_abs h2πN.le
          _ ≤ ∫ _ in (0 : ℝ)..(2 * π * N), B0 n * max Mw 0 :=
              intervalIntegral.integral_mono_on h2πN.le
                ((((hterm_cont n).comp_continuous (continuous_id.prodMk continuous_const)
                  fun _ => ⟨mem_univ _, hy⟩).mul hw).abs.intervalIntegrable _ _)
                intervalIntegrable_const fun x hx => by
                  rw [abs_mul]
                  have hwx : |w x| ≤ max Mw 0 := by
                    have := (hMw x hx).trans (le_max_left Mw 0)
                    rwa [Real.norm_eq_abs] at this
                  have htb : |term n (x, y)| ≤ B0 n := by simpa [Real.norm_eq_abs] using hterm_bd n (x, y) ⟨mem_univ _, hy⟩
                  exact mul_le_mul htb hwx (abs_nonneg _) ((abs_nonneg _).trans htb)
          _ = (2 * π * N) * (B0 n * max Mw 0) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact hts_eq.tsum_eq.symm
  have hg_m0 : ∀ y ∈ symE P.lo P.hi, cylMode0 N g y = m0 y := fun y hy => by
    dsimp only [cylMode0]
    have h1 := hg_mode_aux y hy (fun _ => 1) continuous_const
    simp only [mul_one] at h1; rw [h1]
    rw [tsum_eq_single 0]
    · simp only [term, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [h2πN.ne']
    · intro n hn
      simp only [term, hn, ↓reduceIte]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc := PassageAux.integral_cos_int_div N hN (n : ℤ) (by omega)
      have hs := PassageAux.integral_sin_int_div N hN (n : ℤ)
      simp only [Int.cast_natCast] at hc hs
      rw [hc, hs]; ring
  have hg_mC : ∀ k, 1 ≤ k → ∀ y ∈ symE P.lo P.hi, cylModeC N g k y = mC k y := fun k hk y hy => by
    dsimp only [cylModeC]
    rw [hg_mode_aux y hy _ (by fun_prop), tsum_eq_single k]
    · have hk0 : k ≠ 0 := by omega
      simp only [term, hk0, ↓reduceIte]
      have hexp : ∀ x, (mC k y * cos ((k : ℝ) * x / N) + mS k y * sin ((k : ℝ) * x / N)) * cos ((k : ℝ) * x / N) =
          mC k y * (cos ((k : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
          mS k y * (cos ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := fun _ => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        PassageAux.integral_cos_mul_cos N hN k k hk hk, PassageAux.integral_cos_mul_sin N hN k k]
      simp only [↓reduceIte, mul_zero, add_zero]; field_simp [hπN.ne']
    · intro n hnk
      by_cases hn0 : n = 0
      · subst hn0; simp only [term, ↓reduceIte, intervalIntegral.integral_const_mul]
        have hc := PassageAux.integral_cos_int_div N hN (k : ℤ) (by omega)
        simp only [Int.cast_natCast] at hc; rw [hc, mul_zero]
      · simp only [term, hn0, ↓reduceIte]
        have hexp : ∀ x, (mC n y * cos ((n : ℝ) * x / N) + mS n y * sin ((n : ℝ) * x / N)) * cos ((k : ℝ) * x / N) =
            mC n y * (cos ((n : ℝ) * x / N) * cos ((k : ℝ) * x / N)) +
            mS n y * (cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) := fun _ => by ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          PassageAux.integral_cos_mul_cos N hN n k (by omega) hk, PassageAux.integral_cos_mul_sin N hN k n]
        simp [hnk]
  have hg_mS : ∀ k, 1 ≤ k → ∀ y ∈ symE P.lo P.hi, cylModeS N g k y = mS k y := fun k hk y hy => by
    dsimp only [cylModeS]
    rw [hg_mode_aux y hy _ (by fun_prop), tsum_eq_single k]
    · have hk0 : k ≠ 0 := by omega
      simp only [term, hk0, ↓reduceIte]
      have hexp : ∀ x, (mC k y * cos ((k : ℝ) * x / N) + mS k y * sin ((k : ℝ) * x / N)) * sin ((k : ℝ) * x / N) =
          mC k y * (cos ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N)) +
          mS k y * (sin ((k : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := fun _ => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        PassageAux.integral_cos_mul_sin N hN k k, PassageAux.integral_sin_mul_sin N hN k k hk hk]
      simp only [↓reduceIte, mul_zero, zero_add]; field_simp [hπN.ne']
    · intro n hnk
      by_cases hn0 : n = 0
      · subst hn0; simp only [term, ↓reduceIte, intervalIntegral.integral_const_mul]
        have hs := PassageAux.integral_sin_int_div N hN (k : ℤ)
        simp only [Int.cast_natCast] at hs; rw [hs, mul_zero]
      · simp only [term, hn0, ↓reduceIte]
        have hexp : ∀ x, (mC n y * cos ((n : ℝ) * x / N) + mS n y * sin ((n : ℝ) * x / N)) * sin ((k : ℝ) * x / N) =
            mC n y * (cos ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N)) +
            mS n y * (sin ((n : ℝ) * x / N) * sin ((k : ℝ) * x / N)) := fun _ => by ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          PassageAux.integral_cos_mul_sin N hN n k, PassageAux.integral_sin_mul_sin N hN n k (by omega) hk]
        simp [hnk]
  -- Conclude `g - f =ᵐ 0` via `ae_eq_zero_of_cylModes_ae_zero`!
  have hg_int : Integrable g (cylMeas (N : ℝ) P.lo P.hi) := by
    have hmeas : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas]
    have hg_c : ContinuousOn g (Icc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [profile_E_eq_symE] at hg_cont
      exact hg_cont.mono (prod_mono (subset_univ _) subset_rfl)
    exact (hg_c.integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hsub_int : Integrable (fun q => g q - f q) (cylMeas (N : ℝ) P.lo P.hi) := hg_int.sub hf.1
  have hf_int_y : ∀ᵐ y ∂(volume.restrict (symE P.lo P.hi)),
      IntervalIntegrable (fun x => f (x, y)) volume 0 (2 * π * N) := by
    filter_upwards [hf.1.prod_left_ae] with y hy
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN.le]
  have hsub_m0 : cylMode0 N (fun q => g q - f q) =ᵐ[volume.restrict (symE P.lo P.hi)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hf_int_y, hu0_ae,
      H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le _) u₀] with y hy hfy h1 h2
    have hgx : IntervalIntegrable (fun x => g (x, y)) volume 0 (2 * π * N) :=
      ((hg_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ => ⟨mem_univ _, by rw [profile_E_eq_symE]; exact hy⟩)).intervalIntegrable _ _
    dsimp only [cylMode0] at h1 ⊢
    rw [intervalIntegral.integral_sub hgx hfy, mul_sub]
    have hm : (2 * π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g (x, y) = H1D.derivRep P.lo P.hi 2 u₀ 0 y := hg_m0 y hy
    rw [hm, ← h2, h1]; exact sub_self _
  have hsub_mCS : ∀ n : ℕ, 1 ≤ n →
      cylModeC N (fun q => g q - f q) n =ᵐ[volume.restrict (symE P.lo P.hi)] 0 ∧
      cylModeS N (fun q => g q - f q) n =ᵐ[volume.restrict (symE P.lo P.hi)] 0 := fun n hn => by
    have hmode_sub : ∀ (w : ℝ → ℝ) (uw : H1D P.lo P.hi 2)
        (hgw : ∀ y ∈ symE P.lo P.hi, (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), g (x, y) * w x =
          H1D.derivRep P.lo P.hi 2 uw 0 y)
        (hfw : ((H1D.derivL2CLM hlo hlt 2 0 uw : L2E P.lo P.hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE P.lo P.hi)]
          fun y => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * w x)
        (hw : Continuous w),
        (fun y => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (g (x, y) - f (x, y)) * w x) =ᵐ[volume.restrict (symE P.lo P.hi)] 0 := by
      intro w uw hgw hfw hw
      filter_upwards [ae_restrict_mem (measurableSet_symE hlo), hf_int_y, hfw,
        H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le _) uw] with y hy hfy h1 h2
      have hgx : IntervalIntegrable (fun x => g (x, y) * w x) volume 0 (2 * π * N) :=
        (((hg_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => ⟨mem_univ _, by rw [profile_E_eq_symE]; exact hy⟩).mul hw)).intervalIntegrable _ _
      have hfx : IntervalIntegrable (fun x => f (x, y) * w x) volume 0 (2 * π * N) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2πN.le] at hfy ⊢
        obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) (2 * π * N)) hw.continuousOn
        refine (hfy.norm.const_mul (max Mw 0)).mono' (hfy.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mw 0)]
        have hbd : |w x| ≤ max Mw 0 := by
          have := (hMw x (Ioc_subset_Icc_self hx)).trans (le_max_left Mw 0); rwa [Real.norm_eq_abs] at this
        exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      have hsub_fn : (fun x => (g (x, y) - f (x, y)) * w x) = fun x => g (x, y) * w x - f (x, y) * w x :=
        funext fun _ => by ring
      rw [hsub_fn, intervalIntegral.integral_sub hgx hfx, mul_sub, hgw y hy, ← h1, ← h2]
      exact sub_self _
    exact ⟨hmode_sub _ (u n) (hg_mC n hn) (huv_ae n hn).1 (by fun_prop),
           hmode_sub _ (v n) (hg_mS n hn) (huv_ae n hn).2 (by fun_prop)⟩
  have hae0 := ae_eq_zero_of_cylModes_ae_zero hN hlo hlt hsub_int hsub_m0 hsub_mCS
  refine ⟨g, hg_per, hg_cont, fun q hq => by simp [g, hq], ?_⟩
  rw [cylMeasure_eq_cylMeas]
  filter_upwards [hae0] with q hq
  exact sub_eq_zero.1 hq

/-- Uniqueness of continuous periodic cylinder representatives: if `g₁, g₂` are both `PerX N`,
`ContinuousOn (univ ×ˢ P.E)`, and `g₁ =ᵐ[cylMeasure N P] g₂`, then `g₁ = g₂` everywhere on
`univ ×ˢ P.E`. -/
theorem eqOn_of_perX_continuousOn_ae_eq {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hper1 : PerX N g₁) (hper2 : PerX N g₂)
    (hc1 : ContinuousOn g₁ (univ ×ˢ P.E)) (hc2 : ContinuousOn g₂ (univ ×ˢ P.E))
    (hae : g₁ =ᵐ[cylMeasure N P] g₂) :
    EqOn g₁ g₂ (univ ×ˢ P.E) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have h2πN : 0 < 2 * π * N := by positivity
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) (2 * π * N) ×ˢ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)
  have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.union isOpen_Ioo)
  have hU_sub : U ⊆ (univ : Set ℝ) ×ˢ P.E := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    refine ⟨trivial, ?_⟩
    rw [profile_E_eq_union hP]
    exact hy.elim (fun h => Or.inl ⟨h.1.le, h.2.le⟩) (fun h => Or.inr ⟨h.1.le, h.2.le⟩)
  have hmeas_U : cylMeasure N P = volume.restrict U := by
    rw [cylMeasure_eq_cylMeas, cylMeas,
      show volume.restrict (Ioc (0 : ℝ) (2 * π * N)) = volume.restrict (Ioo (0 : ℝ) (2 * π * N))
        from Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      volume_restrict_symE_eq_open hlo, Measure.prod_restrict, Measure.volume_eq_prod]
  -- On the open set `U`, two continuous functions that agree a.e. agree EVERYWHERE on `U`!
  have hEq_U : EqOn g₁ g₂ U := by
    intro q hq
    by_contra hne
    have hdiff_cont : ContinuousOn (fun p => g₁ p - g₂ p) U := (hc1.sub hc2).mono hU_sub
    have hopen_nz : IsOpen {p ∈ U | g₁ p - g₂ p ≠ 0} :=
      hdiff_cont.isOpen_inter_preimage hU_open (isOpen_compl_singleton (x := (0 : ℝ)))
    have hmem : q ∈ {p ∈ U | g₁ p - g₂ p ≠ 0} := ⟨hq, sub_ne_zero.2 hne⟩
    have hpos_meas : 0 < volume {p ∈ U | g₁ p - g₂ p ≠ 0} :=
      hopen_nz.measure_pos volume ⟨q, hmem⟩
    have hae_U : ∀ᵐ p ∂volume, p ∈ U → g₁ p = g₂ p := by
      rwa [EventuallyEq, hmeas_U, ae_restrict_iff' hU_open.measurableSet] at hae
    have hsub_null : {p ∈ U | g₁ p - g₂ p ≠ 0} ⊆ {p | ¬(p ∈ U → g₁ p = g₂ p)} := by
      intro p ⟨hpU, hpnz⟩ h; exact hpnz (sub_eq_zero.2 (h hpU))
    have hzero_meas : volume {p ∈ U | g₁ p - g₂ p ≠ 0} = 0 :=
      measure_mono_null hsub_null hae_U
    exact hpos_meas.ne' hzero_meas
  -- Extend from `U` to its closure `Icc 0 (2πN) ×ˢ P.E` by continuity!
  have hEq_Icc : EqOn g₁ g₂ (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    have hcl : Icc (0 : ℝ) (2 * π * N) ×ˢ P.E ⊆ closure U := by
      have h1 : closure U = closure (Ioo (0 : ℝ) (2 * π * N)) ×ˢ
          (closure (Ioo (-P.hi) (-P.lo)) ∪ closure (Ioo P.lo P.hi)) := by
        rw [closure_prod_eq, closure_union]
      rw [h1, closure_Ioo h2πN.ne, closure_Ioo (by linarith : -P.hi ≠ -P.lo),
        closure_Ioo hlt.ne, ← profile_E_eq_union hP]
    intro q hq
    have hdiff0 : g₁ q - g₂ q = 0 := by
      have hclosed : IsClosed {p ∈ (univ : Set ℝ) ×ˢ P.E | g₁ p - g₂ p = 0} := by
        have hE_cl : IsClosed ((univ : Set ℝ) ×ˢ P.E) := by
          rw [profile_E_eq_union hP]
          exact isClosed_univ.prod (isClosed_Icc.union isClosed_Icc)
        exact (hc1.sub hc2).preimage_isClosed_of_isClosed hE_cl isClosed_singleton
      have hsub : U ⊆ {p ∈ (univ : Set ℝ) ×ˢ P.E | g₁ p - g₂ p = 0} :=
        fun p hp => ⟨hU_sub hp, sub_eq_zero.2 (hEq_U hp)⟩
      exact (closure_minimal hsub hclosed (hcl hq)).2
    exact sub_eq_zero.1 hdiff0
  -- Extend from `Icc 0 (2πN) ×ˢ P.E` to all `univ ×ˢ P.E` by `PerX N`!
  intro q hq
  set x₀ := toIocMod h2πN 0 q.1
  let k : ℤ := -toIocDiv h2πN 0 q.1
  have hk : q.1 = x₀ + (-k : ℤ) * (2 * π * N) := by
    have h1 : x₀ - q.1 = (k : ℝ) * (2 * π * N) := by simp [k, x₀, zsmul_eq_mul]
    push_cast; linarith
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
    have hm := toIocMod_mem_Ioc h2πN 0 q.1
    exact ⟨hm.1.le, by linarith [hm.2]⟩
  have h1 : g₁ q = g₁ (x₀, q.2) := by
    have hp : Function.Periodic (fun t => g₁ (t, q.2)) (2 * π * N) := fun t => hper1 (t, q.2)
    conv_lhs => rw [show q = (q.1, q.2) from rfl, hk]
    exact hp.int_mul (-k) x₀
  have h2 : g₂ q = g₂ (x₀, q.2) := by
    have hp : Function.Periodic (fun t => g₂ (t, q.2)) (2 * π * N) := fun t => hper2 (t, q.2)
    conv_lhs => rw [show q = (q.1, q.2) from rfl, hk]
    exact hp.int_mul (-k) x₀
  rw [h1, h2]
  exact hEq_Icc ⟨hx₀_mem, hq.2⟩

/-- Canonical continuous `2πN`-periodic Sobolev representative on `ℝ × P.E` (vanishing outside
`P.E`), defined for any `f` having an `H^2` bound `∃ A ≥ 0, HmLe N P 2 f A` (and `0` otherwise). -/
def sobolevRep (N : ℕ) (P : Profile) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if h : 1 ≤ N ∧ P.IsStrip ∧ ∃ A : ℝ, 0 ≤ A ∧ HmLe (N : ℝ) P 2 f A then
    (exists_cont_rep_of_hmLe2 h.1 h.2.1 h.2.2.choose_spec.1 h.2.2.choose_spec.2).choose
  else 0

lemma sobolevRep_spec {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P 2 f A) :
    PerX (N : ℝ) (sobolevRep N P f) ∧
    ContinuousOn (sobolevRep N P f) (univ ×ˢ P.E) ∧
    (∀ q : ℝ × ℝ, q.2 ∉ P.E → sobolevRep N P f q = 0) ∧
    sobolevRep N P f =ᵐ[cylMeasure (N : ℝ) P] f := by
  have h : 1 ≤ N ∧ P.IsStrip ∧ ∃ B : ℝ, 0 ≤ B ∧ HmLe (N : ℝ) P 2 f B := ⟨hN, hP, A, hA, hf⟩
  simp only [sobolevRep, h]
  exact (exists_cont_rep_of_hmLe2 h.1 h.2.1 h.2.2.choose_spec.1 h.2.2.choose_spec.2).choose_spec

lemma sobolevRep_eq_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hper : PerX (N : ℝ) f)
    (hcont : ContinuousOn f (univ ×ˢ P.E)) (hf : HmLe (N : ℝ) P 2 f A) :
    EqOn (sobolevRep N P f) f (univ ×ˢ P.E) := by
  obtain ⟨hp, hc, _, hae⟩ := sobolevRep_spec hN hP hA hf
  exact eqOn_of_perX_continuousOn_ae_eq (Nat.cast_pos.2 (by omega)) hP hp hper hc hcont hae

lemma hmLeJ_congr_ae {N : ℝ} {P : Profile} {m J : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hae : f =ᵐ[cylMeasure N P] g) (hf : HmLeJ N P m J f A) : HmLeJ N P m J g A := by
  refine ⟨hf.1.congr hae, ?_⟩
  have hwl : ∀ i j, weakL2 N P i j g = weakL2 N P i j f := fun i j => by
    unfold weakL2
    refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs ?_)
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq; rw [hq]
  have hsq : hmSq N P m J g = hmSq N P m J f := by
    unfold hmSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwl]
  rw [hsq]; exact hf.2

lemma hmLe_mono_order {N : ℝ} {P : Profile} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hf : HmLe N P m₂ f A) : HmLe N P m₁ f A := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  unfold hmSq
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : m₁ + 1 ≤ m₂ + 1)))
  have hi1 : i ≤ m₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : min m₁ (m₁ - i) + 1 ≤ min m₂ (m₂ - i) + 1))

lemma sobolevRep_hmLeJ {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m J : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hf2 : HmLe (N : ℝ) P 2 f A)
    (hf : HmLeJ (N : ℝ) P m J f B) : HmLeJ (N : ℝ) P m J (sobolevRep N P f) B :=
  hmLeJ_congr_ae (sobolevRep_spec hN hP hA hf2).2.2.2.symm hf

lemma sobolevRep_hmLe {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 2 ≤ m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P m f A) :
    HmLe (N : ℝ) P m (sobolevRep N P f) A :=
  sobolevRep_hmLeJ hN hP hA (hmLe_mono_order hm hf) hf

lemma sobolevRep_add {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HmLe (N : ℝ) P 2 f A) (hg : HmLe (N : ℝ) P 2 g B) :
    sobolevRep N P (fun q => f q + g q) = fun q => sobolevRep N P f q + sobolevRep N P g q := by
  have hsum : HmLe (N : ℝ) P 2 (fun q => f q + g q) (A + B) :=
    Nonlinear.HmLe_add hA hB hf hg
  obtain ⟨hp1, hc1, hz1, hae1⟩ := sobolevRep_spec hN hP hA hf
  obtain ⟨hp2, hc2, hz2, hae2⟩ := sobolevRep_spec hN hP hB hg
  obtain ⟨hp3, hc3, hz3, hae3⟩ := sobolevRep_spec hN hP (add_nonneg hA hB) hsum
  have hae_eq : sobolevRep N P (fun q => f q + g q) =ᵐ[cylMeasure (N : ℝ) P]
      fun q => sobolevRep N P f q + sobolevRep N P g q :=
    hae3.trans (hae1.add hae2).symm
  have hon := eqOn_of_perX_continuousOn_ae_eq (Nat.cast_pos.2 (by omega)) hP hp3
    (fun q => by
      change sobolevRep N P f (q.1 + 2 * π * N, q.2) + sobolevRep N P g (q.1 + 2 * π * N, q.2) =
        sobolevRep N P f q + sobolevRep N P g q
      rw [hp1 q, hp2 q]) hc3 (hc1.add hc2) hae_eq
  ext q
  by_cases hq : q.2 ∈ P.E
  · exact hon ⟨trivial, hq⟩
  · rw [hz3 q hq, hz1 q hq, hz2 q hq, add_zero]

lemma sobolevRep_smul {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    (c : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P 2 f A) :
    sobolevRep N P (fun q => c * f q) = fun q => c * sobolevRep N P f q := by
  have hsc : HmLe (N : ℝ) P 2 (fun q => c * f q) (|c| * A) := Nonlinear.HmLe_smul c hf
  obtain ⟨hp1, hc1, hz1, hae1⟩ := sobolevRep_spec hN hP hA hf
  obtain ⟨hp2, hc2, hz2, hae2⟩ := sobolevRep_spec hN hP (mul_nonneg (abs_nonneg c) hA) hsc
  have hae_eq : sobolevRep N P (fun q => c * f q) =ᵐ[cylMeasure (N : ℝ) P]
      fun q => c * sobolevRep N P f q := by
    filter_upwards [hae2, hae1] with q h2 h1
    rw [h2, h1]
  have hon := eqOn_of_perX_continuousOn_ae_eq (Nat.cast_pos.2 (by omega)) hP hp2
    (fun q => by show c * sobolevRep N P f (q.1 + 2 * π * N, q.2) = c * sobolevRep N P f q; rw [hp1 q])
    hc2 (continuousOn_const.mul hc1) hae_eq
  ext q
  by_cases hq : q.2 ∈ P.E
  · exact hon ⟨trivial, hq⟩
  · rw [hz2 q hq, hz1 q hq, mul_zero]

/-- `sobolevRep` automatically has `CmLe P k` regularity (`C_k * A`, period-uniform!) when `f ∈ H^{k+2}`. -/
theorem sobolevRep_cmLe {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ),
      1 ≤ N → 0 ≤ A → HmLe (N : ℝ) P (k + 2) f A →
      CmLe P k (sobolevRep N P f) (C * A) := by
  obtain ⟨C, hC, hsob⟩ := cyl_sobolev_Ck_embedding hP.lo_pos hP.lo_lt_hi k
  refine ⟨C, hC, fun N f A hN hA hf => ?_⟩
  obtain ⟨hper, hcont, _, _⟩ := sobolevRep_spec hN hP hA (hmLe_mono_order (by omega : 2 ≤ k + 2) hf)
  have hhm_rep := sobolevRep_hmLe hN hP (by omega : 2 ≤ k + 2) hA hf
  rw [hmLe_eq_raw] at hhm_rep
  have hcont' : ContinuousOn (sobolevRep N P f) (univ ×ˢ symE P.lo P.hi) := by
    rwa [← profile_E_eq_symE]
  obtain ⟨hcd, hbd⟩ := hsob N (sobolevRep N P f) A hN hA hper hcont' hhm_rep
  rw [← profile_E_eq_symE] at hcd hbd
  exact ⟨hcd, hbd⟩

/-- In particular, for `m ≥ 3`, `sobolevRep N P f` is `ContDiffOn ℝ 1` on `univ ×ˢ P.E`. -/
lemma sobolevRep_contDiffOn_one {N m : ℕ} (hN : 1 ≤ N) (hm : 3 ≤ m) {P : Profile} (hP : P.IsStrip)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P m f A) :
    ContDiffOn ℝ 1 (sobolevRep N P f) (univ ×ˢ P.E) := by
  obtain ⟨_, _, hcm⟩ := sobolevRep_cmLe hP 1
  exact (hcm N f A hN hA (hmLe_mono_order hm hf)).1

/-! ### 6. Finite Fourier truncation `fourierTrunc` (`ContDiffOn ℝ (m - 1)` for `ZeroExt`!) -/

/-- `K`-th finite horizontal Fourier truncation of `f` (applied to its canonical `sobolevRep`). -/
def fourierTrunc (N : ℕ) (P : Profile) (K : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  cylProj N (Iic K) (sobolevRep N P f)

/-- Full properties of `fourierTrunc N P K f` for any `f` with `HmLe (N : ℝ) P m f A` (`m ≥ 2`):
1. `PerX (N : ℝ)`;
2. `ContDiffOn ℝ (m - 1 : ℕ)` on `univ ×ˢ P.E` (crucial for `ZeroExt P m (P.p * fourierTrunc)`!);
3. `HmLe (N : ℝ) P m (fourierTrunc N P K f) (((m + 1 : ℕ) : ℝ) * A)`;
4. `HmLe (N : ℝ) P 0 (fun q => fourierTrunc N P K f q - f q) ((N : ℝ) / ((K : ℝ) + 1) * A)`. -/
theorem fourierTrunc_props {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {P : Profile} (hP : P.IsStrip)
    (K : ℕ) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : HmLe (N : ℝ) P m f A) :
    PerX (N : ℝ) (fourierTrunc N P K f) ∧
    ContDiffOn ℝ (m - 1 : ℕ) (fourierTrunc N P K f) (univ ×ˢ P.E) ∧
    HmLe (N : ℝ) P m (fourierTrunc N P K f) (((m + 1 : ℕ) : ℝ) * A) ∧
    HmLe (N : ℝ) P 0 (fun q => fourierTrunc N P K f q - f q) ((N : ℝ) / ((K : ℝ) + 1) * A) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπN : (0 : ℝ) < π * N := by positivity
  have h2πN : (0 : ℝ) < 2 * π * N := by positivity
  set g := sobolevRep N P f
  obtain ⟨hg_per, hg_cont, _, hg_ae⟩ := sobolevRep_spec hN hP hA (hmLe_mono_order hm hf)
  have hg_hm : HmLe (N : ℝ) P m g A := sobolevRep_hmLe hN hP hm hA hf
  have hg_cont' : ContinuousOn g (univ ×ˢ symE P.lo P.hi) := by rwa [← profile_E_eq_symE]
  have hg_hm' : HmLeRaw (N : ℝ) P.lo P.hi m g A := by rwa [← hmLe_eq_raw]
  obtain ⟨hper, hcont_ft, hsplit, hcontr, _⟩ :=
    cylProj_properties hlo hlt hN hm (Iic K) hA hg_per hg_cont' hg_hm'
  obtain ⟨u₀, u, v, _, hu0_pt, huv_info, hi0_bd, hi1_bd⟩ :=
    exists_H1D_modes_of_hmLeJ hN hlo hlt hA hg_cont' hg_hm'
  -- Step 1: `fourierTrunc` equals a FINITE sum of `H1D` mode terms on `univ ×ˢ symE P.lo P.hi`,
  -- each of which is `ContDiffOn ℝ (m - 1)` on both branches!
  let modeTerm : ℕ → ℝ × ℝ → ℝ := fun n q =>
    if n = 0 then H1D.derivRep P.lo P.hi (min m m) u₀ 0 q.2
    else H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
         H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)
  have hft_eq_fin : EqOn (fourierTrunc N P K f)
      (fun q => ∑ n ∈ Finset.range (K + 1), modeTerm n q) (univ ×ˢ symE P.lo P.hi) := fun q hq => by
    dsimp only [fourierTrunc, cylProj]
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnK : n ∈ Iic K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      simp only [hnK, ↓reduceIte, modeTerm]
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte]; exact (hu0_pt (by omega) q.2 hq.2).symm
      · simp only [hn0, ↓reduceIte]
        obtain ⟨hc, hs⟩ := (huv_info n (by omega)).2.2 (by omega) q.2 hq.2
        rw [hc, hs]
    · intro n hn
      have hnot : n ∉ Iic K := by
        simp only [Finset.mem_range, not_lt] at hn
        simp only [mem_Iic, not_le]; omega
      simp [hnot]
  have hcd_ft : ContDiffOn ℝ (m - 1 : ℕ) (fourierTrunc N P K f) (univ ×ˢ P.E) := by
    have hcos_cd : ∀ n : ℕ, ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => cos ((n : ℝ) * p.1 / N)) univ := fun n =>
      ((Real.contDiff_cos.comp (((contDiff_const (c := (n : ℝ))).mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn
    have hsin_cd : ∀ n : ℕ, ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ => sin ((n : ℝ) * p.1 / N)) univ := fun n =>
      ((Real.contDiff_sin.comp (((contDiff_const (c := (n : ℝ))).mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top)).contDiffOn
    have hu0_br := H1D_contDiffOn_derivRep_branches hlo hlt (min m m) u₀ (m - 1) 0 (by omega)
    have hpos : ContDiffOn ℝ (m - 1 : ℕ) (fun q => ∑ n ∈ Finset.range (K + 1), modeTerm n q)
        (univ ×ˢ Icc P.lo P.hi) := by
      refine ContDiffOn.sum fun n _ => ?_
      dsimp only [modeTerm]; by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact hu0_br.1.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
      · simp only [hn, ↓reduceIte]
        have hub := H1D_contDiffOn_derivRep_branches hlo hlt (min m m) (u n) (m - 1) 0 (by omega)
        have hvb := H1D_contDiffOn_derivRep_branches hlo hlt (min m m) (v n) (m - 1) 0 (by omega)
        exact ((hub.1.1.comp (contDiff_snd.contDiffOn (s := (univ : Set ℝ) ×ˢ Icc P.lo P.hi)) fun p hp => hp.2).mul
            ((hcos_cd n).mono (subset_univ _))).add
          ((hvb.1.1.comp (contDiff_snd.contDiffOn (s := (univ : Set ℝ) ×ˢ Icc P.lo P.hi)) fun p hp => hp.2).mul
            ((hsin_cd n).mono (subset_univ _)))
    have hneg : ContDiffOn ℝ (m - 1 : ℕ) (fun q => ∑ n ∈ Finset.range (K + 1), modeTerm n q)
        (univ ×ˢ Icc (-P.hi) (-P.lo)) := by
      refine ContDiffOn.sum fun n _ => ?_
      dsimp only [modeTerm]; by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]; exact hu0_br.2.1.comp contDiff_snd.contDiffOn fun p hp => hp.2
      · simp only [hn, ↓reduceIte]
        have hub := H1D_contDiffOn_derivRep_branches hlo hlt (min m m) (u n) (m - 1) 0 (by omega)
        have hvb := H1D_contDiffOn_derivRep_branches hlo hlt (min m m) (v n) (m - 1) 0 (by omega)
        exact ((hub.2.1.comp (contDiff_snd.contDiffOn (s := (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo))) fun p hp => hp.2).mul
            ((hcos_cd n).mono (subset_univ _))).add
          ((hvb.2.1.comp (contDiff_snd.contDiffOn (s := (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo))) fun p hp => hp.2).mul
            ((hsin_cd n).mono (subset_univ _)))
    rw [profile_E_eq_symE]
    exact (contDiffOn_symE_of_branches hlo hpos hneg).1.congr hft_eq_fin
  -- Step 2: `HmLe N P m (fourierTrunc N P K f) ((m + 1) * A)` from `hcontr`!
  have hft_int : Integrable (fourierTrunc N P K f) (cylMeasure (N : ℝ) P) := by
    rw [cylMeasure_eq_cylMeas, cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hcont_ft.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hft_hm : HmLe (N : ℝ) P m (fourierTrunc N P K f) (((m + 1 : ℕ) : ℝ) * A) := by
    refine ⟨hft_int, ?_⟩
    rw [hmSq_eq_raw]
    unfold hmSqRaw
    have hinner : ∀ i ∈ Finset.range (m + 1),
        ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw (N : ℝ) P.lo P.hi i j (fourierTrunc N P K f) ^ 2 ≤
          ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (A ^ 2) := fun i hi => by
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      calc ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw (N : ℝ) P.lo P.hi i j (fourierTrunc N P K f) ^ 2
          ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal (A ^ 2) :=
            Finset.sum_le_sum fun j hj => by
              have hjm : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
              have hle : weakL2Raw (N : ℝ) P.lo P.hi i j (fourierTrunc N P K f) ≤ ENNReal.ofReal A :=
                hcontr i j (by omega)
              calc weakL2Raw (N : ℝ) P.lo P.hi i j (fourierTrunc N P K f) ^ 2
                  ≤ ENNReal.ofReal A ^ 2 := by gcongr
                _ = ENNReal.ofReal (A ^ 2) := by rw [sq, sq, ENNReal.ofReal_mul hA]
        _ = ((min m (m - i) + 1 : ℕ) : ENNReal) * ENNReal.ofReal (A ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (A ^ 2) := by
            gcongr; exact Nat.min_le_left m (m - i)
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
            weakL2Raw (N : ℝ) P.lo P.hi i j (fourierTrunc N P K f) ^ 2
        ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (A ^ 2) :=
          Finset.sum_le_sum hinner
      _ = ((m + 1 : ℕ) : ENNReal) * (((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (A ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) * A) ^ 2) := by
          rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), sq (((m + 1 : ℕ) : ℝ)),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
  -- Step 3: `L²` tail bound `HmLe N P 0 (fourierTrunc K f - f) (N / (K + 1) * A)`!
  have htail_hm0 : HmLe (N : ℝ) P 0 (fun q => fourierTrunc N P K f q - f q)
      ((N : ℝ) / ((K : ℝ) + 1) * A) := by
    -- `fourierTrunc K f - g = -cylProj N (Iic K)ᶜ g` on `univ ×ˢ P.E`, hence `=ᵐ` to `fourierTrunc K f - f`!
    set tail := cylProj N (Iic K)ᶜ g
    obtain ⟨_, hcont_tail, _, _, _⟩ := cylProj_properties hlo hlt hN hm (Iic K)ᶜ hA hg_per hg_cont' hg_hm'
    have hae_tail : (fun q => -tail q) =ᵐ[cylMeasure (N : ℝ) P] fun q => fourierTrunc N P K f q - f q := by
      have hmeas : cylMeasure (N : ℝ) P = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
        rw [cylMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [hg_ae, by rw [hmeas]; exact ae_restrict_mem (measurableSet_Ioc.prod (by
        rw [profile_E_eq_symE]; exact measurableSet_symE hlo))] with q hqg hqmem
      have hsp := hsplit q ⟨mem_univ _, by rw [← profile_E_eq_symE]; exact hqmem.2⟩
      change fourierTrunc N P K f q + tail q = g q at hsp
      linarith
    suffices htail_bound : HmLe (N : ℝ) P 0 tail ((N : ℝ) / ((K : ℝ) + 1) * A) by
      have hneg := Nonlinear.HmLe_smul (-1) htail_bound
      have hrew : (fun q => (-1 : ℝ) * tail q) = fun q => -tail q := funext fun _ => by ring
      rw [hrew, abs_neg, abs_one, one_mul] at hneg
      exact hmLeJ_congr_ae hae_tail hneg
    -- Compute `∫ tail² ≤ (N / (K+1) * A)²` via partial sums `S_M` + Parseval!
    have htail_int : Integrable tail (cylMeasure (N : ℝ) P) := by
      rw [cylMeasure_eq_cylMeas, cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hcont_tail.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    have htail_sq_int : Integrable (fun q => tail q ^ 2) (cylMeas (N : ℝ) P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (((hcont_tail.pow 2).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    -- Bound `∫ tail²` using the partial sums `SM M q := ∑ n ∈ Icc (K+1) M, modeTerm n q`
    set c1 : ℝ := (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) + √(P.hi - P.lo)
    have hc1_pos : 0 < c1 := by have : 0 < P.hi - P.lo := sub_pos.2 hlt; positivity
    let B0 : ℕ → ℝ := fun n =>
      if n = 0 then c1 * (‖H1D.derivL2CLM hlo hlt (min m m) 0 u₀‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 u₀‖)
      else c1 * ((‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖) +
                 (‖H1D.derivL2CLM hlo hlt (min m m) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 (v n)‖))
    have hB0_sum : Summable B0 := by
      have hpart : ∀ j : ℕ, j ≤ 1 →
          Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖) := fun j hj => by
        obtain ⟨hs0, hle0⟩ := hi0_bd j (by omega)
        obtain ⟨hs1, hle1⟩ := hi1_bd 1 j le_rfl (by omega) (by omega)
        have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 := by positivity
        have hw := (weighted_l1_of_weighted_l2 hN 0 hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          (by simpa using hs0) (by simpa using hs1)
          (by simpa using (show (π * N) * _ ≤ A ^ 2 by linarith))
          (by simpa using hle1)).1
        simpa using hw
      have htail_s : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n := by
        have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n) =
            fun n => c1 * ((if n = 0 then (0 : ℝ) else
              ‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖) +
              (if n = 0 then (0 : ℝ) else
              ‖H1D.derivL2CLM hlo hlt (min m m) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 (v n)‖)) := by
          ext n; dsimp only [B0]; split_ifs <;> ring
        rw [heq]; exact ((hpart 0 (by omega)).add (hpart 1 (by omega))).mul_left c1
      have h0 : Summable fun n : ℕ => if n = 0 then B0 0 else 0 :=
        summable_of_ne_finset_zero (s := {0}) fun n hn => by
          have hn0 : n ≠ 0 := by simpa using hn
          simp [hn0]
      exact (h0.add htail_s).congr fun n => by by_cases hn : n = 0 <;> simp [hn]
    have hmode_bd : ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi, ‖modeTerm n q‖ ≤ B0 n := fun n q hq => by
      rw [Real.norm_eq_abs]; dsimp only [modeTerm, B0]
      have hcL : 0 ≤ (P.hi - P.lo)⁻¹ * √(P.hi - P.lo) := by have : 0 < P.hi - P.lo := sub_pos.2 hlt; positivity
      have hsL : 0 ≤ √(P.hi - P.lo) := Real.sqrt_nonneg _
      by_cases hn : n = 0
      · subst hn; simp only [↓reduceIte]
        have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) u₀ (r := 0) (by omega) hq.2
        have ha := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 u₀)
        have hb := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 u₀)
        dsimp only [c1]; nlinarith
      · simp only [hn, ↓reduceIte]
        have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) (u n) (r := 0) (by omega) hq.2
        have h2 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) (v n) (r := 0) (by omega) hq.2
        have htri : |H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
            H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)| ≤
            |H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2| + |H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2| := by
          calc _ ≤ |H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N)| +
                |H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
            _ ≤ |H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2| * 1 +
                |H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2| * 1 := by
                gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = _ := by ring
        have ha1 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 (u n))
        have hb1 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 (u n))
        have ha2 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 (v n))
        have hb2 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 (v n))
        dsimp only [c1]; nlinarith
    let SM : ℕ → ℝ × ℝ → ℝ := fun M q =>
      ∑ n ∈ Finset.range M, if n ∈ (Iic K)ᶜ then modeTerm n q else 0
    have hSM_tendsto : ∀ q ∈ (univ : Set ℝ) ×ˢ symE P.lo P.hi,
        Tendsto (fun M => SM M q ^ 2) atTop (𝓝 (tail q ^ 2)) := fun q hq => by
      have hterm_eq : ∀ n, (if n ∈ (Iic K)ᶜ then modeTerm n q else 0) =
          if n ∈ (Iic K)ᶜ then (if n = 0 then cylMode0 N g q.2
            else cylModeC N g n q.2 * cos ((n : ℝ) * q.1 / N) +
                 cylModeS N g n q.2 * sin ((n : ℝ) * q.1 / N)) else 0 := fun n => by
        dsimp only [modeTerm]
        split_ifs with h1 h2
        · exact hu0_pt (by omega) q.2 hq.2
        · obtain ⟨hc, hs⟩ := (huv_info n (by omega)).2.2 (by omega) q.2 hq.2; rw [hc, hs]
        · rfl
      have hsum : Summable fun n => if n ∈ (Iic K)ᶜ then modeTerm n q else 0 :=
        Summable.of_norm_bounded hB0_sum fun n => by
          split_ifs
          · exact hmode_bd n q hq
          · rw [norm_zero]; exact (norm_nonneg _).trans (hmode_bd n q hq)
      have hlim : Tendsto (fun M => SM M q) atTop (𝓝 (tail q)) := by
        have htail_eq : tail q = ∑' n, if n ∈ (Iic K)ᶜ then modeTerm n q else 0 := by
          dsimp only [tail, cylProj]; exact tsum_congr fun n => by convert (hterm_eq n).symm
        rw [htail_eq]; exact hsum.hasSum.tendsto_sum_nat
      exact hlim.pow 2
    have hSM_sq_le : ∀ M : ℕ, (∫ q, SM M q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) ≤
        ((N : ℝ) / ((K : ℝ) + 1) * A) ^ 2 := fun M => by
      let Ap : Finset ℕ := (Finset.range M).filter (fun n => K < n)
      have hSM_eq_Ap : ∀ q, SM M q = ∑ n ∈ Ap,
          (H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
           H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)) := fun q => by
        dsimp only [SM, Ap]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext n; simp) fun n hn => ?_
        have hn1 : K < n := (Finset.mem_filter.1 hn).2
        simp only [modeTerm, show n ≠ 0 by omega, ↓reduceIte]
      have hSM_cont : ContinuousOn (SM M) (univ ×ˢ symE P.lo P.hi) := by
        have heq_fn : SM M = fun q => ∑ n ∈ Ap,
            (H1D.derivRep P.lo P.hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
             H1D.derivRep P.lo P.hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)) := funext hSM_eq_Ap
        rw [heq_fn]
        refine continuousOn_sum' Ap fun n _ => ?_
        have hC := (H1D.derivRep_continuousOn hlo hlt (min m m) (u n) 0 (by omega)).comp
          (continuous_snd.continuousOn (s := (univ : Set ℝ) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
        have hS := (H1D.derivRep_continuousOn hlo hlt (min m m) (v n) 0 (by omega)).comp
          (continuous_snd.continuousOn (s := (univ : Set ℝ) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
        exact (hC.mul (by fun_prop : Continuous _).continuousOn).add
          (hS.mul (by fun_prop : Continuous _).continuousOn)
      have hSM_sq_int : Integrable (fun q => SM M q ^ 2) (cylMeas (N : ℝ) P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (((hSM_cont.pow 2).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [cylMeas, integral_prod_symm _ hSM_sq_int]
      have hx_eq : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), SM M (x, y) ^ 2) =
          (π * N) * ∑ n ∈ Ap,
            (H1D.derivRep P.lo P.hi (min m m) (u n) 0 y ^ 2 +
             H1D.derivRep P.lo P.hi (min m m) (v n) 0 y ^ 2) := fun y => by
        rw [← intervalIntegral.integral_of_le h2πN.le]
        simp_rw [hSM_eq_Ap]
        exact PassageAux.integral_sq_trigSum N hN Ap (fun n hn => by have := (Finset.mem_filter.1 hn).2; omega)
          (fun n => H1D.derivRep P.lo P.hi (min m m) (u n) 0 y)
          (fun n => H1D.derivRep P.lo P.hi (min m m) (v n) 0 y)
      simp_rw [hx_eq]
      have hnorm_sq : ∀ (uw : H1D P.lo P.hi (min m m)),
          (∫ y in symE P.lo P.hi, H1D.derivRep P.lo P.hi (min m m) uw 0 y ^ 2) =
            ‖H1D.derivL2CLM hlo hlt (min m m) 0 uw‖ ^ 2 := fun uw => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [H1D.derivL2CLM_coeFn hlo hlt (min m m) 0 (Nat.zero_le _) uw] with y hy
        change _ = ⟪((H1D.derivL2CLM hlo hlt (min m m) 0 uw : L2E P.lo P.hi) : ℝ → ℝ) y,
          ((H1D.derivL2CLM hlo hlt (min m m) 0 uw : L2E P.lo P.hi) : ℝ → ℝ) y⟫
        rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hint_term : ∀ n ∈ Ap, IntegrableOn (fun y =>
          H1D.derivRep P.lo P.hi (min m m) (u n) 0 y ^ 2 +
          H1D.derivRep P.lo P.hi (min m m) (v n) 0 y ^ 2) (symE P.lo P.hi) volume := fun n _ =>
        (((H1D.derivRep_continuousOn hlo hlt (min m m) (u n) 0 (by omega)).pow 2).add
          ((H1D.derivRep_continuousOn hlo hlt (min m m) (v n) 0 (by omega)).pow 2)).integrableOn_compact
          (isCompact_symE hlo)
      rw [integral_const_mul, (integrable_sum_and_eq Ap hint_term).2]
      have hsum_eq : ∑ n ∈ Ap, ∫ y in symE P.lo P.hi,
            (H1D.derivRep P.lo P.hi (min m m) (u n) 0 y ^ 2 +
             H1D.derivRep P.lo P.hi (min m m) (v n) 0 y ^ 2) =
          ∑ n ∈ Ap, (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ => by
          have hu_int : IntegrableOn (fun y => H1D.derivRep P.lo P.hi (min m m) (u n) 0 y ^ 2) (symE P.lo P.hi) volume :=
            ((H1D.derivRep_continuousOn hlo hlt (min m m) (u n) 0 (by omega)).pow 2).integrableOn_compact (isCompact_symE hlo)
          have hv_int : IntegrableOn (fun y => H1D.derivRep P.lo P.hi (min m m) (v n) 0 y ^ 2) (symE P.lo P.hi) volume :=
            ((H1D.derivRep_continuousOn hlo hlt (min m m) (v n) 0 (by omega)).pow 2).integrableOn_compact (isCompact_symE hlo)
          rw [integral_add hu_int hv_int, hnorm_sq, hnorm_sq]
      rw [hsum_eq]
      obtain ⟨hs1, hle1⟩ := hi1_bd 1 0 le_rfl (by omega) (by omega)
      have hstep : ∑ n ∈ Ap, (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
            ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2) ≤
          ((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ∑ n ∈ Ap, (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * 1) *
            (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hnK : K + 1 ≤ n := (Finset.mem_filter.1 hn).2
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte, mul_one]
        have h1 : (1 : ℝ) ≤ ((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ((n : ℝ) / N) ^ 2 := by
          have hK_le : ((K : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnK
          have hcalc : ((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ((n : ℝ) / N) ^ 2 = ((n : ℝ) / ((K : ℝ) + 1)) ^ 2 := by
            field_simp [hNpos.ne']
          rw [hcalc]
          have hge1 : (1 : ℝ) ≤ (n : ℝ) / ((K : ℝ) + 1) := by rw [one_le_div (by positivity)]; exact hK_le
          nlinarith
        nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖,
          sq_nonneg ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖]
      have hle_ts := hs1.sum_le_tsum Ap fun n _ => by split_ifs <;> positivity
      calc (π * N) * ∑ n ∈ Ap, (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
              ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2)
          ≤ (π * N) * (((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ∑ n ∈ Ap, (if n = 0 then (0 : ℝ) else
              ((n : ℝ) / N) ^ (2 * 1) * (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hstep hπN.le
        _ ≤ (π * N) * (((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ∑' n : ℕ, if n = 0 then (0 : ℝ) else
              ((n : ℝ) / N) ^ (2 * 1) * (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2)) := by gcongr
        _ = ((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * ((π * N) * ∑' n : ℕ, if n = 0 then (0 : ℝ) else
              ((n : ℝ) / N) ^ (2 * 1) * (‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ ^ 2 +
                ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖ ^ 2)) := by ring
        _ ≤ ((N : ℝ) / ((K : ℝ) + 1)) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
        _ = ((N : ℝ) / ((K : ℝ) + 1) * A) ^ 2 := (mul_pow _ _ _).symm
    have htail_L2_le : (∫ q, tail q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) ≤
        ((N : ℝ) / ((K : ℝ) + 1) * A) ^ 2 := by
      have : IsFiniteMeasure (cylMeas (N : ℝ) P.lo P.hi) := isFiniteMeasure_cylMeas hlo
      have hmeas : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hlim : Tendsto (fun M => ∫ q, SM M q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi)) atTop
          (𝓝 (∫ q, tail q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi))) := by
        refine tendsto_integral_of_dominated_convergence (bound := fun _ => (∑' n, B0 n) ^ 2) ?_ ?_ ?_ ?_
        · intro M
          rw [hmeas]
          have hSM_cont : ContinuousOn (fun q => SM M q ^ 2) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
            refine (continuousOn_sum' (Finset.range M) fun n _ => ?_).pow 2
            by_cases hnK : n ∈ (Iic K)ᶜ
            · simp only [hnK, ↓reduceIte, modeTerm]
              by_cases hn0 : n = 0
              · simp only [hn0, ↓reduceIte]
                exact (H1D.derivRep_continuousOn hlo hlt (min m m) u₀ 0 (by omega)).comp
                  (continuous_snd.continuousOn (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
              · simp only [hn0, ↓reduceIte]
                have hC := (H1D.derivRep_continuousOn hlo hlt (min m m) (u n) 0 (by omega)).comp
                  (continuous_snd.continuousOn (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
                have hS := (H1D.derivRep_continuousOn hlo hlt (min m m) (v n) 0 (by omega)).comp
                  (continuous_snd.continuousOn (s := Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)) fun p hp => hp.2
                exact (hC.mul (by fun_prop : Continuous _).continuousOn).add
                  (hS.mul (by fun_prop : Continuous _).continuousOn)
            · simp only [hnK, ↓reduceIte]; exact continuousOn_const
          exact hSM_cont.aestronglyMeasurable (measurableSet_Ioc.prod (measurableSet_symE hlo))
        · exact integrable_const _
        · intro M
          rw [hmeas]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |SM M q| ≤ ∑' n, B0 n := by
            calc |SM M q| ≤ ∑ n ∈ Finset.range M, |if n ∈ (Iic K)ᶜ then modeTerm n q else 0| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ n ∈ Finset.range M, B0 n := Finset.sum_le_sum fun n _ => by
                  split_ifs
                  · simpa [Real.norm_eq_abs] using hmode_bd n q ⟨mem_univ _, hq.2⟩
                  · rw [abs_zero]; exact (norm_nonneg _).trans (hmode_bd n q ⟨mem_univ _, hq.2⟩)
              _ ≤ ∑' n, B0 n := hB0_sum.sum_le_tsum _ fun n _ => (norm_nonneg _).trans (hmode_bd n q ⟨mem_univ _, hq.2⟩)
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at hsq
        · rw [hmeas]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
          exact hSM_tendsto q ⟨mem_univ _, hq.2⟩
      exact le_of_tendsto hlim (Eventually.of_forall hSM_sq_le)
    -- Convert `∫ tail² ≤ B²` to `HmLe N P 0 tail B` via `weakL2Raw_le_of_hasWeakDxy`!
    refine ⟨htail_int, ?_⟩
    rw [hmSq_eq_raw]
    simp only [hmSqRaw, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
    have htail_lp : MemLp tail 2 (cylMeas (N : ℝ) P.lo P.hi) := by
      have hmeas : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      refine (memLp_two_iff_integrable_sq ?_).2 htail_sq_int
      rw [hmeas]
      exact (hcont_tail.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    have hhas : HasWeakDxy (N : ℝ) P.lo P.hi 0 0 tail (htail_lp.toLp tail) := fun ψ _ => by
      simp only [dxyRaw_zero_zero, add_zero, pow_zero, one_mul]
      refine integral_congr_ae ?_
      filter_upwards [htail_lp.coeFn_toLp] with q hq; rw [hq]
    have hw_le := weakL2Raw_le_of_hasWeakDxy hlo hhas
    have hnorm_sq : ‖htail_lp.toLp tail‖ ^ 2 ≤ ((N : ℝ) / ((K : ℝ) + 1) * A) ^ 2 := by
      have heq : ‖htail_lp.toLp tail‖ ^ 2 = ∫ q, tail q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [htail_lp.coeFn_toLp] with q hq
        change ⟪(htail_lp.toLp tail : ℝ × ℝ → ℝ) q, (htail_lp.toLp tail : ℝ × ℝ → ℝ) q⟫ = tail q ^ 2
        rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [heq]; exact htail_L2_le
    calc weakL2Raw (N : ℝ) P.lo P.hi 0 0 tail ^ 2
        ≤ ENNReal.ofReal ‖htail_lp.toLp tail‖ ^ 2 := by gcongr
      _ = ENNReal.ofReal (‖htail_lp.toLp tail‖ ^ 2) := by rw [sq, sq, ENNReal.ofReal_mul (norm_nonneg _)]
      _ ≤ ENNReal.ofReal (((N : ℝ) / ((K : ℝ) + 1) * A) ^ 2) := ENNReal.ofReal_le_ofReal hnorm_sq
  exact ⟨hper, hcd_ft, hft_hm, htail_hm0⟩

end SQG.NonlinClose
