/-
`sqg.tex`, Section 13.1 (`RefData.Tendsto` and `RefData.OK.res_src.meas` for `full_graph`):
Quantitative `C^m` Lipschitz/continuity bounds for `(λ, Z) ↦ graphVel ϱ k P λ Z` (both cut-off
`k = some d` and full `k = none`), plus continuity in time `s ↦ graphVel ϱ (some d) P (lam s) (Z s) p`.

All results here are **100% unconditional** (0 `sorry`s, strictly `[propext, Classical.choice, Quot.sound]`).
-/
import Sqg.Strip.RefClose.RefResidual

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.RefClose

open SQG.NearPot SQG.Legendre SQG.SmoothVel

/-! ### 0. Local kernel measurability and envelope helpers -/

private lemma measurable_rad_vc : Measurable rad :=
  (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable

private lemma measurable_unitDir_vc : Measurable unitDir := by
  unfold unitDir
  exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
    (Complex.continuous_ofReal.measurable.comp measurable_rad_vc)

private lemma measurable_K1_vc (n : ℕ) : Measurable (K1 n) := by
  unfold K1 Lpoly
  refine (measurable_rad_vc.inv.pow_const (n + 1)).mul ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact Complex.continuous_re.measurable.comp
    ((measurable_unitDir_vc.pow_const j).mul
      ((Complex.continuous_conj.measurable.comp measurable_unitDir_vc).pow_const (n - j)))

private lemma measurable_K2_vc (n : ℕ) : Measurable (K2 n) := by
  unfold K2
  have hconj : Measurable (fun z => starRingEnd ℂ (unitDir z)) :=
    Complex.continuous_conj.measurable.comp measurable_unitDir_vc
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  have ht1 : Measurable (fun z => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
      (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) :=
    (((measurable_const.mul measurable_fst).mul (measurable_rad_vc.inv.pow_const (n + 3))).mul
      (Complex.continuous_re.measurable.comp ((measurable_unitDir_vc.pow_const j).mul (hconj.pow_const (n - j)))))
  have ht2 : Measurable (fun z => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact measurable_const
    · simp only [hj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad_vc.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir_vc.pow_const (j - 1))).mul (hconj.pow_const (n - j))))
  have ht3 : Measurable (fun z => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) := by
    by_cases hnj0 : n - j = 0
    · simp only [hnj0, ↓reduceIte]; exact measurable_const
    · simp only [hnj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad_vc.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir_vc.pow_const j)).mul (hconj.pow_const (n - j - 1))))
  exact (ht1.add ht2).add ht3

private lemma rad_pow_min_le_env_vc {n : ℕ} {z : ℝ × ℝ} (hne : z ≠ (0, 0)) :
    (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
      (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
  have hr_pos : 0 < rad z := rad_pos hne
  by_cases h1 : rad z ≤ 1
  · simp only [h1, ↓reduceIte, min_eq_right h1]
    have heq : (rad z)⁻¹ ^ (n + 2) * (rad z) ^ (n + 1) = (rad z)⁻¹ := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
    rw [heq]
  · push Not at h1
    simp only [not_le.2 h1, ↓reduceIte, min_eq_left h1.le, one_pow, mul_one]
    have hinv_le : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    have hpow_le : (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (inv_nonneg.2 hr_pos.le) hinv_le (by omega)
    by_cases hx1 : |z.1| ≤ 1
    · simp only [hx1, ↓reduceIte]
      exact hpow_le.trans (pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv_le)
    · push Not at hx1
      simp only [not_le.2 hx1, ↓reduceIte]
      have hx_pos : 0 < |z.1| := by linarith
      have hx_le_r : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hinv2 : (rad z)⁻¹ ^ 2 ≤ (|z.1| ^ 2)⁻¹ := by
        rw [inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hx_pos) (pow_le_pow_left₀ hx_pos.le hx_le_r 2)
      exact hpow_le.trans hinv2

private lemma bump_zero_of_one_le (ϱ : GevreyBump) {x : ℝ} (hx : 1 ≤ |x|) : ϱ.toFun x = 0 := by
  obtain ⟨r, hr, h0⟩ := ϱ.support
  exact h0 x (by linarith)

private lemma deriv_bump_rad_le_vc (ϱ : GevreyBump) {Mϱ' : ℝ}
    (hMϱ' : ∀ s, |deriv ϱ.toFun s| ≤ Mϱ') {hi d : ℝ} (hhi : 0 < hi) (hd : 4 * (hi + 1) ≤ d)
    (n : ℕ) (z : ℝ × ℝ) :
    |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
      if |z.1| < d / 2 then 0 else Mϱ' * (|z.1| ^ 2)⁻¹ := by
  have hd_pos : 0 < d := by linarith
  by_cases hlt : |z.1| < d / 2
  · simp only [hlt, ↓reduceIte]
    have hdiv : |z.1 / d| < 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith
    have hloc : ϱ.toFun =ᶠ[𝓝 (z.1 / d)] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hdiv] with x hx
      exact ϱ.one x hx.le
    rw [hloc.deriv_eq, deriv_const, mul_zero, abs_zero, zero_mul, zero_mul]
  · simp only [hlt, ↓reduceIte]
    push Not at hlt
    by_cases hge : d < |z.1|
    · have hdiv : 1 < |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_lt_div hd_pos]; exact hge
      have hloc : ϱ.toFun =ᶠ[𝓝 (z.1 / d)] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 : ℝ)) continuous_const continuous_abs).mem_nhds hdiv] with x hx
        exact bump_zero_of_one_le ϱ hx.le
      rw [hloc.deriv_eq, deriv_const, mul_zero, abs_zero, zero_mul, zero_mul]
      have hMnn : 0 ≤ Mϱ' := le_trans (abs_nonneg _) (hMϱ' 0)
      positivity
    · push Not at hge
      have hz1_pos : 0 < |z.1| := by linarith
      have hx_le_r : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr_gt1 : 1 < rad z := by linarith
      rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_inv, abs_of_pos hd_pos]
      have hd_inv : d⁻¹ ≤ |z.1|⁻¹ := inv_anti₀ hz1_pos hge
      have hr_inv : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
        have hinv1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
        have h1 : (rad z)⁻¹ ^ (n + 1) ≤ (rad z)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) hinv1 (Nat.succ_le_succ (Nat.zero_le n))
        rw [pow_one] at h1
        exact h1.trans (inv_anti₀ hz1_pos hx_le_r)
      have hMnn : 0 ≤ Mϱ' := le_trans (abs_nonneg _) (hMϱ' 0)
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1)
          ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ :=
            mul_le_mul (mul_le_mul hd_inv (hMϱ' _) (abs_nonneg _) (inv_nonneg.2 hz1_pos.le))
              hr_inv (by positivity) (by positivity)
        _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring

/-! ### 1. `C^{m+1}` Lipschitz bound in `Z` at fixed `λ > 0` -/

/-- At fixed `d ≥ d₀` and `λ > 0`, `Z ↦ graphVel ϱ (some d) P λ Z` is Lipschitz in `C^{m+1}`
with respect to `CmLe P (m + 2) (Z₁ - Z₂)` (immediate from `graphVel_cross_lam` + `graphVel_smoothV_lam`). -/
theorem graphVel_cut_sub_Z_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N d lam : ℝ), 0 < N → d₀ ≤ d → 0 < lam →
        ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (δ η : ℝ),
          PerX N Z₁ → PerX N Z₂ →
          0 ≤ δ → (max 1 lam) ^ (m + 2) * δ ≤ ε →
          0 ≤ η → (max 1 lam) ^ (m + 2) * η ≤ ε →
          CmLe P (m + 2) Z₂ δ → CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) η →
          CmLe2 P (m + 1) (fun q => graphVel ϱ (some d) P lam Z₁ q - graphVel ϱ (some d) P lam Z₂ q)
            (C * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η) := by
  obtain ⟨C_sm, ε_sm, d_sm, hC_sm, hε_sm, hd_sm, hSm⟩ := graphVel_smoothV_lam ϱ hP m hm
  obtain ⟨C_cr, ε_cr, d_cr, hC_cr, hε_cr, hd_cr, hCr⟩ := graphVel_cross_lam ϱ hP m (by omega)
  let ε : ℝ := min 1 (min ε_sm ε_cr)
  have hε : 0 < ε := lt_min zero_lt_one (lt_min hε_sm hε_cr)
  let d₀ : ℝ := max d_sm d_cr
  have hd₀ : 0 < d₀ := lt_of_lt_of_le hd_sm (le_max_left _ _)
  refine ⟨C_cr + C_sm, ε, d₀, by positivity, hε, hd₀,
    fun N d lam hN hd hlam Z₁ Z₂ δ η hper1 hper2 hδ0 hδle hη0 hηle hZ2 hDiff => ?_⟩
  let D : ℝ × ℝ → ℝ := fun q => Z₁ q - Z₂ q
  have hD_per : PerX N D := PerX_sub hper1 hper2
  have hZ1_eq : (fun a => Z₂ a + D a) = Z₁ := by funext a; dsimp only [D]; ring
  have hδ_cr : (max 1 lam) ^ (m + 2) * δ ≤ ε_cr := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη_cr : (max 1 lam) ^ (m + 2) * η ≤ ε_cr := hηle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη_sm : (max 1 lam) ^ (m + 2) * η ≤ ε_sm := hηle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le1 : (max 1 lam) ^ (m + 2) * δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hcross := hCr d lam ((le_max_right d_sm d_cr).trans hd) hlam Z₂ D δ η hδ0 hδ_cr hη0 hη_cr hZ2 hDiff
  have hsm := hSm N (some d) lam hN ((le_max_left d_sm d_cr).trans hd) hlam D η hD_per hη0 hη_sm hDiff
  rw [hZ1_eq] at hcross
  have hcross_le : C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (2 * (m + 2)) * δ * η ≤
      C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η := by
    have hpow : (max 1 lam) ^ (2 * (m + 2)) = (max 1 lam) ^ (m + 2) * (max 1 lam) ^ (m + 2) := by
      rw [two_mul, pow_add]
    rw [hpow]
    calc C_cr * (max 1 (1 / lam)) ^ (m + 1) * ((max 1 lam) ^ (m + 2) * (max 1 lam) ^ (m + 2)) * δ * η
        = C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * ((max 1 lam) ^ (m + 2) * δ) * η := by ring
      _ ≤ C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * 1 * η := by gcongr
      _ = C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η := by ring
  have h1 := CmLe_add hP (CmLe_mono_C hcross_le hcross.1) hsm.1
  have h2 := CmLe_add hP (CmLe_mono_C hcross_le hcross.2) hsm.2
  have hsum_eq : C_cr * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η +
      C_sm * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η =
      (C_cr + C_sm) * (max 1 (1 / lam)) ^ (m + 1) * (max 1 lam) ^ (m + 2) * η := by ring
  rw [hsum_eq] at h1 h2
  have hpt : ∀ q : ℝ × ℝ,
      (graphVel ϱ (some d) P lam Z₁ q - graphVel ϱ (some d) P lam Z₂ q -
        graphVel ϱ (some d) P lam D q + graphVel ϱ (some d) P lam (fun _ => 0) q) +
      (graphVel ϱ (some d) P lam D q - graphVel ϱ (some d) P lam (fun _ => 0) q) =
        graphVel ϱ (some d) P lam Z₁ q - graphVel ϱ (some d) P lam Z₂ q := fun _ => by abel
  exact ⟨CmLe_congr (fun q _ => by simpa only [Prod.fst_add] using congrArg Prod.fst (hpt q)) h1,
    CmLe_congr (fun q _ => by simpa only [Prod.snd_add] using congrArg Prod.snd (hpt q)) h2⟩

/-! ### 2. `C^m` Lipschitz bound in `λ` at fixed `Z` -/

/-- Algebraic factorization `a^(n+1) - b^(n+1) = (a - b) * ∑_{k=0}^n a^k b^(n-k)`. -/
private lemma pow_succ_sub_pow_succ_eq_sum (a b : ℝ) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) = (a - b) * ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n + 1 - k) =
        b * ∑ k ∈ Finset.range (n + 1), a ^ k * b ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]; ring
    rw [hsplit, Nat.sub_self, pow_zero, mul_one, mul_add, ← mul_assoc, mul_comm (a - b) b,
      mul_assoc, ← ih]
    ring

/-- Local `C^{m+1}` bounds on `P.p` (helper). -/
private lemma profile_p_bounds_vc {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ContDiff ℝ ∞ P.p ∧
    (∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0) ∧
    ∃ Mp : ℝ, 0 < Mp ∧ ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ Mp := by
  have hp_cd : ContDiff ℝ ∞ P.p := by
    have h1 : P.p = fun y => -(deriv P.b y) := funext fun y => by rw [hP.b_deriv, neg_neg]
    rw [h1]; exact (contDiff_infty_iff_deriv.mp hP.b_smooth).2.neg
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := by
    intro y hy
    have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
    have hφ : P.φ y = 0 := by
      rcases le_total 0 y with h | h
      · rwa [abs_of_nonneg h] at h1
      · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1
    simp [Profile.p, hφ]
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hM : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ M := by
    intro j
    have hcont : Continuous (fun y => ‖iteratedFDeriv ℝ j P.p y‖) :=
      (hp_cd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : -(P.hi + 1) ≤ P.hi + 1)) hcont.continuousOn
    refine ⟨max 1 ‖iteratedFDeriv ℝ j P.p y₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y => ?_⟩
    by_cases hy : |y| ≤ P.hi + 1
    · exact (hy₀ (abs_le.mp hy)).trans (le_max_right _ _)
    · have hgt : P.hi + 1 < |y| := lt_of_not_ge hy
      have hloc : P.p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (show P.hi < |y| by linarith)] with z hz
        exact hp_zero z (fun h => not_lt.mpr h.2.le hz)
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds]
      have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        cases j with
        | zero => ext; simp
        | succ k => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) y
      rw [h0, norm_zero]
      exact le_trans zero_le_one (le_max_left _ _)
  choose M hM_pos hM_bd using hM
  refine ⟨hp_cd, hp_zero, 1 + ∑ j ∈ Finset.range (m + 2), M j, ?_, fun j hj y => ?_⟩
  · have : 0 ≤ ∑ j ∈ Finset.range (m + 2), M j := Finset.sum_nonneg fun j _ => (hM_pos j).le
    linarith
  · calc ‖iteratedFDeriv ℝ j P.p y‖ ≤ M j := hM_bd j y
      _ ≤ ∑ k ∈ Finset.range (m + 2), M k :=
          Finset.single_le_sum (fun k _ => (hM_pos k).le) (Finset.mem_range.2 (by omega))
      _ ≤ 1 + ∑ k ∈ Finset.range (m + 2), M k := by linarith

/-- Helper: `iteratedFDeriv` bound on `q ↦ Ze (q - c₁) - Ze (q - c₂)` using translation invariance + MVT. -/
private lemma norm_iteratedFDeriv_shift_sub_le {m : ℕ} {Ze : ℝ × ℝ → ℝ} {δe : ℝ}
    (_hδe : 0 ≤ δe) (hZe_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Ze)
    (hZe_bd : ∀ i ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    (c₁ c₂ : ℝ × ℝ) {i : ℕ} (hi : i ≤ m) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun x => Ze (x - c₁) - Ze (x - c₂)) q‖ ≤ δe * ‖c₂ - c₁‖ := by
  have hi_cast : ((i : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : i ≤ m + 1)
  have h1_cd : ContDiff ℝ (i : ℕ) (fun x => Ze (x + (-c₁))) :=
    (hZe_cd.of_le hi_cast).comp (contDiff_id.add contDiff_const)
  have h2_cd : ContDiff ℝ (i : ℕ) (fun x => Ze (x + (-c₂))) :=
    (hZe_cd.of_le hi_cast).comp (contDiff_id.add contDiff_const)
  have hfun : (fun x => Ze (x - c₁) - Ze (x - c₂)) = (fun x => Ze (x + (-c₁))) - (fun x => Ze (x + (-c₂))) := by
    funext x; simp [sub_eq_add_neg]
  rw [hfun, iteratedFDeriv_sub_apply h1_cd.contDiffAt h2_cd.contDiffAt,
    iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (-c₁) q,
    iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (-c₂) q]
  have hcd_i1 : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ i Ze) :=
    hZe_cd.iteratedFDeriv_right (by norm_cast; omega)
  have hfd_bd : ∀ w : ℝ × ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ i Ze) w‖ ≤ δe := fun w => by
    rw [fderiv_iteratedFDeriv]
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hZe_bd (i + 1) (by omega) w
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ i Ze)
    (fun w _ => hcd_i1.differentiable (by simp) w) (fun w _ => hfd_bd w) convex_univ
    (mem_univ (q + -c₂)) (mem_univ (q + -c₁))
  have hdiff : (q + -c₁) - (q + -c₂) = c₂ - c₁ := by abel
  rw [hdiff] at hmvt
  exact hmvt

/-- `C^m` bound on `q ↦ P.p (q.2 - z.2) * ((Ze q - Ze (q - (lam₁ z.1, z.2)))^(n+1) - (Ze q - Ze (q - (lam₂ z.1, z.2)))^(n+1))`. -/
private lemma norm_iteratedFDeriv_p_mul_lam_diff_pow_le {P : Profile} {m : ℕ} {Mp δe d lam_hi lam₁ lam₂ : ℝ}
    (hMp : 0 < Mp) (hδe0 : 0 ≤ δe) (_hd_pos : 0 < d) (hlam_hi : 1 ≤ lam_hi)
    (hlam1_nn : 0 ≤ lam₁) (hlam1_le : lam₁ ≤ lam_hi)
    (hlam2_nn : 0 ≤ lam₂) (hlam2_le : lam₂ ≤ lam_hi)
    (hp_cd : ContDiff ℝ ∞ P.p) (hp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j P.p y‖ ≤ Mp)
    {Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Ze)
    (hZe_bd : ∀ i ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    {z : ℝ × ℝ} (hz1 : |z.1| ≤ d) (n : ℕ) {i : ℕ} (hi : i ≤ m) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun a : ℝ × ℝ => P.p (a.2 - z.2) *
      ((Ze a - Ze (a.1 - lam₁ * z.1, a.2 - z.2)) ^ (n + 1) -
       (Ze a - Ze (a.1 - lam₂ * z.1, a.2 - z.2)) ^ (n + 1))) q‖ ≤
      Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ i *
        (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n *
        (min 1 (rad z)) ^ (n + 1) := by
  let pz : ℝ × ℝ → ℝ := fun a => P.p (a.2 - z.2)
  let c₁ : ℝ × ℝ := (lam₁ * z.1, z.2)
  let c₂ : ℝ × ℝ := (lam₂ * z.1, z.2)
  let fa : ℝ × ℝ → ℝ := fun a => Ze a - Ze (a - c₁)
  let fb : ℝ × ℝ → ℝ := fun a => Ze a - Ze (a - c₂)
  let fd : ℝ × ℝ → ℝ := fun a => Ze (a - c₂) - Ze (a - c₁)
  have hmi : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ m
  have hi_le_m : ((i : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
  have hpz_cd : ContDiff ℝ (m : ℕ) pz := (hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)
  have hfa_cd : ContDiff ℝ (m : ℕ) fa := (hZe_cd.of_le hmi).sub ((hZe_cd.of_le hmi).comp (contDiff_id.sub contDiff_const))
  have hfb_cd : ContDiff ℝ (m : ℕ) fb := (hZe_cd.of_le hmi).sub ((hZe_cd.of_le hmi).comp (contDiff_id.sub contDiff_const))
  have hfd_cd : ContDiff ℝ (m : ℕ) fd := ((hZe_cd.of_le hmi).comp (contDiff_id.sub contDiff_const)).sub
    ((hZe_cd.of_le hmi).comp (contDiff_id.sub contDiff_const))
  have hpz_bd : ∀ j ≤ m, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ j pz a‖ ≤ Mp := by
    intro j hj a
    let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      simp [sndL, Prod.norm_def, Real.norm_eq_abs]
    have hfun : pz = (fun y => P.p (y + (-z.2))) ∘ ⇑sndL := by funext x; simp [pz, sub_eq_add_neg, sndL]
    have hsh : ContDiff ℝ (j : ℕ) (fun y => P.p (y + (-z.2))) := (hp_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)
    rw [hfun, sndL.iteratedFDeriv_comp_right hsh a (by exact_mod_cast le_rfl)]
    change ‖(iteratedFDeriv ℝ j (fun y => P.p (y + (-z.2))) a.2).compContinuousLinearMap fun _ => sndL‖ ≤ Mp
    rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-z.2) a.2, ← sub_eq_add_neg]
    calc _ ≤ ‖iteratedFDeriv ℝ j P.p (a.2 - z.2)‖ * ∏ _l : Fin j, ‖sndL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mp * 1 := mul_le_mul (hp_bd j (by omega) _)
          (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hsnd_le)
          (by positivity) hMp.le
      _ = Mp := mul_one _
  have hr_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
  have hnorm_c : ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam_hi →
      ‖(lam * z.1, z.2)‖ ≤ lam_hi * rad z := fun lam h0 hle => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hz1_r : |z.1| ≤ rad z := by
      unfold rad
      calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
        _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
    have hz2_r : |z.2| ≤ rad z := by
      unfold rad
      calc |z.2| = √(z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
        _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    refine max_le ?_ (hz2_r.trans (le_mul_of_one_le_left (rad_nonneg z) hlam_hi))
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hle hz1_r (abs_nonneg _) (by linarith)
  have hfa_bd : ∀ j ≤ m, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ j fa a‖ ≤ 2 * lam_hi * δe * min 1 (rad z) := by
    intro j hj a
    by_cases hr : rad z ≤ 1
    · rw [min_eq_right hr]
      have h0 : (fun x => Ze (x - 0) - Ze (x - c₁)) = fa := by funext x; simp [fa]
      have h1 := norm_iteratedFDeriv_shift_sub_le hδe0 hZe_cd hZe_bd 0 c₁ hj a
      rw [h0, sub_zero] at h1
      calc ‖iteratedFDeriv ℝ j fa a‖ ≤ δe * ‖c₁‖ := h1
        _ ≤ δe * (lam_hi * rad z) := mul_le_mul_of_nonneg_left (hnorm_c lam₁ hlam1_nn hlam1_le) hδe0
        _ ≤ 2 * lam_hi * δe * rad z := by
            have hnn : 0 ≤ lam_hi * δe * rad z := mul_nonneg (mul_nonneg (by linarith) hδe0) (rad_nonneg z)
            linarith
    · rw [min_eq_left (le_of_not_ge hr), mul_one]
      have hj_le : ((j : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ m + 1)
      have hsh : ContDiff ℝ (j : ℕ) (fun x => Ze (x + (-c₁))) := (hZe_cd.of_le hj_le).comp (contDiff_id.add contDiff_const)
      have hfun : fa = Ze - (fun x => Ze (x + (-c₁))) := by funext x; simp [fa, sub_eq_add_neg]
      rw [hfun, iteratedFDeriv_sub_apply (hZe_cd.of_le hj_le).contDiffAt hsh.contDiffAt,
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-c₁) a]
      calc ‖iteratedFDeriv ℝ j Ze a - iteratedFDeriv ℝ j Ze (a + -c₁)‖
          ≤ ‖iteratedFDeriv ℝ j Ze a‖ + ‖iteratedFDeriv ℝ j Ze (a + -c₁)‖ := norm_sub_le _ _
        _ ≤ δe + δe := add_le_add (hZe_bd j (by omega) _) (hZe_bd j (by omega) _)
        _ ≤ 2 * lam_hi * δe := by nlinarith
  have hfb_bd : ∀ j ≤ m, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ j fb a‖ ≤ 2 * lam_hi * δe * min 1 (rad z) := by
    intro j hj a
    by_cases hr : rad z ≤ 1
    · rw [min_eq_right hr]
      have h0 : (fun x => Ze (x - 0) - Ze (x - c₂)) = fb := by funext x; simp [fb]
      have h1 := norm_iteratedFDeriv_shift_sub_le hδe0 hZe_cd hZe_bd 0 c₂ hj a
      rw [h0, sub_zero] at h1
      calc ‖iteratedFDeriv ℝ j fb a‖ ≤ δe * ‖c₂‖ := h1
        _ ≤ δe * (lam_hi * rad z) := mul_le_mul_of_nonneg_left (hnorm_c lam₂ hlam2_nn hlam2_le) hδe0
        _ ≤ 2 * lam_hi * δe * rad z := by
            have hnn : 0 ≤ lam_hi * δe * rad z := mul_nonneg (mul_nonneg (by linarith) hδe0) (rad_nonneg z)
            linarith
    · rw [min_eq_left (le_of_not_ge hr), mul_one]
      have hj_le : ((j : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : j ≤ m + 1)
      have hsh : ContDiff ℝ (j : ℕ) (fun x => Ze (x + (-c₂))) := (hZe_cd.of_le hj_le).comp (contDiff_id.add contDiff_const)
      have hfun : fb = Ze - (fun x => Ze (x + (-c₂))) := by funext x; simp [fb, sub_eq_add_neg]
      rw [hfun, iteratedFDeriv_sub_apply (hZe_cd.of_le hj_le).contDiffAt hsh.contDiffAt,
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (-c₂) a]
      calc ‖iteratedFDeriv ℝ j Ze a - iteratedFDeriv ℝ j Ze (a + -c₂)‖
          ≤ ‖iteratedFDeriv ℝ j Ze a‖ + ‖iteratedFDeriv ℝ j Ze (a + -c₂)‖ := norm_sub_le _ _
        _ ≤ δe + δe := add_le_add (hZe_bd j (by omega) _) (hZe_bd j (by omega) _)
        _ ≤ 2 * lam_hi * δe := by nlinarith
  have hz1_min : |z.1| ≤ max 1 d * min 1 (rad z) := by
    by_cases hr : rad z ≤ 1
    · rw [min_eq_right hr]
      have hz1_r : |z.1| ≤ rad z := by
        unfold rad
        calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      exact hz1_r.trans (le_mul_of_one_le_left (rad_nonneg z) (le_max_left 1 d))
    · rw [min_eq_left (le_of_not_ge hr), mul_one]
      exact hz1.trans (le_max_right 1 d)
  have hfd_bd : ∀ j ≤ m, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ j fd a‖ ≤ max 1 d * |lam₁ - lam₂| * δe * min 1 (rad z) := by
    intro j hj a
    have h1 := norm_iteratedFDeriv_shift_sub_le hδe0 hZe_cd hZe_bd c₂ c₁ hj a
    have hnc : ‖c₁ - c₂‖ = |lam₁ - lam₂| * |z.1| := by
      dsimp only [c₁, c₂]
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _),
        Real.norm_eq_abs, ← sub_mul, abs_mul]
    rw [hnc] at h1
    calc ‖iteratedFDeriv ℝ j fd a‖ ≤ δe * (|lam₁ - lam₂| * |z.1|) := h1
      _ ≤ δe * (|lam₁ - lam₂| * (max 1 d * min 1 (rad z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz1_min (abs_nonneg _)) hδe0
      _ = max 1 d * |lam₁ - lam₂| * δe * min 1 (rad z) := by ring
  -- Rewrite using `pow_succ_sub_pow_succ_eq_sum`:
  have hfun_eq : (fun a : ℝ × ℝ => P.p (a.2 - z.2) *
      ((Ze a - Ze (a.1 - lam₁ * z.1, a.2 - z.2)) ^ (n + 1) -
       (Ze a - Ze (a.1 - lam₂ * z.1, a.2 - z.2)) ^ (n + 1))) =
      fun a => ∑ k ∈ Finset.range (n + 1), (pz a * fd a) * (fa a ^ k * fb a ^ (n - k)) := by
    funext a
    have hfa_a : fa a = Ze a - Ze (a.1 - lam₁ * z.1, a.2 - z.2) := rfl
    have hfb_a : fb a = Ze a - Ze (a.1 - lam₂ * z.1, a.2 - z.2) := rfl
    have hfd_a : fd a = fa a - fb a := by dsimp only [fa, fb, fd]; ring
    rw [← hfa_a, ← hfb_a, pow_succ_sub_pow_succ_eq_sum, ← hfd_a, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun_eq]
  -- Distribute `iteratedFDeriv` over the finite sum
  have hsum_apply : ∀ s : Finset ℕ,
      iteratedFDeriv ℝ i (fun a => ∑ k ∈ s, (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) q =
        ∑ k ∈ s, iteratedFDeriv ℝ i (fun a => (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      cases i with
      | zero => ext; simp
      | succ i' => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i') (0 : ℝ)) q
    | insert k₀ s hk₀ ih =>
      have h1 : (fun a => ∑ k ∈ insert k₀ s, (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) =
          (fun a => (pz a * fd a) * (fa a ^ k₀ * fb a ^ (n - k₀))) +
          (fun a => ∑ k ∈ s, (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) := by
        funext a; exact Finset.sum_insert hk₀
      have hcd1 : ContDiff ℝ (i : ℕ) (fun a => (pz a * fd a) * (fa a ^ k₀ * fb a ^ (n - k₀))) :=
        (((hpz_cd.mul hfd_cd).mul ((hfa_cd.pow k₀).mul (hfb_cd.pow (n - k₀))))).of_le hi_le_m
      have hcd2 : ContDiff ℝ (i : ℕ) (fun a => ∑ k ∈ s, (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) :=
        ContDiff.sum fun k _ => (((hpz_cd.mul hfd_cd).mul ((hfa_cd.pow k).mul (hfb_cd.pow (n - k))))).of_le hi_le_m
      rw [h1, iteratedFDeriv_add_apply hcd1.contDiffAt hcd2.contDiffAt, ih, Finset.sum_insert hk₀]
  rw [hsum_apply]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖iteratedFDeriv ℝ i (fun a => (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) q‖ ≤
        Mp * ((n + 2 : ℕ) : ℝ) ^ i * (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n *
          (min 1 (rad z)) ^ (n + 1) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let L : List (ℝ × ℝ → ℝ) := [pz, fd] ++ List.replicate k fa ++ List.replicate (n - k) fb
    have hL_len : L.length = n + 2 := by
      dsimp only [L]; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
    have hL_prod : (fun a => (L.map (fun f => f a)).prod) =
        fun a => (pz a * fd a) * (fa a ^ k * fb a ^ (n - k)) := by
      funext a; dsimp only [L]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
        List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate, mul_one]; ring
    let Bs : List ℝ := [Mp, max 1 d * |lam₁ - lam₂| * δe * min 1 (rad z)] ++
      List.replicate k (2 * lam_hi * δe * min 1 (rad z)) ++
      List.replicate (n - k) (2 * lam_hi * δe * min 1 (rad z))
    have hBs_len : Bs.length = L.length := by
      dsimp only [Bs, L]; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    have hlist_bd : ∀ (fs : List (ℝ × ℝ → ℝ)) (bs : List ℝ) (hbs : fs.length = bs.length),
        (∀ idx (hidx : idx < fs.length), ContDiff ℝ (m : ℕ) (fs[idx]'hidx) ∧
          0 ≤ (bs[idx]'(by omega)) ∧
          ∀ j ≤ m, ∀ a, ‖iteratedFDeriv ℝ j (fs[idx]'hidx) a‖ ≤ (bs[idx]'(by omega))) →
        ∀ j ≤ m, ∀ a, ‖iteratedFDeriv ℝ j (fun x => (fs.map (fun f => f x)).prod) a‖ ≤
          (fs.length : ℝ) ^ j * bs.prod := by
      intro fs
      induction fs with
      | nil =>
        intro bs hbs _ j _ a
        cases bs with
        | nil =>
          simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, mul_one]
          cases j with
          | zero => simp [norm_iteratedFDeriv_zero]
          | succ j' =>
            rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j') (1 : ℝ)) a, Pi.zero_apply, norm_zero]
            exact le_of_eq (zero_pow (Nat.succ_ne_zero j')).symm
        | cons _ _ => simp at hbs
      | cons f rest ih =>
        intro bs hbs hall j hj a
        cases bs with
        | nil => simp at hbs
        | cons b brest =>
          have hlen : rest.length = brest.length := by simpa using hbs
          have hf_prop := hall 0 (by simp)
          have hrest_prop : ∀ idx (hidx : idx < rest.length), ContDiff ℝ (m : ℕ) (rest[idx]'hidx) ∧
              0 ≤ (brest[idx]'(by omega)) ∧
              ∀ j ≤ m, ∀ a, ‖iteratedFDeriv ℝ j (rest[idx]'hidx) a‖ ≤ (brest[idx]'(by omega)) :=
            fun idx hidx => hall (idx + 1) (by simpa using Nat.succ_lt_succ hidx)
          have hrest_cd : ContDiff ℝ (m : ℕ) (fun x => (rest.map (fun g => g x)).prod) := by
            have hcd_all : ∀ (l : List (ℝ × ℝ → ℝ)), (∀ idx (hidx : idx < l.length), ContDiff ℝ (m : ℕ) (l[idx]'hidx)) →
                ContDiff ℝ (m : ℕ) (fun x => (l.map (fun g => g x)).prod) := by
              intro l
              induction l with
              | nil => intro _; simpa using contDiff_const
              | cons g gs ihg =>
                intro hgs_all
                have hg0 := hgs_all 0 (by simp)
                have hgs := ihg (fun idx hidx => hgs_all (idx + 1) (by simpa using Nat.succ_lt_succ hidx))
                simpa using hg0.mul hgs
            exact hcd_all rest (fun idx hidx => (hrest_prop idx hidx).1)
          have hfun_c : (fun x => ((f :: rest).map (fun g => g x)).prod) =
              fun x => f x * (rest.map (fun g => g x)).prod := by funext x; simp
          rw [hfun_c]
          have hjm_cast : ((j : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
          have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := j) (N := (j : WithTop ℕ∞))
            (hf_prop.1.of_le hjm_cast) (hrest_cd.of_le hjm_cast) a (by exact_mod_cast le_rfl)
          have hstep : ‖iteratedFDeriv ℝ j (fun x => f x * (rest.map (fun g => g x)).prod) a‖ ≤
              ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * b * ((rest.length : ℝ) ^ (j - l) * brest.prod) := by
            refine hmul.trans (Finset.sum_le_sum fun l hl => ?_)
            have hl_le : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            have h1 := hf_prop.2.2 l (hl_le.trans hj) a
            have h2 := ih brest hlen hrest_prop (j - l) (by omega) a
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (norm_nonneg _) (mul_nonneg (by positivity) hf_prop.2.1)
          refine hstep.trans ?_
          have hbin : ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (1 : ℝ) ^ l * (rest.length : ℝ) ^ (j - l) =
              ((1 : ℝ) + (rest.length : ℝ)) ^ j := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun l _ => by ring
          have hsum_eq : ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * b * ((rest.length : ℝ) ^ (j - l) * brest.prod) =
              (b * brest.prod) * ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * (1 : ℝ) ^ l * (rest.length : ℝ) ^ (j - l) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsum_eq, hbin]
          simp only [List.length_cons, List.prod_cons, Nat.cast_add, Nat.cast_one]
          apply le_of_eq; ring
    have hall : ∀ idx (hidx : idx < L.length), ContDiff ℝ (m : ℕ) (L[idx]'hidx) ∧
        0 ≤ (Bs[idx]'(by omega)) ∧
        ∀ j ≤ m, ∀ a, ‖iteratedFDeriv ℝ j (L[idx]'hidx) a‖ ≤ (Bs[idx]'(by omega)) := by
      intro idx hidx
      have hlen_l : L.length = n + 2 := hL_len
      by_cases h0 : idx = 0
      · subst h0; refine ⟨by simpa [L] using hpz_cd, by simpa [Bs] using hMp.le, fun j hj a => by simpa [L, Bs] using hpz_bd j hj a⟩
      · by_cases h1 : idx = 1
        · subst h1
          refine ⟨by simpa [L] using hfd_cd, by simpa [Bs] using (show 0 ≤ max 1 d * |lam₁ - lam₂| * δe * min 1 (rad z) by positivity),
            fun j hj a => by simpa [L, Bs] using hfd_bd j hj a⟩
        · by_cases h2 : idx < 2 + k
          · have hL_get : L[idx]'hidx = fa := by
              dsimp only [L]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp
            have hBs_get : Bs[idx]'(by omega) = 2 * lam_hi * δe * min 1 (rad z) := by
              dsimp only [Bs]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp
            rw [hL_get, hBs_get]
            exact ⟨hfa_cd, by positivity, hfa_bd⟩
          · have hL_get : L[idx]'hidx = fb := by
              dsimp only [L]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            have hBs_get : Bs[idx]'(by omega) = 2 * lam_hi * δe * min 1 (rad z) := by
              dsimp only [Bs]
              rw [List.getElem_append_right (by simp; omega)]
              simp
            rw [hL_get, hBs_get]
            exact ⟨hfb_cd, by positivity, hfb_bd⟩
    have hbd := hlist_bd L Bs hBs_len.symm hall i hi q
    rw [hL_prod, hL_len] at hbd
    refine hbd.trans (le_of_eq ?_)
    have hBs_prod : Bs.prod = Mp * (max 1 d * |lam₁ - lam₂| * δe * min 1 (rad z)) *
        (2 * lam_hi * δe * min 1 (rad z)) ^ n := by
      dsimp only [Bs]
      simp only [List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate, mul_one]
      rw [mul_assoc, ← pow_add, show k + (n - k) = n by omega]
    rw [hBs_prod, mul_pow, pow_succ]
    ring
  calc ‖∑ k ∈ Finset.range (n + 1), iteratedFDeriv ℝ i (fun a => (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) q‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (fun a => (pz a * fd a) * (fa a ^ k * fb a ^ (n - k))) q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1),
        (Mp * ((n + 2 : ℕ) : ℝ) ^ i * (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n *
          (min 1 (rad z)) ^ (n + 1)) := Finset.sum_le_sum hterm
    _ = Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ i *
        (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n *
        (min 1 (rad z)) ^ (n + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- At fixed `d ≥ d₀` and fixed `Z` (small in `CmLe P (m + 2)`), `λ ↦ graphVel ϱ (some d) P λ Z`
is Lipschitz in `CmLe2 P m` on `0 < lam₁, lam₂ ≤ lam_hi`! -/
theorem graphVel_cut_sub_lam_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (d lam_hi lam₁ lam₂ : ℝ), d₀ ≤ d → 1 ≤ lam_hi →
        0 < lam₁ → lam₁ ≤ lam_hi → 0 < lam₂ → lam₂ ≤ lam_hi →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ),
          0 ≤ δ → lam_hi ^ (m + 2) * δ ≤ ε → CmLe P (m + 2) Z δ →
          CmLe2 P m (fun q => graphVel ϱ (some d) P lam₁ Z q - graphVel ϱ (some d) P lam₂ Z q)
            (C * max 1 d * |lam₁ - lam₂| * δ) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, hp_zero, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds_vc hP m
  have hp_bd0 : ∀ y : ℝ, |P.p y| ≤ Mp := fun y => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hp_bd 0 (Nat.zero_le _) y
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨ε_ser, hε_ser_pos, hε_ser_4, hSer⟩ := graphVel_cut_sub_zero_eq_series_pub ϱ hP
  -- Bound on `|deriv ϱ.toFun u|`
  have hϱ'_ex : ∃ Mϱ' : ℝ, 0 ≤ Mϱ' ∧ ∀ u : ℝ, |deriv ϱ.toFun u| ≤ Mϱ' := by
    have hcont : Continuous (fun u => |deriv ϱ.toFun u|) :=
      (ϱ.smooth.continuous_deriv (by simp)).abs
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
    refine ⟨max 0 |deriv ϱ.toFun u₀|, le_max_left _ _, fun u => ?_⟩
    by_cases hu : |u| ≤ 2
    · exact (hu₀ (abs_le.mp hu)).trans (le_max_right _ _)
    · have hloc : ϱ.toFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 : ℝ)) continuous_const continuous_abs).mem_nhds
          (show (1 : ℝ) < |u| by linarith [lt_of_not_ge hu])] with x hx
        exact bump_zero_of_one_le ϱ hx.le
      rw [hloc.deriv_eq, deriv_const, abs_zero]
      exact le_max_left _ _
  obtain ⟨Mϱ', hMϱ'_nn, hMϱ'⟩ := hϱ'_ex
  -- Summability of `(n + 1) * (n + 2)^m * (1/2)^n`
  have hpoly_sum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
      have h0 : Summable (fun n : ℕ => (n : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one (m + 1) (by norm_num)
      have h0s := h0.comp_injective (add_left_injective 2)
      refine (h0s.mul_right 4).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      change ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 2) * 4
      rw [pow_add]; ring_nf; exact le_rfl
    refine h1.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
    calc ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n
        ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by gcongr
      _ = ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n := by rw [pow_succ']
  let S_poly : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n
  have hS_poly_pos : 0 < S_poly := by
    have h0 : 0 < ((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ 0 := by positivity
    exact lt_of_lt_of_le h0 (hpoly_sum.le_tsum 0 (fun _ _ => by positivity))
  let Renv : ℝ := max 1 (2 * P.hi)
  let K_unif : ℝ := (Mϱ' + 3) * (8 * Renv + 16)
  have hK_unif_pos : 0 < K_unif := by dsimp only [K_unif, Renv]; positivity
  let C : ℝ := (2 * π)⁻¹ * Mp * K_unif * C_ext * S_poly
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let ε : ℝ := min ε_ser (1 / 4) / (4 * C_ext)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let d₀ : ℝ := 4 * (P.hi + 1)
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith
  refine ⟨C, ε, d₀, hC_pos, hε_pos, hd₀_pos,
    fun d lam_hi lam₁ lam₂ hd hlam_hi hlam1_pos hlam1_le hlam2_pos hlam2_le Z δ hδ0 hδle hZ => ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  have hd_ge1 : 1 ≤ d := by dsimp only [d₀] at hd; linarith
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP.lo_pos
  have hZ_cd' : ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ.1
  have hZ_bd' : ∀ i ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ δ := by
    rw [← hE_eq]; exact hZ.2
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  have hZe_res := hExt Z δ hδ0 hZ_cd' hZ_bd'
  have hZe_cd : ContDiff ℝ (m + 2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ m + 2, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ C_ext * δ := hZe_res.2
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hq.2)
  let δe : ℝ := C_ext * δ
  have hδe0 : 0 ≤ δe := by dsimp only [δe]; positivity
  -- Check `2 * lam_hi * δe ≤ 1 / 2` and `lam_hi ^ 3 * δe ≤ ε_ser`!
  have hlam3_δe : lam_hi ^ (m + 2) * δe ≤ min ε_ser (1 / 4) / 4 := by
    have h1 : lam_hi ^ (m + 2) * δ ≤ min ε_ser (1 / 4) / (4 * C_ext) := hδle
    dsimp only [δe]
    calc lam_hi ^ (m + 2) * (C_ext * δ) = C_ext * (lam_hi ^ (m + 2) * δ) := by ring
      _ ≤ C_ext * (min ε_ser (1 / 4) / (4 * C_ext)) := mul_le_mul_of_nonneg_left h1 hC_ext_pos.le
      _ = min ε_ser (1 / 4) / 4 := by field_simp [hC_ext_pos.ne']
  have h2lam_δe : 2 * lam_hi * δe ≤ 1 / 2 := by
    have h1 : lam_hi ≤ lam_hi ^ (m + 2) := le_self_pow₀ hlam_hi (by omega)
    have h2 : lam_hi * δe ≤ 1 / 16 := by
      calc lam_hi * δe ≤ lam_hi ^ (m + 2) * δe := mul_le_mul_of_nonneg_right h1 hδe0
        _ ≤ min ε_ser (1 / 4) / 4 := hlam3_δe
        _ ≤ (1 / 4) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ = 1 / 16 := by norm_num
    linarith
  -- Scaled extensions `Ze₁(a) = Ze(lam₁ a.1, a.2)` and `Ze₂(a) = Ze(lam₂ a.1, a.2)` for `hSer`!
  have hZe_scaled_cd : ∀ lam : ℝ, 0 < lam → lam ≤ lam_hi →
      ContDiff ℝ (3 : ℕ) (fun a : ℝ × ℝ => Ze (lam * a.1, a.2)) ∧
      ∀ i ≤ 3, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => Ze (lam * x.1, x.2)) a‖ ≤ lam_hi ^ 3 * δe := by
    intro lam hlam_pos hlam_le
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_eq : (fun x : ℝ × ℝ => Ze (lam * x.1, x.2)) = Ze ∘ ⇑L := by funext x; simp [L]
    have hL_norm : ‖L‖ ≤ lam_hi := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun p => by
      have hLp : L p = (lam * p.1, p.2) := rfl
      rw [hLp, Prod.norm_def, Prod.norm_def]
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hlam_pos]
      refine max_le (mul_le_mul hlam_le (le_max_left _ _) (abs_nonneg _) (by linarith))
        (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hlam_hi))
    have hcd3 : ContDiff ℝ (3 : ℕ) Ze := hZe_cd.of_le (by exact_mod_cast (show 3 ≤ m + 2 by omega))
    refine ⟨by rw [hL_eq]; exact hcd3.comp L.contDiff, fun i hi a => ?_⟩
    rw [hL_eq, L.iteratedFDeriv_comp_right (hcd3.of_le (show ((i : ℕ) : WithTop ℕ∞) ≤ ((3 : ℕ) : WithTop ℕ∞) by exact_mod_cast hi)) a (by exact_mod_cast le_rfl)]
    calc ‖(iteratedFDeriv ℝ i Ze (L a)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ i Ze (L a)‖ * ∏ _l : Fin i, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ δe * lam_hi ^ i := by
          refine mul_le_mul (hZe_bd i (by omega) _) ?_ (by positivity) hδe0
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_pow_left₀ (norm_nonneg _) hL_norm i
      _ ≤ δe * lam_hi ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam_hi hi) hδe0
      _ = lam_hi ^ 3 * δe := mul_comm _ _
  have hlam3_ser : lam_hi ^ 3 * δe ≤ ε_ser := by
    have h1 : lam_hi ^ 3 ≤ lam_hi ^ (m + 2) := pow_le_pow_right₀ hlam_hi (by omega)
    calc lam_hi ^ 3 * δe ≤ lam_hi ^ (m + 2) * δe := mul_le_mul_of_nonneg_right h1 hδe0
      _ ≤ min ε_ser (1 / 4) / 4 := hlam3_δe
      _ ≤ ε_ser / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ ≤ ε_ser := by linarith
  -- Define the difference series terms `d1 n q` and `d2 n q` directly in `(x, y)` coordinates!
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
  let gdiff : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ := fun n q z =>
    P.p (q.2 - z.2) * ((Ze q - Ze (q.1 - lam₁ * z.1, q.2 - z.2)) ^ (n + 1) -
      (Ze q - Ze (q.1 - lam₂ * z.1, q.2 - z.2)) ^ (n + 1))
  let d1 : ℕ → ℝ × ℝ → ℝ := fun n q =>
    (2 * π)⁻¹ * ∫ z, w z.1 * K1 (n + 1) z * gdiff n q z ∂μ
  let d2 : ℕ → ℝ × ℝ → ℝ := fun n q =>
    -(2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * ∫ z, (w' z.1 * K1 n z + w z.1 * K2 n z) * gdiff n q z ∂μ
  have hw_supp : ∀ u : ℝ, d < |u| → w u = 0 ∧ w' u = 0 := fun u hu => by
    have hge : 1 ≤ |u / d| := by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu.le
    have hgt : 1 < |u / d| := by rw [abs_div, abs_of_pos hd_pos, one_lt_div hd_pos]; exact hu
    have h1 : w u = 0 := bump_zero_of_one_le ϱ hge
    have hloc : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 : ℝ)) continuous_const continuous_abs).mem_nhds hgt] with x hx
      exact bump_zero_of_one_le ϱ hx.le
    have h2 : w' u = 0 := by dsimp only [w']; rw [hloc.deriv_eq, deriv_const, mul_zero]
    exact ⟨h1, h2⟩
  have hZe_cd_m1 : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) Ze :=
    hZe_cd.of_le (by exact_mod_cast (show m + 1 ≤ m + 2 by omega))
  have hZe_bd_m1 : ∀ i ≤ m + 1, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe := fun i hi q => hZe_bd i (by omega) q
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by dsimp only [Renv]; linarith [le_max_right (1 : ℝ) (2 * P.hi)])
      (le_max_right 1 (2 * P.hi)))
  have henv_int : Integrable env μ := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_int_le : ∫ z, env z ∂μ ≤ 8 * Renv + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂μ, z ≠ (0, 0) := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by
    have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_meas : Measurable (fun z : ℝ × ℝ => w z.1) := (ϱ.smooth.continuous.comp (continuous_fst.div_const d)).measurable
  have hw'_meas : Measurable (fun z : ℝ × ℝ => w' z.1) :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const d))).measurable
  have hdom2 : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
      (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) * (min 1 (rad z)) ^ (n + 1) ≤
        ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
    intro n z hne
    have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    have h1 : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
      have h1a : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤
          |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)) (by positivity)
      refine h1a.trans ((deriv_bump_rad_le_vc ϱ hMϱ' hhi_pos hd n z).trans ?_)
      split_ifs with hlt_half
      · exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hlt_half
        have hz1_gt1 : 1 < |z.1| := by dsimp only [d₀] at hd; linarith
        have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
        rw [henv_eq]
    have h2 : |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
      have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
      calc |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1)
          ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hw1 z.1) (abs_K2_le n hne) (abs_nonneg _) zero_le_one) (by positivity)
        _ = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ (3 * ((n : ℝ) + 1)) * env z :=
            mul_le_mul h3 (rad_pow_min_le_env_vc hne) (by positivity) (by positivity)
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  -- `C^m` smoothness and derivative bounds on each term `d1 n` and `d2 n`
  have hd1_term : ∀ n : ℕ, ContDiff ℝ (m : ℕ) (d1 n) ∧
      ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (d1 n) q‖ ≤
        ((2 * π)⁻¹ * Mp * (8 * Renv + 16) * max 1 d * |lam₁ - lam₂| * δe) *
          (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := by
    intro n
    let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun q z => w z.1 * K1 (n + 1) z * gdiff n q z
    let Bconst : ℝ := Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n
    let Benv : ℝ × ℝ → ℝ := fun z => Bconst * env z
    have hB_nn : ∀ z, 0 ≤ Benv z := fun z => mul_nonneg (by dsimp only [Bconst]; positivity) (henv_nn z)
    have hB_int : Integrable Benv μ := henv_int.const_mul Bconst
    have hF_cd : ∀ z, ContDiff ℝ (m : ℕ) (fun q => F q z) := fun z => by
      have hm1 : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : m ≤ m + 2)
      refine contDiff_const.mul (((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).mul ?_)
      exact (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1)).sub
        (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1))
    have hF_iter : ∀ i ≤ m, ∀ q z : ℝ × ℝ,
        iteratedFDeriv ℝ i (fun x => F x z) q = (w z.1 * K1 (n + 1) z) • iteratedFDeriv ℝ i (fun x => gdiff n x z) q := by
      intro i hi q z
      have hcd_g : ContDiff ℝ (i : ℕ) (fun x => gdiff n x z) := by
        have hm1 : ((i : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : i ≤ m + 2)
        refine ((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).mul ?_
        exact (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1)).sub
          (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1))
      exact iteratedFDeriv_const_smul_apply (a := w z.1 * K1 (n + 1) z) hcd_g.contDiffAt
    have hF_meas : ∀ i ≤ m, ∀ q : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) q) μ := by
      intro i hi q
      simp_rw [hF_iter i hi q]
      have hker : AEStronglyMeasurable (fun z : ℝ × ℝ => w z.1 * K1 (n + 1) z) μ :=
        (hw_meas.mul (measurable_K1_vc (n + 1))).aestronglyMeasurable
      have hg_cd_joint : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) := by
        have hm1 : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : m ≤ m + 2)
        refine ((hp_cd.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))).mul ?_
        have h1 : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ze (p.1.1 - lam₁ * p.2.1, p.1.2 - p.2.2)) :=
          (hZe_cd.of_le hm1).comp (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)))
        have h2 : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ze (p.1.1 - lam₂ * p.2.1, p.1.2 - p.2.2)) :=
          (hZe_cd.of_le hm1).comp (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)))
        exact ((((hZe_cd.of_le hm1).comp contDiff_fst).sub h1).pow (n + 1)).sub
          ((((hZe_cd.of_le hm1).comp contDiff_fst).sub h2).pow (n + 1))
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hslice : ∀ z : ℝ × ℝ, iteratedFDeriv ℝ i (fun x => gdiff n x z) q =
          (iteratedFDeriv ℝ i (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) (q, z)).compContinuousLinearMap (fun _ => inlL) := fun z => by
        have heq : (fun x : ℝ × ℝ => gdiff n x z) =
            (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n (p + ((0 : ℝ × ℝ), z)).1 (p + ((0 : ℝ × ℝ), z)).2) ∘ ⇑inlL := by
          funext x; simp [inlL]
        rw [heq]
        have h1 := inlL.iteratedFDeriv_comp_right
          (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n (p + ((0 : ℝ × ℝ), z)).1 (p + ((0 : ℝ × ℝ), z)).2)
          ((hg_cd_joint.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hi)) q (i := i) le_rfl
        rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) ((0 : ℝ × ℝ), z) (inlL q)]
        have hpair : inlL q + ((0 : ℝ × ℝ), z) = (q, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hcont_g : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => gdiff n x z) q) := by
        simp_rw [hslice]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
          ((hg_cd_joint.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))
      exact hker.smul hcont_g.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m, ∀ᵐ z ∂μ, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) q‖ ≤ Benv z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne q
      rw [hF_iter i hi q z, norm_smul, Real.norm_eq_abs]
      by_cases hz : |z.1| ≤ d
      · have hgd := norm_iteratedFDeriv_p_mul_lam_diff_pow_le hMp_pos hδe0 hd_pos hlam_hi
          hlam1_pos.le hlam1_le hlam2_pos.le hlam2_le hp_cd hp_bd hZe_cd_m1 hZe_bd_m1 hz n hi q
        have hpow_i : ((n + 2 : ℕ) : ℝ) ^ i ≤ ((n + 2 : ℕ) : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_cast; omega) hi
        have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
        calc |w z.1 * K1 (n + 1) z| * ‖iteratedFDeriv ℝ i (fun x => gdiff n x z) q‖
            ≤ (1 * (rad z)⁻¹ ^ (n + 2)) *
                (Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ i * (max 1 d * |lam₁ - lam₂| * δe) *
                  (2 * lam_hi * δe) ^ n * (min 1 (rad z)) ^ (n + 1)) := by
              rw [abs_mul]
              exact mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (n + 1) hne) (abs_nonneg _) zero_le_one)
                hgd (norm_nonneg _) (by positivity)
          _ ≤ Bconst * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
              have h1 : (2 * lam_hi * δe) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h2lam_δe n
              have h2 : Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ i * (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n ≤
                  Bconst := by dsimp only [Bconst]; gcongr
              have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) by positivity)
              linarith
          _ ≤ Benv z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by dsimp only [Bconst]; positivity)
      · have hw0 := (hw_supp z.1 (lt_of_not_ge hz)).1
        rw [hw0, zero_mul, abs_zero, zero_mul]; exact hB_nn z
    obtain ⟨hcd_int, hbd_int⟩ := contDiff_integral_of_dominated hB_int hB_nn m F hF_cd hF_meas hF_bd
    refine ⟨contDiff_const.mul hcd_int, fun i hi q => ?_⟩
    have hfun : d1 n = (2 * π)⁻¹ • (fun x => ∫ z, F x z ∂μ) := by funext x; simp [d1, F]
    rw [hfun, iteratedFDeriv_const_smul_apply (hcd_int.of_le (by exact_mod_cast hi)).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
    calc (2 * π)⁻¹ * ‖iteratedFDeriv ℝ i (fun x => ∫ z, F x z ∂μ) q‖
        ≤ (2 * π)⁻¹ * ∫ z, Benv z ∂μ := mul_le_mul_of_nonneg_left (hbd_int i hi q) (by positivity)
      _ = (2 * π)⁻¹ * (Bconst * ∫ z, env z ∂μ) := by dsimp only [Benv]; rw [integral_const_mul]
      _ ≤ (2 * π)⁻¹ * (Bconst * (8 * Renv + 16)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henv_int_le (by dsimp only [Bconst]; positivity)) (by positivity)
      _ = ((2 * π)⁻¹ * Mp * (8 * Renv + 16) * max 1 d * |lam₁ - lam₂| * δe) *
            (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := by dsimp only [Bconst]; ring
  have hd2_term : ∀ n : ℕ, ContDiff ℝ (m : ℕ) (d2 n) ∧
      ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (d2 n) q‖ ≤
        ((2 * π)⁻¹ * Mp * K_unif * max 1 d * |lam₁ - lam₂| * δe) *
          (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := by
    intro n
    let ker2 : ℝ × ℝ → ℝ := fun z => -(2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * (w' z.1 * K1 n z + w z.1 * K2 n z)
    let F : ℝ × ℝ → ℝ × ℝ → ℝ := fun q z => ker2 z * gdiff n q z
    let Bconst : ℝ := (2 * π)⁻¹ * (Mϱ' + 3) * Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m *
      (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n
    let Benv : ℝ × ℝ → ℝ := fun z => Bconst * env z
    have hB_nn : ∀ z, 0 ≤ Benv z := fun z => mul_nonneg (by dsimp only [Bconst]; positivity) (henv_nn z)
    have hB_int : Integrable Benv μ := henv_int.const_mul Bconst
    have hF_cd : ∀ z, ContDiff ℝ (m : ℕ) (fun q => F q z) := fun z => by
      have hm1 : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : m ≤ m + 2)
      refine contDiff_const.mul (((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).mul ?_)
      exact (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1)).sub
        (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1))
    have hF_iter : ∀ i ≤ m, ∀ q z : ℝ × ℝ,
        iteratedFDeriv ℝ i (fun x => F x z) q = ker2 z • iteratedFDeriv ℝ i (fun x => gdiff n x z) q := by
      intro i hi q z
      have hcd_g : ContDiff ℝ (i : ℕ) (fun x => gdiff n x z) := by
        have hm1 : ((i : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : i ≤ m + 2)
        refine ((hp_cd.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).mul ?_
        exact (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1)).sub
          (((hZe_cd.of_le hm1).sub ((hZe_cd.of_le hm1).comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)))).pow (n + 1))
      exact iteratedFDeriv_const_smul_apply (a := ker2 z) hcd_g.contDiffAt
    have hF_meas : ∀ i ≤ m, ∀ q : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) q) μ := by
      intro i hi q
      simp_rw [hF_iter i hi q]
      have hker : AEStronglyMeasurable ker2 μ :=
        (measurable_const.mul ((hw'_meas.mul (measurable_K1_vc n)).add (hw_meas.mul (measurable_K2_vc n)))).aestronglyMeasurable
      have hg_cd_joint : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) := by
        have hm1 : ((m : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega : m ≤ m + 2)
        refine ((hp_cd.of_le (by simp)).comp ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))).mul ?_
        have h1 : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ze (p.1.1 - lam₁ * p.2.1, p.1.2 - p.2.2)) :=
          (hZe_cd.of_le hm1).comp (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)))
        have h2 : ContDiff ℝ (m : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Ze (p.1.1 - lam₂ * p.2.1, p.1.2 - p.2.2)) :=
          (hZe_cd.of_le hm1).comp (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)))
        exact ((((hZe_cd.of_le hm1).comp contDiff_fst).sub h1).pow (n + 1)).sub
          ((((hZe_cd.of_le hm1).comp contDiff_fst).sub h2).pow (n + 1))
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hslice : ∀ z : ℝ × ℝ, iteratedFDeriv ℝ i (fun x => gdiff n x z) q =
          (iteratedFDeriv ℝ i (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) (q, z)).compContinuousLinearMap (fun _ => inlL) := fun z => by
        have heq : (fun x : ℝ × ℝ => gdiff n x z) =
            (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n (p + ((0 : ℝ × ℝ), z)).1 (p + ((0 : ℝ × ℝ), z)).2) ∘ ⇑inlL := by
          funext x; simp [inlL]
        rw [heq]
        have h1 := inlL.iteratedFDeriv_comp_right
          (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n (p + ((0 : ℝ × ℝ), z)).1 (p + ((0 : ℝ × ℝ), z)).2)
          ((hg_cd_joint.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hi)) q (i := i) le_rfl
        rw [h1, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => gdiff n p.1 p.2) ((0 : ℝ × ℝ), z) (inlL q)]
        have hpair : inlL q + ((0 : ℝ × ℝ), z) = (q, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hcont_g : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => gdiff n x z) q) := by
        simp_rw [hslice]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
          ((hg_cd_joint.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))
      exact hker.smul hcont_g.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m, ∀ᵐ z ∂μ, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) q‖ ≤ Benv z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne q
      rw [hF_iter i hi q z, norm_smul, Real.norm_eq_abs]
      by_cases hz : |z.1| ≤ d
      · have hgd := norm_iteratedFDeriv_p_mul_lam_diff_pow_le hMp_pos hδe0 hd_pos hlam_hi
          hlam1_pos.le hlam1_le hlam2_pos.le hlam2_le hp_cd hp_bd hZe_cd_m1 hZe_bd_m1 hz n hi q
        have hpow_i : ((n + 2 : ℕ) : ℝ) ^ i ≤ ((n + 2 : ℕ) : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_cast; omega) hi
        have hker : |ker2 z| ≤ (2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) := by
          dsimp only [ker2]
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
            abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc |w' z.1 * K1 n z + w z.1 * K2 n z| ≤ |w' z.1 * K1 n z| + |w z.1 * K2 n z| := abs_add_le _ _
            _ = |w' z.1| * |K1 n z| + |w z.1| * |K2 n z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
        have h1 : (2 * lam_hi * δe) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) h2lam_δe n
        have h2 : Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ i * (max 1 d * |lam₁ - lam₂| * δe) * (2 * lam_hi * δe) ^ n ≤
            Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n := by gcongr
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
        have hnne : ((n : ℝ) + 1) ≠ 0 := by positivity
        calc |ker2 z| * ‖iteratedFDeriv ℝ i (fun x => gdiff n x z) q‖
            ≤ ((2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|)) *
                (Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n *
                  (min 1 (rad z)) ^ (n + 1)) :=
              mul_le_mul hker (hgd.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (norm_nonneg _) (by positivity)
          _ = ((2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m *
                (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n) *
                ((|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ ((2 * π)⁻¹ * ((n : ℝ) + 1)⁻¹ * Mp * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m *
                (max 1 d * |lam₁ - lam₂| * δe) * (1 / 2 : ℝ) ^ n) *
                (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
              mul_le_mul_of_nonneg_left (hdom2 n z hne) (by positivity)
          _ = Benv z := by dsimp only [Benv, Bconst]; field_simp
      · have hw0 := hw_supp z.1 (lt_of_not_ge hz)
        have hk0 : ker2 z = 0 := by dsimp only [ker2]; rw [hw0.1, hw0.2]; ring
        rw [hk0, abs_zero, zero_mul]; exact hB_nn z
    obtain ⟨hcd_int, hbd_int⟩ := contDiff_integral_of_dominated hB_int hB_nn m F hF_cd hF_meas hF_bd
    have hd2_eq : d2 n = fun x => ∫ z, F x z ∂μ := by
      funext x; dsimp only [d2, F, ker2]; rw [← integral_const_mul]; congr 1; funext z; ring
    rw [hd2_eq]
    refine ⟨hcd_int, fun i hi q => (hbd_int i hi q).trans ?_⟩
    dsimp only [Benv]; rw [integral_const_mul]
    calc Bconst * ∫ z, env z ∂μ ≤ Bconst * (8 * Renv + 16) :=
          mul_le_mul_of_nonneg_left henv_int_le (by dsimp only [Bconst]; positivity)
      _ = ((2 * π)⁻¹ * Mp * K_unif * max 1 d * |lam₁ - lam₂| * δe) *
            (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) := by dsimp only [Bconst, K_unif]; ring
  -- Sum both series using `contDiff_tsum_of_dominated`!
  obtain ⟨hS1_cd, hS1_bd⟩ := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * Mp * (8 * Renv + 16) * max 1 d * |lam₁ - lam₂| * δe) *
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) m d1 (fun n => (hd1_term n).1) (fun n => (hd1_term n).2)
  obtain ⟨hS2_cd, hS2_bd⟩ := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * Mp * K_unif * max 1 d * |lam₁ - lam₂| * δe) *
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) m d2 (fun n => (hd2_term n).1) (fun n => (hd2_term n).2)
  -- Identify pointwise with `graphVel(lam₁, Z) - graphVel(lam₂, Z)` on `univ ×ˢ P.E`!
  -- Helper: integrability & summability of `velTerm1`/`velTerm2` for scaled `Ze(lam ·, ·)`.
  have hvel_int_sum : ∀ (lam : ℝ), 0 < lam → lam ≤ lam_hi → ∀ q : ℝ × ℝ,
      let ZeL : ℝ × ℝ → ℝ := fun a => Ze (lam * a.1, a.2)
      let qL : ℝ × ℝ := (q.1 / lam, q.2)
      (∀ k : ℕ, Integrable (fun z => w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) μ) ∧
      Summable (fun k : ℕ => velTerm1 P.hi w P.p ZeL k qL) ∧
      (∀ k : ℕ, Integrable (fun z => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) μ) ∧
      Summable (fun k : ℕ => velTerm2 P.hi w w' P.p ZeL k qL) := by
    intro lam hlam_pos hlam_le q ZeL qL
    have hZeL := hZe_scaled_cd lam hlam_pos hlam_le
    have hZeL_1 : ContDiff ℝ (1 : ℕ) ZeL := hZeL.1.of_le (by norm_cast)
    have hZeL_bd1 : ∀ i ≤ 1, ∀ a, ‖iteratedFDeriv ℝ i ZeL a‖ ≤ lam_hi ^ 3 * δe := fun i hi a => hZeL.2 i (by omega) a
    have h2δL : 2 * (lam_hi ^ 3 * δe) ≤ 1 / 2 := by
      have h1 : lam_hi ^ 3 ≤ lam_hi ^ (m + 2) := pow_le_pow_right₀ hlam_hi (by omega)
      have h2 : lam_hi ^ 3 * δe ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_right h1 hδe0).trans (hlam3_δe.trans (by linarith [min_le_right ε_ser (1 / 4 : ℝ)]))
      linarith
    have hdz : ∀ z : ℝ × ℝ, |ZeL qL - ZeL (qL - z)| ≤ (1 / 2 : ℝ) * min 1 (rad z) := fun z => by
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      by_cases hr : rad z ≤ 1
      · rw [min_eq_right hr]
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ZeL)
          (fun w _ => hZeL_1.differentiable (by simp) w)
          (fun w _ => by
            have h1 := hZeL_bd1 1 le_rfl w
            simpa [norm_iteratedFDeriv_one] using h1)
          convex_univ (mem_univ (qL - z)) (mem_univ qL)
        have hsub : qL - (qL - z) = z := by abel
        rw [hsub, Real.norm_eq_abs] at hmvt
        have hnz : ‖z‖ ≤ rad z := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
            (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1]))
        calc |ZeL qL - ZeL (qL - z)| ≤ lam_hi ^ 3 * δe * ‖z‖ := hmvt
          _ ≤ lam_hi ^ 3 * δe * rad z := mul_le_mul_of_nonneg_left hnz (by positivity)
          _ ≤ (1 / 2 : ℝ) * rad z := mul_le_mul_of_nonneg_right (by linarith) (rad_nonneg z)
      · rw [min_eq_left (le_of_not_ge hr), mul_one]
        have h0a : |ZeL qL| ≤ lam_hi ^ 3 * δe := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZeL_bd1 0 (Nat.zero_le _) qL
        have h0b : |ZeL (qL - z)| ≤ lam_hi ^ 3 * δe := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZeL_bd1 0 (Nat.zero_le _) (qL - z)
        calc |ZeL qL - ZeL (qL - z)| ≤ |ZeL qL| + |ZeL (qL - z)| := abs_sub _ _
          _ ≤ 2 * (lam_hi ^ 3 * δe) := by linarith
          _ ≤ 1 / 2 := h2δL
    have hint1 : ∀ k : ℕ, Integrable (fun z => w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) μ := by
      intro k
      have hm : Measurable (fun z : ℝ × ℝ => w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) :=
        (((hw_meas.mul (measurable_K1_vc (k + 1))).mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hZeL_1.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable)
      refine (henv_int.const_mul (Mp * (1 / 2 : ℝ) ^ (k + 1))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_ne0] with z hne
      have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hpow : |ZeL qL - ZeL (qL - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz z) (k + 1)
      calc |w z.1| * |K1 (k + 1) z| * |P.p (qL.2 - z.2)| * |ZeL qL - ZeL (qL - z)| ^ (k + 1)
          ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
            mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
              (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by positivity)
    have hsum1 : Summable (fun k : ℕ => velTerm1 P.hi w P.p ZeL k qL) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _) fun k => ?_
      rw [Real.norm_eq_abs]; unfold velTerm1
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have hle : |∫ z, w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1) ∂μ| ≤
          Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
        calc _ ≤ ∫ z, |w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z, Mp * (1 / 2 : ℝ) ^ (k + 1) * env z ∂μ := by
              refine integral_mono_ae (hint1 k).abs (henv_int.const_mul _) ?_
              filter_upwards [hae_ne0] with z hne
              have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
              have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
              rw [abs_mul, abs_mul, abs_mul, abs_pow]
              have hpow : |ZeL qL - ZeL (qL - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz z) (k + 1)
              calc |w z.1| * |K1 (k + 1) z| * |P.p (qL.2 - z.2)| * |ZeL qL - ZeL (qL - z)| ^ (k + 1)
                  ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                    mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
                      (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
                _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
                _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by positivity)
          _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ∫ z, env z ∂μ := integral_const_mul _ _
          _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := mul_le_mul_of_nonneg_left henv_int_le (by positivity)
      calc (2 * π)⁻¹ * |∫ z in S, w z.1 * K1 (k + 1) z * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)|
          ≤ (2 * π)⁻¹ * (Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by ring
    have hint2 : ∀ k : ℕ, Integrable (fun z => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) μ := by
      intro k
      have hm : Measurable (fun z : ℝ × ℝ => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)) :=
        ((((hw'_meas.mul (measurable_K1_vc k)).add (hw_meas.mul (measurable_K2_vc k))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hZeL_1.continuous.comp (continuous_const.sub continuous_id))).pow (k + 1)).measurable)
      refine (henv_int.const_mul (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hae_ne0] with z hne
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
        calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
          _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
      have hpow : |ZeL qL - ZeL (qL - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz z) (k + 1)
      calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (qL.2 - z.2)| * |ZeL qL - ZeL (qL - z)| ^ (k + 1)
          ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
            mul_le_mul (mul_le_mul hker (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
            mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
        _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
    have hsum2 : Summable (fun k : ℕ => velTerm2 P.hi w w' P.p ZeL k qL) := by
      refine Summable.of_norm_bounded (g := fun k : ℕ => (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _) fun k => ?_
      rw [Real.norm_eq_abs]; unfold velTerm2
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
      have hle : |∫ z, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1) ∂μ| ≤
          Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
        calc _ ≤ ∫ z, |(w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)| ∂μ :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z, Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z ∂μ := by
              refine integral_mono_ae (hint2 k).abs (henv_int.const_mul _) ?_
              filter_upwards [hae_ne0] with z hne
              rw [abs_mul, abs_mul, abs_pow]
              have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
                calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
                  _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
              have hpow : |ZeL qL - ZeL (qL - z)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
                rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz z) (k + 1)
              calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (qL.2 - z.2)| * |ZeL qL - ZeL (qL - z)| ^ (k + 1)
                  ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                    mul_le_mul (mul_le_mul hker (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
                _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
                _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
                    mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
                _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
          _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * ∫ z, env z ∂μ := integral_const_mul _ _
          _ ≤ Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) :=
              mul_le_mul_of_nonneg_left henv_int_le (by positivity)
      have hnne : ((k : ℝ) + 1) ≠ 0 := by positivity
      calc (2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * |∫ z in S, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (qL.2 - z.2) * (ZeL qL - ZeL (qL - z)) ^ (k + 1)|
          ≤ (2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by field_simp
    exact ⟨hint1, hsum1, hint2, hsum2⟩
  have hpoint : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      graphVel ϱ (some d) P lam₁ Z q - graphVel ϱ (some d) P lam₂ Z q =
        (∑' n : ℕ, d1 n q, ∑' n : ℕ, d2 n q) := by
    intro q hq
    have h0_eq : graphVel ϱ (some d) P lam₁ (fun _ => 0) q = graphVel ϱ (some d) P lam₂ (fun _ => 0) q :=
      graphVel_zero_indep_lam ϱ hP d lam₁ lam₂ q
    have hsplit : graphVel ϱ (some d) P lam₁ Z q - graphVel ϱ (some d) P lam₂ Z q =
        (graphVel ϱ (some d) P lam₁ Z q - graphVel ϱ (some d) P lam₁ (fun _ => 0) q) -
        (graphVel ϱ (some d) P lam₂ Z q - graphVel ϱ (some d) P lam₂ (fun _ => 0) q) := by
      rw [h0_eq]; abel
    have hsc1 := graphVel_scaleX_eq ϱ (some d) P hlam1_pos.ne' Z q
    have hsc10 := graphVel_scaleX_eq ϱ (some d) P hlam1_pos.ne' (fun _ => 0) q
    have hsc2 := graphVel_scaleX_eq ϱ (some d) P hlam2_pos.ne' Z q
    have hsc20 := graphVel_scaleX_eq ϱ (some d) P hlam2_pos.ne' (fun _ => 0) q
    have hZe1 := hZe_scaled_cd lam₁ hlam1_pos hlam1_le
    have hZe2 := hZe_scaled_cd lam₂ hlam2_pos hlam2_le
    have hser1 := hSer hd (by positivity) hlam3_ser
      (Z := fun a => Z (lam₁ * a.1, a.2)) (Ze := fun a => Ze (lam₁ * a.1, a.2))
      hZe1.1 hZe1.2 (fun a ha => hZe_eq (lam₁ * a.1, a.2) ⟨mem_univ _, ha.2⟩) (a := (q.1 / lam₁, q.2)) hq.2
    have hser2 := hSer hd (by positivity) hlam3_ser
      (Z := fun a => Z (lam₂ * a.1, a.2)) (Ze := fun a => Ze (lam₂ * a.1, a.2))
      hZe2.1 hZe2.2 (fun a ha => hZe_eq (lam₂ * a.1, a.2) ⟨mem_univ _, ha.2⟩) (a := (q.1 / lam₂, q.2)) hq.2
    obtain ⟨hi1_1, hs1_1, hi2_1, hs2_1⟩ := hvel_int_sum lam₁ hlam1_pos hlam1_le q
    obtain ⟨hi1_2, hs1_2, hi2_2, hs2_2⟩ := hvel_int_sum lam₂ hlam2_pos hlam2_le q
    rw [hsplit, hsc1, hsc10, hsc2, hsc20, hser1, hser2]
    have hcoord : ∀ (lam : ℝ), lam ≠ 0 → ∀ z : ℝ × ℝ,
        (lam * (q.1 / lam), q.2) = q ∧ (lam * (q.1 / lam - z.1), q.2 - z.2) = (q.1 - lam * z.1, q.2 - z.2) :=
      fun lam hne z => ⟨by ext <;> simp [mul_div_cancel₀ _ hne], by ext <;> simp [mul_sub, mul_div_cancel₀ _ hne]⟩
    ext
    · simp only [Prod.fst_sub]
      rw [← hs1_1.tsum_sub hs1_2]
      refine tsum_congr fun n => ?_
      unfold velTerm1; dsimp only [d1, gdiff]
      rw [← mul_sub]; congr 1
      have hsub := (integral_sub (hi1_1 n) (hi1_2 n)).symm
      refine hsub.trans ?_
      congr 1; funext z
      obtain ⟨h1a, h1b⟩ := hcoord lam₁ hlam1_pos.ne' z
      obtain ⟨h2a, h2b⟩ := hcoord lam₂ hlam2_pos.ne' z
      simp only [Prod.fst_sub, Prod.snd_sub, h1a, h1b, h2a, h2b]; ring
    · simp only [Prod.snd_sub]
      rw [← hs2_1.tsum_sub hs2_2]
      refine tsum_congr fun n => ?_
      unfold velTerm2; dsimp only [d2, gdiff]
      rw [← mul_sub]; congr 1
      have hsub := (integral_sub (hi2_1 n) (hi2_2 n)).symm
      refine hsub.trans ?_
      congr 1; funext z
      obtain ⟨h1a, h1b⟩ := hcoord lam₁ hlam1_pos.ne' z
      obtain ⟨h2a, h2b⟩ := hcoord lam₂ hlam2_pos.ne' z
      simp only [Prod.fst_sub, Prod.snd_sub, h1a, h1b, h2a, h2b]; ring
  have hK1_le : 8 * Renv + 16 ≤ K_unif := by
    have hRenv_pos : 0 < 8 * Renv + 16 := by dsimp only [Renv]; positivity
    dsimp only [K_unif]; nlinarith
  have htsum1_le : ∑' n : ℕ, ((2 * π)⁻¹ * Mp * (8 * Renv + 16) * max 1 d * |lam₁ - lam₂| * δe) *
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) ≤ C * max 1 d * |lam₁ - lam₂| * δ := by
    rw [tsum_mul_left]
    have hC_eq : C * max 1 d * |lam₁ - lam₂| * δ =
        ((2 * π)⁻¹ * Mp * K_unif * max 1 d * |lam₁ - lam₂| * δe) * S_poly := by
      dsimp only [C, δe]; ring
    rw [hC_eq]
    exact mul_le_mul_of_nonneg_right (by gcongr) hS_poly_pos.le
  have htsum2_eq : ∑' n : ℕ, ((2 * π)⁻¹ * Mp * K_unif * max 1 d * |lam₁ - lam₂| * δe) *
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ n) = C * max 1 d * |lam₁ - lam₂| * δ := by
    rw [tsum_mul_left]; dsimp only [C, S_poly, δe]; ring
  constructor
  · exact CmLe_congr (fun q hq => (congrArg Prod.fst (hpoint q hq)).symm)
      (CmLe_of_contDiff hP hS1_cd fun i hi q _ => (hS1_bd i hi q).trans htsum1_le)
  · exact CmLe_congr (fun q hq => (congrArg Prod.snd (hpoint q hq)).symm)
      (CmLe_of_contDiff hP hS2_cd fun i hi q _ => (hS2_bd i hi q).trans htsum2_eq.le)

/-! ### 3. Joint `(λ, Z)` bounds for `some d` and `none`, and continuity in time -/

/-- Joint `C^m` difference bound for `graphVel ϱ (some d) P lam₁ Z₁ - graphVel ϱ (some d) P lam₂ Z₂`. -/
theorem graphVel_cut_sub_both_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N d lam_hi lam₁ lam₂ : ℝ), 0 < N → d₀ ≤ d → 1 ≤ lam_hi →
        0 < lam₁ → lam₁ ≤ lam_hi → 0 < lam₂ → lam₂ ≤ lam_hi →
        ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (δ η : ℝ),
          PerX N Z₁ → PerX N Z₂ →
          0 ≤ δ → lam_hi ^ (m + 2) * δ ≤ ε →
          0 ≤ η → lam_hi ^ (m + 2) * η ≤ ε →
          CmLe P (m + 2) Z₂ δ → CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) η →
          CmLe2 P m (fun q => graphVel ϱ (some d) P lam₁ Z₁ q - graphVel ϱ (some d) P lam₂ Z₂ q)
            (C * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d * |lam₁ - lam₂| * δ)) := by
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hSubZ⟩ := graphVel_cut_sub_Z_cm ϱ hP m hm
  obtain ⟨C₂, ε₂, d₂, hC₂, hε₂, hd₂, hSubL⟩ := graphVel_cut_sub_lam_cm ϱ hP m (by omega)
  refine ⟨max C₁ C₂, min ε₁ ε₂, max d₁ d₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    lt_min hε₁ hε₂, lt_of_lt_of_le hd₁ (le_max_left _ _),
    fun N d lam_hi lam₁ lam₂ hN hd hlam_hi hlam1_pos hlam1_le hlam2_pos hlam2_le Z₁ Z₂ δ η hper1 hper2 hδ0 hδle hη0 hηle hZ2 hDiff => ?_⟩
  have hmax_le : max 1 lam₁ ≤ lam_hi := max_le hlam_hi hlam1_le
  have hpow_le : (max 1 lam₁) ^ (m + 2) ≤ lam_hi ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax_le _
  have hδ1 : (max 1 lam₁) ^ (m + 2) * δ ≤ ε₁ :=
    (mul_le_mul_of_nonneg_right hpow_le hδ0).trans (hδle.trans (min_le_left _ _))
  have hη1 : (max 1 lam₁) ^ (m + 2) * η ≤ ε₁ :=
    (mul_le_mul_of_nonneg_right hpow_le hη0).trans (hηle.trans (min_le_left _ _))
  have h1 := hSubZ N d lam₁ hN ((le_max_left _ _).trans hd) hlam1_pos Z₁ Z₂ δ η hper1 hper2 hδ0 hδ1 hη0 hη1 hZ2 hDiff
  have h2 := hSubL d lam_hi lam₁ lam₂ ((le_max_right _ _).trans hd) hlam_hi hlam1_pos hlam1_le hlam2_pos hlam2_le Z₂ δ
    hδ0 (hδle.trans (min_le_right _ _)) hZ2
  have h1m : CmLe2 P m (fun q => graphVel ϱ (some d) P lam₁ Z₁ q - graphVel ϱ (some d) P lam₁ Z₂ q)
      (max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η)) := by
    have hle : C₁ * (max 1 (1 / lam₁)) ^ (m + 1) * (max 1 lam₁) ^ (m + 2) * η ≤
        max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η) := by
      have hc : C₁ ≤ max C₁ C₂ := le_max_left _ _
      calc C₁ * (max 1 (1 / lam₁)) ^ (m + 1) * (max 1 lam₁) ^ (m + 2) * η
          ≤ max C₁ C₂ * (max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η := by gcongr
        _ = max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η) := by ring
    exact ⟨CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle h1.1),
      CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle h1.2)⟩
  have h2m : CmLe2 P m (fun q => graphVel ϱ (some d) P lam₁ Z₂ q - graphVel ϱ (some d) P lam₂ Z₂ q)
      (max C₁ C₂ * (max 1 d * |lam₁ - lam₂| * δ)) := by
    have hle : C₂ * max 1 d * |lam₁ - lam₂| * δ ≤ max C₁ C₂ * (max 1 d * |lam₁ - lam₂| * δ) := by
      have hc : C₂ ≤ max C₁ C₂ := le_max_right _ _
      calc C₂ * max 1 d * |lam₁ - lam₂| * δ
          = C₂ * (max 1 d * |lam₁ - lam₂| * δ) := by ring
        _ ≤ max C₁ C₂ * (max 1 d * |lam₁ - lam₂| * δ) := by gcongr
    exact ⟨CmLe_mono_C hle h2.1, CmLe_mono_C hle h2.2⟩
  have hadd1 := CmLe_add hP h1m.1 h2m.1
  have hadd2 := CmLe_add hP h1m.2 h2m.2
  have hsum : max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η) +
      max C₁ C₂ * (max 1 d * |lam₁ - lam₂| * δ) =
      max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d * |lam₁ - lam₂| * δ) := by ring
  rw [hsum] at hadd1 hadd2
  exact ⟨CmLe_congr (fun q _ => by simp only [Prod.fst_sub]; ring) hadd1,
    CmLe_congr (fun q _ => by simp only [Prod.snd_sub]; ring) hadd2⟩

/-- Joint `C^m` difference bound for the full velocity `graphVel ϱ none P lam₁ Z₁ - graphVel ϱ none P lam₂ Z₂`
via truncation at any large `d' ≥ d₀` (so taking `d' → ∞` yields uniform `C^m` continuity in `(λ, Z)`). -/
theorem graphVel_none_sub_both_cm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N d' lam_hi lam₁ lam₂ : ℝ), 0 < N → d₀ ≤ d' → 1 ≤ lam_hi →
        0 < lam₁ → lam₁ ≤ lam_hi → 0 < lam₂ → lam₂ ≤ lam_hi →
        ∀ (Z₁ Z₂ : ℝ × ℝ → ℝ) (δ₁ δ₂ η : ℝ),
          PerX N Z₁ → PerX N Z₂ →
          0 ≤ δ₁ → lam_hi ^ (m + 2) * δ₁ ≤ ε →
          0 ≤ δ₂ → lam_hi ^ (m + 2) * δ₂ ≤ ε →
          0 ≤ η → lam_hi ^ (m + 2) * η ≤ ε →
          CmLe P (m + 2) Z₁ δ₁ → CmLe P (m + 2) Z₂ δ₂ → CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) η →
          CmLe2 P m (fun q => graphVel ϱ none P lam₁ Z₁ q - graphVel ϱ none P lam₂ Z₂ q)
            (C * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁ +
                (max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂) +
              (max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂)) := by
  obtain ⟨C₁, ε₁, d₁, hC₁, hε₁, hd₁, hTail⟩ := graphVel_cut_vs_full_lam ϱ hP m hm
  obtain ⟨C₂, ε₂, d₂, hC₂, hε₂, hd₂, hBoth⟩ := graphVel_cut_sub_both_cm ϱ hP m hm
  refine ⟨max C₁ C₂, min ε₁ ε₂, max d₁ d₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    lt_min hε₁ hε₂, lt_of_lt_of_le hd₁ (le_max_left _ _),
    fun N d' lam_hi lam₁ lam₂ hN hd' hlam_hi hlam1_pos hlam1_le hlam2_pos hlam2_le Z₁ Z₂ δ₁ δ₂ η
      hper1 hper2 hδ1_0 hδ1_le hδ2_0 hδ2_le hη0 hηle hZ1 hZ2 hDiff => ?_⟩
  have hmax1 : (max 1 lam₁) ^ (m + 2) ≤ lam_hi ^ (m + 2) := pow_le_pow_left₀ (by positivity) (max_le hlam_hi hlam1_le) _
  have hmax2 : (max 1 lam₂) ^ (m + 2) ≤ lam_hi ^ (m + 2) := pow_le_pow_left₀ (by positivity) (max_le hlam_hi hlam2_le) _
  have ht1 := hTail N d' lam₁ hN ((le_max_left _ _).trans hd') hlam1_pos Z₁ δ₁ hper1 hδ1_0
    ((mul_le_mul_of_nonneg_right hmax1 hδ1_0).trans (hδ1_le.trans (min_le_left _ _))) hZ1
  have ht2 := hTail N d' lam₂ hN ((le_max_left _ _).trans hd') hlam2_pos Z₂ δ₂ hper2 hδ2_0
    ((mul_le_mul_of_nonneg_right hmax2 hδ2_0).trans (hδ2_le.trans (min_le_left _ _))) hZ2
  have hb := hBoth N d' lam_hi lam₁ lam₂ hN ((le_max_right _ _).trans hd') hlam_hi hlam1_pos hlam1_le hlam2_pos hlam2_le
    Z₁ Z₂ δ₂ η hper1 hper2 hδ2_0 (hδ2_le.trans (min_le_right _ _)) hη0 (hηle.trans (min_le_right _ _)) hZ2 hDiff
  have ht1m : CmLe2 P m (fun q => (graphVel ϱ (some d') P lam₁ Z₁ q - graphVel ϱ (some d') P lam₁ (fun _ => 0) q) -
      (graphVel ϱ none P lam₁ Z₁ q - graphVel ϱ none P lam₁ (fun _ => 0) q))
      (max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁))) := by
    have hle : C₁ * (max 1 (1 / lam₁)) ^ (m + 1) * (max 1 lam₁) ^ (m + 2) * δ₁ / d' ≤
        max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁)) := by
      have hc : C₁ ≤ max C₁ C₂ := le_max_left _ _
      have hd'_pos : 0 < d' := lt_of_lt_of_le (lt_of_lt_of_le hd₁ (le_max_left _ _)) hd'
      calc C₁ * (max 1 (1 / lam₁)) ^ (m + 1) * (max 1 lam₁) ^ (m + 2) * δ₁ / d'
          = C₁ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * (max 1 lam₁) ^ (m + 2) * δ₁)) := by ring
        _ ≤ max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁)) := by gcongr
    exact ⟨CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle ht1.1),
      CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle ht1.2)⟩
  have ht2m : CmLe2 P m (fun q => (graphVel ϱ (some d') P lam₂ Z₂ q - graphVel ϱ (some d') P lam₂ (fun _ => 0) q) -
      (graphVel ϱ none P lam₂ Z₂ q - graphVel ϱ none P lam₂ (fun _ => 0) q))
      (max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂))) := by
    have hle : C₁ * (max 1 (1 / lam₂)) ^ (m + 1) * (max 1 lam₂) ^ (m + 2) * δ₂ / d' ≤
        max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂)) := by
      have hc : C₁ ≤ max C₁ C₂ := le_max_left _ _
      have hd'_pos : 0 < d' := lt_of_lt_of_le (lt_of_lt_of_le hd₁ (le_max_left _ _)) hd'
      calc C₁ * (max 1 (1 / lam₂)) ^ (m + 1) * (max 1 lam₂) ^ (m + 2) * δ₂ / d'
          = C₁ * ((1 / d') * ((max 1 (1 / lam₂)) ^ (m + 1) * (max 1 lam₂) ^ (m + 2) * δ₂)) := by ring
        _ ≤ max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂)) := by gcongr
    exact ⟨CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle ht2.1),
      CmLe_mono_m (Nat.le_succ m) (CmLe_mono_C hle ht2.2)⟩
  have hbm : CmLe2 P m (fun q => graphVel ϱ (some d') P lam₁ Z₁ q - graphVel ϱ (some d') P lam₂ Z₂ q)
      (max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂)) := by
    have hc : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hle : C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂) ≤
        max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂) := by gcongr
    exact ⟨CmLe_mono_C hle hb.1, CmLe_mono_C hle hb.2⟩
  have hcomb1 := CmLe_add hP (CmLe_sub hP ht2m.1 ht1m.1) hbm.1
  have hcomb2 := CmLe_add hP (CmLe_sub hP ht2m.2 ht1m.2) hbm.2
  have hB_eq : max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂)) +
      max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁)) +
      max C₁ C₂ * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂) =
      max C₁ C₂ * ((1 / d') * ((max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₁ +
          (max 1 (1 / lam₂)) ^ (m + 1) * lam_hi ^ (m + 2) * δ₂) +
        (max 1 (1 / lam₁)) ^ (m + 1) * lam_hi ^ (m + 2) * η + max 1 d' * |lam₁ - lam₂| * δ₂) := by ring
  rw [hB_eq] at hcomb1 hcomb2
  have hpt : ∀ q : ℝ × ℝ,
      (((graphVel ϱ (some d') P lam₂ Z₂ q - graphVel ϱ (some d') P lam₂ (fun _ => 0) q) -
          (graphVel ϱ none P lam₂ Z₂ q - graphVel ϱ none P lam₂ (fun _ => 0) q)) -
        ((graphVel ϱ (some d') P lam₁ Z₁ q - graphVel ϱ (some d') P lam₁ (fun _ => 0) q) -
          (graphVel ϱ none P lam₁ Z₁ q - graphVel ϱ none P lam₁ (fun _ => 0) q))) +
        (graphVel ϱ (some d') P lam₁ Z₁ q - graphVel ϱ (some d') P lam₂ Z₂ q) =
      graphVel ϱ none P lam₁ Z₁ q - graphVel ϱ none P lam₂ Z₂ q := fun q => by
    have h0n : graphVel ϱ none P lam₁ (fun _ => 0) q = graphVel ϱ none P lam₂ (fun _ => 0) q := by
      rw [graphVel_none_zero_eq ϱ hP lam₁ q, graphVel_none_zero_eq ϱ hP lam₂ q]
    have h0d : graphVel ϱ (some d') P lam₁ (fun _ => 0) q = graphVel ϱ (some d') P lam₂ (fun _ => 0) q :=
      graphVel_zero_indep_lam ϱ hP d' lam₁ lam₂ q
    rw [h0n, h0d]; abel
  exact ⟨CmLe_congr (fun q _ => by simpa only [Prod.fst_add, Prod.fst_sub] using congrArg Prod.fst (hpt q)) hcomb1,
    CmLe_congr (fun q _ => by simpa only [Prod.snd_add, Prod.snd_sub] using congrArg Prod.snd (hpt q)) hcomb2⟩

/-- Pointwise continuity in time `s ↦ graphVel ϱ (some d) P (lam s) (Z s) q` on `I` for any
fixed `q ∈ univ ×ˢ P.E`, when `lam` is continuous and positive on `I`, `Z` is jointly continuous
on `I ×ˢ (univ ×ˢ P.E)`, and `Z s` is uniformly small in `CmLe P 3`. -/
theorem graphVel_cut_continuousOn_time (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (I : Set ℝ) (d lam_hi δ : ℝ) (lam : ℝ → ℝ) (Z : ℝ → ℝ × ℝ → ℝ),
        4 * (P.hi + 1) ≤ d → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε →
        ContinuousOn lam I → (∀ s ∈ I, 0 < lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (I ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ I, CmLe P 3 (Z s) δ) →
        ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
          ContinuousOn (fun s => graphVel ϱ (some d) P (lam s) (Z s) q) I := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨hp_cd, hp_zero, Mp, hMp_pos, hp_bd⟩ := profile_p_bounds_vc hP 1
  have hp_bd0 : ∀ y : ℝ, |P.p y| ≤ Mp := fun y => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hp_bd 0 (Nat.zero_le _) y
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 3
  obtain ⟨ε_ser, hε_ser_pos, _, hSer⟩ := graphVel_cut_sub_zero_eq_series_pub ϱ hP
  have hϱ'_ex : ∃ Mϱ' : ℝ, 0 ≤ Mϱ' ∧ ∀ u : ℝ, |deriv ϱ.toFun u| ≤ Mϱ' := by
    have hcont : Continuous (fun u => |deriv ϱ.toFun u|) := (ϱ.smooth.continuous_deriv (by simp)).abs
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
    refine ⟨max 0 |deriv ϱ.toFun u₀|, le_max_left _ _, fun u => ?_⟩
    by_cases hu : |u| ≤ 2
    · exact (hu₀ (abs_le.mp hu)).trans (le_max_right _ _)
    · have hloc : ϱ.toFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (f := fun _ : ℝ => (1 : ℝ)) continuous_const continuous_abs).mem_nhds
          (show (1 : ℝ) < |u| by linarith [lt_of_not_ge hu])] with x hx
        exact bump_zero_of_one_le ϱ hx.le
      rw [hloc.deriv_eq, deriv_const, abs_zero]; exact le_max_left _ _
  obtain ⟨Mϱ', hMϱ'_nn, hMϱ'⟩ := hϱ'_ex
  let ε : ℝ := min ε_ser (1 / 4) / (4 * C_ext)
  refine ⟨ε, by dsimp only [ε]; positivity,
    fun I d lam_hi δ lam Z hd hlam_hi hδ0 hδle hlam_cont hlam_bd hZ_cont hZ_cm q hq => ?_⟩
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP.lo_pos
  let Ze : ℝ → ℝ × ℝ → ℝ := fun s => StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 3 (Z s)
  let δe : ℝ := C_ext * δ
  have hδe0 : 0 ≤ δe := by dsimp only [δe]; positivity
  have hlam3_δe : lam_hi ^ 3 * δe ≤ min ε_ser (1 / 4) / 4 := by
    have h1 : lam_hi ^ 3 * δ ≤ min ε_ser (1 / 4) / (4 * C_ext) := hδle
    dsimp only [δe]
    calc lam_hi ^ 3 * (C_ext * δ) = C_ext * (lam_hi ^ 3 * δ) := by ring
      _ ≤ C_ext * (min ε_ser (1 / 4) / (4 * C_ext)) := mul_le_mul_of_nonneg_left h1 hC_ext_pos.le
      _ = min ε_ser (1 / 4) / 4 := by field_simp [hC_ext_pos.ne']
  have hlam3_ser : lam_hi ^ 3 * δe ≤ ε_ser :=
    hlam3_δe.trans ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (by linarith))
  have h2δL : 2 * (lam_hi ^ 3 * δe) ≤ 1 / 2 := by
    have h1 : lam_hi ^ 3 * δe ≤ 1 / 16 := hlam3_δe.trans (by linarith [min_le_right ε_ser (1 / 4 : ℝ)])
    linarith
  have hZe_props : ∀ s ∈ I, ContDiff ℝ (3 : ℕ) (Ze s) ∧
      (∀ i ≤ 3, ∀ a, ‖iteratedFDeriv ℝ i (Ze s) a‖ ≤ δe) ∧
      (∀ a ∈ (univ : Set ℝ) ×ˢ P.E, Ze s a = Z s a) := fun s hs => by
    have hZ_cd' : ContDiffOn ℝ (3 : ℕ) (Z s) ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
      rw [← hE_eq]; exact (hZ_cm s hs).1
    have hZ_bd' : ∀ i ≤ 3, ∀ a ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
        ‖iteratedFDerivWithin ℝ i (Z s) ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) a‖ ≤ δ := by
      rw [← hE_eq]; exact (hZ_cm s hs).2
    have h := hExt (Z s) δ hδ0 hZ_cd' hZ_bd'
    exact ⟨h.1, h.2, fun a ha => StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 3 (Z s) (by rw [← hE_eq]; exact ha.2)⟩
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let Renv : ℝ := max 1 (2 * P.hi)
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_all := integrable_strip_env (le_max_left 1 (2 * P.hi))
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-Renv) Renv :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by dsimp only [Renv]; linarith [le_max_right (1 : ℝ) (2 * P.hi)])
      (le_max_right 1 (2 * P.hi)))
  have henv_int : Integrable env μ := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_int_le : ∫ z, env z ∂μ ≤ 8 * Renv + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂μ, z ≠ (0, 0) := ae_restrict_of_ae (by rw [ae_iff]; simp)
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
  have hw1 : ∀ u, |w u| ≤ 1 := fun u => by have h := ϱ.range (u / d); rw [abs_of_nonneg h.1]; exact h.2
  have hw_meas : Measurable (fun z : ℝ × ℝ => w z.1) := (ϱ.smooth.continuous.comp (continuous_fst.div_const d)).measurable
  have hw'_meas : Measurable (fun z : ℝ × ℝ => w' z.1) :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const d))).measurable
  have hdom2 : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
      (|w' z.1| * |K1 n z| + |w z.1| * |K2 n z|) * (min 1 (rad z)) ^ (n + 1) ≤
        ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
    intro n z hne
    have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    have h1 : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
      have h1a : |w' z.1| * |K1 n z| * (min 1 (rad z)) ^ (n + 1) ≤
          |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _)) (by positivity)
      refine h1a.trans ((deriv_bump_rad_le_vc ϱ hMϱ' hhi_pos hd n z).trans ?_)
      split_ifs with hlt_half
      · exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hlt_half
        have hz1_gt1 : 1 < |z.1| := by linarith
        have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
        rw [henv_eq]
    have h2 : |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1) ≤ 3 * ((n : ℝ) + 1) * env z := by
      have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
      calc |w z.1| * |K2 n z| * (min 1 (rad z)) ^ (n + 1)
          ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hw1 z.1) (abs_K2_le n hne) (abs_nonneg _) zero_le_one) (by positivity)
        _ = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ (3 * ((n : ℝ) + 1)) * env z := mul_le_mul h3 (rad_pow_min_le_env_vc hne) (by positivity) (by positivity)
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  -- Key observation: `P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2))^(k+1)` equals
  -- `P.p (q.2 - z.2) * (Z s q - Z s (q.1 - lam s * z.1, q.2 - z.2))^(k+1)` for ALL `z`!
  have hp_memE : ∀ z : ℝ × ℝ, P.p (q.2 - z.2) ≠ 0 → q.2 - z.2 ∈ P.E := fun z hne => by
    have hmem : |q.2 - z.2| ∈ Ioo P.lo P.hi := by
      by_contra hnot; exact hne (hp_zero _ hnot)
    exact ⟨hmem.1.le, hmem.2.le⟩
  have hdz_bd : ∀ s ∈ I, ∀ z : ℝ × ℝ, |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ≤ (1 / 2 : ℝ) * min 1 (rad z) := by
    intro s hs z
    obtain ⟨hcd, hbd, _⟩ := hZe_props s hs
    have hlam_p := (hlam_bd s hs).1
    have hlam_le := (hlam_bd s hs).2
    have hcd1 : ContDiff ℝ (1 : ℕ) (Ze s) := hcd.of_le (by norm_cast)
    have hδe_le : lam_hi * δe ≤ 1 / 4 := by
      have h1 : lam_hi ≤ lam_hi ^ 3 := le_self_pow₀ hlam_hi (by omega)
      have h2 : lam_hi * δe ≤ 1 / 16 := (mul_le_mul_of_nonneg_right h1 hδe0).trans
        (hlam3_δe.trans (by linarith [min_le_right ε_ser (1 / 4 : ℝ)]))
      linarith
    by_cases hr : rad z ≤ 1
    · rw [min_eq_right hr]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Ze s)
        (fun a _ => hcd1.differentiable (by simp) a)
        (fun a _ => by simpa [norm_iteratedFDeriv_one] using hbd 1 (by omega) a)
        convex_univ (mem_univ (q.1 - lam s * z.1, q.2 - z.2)) (mem_univ q)
      have hsub : q - (q.1 - lam s * z.1, q.2 - z.2) = (lam s * z.1, z.2) := by ext <;> simp
      rw [hsub, Real.norm_eq_abs] at hmvt
      have hnc : ‖(lam s * z.1, z.2)‖ ≤ lam_hi * rad z := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hlam_p]
        have hz1 : |z.1| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
        have hz2 : |z.2| ≤ rad z := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
        exact max_le (mul_le_mul hlam_le hz1 (abs_nonneg _) (by linarith)) (hz2.trans (le_mul_of_one_le_left (rad_nonneg z) hlam_hi))
      calc |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ≤ δe * (lam_hi * rad z) :=
            hmvt.trans (mul_le_mul_of_nonneg_left hnc hδe0)
        _ = (lam_hi * δe) * rad z := by ring
        _ ≤ (1 / 2 : ℝ) * rad z := mul_le_mul_of_nonneg_right (by linarith) (rad_nonneg z)
    · rw [min_eq_left (le_of_not_ge hr), mul_one]
      have h0a : |Ze s q| ≤ δe := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd 0 (Nat.zero_le _) q
      have h0b : |Ze s (q.1 - lam s * z.1, q.2 - z.2)| ≤ δe := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hbd 0 (Nat.zero_le _) (q.1 - lam s * z.1, q.2 - z.2)
      have hδe_le4 : δe ≤ 1 / 4 := by
        have : δe ≤ lam_hi * δe := le_mul_of_one_le_left hδe0 hlam_hi
        linarith
      calc |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ≤ |Ze s q| + |Ze s (q.1 - lam s * z.1, q.2 - z.2)| := abs_sub _ _
        _ ≤ 2 * δe := by linarith
        _ ≤ 1 / 2 := by linarith
  -- Express `graphVel ϱ (some d) P (lam s) (Z s) q` as constant + `tsum` of continuous functions on `I`!
  let c0 : ℝ × ℝ := graphVel ϱ (some d) P 1 (fun _ => 0) q
  let t1 : ℕ → ℝ → ℝ := fun k s =>
    (2 * π)⁻¹ * ∫ z, w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ
  let t2 : ℕ → ℝ → ℝ := fun k s =>
    -(2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * ∫ z, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) *
      (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ
  have hrep : ∀ s ∈ I, graphVel ϱ (some d) P (lam s) (Z s) q = c0 + (∑' k : ℕ, t1 k s, ∑' k : ℕ, t2 k s) := by
    intro s hs
    have hlam_p := (hlam_bd s hs).1
    have hlam_le := (hlam_bd s hs).2
    obtain ⟨hcd, hbd, heq⟩ := hZe_props s hs
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (lam s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL_norm : ‖L‖ ≤ lam_hi := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun p => by
      have hLp : L p = (lam s * p.1, p.2) := rfl
      rw [hLp, Prod.norm_def, Prod.norm_def]
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hlam_p]
      refine max_le (mul_le_mul hlam_le (le_max_left _ _) (abs_nonneg _) (by linarith))
        (le_trans (le_max_right _ _) (le_mul_of_one_le_left (by positivity) hlam_hi))
    have hZeL_cd : ContDiff ℝ (3 : ℕ) (fun a : ℝ × ℝ => Ze s (lam s * a.1, a.2)) := hcd.comp L.contDiff
    have hZeL_bd : ∀ i ≤ 3, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => Ze s (lam s * x.1, x.2)) a‖ ≤ lam_hi ^ 3 * δe := by
      intro i hi a
      have hfun : (fun x : ℝ × ℝ => Ze s (lam s * x.1, x.2)) = Ze s ∘ ⇑L := by funext x; simp [L]
      rw [hfun, L.iteratedFDeriv_comp_right (hcd.of_le (show ((i : ℕ) : WithTop ℕ∞) ≤ ((3 : ℕ) : WithTop ℕ∞) by exact_mod_cast hi)) a (by exact_mod_cast le_rfl)]
      calc ‖(iteratedFDeriv ℝ i (Ze s) (L a)).compContinuousLinearMap fun _ => L‖
          ≤ ‖iteratedFDeriv ℝ i (Ze s) (L a)‖ * ∏ _l : Fin i, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ δe * lam_hi ^ i := by
            refine mul_le_mul (hbd i hi _) ?_ (by positivity) hδe0
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_pow_left₀ (norm_nonneg _) hL_norm i
        _ ≤ δe * lam_hi ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam_hi hi) hδe0
        _ = lam_hi ^ 3 * δe := mul_comm _ _
    have hser := hSer hd (by positivity) hlam3_ser
      (Z := fun a => Z s (lam s * a.1, a.2)) (Ze := fun a => Ze s (lam s * a.1, a.2))
      hZeL_cd hZeL_bd (fun a ha => heq (lam s * a.1, a.2) ⟨mem_univ _, ha.2⟩) (a := (q.1 / lam s, q.2)) hq.2
    have hsc := graphVel_scaleX_eq ϱ (some d) P hlam_p.ne' (Z s) q
    have hsc0 := graphVel_scaleX_eq ϱ (some d) P hlam_p.ne' (fun _ => 0) q
    have h0eq : graphVel ϱ (some d) P (lam s) (fun _ => 0) q = c0 :=
      graphVel_zero_indep_lam ϱ hP d (lam s) 1 q
    have hsub : graphVel ϱ (some d) P (lam s) (Z s) q - c0 =
        (∑' k : ℕ, t1 k s, ∑' k : ℕ, t2 k s) := by
      rw [← h0eq, hsc, hsc0, hser]
      have hc : ∀ z : ℝ × ℝ, (lam s * (q.1 / lam s), q.2) = q ∧
          (lam s * (q.1 / lam s - z.1), q.2 - z.2) = (q.1 - lam s * z.1, q.2 - z.2) := fun z =>
        ⟨by ext <;> simp [mul_div_cancel₀ _ hlam_p.ne'], by ext <;> simp [mul_sub, mul_div_cancel₀ _ hlam_p.ne']⟩
      ext
      · dsimp only
        refine tsum_congr fun k => ?_
        unfold velTerm1; dsimp only [t1, μ, S, w]
        refine congrArg ((2 * π)⁻¹ * ·)
          (setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_)
        obtain ⟨h1, h2⟩ := hc z; simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
      · dsimp only
        refine tsum_congr fun k => ?_
        unfold velTerm2; dsimp only [t2, μ, S, w, w']
        refine congrArg (-(2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * ·)
          (setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_)
        obtain ⟨h1, h2⟩ := hc z; simp only [Prod.fst_sub, Prod.snd_sub, h1, h2]
    exact eq_add_of_sub_eq' (by simpa [add_comm] using hsub)
  -- Continuity on `I` of each term `t1 k` and `t2 k` via `continuousOn_of_dominated`!
  have ht_cont_pt : ∀ (k : ℕ) (z : ℝ × ℝ),
      ContinuousOn (fun s => P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) I := by
    intro k z
    by_cases hp0 : P.p (q.2 - z.2) = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun s _ => ?_; simp [hp0]
    · have hmem2 : q.2 - z.2 ∈ P.E := hp_memE z hp0
      have h1 : ContinuousOn (fun s => Z s q) I :=
        hZ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hq⟩
      have h2 : ContinuousOn (fun s => Z s (q.1 - lam s * z.1, q.2 - z.2)) I :=
        hZ_cont.comp (continuousOn_id.prodMk ((continuousOn_const.sub (hlam_cont.mul continuousOn_const)).prodMk continuousOn_const))
          fun s hs => ⟨hs, ⟨mem_univ _, hmem2⟩⟩
      refine ((continuousOn_const (c := P.p (q.2 - z.2))).mul ((h1.sub h2).pow (k + 1))).congr fun s hs => ?_
      obtain ⟨_, _, heq⟩ := hZe_props s hs
      rw [heq q hq, heq (q.1 - lam s * z.1, q.2 - z.2) ⟨mem_univ _, hmem2⟩]; rfl
  have ht1_cont : ∀ k : ℕ, ContinuousOn (t1 k) I := by
    intro k
    refine continuousOn_const.mul ?_
    refine continuousOn_of_dominated (μ := μ) (bound := fun z => Mp * (1 / 2 : ℝ) ^ (k + 1) * env z)
      (fun s hs => ?_) (fun s hs => ?_) (henv_int.const_mul _) (Eventually.of_forall fun z => ?_)
    · obtain ⟨hcd, _, _⟩ := hZe_props s hs
      have h1 : Measurable (fun z : ℝ × ℝ => w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) :=
        (((hw_meas.mul (measurable_K1_vc (k + 1))).mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hcd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk (continuous_const.sub continuous_snd)))).pow (k + 1)).measurable)
      exact h1.aestronglyMeasurable
    · filter_upwards [hae_ne0] with z hne
      have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
      calc |w z.1| * |K1 (k + 1) z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
          ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
            mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
              (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by positivity)
    · exact ((continuousOn_const (c := w z.1 * K1 (k + 1) z)).mul (ht_cont_pt k z)).congr
        fun s _ => by simp only [Pi.mul_apply, mul_assoc]
  have ht2_cont : ∀ k : ℕ, ContinuousOn (t2 k) I := by
    intro k
    refine continuousOn_const.mul ?_
    refine continuousOn_of_dominated (μ := μ) (bound := fun z => Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z)
      (fun s hs => ?_) (fun s hs => ?_) (henv_int.const_mul _) (Eventually.of_forall fun z => ?_)
    · obtain ⟨hcd, _, _⟩ := hZe_props s hs
      have h1 : Measurable (fun z : ℝ × ℝ => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) *
          (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) :=
        ((((hw'_meas.mul (measurable_K1_vc k)).add (hw_meas.mul (measurable_K2_vc k))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hcd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk (continuous_const.sub continuous_snd)))).pow (k + 1)).measurable)
      exact h1.aestronglyMeasurable
    · filter_upwards [hae_ne0] with z hne
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
        calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
          _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
      have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
      calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
          ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
            mul_le_mul (mul_le_mul hker (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
            mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
        _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
    · exact ((continuousOn_const (c := w' z.1 * K1 k z + w z.1 * K2 k z)).mul (ht_cont_pt k z)).congr
        fun s _ => by simp only [Pi.mul_apply, mul_assoc]
  -- Uniform M-test on `I` for `∑' k, t1 k s` and `∑' k, t2 k s`!
  have hsum1_cont : ContinuousOn (fun s => ∑' k : ℕ, t1 k s) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (u := fun k : ℕ => (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
      (fun k => continuousOn_iff_continuous_domRestrict.mp (ht1_cont k))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _)
      fun k ⟨s, hs⟩ => ?_
    rw [Real.norm_eq_abs]; dsimp only [t1]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have hle : |∫ z, w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ| ≤
        Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
      have hint : Integrable (fun z => w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) μ := by
        obtain ⟨hcd, _, _⟩ := hZe_props s hs
        have hm : Measurable (fun z : ℝ × ℝ => w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) :=
          (((hw_meas.mul (measurable_K1_vc (k + 1))).mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
            ((continuous_const.sub (hcd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk (continuous_const.sub continuous_snd)))).pow (k + 1)).measurable)
        refine (henv_int.const_mul (Mp * (1 / 2 : ℝ) ^ (k + 1))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [hae_ne0] with z hne
        have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
        have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
        have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
        calc |w z.1| * |K1 (k + 1) z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
            ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
              mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
                (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
          _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
          _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by positivity)
      calc _ ≤ ∫ z, |w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, Mp * (1 / 2 : ℝ) ^ (k + 1) * env z ∂μ := by
            refine integral_mono_ae hint.abs (henv_int.const_mul _) ?_
            filter_upwards [hae_ne0] with z hne
            have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (rad_nonneg z)
            have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
            rw [abs_mul, abs_mul, abs_mul, abs_pow]
            have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
            calc |w z.1| * |K1 (k + 1) z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
                ≤ 1 * (rad z)⁻¹ ^ (k + 2) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                  mul_le_mul (mul_le_mul (mul_le_mul (hw1 z.1) (abs_K1_le (k + 1) hne) (abs_nonneg _) zero_le_one)
                    (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
              _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((rad z)⁻¹ ^ (k + 2) * (min 1 (rad z)) ^ (k + 1)) := by ring
              _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * env z := mul_le_mul_of_nonneg_left (rad_pow_min_le_env_vc hne) (by positivity)
        _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ∫ z, env z ∂μ := integral_const_mul _ _
        _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := mul_le_mul_of_nonneg_left henv_int_le (by positivity)
    calc (2 * π)⁻¹ * |∫ z, w z.1 * K1 (k + 1) z * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ|
        ≤ (2 * π)⁻¹ * (Mp * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * Mp * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hsum2_cont : ContinuousOn (fun s => ∑' k : ℕ, t2 k s) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_tsum (u := fun k : ℕ => (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1))
      (fun k => continuousOn_iff_continuous_domRestrict.mp (ht2_cont k))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective (add_left_injective 1)).mul_left _)
      fun k ⟨s, hs⟩ => ?_
    rw [Real.norm_eq_abs]; dsimp only [t2]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)]
    have hle : |∫ z, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ| ≤
        Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) := by
      have hint : Integrable (fun z => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) μ := by
        obtain ⟨hcd, _, _⟩ := hZe_props s hs
        have hm : Measurable (fun z : ℝ × ℝ => (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) *
            (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)) :=
          ((((hw'_meas.mul (measurable_K1_vc k)).add (hw_meas.mul (measurable_K2_vc k))).mul
            (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
            ((continuous_const.sub (hcd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk (continuous_const.sub continuous_snd)))).pow (k + 1)).measurable)
        refine (henv_int.const_mul (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [hae_ne0] with z hne
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
          calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
            _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
        have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
        calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
            ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
              mul_le_mul (mul_le_mul hker (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
          _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
          _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
              mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
          _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
      calc _ ≤ ∫ z, |(w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z ∂μ := by
            refine integral_mono_ae hint.abs (henv_int.const_mul _) ?_
            filter_upwards [hae_ne0] with z hne
            rw [abs_mul, abs_mul, abs_pow]
            have hker : |w' z.1 * K1 k z + w z.1 * K2 k z| ≤ |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by
              calc _ ≤ |w' z.1 * K1 k z| + |w z.1 * K2 k z| := abs_add_le _ _
                _ = |w' z.1| * |K1 k z| + |w z.1| * |K2 k z| := by rw [abs_mul (w' z.1), abs_mul (w z.1)]
            have hpow : |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1) := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hdz_bd s hs z) (k + 1)
            calc |w' z.1 * K1 k z + w z.1 * K2 k z| * |P.p (q.2 - z.2)| * |Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)| ^ (k + 1)
                ≤ (|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * Mp * ((1 / 2 : ℝ) ^ (k + 1) * (min 1 (rad z)) ^ (k + 1)) :=
                  mul_le_mul (mul_le_mul hker (hp_bd0 _) (abs_nonneg _) (by positivity)) hpow (by positivity) (by positivity)
              _ = Mp * (1 / 2 : ℝ) ^ (k + 1) * ((|w' z.1| * |K1 k z| + |w z.1| * |K2 k z|) * (min 1 (rad z)) ^ (k + 1)) := by ring
              _ ≤ Mp * (1 / 2 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Mϱ' + 3) * env z) :=
                  mul_le_mul_of_nonneg_left (hdom2 k z hne) (by positivity)
              _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * env z := by ring
        _ = Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * ∫ z, env z ∂μ := integral_const_mul _ _
        _ ≤ Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16) :=
            mul_le_mul_of_nonneg_left henv_int_le (by positivity)
    have hnne : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc (2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * |∫ z, (w' z.1 * K1 k z + w z.1 * K2 k z) * P.p (q.2 - z.2) * (Ze s q - Ze s (q.1 - lam s * z.1, q.2 - z.2)) ^ (k + 1) ∂μ|
        ≤ (2 * π)⁻¹ * ((k : ℝ) + 1)⁻¹ * (Mp * (((k : ℝ) + 1) * (Mϱ' + 3)) * (1 / 2 : ℝ) ^ (k + 1) * (8 * Renv + 16)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * π)⁻¹ * Mp * (Mϱ' + 3) * (8 * Renv + 16) * (1 / 2 : ℝ) ^ (k + 1) := by field_simp
  exact (continuousOn_const.add (hsum1_cont.prodMk hsum2_cont)).congr hrep

end SQG.RefClose
