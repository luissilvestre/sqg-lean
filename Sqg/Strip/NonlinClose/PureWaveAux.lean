/-
Quantitative `(lam, Bhat)`-difference residual bound on `graphF ϱ none P lam Bhat 0 Z`
with explicit linear factor `δ` (`CmLe P (m + 3) Z δ`):

  `graphF_lam_Bhat_diff_hmLe`:
    `HmLe 1 P m (fun q => graphF ϱ none P lam₁ Bhat 0 Z q - graphF ϱ none P lam₂ 0 0 Z q)`
      `(C * (|lam₁ - lam₂| ^ (1/3 : ℝ) + |Bhat|) * δ)`

for `lam₁, lam₂ ∈ [lam_lo, lam_hi]`, `|lam₁ - lam₂| ≤ lam_lo / 4`, `0 ≤ δ ≤ ε`, `PerX 1 Z`,
`CmLe P (m + 3) Z δ` (`7 ≤ m`).

Used in `PureWave.lean` (`sqg.tex` §11.4) to bound the approximate-wave residual error
`graphF (cf.lam s) (cf.Bhat s) 0 (Za s) - graphF lamf 0 0 (Za s)` by `O(Q^{-1/3} * r(s))`
uniformly on `𝒥 = [se, 0]`.

All results are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.NonlinCont

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical Pointwise

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Legendre SQG.SmoothVel SQG.CylWeak SQG.CylSobolev SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: Uniform-in-`(s, d₂)` vertical derivative bounds for `Gmid ϱ d₁ d₂ (s, ·)` -/

private lemma inv_sqrt_one_add_sq_iteratedDeriv (j : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ j ∧
      ∀ t : ℝ, iteratedDeriv j (fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) t =
        P.eval t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
  induction j with
  | zero =>
    refine ⟨1, by simp, fun t => by simp⟩
  | succ j ih =>
    obtain ⟨P, hdeg, hP⟩ := ih
    let α : ℝ := -(1 / 2 : ℝ) - (j : ℝ)
    let Q : Polynomial ℝ := Polynomial.derivative P * (1 + Polynomial.X ^ 2) +
      Polynomial.C (2 * α) * Polynomial.X * P
    have hdeg_Q : Q.natDegree ≤ j + 1 := by
      have h1 : (Polynomial.derivative P * (1 + Polynomial.X ^ 2)).natDegree ≤ j + 1 := by
        by_cases hdp : Polynomial.derivative P = 0
        · simp [hdp]
        · have hdp_deg : (Polynomial.derivative P).natDegree ≤ j - 1 := by
            have := Polynomial.natDegree_derivative_le P; omega
          have hP_ge1 : 1 ≤ j := by
            by_contra h0; push Not at h0
            have hj0 : j = 0 := by omega
            subst hj0
            have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
            rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.derivative_C] at hdp
            exact hdp rfl
          have h12 : (1 + (Polynomial.X : Polynomial ℝ) ^ 2).natDegree ≤ 2 := by
            calc (1 + (Polynomial.X : Polynomial ℝ) ^ 2).natDegree
                ≤ max (1 : Polynomial ℝ).natDegree ((Polynomial.X : Polynomial ℝ) ^ 2).natDegree :=
                  Polynomial.natDegree_add_le _ _
              _ ≤ max 0 2 := by simp
              _ = 2 := by norm_num
          calc (Polynomial.derivative P * (1 + Polynomial.X ^ 2)).natDegree
              ≤ (Polynomial.derivative P).natDegree + (1 + (Polynomial.X : Polynomial ℝ) ^ 2).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (j - 1) + 2 := add_le_add hdp_deg h12
            _ = j + 1 := by omega
      have h2 : (Polynomial.C (2 * α) * Polynomial.X * P).natDegree ≤ j + 1 := by
        have hc : (Polynomial.C (2 * α)).natDegree = 0 := Polynomial.natDegree_C (2 * α)
        calc (Polynomial.C (2 * α) * Polynomial.X * P).natDegree
            ≤ (Polynomial.C (2 * α) * Polynomial.X).natDegree + P.natDegree := Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (2 * α)).natDegree + (Polynomial.X : Polynomial ℝ).natDegree) + j :=
              add_le_add Polynomial.natDegree_mul_le hdeg
          _ = j + 1 := by rw [hc, Polynomial.natDegree_X]; omega
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    refine ⟨Q, hdeg_Q, fun t => ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) =
        fun x => P.eval x * (1 + x ^ 2) ^ α := funext hP
    rw [hfun]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hdP : HasDerivAt (fun x => P.eval x) ((Polynomial.derivative P).eval t) t := P.hasDerivAt t
    have hdb : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ α) (2 * t * α * (1 + t ^ 2) ^ (α - 1)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
        convert h using 1; ring
      exact h1.rpow_const (Or.inl hpos.ne')
    have hprod : HasDerivAt (fun x => P.eval x * (1 + x ^ 2) ^ α)
        ((Polynomial.derivative P).eval t * (1 + t ^ 2) ^ α +
          P.eval t * (2 * t * α * (1 + t ^ 2) ^ (α - 1))) t := hdP.mul hdb
    rw [hprod.deriv]
    have hexp : -(1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) = α - 1 := by dsimp only [α]; push_cast; ring
    rw [hexp]
    have hrpow : (1 + t ^ 2) ^ α = (1 + t ^ 2) * (1 + t ^ 2) ^ (α - 1) := by
      have h1 : (1 + t ^ 2) ^ (1 : ℝ) * (1 + t ^ 2) ^ (α - 1) = (1 + t ^ 2) ^ (1 + (α - 1)) :=
        (Real.rpow_add hpos 1 (α - 1)).symm
      rw [Real.rpow_one, add_sub_cancel] at h1
      exact h1.symm
    dsimp only [Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [hrpow]; ring

private lemma inv_sqrt_one_add_sq_props (k : ℕ) :
    ContDiff ℝ ∞ (fun t : ℝ => (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    ∃ M ≥ (1 : ℝ), ∀ j ≤ k, ∀ t : ℝ,
      |iteratedDeriv j (fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) t| ≤ M := by
  have hcd : ContDiff ℝ ∞ (fun t : ℝ => (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) :=
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne (fun t => by positivity))
  refine ⟨hcd, ?_⟩
  have hbd_j : ∀ j : ℕ, ∃ Mj ≥ (0 : ℝ), ∀ t : ℝ,
      |iteratedDeriv j (fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) t| ≤ Mj := fun j => by
    obtain ⟨P, hdeg, hP⟩ := inv_sqrt_one_add_sq_iteratedDeriv j
    let S : ℝ := ∑ l ∈ Finset.range (j + 1), |P.coeff l|
    refine ⟨S, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t => ?_⟩
    rw [hP t, abs_mul]
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hrpow_pos : 0 < (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ)) := Real.rpow_pos_of_pos hpos _
    rw [abs_of_pos hrpow_pos]
    have hpeval : |P.eval t| ≤ S * (1 + t ^ 2) ^ ((j : ℝ) / 2) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      calc |∑ l ∈ Finset.range (j + 1), P.coeff l * t ^ l|
          ≤ ∑ l ∈ Finset.range (j + 1), |P.coeff l * t ^ l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (j + 1), |P.coeff l| * (1 + t ^ 2) ^ ((j : ℝ) / 2) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlj : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            rw [abs_mul, abs_pow]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have htabs : |t| ≤ (1 + t ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
            have hpow : |t| ^ l ≤ ((1 + t ^ 2) ^ ((1 : ℝ) / 2)) ^ l := pow_le_pow_left₀ (abs_nonneg t) htabs l
            have h1 : ((1 + t ^ 2) ^ ((1 : ℝ) / 2)) ^ l = (1 + t ^ 2) ^ ((l : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; congr 1; ring
            have h2 : (1 + t ^ 2) ^ ((l : ℝ) / 2) ≤ (1 + t ^ 2) ^ ((j : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by
                have : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlj
                linarith)
            exact hpow.trans (h1 ▸ h2)
        _ = S * (1 + t ^ 2) ^ ((j : ℝ) / 2) := (Finset.sum_mul _ _ _).symm
    have hexp_le : (1 + t ^ 2) ^ ((j : ℝ) / 2) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hpos]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) ?_
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    calc |P.eval t| * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ))
        ≤ (S * (1 + t ^ 2) ^ ((j : ℝ) / 2)) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hpeval hrpow_pos.le
      _ = S * ((1 + t ^ 2) ^ ((j : ℝ) / 2) * (1 + t ^ 2) ^ (-(1 / 2 : ℝ) - (j : ℝ))) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left hexp_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = S := mul_one S
  choose Mj hMj_nn hMj using hbd_j
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), Mj j,
    by linarith [Finset.sum_nonneg (s := Finset.range (k + 1)) fun j _ => hMj_nn j],
    fun j hj t => (hMj j t).trans ((Finset.single_le_sum (f := Mj) (s := Finset.range (k + 1))
      (fun l _ => hMj_nn l) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩

private def gMid1D (ϱ : GevreyBump) (d₁ d₂ s v : ℝ) : ℝ :=
  if |s| < d₁ / 2 then 0
  else ((ϱ.toFun (s / d₂) - ϱ.toFun (s / d₁)) / (2 * π * |s|)) * (1 + (v / |s|) ^ 2) ^ (-(1 / 2 : ℝ))

private lemma gMid1D_props (ϱ : GevreyBump) {hi d₁ : ℝ} (hhi : 0 < hi)
    (hd₁ : 4 * (hi + 2) ≤ d₁) (k : ℕ) :
    ∃ MG ≥ (1 : ℝ), ∀ {d₂ : ℝ}, d₁ ≤ d₂ →
      (∀ s : ℝ, ContDiff ℝ ∞ (gMid1D ϱ d₁ d₂ s)) ∧
      (∀ s : ℝ, ∀ j ≤ k, ∀ v : ℝ, ‖iteratedFDeriv ℝ j (gMid1D ϱ d₁ d₂ s) v‖ ≤ MG) ∧
      (∀ s v : ℝ, |v| ≤ 2 * hi + 2 → Gmid ϱ d₁ d₂ (s, v) = gMid1D ϱ d₁ d₂ s v) := by
  have hd₁_pos : 0 < d₁ := by linarith
  obtain ⟨hg0_cd, M0, hM0_1, hM0⟩ := inv_sqrt_one_add_sq_props k
  have hd₁_ge2 : (2 : ℝ) ≤ d₁ / 2 := by linarith
  refine ⟨M0 + 1, by linarith, fun {d₂} hd₁₂ => ?_⟩
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd₁₂
  refine ⟨fun s => ?_, fun s j hj v => ?_, fun s v hv => ?_⟩
  · unfold gMid1D
    split_ifs
    · exact contDiff_const
    · exact contDiff_const.mul (hg0_cd.comp (contDiff_id.div_const |s|))
  · unfold gMid1D
    split_ifs with hs
    · cases j with
      | zero => simp; linarith
      | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp; linarith
    · push Not at hs
      have hs_pos : 0 < |s| := by linarith
      have hs_ge1 : (1 : ℝ) ≤ |s| := by linarith
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      set c_s : ℝ := (ϱ.toFun (s / d₂) - ϱ.toFun (s / d₁)) / (2 * π * |s|)
      have hfn : (fun x : ℝ => c_s * (1 + (x / |s|) ^ 2) ^ (-(1 / 2 : ℝ))) =
          c_s • (fun x : ℝ => (1 + (|s|⁻¹ * x) ^ 2) ^ (-(1 / 2 : ℝ))) := by
        ext x; simp [Pi.smul_apply, div_eq_inv_mul]
      rw [hfn, iteratedDeriv_const_smul_field]
      have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := j) (hg0_cd.of_le (by simp)) (|s|⁻¹)) v
      change ‖c_s • iteratedDeriv j (fun x : ℝ => (fun t : ℝ => (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) (|s|⁻¹ * x)) v‖ ≤ M0 + 1
      rw [hcomp, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hs_pos]
      have hcs_le : |c_s| ≤ 1 := by
        dsimp only [c_s]
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π * |s|)]
        have hdiff : |ϱ.toFun (s / d₂) - ϱ.toFun (s / d₁)| ≤ 1 := by
          have h1 := ϱ.range (s / d₂); have h2 := ϱ.range (s / d₁)
          rw [abs_le]; constructor <;> linarith
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
      have hinv_le : (|s|⁻¹) ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.2 hs_pos.le) (inv_le_one_of_one_le₀ hs_ge1)
      have h0 := hM0 j hj (|s|⁻¹ * v)
      calc |c_s| * ((|s|⁻¹) ^ j * |iteratedDeriv j (fun x : ℝ => (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) (|s|⁻¹ * v)|)
          ≤ 1 * (1 * M0) := mul_le_mul hcs_le (mul_le_mul hinv_le h0 (abs_nonneg _) zero_le_one)
            (by positivity) zero_le_one
        _ ≤ M0 + 1 := by linarith
  · have hv1 : |v / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
    have hv2 : |v / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; nlinarith
    have hϱv1 : ϱ.toFun (v / d₁) = 1 := ϱ.one _ hv1
    have hϱv2 : ϱ.toFun (v / d₂) = 1 := ϱ.one _ hv2
    unfold gMid1D
    split_ifs with hs
    · exact Gmid_eq_zero_of_small hd₁_pos hd₁₂ hs.le (by linarith)
    · push Not at hs
      have hs_pos : 0 < |s| := by linarith
      dsimp only [Gmid, Gcut]
      rw [hϱv1, hϱv2, mul_one, mul_one]
      have hsqrt : √(s ^ 2 + v ^ 2) = |s| * √(1 + (v / |s|) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg s)]
        congr 1
        rw [div_pow, Real.sq_sqrt (sq_nonneg s)]
        have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs_pos
        field_simp [hs0]
      rw [hsqrt, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      field_simp [hs_pos.ne', (Real.sqrt_pos.2 (by positivity : 0 < 1 + (v / |s|) ^ 2)).ne', Real.pi_ne_zero]

/-! ### Section 2: Modular Helpers for the Mid-Range (`d₁` to `d₂`) Bound -/

private lemma pw_cont_iteratedFDeriv_fst {k i : ℕ} (hi : i ≤ k) {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : ContDiff ℝ k F) (a : ℝ × ℝ) :
    Continuous (fun τ : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => F (x, τ)) a) := by
  let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hrew : (fun τ : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => F (x, τ)) a) =
      fun τ => (iteratedFDeriv ℝ i F (a, τ)).compContinuousLinearMap (fun _ => inlL) := by
    ext τ v
    have hsh : ContDiff ℝ (i : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F (p + (0, τ))) :=
      (hF.of_le (by exact_mod_cast hi)).comp (contDiff_id.add contDiff_const)
    have hfn : (fun x : ℝ × ℝ => F (x, τ)) = (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F (p + (0, τ))) ∘ inlL := by
      ext x; simp [inlL]
    rw [hfn, inlL.iteratedFDeriv_comp_right hsh a (i := i) le_rfl,
      iteratedFDeriv_comp_add_right]
    simp [inlL]
  rw [hrew]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp
    ((hF.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))

private lemma pw_hadamard_comp_diff_bd {k : ℕ} {g : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    {MG Bu Cu Δ : ℝ} (hMG : 0 ≤ MG) (hBu1 : 1 ≤ Bu) (hCu : 0 ≤ Cu) (hΔ : 0 ≤ Δ)
    (hg_cd : ContDiff ℝ ∞ g) (hg_bd : ∀ j ≤ k + 1, ∀ u : ℝ, ‖iteratedFDeriv ℝ j g u‖ ≤ MG)
    (hu1_cd : ContDiff ℝ k u₁) (hu2_cd : ContDiff ℝ k u₂)
    (hu1_bd : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ l u₁ a‖ ≤ Bu)
    (hu2_bd : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ l u₂ a‖ ≤ Bu)
    (hudiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p => u₁ p - u₂ p) a‖ ≤ Cu * Δ) :
    ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p => g (u₁ p) - g (u₂ p)) a‖ ≤
        ((2 : ℝ) ^ k * Cu * ((k.factorial : ℝ) * MG * Bu ^ k)) * Δ := by
  have hdg_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg_cd).2
  have hdg_bd : ∀ j ≤ k, ∀ u : ℝ, ‖iteratedFDeriv ℝ j (deriv g) u‖ ≤ MG := fun j hj u => by
    have h1 : ‖iteratedFDeriv ℝ j (deriv g) u‖ = ‖iteratedFDeriv ℝ (j + 1) g u‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        ← iteratedDeriv_succ']
    rw [h1]; exact hg_bd (j + 1) (by omega) u
  have hBu_pos : 0 < Bu := by linarith
  let CG' : ℝ := (k.factorial : ℝ) * MG * Bu ^ k
  have hCG'_nn : 0 ≤ CG' := by positivity
  let μ1 : Measure (ℝ × ℝ) := volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hμ1_vol : (μ1 Set.univ).toReal = 1 := by
    dsimp only [μ1]; rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hIntCG : Integrable (fun _ : ℝ × ℝ => CG') μ1 := by
    have : IsFiniteMeasure μ1 := ⟨by
      simp only [μ1, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
    exact integrable_const CG'
  let F_had : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a τ => deriv g ((1 - τ.1) * u₂ a + τ.1 * u₁ a)
  have hFhad_joint : ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F_had p.1 p.2) :=
    (hdg_cd.of_le (by simp)).comp
      (((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul (hu2_cd.comp contDiff_fst)).add
        ((contDiff_fst.comp contDiff_snd).mul (hu1_cd.comp contDiff_fst)))
  have hdom_had := SmoothVel.contDiff_integral_of_dominated hIntCG (fun _ => hCG'_nn) k F_had
    (fun τ => (hdg_cd.of_le (by simp)).comp ((contDiff_const.mul hu2_cd).add (contDiff_const.mul hu1_cd)))
    (fun i hi a => (pw_cont_iteratedFDeriv_fst hi hFhad_joint a).aestronglyMeasurable)
    (fun i hi => by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with τ hτ a
      have ht0 : 0 ≤ τ.1 := hτ.1.1
      have ht1 : τ.1 ≤ 1 := hτ.1.2
      let u_τ : ℝ × ℝ → ℝ := fun p => (1 - τ.1) * u₂ p + τ.1 * u₁ p
      have huτ_cd : ContDiff ℝ k u_τ := (contDiff_const.mul hu2_cd).add (contDiff_const.mul hu1_cd)
      have huτ_bd : ∀ l : ℕ, 1 ≤ l → l ≤ i → ‖iteratedFDeriv ℝ l u_τ a‖ ≤ Bu := fun l hl1 hli => by
        have hlik : ((l : ℕ) : WithTop ℕ∞) ≤ (k : ℕ) := by exact_mod_cast (hli.trans hi)
        have h1 : ContDiff ℝ (l : ℕ) (fun p => (1 - τ.1) • u₂ p) := (hu2_cd.of_le hlik).const_smul (1 - τ.1)
        have h2 : ContDiff ℝ (l : ℕ) (fun p => τ.1 • u₁ p) := (hu1_cd.of_le hlik).const_smul τ.1
        have hfn : u_τ = (fun p => (1 - τ.1) • u₂ p) + (fun p => τ.1 • u₁ p) := by
          ext p; simp [u_τ]
        rw [hfn, iteratedFDeriv_add_apply h1.contDiffAt h2.contDiffAt,
          iteratedFDeriv_const_smul_apply' (hu2_cd.of_le hlik).contDiffAt,
          iteratedFDeriv_const_smul_apply' (hu1_cd.of_le hlik).contDiffAt]
        calc ‖(1 - τ.1) • iteratedFDeriv ℝ l u₂ a + τ.1 • iteratedFDeriv ℝ l u₁ a‖
            ≤ ‖(1 - τ.1) • iteratedFDeriv ℝ l u₂ a‖ + ‖τ.1 • iteratedFDeriv ℝ l u₁ a‖ := norm_add_le _ _
          _ = (1 - τ.1) * ‖iteratedFDeriv ℝ l u₂ a‖ + τ.1 * ‖iteratedFDeriv ℝ l u₁ a‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg ht0]
          _ ≤ (1 - τ.1) * Bu + τ.1 * Bu := add_le_add
              (mul_le_mul_of_nonneg_left (hu2_bd l hl1 (hli.trans hi) a) (by linarith))
              (mul_le_mul_of_nonneg_left (hu1_bd l hl1 (hli.trans hi) a) ht0)
          _ = Bu := by ring
      have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
        (hdg_cd.of_le (by simp)) huτ_cd (by exact_mod_cast hi) a
        (fun l hl => hdg_bd l (hl.trans hi) (u_τ a))
        (fun l hl1 hli => (huτ_bd l hl1 hli).trans (le_self_pow₀ hBu1 (by omega)))
      have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
      have hpow : Bu ^ i ≤ Bu ^ k := pow_le_pow_right₀ hBu1 hi
      exact hle.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hMG) hpow (by positivity) (by positivity)))
  let H : ℝ × ℝ → ℝ := fun a => ∫ τ, F_had a τ ∂μ1
  have hH_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i H a‖ ≤ CG' := fun i hi a =>
    (hdom_had.2 i hi a).trans (by rw [integral_const, smul_eq_mul, Measure.real, hμ1_vol, one_mul])
  have hrep : (fun p => g (u₁ p) - g (u₂ p)) = fun p => (u₁ p - u₂ p) * H p := by
    ext p
    have hftc : g (u₁ p) - g (u₂ p) = (u₁ p - u₂ p) * ∫ t in (0 : ℝ)..1, deriv g (u₂ p + t * (u₁ p - u₂ p)) := by
      let γ : ℝ → ℝ := fun t => u₂ p + t * (u₁ p - u₂ p)
      have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (g ∘ γ) (deriv g (γ t) * (u₁ p - u₂ p)) t := fun t _ => by
        have hg_at := (hg_cd.differentiable (by simp) (γ t)).hasDerivAt
        have hγ : HasDerivAt γ (u₁ p - u₂ p) t := by
          have h := ((hasDerivAt_id t).mul_const (u₁ p - u₂ p)).const_add (u₂ p)
          simpa [γ] using h
        exact hg_at.comp t hγ
      have hcont : Continuous (fun t => deriv g (γ t) * (u₁ p - u₂ p)) :=
        (hdg_cd.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
      rw [intervalIntegral.integral_mul_const] at hval
      have h0 : (g ∘ γ) 0 = g (u₂ p) := by simp [γ]
      have h1 : (g ∘ γ) 1 = g (u₁ p) := by simp [γ]
      rw [h0, h1] at hval; linarith
    have hH_eq : H p = ∫ t in (0 : ℝ)..1, deriv g (u₂ p + t * (u₁ p - u₂ p)) := by
      dsimp only [H, μ1, F_had]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
        (ν := volume.restrict (Icc (0 : ℝ) 1))
        (fun t : ℝ => deriv g ((1 - t) * u₂ p + t * u₁ p)) (fun _ : ℝ => (1 : ℝ))
      simp only [mul_one, integral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, Measure.real, one_smul] at hpm
      rw [hpm, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      congr 1; ring
    rw [hftc, hH_eq]
  rw [hrep]
  intro i hi a
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := k)
    (hu1_cd.sub hu2_cd) hdom_had.1 a (by exact_mod_cast hi)
  calc ‖iteratedFDeriv ℝ i (fun p => (u₁ p - u₂ p) * H p) a‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun p => u₁ p - u₂ p) a‖ * ‖iteratedFDeriv ℝ (i - j) H a‖ := hmul
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Cu * Δ) * CG' := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 := hudiff_bd j (hji.trans hi) a
        have h2 := hH_bd (i - j) ((Nat.sub_le i j).trans hi) a
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun p => u₁ p - u₂ p) a‖ * ‖iteratedFDeriv ℝ (i - j) H a‖
            = (i.choose j : ℝ) * (‖iteratedFDeriv ℝ j (fun p => u₁ p - u₂ p) a‖ * ‖iteratedFDeriv ℝ (i - j) H a‖) := by ring
          _ ≤ (i.choose j : ℝ) * ((Cu * Δ) * CG') := mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCu hΔ)) (Nat.cast_nonneg _)
          _ = (i.choose j : ℝ) * (Cu * Δ) * CG' := by ring
    _ = (2 : ℝ) ^ i * (Cu * Δ * CG') := by
        have hsum : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) = (2 : ℝ) ^ i := by
          exact_mod_cast Nat.sum_range_choose i
        rw [← hsum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (2 : ℝ) ^ k * (Cu * Δ * CG') :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = ((2 : ℝ) ^ k * Cu * ((k.factorial : ℝ) * MG * Bu ^ k)) * Δ := by dsimp only [CG']; ring

private lemma pw_shift_diff_props (f : ℝ × ℝ → ℝ) (r : ℕ) (B c₁ c₂ y' : ℝ) (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hf_cd : ContDiff ℝ (r : ℕ) f) (hf_bd : ∀ i ≤ r, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i f q‖ ≤ B) :
    ContDiff ℝ (r - 1 : ℕ) (fun a : ℝ × ℝ => f (a.1 - c₁, y') - f (a.1 - c₂, y')) ∧
    ∀ i ≤ r - 1, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => f (p.1 - c₁, y') - f (p.1 - c₂, y')) a‖ ≤ |c₁ - c₂| * B := by
  have hfx_cd : ContDiff ℝ (r - 1 : ℕ) (fun q : ℝ × ℝ => fderiv ℝ f q (1, 0)) := by
    have hfd : ContDiff ℝ (r - 1 : ℕ) (fderiv ℝ f) :=
      (contDiff_succ_iff_fderiv.1 (hf_cd.of_le (by exact_mod_cast (by omega : r - 1 + 1 ≤ r)))).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd
  have hfx_bd : ∀ i ≤ r - 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ f p (1, 0)) q‖ ≤ B := fun i hi q => by
    let evL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hev : ‖evL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]; exact (L.le_opNorm ((1 : ℝ), (0 : ℝ))).trans (by simp [Prod.norm_def])
    have hfd_cd : ContDiff ℝ (i : ℕ) (fderiv ℝ f) :=
      ((contDiff_succ_iff_fderiv.1 (hf_cd.of_le (by exact_mod_cast (by omega : r - 1 + 1 ≤ r)))).2.2).of_le
        (Nat.cast_le.2 hi)
    have hcomp := evL.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) le_rfl (i := i)
    calc ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ f p (1, 0)) q‖
        = ‖evL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ f) q)‖ := by rw [← hcomp]; rfl
      _ ≤ ‖evL‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ f) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) f q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ ≤ 1 * B := mul_le_mul_of_nonneg_left (hf_bd (i + 1) (by omega) q) zero_le_one
      _ = B := one_mul B
  have hcd : ContDiff ℝ (r - 1 : ℕ) (fun a : ℝ × ℝ => f (a.1 - c₁, y') - f (a.1 - c₂, y')) :=
    ((hf_cd.of_le (by exact_mod_cast (by omega : r - 1 ≤ r))).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const)).sub
      ((hf_cd.of_le (by exact_mod_cast (by omega : r - 1 ≤ r))).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const))
  refine ⟨hcd, fun i hi a => ?_⟩
  let μ1 : Measure (ℝ × ℝ) := volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hμ1_vol : (μ1 Set.univ).toReal = 1 := by
    dsimp only [μ1]; rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have hIntB : Integrable (fun _ : ℝ × ℝ => |c₁ - c₂| * B) μ1 := by
    have : IsFiniteMeasure μ1 := ⟨by
      simp only [μ1, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩
    exact integrable_const _
  let H : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p τ =>
    (c₂ - c₁) * fderiv ℝ f (p.1 - (c₂ + τ.1 * (c₁ - c₂)), y') (1, 0)
  have hH_joint : ContDiff ℝ (r - 1 : ℕ) (fun z : (ℝ × ℝ) × (ℝ × ℝ) => H z.1 z.2) :=
    contDiff_const.mul (hfx_cd.comp
      (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.add ((contDiff_fst.comp contDiff_snd).mul contDiff_const))).prodMk contDiff_const))
  have hdom := SmoothVel.contDiff_integral_of_dominated hIntB (fun _ => by positivity) (r - 1) H
    (fun τ => contDiff_const.mul (hfx_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const)))
    (fun j hj q => (pw_cont_iteratedFDeriv_fst hj hH_joint q).aestronglyMeasurable)
    (fun j hj => Eventually.of_forall fun τ q => by
      let slL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      have hslL : ‖slL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [slL, Prod.norm_def]
      have hsh_cd : ContDiff ℝ (j : ℕ) (fun w : ℝ × ℝ => fderiv ℝ f (w + (-(c₂ + τ.1 * (c₁ - c₂)), y')) (1, 0)) :=
        (hfx_cd.of_le (by exact_mod_cast hj)).comp (contDiff_id.add contDiff_const)
      have hfn : (fun p : ℝ × ℝ => H p τ) = fun p => (c₂ - c₁) •
          ((fun w : ℝ × ℝ => fderiv ℝ f (w + (-(c₂ + τ.1 * (c₁ - c₂)), y')) (1, 0)) ∘ slL) p := by
        ext p; simp [H, slL, sub_eq_add_neg]
      rw [hfn, iteratedFDeriv_const_smul_apply' (hsh_cd.comp slL.contDiff).contDiffAt,
        norm_smul, Real.norm_eq_abs, abs_sub_comm]
      rw [slL.iteratedFDeriv_comp_right hsh_cd q (i := j) le_rfl]
      have hadd_eq : iteratedFDeriv ℝ j (fun w : ℝ × ℝ => fderiv ℝ f (w + (-(c₂ + τ.1 * (c₁ - c₂)), y')) (1, 0)) (slL q) =
          iteratedFDeriv ℝ j (fun w : ℝ × ℝ => fderiv ℝ f w (1, 0)) (slL q + (-(c₂ + τ.1 * (c₁ - c₂)), y')) :=
        iteratedFDeriv_comp_add_right (f := fun w : ℝ × ℝ => fderiv ℝ f w (1, 0)) j (-(c₂ + τ.1 * (c₁ - c₂)), y') (slL q)
      rw [hadd_eq]
      have hle : ‖(iteratedFDeriv ℝ j (fun w => fderiv ℝ f w (1, 0)) (slL q + (-(c₂ + τ.1 * (c₁ - c₂)), y'))).compContinuousLinearMap (fun _ => slL)‖ ≤ B := by
        calc _ ≤ ‖iteratedFDeriv ℝ j (fun w => fderiv ℝ f w (1, 0)) _‖ * ∏ _ : Fin j, ‖slL‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ B * 1 := mul_le_mul (hfx_bd j hj _) (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hslL)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
          _ = B := mul_one B
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _))
  have heq : (fun p : ℝ × ℝ => f (p.1 - c₁, y') - f (p.1 - c₂, y')) = fun p => ∫ τ, H p τ ∂μ1 := by
    ext p
    have hftc : f (p.1 - c₁, y') - f (p.1 - c₂, y') =
        ∫ t in (0 : ℝ)..1, (c₂ - c₁) * fderiv ℝ f (p.1 - (c₂ + t * (c₁ - c₂)), y') (1, 0) := by
      let γ : ℝ → ℝ × ℝ := fun t => (p.1 - (c₂ + t * (c₁ - c₂)), y')
      have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) ((c₂ - c₁) * fderiv ℝ f (γ t) (1, 0)) t := fun t _ => by
        have hfd := (hf_cd.differentiable (by exact_mod_cast (show r ≠ 0 by omega)) (γ t)).hasFDerivAt
        have hγ : HasDerivAt γ (c₂ - c₁, 0) t := by
          have h1 : HasDerivAt (fun s : ℝ => p.1 - (c₂ + s * (c₁ - c₂))) (c₂ - c₁) t := by
            have h := (((hasDerivAt_id t).mul_const (c₁ - c₂)).const_add c₂).const_sub p.1
            simpa [sub_eq_add_neg, neg_add, add_comm] using h
          exact h1.prodMk (hasDerivAt_const t y')
        have hc := hfd.comp_hasDerivAt t hγ
        have hv : fderiv ℝ f (γ t) (c₂ - c₁, 0) = (c₂ - c₁) * fderiv ℝ f (γ t) (1, 0) := by
          have hsm : ((c₂ - c₁ : ℝ), (0 : ℝ)) = (c₂ - c₁) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
          rw [hsm, map_smul, smul_eq_mul]
        rwa [hv] at hc
      have hcont : Continuous (fun t => (c₂ - c₁) * fderiv ℝ f (γ t) (1, 0)) :=
        continuous_const.mul (hfx_cd.continuous.comp ((continuous_const.sub (continuous_const.add
          (continuous_id.mul continuous_const))).prodMk continuous_const))
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
      have h0 : (f ∘ γ) 0 = f (p.1 - c₂, y') := by simp [γ]
      have h1 : (f ∘ γ) 1 = f (p.1 - c₁, y') := by simp [γ]
      rw [h0, h1] at hval; exact hval.symm
    have hI : (∫ τ, H p τ ∂μ1) =
        ∫ t in (0 : ℝ)..1, (c₂ - c₁) * fderiv ℝ f (p.1 - (c₂ + t * (c₁ - c₂)), y') (1, 0) := by
      dsimp only [μ1, H]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
        (ν := volume.restrict (Icc (0 : ℝ) 1))
        (fun t : ℝ => (c₂ - c₁) * fderiv ℝ f (p.1 - (c₂ + t * (c₁ - c₂)), y') (1, 0)) (fun _ : ℝ => (1 : ℝ))
      simp only [mul_one, integral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, Measure.real, one_smul] at hpm
      rw [hpm, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hftc, hI]
  rw [heq]
  calc ‖iteratedFDeriv ℝ i (fun p => ∫ τ, H p τ ∂μ1) a‖
      ≤ ∫ _τ, |c₁ - c₂| * B ∂μ1 := hdom.2 i hi a
    _ = |c₁ - c₂| * B := by rw [integral_const, smul_eq_mul, Measure.real, hμ1_vol, one_mul]

private lemma pw_integrable_abs_rpow_neg_half {R c : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => |t - c| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 (R + |c|) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos_int : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc (-(R + |c|)) (R + |c|)) volume := by
    have hR' : 0 ≤ R + |c| := by positivity
    have hpos_part : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc 0 (R + |c|)) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR').1 h1).congr_fun ?_ measurableSet_Ioc
      intro u hu; exact congrArg (· ^ (-(1 / 2 : ℝ))) (abs_of_pos hu.1).symm
    have hneg_part : IntegrableOn (fun u : ℝ => |u| ^ (-(1 / 2 : ℝ))) (Icc (-(R + |c|)) 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
      have hpre : (fun u : ℝ => -u) ⁻¹' Icc 0 (R + |c|) = Icc (-(R + |c|)) 0 := by
        ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre]
      exact ((hmp.integrableOn_comp_preimage hemb).2 hpos_part).congr_fun
        (fun u _ => by simp [abs_neg]) (measurableSet_Icc.preimage measurable_neg)
    have hun : Icc (-(R + |c|)) (R + |c|) = Icc (-(R + |c|)) 0 ∪ Icc 0 (R + |c|) :=
      (Icc_union_Icc_eq_Icc (by linarith) hR').symm
    rw [hun]; exact hneg_part.union hpos_part
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) c
  have hemb := (MeasurableEquiv.subRight c).measurableEmbedding
  have hsub : Icc (-R) R ⊆ (fun t : ℝ => t - c) ⁻¹' Icc (-(R + |c|)) (R + |c|) := fun t ht =>
    ⟨by linarith [ht.1, neg_abs_le c, le_abs_self c], by linarith [ht.2, neg_abs_le c, le_abs_self c]⟩
  exact ((hmp.integrableOn_comp_preimage hemb).2 hpos_int).mono_set hsub

private lemma pw_Gcut_integrableOn_Sdom (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₂ d lam : ℝ} (hd₂_pos : 0 < d₂) (_hd : 0 < d) (hlam : 0 < lam)
    {Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ 1 / 4)
    {g : ℝ × ℝ → ℝ} {Mg : ℝ} (hg_cont : ContinuousOn g (univ ×ˢ P.E))
    (hg_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |g q| ≤ Mg)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    IntegrableOn (fun w : ℝ × ℝ =>
      Gcut ϱ d (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * g (a.1 - lam * w.1, w.2))
      (Icc (-d₂) d₂ ×ˢ P.E) volume := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hg_bd a ha)
  have hZe_lip : ∀ p q : ℝ × ℝ, |Ze p - Ze q| ≤ (1 / 4 : ℝ) * (|p.1 - q.1| + |p.2 - q.2|) := fun p q => by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Ze) (s := univ) (C := 1 / 4)
      (fun x _ => (hZe_cd.differentiable (by simp) x))
      (fun x _ => by have := hZe_bd 1 (by omega) x; rwa [norm_iteratedFDeriv_one] at this)
      convex_univ (mem_univ q) (mem_univ p)
    rw [Real.norm_eq_abs] at h1
    have hnorm : ‖p - q‖ ≤ |p.1 - q.1| + |p.2 - q.2| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (by linarith [abs_nonneg (p.2 - q.2)]) (by linarith [abs_nonneg (p.1 - q.1)])
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))
  have hmeas_2d : AEStronglyMeasurable (fun w : ℝ × ℝ =>
      Gcut ϱ d (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * g (a.1 - lam * w.1, w.2))
      (volume.restrict Sdom) := by
    have hu_cont : Continuous (fun w : ℝ × ℝ => (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))) :=
      continuous_fst.prodMk (((continuous_const.sub continuous_snd).add continuous_const).sub
        (hZe_cd.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)))
    have hg_meas : AEStronglyMeasurable (fun w : ℝ × ℝ => g (a.1 - lam * w.1, w.2)) (volume.restrict Sdom) :=
      (hg_cont.comp (s := Sdom) ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd).continuousOn
        (fun w hw => ⟨Set.mem_univ _, hw.2⟩)).aestronglyMeasurable hSdom_meas
    exact ((NearPot.Gcut_measurable ϱ d).comp hu_cont.measurable).aestronglyMeasurable.mul hg_meas
  let C_maj : ℝ := Mg * (lam + 4) / (2 * π)
  have hdom_prod : IntegrableOn (fun w : ℝ × ℝ =>
      C_maj * |w.1 - 0| ^ (-(1 / 2 : ℝ)) * |w.2 - a.2| ^ (-(1 / 2 : ℝ))) Sdom volume := by
    have h1 := ((pw_integrable_abs_rpow_neg_half (c := 0) hd₂_pos).const_mul C_maj).mul_prod
      (pw_integrable_abs_rpow_neg_half (c := a.2) hhi_pos)
    have hsub : Sdom ⊆ Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi := Set.prod_mono Subset.rfl fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;>
        exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    have h1' : IntegrableOn (fun w : ℝ × ℝ => (C_maj * |w.1 - 0| ^ (-(1 / 2 : ℝ))) * |w.2 - a.2| ^ (-(1 / 2 : ℝ)))
        (Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi) volume := by
      simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using h1
    exact (h1'.mono_set hsub).congr_fun (fun w _ => by ring) hSdom_meas
  refine hdom_prod.mono' hmeas_2d ?_
  have hae_s : ∀ᵐ w ∂(volume.restrict Sdom), w.1 ≠ 0 ∧ w.2 ≠ a.2 := by
    have h1 : (volume : Measure (ℝ × ℝ)) {w : ℝ × ℝ | w.1 = 0} = 0 := by
      have : {w : ℝ × ℝ | w.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext w; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    have h2 : (volume : Measure (ℝ × ℝ)) {w : ℝ × ℝ | w.2 = a.2} = 0 := by
      have : {w : ℝ × ℝ | w.2 = a.2} = (univ : Set ℝ) ×ˢ ({a.2} : Set ℝ) := by ext w; simp
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    have hu : (volume : Measure (ℝ × ℝ)) ({w : ℝ × ℝ | w.1 = 0} ∪ {w : ℝ × ℝ | w.2 = a.2}) = 0 :=
      nonpos_iff_eq_zero.1 ((measure_union_le _ _).trans (by rw [h1, h2, add_zero]))
    have hae : ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)), w.1 ≠ 0 ∧ w.2 ≠ a.2 := by
      rw [ae_iff]
      have heq : {w : ℝ × ℝ | ¬(w.1 ≠ 0 ∧ w.2 ≠ a.2)} = {w : ℝ × ℝ | w.1 = 0} ∪ {w : ℝ × ℝ | w.2 = a.2} := by
        ext w; simp only [mem_ofPred_eq, mem_union]; tauto
      rw [heq]; exact hu
    exact ae_restrict_of_ae hae
  filter_upwards [ae_restrict_mem hSdom_meas, hae_s] with w hw ⟨hw1, hw2⟩
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  set v : ℝ := a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)
  have hlip_w := hZe_lip a (a.1 - lam * w.1, w.2)
  have hv_low : |a.2 - w.2| ≤ (4 / 3 : ℝ) * |v| + (lam / 3) * |w.1| := by
    have htri : |a.2 - w.2| ≤ |v| + |Ze a - Ze (a.1 - lam * w.1, w.2)| := by
      calc |a.2 - w.2| = |v - (Ze a - Ze (a.1 - lam * w.1, w.2))| := by dsimp only [v]; congr 1; ring
        _ ≤ _ := abs_sub _ _
    have hsub1 : |a.1 - (a.1 - lam * w.1)| = lam * |w.1| := by
      rw [show a.1 - (a.1 - lam * w.1) = lam * w.1 by ring, abs_mul, abs_of_pos hlam]
    rw [hsub1] at hlip_w; linarith
  have hrad_low : √(|w.1| * |w.2 - a.2|) ≤ (lam + 4) * √(w.1 ^ 2 + v ^ 2) := by
    have h1 : |w.1| ≤ √(w.1 ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    have h2 : |v| ≤ √(w.1 ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
    have h3 : |w.2 - a.2| ≤ (lam + 4) * √(w.1 ^ 2 + v ^ 2) := by
      rw [abs_sub_comm]; nlinarith [abs_nonneg w.1, abs_nonneg v]
    have h4 : |w.1| ≤ (lam + 4) * √(w.1 ^ 2 + v ^ 2) := by nlinarith [Real.sqrt_nonneg (w.1 ^ 2 + v ^ 2)]
    exact (Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul h4 h3 (abs_nonneg _) (by positivity))).trans_eq
      (Real.sqrt_sq (by positivity))
  have hG_bd : |Gcut ϱ d (w.1, v)| ≤ 1 / (2 * π * √(w.1 ^ 2 + v ^ 2)) := by
    dsimp only [Gcut]
    rw [abs_div, abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * √(w.1 ^ 2 + v ^ 2))]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)) (by positivity)
  have hrad_pos : 0 < √(w.1 ^ 2 + v ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_pos_of_ne_zero hw1, sq_nonneg v])
  have hinv : 1 / √(w.1 ^ 2 + v ^ 2) ≤ (lam + 4) * (|w.1 - 0| ^ (-(1 / 2 : ℝ)) * |w.2 - a.2| ^ (-(1 / 2 : ℝ))) := by
    have habs1 : 0 < |w.1| := abs_pos.2 hw1
    have habs2 : 0 < |w.2 - a.2| := abs_pos.2 (sub_ne_zero.2 hw2)
    rw [sub_zero, Real.rpow_neg habs1.le, Real.rpow_neg habs2.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← mul_inv, ← Real.sqrt_mul habs1.le, one_div]
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hrad_pos, div_mul_eq_mul_div,
      le_div_iff₀ (Real.sqrt_pos.2 (mul_pos habs1 habs2)), one_mul]
    linarith
  calc |Gcut ϱ d (w.1, v)| * |g (a.1 - lam * w.1, w.2)|
      ≤ (1 / (2 * π * √(w.1 ^ 2 + v ^ 2))) * Mg := mul_le_mul hG_bd (hg_bd _ hw.2) (abs_nonneg _) (by positivity)
    _ = (Mg / (2 * π)) * (1 / √(w.1 ^ 2 + v ^ 2)) := by ring
    _ ≤ (Mg / (2 * π)) * ((lam + 4) * (|w.1 - 0| ^ (-(1 / 2 : ℝ)) * |w.2 - a.2| ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = C_maj * |w.1 - 0| ^ (-(1 / 2 : ℝ)) * |w.2 - a.2| ^ (-(1 / 2 : ℝ)) := by dsimp only [C_maj]; ring

/-- Change-of-variable + Fubini representation of `Tcut d₂ - Tcut d₁` via `gMid1D` on `Sdom`. -/
private lemma pw_Tcut_sub_rep (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₁ d₂ lam : ℝ} (hd₁ : 4 * (P.hi + 2) ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (hlam : 0 < lam)
    {Z Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ 1 / 4)
    (hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze q = Z q)
    {g : ℝ × ℝ → ℝ} {Mg : ℝ} (hg_cont : ContinuousOn g (univ ×ˢ P.E))
    (hg_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |g q| ≤ Mg)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Tcut ϱ d₂ lam P Z g a - Tcut ϱ d₁ lam P Z g a =
      ∫ w in Icc (-d₂) d₂ ×ˢ P.E,
        gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * g (a.1 - lam * w.1, w.2) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd₁₂
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  obtain ⟨_, _, hG_tmp⟩ := gMid1D_props ϱ hhi_pos hd₁ 0
  have hG_eq_s := (hG_tmp hd₁₂).2.2
  have hT_cov : ∀ d : ℝ, 0 < d → d ≤ d₂ →
      Tcut ϱ d lam P Z g a =
        ∫ s in Icc (-d₂) d₂, ∫ y' in P.E,
          Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * g (a.1 - lam * s, y') := by
    intro d hd hdd2
    dsimp only [Tcut]
    have hsub1 := MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun x' =>
      ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * g (x', y') / lam) a.1
    simp only [sub_sub_cancel] at hsub1
    rw [← hsub1]
    have hsub2 := Measure.integral_comp_mul_left (g := fun t =>
      ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * g (a.1 - t, y') / lam) lam
    simp only [abs_inv, abs_of_pos hlam, smul_eq_mul] at hsub2
    have hrew : (∫ t, ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * g (a.1 - t, y') / lam) =
        ∫ s, ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * g (a.1 - lam * s, y') := by
      have h1 : (∫ t, ∫ y' in P.E, Gcut ϱ d (t / lam, a.2 - y' + Z a - Z (a.1 - t, y')) * g (a.1 - t, y') / lam) =
          lam * ∫ s, ∫ y' in P.E, Gcut ϱ d (lam * s / lam, a.2 - y' + Z a - Z (a.1 - lam * s, y')) * g (a.1 - lam * s, y') / lam := by
        rw [hsub2, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
      rw [h1, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      rw [mul_div_cancel_left₀ s hlam.ne', hZe_eq a ha, hZe_eq (a.1 - lam * s, y') hy']
      field_simp [hlam.ne']
    rw [hrew]
    have hsupp : ∀ s ∉ Icc (-d₂) d₂,
        (∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * g (a.1 - lam * s, y')) = 0 := by
      intro s hs
      have hgt : d₂ < |s| := by by_contra hc; push Not at hc; exact hs (abs_le.1 hc)
      obtain ⟨r, hr_lt, hr_zero⟩ := ϱ.support
      have hr_le : r ≤ |s / d| := by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
      have h0 : ∀ y' : ℝ, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * g (a.1 - lam * s, y') = 0 := fun y' => by
        dsimp only [Gcut]; rw [hr_zero _ hr_le]; simp
      simp only [h0, integral_zero]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hint_cut : ∀ d : ℝ, 0 < d →
      IntegrableOn (fun w : ℝ × ℝ =>
        Gcut ϱ d (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * g (a.1 - lam * w.1, w.2))
        Sdom volume := fun d hd => pw_Gcut_integrableOn_Sdom ϱ hP hd₂_pos hd hlam hZe_cd hZe_bd hg_cont hg_bd ha
  rw [hT_cov d₂ hd₂_pos le_rfl, hT_cov d₁ hd₁_pos hd₁₂]
  have hFub : ∀ d : ℝ, 0 < d →
      (∫ s in Icc (-d₂) d₂, ∫ y' in P.E, Gcut ϱ d (s, a.2 - y' + Ze a - Ze (a.1 - lam * s, y')) * g (a.1 - lam * s, y')) =
        ∫ w in Sdom, Gcut ϱ d (w.1, a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * g (a.1 - lam * w.1, w.2) := by
    intro d hd
    have hI := hint_cut d hd
    dsimp only [Sdom] at hI ⊢
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hI]
  rw [hFub d₂ hd₂_pos, hFub d₁ hd₁_pos, ← integral_sub (hint_cut d₂ hd₂_pos) (hint_cut d₁ hd₁_pos)]
  refine setIntegral_congr_fun hSdom_meas fun w hw => ?_
  have hv_abs : |a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)| ≤ 2 * P.hi + 2 := by
    have hZa : |Ze a| ≤ 1 / 4 := by
      have := hZe_bd 0 (Nat.zero_le _) a; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hZw : |Ze (a.1 - lam * w.1, w.2)| ≤ 1 / 4 := by
      have := hZe_bd 0 (Nat.zero_le _) (a.1 - lam * w.1, w.2); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have h1 := abs_sub (a.2 - w.2 + Ze a) (Ze (a.1 - lam * w.1, w.2))
    have h2 := abs_add_le (a.2 - w.2) (Ze a)
    have h3 := abs_sub a.2 w.2
    linarith [ha.2, hw.2.2]
  have hgm := hG_eq_s w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) hv_abs
  dsimp only [Gmid] at hgm
  rw [← hgm]; ring

/-- Pointwise `C^k` bounds on the mid-range integrands `I1(·, w)` and `I2(·, w)` with explicit `d₂ * |lam₁ - lam₂| * δ`. -/
private lemma pw_mid_integrand_bd (ϱ : GevreyBump) {P : Profile} (k : ℕ)
    {d₁ d₂ lam_hi lam₁ lam₂ MG Mp Cext δ : ℝ} (hlam_hi_pos : 0 < lam_hi) (hMG1 : 1 ≤ MG)
    (hMp_pos : 0 < Mp) (hCext_pos : 0 < Cext) (hd₂_ge1 : 1 ≤ d₂)
    (hlam₁ : 0 < lam₁) (hlam₁_hi : lam₁ ≤ lam_hi) (hlam₂ : 0 < lam₂) (hlam₂_hi : lam₂ ≤ lam_hi)
    (hδ0 : 0 ≤ δ) (hCextδ_4 : Cext * δ ≤ 1 / 4)
    {Ze Zex : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (k + 2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ k + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ Cext * δ)
    (hZex_cd : ContDiff ℝ (k + 1 : ℕ) Zex)
    (hZex_bd : ∀ i ≤ k + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Zex q‖ ≤ Cext * δ)
    (hG_cd_s : ∀ s : ℝ, ContDiff ℝ ∞ (gMid1D ϱ d₁ d₂ s))
    (hG_bd_s : ∀ s : ℝ, ∀ j ≤ k + 1, ∀ v : ℝ, ‖iteratedFDeriv ℝ j (gMid1D ϱ d₁ d₂ s) v‖ ≤ MG)
    {w : ℝ × ℝ} (hw1 : |w.1| ≤ d₂) (hpw : |P.p w.2| ≤ Mp) :
    let CG : ℝ := (k.factorial : ℝ) * MG * (3 : ℝ) ^ k
    let K1 : ℝ := (2 : ℝ) ^ k * Cext * CG
    let K2 : ℝ := (2 : ℝ) ^ k * K1 * lam_hi + (2 : ℝ) ^ k * CG * (1 + lam_hi) * Cext
    (∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
        (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) -
         gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2))) * P.p w.2) a‖ ≤
      Mp * K1 * d₂ * |lam₁ - lam₂| * δ) ∧
    (∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
        (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (x.1 - lam₁ * w.1, w.2)) -
         gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (x.1 - lam₂ * w.1, w.2))) * P.p w.2) a‖ ≤
      Mp * K2 * d₂ * |lam₁ - lam₂| * δ) := by
  intro CG K1 K2
  have hMG_pos : 0 < MG := by linarith
  have hCG_pos : 0 < CG := by dsimp only [CG]; positivity
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  let u₁ : ℝ × ℝ → ℝ := fun a => a.2 - w.2 + Ze a - Ze (a.1 - lam₁ * w.1, w.2)
  let u₂ : ℝ × ℝ → ℝ := fun a => a.2 - w.2 + Ze a - Ze (a.1 - lam₂ * w.1, w.2)
  have hsl_bd : ∀ (f : ℝ × ℝ → ℝ) (r : ℕ) (B c : ℝ), 0 ≤ B → ContDiff ℝ (r : ℕ) f →
      (∀ i ≤ r, ∀ q, ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ContDiff ℝ (r : ℕ) (fun p : ℝ × ℝ => f (p.1 - c, w.2)) ∧
      ∀ i ≤ r, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => f (p.1 - c, w.2)) a‖ ≤ B := by
    intro f r B c hB hf_cd hf_bd
    refine ⟨hf_cd.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const), fun i hi a => ?_⟩
    let slL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)
    have hslL : ‖slL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [slL, Prod.norm_def]
    have hsh_cd : ContDiff ℝ (i : ℕ) (fun q : ℝ × ℝ => f (q + (-c, w.2))) :=
      (hf_cd.of_le (by exact_mod_cast hi)).comp (contDiff_id.add contDiff_const)
    have hfn : (fun p : ℝ × ℝ => f (p.1 - c, w.2)) = (fun q : ℝ × ℝ => f (q + (-c, w.2))) ∘ slL := by
      ext p; simp [slL, sub_eq_add_neg]
    rw [hfn, slL.iteratedFDeriv_comp_right hsh_cd a (i := i) le_rfl, iteratedFDeriv_comp_add_right]
    calc ‖(iteratedFDeriv ℝ i f _).compContinuousLinearMap (fun _ => slL)‖
        ≤ ‖iteratedFDeriv ℝ i f _‖ * ∏ _ : Fin i, ‖slL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ B * 1 := mul_le_mul (hf_bd i hi _) (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) hslL)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
      _ = B := mul_one B
  have hu_props : ∀ lam : ℝ, ContDiff ℝ k (fun a : ℝ × ℝ => a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.2 - w.2 + Ze p - Ze (p.1 - lam * w.1, w.2)) a‖ ≤ 3 := by
    intro lam
    obtain ⟨hsl_cd, hsl_b⟩ := hsl_bd Ze (k + 2) (Cext * δ) (lam * w.1) (by positivity) hZe_cd hZe_bd
    refine ⟨((contDiff_snd.sub contDiff_const).add (hZe_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2)))).sub
      (hsl_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2))), fun l hl1 hlk a => ?_⟩
    have hlin_cd : ContDiff ℝ (l : ℕ) (fun p : ℝ × ℝ => p.2 - w.2) := contDiff_snd.sub contDiff_const
    have hZe_l : ContDiff ℝ (l : ℕ) Ze := hZe_cd.of_le (by exact_mod_cast (by omega : l ≤ k + 2))
    have hsl_l : ContDiff ℝ (l : ℕ) (fun p : ℝ × ℝ => Ze (p.1 - lam * w.1, w.2)) :=
      hsl_cd.of_le (by exact_mod_cast (by omega : l ≤ k + 2))
    have hfn_sub : (fun p : ℝ × ℝ => p.2 - w.2 + Ze p - Ze (p.1 - lam * w.1, w.2)) =
        (fun p => p.2 - w.2 + Ze p) - (fun p => Ze (p.1 - lam * w.1, w.2)) := rfl
    have hfn_add : (fun p : ℝ × ℝ => p.2 - w.2 + Ze p) = (fun p => p.2 - w.2) + Ze := rfl
    rw [hfn_sub, iteratedFDeriv_sub_apply (hlin_cd.add hZe_l).contDiffAt hsl_l.contDiffAt,
      hfn_add, iteratedFDeriv_add_apply hlin_cd.contDiffAt hZe_l.contDiffAt]
    have hlin_bd : ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.2 - w.2) a‖ ≤ 1 := by
      have hsub_c : iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.2 - w.2) a =
          iteratedFDeriv ℝ l (fun p : ℝ × ℝ => p.2) a := by
        have hfn : (fun p : ℝ × ℝ => p.2 - w.2) = (fun p : ℝ × ℝ => p.2) - (fun _ => w.2) := rfl
        rw [hfn, iteratedFDeriv_sub_apply contDiff_snd.contDiffAt contDiff_const.contDiffAt,
          iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, sub_zero]
      rw [hsub_c]
      cases l with
      | zero => omega
      | succ l' =>
        cases l' with
        | zero =>
          rw [norm_iteratedFDeriv_one]
          have hfd : fderiv ℝ (fun p : ℝ × ℝ => p.2) a = ContinuousLinearMap.snd ℝ ℝ ℝ :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
          rw [hfd]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
        | succ l'' =>
          have h0 : iteratedFDeriv ℝ (l'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) a = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
            have hf : fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
              funext fun _ => ContinuousLinearMap.fderiv _
            rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l''), Pi.zero_apply, map_zero]
          change ‖iteratedFDeriv ℝ (l'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) a‖ ≤ 1
          rw [h0, norm_zero]; exact zero_le_one
    calc ‖iteratedFDeriv ℝ l (fun p => p.2 - w.2) a + iteratedFDeriv ℝ l Ze a -
            iteratedFDeriv ℝ l (fun p => Ze (p.1 - lam * w.1, w.2)) a‖
        ≤ ‖iteratedFDeriv ℝ l (fun p => p.2 - w.2) a + iteratedFDeriv ℝ l Ze a‖ +
          ‖iteratedFDeriv ℝ l (fun p => Ze (p.1 - lam * w.1, w.2)) a‖ := norm_sub_le _ _
      _ ≤ (‖iteratedFDeriv ℝ l (fun p => p.2 - w.2) a‖ + ‖iteratedFDeriv ℝ l Ze a‖) +
          ‖iteratedFDeriv ℝ l (fun p => Ze (p.1 - lam * w.1, w.2)) a‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (1 + Cext * δ) + Cext * δ := add_le_add (add_le_add hlin_bd (hZe_bd l (by omega) a)) (hsl_b l (by omega) a)
      _ ≤ 3 := by linarith
  have hu1 := hu_props lam₁
  have hu2 := hu_props lam₂
  have hudiff_eq : (fun p : ℝ × ℝ => u₁ p - u₂ p) =
      fun p => Ze (p.1 - lam₂ * w.1, w.2) - Ze (p.1 - lam₁ * w.1, w.2) := by
    ext p; dsimp only [u₁, u₂]; ring
  have hudiff_s := pw_shift_diff_props Ze (k + 2) (Cext * δ) (lam₂ * w.1) (lam₁ * w.1) w.2
    (by omega) (by positivity) hZe_cd hZe_bd
  have hudiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p => u₁ p - u₂ p) a‖ ≤ (Cext * d₂) * (|lam₁ - lam₂| * δ) := fun i hi a => by
    rw [hudiff_eq]
    have h1 := hudiff_s.2 i (by omega) a
    rw [show |lam₂ * w.1 - lam₁ * w.1| = |lam₁ - lam₂| * |w.1| by rw [← sub_mul, abs_mul, abs_sub_comm]] at h1
    calc ‖iteratedFDeriv ℝ i (fun p => Ze (p.1 - lam₂ * w.1, w.2) - Ze (p.1 - lam₁ * w.1, w.2)) a‖
        ≤ |lam₁ - lam₂| * |w.1| * (Cext * δ) := h1
      _ ≤ |lam₁ - lam₂| * d₂ * (Cext * δ) := by gcongr
      _ = (Cext * d₂) * (|lam₁ - lam₂| * δ) := by ring
  have hgdiff := pw_hadamard_comp_diff_bd (k := k) (g := gMid1D ϱ d₁ d₂ w.1)
    (u₁ := u₁) (u₂ := u₂) (MG := MG) (Bu := 3) (Cu := Cext * d₂) (Δ := |lam₁ - lam₂| * δ)
    (by linarith) (by norm_num) (by positivity) (by positivity)
    (hG_cd_s w.1) (hG_bd_s w.1) hu1.1 hu2.1 hu1.2 hu2.2 hudiff_bd
  have hgdiff_k1 : ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p => gMid1D ϱ d₁ d₂ w.1 (u₁ p) - gMid1D ϱ d₁ d₂ w.1 (u₂ p)) a‖ ≤
        K1 * d₂ * |lam₁ - lam₂| * δ := fun i hi a =>
    (hgdiff i hi a).trans_eq (by dsimp only [K1, CG]; ring)
  have hgu2_cd : ContDiff ℝ k (fun p => gMid1D ϱ d₁ d₂ w.1 (u₂ p)) :=
    ((hG_cd_s w.1).of_le (by simp)).comp hu2.1
  have hgu2_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p => gMid1D ϱ d₁ d₂ w.1 (u₂ p)) a‖ ≤ CG := fun i hi a => by
    have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
      ((hG_cd_s w.1).of_le (by simp)) hu2.1 (by exact_mod_cast hi) a
      (fun l hl => hG_bd_s w.1 l (by omega) _)
      (fun l hl1 hli => (hu2.2 l hl1 (hli.trans hi) a).trans (le_self_pow₀ (by norm_num) (by omega)))
    have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    have hpow : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hi
    exact hle.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by linarith)) hpow (by positivity) (by positivity))
  let h₁ : ℝ × ℝ → ℝ := fun p => lam₁ * Zex (p.1 - lam₁ * w.1, w.2)
  let h₂ : ℝ × ℝ → ℝ := fun p => lam₂ * Zex (p.1 - lam₂ * w.1, w.2)
  obtain ⟨hs1_cd, hs1_b⟩ := hsl_bd Zex (k + 1) (Cext * δ) (lam₁ * w.1) (by positivity) hZex_cd hZex_bd
  obtain ⟨hs2_cd, hs2_b⟩ := hsl_bd Zex (k + 1) (Cext * δ) (lam₂ * w.1) (by positivity) hZex_cd hZex_bd
  have hh1_cd : ContDiff ℝ k h₁ := contDiff_const.mul (hs1_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 1)))
  have hh2_cd : ContDiff ℝ k h₂ := contDiff_const.mul (hs2_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 1)))
  have hh1_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i h₁ a‖ ≤ lam_hi * (Cext * δ) := fun i hi a => by
    have hfn : h₁ = fun p => lam₁ • Zex (p.1 - lam₁ * w.1, w.2) := rfl
    rw [hfn, iteratedFDeriv_const_smul_apply' ((hs1_cd.of_le (Nat.cast_le.2 (by omega : i ≤ k + 1))).contDiffAt),
      norm_smul, Real.norm_eq_abs, abs_of_pos hlam₁]
    exact mul_le_mul hlam₁_hi (hs1_b i (by omega) a) (norm_nonneg _) hlam_hi_pos.le
  have hZex_diff := pw_shift_diff_props Zex (k + 1) (Cext * δ) (lam₁ * w.1) (lam₂ * w.1) w.2
    (by omega) (by positivity) hZex_cd hZex_bd
  have hhdiff_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun p => h₁ p - h₂ p) a‖ ≤ (1 + lam_hi) * Cext * d₂ * |lam₁ - lam₂| * δ := fun i hi a => by
    have hrew : (fun p : ℝ × ℝ => h₁ p - h₂ p) =
        (fun p => (lam₁ - lam₂) • Zex (p.1 - lam₁ * w.1, w.2)) +
        (fun p => lam₂ • (Zex (p.1 - lam₁ * w.1, w.2) - Zex (p.1 - lam₂ * w.1, w.2))) := by
      ext p; dsimp only [h₁, h₂]; simp only [Pi.add_apply, smul_eq_mul]; ring
    have hc1 : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => (lam₁ - lam₂) • Zex (p.1 - lam₁ * w.1, w.2)) :=
      (hs1_cd.of_le (Nat.cast_le.2 (by omega : i ≤ k + 1))).const_smul _
    have hc2 : ContDiff ℝ (i : ℕ) (fun p : ℝ × ℝ => lam₂ • (Zex (p.1 - lam₁ * w.1, w.2) - Zex (p.1 - lam₂ * w.1, w.2))) :=
      ((hs1_cd.sub hs2_cd).of_le (Nat.cast_le.2 (by omega : i ≤ k + 1))).const_smul _
    rw [hrew, iteratedFDeriv_add_apply hc1.contDiffAt hc2.contDiffAt,
      iteratedFDeriv_const_smul_apply' (hs1_cd.of_le (Nat.cast_le.2 (by omega : i ≤ k + 1))).contDiffAt,
      iteratedFDeriv_const_smul_apply' ((hs1_cd.sub hs2_cd).of_le (Nat.cast_le.2 (by omega : i ≤ k + 1))).contDiffAt]
    have h1 : ‖(lam₁ - lam₂) • iteratedFDeriv ℝ i (fun p => Zex (p.1 - lam₁ * w.1, w.2)) a‖ ≤
        d₂ * |lam₁ - lam₂| * (Cext * δ) := by
      rw [norm_smul, Real.norm_eq_abs]
      have ha := mul_le_mul_of_nonneg_left (hs1_b i (by omega) a) (abs_nonneg (lam₁ - lam₂))
      have : 0 ≤ |lam₁ - lam₂| * (Cext * δ) := by positivity
      nlinarith
    have h2 : ‖lam₂ • iteratedFDeriv ℝ i (fun p => Zex (p.1 - lam₁ * w.1, w.2) - Zex (p.1 - lam₂ * w.1, w.2)) a‖ ≤
        lam_hi * d₂ * |lam₁ - lam₂| * (Cext * δ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam₂]
      have hd := hZex_diff.2 i (by omega) a
      rw [← sub_mul, abs_mul] at hd
      calc lam₂ * ‖iteratedFDeriv ℝ i (fun p => Zex (p.1 - lam₁ * w.1, w.2) - Zex (p.1 - lam₂ * w.1, w.2)) a‖
          ≤ lam_hi * (|lam₁ - lam₂| * |w.1| * (Cext * δ)) :=
            mul_le_mul hlam₂_hi hd (norm_nonneg _) hlam_hi_pos.le
        _ ≤ lam_hi * (|lam₁ - lam₂| * d₂ * (Cext * δ)) := by gcongr
        _ = lam_hi * d₂ * |lam₁ - lam₂| * (Cext * δ) := by ring
    calc ‖_ + _‖ ≤ ‖(lam₁ - lam₂) • _‖ + ‖lam₂ • _‖ := norm_add_le _ _
      _ ≤ d₂ * |lam₁ - lam₂| * (Cext * δ) + lam_hi * d₂ * |lam₁ - lam₂| * (Cext * δ) := add_le_add h1 h2
      _ = (1 + lam_hi) * Cext * d₂ * |lam₁ - lam₂| * δ := by ring
  have hprod_bd : ∀ {f g : ℝ × ℝ → ℝ} {Bf Bg : ℝ}, 0 ≤ Bf → 0 ≤ Bg →
      ContDiff ℝ k f → ContDiff ℝ k g →
      (∀ j ≤ k, ∀ a, ‖iteratedFDeriv ℝ j f a‖ ≤ Bf) →
      (∀ j ≤ k, ∀ a, ‖iteratedFDeriv ℝ j g a‖ ≤ Bg) →
      ∀ i ≤ k, ∀ a, ‖iteratedFDeriv ℝ i (fun p => f p * g p) a‖ ≤ (2 : ℝ) ^ k * Bf * Bg := by
    intro f g Bf Bg hBf hBg hf_cd hg_cd hf_b hg_b i hi a
    have hm := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := k) hf_cd hg_cd a (by exact_mod_cast hi)
    calc ‖iteratedFDeriv ℝ i (fun p => f p * g p) a‖
        ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f a‖ * ‖iteratedFDeriv ℝ (i - j) g a‖ := hm
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Bf * Bg) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hf_b j (hji.trans hi) a)
            (hg_b (i - j) ((Nat.sub_le i j).trans hi) a) (norm_nonneg _) hBf) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ i * (Bf * Bg) := by
          rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
      _ ≤ (2 : ℝ) ^ k * Bf * Bg := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  constructor
  · intro i hi a
    have hcd1 : ContDiff ℝ k (fun x => gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) :=
      (((hG_cd_s w.1).of_le (by simp)).comp hu1.1).sub hgu2_cd
    have hfn : (fun x : ℝ × ℝ => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * P.p w.2) =
        fun x => P.p w.2 • (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) := by
      ext x; simp [mul_comm]
    rw [hfn, iteratedFDeriv_const_smul_apply' ((hcd1.of_le (by exact_mod_cast hi)).contDiffAt),
      norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hpw (hgdiff_k1 i hi a) (norm_nonneg _) hMp_pos.le).trans_eq (by ring)
  · intro i hi a
    have hcd_diff : ContDiff ℝ k (fun x => gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) :=
      (((hG_cd_s w.1).of_le (by simp)).comp hu1.1).sub hgu2_cd
    have ht1_cd : ContDiff ℝ k (fun x => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x) :=
      hcd_diff.mul hh1_cd
    have ht2_cd : ContDiff ℝ k (fun x => gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) :=
      hgu2_cd.mul (hh1_cd.sub hh2_cd)
    have hsplit : (fun x : ℝ × ℝ => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) * h₁ x - gMid1D ϱ d₁ d₂ w.1 (u₂ x) * h₂ x) * P.p w.2) =
        fun x => P.p w.2 • ((gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x +
          gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) := by
      ext x; simp only [smul_eq_mul]; ring
    have hadd_fn : (fun x : ℝ × ℝ => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x +
          gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) =
        (fun x => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x) +
        (fun x => gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) := rfl
    rw [hsplit, iteratedFDeriv_const_smul_apply' (((ht1_cd.add ht2_cd).of_le (by exact_mod_cast hi)).contDiffAt),
      norm_smul, Real.norm_eq_abs, hadd_fn,
      iteratedFDeriv_add_apply ((ht1_cd.of_le (by exact_mod_cast hi)).contDiffAt)
        ((ht2_cd.of_le (by exact_mod_cast hi)).contDiffAt)]
    have hb1 := hprod_bd (by positivity) (by positivity) hcd_diff hh1_cd hgdiff_k1 hh1_bd i hi a
    have hb1' : (2 : ℝ) ^ k * (K1 * d₂ * |lam₁ - lam₂| * δ) * (lam_hi * (Cext * δ)) ≤
        (2 : ℝ) ^ k * K1 * lam_hi * (d₂ * |lam₁ - lam₂| * δ) := by
      have h1 : Cext * δ ≤ 1 := by linarith
      have hnn : 0 ≤ (2 : ℝ) ^ k * K1 * lam_hi * (d₂ * |lam₁ - lam₂| * δ) := by positivity
      nlinarith
    have hb2 := hprod_bd (by positivity) (by positivity) hgu2_cd (hh1_cd.sub hh2_cd) hgu2_bd hhdiff_bd i hi a
    have htot : ‖iteratedFDeriv ℝ i (fun x => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x) a +
        iteratedFDeriv ℝ i (fun x => gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) a‖ ≤
        K2 * d₂ * |lam₁ - lam₂| * δ := by
      calc ‖iteratedFDeriv ℝ i (fun x => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x) a +
              iteratedFDeriv ℝ i (fun x => gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) a‖
          ≤ ‖iteratedFDeriv ℝ i (fun x => (gMid1D ϱ d₁ d₂ w.1 (u₁ x) - gMid1D ϱ d₁ d₂ w.1 (u₂ x)) * h₁ x) a‖ +
            ‖iteratedFDeriv ℝ i (fun x => gMid1D ϱ d₁ d₂ w.1 (u₂ x) * (h₁ x - h₂ x)) a‖ := norm_add_le _ _
        _ ≤ (2 : ℝ) ^ k * K1 * lam_hi * (d₂ * |lam₁ - lam₂| * δ) +
            (2 : ℝ) ^ k * CG * ((1 + lam_hi) * Cext * d₂ * |lam₁ - lam₂| * δ) := add_le_add (hb1.trans hb1') hb2
        _ = K2 * d₂ * |lam₁ - lam₂| * δ := by dsimp only [K2]; ring
    exact (mul_le_mul hpw htot (norm_nonneg _) hMp_pos.le).trans_eq (by ring)

/-- `AEStronglyMeasurable` in `w` of `iteratedFDeriv ℝ i (I1/I2 · w) a` on `Sdom`. -/
private lemma pw_mid_aesm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (k : ℕ)
    {d₁ d₂ lam₁ lam₂ : ℝ} (hd₁_pos : 0 < d₁) {Sdom : Set (ℝ × ℝ)}
    {Ze Zex : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (k + 2 : ℕ) Ze) (hZex_cd : ContDiff ℝ (k + 1 : ℕ) Zex)
    (c_flag : Bool) {i : ℕ} (hi : i ≤ k) (a : ℝ × ℝ) :
    AEStronglyMeasurable (fun w : ℝ × ℝ =>
      iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
        if c_flag then
          (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) -
           gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2))) * P.p w.2
        else
          (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (x.1 - lam₁ * w.1, w.2)) -
           gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (x.1 - lam₂ * w.1, w.2))) * P.p w.2) a)
      (volume.restrict Sdom) := by
  have hp_cd : ContDiff ℝ ∞ P.p := profile_p_smooth hP
  let U_out : Set (ℝ × ℝ) := {w : ℝ × ℝ | d₁ / 4 < |w.1|}
  let S_in : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| < d₁ / 2}
  have hSin_meas : MeasurableSet S_in := measurableSet_lt measurable_fst.abs measurable_const
  let gS : ℝ × ℝ → ℝ := fun z =>
    ((ϱ.toFun (z.1 / d₂) - ϱ.toFun (z.1 / d₁)) / (2 * π * |z.1|)) * (1 + (z.2 / |z.1|) ^ 2) ^ (-(1 / 2 : ℝ))
  have hgS_cd : ContDiffOn ℝ ∞ gS {z : ℝ × ℝ | d₁ / 4 < |z.1|} := by
    intro z hz
    change d₁ / 4 < |z.1| at hz
    have hne : z.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hz; linarith
    have habs_cd : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => |w.1|) z := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (contDiffAt_fst.neg).congr_of_eventuallyEq
          (Filter.Eventually.mono ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt) fun w hw => abs_of_neg hw)
      · exact contDiffAt_fst.congr_of_eventuallyEq
          (Filter.Eventually.mono ((isOpen_lt continuous_const continuous_fst).mem_nhds hgt) fun w hw => abs_of_pos hw)
    have habs_pos : 0 < |z.1| := abs_pos.2 hne
    have hnum : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d₂) - ϱ.toFun (w.1 / d₁)) z :=
      ((ϱ.smooth.comp (contDiff_fst.div_const d₂)).sub (ϱ.smooth.comp (contDiff_fst.div_const d₁))).contDiffAt
    have hden : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => 2 * π * |w.1|) z := contDiffAt_const.mul habs_cd
    have hq : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => w.2 / |w.1|) z := contDiffAt_snd.div habs_cd habs_pos.ne'
    have hrp : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (1 + (w.2 / |w.1|) ^ 2) ^ (-(1 / 2 : ℝ))) z :=
      (contDiffAt_const.add (hq.pow 2)).rpow_const_of_ne (by positivity)
    exact ((hnum.div hden (by positivity)).mul hrp).contDiffWithinAt
  let F_sm : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    if c_flag then
      (gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₁ * p.2.1, p.2.2)) -
       gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₂ * p.2.1, p.2.2))) * P.p p.2.2
    else
      (gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₁ * p.2.1, p.2.2)) * (lam₁ * Zex (p.1.1 - lam₁ * p.2.1, p.2.2)) -
       gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₂ * p.2.1, p.2.2)) * (lam₂ * Zex (p.1.1 - lam₂ * p.2.1, p.2.2))) * P.p p.2.2
  have hUopen : IsOpen ((univ : Set (ℝ × ℝ)) ×ˢ U_out) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_fst.abs)
  have hFsm_cd : ContDiffOn ℝ k F_sm ((univ : Set (ℝ × ℝ)) ×ˢ U_out) := by
    have hu_cd : ∀ lam : ℝ, ContDiff ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam * p.2.1, p.2.2))) := fun lam =>
      (contDiff_fst.comp contDiff_snd).prodMk
        ((((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd)).add
          ((hZe_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp contDiff_fst)).sub
          ((hZe_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp
            (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
              (contDiff_snd.comp contDiff_snd))))
    have h1 : ContDiffOn ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₁ * p.2.1, p.2.2))) (univ ×ˢ U_out) :=
      (hgS_cd.of_le (by simp)).comp (hu_cd lam₁).contDiffOn (fun p hp => hp.2)
    have h2 : ContDiffOn ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        gS (p.2.1, p.1.2 - p.2.2 + Ze p.1 - Ze (p.1.1 - lam₂ * p.2.1, p.2.2))) (univ ×ˢ U_out) :=
      (hgS_cd.of_le (by simp)).comp (hu_cd lam₂).contDiffOn (fun p hp => hp.2)
    have hp_cd_p : ContDiffOn ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => P.p p.2.2) (univ ×ˢ U_out) :=
      ((hp_cd.of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    cases c_flag
    · dsimp only [F_sm]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hz1 : ContDiffOn ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => lam₁ * Zex (p.1.1 - lam₁ * p.2.1, p.2.2)) (univ ×ˢ U_out) :=
        (contDiff_const.mul ((hZex_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 1))).comp
          (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_snd.comp contDiff_snd)))).contDiffOn
      have hz2 : ContDiffOn ℝ k (fun p : (ℝ × ℝ) × (ℝ × ℝ) => lam₂ * Zex (p.1.1 - lam₂ * p.2.1, p.2.2)) (univ ×ˢ U_out) :=
        (contDiff_const.mul ((hZex_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 1))).comp
          (((contDiff_fst.comp contDiff_fst).sub (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_snd.comp contDiff_snd)))).contDiffOn
      exact ((h1.mul hz1).sub (h2.mul hz2)).mul hp_cd_p
    · dsimp only [F_sm]; simp only [↓reduceIte]
      exact (h1.sub h2).mul hp_cd_p
  let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
  let G_out : (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × ℝ) ℝ := fun w =>
    (iteratedFDerivWithin ℝ i F_sm (univ ×ˢ U_out) (a, w)).compContinuousLinearMap (fun _ => inlL)
  have hGout_cont : ContinuousOn G_out U_out := by
    have h1 := hFsm_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hUopen.uniqueDiffOn
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp_continuousOn
      (h1.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨trivial, hw⟩))
  have hSin_compl_sub : S_inᶜ ⊆ U_out := fun w hw => by
    change ¬ |w.1| < d₁ / 2 at hw
    change d₁ / 4 < |w.1|
    linarith
  have heq_pw : (fun w : ℝ × ℝ => iteratedFDeriv ℝ i (fun x : ℝ × ℝ =>
        if c_flag then
          (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) -
           gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2))) * P.p w.2
        else
          (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (x.1 - lam₁ * w.1, w.2)) -
           gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (x.1 - lam₂ * w.1, w.2))) * P.p w.2) a) =
      S_inᶜ.indicator G_out := by
    funext w
    by_cases hw : w ∈ S_in
    · have hnot_mem : w ∉ S_inᶜ := fun h => h hw
      rw [Set.indicator_of_notMem hnot_mem]
      have hzero : (fun x : ℝ × ℝ =>
          if c_flag then
            (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) -
             gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2))) * P.p w.2
          else
            (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (x.1 - lam₁ * w.1, w.2)) -
             gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (x.1 - lam₂ * w.1, w.2))) * P.p w.2) =
          fun _ => 0 := by
        ext x; cases c_flag <;> simp [gMid1D, show |w.1| < d₁ / 2 from hw]
      rw [hzero]
      cases i with
      | zero => ext; simp
      | succ i' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i')]; simp
    · have hw_c : w ∈ S_inᶜ := hw
      have hw_U : w ∈ U_out := hSin_compl_sub hw_c
      rw [Set.indicator_of_mem hw_c]
      have hnotlt : ¬ |w.1| < d₁ / 2 := hw
      have hfn : (fun x : ℝ × ℝ =>
          if c_flag then
            (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) -
             gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2))) * P.p w.2
          else
            (gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (x.1 - lam₁ * w.1, w.2)) -
             gMid1D ϱ d₁ d₂ w.1 (x.2 - w.2 + Ze x - Ze (x.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (x.1 - lam₂ * w.1, w.2))) * P.p w.2) =
          fun x => F_sm (x, w) := by
        ext x; cases c_flag <;> simp [F_sm, gMid1D, gS, hnotlt]
      rw [hfn]
      have hopen_mem : (a, w) ∈ (univ : Set (ℝ × ℝ)) ×ˢ U_out := ⟨trivial, hw_U⟩
      have hcd_at : ContDiffAt ℝ (i : ℕ) F_sm (a, w) :=
        (hFsm_cd.of_le (by exact_mod_cast hi)).contDiffAt (hUopen.mem_nhds hopen_mem)
      have hstep : ∀ (n : ℕ) (G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (x₀ : ℝ × ℝ), ContDiffAt ℝ (n : ℕ) G (x₀, w) →
          iteratedFDeriv ℝ n (fun x => G (x, w)) x₀ =
            (iteratedFDeriv ℝ n G (x₀, w)).compContinuousLinearMap (fun _ => inlL) := by
        intro n
        induction n with
        | zero => intro G x₀ _; ext; simp [inlL]
        | succ n ihn =>
          intro G x₀ hG
          have hnhd : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (n : ℕ) G (x, w) := by
            have h1 := hG.eventually (by simp)
            have h2 : ContinuousAt (fun x : ℝ × ℝ => (x, w)) x₀ := (continuous_id.prodMk continuous_const).continuousAt
            exact (h2.eventually h1).mono fun x hx => hx.of_le (Nat.cast_le.2 (Nat.le_succ n))
          have hloc : (fun x => iteratedFDeriv ℝ n (fun t => G (t, w)) x) =ᶠ[𝓝 x₀]
              fun x => (iteratedFDeriv ℝ n G (x, w)).compContinuousLinearMap (fun _ => inlL) :=
            hnhd.mono fun x hx => ihn G x hx
          have hf_eq : fderiv ℝ (fun x => iteratedFDeriv ℝ n (fun t => G (t, w)) x) x₀ =
              fderiv ℝ (fun x => (iteratedFDeriv ℝ n G (x, w)).compContinuousLinearMap (fun _ => inlL)) x₀ :=
            hloc.fderiv_eq
          have hfdG : HasFDerivAt (fun p => iteratedFDeriv ℝ n G p) (fderiv ℝ (iteratedFDeriv ℝ n G) (x₀, w)) (x₀, w) := by
            have h1 : ContDiffAt ℝ (1 : ℕ) (iteratedFDeriv ℝ n G) (x₀, w) :=
              hG.iteratedFDeriv_right (m := (1 : ℕ)) (i := n) (by norm_cast; omega)
            exact (h1.differentiableAt (by norm_num)).hasFDerivAt
          have hpair : HasFDerivAt (fun x : ℝ × ℝ => (x, w)) inlL x₀ := by
            have h := (hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) w x₀)
            have heqL : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = inlL :=
              ContinuousLinearMap.ext fun v => by simp [inlL]
            rwa [heqL] at h
          let compL := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
            (E := fun _ : Fin n => ℝ × ℝ) (E₁ := fun _ : Fin n => (ℝ × ℝ) × (ℝ × ℝ)) (F := ℝ) (fun _ => inlL)
          have hcomp_fd : fderiv ℝ (fun x => (iteratedFDeriv ℝ n G (x, w)).compContinuousLinearMap fun _ => inlL) x₀ =
              compL.comp ((fderiv ℝ (iteratedFDeriv ℝ n G) (x₀, w)).comp inlL) :=
            (compL.hasFDerivAt.comp x₀ (hfdG.comp x₀ hpair)).fderiv
          ext m
          rw [iteratedFDeriv_succ_apply_left, hf_eq, hcomp_fd]
          simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_succ_apply_left, compL, inlL,
            ContinuousLinearMap.inl_apply]
          rfl
      rw [hstep i F_sm a hcd_at]
      dsimp only [G_out]
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hUopen.uniqueDiffOn hcd_at hopen_mem]
  rw [heq_pw]
  exact (aestronglyMeasurable_indicator_iff hSin_meas.compl).2
    ((hGout_cont.mono hSin_compl_sub).aestronglyMeasurable hSin_meas.compl)

/-- Same-graph mid-range (`d₁` to `d₂`) `CmLe2 P k` bound with EXPLICIT `d₂² * |lam₁ - lam₂| * δ`! -/
private theorem graphVel_mid_sameZ_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d₁ lam_lo lam_hi : ℝ} (hd₁ : 4 * (P.hi + 2) ≤ d₁)
    (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) (k : ℕ) :
    ∃ C_mid ε_mid : ℝ, 0 < C_mid ∧ 0 < ε_mid ∧
      ∀ {d₂ lam₁ lam₂ δ : ℝ} {Z : ℝ × ℝ → ℝ},
        d₁ ≤ d₂ → lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        0 ≤ δ → δ ≤ ε_mid → PerX 1 Z → CmLe P (k + 2) Z δ →
        CmLe2 P k (fun q =>
          (graphVel ϱ (some d₂) P lam₁ Z q - graphVel ϱ (some d₁) P lam₁ Z q) -
          (graphVel ϱ (some d₂) P lam₂ Z q - graphVel ϱ (some d₁) P lam₂ Z q))
          (C_mid * d₂ ^ 2 * |lam₁ - lam₂| * δ) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₁_ge1 : (1 : ℝ) ≤ d₁ := by linarith
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨MG, hMG1, hG1D⟩ := gMid1D_props ϱ hhi_pos hd₁ (k + 1)
  obtain ⟨Cext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (k + 2)
  have hp_cd : ContDiff ℝ ∞ P.p := profile_p_smooth hP
  obtain ⟨Mp_raw, hMp_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-P.hi) P.hi) hp_cd.continuous.continuousOn
  obtain ⟨Mp, hMp_def⟩ : ∃ x : ℝ, x = max Mp_raw 1 := ⟨_, rfl⟩
  have hMp_pos : 0 < Mp := by rw [hMp_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Mp := fun y hy => by
    have hy' : y ∈ Icc (-P.hi) P.hi := by
      rw [hE_eq] at hy; rcases hy with h | h <;>
        exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    have h1 : |P.p y| ≤ Mp_raw := by simpa [Real.norm_eq_abs] using hMp_raw y hy'
    rw [hMp_def]; exact h1.trans (le_max_left _ _)
  obtain ⟨ε_mid, hεmid_def⟩ : ∃ x : ℝ, x = min (min (1 / (4 * Cext + 1)) (P.lo / 2)) (1 / 2) := ⟨_, rfl⟩
  have hεmid_pos : 0 < ε_mid := by
    rw [hεmid_def]; exact lt_min (lt_min (by positivity) (by linarith [hP.lo_pos])) (by norm_num)
  let CG : ℝ := (k.factorial : ℝ) * MG * (3 : ℝ) ^ k
  let K1 : ℝ := (2 : ℝ) ^ k * Cext * CG
  let K2 : ℝ := (2 : ℝ) ^ k * K1 * lam_hi + (2 : ℝ) ^ k * CG * (1 + lam_hi) * Cext
  let C_mid : ℝ := 4 * P.hi * Mp * (K1 + K2) + 1
  have hCG_pos : 0 < CG := by dsimp only [CG]; positivity
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  refine ⟨C_mid, ε_mid, by dsimp only [C_mid]; positivity, hεmid_pos, ?_⟩
  intro d₂ lam₁ lam₂ δ Z hd₁₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hδ0 hδ_le hZ_per hZ_cm
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd₁₂
  have hd₂_ge1 : (1 : ℝ) ≤ d₂ := hd₁_ge1.trans hd₁₂
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  have hδ_lo : δ ≤ P.lo / 2 := hδ_le.trans (by rw [hεmid_def]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (by rw [hεmid_def]; exact min_le_right _ _)
  have hCextδ_4 : Cext * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * Cext + 1) := hδ_le.trans (by rw [hεmid_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    have h2 : δ * (4 * Cext + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  have hZ_ok : GraphOK P Z := graphOK_of_cmLe_small' hP (by omega) hδ0 hδ_lo hδ_half hZ_cm
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k + 2) Z
  have hZe_res := hExt Z δ hδ0 (by rw [← hE_eq]; exact hZ_cm.1) (by rw [← hE_eq]; exact hZ_cm.2)
  have hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (k + 2) Z (by rw [← hE_eq]; exact hq)
  have hZe_x_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → deriv (fun t => Ze (t, q.2)) q.1 = deriv (fun t => Z (t, q.2)) q.1 :=
    fun q hq => by congr 1; ext t; exact hZe_eq (t, q.2) hq
  let Zex : ℝ × ℝ → ℝ := fun q => fderiv ℝ Ze q (1, 0)
  have hZex_eq : ∀ q : ℝ × ℝ, deriv (fun t => Ze (t, q.2)) q.1 = Zex q := fun q => by
    have h1 := (hZe_res.1.differentiable (by simp) q).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (h1.comp_hasDerivAt q.1 h2).deriv
  have hZex_cd : ContDiff ℝ (k + 1 : ℕ) Zex :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.1 (hZe_res.1.of_le (by exact_mod_cast le_rfl))).2.2
  have hZex_bd : ∀ i ≤ k + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Zex q‖ ≤ Cext * δ := fun i hi q => by
    let evL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hev : ‖evL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]; exact (L.le_opNorm ((1 : ℝ), (0 : ℝ))).trans (by simp [Prod.norm_def])
    have hfd_cd : ContDiff ℝ (i : ℕ) (fderiv ℝ Ze) :=
      ((contDiff_succ_iff_fderiv.1 (hZe_res.1.of_le (by exact_mod_cast le_rfl))).2.2).of_le (Nat.cast_le.2 hi)
    have hcomp := evL.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) le_rfl (i := i)
    calc ‖iteratedFDeriv ℝ i Zex q‖
        = ‖evL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ Ze) q)‖ := by rw [← hcomp]; rfl
      _ ≤ ‖evL‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Ze) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Ze q‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
      _ ≤ 1 * (Cext * δ) := mul_le_mul_of_nonneg_left (hZe_res.2 (i + 1) (by omega) q) zero_le_one
      _ = Cext * δ := one_mul _
  obtain ⟨hG_cd_s, hG_bd_s, _⟩ := hG1D hd₁₂
  let Sdom : Set (ℝ × ℝ) := Icc (-d₂) d₂ ×ˢ P.E
  have hSdom_meas : MeasurableSet Sdom := measurableSet_Icc.prod hE_meas
  have hSdom_fin : volume Sdom < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl (show P.E ⊆ Icc (-P.hi) P.hi from fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;>
        exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩))) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hvol_Sdom : (volume Sdom).toReal ≤ 4 * P.hi * d₂ := by
    have hsub : Sdom ⊆ Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi := Set.prod_mono Subset.rfl fun y hy => by
      rw [hE_eq] at hy; rcases hy with h | h <;>
        exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
    have h1 : volume Sdom ≤ volume (Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi) := measure_mono hsub
    have h2 : volume (Icc (-d₂) d₂ ×ˢ Icc (-P.hi) P.hi) = ENNReal.ofReal (4 * P.hi * d₂) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [h2] at h1
    exact (ENNReal.toReal_le_toReal hSdom_fin.ne ENNReal.ofReal_ne_top).2 h1 |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  let I1 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    (gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam₁ * w.1, w.2)) -
     gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam₂ * w.1, w.2))) * P.p w.2
  let I2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a w =>
    (gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam₁ * w.1, w.2)) * (lam₁ * Zex (a.1 - lam₁ * w.1, w.2)) -
     gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam₂ * w.1, w.2)) * (lam₂ * Zex (a.1 - lam₂ * w.1, w.2))) * P.p w.2
  have hrep : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      ((graphVel ϱ (some d₂) P lam₁ Z a - graphVel ϱ (some d₁) P lam₁ Z a) -
       (graphVel ϱ (some d₂) P lam₂ Z a - graphVel ϱ (some d₁) P lam₂ Z a)) =
      (∫ w in Sdom, I1 a w, ∫ w in Sdom, I2 a w) := by
    intro a ha
    have hV1 := Vgraph_cut_of_cmLe1 ϱ hP zero_lt_one hd₂_pos hlam₁ hZ_per (cmLe_mono_order (by omega) hZ_cm) hZ_ok a
    have hV1' := Vgraph_cut_of_cmLe1 ϱ hP zero_lt_one hd₁_pos hlam₁ hZ_per (cmLe_mono_order (by omega) hZ_cm) hZ_ok a
    have hV2 := Vgraph_cut_of_cmLe1 ϱ hP zero_lt_one hd₂_pos hlam₂ hZ_per (cmLe_mono_order (by omega) hZ_cm) hZ_ok a
    have hV2' := Vgraph_cut_of_cmLe1 ϱ hP zero_lt_one hd₁_pos hlam₂ hZ_per (cmLe_mono_order (by omega) hZ_cm) hZ_ok a
    have hZe2_cd : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (by exact_mod_cast (by omega : 2 ≤ k + 2))
    have hZe2_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ 1 / 4 := fun i hi q =>
      (hZe_res.2 i (by omega) q).trans hCextδ_4
    have hg1_cont : ContinuousOn (fun q : ℝ × ℝ => P.p q.2) (univ ×ˢ P.E) :=
      (hp_cd.continuous.comp continuous_snd).continuousOn
    have hg2_cont : ContinuousOn (fun q : ℝ × ℝ => P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) (univ ×ˢ P.E) :=
      ((hp_cd.continuous.comp continuous_snd).mul hZex_cd.continuous).continuousOn.congr fun q hq => by
        simp only [Pi.mul_apply, Function.comp_apply]; rw [← hZe_x_eq q hq.2, hZex_eq q]
    have hg2_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |P.p q.2 * deriv (fun x => Z (x, q.2)) q.1| ≤ Mp * (Cext * δ) := fun q hq => by
      rw [← hZe_x_eq q hq, hZex_eq q, abs_mul]
      have h1 := hZex_bd 0 (Nat.zero_le _) q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      exact mul_le_mul (hp_bd q.2 hq) h1 (abs_nonneg _) hMp_pos.le
    have h1a := pw_Tcut_sub_rep ϱ hP hd₁ hd₁₂ hlam₁ hZe2_cd hZe2_bd hZe_eq hg1_cont (fun q hq => hp_bd q.2 hq) ha
    have h1b := pw_Tcut_sub_rep ϱ hP hd₁ hd₁₂ hlam₂ hZe2_cd hZe2_bd hZe_eq hg1_cont (fun q hq => hp_bd q.2 hq) ha
    have h2a := pw_Tcut_sub_rep ϱ hP hd₁ hd₁₂ hlam₁ hZe2_cd hZe2_bd hZe_eq hg2_cont hg2_bd ha
    have h2b := pw_Tcut_sub_rep ϱ hP hd₁ hd₁₂ hlam₂ hZe2_cd hZe2_bd hZe_eq hg2_cont hg2_bd ha
    have hint_gmid : ∀ (lam : ℝ) (h_fn : ℝ × ℝ → ℝ) (Mh : ℝ),
        Continuous h_fn → (∀ q, |h_fn q| ≤ Mh) →
        IntegrableOn (fun w : ℝ × ℝ =>
          gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) * h_fn (a.1 - lam * w.1, w.2) * P.p w.2)
          Sdom volume := by
      intro lam h_fn Mh hh_cont hh_bd
      have : IsFiniteMeasure (volume.restrict Sdom) := ⟨by simp [hSdom_fin]⟩
      have hmeas_g : Measurable (fun w : ℝ × ℝ => gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))) := by
        unfold gMid1D
        refine Measurable.ite (measurableSet_lt measurable_fst.abs measurable_const) measurable_const ?_
        have h1 : Measurable (fun w : ℝ × ℝ => (ϱ.toFun (w.1 / d₂) - ϱ.toFun (w.1 / d₁)) / (2 * π * |w.1|)) :=
          (((ϱ.smooth.continuous.comp (continuous_fst.div_const d₂)).sub
            (ϱ.smooth.continuous.comp (continuous_fst.div_const d₁))).measurable).div
            (continuous_const.mul continuous_fst.abs).measurable
        have hv_m : Measurable (fun w : ℝ × ℝ => a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) :=
          (((continuous_const.sub continuous_snd).add continuous_const).sub
            (hZe_res.1.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd))).measurable
        exact h1.mul ((measurable_const.add ((hv_m.div measurable_fst.abs).pow_const 2)).pow_const (-(1 / 2 : ℝ)))
      refine (integrable_const (MG * max Mh 0 * Mp)).mono'
        ((hmeas_g.aestronglyMeasurable.mul
          (hh_cont.comp ((continuous_const.sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)).aestronglyMeasurable).mul
          (hp_cd.continuous.comp continuous_snd).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have hg_w : |gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))| ≤ MG := by
        have := hG_bd_s w.1 0 (Nat.zero_le _) (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2))
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact mul_le_mul (mul_le_mul hg_w ((hh_bd _).trans (le_max_left _ _)) (abs_nonneg _) (by linarith))
        (hp_bd w.2 hw.2) (abs_nonneg _) (by positivity)
    apply Prod.ext
    · simp only [Prod.fst_sub, hV1, hV1', hV2, hV2', h1a, h1b]
      have hi1 := hint_gmid lam₁ (fun _ => 1) 1 continuous_const (fun _ => by norm_num)
      have hi2 := hint_gmid lam₂ (fun _ => 1) 1 continuous_const (fun _ => by norm_num)
      simp only [mul_one] at hi1 hi2
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun hSdom_meas fun w _ => by dsimp only [I1]; ring
    · simp only [Prod.snd_sub, hV1, hV1', hV2, hV2']
      have hmul : ∀ (lam x y : ℝ), lam * x - lam * y = lam * (x - y) := fun _ _ _ => by ring
      rw [hmul, hmul, h2a, h2b, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have hEq_lam : ∀ (lam : ℝ),
          (∫ w in Sdom, lam * (gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
            (P.p w.2 * deriv (fun x => Z (x, w.2)) (a.1 - lam * w.1)))) =
          ∫ w in Sdom, gMid1D ϱ d₁ d₂ w.1 (a.2 - w.2 + Ze a - Ze (a.1 - lam * w.1, w.2)) *
            (lam * Zex (a.1 - lam * w.1, w.2)) * P.p w.2 := fun lam =>
        setIntegral_congr_fun hSdom_meas fun w hw => by
          rw [← hZe_x_eq (a.1 - lam * w.1, w.2) hw.2, hZex_eq (a.1 - lam * w.1, w.2)]; ring
      rw [hEq_lam lam₁, hEq_lam lam₂]
      have hi1 := hint_gmid lam₁ (fun q => lam₁ * Zex q) (lam₁ * (Cext * δ))
        (continuous_const.mul hZex_cd.continuous) (fun q => by
          rw [abs_mul, abs_of_pos hlam₁]
          have := hZex_bd 0 (Nat.zero_le _) q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
          exact mul_le_mul_of_nonneg_left this hlam₁.le)
      have hi2 := hint_gmid lam₂ (fun q => lam₂ * Zex q) (lam₂ * (Cext * δ))
        (continuous_const.mul hZex_cd.continuous) (fun q => by
          rw [abs_mul, abs_of_pos hlam₂]
          have := hZex_bd 0 (Nat.zero_le _) q; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
          exact mul_le_mul_of_nonneg_left this hlam₂.le)
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun hSdom_meas fun w _ => by dsimp only [I2]; ring
  have : IsFiniteMeasure (volume.restrict Sdom) := ⟨by simp [hSdom_fin]⟩
  have hI1_cd_w : ∀ w : ℝ × ℝ, ContDiff ℝ k (fun x => I1 x w) := fun w => by
    have hu_c : ∀ lam : ℝ, ContDiff ℝ k (fun x : ℝ × ℝ => x.2 - w.2 + Ze x - Ze (x.1 - lam * w.1, w.2)) := fun lam =>
      ((contDiff_snd.sub contDiff_const).add (hZe_res.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2)))).sub
        ((hZe_res.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const))
    exact ((((hG_cd_s w.1).of_le (by simp)).comp (hu_c lam₁)).sub
      (((hG_cd_s w.1).of_le (by simp)).comp (hu_c lam₂))).mul contDiff_const
  have hI2_cd_w : ∀ w : ℝ × ℝ, ContDiff ℝ k (fun x => I2 x w) := fun w => by
    have hu_c : ∀ lam : ℝ, ContDiff ℝ k (fun x : ℝ × ℝ => x.2 - w.2 + Ze x - Ze (x.1 - lam * w.1, w.2)) := fun lam =>
      ((contDiff_snd.sub contDiff_const).add (hZe_res.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2)))).sub
        ((hZe_res.1.of_le (by exact_mod_cast (by omega : k ≤ k + 2))).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_const))
    have hz_c : ∀ lam : ℝ, ContDiff ℝ k (fun x : ℝ × ℝ => lam * Zex (x.1 - lam * w.1, w.2)) := fun lam =>
      contDiff_const.mul ((hZex_cd.of_le (by exact_mod_cast (by omega : k ≤ k + 1))).comp
        ((contDiff_fst.sub contDiff_const).prodMk contDiff_const))
    exact (((((hG_cd_s w.1).of_le (by simp)).comp (hu_c lam₁)).mul (hz_c lam₁)).sub
      ((((hG_cd_s w.1).of_le (by simp)).comp (hu_c lam₂)).mul (hz_c lam₂))).mul contDiff_const
  have hdom1 := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict Sdom) (Mp * K1 * d₂ * |lam₁ - lam₂| * δ))
    (fun _ => by positivity) k I1 hI1_cd_w
    (fun i hi a => by simpa only [↓reduceIte] using pw_mid_aesm ϱ hP k hd₁_pos hZe_res.1 hZex_cd true hi a)
    (fun i hi => by
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw a
      exact (pw_mid_integrand_bd ϱ k hlam_hi_pos hMG1 hMp_pos hCext_pos hd₂_ge1 hlam₁ hlam₁_hi hlam₂ hlam₂_hi
        hδ0 hCextδ_4 hZe_res.1 hZe_res.2 hZex_cd hZex_bd hG_cd_s hG_bd_s (abs_le.2 hw.1) (hp_bd w.2 hw.2)).1 i hi a)
  have hdom2 := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict Sdom) (Mp * K2 * d₂ * |lam₁ - lam₂| * δ))
    (fun _ => by positivity) k I2 hI2_cd_w
    (fun i hi a => by simpa only [Bool.false_eq_true, ↓reduceIte] using pw_mid_aesm ϱ hP k hd₁_pos hZe_res.1 hZex_cd false hi a)
    (fun i hi => by
      filter_upwards [ae_restrict_mem hSdom_meas] with w hw a
      exact (pw_mid_integrand_bd ϱ k hlam_hi_pos hMG1 hMp_pos hCext_pos hd₂_ge1 hlam₁ hlam₁_hi hlam₂ hlam₂_hi
        hδ0 hCextδ_4 hZe_res.1 hZe_res.2 hZex_cd hZex_bd hG_cd_s hG_bd_s (abs_le.2 hw.1) (hp_bd w.2 hw.2)).2 i hi a)
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hrep1 : Set.EqOn (fun q => ((graphVel ϱ (some d₂) P lam₁ Z q - graphVel ϱ (some d₁) P lam₁ Z q) -
      (graphVel ϱ (some d₂) P lam₂ Z q - graphVel ϱ (some d₁) P lam₂ Z q)).1)
      (fun q => ∫ w in Sdom, I1 q w) ((univ : Set ℝ) ×ˢ P.E) := fun q hq => by dsimp only; rw [hrep q hq.2]
  have hrep2 : Set.EqOn (fun q => ((graphVel ϱ (some d₂) P lam₁ Z q - graphVel ϱ (some d₁) P lam₁ Z q) -
      (graphVel ϱ (some d₂) P lam₂ Z q - graphVel ϱ (some d₁) P lam₂ Z q)).2)
      (fun q => ∫ w in Sdom, I2 q w) ((univ : Set ℝ) ×ˢ P.E) := fun q hq => by dsimp only; rw [hrep q hq.2]
  refine ⟨⟨hdom1.1.contDiffOn.congr hrep1, fun i hi a ha => ?_⟩,
          ⟨hdom2.1.contDiffOn.congr hrep2, fun i hi a ha => ?_⟩⟩
  · rw [iteratedFDerivWithin_congr hrep1 ha,
      iteratedFDerivWithin_eq_iteratedFDeriv hU (hdom1.1.of_le (by exact_mod_cast hi)).contDiffAt ha]
    calc ‖iteratedFDeriv ℝ i (fun q => ∫ w in Sdom, I1 q w) a‖
        ≤ ∫ _w in Sdom, Mp * K1 * d₂ * |lam₁ - lam₂| * δ := hdom1.2 i hi a
      _ = (volume Sdom).toReal * (Mp * K1 * d₂ * |lam₁ - lam₂| * δ) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (4 * P.hi * d₂) * (Mp * K1 * d₂ * |lam₁ - lam₂| * δ) := mul_le_mul_of_nonneg_right hvol_Sdom (by positivity)
      _ = (4 * P.hi * Mp * K1) * (d₂ ^ 2 * |lam₁ - lam₂| * δ) := by ring
      _ ≤ C_mid * d₂ ^ 2 * |lam₁ - lam₂| * δ := by
          have h1 : 4 * P.hi * Mp * K1 ≤ C_mid := by dsimp only [C_mid]; nlinarith [mul_pos hhi_pos hMp_pos]
          have hnn : 0 ≤ d₂ ^ 2 * |lam₁ - lam₂| * δ := by positivity
          nlinarith
  · rw [iteratedFDerivWithin_congr hrep2 ha,
      iteratedFDerivWithin_eq_iteratedFDeriv hU (hdom2.1.of_le (by exact_mod_cast hi)).contDiffAt ha]
    calc ‖iteratedFDeriv ℝ i (fun q => ∫ w in Sdom, I2 q w) a‖
        ≤ ∫ _w in Sdom, Mp * K2 * d₂ * |lam₁ - lam₂| * δ := hdom2.2 i hi a
      _ = (volume Sdom).toReal * (Mp * K2 * d₂ * |lam₁ - lam₂| * δ) := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (4 * P.hi * d₂) * (Mp * K2 * d₂ * |lam₁ - lam₂| * δ) := mul_le_mul_of_nonneg_right hvol_Sdom (by positivity)
      _ = (4 * P.hi * Mp * K2) * (d₂ ^ 2 * |lam₁ - lam₂| * δ) := by ring
      _ ≤ C_mid * d₂ ^ 2 * |lam₁ - lam₂| * δ := by
          have h1 : 4 * P.hi * Mp * K2 ≤ C_mid := by dsimp only [C_mid]; nlinarith [mul_pos hhi_pos hMp_pos]
          have hnn : 0 ≤ d₂ ^ 2 * |lam₁ - lam₂| * δ := by positivity
          nlinarith

/-! ### Section 3: Near-range (`d_fixed`) `O(|lam₁ - lam₂| * δ)` `CmLe2 P m` bound -/

private lemma pw_near_comp_bd {P : Profile} (hP : P.IsStrip) (m : ℕ)
    {c₀ x₀ r lam_lo C_sob C_mv C_hm M_near C_wdiff C_d2 C_v K_w C_loc dlam δ : ℝ}
    (hc₀_pos : 0 < c₀) (_hlam_lo : 0 < lam_lo) (hr_pos : 0 < r)
    (hrinv_lo : 1 / 2 ≤ r⁻¹) (hrinv_hi : r⁻¹ ≤ 2) (hrinv_sub : |r⁻¹ - 1| ≤ 2 * lam_lo⁻¹ * dlam)
    (hCsob : 0 < C_sob) (hCmv : 0 < C_mv) (hChm : 0 < C_hm) (hMnear : 0 < M_near)
    (hCwdiff : 0 < C_wdiff) (hCd2 : 0 < C_d2) (hCv : 0 < C_v) (hKw : 0 < K_w)
    (hdlam : 0 ≤ dlam) (hδ : 0 ≤ δ)
    (hCloc_def : C_loc = (2 : ℝ) ^ m * (C_sob * C_mv * (C_hm * √M_near * C_wdiff)) +
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹) * (C_v * K_w))
    (hDil2 : ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ (m + 1 : ℕ) f → (∀ l ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ B) →
      ∀ l ≤ m, ∀ q : ℝ × ℝ, |q.1| ≤ R →
        ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤ C_d2 * (R + 1) * |c - 1| * B)
    {comp v1 v2 : ℝ × ℝ → ℝ} {i : ℕ} (hi : i ≤ m) {a : ℝ × ℝ} (ha : a ∈ (univ : Set ℝ) ×ˢ P.E)
    (hx₀ : x₀ = a.1 - c₀)
    (hloc : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (c₀ - 1) (c₀ + 1) → p.2 ∈ P.E →
      comp (p.1 + x₀, p.2) = (v1 (p.1 / r, p.2) - v2 (p.1 / r, p.2)) + (v2 (p.1 / r, p.2) - v2 p))
    (hvdiff : CmLe P m (fun p => v1 p - v2 p) (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ)))))
    (hv2_cd : ContDiff ℝ (m + 2 : ℕ) v2)
    (hv2_bd : ∀ j ≤ m + 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j v2 p‖ ≤ C_v * (K_w * δ)) :
    ‖iteratedFDerivWithin ℝ i comp ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * dlam * δ := by
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hvadd : ((x₀, (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
    ext q; simp only [Set.mem_vadd_set, mem_prod, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a1, a2, ha2, hq⟩
      have h2 : a2 = q.2 := by simpa using congrArg Prod.snd hq
      exact h2 ▸ ha2
    · intro hq2; exact ⟨q.1 - x₀, q.2, hq2, by ext <;> [simp [add_sub_cancel]; simp]⟩
  have ha_eq : (c₀, a.2) + (x₀, 0) = a := by ext <;> [simp [hx₀]; simp]
  have htr : iteratedFDerivWithin ℝ i (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2) =
      iteratedFDerivWithin ℝ i comp ((univ : Set ℝ) ×ˢ P.E) a := by
    have hfn : (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) = fun p => comp (p + (x₀, 0)) :=
      funext fun p => by congr 1; apply Prod.ext <;> simp
    rw [hfn, iteratedFDerivWithin_comp_add_right, hvadd, ha_eq]
  rw [← htr]
  let fA : ℝ × ℝ → ℝ := fun p => v1 (p.1 / r, p.2) - v2 (p.1 / r, p.2)
  let fB : ℝ × ℝ → ℝ := fun p => v2 (r⁻¹ * p.1, p.2) - v2 p
  have hnhd_eq : (fun p : ℝ × ℝ => comp (p.1 + x₀, p.2)) =ᶠ[𝓝[(univ : Set ℝ) ×ˢ P.E] (c₀, a.2)]
      (fun p => fA p + fB p) := by
    have hopen : IsOpen ((Prod.fst ⁻¹' Ioo (c₀ - 1) (c₀ + 1)) : Set (ℝ × ℝ)) :=
      isOpen_Ioo.preimage continuous_fst
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨by linarith, by linarith⟩), self_mem_nhdsWithin] with p hp1 hp2
    dsimp only [fA, fB]; rw [show r⁻¹ * p.1 = p.1 / r by ring]; exact hloc p hp1 hp2.2
  have hc₀_mem : (c₀, a.2) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, ha.2⟩
  rw [hnhd_eq.iteratedFDerivWithin_eq (by
    dsimp only [fA, fB]; rw [show r⁻¹ * c₀ = c₀ / r by ring]
    exact hloc (c₀, a.2) ⟨by linarith, by linarith⟩ ha.2)]
  have hfA_cm : CmLe P m fA ((2 : ℝ) ^ m * (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ))))) := by
    have hsc := cmLe_scaleX hP (c := r⁻¹) hvdiff
    have hfn : (fun p : ℝ × ℝ => v1 (r⁻¹ * p.1, p.2) - v2 (r⁻¹ * p.1, p.2)) = fA := by
      ext p; dsimp only [fA]; rw [show r⁻¹ * p.1 = p.1 / r by ring]
    rw [hfn] at hsc
    refine cmLe_mono_C ?_ hsc
    have hmax : (max 1 |r⁻¹|) ^ m ≤ (2 : ℝ) ^ m := by
      rw [abs_of_pos (inv_pos.2 hr_pos)]
      exact pow_le_pow_left₀ (by positivity) (max_le (by norm_num) hrinv_hi) m
    exact mul_le_mul_of_nonneg_right hmax (by positivity)
  have hfB_cd : ContDiff ℝ (m + 1 : ℕ) fB :=
    ((hv2_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).sub
      (hv2_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
  have hadd := iteratedFDerivWithin_add_apply (𝕜 := ℝ)
    ((hfA_cm.1.of_le (by exact_mod_cast hi)) (c₀, a.2) hc₀_mem)
    ((hfB_cd.of_le (by exact_mod_cast (by omega : i ≤ m + 1))).contDiffAt.contDiffWithinAt)
    hU hc₀_mem
  change ‖iteratedFDerivWithin ℝ i (fA + fB) ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2)‖ ≤ _
  rw [hadd]
  have hA_le := hfA_cm.2 i hi (c₀, a.2) hc₀_mem
  have hB_eq : iteratedFDerivWithin ℝ i fB ((univ : Set ℝ) ×ˢ P.E) (c₀, a.2) = iteratedFDeriv ℝ i fB (c₀, a.2) :=
    iteratedFDerivWithin_eq_iteratedFDeriv hU ((hfB_cd.of_le (by exact_mod_cast (by omega : i ≤ m + 1))).contDiffAt) hc₀_mem
  have hB_le : ‖iteratedFDeriv ℝ i fB (c₀, a.2)‖ ≤ C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹ * dlam) * (C_v * (K_w * δ)) := by
    have h1 := hDil2 (R := c₀ + 1) (c := r⁻¹) (B := C_v * (K_w * δ)) (f := v2)
      (by linarith) hrinv_lo hrinv_hi (by positivity)
      (hv2_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))
      (fun l hl p => hv2_bd l (by omega) p) i hi (c₀, a.2) (by dsimp only; rw [abs_of_pos hc₀_pos]; linarith)
    calc ‖iteratedFDeriv ℝ i fB (c₀, a.2)‖
        ≤ C_d2 * (c₀ + 1 + 1) * |r⁻¹ - 1| * (C_v * (K_w * δ)) := h1
      _ ≤ C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹ * dlam) * (C_v * (K_w * δ)) := by
          have : c₀ + 1 + 1 = c₀ + 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrinv_sub (by positivity)) (by positivity)
  calc ‖iteratedFDerivWithin ℝ i fA _ (c₀, a.2) + iteratedFDerivWithin ℝ i fB _ (c₀, a.2)‖
      ≤ ‖iteratedFDerivWithin ℝ i fA _ (c₀, a.2)‖ + ‖iteratedFDerivWithin ℝ i fB _ (c₀, a.2)‖ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ m * (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ)))) +
        C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹ * dlam) * (C_v * (K_w * δ)) := by rw [hB_eq]; exact add_le_add hA_le hB_le
    _ = C_loc * dlam * δ := by rw [hCloc_def]; ring

/-- Pointwise `iteratedFDerivWithin` bound for `G(p) = graphVel d_fixed r Y p - graphVel d_fixed 1 Y p`. -/
private lemma pw_near_pointwise_bd (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {d_fixed lam_lo lam₂ r dlam δ : ℝ}
    {c₀ b_w c_w M_near C_ext C_ψ C_ψ2 C_hm C_mv ε_mv C_sob C_v ε_v C_d1 C_d2 S_up K_w C_wdiff C_loc : ℝ}
    (hd_4 : 4 * (P.hi + 1) ≤ d_fixed) (hlam_lo : 0 < lam_lo) (hlam₂ : 0 < lam₂)
    (hc₀_def : c₀ = 2 * d_fixed + 16) (hbw_def : b_w = 3) (hcw_def : c_w = 4 * c₀ + 2 * d_fixed + 16)
    (hMnear_ge1 : 1 ≤ M_near) (hcw_lt : c_w + 2 < 2 * π * M_near)
    (hCext_pos : 0 < C_ext) (hCψ_pos : 0 < C_ψ) (hCψ2_pos : 0 < C_ψ2) (hChm_pos : 0 < C_hm)
    (hCmv_pos : 0 < C_mv) (hεmv_pos : 0 < ε_mv) (hCsob_pos : 0 < C_sob) (hCv_pos : 0 < C_v)
    (_hεv_pos : 0 < ε_v) (hCd1_pos : 0 < C_d1) (hCd2_pos : 0 < C_d2) (hSup_pos : 0 < S_up)
    (hKw_def : K_w = C_ψ * (2 : ℝ) ^ (m + 3) * C_ext * S_up)
    (hCwdiff_def : C_wdiff = C_ψ2 * (C_d1 * (c_w + 2) * lam_lo⁻¹ * C_ext * S_up))
    (hCloc_def : C_loc = (2 : ℝ) ^ m * (C_sob * C_mv * (C_hm * √M_near * C_wdiff)) +
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹) * (C_v * K_w))
    (hr_pos : 0 < r) (hr_lo : 3 / 4 ≤ r) (hr_hi : r ≤ 5 / 4) (hr_sub : |r - 1| ≤ lam_lo⁻¹ * dlam)
    (hrinv_lo : 1 / 2 ≤ r⁻¹) (hrinv_hi : r⁻¹ ≤ 2) (hrinv_sub : |r⁻¹ - 1| ≤ 2 * lam_lo⁻¹ * dlam)
    (hdlam0 : 0 ≤ dlam) (hδ0 : 0 ≤ δ)
    (hSδ_lo : S_up * δ ≤ P.lo / 2) (hSδ_4 : S_up * δ ≤ 1 / 4)
    (hKwδ_lo : K_w * δ ≤ P.lo / 2) (hKwδ_4 : K_w * δ ≤ 1 / 4)
    (hKwδ_mv : K_w * δ ≤ ε_mv) (hKwδ_v : K_w * δ ≤ ε_v) (hKwHm_mv : C_hm * √M_near * (K_w * δ) ≤ ε_mv)
    (hExt : ∀ (f : ℝ × ℝ → ℝ) (B : ℝ), 0 ≤ B → ContDiffOn ℝ (m + 3 : ℕ) f (univ ×ˢ cylE P.lo P.hi) →
      (∀ i ≤ m + 3, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE P.lo P.hi, ‖iteratedFDerivWithin ℝ i f (univ ×ˢ cylE P.lo P.hi) q‖ ≤ B) →
      ContDiff ℝ (m + 3 : ℕ) (StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 3) f) ∧
      ∀ i ≤ m + 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 3) f) q‖ ≤ C_ext * B)
    (hShift : ∀ {M b c s₀ B : ℝ} {f : ℝ × ℝ → ℝ}, 0 < M → 2 ≤ b → b < c → c + 2 < 2 * π * M → 0 ≤ B →
      ContDiff ℝ (m + 3 : ℕ) f → (∀ i ≤ m + 3, ∀ q : ℝ × ℝ, q.1 ∈ Icc (b - 1 - s₀) (c + 1 - s₀) → ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ContDiff ℝ (m + 3 : ℕ) (shiftedPerMod M b c s₀ f) ∧ PerX M (shiftedPerMod M b c s₀ f) ∧
      ∀ i ≤ m + 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (shiftedPerMod M b c s₀ f) q‖ ≤ C_ψ * B)
    (hShift2 : ∀ {M b c s₀ B : ℝ} {f : ℝ × ℝ → ℝ}, 0 < M → 2 ≤ b → b < c → c + 2 < 2 * π * M → 0 ≤ B →
      ContDiff ℝ (m + 2 : ℕ) f → (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, q.1 ∈ Icc (b - 1 - s₀) (c + 1 - s₀) → ‖iteratedFDeriv ℝ i f q‖ ≤ B) →
      ContDiff ℝ (m + 2 : ℕ) (shiftedPerMod M b c s₀ f) ∧ PerX M (shiftedPerMod M b c s₀ f) ∧
      ∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (shiftedPerMod M b c s₀ f) q‖ ≤ C_ψ2 * B)
    (hHmCm : ∀ {N : ℝ} {f : ℝ × ℝ → ℝ} {B : ℝ}, 0 < N → 0 ≤ B → PerX N f → CmLe P (m + 2) f B →
      HmLe N P (m + 2) f (C_hm * √N * B))
    (hMV : ∀ (N d : ℝ), 1 ≤ N → 4 * (P.hi + 1) ≤ d →
      ∀ (Z f g : ℝ × ℝ → ℝ) (δ₀ δ_fg η ζ : ℝ),
        0 ≤ δ₀ → δ₀ ≤ ε_mv → 0 ≤ δ_fg → δ_fg ≤ ε_mv → 0 ≤ η → η ≤ ε_mv → 0 ≤ ζ →
        ContDiff ℝ (m + 2 + 2 : ℕ) Z → (∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y)) →
        (∀ l ≤ m + 2 + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l Z q‖ ≤ δ₀) →
        ContDiff ℝ (2 : ℕ) f → (∀ x y : ℝ, f (x + 2 * π * N, y) = f (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ δ_fg) → HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2) f η →
        ContDiff ℝ (2 : ℕ) g → (∀ x y : ℝ, g (x + 2 * π * N, y) = g (x, y)) →
        (∀ l ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l g q‖ ≤ δ_fg) → HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2) g η →
        HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2) (fun q => f q - g q) ζ →
        HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2)
          (fun a => vel1Cut ϱ d P.hi P.p (fun q => Z q + f q) a - vel1Cut ϱ d P.hi P.p (fun q => Z q + g q) a) (C_mv * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2)
          (fun a => vel2Cut ϱ d P.hi P.p (fun q => Z q + f q) a - vel2Cut ϱ d P.hi P.p (fun q => Z q + g q) a) (C_mv * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2)
          (fun a => (vel1Cut ϱ d P.hi P.p (fun q => Z q + f q) a - vel1Cut ϱ d P.hi P.p Z a - vel1LinCut ϱ d P.hi P.p Z f a) -
            (vel1Cut ϱ d P.hi P.p (fun q => Z q + g q) a - vel1Cut ϱ d P.hi P.p Z a - vel1LinCut ϱ d P.hi P.p Z g a)) (C_mv * η * ζ) ∧
        HmCylJ (2 * π * N) P.lo P.hi (m + 2) (m + 2)
          (fun a => (vel2Cut ϱ d P.hi P.p (fun q => Z q + f q) a - vel2Cut ϱ d P.hi P.p Z a - vel2LinCut ϱ d P.hi P.p Z f a) -
            (vel2Cut ϱ d P.hi P.p (fun q => Z q + g q) a - vel2Cut ϱ d P.hi P.p Z a - vel2LinCut ϱ d P.hi P.p Z g a)) (C_mv * η * ζ))
    (hSob : ∀ P_per : ℝ, 2 * π * 1 ≤ P_per → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ x y : ℝ, f (x + P_per, y) = f (x, y)) → ContinuousOn f (univ ×ˢ cylE P.lo P.hi) →
      Integrable f (cylμ P_per P.lo P.hi) →
      ∀ g : ℕ → ℕ → ℝ × ℝ → ℝ,
        (∀ a ≤ m + 2, ∀ b ≤ m + 2 - a, MemLp (g a b) 2 (cylμ P_per P.lo P.hi)) →
        (∀ a ≤ m + 2, ∀ b ≤ m + 2 - a, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P_per P.lo P.hi ψ →
          ∫ p, f p * TailDxT.dxyAux a b ψ p ∂(cylμ P_per P.lo P.hi) =
            (-1 : ℝ) ^ (a + b) * ∫ p, g a b p * ψ p ∂(cylμ P_per P.lo P.hi)) →
        (∑ a ∈ Finset.range (m + 2 + 1), ∑ b ∈ Finset.range (m + 2 - a + 1), ∫ q, (g a b q) ^ 2 ∂(cylμ P_per P.lo P.hi) ≤ A ^ 2) →
        ContDiffOn ℝ ((m + 2 - 2 : ℕ) : ℕ∞) f (univ ×ˢ cylE P.lo P.hi) ∧
        (∀ k ≤ m + 2 - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE P.lo P.hi,
          ‖iteratedFDerivWithin ℝ k f (univ ×ˢ cylE P.lo P.hi) q‖ ≤ C_sob * A) ∧
        ∀ i j : ℕ, i + j ≤ m + 2 - 2 →
          ∀ᵐ q ∂(cylμ P_per P.lo P.hi),
            g i j q = iteratedFDerivWithin ℝ (i + j) f (univ ×ˢ cylE P.lo P.hi) q
              (fun k : Fin (i + j) => if (k : ℕ) < i then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))))
    (hVel : ∀ d : ℝ, 4 * (P.hi + 1) ≤ d → ∀ (Z : ℝ × ℝ → ℝ) (δ₀ : ℝ), 0 ≤ δ₀ → δ₀ ≤ ε_v →
      ContDiff ℝ (m + 1 + 2 : ℕ) Z → (∀ i ≤ m + 1 + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ₀) →
      (ContDiff ℝ (m + 1 + 1 : ℕ) (vel1Cut ϱ d P.hi P.p Z) ∧ ∀ i ≤ m + 1 + 1, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (vel1Cut ϱ d P.hi P.p Z) a‖ ≤ C_v * δ₀) ∧
      (ContDiff ℝ (m + 1 + 1 : ℕ) (vel2Cut ϱ d P.hi P.p Z) ∧ ∀ i ≤ m + 1 + 1, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (vel2Cut ϱ d P.hi P.p Z) a‖ ≤ C_v * δ₀))
    (hDil1 : ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ (m + 2 + 1 : ℕ) f → (∀ l ≤ m + 2 + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ B) →
      ∀ l ≤ m + 2, ∀ q : ℝ × ℝ, |q.1| ≤ R → ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤ C_d1 * (R + 1) * |c - 1| * B)
    (hDil2 : ∀ {R c B : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ R → 1 / 2 ≤ c → c ≤ 2 → 0 ≤ B →
      ContDiff ℝ (m + 1 : ℕ) f → (∀ l ≤ m + 1, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l f q‖ ≤ B) →
      ∀ l ≤ m, ∀ q : ℝ × ℝ, |q.1| ≤ R → ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => f (c * p.1, p.2) - f p) q‖ ≤ C_d2 * (R + 1) * |c - 1| * B)
    {Y : ℝ × ℝ → ℝ} (hY_per : PerX (1 / lam₂) Y) (hY_cm : CmLe P (m + 3) Y (S_up * δ))
    {i : ℕ} (hi : i ≤ m) {a : ℝ × ℝ} (ha : a ∈ (univ : Set ℝ) ×ˢ P.E) :
    let G : ℝ × ℝ → ℝ × ℝ := fun p => graphVel ϱ (some d_fixed) P r Y p - graphVel ϱ (some d_fixed) P 1 Y p
    ‖iteratedFDerivWithin ℝ i (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * dlam * δ ∧
    ‖iteratedFDerivWithin ℝ i (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * dlam * δ := by
  intro G
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d_fixed := by linarith
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; linarith
  have hMnear_pos : 0 < M_near := lt_of_lt_of_le zero_lt_one hMnear_ge1
  have hKw_pos : 0 < K_w := by rw [hKw_def]; positivity
  have hCwdiff_pos : 0 < C_wdiff := by rw [hCwdiff_def, hcw_def, hc₀_def]; positivity
  have hN' : 0 < 1 / lam₂ := div_pos zero_lt_one hlam₂
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  let x₀ : ℝ := a.1 - c₀
  let Yt : ℝ × ℝ → ℝ := fun p => Y (p.1 + x₀, p.2)
  have hYt_per : PerX (1 / lam₂) Yt := fun p => by
    dsimp only [Yt]; rw [show p.1 + 2 * π * (1 / lam₂) + x₀ = (p.1 + x₀) + 2 * π * (1 / lam₂) by ring]
    exact hY_per (p.1 + x₀, p.2)
  have hYt_cm : CmLe P (m + 3) Yt (S_up * δ) := by
    have hfn : Yt = fun p => Y (p + (x₀, 0)) := funext fun p => by dsimp only [Yt]; congr 1; apply Prod.ext <;> simp
    have hcd : ContDiffOn ℝ (m + 3 : ℕ) Yt ((univ : Set ℝ) ×ˢ P.E) :=
      hY_cm.1.comp ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd) (fun p hp => ⟨trivial, hp.2⟩)
    refine ⟨hcd, fun l hl q hq => ?_⟩
    have hvadd : ((x₀, (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
      ext p; simp only [Set.mem_vadd_set, mem_prod, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨a1, a2, ha2, hp⟩
        have h2 : a2 = p.2 := by simpa using congrArg Prod.snd hp
        exact h2 ▸ ha2
      · intro hp2; exact ⟨p.1 - x₀, p.2, hp2, by ext <;> [simp [add_sub_cancel]; simp]⟩
    rw [hfn, iteratedFDerivWithin_comp_add_right, hvadd]
    exact hY_cm.2 l hl (q + (x₀, 0)) ⟨trivial, by simpa using hq.2⟩
  let Ye := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 3) Yt
  have hYe_res := hExt Yt (S_up * δ) (by positivity) (by unfold cylE; rw [← hE_eq]; exact hYt_cm.1)
    (by unfold cylE; rw [← hE_eq]; exact hYt_cm.2)
  have hYe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ye q = Yt q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 3) Yt (by rw [← hE_eq]; exact hq)
  let W₁ : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w 0 (fun p => Ye (r * p.1, p.2))
  let W₂ : ℝ × ℝ → ℝ := shiftedPerMod M_near b_w c_w 0 Ye
  have hYe_r_cd : ContDiff ℝ (m + 3 : ℕ) (fun p : ℝ × ℝ => Ye (r * p.1, p.2)) :=
    hYe_res.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hYe_r_bd : ∀ l ≤ m + 3, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ l (fun p : ℝ × ℝ => Ye (r * p.1, p.2)) q‖ ≤ (2 : ℝ) ^ (m + 3) * (C_ext * (S_up * δ)) := fun l hl q => by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (r • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hL : ‖L‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have hLv : L v = (r * v.1, v.2) := rfl
      rw [hLv, Prod.norm_def, Prod.norm_def]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
      exact max_le (by nlinarith [le_max_left |v.1| |v.2|, abs_nonneg v.1])
        (by linarith [le_max_right |v.1| |v.2|, abs_nonneg v.2])
    have hfn : (fun p : ℝ × ℝ => Ye (r * p.1, p.2)) = Ye ∘ L := rfl
    rw [hfn, L.iteratedFDeriv_comp_right (hYe_res.1.of_le (Nat.cast_le.2 hl)) q (i := l) le_rfl]
    calc ‖(iteratedFDeriv ℝ l Ye (L q)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖iteratedFDeriv ℝ l Ye (L q)‖ * ∏ _ : Fin l, ‖L‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (C_ext * (S_up * δ)) * (2 : ℝ) ^ l := mul_le_mul (hYe_res.2 l hl (L q))
          (by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_le_pow_left₀ (norm_nonneg _) hL l)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ (m + 3) * (C_ext * (S_up * δ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
  have hbw2 : 2 ≤ b_w := by rw [hbw_def]; norm_num
  have hbwcw : b_w < c_w := by rw [hbw_def, hcw_def, hc₀_def]; linarith
  have hW₁_props := hShift (s₀ := 0) (B := (2 : ℝ) ^ (m + 3) * (C_ext * (S_up * δ)))
    hMnear_pos hbw2 hbwcw hcw_lt (by positivity) hYe_r_cd (fun l hl q _ => hYe_r_bd l hl q)
  have hW₂_props := hShift (s₀ := 0) (B := (2 : ℝ) ^ (m + 3) * (C_ext * (S_up * δ)))
    hMnear_pos hbw2 hbwcw hcw_lt (by positivity) hYe_res.1
    (fun l hl q _ => (hYe_res.2 l hl q).trans (by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg hCext_pos.le (mul_nonneg hSup_pos.le hδ0)]))
  have hW₁_bd' : ∀ l ≤ m + 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l W₁ q‖ ≤ K_w * δ := fun l hl q =>
    (hW₁_props.2.2 l hl q).trans_eq (by rw [hKw_def]; ring)
  have hW₂_bd' : ∀ l ≤ m + 3, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ l W₂ q‖ ≤ K_w * δ := fun l hl q =>
    (hW₂_props.2.2 l hl q).trans_eq (by rw [hKw_def]; ring)
  have hWdiff_props := hShift2 (s₀ := 0) (B := (C_d1 * (c_w + 2) * lam_lo⁻¹ * C_ext * S_up) * dlam * δ)
    hMnear_pos hbw2 hbwcw hcw_lt (by rw [hcw_def, hc₀_def]; positivity)
    ((hYe_r_cd.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3))).sub
      (hYe_res.1.of_le (by exact_mod_cast (by omega : m + 2 ≤ m + 3))))
    (fun l hl q hq => by
      have hq_abs : |q.1| ≤ c_w + 1 := abs_le.2 ⟨by rw [hcw_def, hc₀_def] at hq ⊢; linarith [hq.1], by linarith [hq.2]⟩
      have hdil := hDil1 (R := c_w + 1) (c := r) (B := C_ext * (S_up * δ)) (f := Ye)
        (by rw [hcw_def, hc₀_def]; linarith) (by linarith) (by linarith) (by positivity) hYe_res.1 hYe_res.2 l hl q hq_abs
      calc ‖iteratedFDeriv ℝ l (fun p => Ye (r * p.1, p.2) - Ye p) q‖
          ≤ C_d1 * (c_w + 1 + 1) * |r - 1| * (C_ext * (S_up * δ)) := hdil
        _ ≤ C_d1 * (c_w + 2) * (lam_lo⁻¹ * dlam) * (C_ext * (S_up * δ)) := by
            have : c_w + 1 + 1 = c_w + 2 := by ring
            rw [this]
            have hcw2_nn : 0 ≤ c_w + 2 := by rw [hcw_def, hc₀_def]; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_sub (by positivity)) (by positivity)
        _ = (C_d1 * (c_w + 2) * lam_lo⁻¹ * C_ext * S_up) * dlam * δ := by ring)
  have hWdiff_eq : (fun p => W₁ p - W₂ p) = shiftedPerMod M_near b_w c_w 0 (fun p => Ye (r * p.1, p.2) - Ye p) :=
    funext fun p => (shiftedPerMod_sub M_near b_w c_w 0 _ _ p).symm
  have hW₁_cm : CmLe P (m + 3) W₁ (K_w * δ) :=
    ⟨hW₁_props.1.contDiffOn, fun l hl q hq => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU ((hW₁_props.1.of_le (by exact_mod_cast hl)).contDiffAt) hq]
      exact hW₁_bd' l hl q⟩
  have hW₂_cm : CmLe P (m + 3) W₂ (K_w * δ) :=
    ⟨hW₂_props.1.contDiffOn, fun l hl q hq => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU ((hW₂_props.1.of_le (by exact_mod_cast hl)).contDiffAt) hq]
      exact hW₂_bd' l hl q⟩
  have hWdiff_cm : CmLe P (m + 2) (fun p => W₁ p - W₂ p) (C_wdiff * dlam * δ) := by
    rw [hWdiff_eq]
    refine ⟨hWdiff_props.1.contDiffOn, fun l hl q hq => ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU ((hWdiff_props.1.of_le (by exact_mod_cast hl)).contDiffAt) hq]
    exact (hWdiff_props.2.2 l hl q).trans_eq (by rw [hCwdiff_def]; ring)
  have hW₁_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 2) (m + 2) W₁ (C_hm * √M_near * (K_w * δ)) :=
    (hmLe_iff_hmCylJ M_near hP (m + 2) W₁ _).1 (hHmCm hMnear_pos (by positivity) hW₁_props.2.1 (cmLe_mono_order (by omega) hW₁_cm))
  have hW₂_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 2) (m + 2) W₂ (C_hm * √M_near * (K_w * δ)) :=
    (hmLe_iff_hmCylJ M_near hP (m + 2) W₂ _).1 (hHmCm hMnear_pos (by positivity) hW₂_props.2.1 (cmLe_mono_order (by omega) hW₂_cm))
  have hWdiff_hm : HmCylJ (2 * π * M_near) P.lo P.hi (m + 2) (m + 2) (fun p => W₁ p - W₂ p)
      (C_hm * √M_near * (C_wdiff * dlam * δ)) :=
    (hmLe_iff_hmCylJ M_near hP (m + 2) _ _).1 (hHmCm hMnear_pos (by positivity)
      (fun p => show W₁ (p.1 + 2 * π * M_near, p.2) - W₂ (p.1 + 2 * π * M_near, p.2) = W₁ p - W₂ p from by
        dsimp only [W₁, W₂]; rw [hW₁_props.2.1 p, hW₂_props.2.1 p]) hWdiff_cm)
  have h0_bd : ∀ l ≤ m + 4, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) p‖ ≤ 0 := fun l _ p => by
    cases l with
    | zero => simp
    | succ l => rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : ℝ)) p, Pi.zero_apply, norm_zero]
  have hMV_res := hMV M_near d_fixed hMnear_ge1 hd_4 (fun _ => 0) W₁ W₂ 0 (K_w * δ) (C_hm * √M_near * (K_w * δ))
    (C_hm * √M_near * (C_wdiff * dlam * δ)) le_rfl hεmv_pos.le (by positivity) hKwδ_mv (by positivity) hKwHm_mv (by positivity)
    contDiff_const (fun _ _ => rfl) h0_bd
    (hW₁_props.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 3))) (fun x y => hW₁_props.2.1 (x, y))
    (fun l hl p => hW₁_bd' l (by omega) p) hW₁_hm
    (hW₂_props.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 3))) (fun x y => hW₂_props.2.1 (x, y))
    (fun l hl p => hW₂_bd' l (by omega) p) hW₂_hm hWdiff_hm
  have hV1_sm := hVel d_fixed hd_4 W₁ (K_w * δ) (by positivity) hKwδ_v hW₁_props.1 hW₁_bd'
  have hV2_sm := hVel d_fixed hd_4 W₂ (K_w * δ) (by positivity) hKwδ_v hW₂_props.1 hW₂_bd'
  have hV12_cm : ∀ (v1 v2 : ℝ × ℝ → ℝ),
      ContDiff ℝ (m + 2 : ℕ) v1 → ContDiff ℝ (m + 2 : ℕ) v2 →
      (∀ x y, v1 (x + 2 * π * M_near, y) = v1 (x, y)) →
      (∀ x y, v2 (x + 2 * π * M_near, y) = v2 (x, y)) →
      HmCylJ (2 * π * M_near) P.lo P.hi (m + 2) (m + 2) (fun p => v1 p - v2 p)
        (C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ))) →
      CmLe P m (fun p => v1 p - v2 p) (C_sob * (C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ)))) := by
    intro v1 v2 hv1 hv2 hp1 hp2 hhm
    have hA_nn : 0 ≤ C_mv * (C_hm * √M_near * (C_wdiff * dlam * δ)) := by positivity
    have hP_ge : 2 * π * 1 ≤ 2 * π * M_near := mul_le_mul_of_nonneg_left hMnear_ge1 (by positivity)
    rw [HmCylJ_iff_exists_weakDeriv (by positivity) hP.lo_pos hP.lo_lt_hi (m + 2) (m + 2) hA_nn] at hhm
    obtain ⟨hint, g, hg_mem, hg_weak, hsum⟩ := hhm
    have hsob := hSob (2 * π * M_near) hP_ge (fun p => v1 p - v2 p) _ hA_nn
      (fun x y => by rw [hp1 x y, hp2 x y]) (hv1.sub hv2).continuous.continuousOn hint g
      (fun l hl j hj => hg_mem l hl j (le_min (by omega) hj))
      (fun l hl j hj => hg_weak l hl j (le_min (by omega) hj))
      (by
        refine le_trans ?_ hsum
        refine Finset.sum_le_sum fun l _ => ?_
        have hle_m : m + 2 - l ≤ min (m + 2) (m + 2 - l) := le_min (Nat.sub_le _ _) le_rfl
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hle_m))
          (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _))
    have hm_eq : m + 2 - 2 = m := by omega
    unfold cylE at hsob; rw [hm_eq, ← hE_eq] at hsob; exact ⟨hsob.1, hsob.2.1⟩
  have hW1_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hKwδ_lo (by linarith) hW₁_cm
  have hW2_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hKwδ_lo (by linarith) hW₂_cm
  have hW1_vcut : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      graphVel ϱ (some d_fixed) P 1 W₁ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p =
      (vel1Cut ϱ d_fixed P.hi P.p W₁ p, vel2Cut ϱ d_fixed P.hi P.p W₁ p) := fun p hp =>
    graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW₁_props.2.1 (cmLe_mono_order (by omega) hW₁_cm)
      hW1_ok (by positivity) hKwδ_4 (hW₁_props.1.of_le (Nat.cast_le.2 (by omega)))
      (fun l hl => hW₁_bd' l (by omega)) (fun _ _ => rfl) hp
  have hW2_vcut : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      graphVel ϱ (some d_fixed) P 1 W₂ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p =
      (vel1Cut ϱ d_fixed P.hi P.p W₂ p, vel2Cut ϱ d_fixed P.hi P.p W₂ p) := fun p hp =>
    graphVel_cut_sub_zero_eq_velCut ϱ hP hMnear_pos hd_4 hW₂_props.2.1 (cmLe_mono_order (by omega) hW₂_cm)
      hW2_ok (by positivity) hKwδ_4 (hW₂_props.1.of_le (Nat.cast_le.2 (by omega)))
      (fun l hl => hW₂_bd' l (by omega)) (fun _ _ => rfl) hp
  have hpW1 := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hW₁_props.2.1
  have hpW2 := velCut_perX_of_perX ϱ (P := P) (d := d_fixed) hW₂_props.2.1
  have hVdiff_cm1 := hV12_cm (vel1Cut ϱ d_fixed P.hi P.p W₁) (vel1Cut ϱ d_fixed P.hi P.p W₂)
    hV1_sm.1.1 hV2_sm.1.1 hpW1.1 hpW2.1 (by simpa only [zero_add] using hMV_res.1)
  have hVdiff_cm2 := hV12_cm (vel2Cut ϱ d_fixed P.hi P.p W₁) (vel2Cut ϱ d_fixed P.hi P.p W₂)
    hV1_sm.2.1 hV2_sm.2.1 hpW1.2 hpW2.2 (by simpa only [zero_add] using hMV_res.2.1)
  have hloc_eq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (c₀ - 1) (c₀ + 1) → p.2 ∈ P.E →
      G (p.1 + x₀, p.2) =
      ((vel1Cut ϱ d_fixed P.hi P.p W₁ (p.1 / r, p.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2)) +
       (vel1Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2) - vel1Cut ϱ d_fixed P.hi P.p W₂ p),
       (vel2Cut ϱ d_fixed P.hi P.p W₁ (p.1 / r, p.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2)) +
       (vel2Cut ϱ d_fixed P.hi P.p W₂ (p.1 / r, p.2) - vel2Cut ϱ d_fixed P.hi P.p W₂ p)) := by
    intro p hp1 hp2
    have hG_tr : G (p.1 + x₀, p.2) = graphVel ϱ (some d_fixed) P r Yt p - graphVel ϱ (some d_fixed) P 1 Yt p := by
      dsimp only [G, Yt]
      rw [graphVel_translateX ϱ (some d_fixed) P hr_pos.ne' Y x₀ p,
          graphVel_translateX ϱ (some d_fixed) P one_ne_zero Y x₀ p]
    have hYt_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hSδ_lo (by linarith) hYt_cm
    have hloc1 := graphVel_cut_local_eq ϱ hP hN' hMnear_pos hd_pos hr_pos
      hYt_per (cmLe_mono_order (by omega) hYt_cm) hYt_ok
      hW₁_props.2.1 (cmLe_mono_order (by omega) hW₁_cm) hW1_ok hp2 (fun x' hx' y' hy' => by
        have hpr_lo : (c₀ - 1) / (5 / 4) ≤ p.1 / r :=
          div_le_div₀ (by rw [hc₀_def] at hp1; linarith [hp1.1]) hp1.1.le hr_pos hr_hi
        have hpr_hi : p.1 / r ≤ (c₀ + 1) / (3 / 4) :=
          div_le_div₀ (by rw [hc₀_def]; linarith) hp1.2.le (by norm_num) hr_lo
        have hx'_in : x' + 0 ∈ Icc b_w c_w := by
          rw [add_zero]
          exact ⟨by rw [hbw_def]; rw [hc₀_def] at hpr_lo; linarith [(abs_le.1 hx').1],
                 by rw [hcw_def]; rw [hc₀_def] at hpr_hi ⊢; linarith [(abs_le.1 hx').2]⟩
        change shiftedPerMod M_near b_w c_w 0 (fun p => Ye (r * p.1, p.2)) (x', y') = _
        rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in]
        exact hYe_eq (r * x', y') hy')
    have hloc2 := graphVel_cut_local_eq ϱ hP hN' hMnear_pos hd_pos one_pos
      hYt_per (cmLe_mono_order (by omega) hYt_cm) hYt_ok
      hW₂_props.2.1 (cmLe_mono_order (by omega) hW₂_cm) hW2_ok hp2 (fun x' hx' y' hy' => by
        rw [div_one] at hx'; rw [one_mul]
        have hx'_in : x' + 0 ∈ Icc b_w c_w := by
          rw [add_zero]
          exact ⟨by rw [hbw_def]; rw [hc₀_def] at hp1; linarith [hp1.1, (abs_le.1 hx').1],
                 by rw [hcw_def]; rw [hc₀_def] at hp1 ⊢; linarith [hp1.2, (abs_le.1 hx').2]⟩
        change shiftedPerMod M_near b_w c_w 0 Ye (x', y') = _
        rw [shiftedPerMod_eq_of_mem hMnear_pos (by rw [hbw_def]; norm_num) hcw_lt _ hx'_in]
        exact hYe_eq (x', y') hy')
    rw [hG_tr, hloc1, hloc2, div_one]
    have h0_eq : graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (p.1 / r, p.2) =
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p := by
      rw [graphVel_zero_indep ϱ (some d_fixed) hP one_pos (p.1 / r) p.2,
          graphVel_zero_indep ϱ (some d_fixed) hP one_pos p.1 p.2]
    have hv1 := hW1_vcut (p.1 / r, p.2) hp2
    have hv2 := hW2_vcut p hp2
    have hsub_eq : graphVel ϱ (some d_fixed) P 1 W₁ (p.1 / r, p.2) - graphVel ϱ (some d_fixed) P 1 W₂ p =
        (graphVel ϱ (some d_fixed) P 1 W₁ (p.1 / r, p.2) - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (p.1 / r, p.2)) -
        (graphVel ϱ (some d_fixed) P 1 W₂ p - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) p) := by
      rw [h0_eq]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    rw [hsub_eq, hv1, hv2]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  exact ⟨pw_near_comp_bd hP m hc₀_pos hlam_lo hr_pos hrinv_lo hrinv_hi hrinv_sub
      hCsob_pos hCmv_pos hChm_pos hMnear_pos hCwdiff_pos hCd2_pos hCv_pos hKw_pos hdlam0 hδ0 hCloc_def hDil2
      hi ha rfl (fun p hp1 hp2 => congrArg Prod.fst (hloc_eq p hp1 hp2)) hVdiff_cm1 hV2_sm.1.1 hV2_sm.1.2,
    pw_near_comp_bd hP m hc₀_pos hlam_lo hr_pos hrinv_lo hrinv_hi hrinv_sub
      hCsob_pos hCmv_pos hChm_pos hMnear_pos hCwdiff_pos hCd2_pos hCv_pos hKw_pos hdlam0 hδ0 hCloc_def hDil2
      hi ha rfl (fun p hp1 hp2 => congrArg Prod.snd (hloc_eq p hp1 hp2)) hVdiff_cm2 hV2_sm.2.1 hV2_sm.2.2⟩

/-- Same-graph near-range (`d_fixed`) `CmLe2 P m` bound with EXPLICIT `|lam₁ - lam₂| * δ`! -/
private theorem graphVel_near_sameZ_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {d_fixed lam_lo lam_hi : ℝ}
    (hd_fix : 4 * (P.hi + 2) + 2 ≤ d_fixed)
    (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C_n ε_n : ℝ, 0 < C_n ∧ 0 < ε_n ∧
      ∀ {lam₁ lam₂ δ : ℝ} {Z : ℝ × ℝ → ℝ},
        lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        |lam₁ - lam₂| ≤ lam_lo / 4 → 0 ≤ δ → δ ≤ ε_n →
        PerX 1 Z → CmLe P (m + 3) Z δ →
        CmLe2 P m (fun q =>
          graphVel ϱ (some d_fixed) P lam₁ Z q - graphVel ϱ (some d_fixed) P lam₂ Z q)
          (C_n * |lam₁ - lam₂| * δ) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_4 : 4 * (P.hi + 1) ≤ d_fixed := by linarith
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  obtain ⟨c₀, hc₀_def⟩ : ∃ x : ℝ, x = 2 * d_fixed + 16 := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by rw [hc₀_def]; linarith
  obtain ⟨b_w, hbw_def⟩ : ∃ x : ℝ, x = 3 := ⟨_, rfl⟩
  obtain ⟨c_w, hcw_def⟩ : ∃ x : ℝ, x = 4 * c₀ + 2 * d_fixed + 16 := ⟨_, rfl⟩
  have hcw_pos : 0 < c_w := by rw [hcw_def, hc₀_def]; linarith
  obtain ⟨M_near, hMnear_def⟩ : ∃ x : ℝ, x = (⌈(c_w + 4) / (2 * π)⌉₊ : ℝ) + 4 := ⟨_, rfl⟩
  have hMnear_ge1 : 1 ≤ M_near := by rw [hMnear_def]; linarith [Nat.cast_nonneg (α := ℝ) ⌈(c_w + 4) / (2 * π)⌉₊]
  have hMnear_pos : 0 < M_near := lt_of_lt_of_le zero_lt_one hMnear_ge1
  have hcw_lt : c_w + 2 < 2 * π * M_near := by
    rw [hMnear_def]
    have hceil := Nat.le_ceil ((c_w + 4) / (2 * π))
    have hmul : c_w + 4 ≤ (⌈(c_w + 4) / (2 * π)⌉₊ : ℝ) * (2 * π) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hceil
    nlinarith [Real.pi_gt_three]
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 3)
  obtain ⟨C_ψ, hCψ_pos, hShift⟩ := shiftedPerMod_contDiff_and_bd (m + 3)
  obtain ⟨C_ψ2, hCψ2_pos, hShift2⟩ := shiftedPerMod_contDiff_and_bd (m + 2)
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP (m + 2)
  obtain ⟨C_mv, ε_mv, hCmv_pos, hεmv_pos, _, hMV⟩ :=
    MultiVel.velCut_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one
      (profile_p_smooth hP) hp_zero (m + 2) (by omega)
  obtain ⟨C_sob, hCsob_pos, hSob⟩ :=
    CylSobolev.contDiffOn_and_CmLe_of_Hm (P₀ := 2 * π * 1) (by positivity) hP.lo_pos hP.lo_lt_hi (m + 2) (by omega)
  obtain ⟨C_v, ε_v, hCv_pos, hεv_pos, hεv_le, hVel⟩ :=
    SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero (m + 1)
  obtain ⟨C_d1, hCd1_pos, hDil1⟩ := dilateX_sub_Cm_local (m + 2)
  obtain ⟨C_d2, hCd2_pos, hDil2⟩ := dilateX_sub_Cm_local m
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 3) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; positivity
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ m := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; positivity
  obtain ⟨K_w, hKw_def⟩ : ∃ x : ℝ, x = C_ψ * (2 : ℝ) ^ (m + 3) * C_ext * S_up := ⟨_, rfl⟩
  have hKw_pos : 0 < K_w := by rw [hKw_def]; positivity
  obtain ⟨ε_n, hεn_def⟩ : ∃ x : ℝ, x = min
      (min (min ε_mv ε_v / (K_w * (C_hm * √M_near + 1) + 1)) (ε_v / (C_ext * S_up + 1)))
      (min (min (P.lo / (2 * (K_w + S_up) + 1)) (1 / (4 * (K_w + S_up) + 1))) 1) := ⟨_, rfl⟩
  have hεn_pos : 0 < ε_n := by
    rw [hεn_def]
    exact lt_min (lt_min (div_pos (lt_min hεmv_pos hεv_pos) (by positivity)) (div_pos hεv_pos (by positivity)))
      (lt_min (lt_min (div_pos hP.lo_pos (by positivity)) (by positivity)) zero_lt_one)
  obtain ⟨C_wdiff, hCwdiff_def⟩ : ∃ x : ℝ, x = C_ψ2 * (C_d1 * (c_w + 2) * lam_lo⁻¹ * C_ext * S_up) := ⟨_, rfl⟩
  have hCwdiff_pos : 0 < C_wdiff := by rw [hCwdiff_def]; positivity
  obtain ⟨C_loc, hCloc_def⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ m * (C_sob * C_mv * (C_hm * √M_near * C_wdiff)) +
      C_d2 * (c₀ + 2) * (2 * lam_lo⁻¹) * (C_v * K_w) := ⟨_, rfl⟩
  have hCloc_pos : 0 < C_loc := by rw [hCloc_def]; positivity
  obtain ⟨C_n, hCn_def⟩ : ∃ x : ℝ, x = S_dn * C_loc := ⟨_, rfl⟩
  refine ⟨C_n, ε_n, by rw [hCn_def]; positivity, hεn_pos, ?_⟩
  intro lam₁ lam₂ δ Z hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hlam_lo4 hδ0 hδ_le hZ_per hZ_cm
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  set dlam : ℝ := |lam₁ - lam₂|
  have hdlam0 : 0 ≤ dlam := abs_nonneg _
  let r : ℝ := lam₁ / lam₂
  have hr_pos : 0 < r := div_pos hlam₁ hlam₂
  have hr_sub : |r - 1| ≤ lam_lo⁻¹ * dlam := by
    have heq : r - 1 = (lam₁ - lam₂) / lam₂ := by dsimp only [r]; field_simp [hlam₂.ne']
    rw [heq, abs_div, abs_of_pos hlam₂, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hlam_lo hlam₂_lo) hdlam0
  have h14 : lam_lo⁻¹ * dlam ≤ 1 / 4 := by
    have : lam_lo⁻¹ * (lam_lo / 4) = 1 / 4 := by field_simp [hlam_lo.ne']
    calc lam_lo⁻¹ * dlam ≤ lam_lo⁻¹ * (lam_lo / 4) := mul_le_mul_of_nonneg_left hlam_lo4 (inv_nonneg.2 hlam_lo.le)
      _ = 1 / 4 := this
  have hr_lo : 3 / 4 ≤ r := by linarith [(abs_le.1 (hr_sub.trans h14)).1]
  have hr_hi : r ≤ 5 / 4 := by linarith [(abs_le.1 (hr_sub.trans h14)).2]
  have hrinv_lo : 1 / 2 ≤ r⁻¹ := by simpa only [one_div] using inv_anti₀ hr_pos (show r ≤ 2 by linarith)
  have hrinv_hi : r⁻¹ ≤ 2 := by simpa only [one_div, inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (show 1 / 2 ≤ r by linarith)
  have hrinv_sub : |r⁻¹ - 1| ≤ 2 * lam_lo⁻¹ * dlam := by
    have heq : r⁻¹ - 1 = -(r - 1) / r := by field_simp [hr_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    calc |r - 1| ≤ lam_lo⁻¹ * dlam := hr_sub
      _ ≤ (3 / 2) * (lam_lo⁻¹ * dlam) := by linarith [mul_nonneg (inv_nonneg.2 hlam_lo.le) hdlam0]
      _ = (2 * lam_lo⁻¹ * dlam) * (3 / 4) := by ring
      _ ≤ (2 * lam_lo⁻¹ * dlam) * r := mul_le_mul_of_nonneg_left hr_lo (by positivity)
  let Y : ℝ × ℝ → ℝ := fun p => Z (lam₂ * p.1, p.2)
  have hN' : 0 < 1 / lam₂ := div_pos zero_lt_one hlam₂
  have hY_per : PerX (1 / lam₂) Y := fun p => by
    dsimp only [Y]; rw [show lam₂ * (p.1 + 2 * π * (1 / lam₂)) = lam₂ * p.1 + 2 * π * 1 by field_simp [hlam₂.ne']]
    exact hZ_per (lam₂ * p.1, p.2)
  have hS_lam₂ : (max 1 |lam₂|) ^ (m + 3) ≤ S_up := by
    rw [hSup_def, abs_of_pos hlam₂]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₂_hi) (m + 3)
  have hY_cm : CmLe P (m + 3) Y (S_up * δ) :=
    cmLe_mono_C (mul_le_mul_of_nonneg_right hS_lam₂ hδ0) (cmLe_scaleX hP (c := lam₂) hZ_cm)
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hKSδ_lo : (K_w + S_up) * δ ≤ P.lo / 2 := by
    have h1 : δ ≤ P.lo / (2 * (K_w + S_up) + 1) :=
      hδ_le.trans (by rw [hεn_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : δ * (2 * (K_w + S_up) + 1) ≤ P.lo := (le_div_iff₀ (by positivity)).1 h1
    have h3 : 2 * ((K_w + S_up) * δ) + δ = δ * (2 * (K_w + S_up) + 1) := by ring
    linarith
  have hKSδ_4 : (K_w + S_up) * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (K_w + S_up) + 1) :=
      hδ_le.trans (by rw [hεn_def]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 : δ * (4 * (K_w + S_up) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    have h3 : 4 * ((K_w + S_up) * δ) + δ = δ * (4 * (K_w + S_up) + 1) := by ring
    linarith
  have hSδ_lo : S_up * δ ≤ P.lo / 2 := by
    have h0 : 0 ≤ K_w * δ := mul_nonneg hKw_pos.le hδ0
    linarith
  have hSδ_4 : S_up * δ ≤ 1 / 4 := by
    have h0 : 0 ≤ K_w * δ := mul_nonneg hKw_pos.le hδ0
    linarith
  have hKwδ_lo : K_w * δ ≤ P.lo / 2 := by
    have h0 : 0 ≤ S_up * δ := mul_nonneg hSup_pos.le hδ0
    linarith
  have hKwδ_4 : K_w * δ ≤ 1 / 4 := by
    have h0 : 0 ≤ S_up * δ := mul_nonneg hSup_pos.le hδ0
    linarith
  have hCSδ_v : C_ext * (S_up * δ) ≤ ε_v := by
    have h1 : δ ≤ ε_v / (C_ext * S_up + 1) :=
      hδ_le.trans (by rw [hεn_def]; exact (min_le_left _ _).trans (min_le_right _ _))
    have h2 : δ * (C_ext * S_up + 1) ≤ ε_v := (le_div_iff₀ (by positivity)).1 h1
    have h3 : C_ext * (S_up * δ) + δ = δ * (C_ext * S_up + 1) := by ring
    linarith
  have hKw_all : δ * (K_w * (C_hm * √M_near + 1) + 1) ≤ min ε_mv ε_v := by
    have h1 : δ ≤ min ε_mv ε_v / (K_w * (C_hm * √M_near + 1) + 1) :=
      hδ_le.trans (by rw [hεn_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ (by positivity)).1 h1
  have hKwδ_mv : K_w * δ ≤ ε_mv := by
    have : 0 ≤ K_w * (C_hm * √M_near) * δ := by positivity
    linarith [min_le_left ε_mv ε_v]
  have hKwδ_v : K_w * δ ≤ ε_v := by
    have : 0 ≤ K_w * (C_hm * √M_near) * δ := by positivity
    linarith [min_le_right ε_mv ε_v]
  have hKwHm_mv : C_hm * √M_near * (K_w * δ) ≤ ε_mv := by
    linarith [min_le_left ε_mv ε_v, mul_nonneg hKw_pos.le hδ0]
  let G : ℝ × ℝ → ℝ × ℝ := fun p => graphVel ϱ (some d_fixed) P r Y p - graphVel ϱ (some d_fixed) P 1 Y p
  have hsmooth_one : ∀ {N_loc : ℝ} {Z_loc : ℝ × ℝ → ℝ}, 0 < N_loc → PerX N_loc Z_loc →
      CmLe P (m + 3) Z_loc (S_up * δ) →
      ContDiffOn ℝ (m + 2 : ℕ) (fun q => (graphVel ϱ (some d_fixed) P 1 Z_loc q -
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q).1) ((univ : Set ℝ) ×ˢ P.E) ∧
      ContDiffOn ℝ (m + 2 : ℕ) (fun q => (graphVel ϱ (some d_fixed) P 1 Z_loc q -
        graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q).2) ((univ : Set ℝ) ×ˢ P.E) := by
    intro N_loc Z_loc hNloc hZloc_per hZloc_cm
    let Ze := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 3) Z_loc
    have hZe_res := hExt Z_loc (S_up * δ) (by positivity) (by rw [← hE_eq]; exact hZloc_cm.1) (by rw [← hE_eq]; exact hZloc_cm.2)
    have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z_loc q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 3) Z_loc (by rw [← hE_eq]; exact hq.2)
    have hok := graphOK_of_cmLe_small' hP (by omega) (by positivity) hSδ_lo (by linarith) hZloc_cm
    have hv := hVel d_fixed hd_4 Ze (C_ext * (S_up * δ)) (by positivity) hCSδ_v hZe_res.1 hZe_res.2
    have hident : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        graphVel ϱ (some d_fixed) P 1 Z_loc q - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q =
        (vel1Cut ϱ d_fixed P.hi P.p Ze q, vel2Cut ϱ d_fixed P.hi P.p Ze q) := fun q hq =>
      graphVel_cut_sub_zero_eq_velCut ϱ hP hNloc hd_4 hZloc_per (cmLe_mono_order (by omega) hZloc_cm)
        hok (by positivity) (hCSδ_v.trans hεv_le) (hZe_res.1.of_le (Nat.cast_le.2 (by omega)))
        (fun i hi => hZe_res.2 i (by omega)) hZe_eq hq.2
    exact ⟨hv.1.1.contDiffOn.congr fun q hq => congrArg Prod.fst (hident q hq),
           hv.2.1.contDiffOn.congr fun q hq => congrArg Prod.snd (hident q hq)⟩
  have hG_cd : ContDiffOn ℝ (m : ℕ) (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) ∧
      ContDiffOn ℝ (m : ℕ) (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) := by
    have hZ1_sc : PerX (1 / lam₁) (fun p => Z (lam₁ * p.1, p.2)) := fun p => by
      dsimp only; rw [show lam₁ * (p.1 + 2 * π * (1 / lam₁)) = lam₁ * p.1 + 2 * π * 1 by field_simp [hlam₁.ne']]
      exact hZ_per (lam₁ * p.1, p.2)
    have hZ1_cm_sc : CmLe P (m + 3) (fun p => Z (lam₁ * p.1, p.2)) (S_up * δ) := by
      have hS1 : (max 1 |lam₁|) ^ (m + 3) ≤ S_up := by
        rw [hSup_def, abs_of_pos hlam₁]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₁_hi) (m + 3)
      exact cmLe_mono_C (mul_le_mul_of_nonneg_right hS1 hδ0) (cmLe_scaleX hP (c := lam₁) hZ_cm)
    have hs1 := hsmooth_one (div_pos zero_lt_one hlam₁) hZ1_sc hZ1_cm_sc
    have hs2 := hsmooth_one hN' hY_per hY_cm
    have hsc_map : ContDiffOn ℝ (m + 2 : ℕ) (fun q : ℝ × ℝ => (q.1 / r, q.2)) ((univ : Set ℝ) ×ˢ P.E) :=
      ((contDiff_fst.div_const r).prodMk contDiff_snd).contDiffOn
    have hG_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        G q = (graphVel ϱ (some d_fixed) P 1 (fun p => Z (lam₁ * p.1, p.2)) (q.1 / r, q.2) -
               graphVel ϱ (some d_fixed) P 1 (fun _ => 0) (q.1 / r, q.2)) -
              (graphVel ϱ (some d_fixed) P 1 Y q - graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q) := fun q _ => by
      have h1a := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' Y q
      have h1b := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' (fun _ => 0) q
      have hYr : (fun p : ℝ × ℝ => Y (r * p.1, p.2)) = fun p => Z (lam₁ * p.1, p.2) := by
        ext p; dsimp only [Y, r]; congr 1; ext <;> [field_simp [hlam₂.ne']; rfl]
      rw [hYr] at h1a
      have h0 : graphVel ϱ (some d_fixed) P r (fun _ => 0) q = graphVel ϱ (some d_fixed) P 1 (fun _ => 0) q := by
        rw [graphVel_zero_indep ϱ (some d_fixed) hP hr_pos q.1 q.2,
            graphVel_zero_indep ϱ (some d_fixed) hP one_pos q.1 q.2]
      dsimp only [G]; rw [← h1a, ← h1b, h0]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
    exact ⟨((hs1.1.comp hsc_map (fun q hq => ⟨trivial, hq.2⟩)).sub hs2.1).of_le (by exact_mod_cast (by omega : m ≤ m + 2))
        |>.congr (fun q hq => congrArg Prod.fst (hG_eq q hq)),
      ((hs1.2.comp hsc_map (fun q hq => ⟨trivial, hq.2⟩)).sub hs2.2).of_le (by exact_mod_cast (by omega : m ≤ m + 2))
        |>.congr (fun q hq => congrArg Prod.snd (hG_eq q hq))⟩
  have hG_bd : ∀ i ≤ m, ∀ a ∈ (univ : Set ℝ) ×ˢ P.E,
      ‖iteratedFDerivWithin ℝ i (fun q => (G q).1) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * dlam * δ ∧
      ‖iteratedFDerivWithin ℝ i (fun q => (G q).2) ((univ : Set ℝ) ×ˢ P.E) a‖ ≤ C_loc * dlam * δ :=
    fun i hi a ha => pw_near_pointwise_bd ϱ hP m hm hd_4 hlam_lo hlam₂
      hc₀_def hbw_def hcw_def hMnear_ge1 hcw_lt hCext_pos hCψ_pos hCψ2_pos hChm_pos hCmv_pos hεmv_pos
      hCsob_pos hCv_pos hεv_pos hCd1_pos hCd2_pos hSup_pos hKw_def hCwdiff_def hCloc_def
      hr_pos hr_lo hr_hi hr_sub hrinv_lo hrinv_hi hrinv_sub hdlam0 hδ0
      hSδ_lo hSδ_4 hKwδ_lo hKwδ_4 hKwδ_mv hKwδ_v hKwHm_mv
      hExt hShift hShift2 hHmCm hMV hSob hVel hDil1 hDil2 hY_per hY_cm hi ha
  have hG_cm : CmLe2 P m G (C_loc * dlam * δ) :=
    ⟨⟨hG_cd.1, fun i hi a ha => (hG_bd i hi a ha).1⟩,
     ⟨hG_cd.2, fun i hi a ha => (hG_bd i hi a ha).2⟩⟩
  have hsc_back := cmLe2_scaleX hP (c := lam₂⁻¹) hG_cm
  have heq_back : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      G (lam₂⁻¹ * q.1, q.2) =
        graphVel ϱ (some d_fixed) P lam₁ Z q - graphVel ϱ (some d_fixed) P lam₂ Z q := fun q _ => by
    dsimp only [G]
    rw [show lam₂⁻¹ * q.1 = q.1 / lam₂ by ring]
    have h1 := graphVel_scaleX ϱ (some d_fixed) P hlam₁.ne' Z q
    have h1' := graphVel_scaleX ϱ (some d_fixed) P hr_pos.ne' Y (q.1 / lam₂, q.2)
    have hYr : (fun p : ℝ × ℝ => Y (r * p.1, p.2)) = fun p => Z (lam₁ * p.1, p.2) := by
      ext p; dsimp only [Y, r]; congr 1; ext <;> [field_simp [hlam₂.ne']; rfl]
    have harg : (q.1 / lam₂) / r = q.1 / lam₁ := by dsimp only [r]; field_simp [hlam₁.ne', hlam₂.ne']
    rw [h1', hYr, harg, ← h1]
    have h2 := graphVel_scaleX ϱ (some d_fixed) P hlam₂.ne' Z q
    dsimp only [Y]; rw [← h2]
  refine cmLe2_mono_C ?_ (cmLe2_congr hP heq_back hsc_back)
  have hinv_le : (max 1 |lam₂⁻¹|) ^ m ≤ S_dn := by
    rw [hSdn_def, abs_of_pos (inv_pos.2 hlam₂)]
    exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hlam₂_lo)) m
  calc (max 1 |lam₂⁻¹|) ^ m * (C_loc * dlam * δ)
      ≤ S_dn * (C_loc * dlam * δ) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = C_n * dlam * δ := by rw [hCn_def]; ring

/-! ### Section 4: Tail (`none - d₀`) + Combined `graphVel` & `graphF` `(lam, Bhat)`-Difference Bounds -/

/-- Same-graph full `graphVel` `λ`-difference bound in `CmLe2 P m`:
`O(|lam₁ - lam₂| ^ (1/3 : ℝ) * δ)` with explicit `δ`! -/
theorem graphVel_full_lam_diff_CmLe2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {lam_lo lam_hi : ℝ} (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {lam₁ lam₂ δ : ℝ} {Z : ℝ × ℝ → ℝ},
        lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        |lam₁ - lam₂| ≤ lam_lo / 4 → 0 ≤ δ → δ ≤ ε →
        PerX 1 Z → CmLe P (m + 3) Z δ →
        CmLe2 P m (fun q => graphVel ϱ none P lam₁ Z q - graphVel ϱ none P lam₂ Z q)
          (C * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) := by
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  obtain ⟨C_cf, ε_cf, d₀_cf, hεcf_pos, hCF⟩ := SQG.kernel_cut_vs_full ϱ P hP m hm (1 / lam_hi) (by positivity)
  obtain ⟨d_fixed, hdfix_def⟩ : ∃ x : ℝ, x = max d₀_cf (max (4 * (P.hi + 2) + 2) 12) := ⟨_, rfl⟩
  have hdfix_4 : 4 * (P.hi + 2) + 2 ≤ d_fixed := by
    rw [hdfix_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hdfix_cf : d₀_cf ≤ d_fixed := by rw [hdfix_def]; exact le_max_left _ _
  have hdfix_pos : 0 < d_fixed := by
    rw [hdfix_def]; exact lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C_mid, ε_mid, hCmid_pos, hεmid_pos, hMid⟩ :=
    graphVel_mid_sameZ_CmLe2 ϱ hP (by linarith : 4 * (P.hi + 2) ≤ d_fixed) hlam_lo hlam_hi m
  obtain ⟨C_n, ε_n, hCn_pos, hεn_pos, hNear⟩ :=
    graphVel_near_sameZ_CmLe2 ϱ hP m hm hdfix_4 hlam_lo hlam_hi
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; positivity
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ (m + 1) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = min (min (ε_cf / S_up) ε_mid) ε_n := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; exact lt_min (lt_min (div_pos hεcf_pos hSup_pos) hεmid_pos) hεn_pos
  obtain ⟨C_t, hCt_def⟩ : ∃ x : ℝ, x = 2 * S_dn * max C_cf 1 * S_up := ⟨_, rfl⟩
  have hCt_pos : 0 < C_t := by
    rw [hCt_def]
    have : (0 : ℝ) < max C_cf 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  let M_d : ℝ := (lam_lo / 4) ^ ((2 : ℝ) / 3)
  have hMd_nn : 0 ≤ M_d := by dsimp only [M_d]; positivity
  obtain ⟨C_tot, hCtot_def⟩ : ∃ x : ℝ, x = C_t + C_mid * (d_fixed ^ 2 * M_d + 1) + C_n * M_d := ⟨_, rfl⟩
  have hCtot_pos : 0 < C_tot := by rw [hCtot_def]; positivity
  refine ⟨C_tot, ε, hCtot_pos, hε_pos, ?_⟩
  intro lam₁ lam₂ δ Z hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hlam_lo4 hδ0 hδ_le hZ_per hZ_cm
  by_cases heq : lam₁ = lam₂
  · subst heq
    have h0 : (fun q => graphVel ϱ none P lam₁ Z q - graphVel ϱ none P lam₁ Z q) = fun _ => (0, 0) := by
      ext q <;> simp
    rw [h0]
    exact cmLe2_zero (by positivity)
  have hdlam_pos : 0 < |lam₁ - lam₂| := abs_pos.2 (sub_ne_zero.2 heq)
  set dlam : ℝ := |lam₁ - lam₂|
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  let d₀ : ℝ := max d_fixed (dlam ^ (-(1 : ℝ) / 3))
  have hd₀_fix : d_fixed ≤ d₀ := le_max_left _ _
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le hdfix_pos hd₀_fix
  have hd₀_cf : d₀_cf ≤ d₀ := hdfix_cf.trans hd₀_fix
  have hd₀_inv : 1 / d₀ ≤ dlam ^ ((1 : ℝ) / 3) := by
    have h1 : dlam ^ (-(1 : ℝ) / 3) ≤ d₀ := le_max_right _ _
    have h2 : dlam ^ (-(1 : ℝ) / 3) = (dlam ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hdlam_pos.le]
    rw [h2] at h1; rw [one_div]
    exact (inv_anti₀ (inv_pos.2 (Real.rpow_pos_of_pos hdlam_pos _)) h1).trans_eq (inv_inv _)
  have hd₀_sq : d₀ ^ 2 * dlam ≤ (d_fixed ^ 2 * M_d + 1) * dlam ^ ((1 : ℝ) / 3) := by
    have h23 : dlam ^ ((2 : ℝ) / 3) ≤ M_d := Real.rpow_le_rpow hdlam_pos.le hlam_lo4 (by norm_num)
    have hpow_add : dlam ^ ((2 : ℝ) / 3) * dlam ^ ((1 : ℝ) / 3) = dlam := by
      rw [← Real.rpow_add hdlam_pos]; norm_num
    rcases max_cases d_fixed (dlam ^ (-(1 : ℝ) / 3)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · change max d_fixed (dlam ^ (-(1 : ℝ) / 3)) ^ 2 * dlam ≤ _
      rw [hmax]
      have hle_df : d_fixed ^ 2 * dlam ^ ((2 : ℝ) / 3) ≤ d_fixed ^ 2 * M_d + 1 := by
        nlinarith [h23, sq_nonneg d_fixed]
      calc d_fixed ^ 2 * dlam
          = (d_fixed ^ 2 * dlam ^ ((2 : ℝ) / 3)) * dlam ^ ((1 : ℝ) / 3) := by
              conv_lhs => rw [← hpow_add]
              ring
        _ ≤ (d_fixed ^ 2 * M_d + 1) * dlam ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hle_df (Real.rpow_nonneg hdlam_pos.le _)
    · change max d_fixed (dlam ^ (-(1 : ℝ) / 3)) ^ 2 * dlam ≤ _
      rw [hmax]
      have hsq : (dlam ^ (-(1 : ℝ) / 3)) ^ 2 * dlam = dlam ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdlam_pos.le]
        conv_lhs => rhs; rw [← Real.rpow_one dlam]
        rw [← Real.rpow_add hdlam_pos]; congr 1; norm_num
      rw [hsq]
      have : 0 ≤ d_fixed ^ 2 * M_d * dlam ^ ((1 : ℝ) / 3) := by positivity
      linarith
  have hdlam_le_rpow : dlam ≤ M_d * dlam ^ ((1 : ℝ) / 3) := by
    have h23 : dlam ^ ((2 : ℝ) / 3) ≤ M_d := Real.rpow_le_rpow hdlam_pos.le hlam_lo4 (by norm_num)
    have hpow_add : dlam ^ ((2 : ℝ) / 3) * dlam ^ ((1 : ℝ) / 3) = dlam := by
      rw [← Real.rpow_add hdlam_pos]; norm_num
    calc dlam = dlam ^ ((2 : ℝ) / 3) * dlam ^ ((1 : ℝ) / 3) := hpow_add.symm
      _ ≤ M_d * dlam ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h23 (Real.rpow_nonneg hdlam_pos.le _)
  have htail_one : ∀ lam : ℝ, lam_lo ≤ lam → lam ≤ lam_hi →
      CmLe2 P m (fun q =>
        (graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q) -
        (graphVel ϱ (some d₀) P lam Z q - graphVel ϱ (some d₀) P lam (fun _ => 0) q))
        (S_dn * max C_cf 1 * S_up * δ / d₀) := by
    intro lam hl_lo hl_hi
    have hlam : 0 < lam := lt_of_lt_of_le hlam_lo hl_lo
    let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
    have hZt_per : PerX (1 / lam) Zt := fun p => by
      dsimp only [Zt]; rw [show lam * (p.1 + 2 * π * (1 / lam)) = lam * p.1 + 2 * π * 1 by field_simp [hlam.ne']]
      exact hZ_per (lam * p.1, p.2)
    have hZt_cm : CmLe P (m + 2) Zt (S_up * δ) := by
      have h1 := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : m + 2 ≤ m + 3) hZ_cm)
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam|) ^ (m + 2) ≤ S_up := by
        rw [hSup_def, abs_of_pos hlam]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hl_hi) (m + 2)
      exact mul_le_mul_of_nonneg_right hml hδ0
    have hSδ_cf : S_up * δ ≤ ε_cf := by
      have h1 : δ ≤ ε_cf / S_up := hδ_le.trans (by rw [hε_def]; exact (min_le_left _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ hSup_pos).1 h1; linarith
    have hbd1 := (hCF (1 / lam) d₀ (div_le_div_of_nonneg_left zero_le_one hlam hl_hi) hd₀_cf).2
      Zt (S_up * δ) hZt_per hSδ_cf hZt_cm |>.1
    have hbd_neg : CmLe2 P (m + 1) (fun q =>
        (graphVel ϱ none P 1 Zt q - graphVel ϱ none P 1 (fun _ => 0) q) -
        (graphVel ϱ (some d₀) P 1 Zt q - graphVel ϱ (some d₀) P 1 (fun _ => 0) q)) (C_cf * (S_up * δ) / d₀) :=
      ⟨cmLe_congr hP (fun q _ => by simp only [Prod.fst_sub]; ring) (cmLe_neg hP hbd1.1),
       cmLe_congr hP (fun q _ => by simp only [Prod.snd_sub]; ring) (cmLe_neg hP hbd1.2)⟩
    have hbd_sc := cmLe2_scaleX hP (c := lam⁻¹) hbd_neg
    have heq_sc : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ((graphVel ϱ none P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ none P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2)) -
         (graphVel ϱ (some d₀) P 1 Zt (lam⁻¹ * q.1, q.2) - graphVel ϱ (some d₀) P 1 (fun _ => 0) (lam⁻¹ * q.1, q.2))) =
        ((graphVel ϱ none P lam Z q - graphVel ϱ none P lam (fun _ => 0) q) -
         (graphVel ϱ (some d₀) P lam Z q - graphVel ϱ (some d₀) P lam (fun _ => 0) q)) := fun q _ => by
      rw [show lam⁻¹ * q.1 = q.1 / lam by ring]
      have h1 := graphVel_scaleX ϱ none P hlam.ne' Z q
      have h2 := graphVel_scaleX ϱ none P hlam.ne' (fun _ => 0) q
      have h3 := graphVel_scaleX ϱ (some d₀) P hlam.ne' Z q
      have h4 := graphVel_scaleX ϱ (some d₀) P hlam.ne' (fun _ => 0) q
      dsimp only [Zt]; rw [← h1, ← h2, ← h3, ← h4]
    refine cmLe2_mono_C ?_ (cmLe2_mono_order (by omega) (cmLe2_congr hP heq_sc hbd_sc))
    have hinv_le : (max 1 |lam⁻¹|) ^ (m + 1) ≤ S_dn := by
      rw [hSdn_def, abs_of_pos (inv_pos.2 hlam)]
      exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hl_lo)) (m + 1)
    have hnn : 0 ≤ C_cf * (S_up * δ) / d₀ := by
      have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
        ⟨trivial, by rw [profile_E_eq_union hP]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
      exact (norm_nonneg _).trans (hbd1.1.2 0 (Nat.zero_le _) _ hmem)
    have hCcf : C_cf * (S_up * δ) / d₀ ≤ max C_cf 1 * (S_up * δ) / d₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hd₀_pos.le
    calc (max 1 |lam⁻¹|) ^ (m + 1) * (C_cf * (S_up * δ) / d₀)
        ≤ S_dn * (max C_cf 1 * (S_up * δ) / d₀) := mul_le_mul hinv_le hCcf hnn hSdn_pos.le
      _ = S_dn * max C_cf 1 * S_up * δ / d₀ := by ring
  have hA_raw := cmLe2_sub hP (htail_one lam₁ hlam₁_lo hlam₁_hi) (htail_one lam₂ hlam₂_lo hlam₂_hi)
  have hA : CmLe2 P m (fun q =>
      (graphVel ϱ none P lam₁ Z q - graphVel ϱ (some d₀) P lam₁ Z q) -
      (graphVel ϱ none P lam₂ Z q - graphVel ϱ (some d₀) P lam₂ Z q))
      (C_t * dlam ^ ((1 : ℝ) / 3) * δ) := by
    refine cmLe2_mono_C ?_ (cmLe2_congr hP (fun q _ => by
      have h0n : graphVel ϱ none P lam₁ (fun _ => 0) q = graphVel ϱ none P lam₂ (fun _ => 0) q := by
        rw [graphVel_zero_indep ϱ none hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ none hP hlam₂ q.1 q.2]
      have h0d : graphVel ϱ (some d₀) P lam₁ (fun _ => 0) q = graphVel ϱ (some d₀) P lam₂ (fun _ => 0) q := by
        rw [graphVel_zero_indep ϱ (some d₀) hP hlam₁ q.1 q.2, graphVel_zero_indep ϱ (some d₀) hP hlam₂ q.1 q.2]
      rw [h0n, h0d]; ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring) hA_raw)
    have hsum_eq : S_dn * max C_cf 1 * S_up * δ / d₀ + S_dn * max C_cf 1 * S_up * δ / d₀ =
        C_t * (1 / d₀) * δ := by rw [hCt_def]; ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₀_inv hCt_pos.le) hδ0
  have hB_raw := hMid hd₀_fix hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hδ0
    (hδ_le.trans (by rw [hε_def]; exact (min_le_left _ _).trans (min_le_right _ _)))
    hZ_per (cmLe_mono_order (by omega) hZ_cm)
  have hB : CmLe2 P m (fun q =>
      (graphVel ϱ (some d₀) P lam₁ Z q - graphVel ϱ (some d_fixed) P lam₁ Z q) -
      (graphVel ϱ (some d₀) P lam₂ Z q - graphVel ϱ (some d_fixed) P lam₂ Z q))
      (C_mid * (d_fixed ^ 2 * M_d + 1) * dlam ^ ((1 : ℝ) / 3) * δ) := by
    refine cmLe2_mono_C ?_ hB_raw
    calc C_mid * d₀ ^ 2 * dlam * δ
        = C_mid * (d₀ ^ 2 * dlam) * δ := by ring
      _ ≤ C_mid * ((d_fixed ^ 2 * M_d + 1) * dlam ^ ((1 : ℝ) / 3)) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₀_sq hCmid_pos.le) hδ0
      _ = C_mid * (d_fixed ^ 2 * M_d + 1) * dlam ^ ((1 : ℝ) / 3) * δ := by ring
  have hC_raw := hNear hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hlam_lo4 hδ0
    (hδ_le.trans (by rw [hε_def]; exact min_le_right _ _)) hZ_per hZ_cm
  have hC : CmLe2 P m (fun q =>
      graphVel ϱ (some d_fixed) P lam₁ Z q - graphVel ϱ (some d_fixed) P lam₂ Z q)
      (C_n * M_d * dlam ^ ((1 : ℝ) / 3) * δ) := by
    refine cmLe2_mono_C ?_ hC_raw
    calc C_n * dlam * δ ≤ C_n * (M_d * dlam ^ ((1 : ℝ) / 3)) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdlam_le_rpow hCn_pos.le) hδ0
      _ = C_n * M_d * dlam ^ ((1 : ℝ) / 3) * δ := by ring
  have hcomb := cmLe2_add hP (cmLe2_add hP hA hB) hC
  refine cmLe2_mono_C ?_ (cmLe2_congr hP (fun q _ => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring) hcomb)
  rw [hCtot_def]; ring_nf; exact le_rfl

/-- **Main Residual Difference Bound for `PureWave.lean` (`sqg.tex` §11.4):**
For `lam₁, lam₂ ∈ [lam_lo, lam_hi]`, `|lam₁ - lam₂| ≤ lam_lo / 4`, `0 ≤ δ ≤ ε`, `PerX 1 Z`,
`CmLe P (m + 3) Z δ` (`7 ≤ m`):
`HmLe 1 P m (graphF ϱ none P lam₁ Bhat 0 Z - graphF ϱ none P lam₂ 0 0 Z) (C * (|lam₁ - lam₂| ^ (1/3) + |Bhat|) * δ)`. -/
theorem graphF_lam_Bhat_diff_hmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (m : ℕ) (hm : 7 ≤ m) {lam_lo lam_hi : ℝ} (hlam_lo : 0 < lam_lo) (hlam_hi : lam_lo ≤ lam_hi) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ {lam₁ lam₂ Bhat δ : ℝ} {Z : ℝ × ℝ → ℝ},
        lam_lo ≤ lam₁ → lam₁ ≤ lam_hi → lam_lo ≤ lam₂ → lam₂ ≤ lam_hi →
        |lam₁ - lam₂| ≤ lam_lo / 4 → 0 ≤ δ → δ ≤ ε →
        PerX 1 Z → CmLe P (m + 3) Z δ →
        HmLe 1 P m (fun q => graphF ϱ none P lam₁ Bhat (fun _ => 0) Z q -
          graphF ϱ none P lam₂ 0 (fun _ => 0) Z q)
          (C * (|lam₁ - lam₂| ^ ((1 : ℝ) / 3) + |Bhat|) * δ) := by
  have hlam_hi_pos : 0 < lam_hi := lt_of_lt_of_le hlam_lo hlam_hi
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_vel, ε_vel, hCvel_pos, hεvel_pos, hVelDiff⟩ :=
    graphVel_full_lam_diff_CmLe2 ϱ hP m hm hlam_lo hlam_hi
  obtain ⟨C_sv, ε_sv, _, hεsv_pos, hSV⟩ :=
    SQG.kernel_smoothV ϱ P hP m hm (1 / lam_hi) (by positivity)
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP m
  obtain ⟨C_mul, hCmul_pos, hCmMul⟩ := cmLe_mul hP m
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 1)
  -- `stripU P` `CmLe P m` bound:
  obtain ⟨M_U, hMU_pos, hMU⟩ : ∃ M > (0 : ℝ), CmLe P m (fun q : ℝ × ℝ => stripU P q.2) M := by
    have hφ_supp : ∀ y, y ∉ PassageAux.symE P.lo P.hi → P.φ y = 0 := fun y hy => by
      rcases le_total 0 y with h0 | h0
      · apply hP.φ_zero y h0
        intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
      · rw [← hP.φ_even y]
        apply hP.φ_zero (-y) (by linarith)
        intro hmem; exact hy ⟨by rw [abs_of_nonpos h0]; exact hmem.1.le, by rw [abs_of_nonpos h0]; exact hmem.2.le⟩
    have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => stripU P q.2) := by
      have h1 : ContDiff ℝ ∞ (stripU P) := by
        unfold stripU Profile.p
        exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp
      exact h1.comp contDiff_snd
    have hbd : ∀ i : ℕ, ∃ Mi ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q‖ ≤ Mi := fun i => by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-P.hi) P.hi) (((hU_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
      have hsh : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q =
          iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) (0, q.2) := by
        have hfn : (fun p : ℝ × ℝ => stripU P p.2) = fun p => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ))) :=
          funext fun _ => by simp
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i) (f := fun r : ℝ × ℝ => stripU P r.2) (q.1, (0 : ℝ)) (0, q.2)
        rw [← hfn] at h1; simpa only [Prod.mk_add_mk, zero_add, add_zero] using h1.symm
      rw [hsh]
      have hq' : q.2 ∈ Icc (-P.hi) P.hi := abs_le.1 hq.2
      have := hM0 q.2 hq'; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    choose Mi hMi_nn hMi using hbd
    refine ⟨∑ i ∈ Finset.range (m + 1), Mi i + 1,
      by linarith [Finset.sum_nonneg (s := Finset.range (m + 1)) fun i _ => hMi_nn i],
      cmLe_of_contDiff hP (hU_cd.of_le (by simp)) fun i hi q hq =>
        (hMi i q hq.2).trans ((Finset.single_le_sum (f := Mi) (s := Finset.range (m + 1))
          (fun j _ => hMi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = (max 1 lam_hi) ^ (m + 2) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; positivity
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = (max 1 (lam_lo⁻¹)) ^ (m + 1) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; positivity
  obtain ⟨ε, hε_def⟩ : ∃ x : ℝ, x = min (min ε_vel (ε_sv / S_up)) 1 := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; exact lt_min (lt_min hεvel_pos (div_pos hεsv_pos hSup_pos)) zero_lt_one
  have hCsv_pos : (0 : ℝ) < max C_sv 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let M_d : ℝ := (lam_lo / 4) ^ ((2 : ℝ) / 3)
  let M_V1 : ℝ := S_dn * max C_sv 1 * S_up + M_U
  let C_1 : ℝ := C_vel + C_mul * M_V1 * C_ext * M_d + lam_hi * C_mul * C_vel * C_ext
  let C_2 : ℝ := lam_hi * C_mul * (P.hi + 2) * C_ext
  let C_tot : ℝ := C_hm * (C_1 + C_2) + 1
  have hMV1_pos : 0 < M_V1 := by dsimp only [M_V1]; positivity
  have hC1_pos : 0 < C_1 := by dsimp only [C_1, M_d]; positivity
  have hC2_pos : 0 < C_2 := by dsimp only [C_2]; positivity
  refine ⟨C_tot, ε, by dsimp only [C_tot]; positivity, hε_pos, ?_⟩
  intro lam₁ lam₂ Bhat δ Z hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hlam_lo4 hδ0 hδ_le hZ_per hZ_cm
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam_lo hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam_lo hlam₂_lo
  have hδ1 : δ ≤ 1 := hδ_le.trans (by rw [hε_def]; exact min_le_right _ _)
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := uniqueDiffOn_univ_prod_E hP
  have hVdiff := hVelDiff hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hlam_lo4 hδ0
    (hδ_le.trans (by rw [hε_def]; exact (min_le_left _ _).trans (min_le_left _ _))) hZ_per hZ_cm
  have hV1_cm : CmLe P m (fun q => (graphVel ϱ none P lam₁ Z q).1) M_V1 := by
    let Zt : ℝ × ℝ → ℝ := fun p => Z (lam₁ * p.1, p.2)
    have hZt_per : PerX (1 / lam₁) Zt := fun p => by
      dsimp only [Zt]; rw [show lam₁ * (p.1 + 2 * π * (1 / lam₁)) = lam₁ * p.1 + 2 * π * 1 by field_simp [hlam₁.ne']]
      exact hZ_per (lam₁ * p.1, p.2)
    have hZt_cm : CmLe P (m + 2) Zt (S_up * δ) := by
      have h1 := cmLe_scaleX hP (c := lam₁) (cmLe_mono_order (by omega : m + 2 ≤ m + 3) hZ_cm)
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam₁|) ^ (m + 2) ≤ S_up := by
        rw [hSup_def, abs_of_pos hlam₁]; exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hlam₁_hi) (m + 2)
      exact mul_le_mul_of_nonneg_right hml hδ0
    have hSδ_sv : S_up * δ ≤ ε_sv := by
      have h1 : δ ≤ ε_sv / S_up := hδ_le.trans (by rw [hε_def]; exact (min_le_left _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ hSup_pos).1 h1; linarith
    have hsv := hSV (1 / lam₁) none (div_le_div_of_nonneg_left zero_le_one hlam₁ hlam₁_hi) trivial Zt (S_up * δ) hZt_per hSδ_sv hZt_cm
    have hsv_sc := cmLe_scaleX hP (c := lam₁⁻¹) hsv.1
    have heq_sc : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        (graphVel ϱ none P 1 Zt (lam₁⁻¹ * q.1, q.2) - graphVel ϱ none P 1 (fun _ => 0) (lam₁⁻¹ * q.1, q.2)).1 =
        (graphVel ϱ none P lam₁ Z q).1 - stripU P q.2 := fun q _ => by
      rw [show lam₁⁻¹ * q.1 = q.1 / lam₁ by ring]
      have h1 := graphVel_scaleX ϱ none P hlam₁.ne' Z q
      have h2 := graphVel_scaleX ϱ none P hlam₁.ne' (fun _ => 0) q
      dsimp only [Zt]; rw [← h1, ← h2]
      have hflat : (graphVel ϱ none P lam₁ (fun _ => 0) q).1 = stripU P q.2 := by
        change (limUnder atTop (fun d => Kd ϱ d (physScalar P lam₁ (fun _ => 0)) (q.1 / lam₁, q.2 + 0))).1 = stripU P q.2
        have hth : physScalar P lam₁ (fun _ => 0) = fun v => P.b v.2 := by
          ext v; exact graphScalar_flat P hP (lam₁ * v.1, v.2)
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]
      simp only [Prod.fst_sub, hflat]
    have hsub_cm : CmLe P m (fun q => (graphVel ϱ none P lam₁ Z q).1 - stripU P q.2) (S_dn * max C_sv 1 * S_up) := by
      refine cmLe_mono_C ?_ (cmLe_mono_order (by omega) (cmLe_congr hP heq_sc hsv_sc))
      have hinv_le : (max 1 |lam₁⁻¹|) ^ (m + 1) ≤ S_dn := by
        rw [hSdn_def, abs_of_pos (inv_pos.2 hlam₁)]
        exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (inv_anti₀ hlam_lo hlam₁_lo)) (m + 1)
      have hnn : 0 ≤ C_sv * (S_up * δ) := by
        have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
          ⟨trivial, by rw [hE_eq]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
        exact (norm_nonneg _).trans (hsv.1.2 0 (Nat.zero_le _) _ hmem)
      have hCsv : C_sv * (S_up * δ) ≤ max C_sv 1 * S_up := by
        have h1 : C_sv * (S_up * δ) ≤ max C_sv 1 * (S_up * δ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : max C_sv 1 * (S_up * δ) ≤ max C_sv 1 * S_up := by
          have : S_up * δ ≤ S_up := by nlinarith [hδ1, hSup_pos]
          exact mul_le_mul_of_nonneg_left this hCsv_pos.le
        exact h1.trans h2
      exact (mul_le_mul hinv_le hCsv hnn hSdn_pos.le).trans_eq (by ring)
    exact cmLe_congr hP (fun q _ => by ring) (cmLe_add hP hsub_cm hMU)
  have hZx_cm : CmLe P m (fun q : ℝ × ℝ => deriv (fun x => Z (x, q.2)) q.1) (C_ext * δ) := by
    let Ze := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 1) Z
    have hZ1 := cmLe_mono_order (by omega : m + 1 ≤ m + 3) hZ_cm
    have hZe_res := hExt Z δ hδ0 (by rw [← hE_eq]; exact hZ1.1) (by rw [← hE_eq]; exact hZ1.2)
    have hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze q = Z q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 1) Z (by rw [← hE_eq]; exact hq)
    let evL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
    have hev : ‖evL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [one_mul]; exact (L.le_opNorm ((1 : ℝ), (0 : ℝ))).trans (by simp [Prod.norm_def])
    have hcd : ContDiff ℝ (m : ℕ) (fun q : ℝ × ℝ => fderiv ℝ Ze q (1, 0)) :=
      evL.contDiff.comp (contDiff_succ_iff_fderiv.1 (hZe_res.1.of_le (by exact_mod_cast le_rfl))).2.2
    have hbd : ∀ i ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => fderiv ℝ Ze p (1, 0)) q‖ ≤ C_ext * δ := fun i hi q => by
      have hfd_cd : ContDiff ℝ (i : ℕ) (fderiv ℝ Ze) :=
        ((contDiff_succ_iff_fderiv.1 (hZe_res.1.of_le (by exact_mod_cast le_rfl))).2.2).of_le (Nat.cast_le.2 hi)
      have hcomp := evL.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) le_rfl (i := i)
      calc ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ Ze p (1, 0)) q‖
          = ‖evL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ Ze) q)‖ := by rw [← hcomp]; rfl
        _ ≤ ‖evL‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Ze) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Ze q‖ := by
            rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
        _ ≤ 1 * (C_ext * δ) := mul_le_mul_of_nonneg_left (hZe_res.2 (i + 1) (by omega) q) zero_le_one
        _ = C_ext * δ := one_mul _
    refine cmLe_congr hP (fun q hq => ?_) (cmLe_of_contDiff hP hcd fun i hi q _ => hbd i hi q)
    have h1 := (hZe_res.1.differentiable (by simp) q).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    rw [← (h1.comp_hasDerivAt q.1 h2).deriv]
    congr 1; ext t; exact hZe_eq (t, q.2) hq.2
  have hyZ_cm : CmLe P m (fun q : ℝ × ℝ => q.2 + Z q) (P.hi + 2) := by
    have hy_cm : CmLe P m (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
      refine ⟨contDiffOn_snd, fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiff_snd.contDiffAt) hq]
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hq.2.2.trans (le_max_left _ _)
      | succ i' =>
        cases i' with
        | zero =>
          rw [norm_iteratedFDeriv_one]
          have hfd : fderiv ℝ (fun p : ℝ × ℝ => p.2) q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
          rw [hfd]
          exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]).trans (le_max_right _ _)
        | succ i'' =>
          have h0 : iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) q = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
            have hf : fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
              funext fun _ => ContinuousLinearMap.fderiv _
            rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i''), Pi.zero_apply, map_zero]
          change ‖iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) q‖ ≤ _
          rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_right _ _)
    refine cmLe_mono_C (by have := max_le (show P.hi ≤ P.hi + 1 by linarith) (show (1 : ℝ) ≤ P.hi + 1 by linarith); linarith)
      (cmLe_add hP hy_cm (cmLe_mono_order (by omega) hZ_cm))
  have hdlam_le : |lam₁ - lam₂| ≤ M_d * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) := by
    by_cases h0 : lam₁ = lam₂
    · subst h0; simp
    have hp : 0 < |lam₁ - lam₂| := abs_pos.2 (sub_ne_zero.2 h0)
    have h23 : |lam₁ - lam₂| ^ ((2 : ℝ) / 3) ≤ M_d := Real.rpow_le_rpow hp.le hlam_lo4 (by norm_num)
    have hadd : |lam₁ - lam₂| ^ ((2 : ℝ) / 3) * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) = |lam₁ - lam₂| := by
      rw [← Real.rpow_add hp]; norm_num
    calc |lam₁ - lam₂| = |lam₁ - lam₂| ^ ((2 : ℝ) / 3) * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) := hadd.symm
      _ ≤ M_d * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right h23 (Real.rpow_nonneg hp.le _)
  have ht1 : CmLe P m (fun q => (graphVel ϱ none P lam₁ Z q).2 - (graphVel ϱ none P lam₂ Z q).2)
      (C_vel * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) := hVdiff.2
  have ht2 : CmLe P m (fun q => (lam₁ - lam₂) * ((graphVel ϱ none P lam₁ Z q).1 * deriv (fun x => Z (x, q.2)) q.1))
      (C_mul * M_V1 * C_ext * M_d * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) := by
    have hp := hCmMul _ _ M_V1 (C_ext * δ) hMV1_pos.le (by positivity) hV1_cm hZx_cm
    have hs := cmLe_const_mul hP (t := lam₁ - lam₂) hp
    refine cmLe_mono_C ?_ hs
    calc |lam₁ - lam₂| * (C_mul * M_V1 * (C_ext * δ))
        ≤ (M_d * |lam₁ - lam₂| ^ ((1 : ℝ) / 3)) * (C_mul * M_V1 * (C_ext * δ)) :=
          mul_le_mul_of_nonneg_right hdlam_le (by positivity)
      _ = C_mul * M_V1 * C_ext * M_d * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ := by ring
  have ht3 : CmLe P m (fun q => lam₂ * (((graphVel ϱ none P lam₁ Z q).1 - (graphVel ϱ none P lam₂ Z q).1) *
      deriv (fun x => Z (x, q.2)) q.1))
      (lam_hi * C_mul * C_vel * C_ext * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) := by
    have hp := hCmMul _ _ _ _ (by positivity) (by positivity) hVdiff.1 hZx_cm
    have hs := cmLe_const_mul hP (t := lam₂) hp
    refine cmLe_mono_C ?_ hs
    rw [abs_of_pos hlam₂]
    have hnn : 0 ≤ C_mul * (C_vel * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) * C_ext := by positivity
    calc lam₂ * (C_mul * (C_vel * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) * (C_ext * δ))
        = lam₂ * ((C_mul * (C_vel * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) * C_ext) * δ) := by ring
      _ ≤ lam_hi * ((C_mul * (C_vel * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ) * C_ext) * 1) :=
          mul_le_mul hlam₂_hi (mul_le_mul_of_nonneg_left hδ1 hnn) (by positivity) hlam_hi_pos.le
      _ = lam_hi * C_mul * C_vel * C_ext * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ := by ring
  have ht4 : CmLe P m (fun q => (lam₁ * Bhat) * ((q.2 + Z q) * deriv (fun x => Z (x, q.2)) q.1))
      (C_2 * |Bhat| * δ) := by
    have hp := hCmMul _ _ _ _ (by positivity) (by positivity) hyZ_cm hZx_cm
    have hs := cmLe_const_mul hP (t := lam₁ * Bhat) hp
    refine cmLe_mono_C ?_ hs
    rw [abs_mul, abs_of_pos hlam₁]
    dsimp only [C_2]
    have h1 : lam₁ * |Bhat| ≤ lam_hi * |Bhat| := mul_le_mul_of_nonneg_right hlam₁_hi (abs_nonneg _)
    calc lam₁ * |Bhat| * (C_mul * (P.hi + 2) * (C_ext * δ))
        ≤ lam_hi * |Bhat| * (C_mul * (P.hi + 2) * (C_ext * δ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = lam_hi * C_mul * (P.hi + 2) * C_ext * |Bhat| * δ := by ring
  have hsum_cm := cmLe_sub hP (cmLe_sub hP (cmLe_sub hP ht1 ht2) ht3) ht4
  have hF_cm : CmLe P m (fun q => graphF ϱ none P lam₁ Bhat (fun _ => 0) Z q -
      graphF ϱ none P lam₂ 0 (fun _ => 0) Z q) ((C_1 + C_2) * (|lam₁ - lam₂| ^ ((1 : ℝ) / 3) + |Bhat|) * δ) := by
    refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by
      dsimp only [graphF, graphRHS, graphC, graphA, graphVel]
      simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
      ring) hsum_cm)
    have h1 : 0 ≤ C_1 * |Bhat| * δ := by positivity
    have h2 : 0 ≤ C_2 * |lam₁ - lam₂| ^ ((1 : ℝ) / 3) * δ := by positivity
    dsimp only [C_1, C_2] at h1 h2 ⊢
    linarith
  have hF_per : PerX 1 (fun q => graphF ϱ none P lam₁ Bhat (fun _ => 0) Z q -
      graphF ϱ none P lam₂ 0 (fun _ => 0) Z q) := fun q => by
    have hper1 : ∀ (lam B : ℝ), 0 < lam → graphF ϱ none P lam B (fun _ => 0) Z (q.1 + 2 * π * 1, q.2) =
        graphF ϱ none P lam B (fun _ => 0) Z q := fun lam B hlam_pos => by
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      dsimp only [graphF, graphRHS, graphC, graphA]
      have hv := graphVel_translateX ϱ none P hlam_ne Z (2 * π * 1) q
      have hZtr : (fun p : ℝ × ℝ => Z (p.1 + 2 * π * 1, p.2)) = Z := funext fun p => hZ_per p
      rw [hZtr] at hv
      have hZx : deriv (fun x => Z (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => Z (x, q.2)) q.1 := by
        have hcomp : (fun x : ℝ => Z (x + 2 * π * 1, q.2)) = fun x => Z (x, q.2) := funext fun x => hZ_per (x, q.2)
        have hder := deriv_comp_add_const (f := fun x => Z (x, q.2)) (2 * π * 1) q.1
        rw [hcomp] at hder; exact hder.symm
      change (graphVel ϱ none P lam Z (q.1 + 2 * π * 1, q.2)).2 + 0 -
          lam * ((graphVel ϱ none P lam Z (q.1 + 2 * π * 1, q.2)).1 + B * (q.2 + Z (q.1 + 2 * π * 1, q.2)) + 0) *
            deriv (fun x => Z (x, q.2)) (q.1 + 2 * π * 1) =
        (graphVel ϱ none P lam Z q).2 + 0 -
          lam * ((graphVel ϱ none P lam Z q).1 + B * (q.2 + Z q) + 0) * deriv (fun x => Z (x, q.2)) q.1
      rw [← hv, hZ_per q, hZx]
    dsimp only; rw [hper1 lam₁ Bhat hlam₁, hper1 lam₂ 0 hlam₂]
  have hF_hm := hHmCm zero_lt_one (by positivity) hF_per hF_cm
  rw [Real.sqrt_one, mul_one] at hF_hm
  refine hmLe_mono_C' hP (by positivity) ?_ hF_hm
  dsimp only [C_tot]
  have hnn : 0 ≤ (|lam₁ - lam₂| ^ ((1 : ℝ) / 3) + |Bhat|) * δ := by positivity
  nlinarith

end SQG.NonlinClose
