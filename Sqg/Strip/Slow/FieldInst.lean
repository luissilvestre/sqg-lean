/-
Concrete instantiation of `(B5.1)` of `SlowB5` (`Ve`, `Φ`, and all 9 field properties
`Ve_smooth`, `Ve_cont`, `Ve_bd`, `earlyfield`, `Φ_smooth`, `Φ_cont`, `Φ_bd`, `latefield`,
`fields_tendsto`), plus reusable Section 12 helpers:
* `bumpHat_lip` and `perLineCoeff_sub_lam_norm_le` (explicit Lipschitz continuity in `λ`),
* `joint_lam_bounds`, `joint_nu_lower_late`, `joint_Bhat_bound` (quantitative `Joint` bounds),
* `frame_unif_tendsto` and `tOfS` (inverse time map `s ↦ t` on `[s₀, 0] → [t₀, T]` with
  continuity and uniform convergence along `StripInput.Tendsto`).

Check via `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false Sqg/Strip/Slow/FieldInst.lean`
(do NOT run `lake build` per #66).
-/
import Sqg.Strip.Slow.Defs
import Sqg.Strip.Slow.PotBridge

open MeasureTheory Filter Topology Real Set
open Complex (I)
open scoped ContDiff ENNReal Classical FourierTransform RealInnerProductSpace

noncomputable section

namespace SQG.Slow

/-! ### 1. Basic helpers: `bumpHat` Lipschitz, `FieldCmLe` from components, `GevreyField` -/

lemma sqr_eq_sqrSet (ρ : ℝ) : SQG.sqr ρ = sqrSet ρ := rfl

lemma bumpHat_lip (ϱ : GevreyBump) (a b : ℝ) :
    ‖bumpHat ϱ a - bumpHat ϱ b‖ ≤ 4 * π * |a - b| := by
  unfold bumpHat
  rw [Real.fourier_eq', Real.fourier_eq']
  have hint : ∀ w : ℝ, Integrable (fun x : ℝ => Complex.exp (↑(-2 * π * (x * w)) * I) • (ϱ.toFun x : ℂ)) volume := fun w => by
    have hcont : Continuous (fun x : ℝ => Complex.exp (↑(-2 * π * (x * w)) * I) • (ϱ.toFun x : ℂ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const)).smul
        (Complex.continuous_ofReal.comp ϱ.smooth.continuous)
    have hsupp : HasCompactSupport (fun x : ℝ => Complex.exp (↑(-2 * π * (x * w)) * I) • (ϱ.toFun x : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
      by_contra hnot
      have hgt : 1 < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨r, hr1, hr0⟩ := ϱ.support
      have h0 : ϱ.toFun x = 0 := hr0 x (by linarith)
      exact hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hinner : ∀ x w : ℝ, ⟪x, w⟫ = x * w := fun x w => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hinner]
  rw [← integral_sub (hint a) (hint b)]
  have hzero_out : ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 →
      Complex.exp (↑(-2 * π * (x * a)) * I) • (ϱ.toFun x : ℂ) -
        Complex.exp (↑(-2 * π * (x * b)) * I) • (ϱ.toFun x : ℂ) = 0 := by
    intro x hx
    have hgt : 1 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨r, hr1, hr0⟩ := ϱ.support
    simp [hr0 x (by linarith)]
  have hrestrict : (∫ x : ℝ, (Complex.exp (↑(-2 * π * (x * a)) * I) • (ϱ.toFun x : ℂ) -
      Complex.exp (↑(-2 * π * (x * b)) * I) • (ϱ.toFun x : ℂ))) =
      ∫ x in Set.Icc (-1 : ℝ) 1, (Complex.exp (↑(-2 * π * (x * a)) * I) • (ϱ.toFun x : ℂ) -
        Complex.exp (↑(-2 * π * (x * b)) * I) • (ϱ.toFun x : ℂ)) := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · dsimp only; rw [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hrestrict]
  have hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖Complex.exp (↑(-2 * π * (x * a)) * I) • (ϱ.toFun x : ℂ) -
        Complex.exp (↑(-2 * π * (x * b)) * I) • (ϱ.toFun x : ℂ)‖ ≤ 2 * π * |a - b| := by
    intro x hx
    rw [← sub_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ϱ.range x).1]
    have hexp : ‖Complex.exp (↑(-2 * π * (x * a)) * I) - Complex.exp (↑(-2 * π * (x * b)) * I)‖ ≤
        |-2 * π * (x * a) - (-2 * π * (x * b))| := by
      set u := -2 * π * (x * a)
      set v := -2 * π * (x * b)
      have hsub : Complex.exp (↑u * I) - Complex.exp (↑v * I) =
          Complex.exp (↑v * I) * (Complex.exp (↑(u - v) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      set θ := u - v
      have hsq : ‖Complex.exp (↑θ * I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
        rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
          mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
          Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul' (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          linarith [Real.cos_sq_add_sin_sq (θ / 2)]
        nlinarith
      have hnorm : ‖Complex.exp (↑θ * I) - 1‖ = |2 * Real.sin (θ / 2)| := by
        have h1 := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1
      rw [hnorm, abs_mul, abs_of_pos two_pos]
      have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
      rw [abs_div, habs2] at hsin
      linarith
    have hdiff : |-2 * π * (x * a) - (-2 * π * (x * b))| ≤ 2 * π * |a - b| := by
      have heq : -2 * π * (x * a) - (-2 * π * (x * b)) = -(2 * π) * x * (a - b) := by ring
      rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hx1 : |x| ≤ 1 := abs_le.2 hx
      calc 2 * π * |x| * |a - b| ≤ 2 * π * 1 * |a - b| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 (by positivity)) (abs_nonneg _)
        _ = 2 * π * |a - b| := by ring
    calc ‖Complex.exp (↑(-2 * π * (x * a)) * I) - Complex.exp (↑(-2 * π * (x * b)) * I)‖ * ϱ.toFun x
        ≤ (2 * π * |a - b|) * 1 := mul_le_mul (hexp.trans hdiff) (ϱ.range x).2 (ϱ.range x).1 (by positivity)
      _ = 2 * π * |a - b| := mul_one _
  have hfin : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := isCompact_Icc.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hfin hbd).trans ?_
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  linarith

lemma perLineCoeff_sub_lam_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    (ϱ : GevreyBump) {Rb lam₁ lam₂ : ℝ} {N : ℕ} (hRb : 0 < Rb) (hlam1 : 0 < lam₁)
    (hN : 0 < N) (u : WienerLine 0 F) (k : ℤ) :
    ‖perLineCoeff ϱ Rb lam₁ N u k - perLineCoeff ϱ Rb lam₂ N u k‖ ≤
      (Rb / (π * N) + lam₁ * Rb ^ 2 * |(k : ℝ)| / (π * (N : ℝ) ^ 2)) * |lam₁ - lam₂| * ‖u‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  unfold perLineCoeff
  set c₁ : ℂ := ((lam₁ * Rb / (2 * π * N) : ℝ) : ℂ)
  set c₂ : ℂ := ((lam₂ * Rb / (2 * π * N) : ℝ) : ℂ)
  set I₁ : F := ∫ ξ : ℝ, bumpHat ϱ (Rb * (lam₁ * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ
  set I₂ : F := ∫ ξ : ℝ, bumpHat ϱ (Rb * (lam₂ * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ
  have hsplit : c₁ • I₁ - c₂ • I₂ = c₁ • (I₁ - I₂) + (c₁ - c₂) • I₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
    simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2
  have hnorm_u : (∫ ξ : ℝ, ‖(u : ℝ → F) ξ‖) = ‖u‖ := by
    rw [wienerLine_norm_eq]; simp only [zero_mul, exp_zero, one_mul]
  have hI₂_bd : ‖I₂‖ ≤ 2 * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc _ ≤ ∫ ξ : ℝ, 2 * ‖(u : ℝ → F) ξ‖ :=
          integral_mono (perLineCoeff_integrable ϱ Rb lam₂ N u k).norm (hu_norm.const_mul 2) fun ξ => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)
      _ = 2 * ‖u‖ := by rw [integral_const_mul, hnorm_u]
  have hI₁₂_bd : ‖I₁ - I₂‖ ≤ (2 * Rb * |(k : ℝ)| / N * |lam₁ - lam₂|) * ‖u‖ := by
    dsimp only [I₁, I₂]
    rw [← integral_sub (perLineCoeff_integrable ϱ Rb lam₁ N u k) (perLineCoeff_integrable ϱ Rb lam₂ N u k)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ ξ : ℝ,
        ‖bumpHat ϱ (Rb * (lam₁ * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ -
          bumpHat ϱ (Rb * (lam₂ * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖ ≤
        (2 * Rb * |(k : ℝ)| / N * |lam₁ - lam₂|) * ‖(u : ℝ → F) ξ‖ := fun ξ => by
      rw [← sub_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (bumpHat_lip ϱ _ _).trans_eq ?_
      have heq : Rb * (lam₁ * (k : ℝ) / (2 * π * N) - ξ) - Rb * (lam₂ * (k : ℝ) / (2 * π * N) - ξ) =
          (Rb / (2 * π * N)) * (k : ℝ) * (lam₁ - lam₂) := by ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Rb / (2 * π * N))]
      field_simp [pi_pos.ne', hN_pos.ne']; ring
    calc _ ≤ ∫ ξ : ℝ, (2 * Rb * |(k : ℝ)| / N * |lam₁ - lam₂|) * ‖(u : ℝ → F) ξ‖ :=
          integral_mono ((perLineCoeff_integrable ϱ Rb lam₁ N u k).sub
            (perLineCoeff_integrable ϱ Rb lam₂ N u k)).norm (hu_norm.const_mul _) hpt
      _ = (2 * Rb * |(k : ℝ)| / N * |lam₁ - lam₂|) * ‖u‖ := by rw [integral_const_mul, hnorm_u]
  have hc₁_norm : ‖c₁‖ = lam₁ * Rb / (2 * π * N) := by
    dsimp only [c₁]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc₁₂ : ‖c₁ - c₂‖ = Rb / (2 * π * N) * |lam₁ - lam₂| := by
    dsimp only [c₁, c₂]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : lam₁ * Rb / (2 * π * N) - lam₂ * Rb / (2 * π * N) = Rb / (2 * π * N) * (lam₁ - lam₂) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hc₁_norm, hc₁₂]
  have h1 : (lam₁ * Rb / (2 * π * N)) * ‖I₁ - I₂‖ ≤ (lam₁ * Rb ^ 2 * |(k : ℝ)| / (π * (N : ℝ) ^ 2)) * |lam₁ - lam₂| * ‖u‖ := by
    calc (lam₁ * Rb / (2 * π * N)) * ‖I₁ - I₂‖ ≤ (lam₁ * Rb / (2 * π * N)) * ((2 * Rb * |(k : ℝ)| / N * |lam₁ - lam₂|) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hI₁₂_bd (by positivity)
      _ = (lam₁ * Rb ^ 2 * |(k : ℝ)| / (π * (N : ℝ) ^ 2)) * |lam₁ - lam₂| * ‖u‖ := by
          field_simp [pi_pos.ne', hN_pos.ne']
  have h2 : Rb / (2 * π * N) * |lam₁ - lam₂| * ‖I₂‖ ≤ (Rb / (π * N)) * |lam₁ - lam₂| * ‖u‖ := by
    calc Rb / (2 * π * N) * |lam₁ - lam₂| * ‖I₂‖
        ≤ Rb / (2 * π * N) * |lam₁ - lam₂| * (2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left hI₂_bd (by positivity)
      _ = (Rb / (π * N)) * |lam₁ - lam₂| * ‖u‖ := by ring
  linarith

lemma iteratedFDeriv_prod_norm_le {k : ℕ} {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf₁ : ContDiffAt ℝ k f₁ p) (hf₂ : ContDiffAt ℝ k f₂ p)
    {C : ℝ} (hC : 0 ≤ C)
    (h1 : ‖iteratedFDeriv ℝ k f₁ p‖ ≤ C)
    (h2 : ‖iteratedFDeriv ℝ k f₂ p‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun q => (f₁ q, f₂ q)) p‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v => ?_
  have hcd : ContDiffAt ℝ k (fun q => (f₁ q, f₂ q)) p := hf₁.prodMk hf₂
  have hL1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hcd le_rfl
  have hL2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hcd le_rfl
  have heq : iteratedFDeriv ℝ k (fun q => (f₁ q, f₂ q)) p v =
      (iteratedFDeriv ℝ k f₁ p v, iteratedFDeriv ℝ k f₂ p v) := by
    apply Prod.ext
    · have := congrFun (congrArg DFunLike.coe hL1) v
      change (iteratedFDeriv ℝ k (fun q => (f₁ q, f₂ q)) p v).1 = iteratedFDeriv ℝ k (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ fun q => (f₁ q, f₂ q)) p v
      simpa using this.symm
    · have := congrFun (congrArg DFunLike.coe hL2) v
      change (iteratedFDeriv ℝ k (fun q => (f₁ q, f₂ q)) p v).2 = iteratedFDeriv ℝ k (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ fun q => (f₁ q, f₂ q)) p v
      simpa using this.symm
  rw [heq, Prod.norm_def]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

lemma fieldCmLe_of_components {m : ℕ} {f₁ f₂ : ℝ × ℝ → ℝ} {C : ℝ}
    (hf₁ : ContDiff ℝ m f₁) (hf₂ : ContDiff ℝ m f₂)
    (h1 : ∀ i ≤ m, ∀ q, ‖iteratedFDeriv ℝ i f₁ q‖ ≤ C)
    (h2 : ∀ i ≤ m, ∀ q, ‖iteratedFDeriv ℝ i f₂ q‖ ≤ C) :
    FieldCmLe m (fun q => (f₁ q, f₂ q)) C :=
  ⟨hf₁.prodMk hf₂, fun i hi q =>
    iteratedFDeriv_prod_norm_le (hf₁.contDiffAt.of_le (by exact_mod_cast hi))
      (hf₂.contDiffAt.of_le (by exact_mod_cast hi)) ((norm_nonneg _).trans (h1 i hi q))
      (h1 i hi q) (h2 i hi q)⟩

lemma iteratedFDerivWithin_prod_norm_le {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ s)
    (hf₁ : ContDiffOn ℝ k f₁ s) (hf₂ : ContDiffOn ℝ k f₂ s)
    {C : ℝ} (hC : 0 ≤ C)
    (h1 : ‖iteratedFDerivWithin ℝ k f₁ s p‖ ≤ C)
    (h2 : ‖iteratedFDerivWithin ℝ k f₂ s p‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ k (fun q => (f₁ q, f₂ q)) s p‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v => ?_
  have hcd : ContDiffWithinAt ℝ k (fun q => (f₁ q, f₂ q)) s p := (hf₁.prodMk hf₂) p hp
  have hL1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDerivWithin_comp_left hcd hs hp le_rfl
  have hL2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDerivWithin_comp_left hcd hs hp le_rfl
  have heq : iteratedFDerivWithin ℝ k (fun q => (f₁ q, f₂ q)) s p v =
      (iteratedFDerivWithin ℝ k f₁ s p v, iteratedFDerivWithin ℝ k f₂ s p v) := by
    apply Prod.ext
    · have := congrFun (congrArg DFunLike.coe hL1) v
      change (iteratedFDerivWithin ℝ k (fun q => (f₁ q, f₂ q)) s p v).1 =
        iteratedFDerivWithin ℝ k (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ fun q => (f₁ q, f₂ q)) s p v
      simpa using this.symm
    · have := congrFun (congrArg DFunLike.coe hL2) v
      change (iteratedFDerivWithin ℝ k (fun q => (f₁ q, f₂ q)) s p v).2 =
        iteratedFDerivWithin ℝ k (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ fun q => (f₁ q, f₂ q)) s p v
      simpa using this.symm
  rw [heq, Prod.norm_def]
  exact max_le
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
    ((ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))

lemma continuousOn_iteratedFDeriv_of_unif_cont {a b : ℝ} {i : ℕ}
    {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hcd : ∀ t ∈ Icc a b, ContDiff ℝ i (V t))
    (hunif : ∀ t₀ ∈ Icc a b, ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc a b, |t - t₀| < δ →
      ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (V t) p - iteratedFDeriv ℝ i (V t₀) p‖ ≤ ε) :
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (V x.1) x.2) (Icc a b ×ˢ univ) := by
  intro ⟨t₀, p₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hU⟩ := hunif t₀ ht₀ (ε / 3) (by positivity)
  have hcont_p : Continuous (fun p : ℝ × ℝ => iteratedFDeriv ℝ i (V t₀) p) :=
    (hcd t₀ ht₀).continuous_iteratedFDeriv le_rfl
  obtain ⟨δ₂, hδ₂, hP⟩ := Metric.continuousAt_iff.1 hcont_p.continuousAt (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, p⟩ ⟨ht, _⟩ hd => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  have h1 := hU t ht (by simpa [Real.dist_eq] using hd.1.trans_le (min_le_left _ _)) p
  have h2 := hP (hd.2.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h2 ⊢
  calc ‖iteratedFDeriv ℝ i (V t) p - iteratedFDeriv ℝ i (V t₀) p₀‖
      = ‖(iteratedFDeriv ℝ i (V t) p - iteratedFDeriv ℝ i (V t₀) p) +
          (iteratedFDeriv ℝ i (V t₀) p - iteratedFDeriv ℝ i (V t₀) p₀)‖ := by abel_nf
    _ ≤ ‖iteratedFDeriv ℝ i (V t) p - iteratedFDeriv ℝ i (V t₀) p‖ +
          ‖iteratedFDeriv ℝ i (V t₀) p - iteratedFDeriv ℝ i (V t₀) p₀‖ := norm_add_le _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

/-- Extract componentwise smoothness, oddness, Gevrey bounds, and `C^0` bound from `GevreyField`. -/
lemma gevreyField_comp_props {T ρ size CV d : ℝ} (hρ : 0 < ρ) {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : GevreyField T ρ size CV d V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ContDiffOn ℝ ∞ (fun p => (V t p).1) (sqrSet ρ) ∧
      ContDiffOn ℝ ∞ (fun p => (V t p).2) (sqrSet ρ)) ∧
    ((∀ p ∈ sqrSet ρ, (V t (-p)).1 = -(V t p).1) ∧
      (∀ p ∈ sqrSet ρ, (V t (-p)).2 = -(V t p).2)) ∧
    ((∀ n : ℕ, ∀ p ∈ sqrSet ρ,
        ‖iteratedFDerivWithin ℝ n (fun q => (V t q).1) (sqrSet ρ) p‖ ≤
          size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) ∧
      (∀ n : ℕ, ∀ p ∈ sqrSet ρ,
        ‖iteratedFDerivWithin ℝ n (fun q => (V t q).2) (sqrSet ρ) p‖ ≤
          size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n)) ∧
    ((∀ p ∈ sqrSet ρ, |(V t p).1| ≤ size * CV) ∧
      (∀ p ∈ sqrSet ρ, |(V t p).2| ≤ size * CV)) := by
  have hs := uniqueDiffOn_sqrSet hρ
  have hcd := hV.smooth t ht
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]; exact (le_max_left _ _).trans_eq (Prod.norm_def p).symm
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]; exact (le_max_right _ _).trans_eq (Prod.norm_def p).symm
  have hbd1 : ∀ n : ℕ, ∀ p ∈ sqrSet ρ,
      ‖iteratedFDerivWithin ℝ n (fun q => (V t q).1) (sqrSet ρ) p‖ ≤
        size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := fun n p hp => by
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDerivWithin_comp_left
      ((hcd p hp).of_le (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) hs hp (i := n) le_rfl
    change ‖iteratedFDerivWithin ℝ n (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ V t) (sqr ρ) p‖ ≤ _
    rw [hcomp]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    calc ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * ‖iteratedFDerivWithin ℝ n (V t) (sqr ρ) p‖
        ≤ 1 * (size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) :=
          mul_le_mul hfst_norm (hV.bound t ht n p hp) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hbd2 : ∀ n : ℕ, ∀ p ∈ sqrSet ρ,
      ‖iteratedFDerivWithin ℝ n (fun q => (V t q).2) (sqrSet ρ) p‖ ≤
        size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := fun n p hp => by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDerivWithin_comp_left
      ((hcd p hp).of_le (by simp : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))) hs hp (i := n) le_rfl
    change ‖iteratedFDerivWithin ℝ n (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ V t) (sqr ρ) p‖ ≤ _
    rw [hcomp]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    calc ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * ‖iteratedFDerivWithin ℝ n (V t) (sqrSet ρ) p‖
        ≤ 1 * (size * CV ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n) :=
          mul_le_mul hsnd_norm (hV.bound t ht n p hp) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hcd,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hcd⟩,
    ⟨fun p hp => by have := hV.odd t ht p hp; exact congrArg Prod.fst this,
      fun p hp => by have := hV.odd t ht p hp; exact congrArg Prod.snd this⟩,
    ⟨hbd1, hbd2⟩,
    ⟨fun p hp => by
        have := hbd1 0 p hp
        simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using this,
      fun p hp => by
        have := hbd2 0 p hp
        simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using this⟩⟩

lemma cutField2D_fourier_box_integral_le (ϱ : GevreyBump) {Rb Λ₀ M : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hM : 0 ≤ M)
    {f : ℝ × ℝ → ℝ} (hf_sup : ∀ p ∈ sqrSet (2 * Rb), |f p| ≤ M) :
    (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
      64 * (Λ₀ * Rb) ^ 2 * M := by
  have hbox_comp : IsCompact (freqBox2D Λ₀) := by
    have himg : freqBox2D Λ₀ = e2ProdCLE.symm '' (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) := by
      ext w; constructor
      · intro hw; exact ⟨e2ProdCLE w, ⟨abs_le.1 hw.1, abs_le.1 hw.2⟩, e2ProdCLE.symm_apply_apply w⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨abs_le.2 h1, abs_le.2 h2⟩
    rw [himg]; exact (isCompact_Icc.prod isCompact_Icc).image e2ProdCLE.symm.continuous
  have hbox_vol : volume.real (freqBox2D Λ₀) = 4 * Λ₀ ^ 2 := by
    rw [freqBox2D_eq_preimage]
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖)
      ≤ ‖∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖‖ := le_abs_self _
    _ ≤ (16 * Rb ^ 2 * M) * volume.real (freqBox2D Λ₀) :=
        norm_setIntegral_le_of_norm_le_const hbox_comp.measure_lt_top fun w _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact norm_fourier_cutField2D_le_sup ϱ hRb hM hf_sup w
    _ = 64 * (Λ₀ * Rb) ^ 2 * M := by rw [hbox_vol]; ring

/-! ### 2. Quantitative `Joint` bounds and `tOfS` inverse time map -/

lemma level_H_ge_one {L1 : ℝ} {j : ℕ} : 1 ≤ (level L1 j).H := by
  change 1 ≤ ∏ i ∈ Finset.Icc 2 j, Params.Q L1 i
  generalize Finset.Icc 2 j = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha]; nlinarith [Params.one_le_Q L1 a]

lemma level_s_continuousOn {K : OldConsts} {τ : ℝ} {lv : Level} {h : StripInput}
    (hT_nn : 0 ≤ lv.T) (hold : OldHyp K τ lv h.M h.F h.b0) :
    ContinuousOn (lv.s h.F) (Icc 0 lv.T) := by
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun _ ht => (hold.flow.entry ht i j).continuousWithinAt
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
  have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
    (continuousOn_const.mul hg_cont).div_const (lv.R h.F)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) hnu_cont.abs
  set νM := max 0 |lv.nu h.F t₀|
  have hνM : ∀ t ∈ Icc 0 lv.T, |lv.nu h.F t| ≤ νM := fun t ht => (ht₀ ht).trans (le_max_right _ _)
  intro t ht
  exact Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (νM + 1), by positivity, fun t' ht' hd => by
    rw [Real.dist_eq] at hd ⊢
    unfold Level.s
    have hi1 : IntervalIntegrable (lv.nu h.F) volume t' lv.T :=
      (hnu_cont.mono (Icc_subset_Icc ht'.1 le_rfl)).intervalIntegrable_of_Icc ht'.2
    have hi2 : IntervalIntegrable (lv.nu h.F) volume t lv.T :=
      (hnu_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have hi3 : IntervalIntegrable (lv.nu h.F) volume t t' :=
      (hnu_cont.mono (uIcc_subset_Icc ht ht')).intervalIntegrable
    have hsub : (-∫ u in t'..lv.T, lv.nu h.F u) - (-∫ u in t..lv.T, lv.nu h.F u) =
        ∫ u in t..t', lv.nu h.F u := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hi3 hi1]
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
      (f := lv.nu h.F) (C := νM) (fun u hu => by
        rw [Real.norm_eq_abs]; exact hνM u (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hu)))
    rw [Real.norm_eq_abs] at hbd
    calc |∫ u in t..t', lv.nu h.F u| ≤ νM * |t' - t| := hbd
      _ ≤ (νM + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith [le_max_left 0 |lv.nu h.F t₀|]) (abs_nonneg _)
      _ < (νM + 1) * (ε / (νM + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)⟩

/-- For any `s ∈ [s₀, 0]`, there exists a unique `t ∈ [t₀, T]` with `lv.s h.F t = s`. -/
lemma exists_unique_t_of_s {K : OldConsts} {τ cr Cr lamf : ℝ} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} (hT_nn : 0 ≤ lv.T)
    (hold : OldHyp K τ lv h.M h.F h.b0) (hJ : Joint lv lamf τ cr Cr h t0 cf)
    {s : ℝ} (hs : s ∈ Icc cf.s0 0) :
    ∃! t : ℝ, t ∈ Icc t0 lv.T ∧ lv.s h.F t = s := by
  have hs_cont := level_s_continuousOn hT_nn hold
  have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
  have hmem : s ∈ Icc (lv.s h.F t0) (lv.s h.F lv.T) := by rw [← hJ.s0_eq, hsT]; exact hs
  obtain ⟨t, ht, hst⟩ := intermediate_value_Icc hJ.t0_lt.le
    (hs_cont.mono (Icc_subset_Icc hJ.t0_pos.le le_rfl)) hmem
  refine ⟨t, ⟨ht, hst⟩, fun t' ⟨ht', hst'⟩ => ?_⟩
  exact hJ.s_mono.injOn ⟨hJ.t0_pos.le.trans ht'.1, ht'.2⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ (hst'.trans hst.symm)

/-- Inverse time map `s ↦ t ∈ [t₀, T]` solving `lv.s h.F t = s` for `s ∈ [s₀, 0]`. -/
def tOfS (lv : Level) (h : StripInput) (t0 : ℝ) (_cf : Coeffs) (s : ℝ) : ℝ :=
  if hex : ∃ t ∈ Icc t0 lv.T, lv.s h.F t = s then Classical.choose hex else t0

lemma tOfS_spec {K : OldConsts} {τ cr Cr lamf : ℝ} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} (hT_nn : 0 ≤ lv.T)
    (hold : OldHyp K τ lv h.M h.F h.b0) (hJ : Joint lv lamf τ cr Cr h t0 cf)
    {s : ℝ} (hs : s ∈ Icc cf.s0 0) :
    tOfS lv h t0 cf s ∈ Icc t0 lv.T ∧ lv.s h.F (tOfS lv h t0 cf s) = s := by
  obtain ⟨t, ht, _⟩ := exists_unique_t_of_s hT_nn hold hJ hs
  have hex : ∃ t ∈ Icc t0 lv.T, lv.s h.F t = s := ⟨t, ht⟩
  unfold tOfS; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

lemma tOfS_s_eq {K : OldConsts} {τ cr Cr lamf : ℝ} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} (hT_nn : 0 ≤ lv.T)
    (hold : OldHyp K τ lv h.M h.F h.b0) (hJ : Joint lv lamf τ cr Cr h t0 cf)
    {t : ℝ} (ht : t ∈ Icc t0 lv.T) :
    tOfS lv h t0 cf (lv.s h.F t) = t := by
  have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
  have hs_mem : lv.s h.F t ∈ Icc cf.s0 0 := by
    rw [hJ.s0_eq, ← hsT]
    exact ⟨hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ht.1,
      hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨hT_nn, le_rfl⟩ ht.2⟩
  obtain ⟨ht', hst'⟩ := tOfS_spec hT_nn hold hJ hs_mem
  exact hJ.s_mono.injOn ⟨hJ.t0_pos.le.trans ht'.1, ht'.2⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ hst'

lemma tOfS_continuousOn {K : OldConsts} {τ cr Cr lamf : ℝ} {lv : Level} {h : StripInput}
    {t0 : ℝ} {cf : Coeffs} (hT_nn : 0 ≤ lv.T) (hH_pos : 0 < lv.H)
    (hold : OldHyp K τ lv h.M h.F h.b0) (hJ : Joint lv lamf τ cr Cr h t0 cf) :
    ContinuousOn (tOfS lv h t0 cf) (Icc cf.s0 0) := by
  have hs_cont := level_s_continuousOn hT_nn hold
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun _ ht => (hold.flow.entry ht i j).continuousWithinAt
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
  have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
    (continuousOn_const.mul hg_cont).div_const (lv.R h.F)
  have hnu_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.nu h.F t := fun t ht =>
    div_pos (mul_pos hH_pos (hold.flow.g_pos hold.trace ht)) (hold.flow.g_pos hold.trace ⟨hT_nn, le_rfl⟩)
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_nn) hnu_cont
  set νm := lv.nu h.F t_min
  have hνm_pos : 0 < νm := hnu_pos t_min ht_min
  -- `νm * |t₁ - t₂| ≤ |lv.s h.F t₁ - lv.s h.F t₂|`
  have hs_lower : ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      νm * |t₁ - t₂| ≤ |lv.s h.F t₁ - lv.s h.F t₂| := by
    have hstep : ∀ a ∈ Icc 0 lv.T, ∀ b ∈ Icc 0 lv.T, a ≤ b →
        νm * (b - a) ≤ lv.s h.F b - lv.s h.F a := fun a ha b hb hab => by
      unfold Level.s
      have hi1 : IntervalIntegrable (lv.nu h.F) volume a b :=
        (hnu_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      have hi2 : IntervalIntegrable (lv.nu h.F) volume b lv.T :=
        (hnu_cont.mono (Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc hb.2
      have hdiff : (-∫ u in b..lv.T, lv.nu h.F u) - (-∫ u in a..lv.T, lv.nu h.F u) =
          ∫ u in a..b, lv.nu h.F u := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [hdiff]
      have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := νm)) hi1
        fun u hu => hmin ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.2 hle),
        abs_sub_comm (lv.s h.F t₁), abs_of_nonneg (by
          have := hstep t₁ ht₁ t₂ ht₂ hle; nlinarith)]
      exact hstep t₁ ht₁ t₂ ht₂ hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (by
          have := hstep t₂ ht₂ t₁ ht₁ hle; nlinarith)]
      exact hstep t₂ ht₂ t₁ ht₁ hle
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨νm * ε, by positivity, fun s hs hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  obtain ⟨ht, hst⟩ := tOfS_spec hT_nn hold hJ hs
  obtain ⟨ht0, hst0⟩ := tOfS_spec hT_nn hold hJ hs₀
  have h1 := hs_lower (tOfS lv h t0 cf s) ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩
    (tOfS lv h t0 cf s₀) ⟨hJ.t0_pos.le.trans ht0.1, ht0.2⟩
  rw [hst, hst0] at h1
  have : νm * |tOfS lv h t0 cf s - tOfS lv h t0 cf s₀| < νm * ε := lt_of_le_of_lt h1 hd
  exact lt_of_mul_lt_mul_left this hνm_pos.le

/-- Quantitative bounds on `cf.lam` and `cf.Bhat` on `[s₀, 0]` and lower bound on `lv.nu` on `[t₀, T]`. -/
lemma joint_lam_nu_Bhat_bounds {K : OldConsts} {τ cr Cr lamlo lamf : ℝ} {L1 : ℝ} {j : ℕ}
    {h : StripInput} {t0 : ℝ} {cf : Coeffs}
    (hL1 : 1 ≤ L1) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamf : lamlo ≤ lamf)
    (hold : OldHyp K τ (level L1 j) h.M h.F h.b0)
    (hJ : Joint (level L1 j) lamf τ cr Cr h t0 cf) :
    (∀ s ∈ Icc cf.s0 0, lamlo ≤ cf.lam s ∧ cf.lam s ≤ (level L1 j).Q ^ (3000 : ℝ)) ∧
    (∀ t ∈ Icc t0 (level L1 j).T, √lamlo / (level L1 j).Q ^ (1500 : ℝ) ≤ (level L1 j).nu h.F t) ∧
    (∀ s ∈ Icc cf.s0 0, |cf.Bhat s| ≤ |Cr| * (level L1 j).Q ^ (1500 : ℝ) / (level L1 j).Q + 1) := by
  set lv := level L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ3000_eq : lv.Q ^ (3000 : ℕ) = lv.Q ^ (3000 : ℝ) := by
    rw [← rpow_natCast]; norm_num
  have hT_nn : 0 ≤ lv.T := by
    change 0 ≤ L1 ^ 12; positivity
  have hlam_pos : ∀ s ∈ Icc cf.s0 0, 0 < cf.lam s := fun s hs => by
    obtain ⟨ht, hst⟩ := tOfS_spec hT_nn hold hJ hs
    rw [← hst, (hJ.coeffs _ ht).1]
    have hR : 0 < lv.R h.F := hold.flow.g_pos hold.trace ⟨hT_nn, le_rfl⟩
    have hg : 0 < Frame.g h.F (tOfS lv h t0 cf s) :=
      hold.flow.g_pos hold.trace ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlamf
    positivity
  have hlam_anti : AntitoneOn cf.lam (Icc cf.s0 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc cf.s0 0)
    · exact fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo cf.s0 0 := by rwa [interior_Icc] at hs
      exact ((hJ.rates.lam_deriv s ⟨hs_int.1.le, hs_int.2.le⟩).hasDerivAt
        (Icc_mem_nhds hs_int.1 hs_int.2)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo cf.s0 0 := by rwa [interior_Icc] at hs
      have hs' : s ∈ Icc cf.s0 0 := ⟨hs_int.1.le, hs_int.2.le⟩
      have hd := (hJ.rates.lam_deriv s hs').hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)
      rw [hd.deriv]
      have heta_nn : 0 ≤ cf.eta s := by
        have h1 := (hJ.rates.eta_bd s hs').1
        have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
        exact le_trans (by positivity) h1
      have hlp := hlam_pos s hs'
      nlinarith
  have hlam_bd : ∀ s ∈ Icc cf.s0 0, lamlo ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) := fun s hs => by
    have hs0_le : cf.s0 ≤ 0 := hs.1.trans hs.2
    constructor
    · calc lamlo ≤ lamf := hlamf
        _ = cf.lam 0 := hJ.rates.lam_0.symm
        _ ≤ cf.lam s := hlam_anti hs ⟨hs0_le, le_rfl⟩ hs.2
    · calc cf.lam s ≤ cf.lam cf.s0 := hlam_anti ⟨le_rfl, hs0_le⟩ hs hs.1
        _ = lv.Q ^ 3000 := hJ.rates.lam_s0
        _ = lv.Q ^ (3000 : ℝ) := hQ3000_eq
  refine ⟨hlam_bd, ?_, ?_⟩
  · intro t ht
    have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    have hs_mem : lv.s h.F t ∈ Icc cf.s0 0 := by
      rw [hJ.s0_eq, ← hsT]
      exact ⟨hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ht.1,
        hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩ ⟨hT_nn, le_rfl⟩ ht.2⟩
    have hlam_eq := (hJ.coeffs t ht).1
    have hlam_le := (hlam_bd _ hs_mem).2
    rw [hlam_eq] at hlam_le
    have hg_pos : 0 < Frame.g h.F t := hold.flow.g_pos hold.trace ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩
    have hR_pos : 0 < lv.R h.F := hold.flow.g_pos hold.trace ⟨hT_nn, le_rfl⟩
    have hQ3000_pos : 0 < lv.Q ^ (3000 : ℝ) := rpow_pos_of_pos hQ_pos _
    have hsq : lamlo / lv.Q ^ (3000 : ℝ) ≤ (Frame.g h.F t / lv.R h.F) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hQ3000_pos (sq_pos_of_pos hR_pos)]
      have h1 : lamf * lv.R h.F ^ 2 ≤ lv.Q ^ (3000 : ℝ) * Frame.g h.F t ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hg_pos)).1 hlam_le
      nlinarith [sq_nonneg (lv.R h.F)]
    have hsqrt : √lamlo / lv.Q ^ (1500 : ℝ) ≤ Frame.g h.F t / lv.R h.F := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_div hlamlo.le, Real.sqrt_sq (by positivity)] at h1
      have hQ15 : √(lv.Q ^ (3000 : ℝ)) = lv.Q ^ (1500 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← rpow_mul hQ_pos.le]; norm_num
      rwa [hQ15] at h1
    unfold Level.nu
    have hH1 : 1 ≤ lv.H := level_H_ge_one
    calc √lamlo / lv.Q ^ (1500 : ℝ) ≤ Frame.g h.F t / lv.R h.F := hsqrt
      _ = 1 * Frame.g h.F t / lv.R h.F := by ring
      _ ≤ lv.H * Frame.g h.F t / lv.R h.F :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH1 hg_pos.le) hR_pos.le
  · intro s hs
    have hB := hJ.rates.B_bd s hs
    have hcl := hJ.rates.Bhat_close s hs
    have hB_nn : 0 ≤ cf.B s := le_trans (by positivity) hB.1
    have hsqrt_le : √(cf.lam s) ≤ lv.Q ^ (1500 : ℝ) := by
      have hQ15 : √(lv.Q ^ (3000 : ℝ)) = lv.Q ^ (1500 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← rpow_mul hQ_pos.le]; norm_num
      exact (Real.sqrt_le_sqrt (hlam_bd s hs).2).trans_eq hQ15
    have hB_le : |cf.B s| ≤ |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q := by
      rw [abs_of_nonneg hB_nn]
      calc cf.B s ≤ Cr * √(cf.lam s) / lv.Q := hB.2
        _ ≤ |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q := by
            refine div_le_div_of_nonneg_right ?_ hQ_pos.le
            exact mul_le_mul (le_abs_self Cr) hsqrt_le (Real.sqrt_nonneg _) (abs_nonneg _)
    have hexp_le1 : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ 1 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      exact exp_le_one_iff.2 (by have : 0 ≤ lv.l ^ (1 / 10 : ℝ) := rpow_nonneg hl_pos.le _; linarith)
    calc |cf.Bhat s| = |(cf.Bhat s - cf.B s) + cf.B s| := by ring_nf
      _ ≤ |cf.Bhat s - cf.B s| + |cf.B s| := abs_add_le _ _
      _ ≤ 1 + |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q := by linarith
      _ = |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q + 1 := by ring

/-! ### 3. Frame uniform convergence and `tOfS` / `V0` stability along `StripInput.Tendsto` -/

private lemma frob_mul_le' (A B : Mat2) : frob (A * B) ≤ frob A * frob B := by
  have h1 : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
  rw [← Real.sqrt_sq h1, frob]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, frob_sq, frob_sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

private lemma frob_inner_le' (A B : Mat2) :
    A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ frob A * frob B := by
  have hsq : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
      (frob A * frob B) ^ 2 := by
    rw [mul_pow, frob_sq, frob_sq]
    nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
      sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
      sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
      sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
      sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (frob_nonneg A) (frob_nonneg B)))

private lemma linearFlow_unif_tendsto' {T : ℝ} (hT : 0 ≤ T)
    {Mn : ℕ → ℝ → Mat2} {M : ℝ → Mat2} {Fn : ℕ → ℝ → Mat2} {F : ℝ → Mat2}
    (hM : ContinuousOn M (Icc 0 T))
    (hFn : ∀ n, IsLinearFlow (Mn n) T (Fn n)) (hF : IsLinearFlow M T F)
    (hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, frob (Mn n t - M t) ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, frob (Fn n t - F t) ≤ ε := by
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => fun _ ht => (hF.entry ht i j).continuousWithinAt
  have hfrob_cont : ∀ A : ℝ → Mat2, ContinuousOn A (Icc 0 T) → ContinuousOn (fun t => frob (A t)) (Icc 0 T) :=
    fun A hA => (((((continuousOn_entry hA 0 0).pow 2).add ((continuousOn_entry hA 0 1).pow 2)).add
      ((continuousOn_entry hA 1 0).pow 2)).add ((continuousOn_entry hA 1 1).pow 2)).sqrt
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (hfrob_cont M hM)
  obtain ⟨tF, _, htF⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) (hfrob_cont F hF_cont)
  set BM := frob (M tM)
  set BF := frob (F tF)
  have hBM : 0 ≤ BM := frob_nonneg _
  have hBF : 0 ≤ BF := frob_nonneg _
  set K : ℝ := 2 * (BM + 1) + 1
  set C : ℝ := (BF + 1) * √((T + 1) * exp (K * T))
  have hCpos : 0 < C := by positivity
  intro ε hε
  set δ : ℝ := ε / C
  obtain ⟨N0, hN0⟩ := hconv 1 one_pos
  obtain ⟨N1, hN1⟩ := hconv δ (by positivity)
  refine ⟨max N0 N1, fun n hn t ht => ?_⟩
  have hn0 := (le_max_left _ _).trans hn
  have hn1 := (le_max_right _ _).trans hn
  have hMnb : ∀ s ∈ Icc 0 T, frob (Mn n s) ≤ BM + 1 := fun s hs => by
    have e : Mn n s = (Mn n s - M s) + M s := by abel
    have hMs : frob (M s) ≤ BM := htM hs
    rw [e]; exact (frob_add_le _ _).trans (by linarith [hN0 n hn0 s hs])
  let D : ℝ → Mat2 := fun s => Fn n s - F s
  let ψ : ℝ → ℝ := fun s => frob (D s) ^ 2
  let φ : ℝ → ℝ := fun s => exp (-K * s) * ψ s - (δ * BF) ^ 2 * s
  have hD_entry : ∀ s ∈ Icc 0 T, ∀ i j : Fin 2,
      HasDerivWithinAt (fun u => D u i j)
        ((Mn n s * D s + (Mn n s - M s) * F s) i j) (Icc 0 T) s := fun s hs i j => by
    have h1 := ((hFn n).entry hs i j).sub (hF.entry hs i j)
    have heq : (Mn n s i 0 * Fn n s 0 j + Mn n s i 1 * Fn n s 1 j) -
        (M s i 0 * F s 0 j + M s i 1 * F s 1 j) =
        (Mn n s * D s + (Mn n s - M s) * F s) i j := by
      simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]; ring
    rwa [heq] at h1
  have hψ_der : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt ψ
        (2 * (D s 0 0 * (Mn n s * D s + (Mn n s - M s) * F s) 0 0 +
              D s 0 1 * (Mn n s * D s + (Mn n s - M s) * F s) 0 1 +
              D s 1 0 * (Mn n s * D s + (Mn n s - M s) * F s) 1 0 +
              D s 1 1 * (Mn n s * D s + (Mn n s - M s) * F s) 1 1)) (Icc 0 T) s := fun s hs => by
    have hsq : ∀ i j : Fin 2, HasDerivWithinAt (fun u => D u i j ^ 2)
        (2 * D s i j * (Mn n s * D s + (Mn n s - M s) * F s) i j) (Icc 0 T) s := fun i j => by
      convert (hD_entry s hs i j).mul (hD_entry s hs i j) using 1
      · ext u; simp [sq]
      · ring
    convert (((hsq 0 0).add (hsq 0 1)).add (hsq 1 0)).add (hsq 1 1) using 1
    · ext u; exact frob_sq (D u)
    · ring
  have hφ_der : ∀ s ∈ Icc 0 T, ∃ φ', HasDerivWithinAt φ φ' (Icc 0 T) s ∧ φ' ≤ 0 := fun s hs => by
    have hexp : HasDerivWithinAt (fun u => exp (-K * u)) (-K * exp (-K * s)) (Icc 0 T) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-K)).exp).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
    set rhs := Mn n s * D s + (Mn n s - M s) * F s
    set ip := D s 0 0 * rhs 0 0 + D s 0 1 * rhs 0 1 + D s 1 0 * rhs 1 0 + D s 1 1 * rhs 1 1
    refine ⟨-K * exp (-K * s) * ψ s + exp (-K * s) * (2 * ip) - (δ * BF) ^ 2,
      (hexp.mul (hψ_der s hs)).sub hlin, ?_⟩
    have hip1 : ip ≤ frob (D s) * frob rhs := frob_inner_le' (D s) rhs
    have hrhs : frob rhs ≤ (BM + 1) * frob (D s) + δ * BF := by
      have h1 := frob_add_le (Mn n s * D s) ((Mn n s - M s) * F s)
      have h2 := (frob_mul_le' (Mn n s) (D s)).trans (mul_le_mul_of_nonneg_right (hMnb s hs) (frob_nonneg _))
      have h3 := (frob_mul_le' (Mn n s - M s) (F s)).trans
        (mul_le_mul (hN1 n hn1 s hs) (htF hs) (frob_nonneg _) (by positivity))
      linarith
    have h2ip : 2 * ip ≤ K * ψ s + (δ * BF) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hrhs (frob_nonneg (D s))
      have ham : 2 * (frob (D s) * (δ * BF)) ≤ frob (D s) ^ 2 + (δ * BF) ^ 2 := by
        nlinarith [sq_nonneg (frob (D s) - δ * BF)]
      have : ψ s = frob (D s) ^ 2 := rfl
      dsimp only [K]; nlinarith
    have hexp_le1 : exp (-K * s) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
    have hkey : exp (-K * s) * (2 * ip - K * ψ s) ≤ (δ * BF) ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le).trans
        ((mul_le_mul_of_nonneg_right hexp_le1 (sq_nonneg _)).trans_eq (one_mul _))
    linarith
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro s hs; obtain ⟨_, hd, _⟩ := hφ_der s hs; exact hd.continuousWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo 0 T := by rwa [interior_Icc] at hs
      obtain ⟨_, hd, _⟩ := hφ_der s ⟨hs_int.1.le, hs_int.2.le⟩
      exact (hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo 0 T := by rwa [interior_Icc] at hs
      obtain ⟨φ', hd, hle⟩ := hφ_der s ⟨hs_int.1.le, hs_int.2.le⟩
      rwa [(hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)).deriv]
  have hφ0 : φ 0 = 0 := by
    have hD0 : D 0 = 0 := by simp [D, (hFn n).init, hF.init]
    simp [φ, ψ, hD0, frob]
  have hφt : φ t ≤ 0 := hφ0 ▸ hφ_anti (left_mem_Icc.2 hT) ht ht.1
  have hψt : ψ t ≤ (δ * BF) ^ 2 * T * exp (K * t) := by
    have h1 : exp (-K * t) * ψ t ≤ (δ * BF) ^ 2 * t := by linarith
    have h2 : ψ t ≤ (δ * BF) ^ 2 * t * exp (K * t) := by
      calc ψ t = exp (K * t) * (exp (-K * t) * ψ t) := by rw [← mul_assoc, ← exp_add]; simp
        _ ≤ exp (K * t) * ((δ * BF) ^ 2 * t) := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
        _ = (δ * BF) ^ 2 * t * exp (K * t) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) (exp_pos _).le)
  have hsq : frob (D t) ^ 2 ≤ ε ^ 2 := by
    have hexp_le : exp (K * t) ≤ exp (K * T) := exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    calc frob (D t) ^ 2 ≤ (δ * BF) ^ 2 * T * exp (K * t) := hψt
      _ ≤ (δ * (BF + 1)) ^ 2 * (T + 1) * exp (K * T) := by
          have hbf : (δ * BF) ^ 2 ≤ (δ * (BF + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by nlinarith [show 0 ≤ δ by positivity]) 2
          have h1 : (δ * BF) ^ 2 * T ≤ (δ * (BF + 1)) ^ 2 * (T + 1) :=
            mul_le_mul hbf (by linarith) hT (by positivity)
          exact mul_le_mul h1 hexp_le (exp_pos _).le (by positivity)
      _ = (δ * C) ^ 2 := by
          have hsq' : (√((T + 1) * exp (K * T))) ^ 2 = (T + 1) * exp (K * T) := Real.sq_sqrt (by positivity)
          dsimp only [C]; linear_combination -((δ * (BF + 1)) ^ 2) * hsq'
      _ = ε ^ 2 := by dsimp only [δ]; rw [div_mul_cancel₀ _ hCpos.ne']
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (frob_nonneg _), Real.sqrt_sq hε.le] at this

private lemma unif_mul' {I : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ t ∈ I, |f t| ≤ Bf) (hg : ∀ t ∈ I, |g t| ≤ Bg)
    (hfc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |fn n t - f t| ≤ ε)
    (hgc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |fn n t * gn n t - f t * g t| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hfc 1 one_pos
  obtain ⟨N₁, hN₁⟩ := hfc (ε / (2 * (Bg + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hgc (ε / (2 * (Bf + 1))) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn t ht => ?_⟩
  have hn0 := (le_max_left _ _).trans hn
  have hn1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hfn_bd : |fn n t| ≤ Bf + 1 := by
    have : fn n t = (fn n t - f t) + f t := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith [hN₀ n hn0 t ht, hf t ht])
  have heq : fn n t * gn n t - f t * g t = fn n t * (gn n t - g t) + (fn n t - f t) * g t := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |fn n t| * |gn n t - g t| ≤ ε / 2 := by
    calc |fn n t| * |gn n t - g t| ≤ (Bf + 1) * (ε / (2 * (Bf + 1))) :=
          mul_le_mul hfn_bd (hN₂ n hn2 t ht) (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [show Bf + 1 ≠ 0 by positivity]
  have h2 : |fn n t - f t| * |g t| ≤ ε / 2 := by
    calc |fn n t - f t| * |g t| ≤ (ε / (2 * (Bg + 1))) * (Bg + 1) :=
          mul_le_mul (hN₁ n hn1 t ht) (by linarith [hg t ht]) (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [show Bg + 1 ≠ 0 by positivity]
  linarith

private lemma unif_div' {I : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf gm : ℝ}
    (hBf : 0 ≤ Bf) (hgm : 0 < gm)
    (hf : ∀ t ∈ I, |f t| ≤ Bf) (hg : ∀ t ∈ I, gm ≤ g t)
    (hfc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |fn n t - f t| ≤ ε)
    (hgc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |fn n t / gn n t - f t / g t| ≤ ε := by
  have hinv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ I, |(gn n t)⁻¹ - (g t)⁻¹| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hgc (gm / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hgc (ε * gm ^ 2 / 2) (by positivity)
    refine ⟨max N₀ N₁, fun n hn t ht => ?_⟩
    have hg_t : gm ≤ g t := hg t ht
    have hgn_t : gm / 2 ≤ gn n t := by
      have := (abs_le.1 (hN₀ n ((le_max_left _ _).trans hn) t ht)).1; linarith
    have hg_pos : 0 < g t := lt_of_lt_of_le hgm hg_t
    have hgn_pos : 0 < gn n t := lt_of_lt_of_le (by positivity) hgn_t
    have heq : (gn n t)⁻¹ - (g t)⁻¹ = (g t - gn n t) / (gn n t * g t) := by
      field_simp [hgn_pos.ne', hg_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hgn_pos hg_pos)]
    have hden : gm ^ 2 / 2 ≤ gn n t * g t := by nlinarith
    calc |gn n t - g t| / (gn n t * g t) ≤ (ε * gm ^ 2 / 2) / (gm ^ 2 / 2) :=
          div_le_div₀ (by positivity) (hN₁ n ((le_max_right _ _).trans hn) t ht) (by positivity) hden
      _ = ε := by field_simp [hgm.ne']
  have hmul := unif_mul' hBf (inv_nonneg.2 hgm.le) hf
    (fun t ht => by
      have hgt : gm ≤ g t := hg t ht
      rw [abs_of_pos (inv_pos.2 (lt_of_lt_of_le hgm hgt))]
      exact (inv_le_inv₀ (lt_of_lt_of_le hgm hgt) hgm).2 hgt)
    hfc hinv
  intro ε hε
  obtain ⟨N, hN⟩ := hmul ε hε
  exact ⟨N, fun n hn t ht => by simpa only [div_eq_mul_inv] using hN n hn t ht⟩

/-- Uniform convergence of `F, g, bStar, chi, nu, s` on `[0, T]` along `StripInput.Tendsto`. -/
theorem frame_unif_tendsto {K : OldConsts} {τ : ℝ} {L1 : ℝ} {j : ℕ}
    (hL1 : 1 ≤ L1)
    {hn : ℕ → StripInput} {h : StripInput}
    (holdn : ∀ n, OldHyp K τ (level L1 j) (hn n).M (hn n).F (hn n).b0)
    (hold : OldHyp K τ (level L1 j) h.M h.F h.b0)
    (hconv : StripInput.Tendsto (level L1 j) τ hn h) :
    let lv := level L1 j
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε) ∧
    (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε) := by
  set lv := level L1 j
  have hT_pos : 0 < lv.T := by change 0 < L1 ^ 12; positivity
  have hT_nn : 0 ≤ lv.T := hT_pos.le
  have hH_pos : 0 < lv.H := lt_of_lt_of_le one_pos level_H_ge_one
  have hF_unif := linearFlow_unif_tendsto' hT_nn hold.cont (fun n => (holdn n).flow) hold.flow hconv.1
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => fun _ ht => (hold.flow.entry ht i k).continuousWithinAt
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
  have hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hF_unif ε hε
    refine ⟨N, fun n hn' t ht => ?_⟩
    have htr : |Frame.g (hn n).F t - Frame.g h.F t| ≤ frob ((hn n).F t - h.F t) := by
      have hsq : (Frame.g (hn n).F t - Frame.g h.F t) ^ 2 ≤
          ((hn n).F t 0 0 - h.F t 0 0) ^ 2 + ((hn n).F t 1 0 - h.F t 1 0) ^ 2 := by
        have h1 : Frame.g (hn n).F t ^ 2 = (hn n).F t 0 0 ^ 2 + (hn n).F t 1 0 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have h2 : Frame.g h.F t ^ 2 = h.F t 0 0 ^ 2 + h.F t 1 0 ^ 2 := Real.sq_sqrt (by positivity)
        have hcs : ((hn n).F t 0 0 * h.F t 0 0 + (hn n).F t 1 0 * h.F t 1 0) ≤
            Frame.g (hn n).F t * Frame.g h.F t := by
          have hcs2 : ((hn n).F t 0 0 * h.F t 0 0 + (hn n).F t 1 0 * h.F t 1 0) ^ 2 ≤
              (Frame.g (hn n).F t * Frame.g h.F t) ^ 2 := by
            rw [mul_pow, h1, h2]
            nlinarith [sq_nonneg ((hn n).F t 0 0 * h.F t 1 0 - (hn n).F t 1 0 * h.F t 0 0)]
          exact (le_abs_self _).trans (abs_le_of_sq_le_sq hcs2 (by unfold Frame.g; positivity))
        nlinarith
      have hsq2 : ((hn n).F t 0 0 - h.F t 0 0) ^ 2 + ((hn n).F t 1 0 - h.F t 1 0) ^ 2 ≤
          frob ((hn n).F t - h.F t) ^ 2 := by
        rw [frob_sq]; simp only [Matrix.sub_apply]
        nlinarith [sq_nonneg ((hn n).F t 0 1 - h.F t 0 1), sq_nonneg ((hn n).F t 1 1 - h.F t 1 1)]
      exact abs_le_of_sq_le_sq (hsq.trans hsq2) (frob_nonneg _)
    exact htr.trans (hN n hn' t ht)
  obtain ⟨tgm, htgm, hgm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_nn) hg_cont
  set gm := Frame.g h.F tgm
  have hgm_pos : 0 < gm := hold.flow.g_pos hold.trace htgm
  obtain ⟨tgM, _, hgM_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) hg_cont.abs
  set gM := max 0 |Frame.g h.F tgM|
  have hgM : ∀ t ∈ Icc 0 lv.T, |Frame.g h.F t| ≤ gM := fun t ht => (hgM_max ht).trans (le_max_right _ _)
  have hR_pos : 0 < lv.R h.F := hold.flow.g_pos hold.trace ⟨hT_nn, le_rfl⟩
  have hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ _t ∈ Icc 0 lv.T, |lv.R (hn n).F - lv.R h.F| ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hg_unif ε hε; exact ⟨N, fun n hn' _ _ => hN n hn' lv.T ⟨hT_nn, le_rfl⟩⟩
  have hnu_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε := by
    have hdiv := unif_div' (le_max_left 0 |Frame.g h.F tgM|) hR_pos hgM (fun _ _ => le_rfl) hg_unif hR_unif
    intro ε hε
    obtain ⟨N, hN⟩ := hdiv (ε / lv.H) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    have heq : lv.nu (hn n).F t - lv.nu h.F t = lv.H * (Frame.g (hn n).F t / lv.R (hn n).F - Frame.g h.F t / lv.R h.F) := by
      unfold Level.nu; ring
    rw [heq, abs_mul, abs_of_pos hH_pos]
    calc lv.H * _ ≤ lv.H * (ε / lv.H) := mul_le_mul_of_nonneg_left (hN n hn' t ht) hH_pos.le
      _ = ε := mul_div_cancel₀ _ hH_pos.ne'
  have hs_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.s (hn n).F t - lv.s h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hnu_unif (ε / lv.T) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    have hnu_c : ∀ (G : ℝ → Mat2) (M' : ℝ → Mat2) (b' : ℝ → ℝ), OldHyp K τ lv M' G b' →
        ContinuousOn (lv.nu G) (Icc 0 lv.T) := fun G M' b' ho => by
      have hGc : ContinuousOn G (Icc 0 lv.T) :=
        continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => fun _ ht' => (ho.flow.entry ht' i k).continuousWithinAt
      exact (continuousOn_const.mul ((((continuousOn_entry hGc 0 0).pow 2).add
        ((continuousOn_entry hGc 1 0).pow 2)).sqrt)).div_const _
    have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume t lv.T :=
      ((hnu_c _ _ _ (holdn n)).mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have hi2 : IntervalIntegrable (lv.nu h.F) volume t lv.T :=
      ((hnu_c _ _ _ hold).mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    unfold Level.s
    have heq : (-∫ u in t..lv.T, lv.nu (hn n).F u) - (-∫ u in t..lv.T, lv.nu h.F u) =
        -(∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)) := by
      rw [intervalIntegral.integral_sub hi1 hi2]; ring
    rw [heq, abs_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := lv.T)
      (f := fun u => lv.nu (hn n).F u - lv.nu h.F u) (C := ε / lv.T) fun u hu => by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le ht.2] at hu
        exact hN n hn' u ⟨ht.1.trans hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at hbd
    calc |∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)| ≤ ε / lv.T * (lv.T - t) := hbd
      _ ≤ ε / lv.T * lv.T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
      _ = ε := div_mul_cancel₀ _ hT_pos.ne'
  -- Uniform convergence of `e_0, e_1`, hence `bStar` and `chi`
  have hfrob_cont : ∀ A : ℝ → Mat2, ContinuousOn A (Icc 0 lv.T) → ContinuousOn (fun t => frob (A t)) (Icc 0 lv.T) :=
    fun A hA => (((((continuousOn_entry hA 0 0).pow 2).add ((continuousOn_entry hA 0 1).pow 2)).add
      ((continuousOn_entry hA 1 0).pow 2)).add ((continuousOn_entry hA 1 1).pow 2)).sqrt
  obtain ⟨tF, _, htF⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) (hfrob_cont h.F hF_cont)
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) (hfrob_cont h.M hold.cont)
  set BF := frob (h.F tF)
  set BM := frob (h.M tM)
  have hBF : 0 ≤ BF := frob_nonneg _
  have hBM : 0 ≤ BM := frob_nonneg _
  have he_unif : ∀ i : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.e (hn n).F t i - Frame.e h.F t i| ≤ ε := fun i => by
    have hFi_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |(hn n).F t i 0 - h.F t i 0| ≤ ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hF_unif ε hε
      exact ⟨N, fun n hn' t ht => (abs_entry_le_frob ((hn n).F t - h.F t) i 0).trans (hN n hn' t ht)⟩
    have hdiv := unif_div' hBF hgm_pos
      (fun t ht => (abs_entry_le_frob (h.F t) i 0).trans (htF ht))
      (fun t ht => hgm_min ht) hFi_unif hg_unif
    fin_cases i <;> exact hdiv
  have he_bd : ∀ (i : Fin 2), ∀ t ∈ Icc 0 lv.T, |Frame.e h.F t i| ≤ 1 := fun i t ht => by
    have hg_pos : 0 < Frame.g h.F t := hold.flow.g_pos hold.trace ht
    fin_cases i
    · change |h.F t 0 0 / Frame.g h.F t| ≤ 1
      rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (h.F t 1 0)])
    · change |h.F t 1 0 / Frame.g h.F t| ≤ 1
      rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (h.F t 0 0)])
  have hM_unif : ∀ i k : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(hn n).M t i k - h.M t i k| ≤ ε := fun i k ε hε => by
    obtain ⟨N, hN⟩ := hconv.1 ε hε
    exact ⟨N, fun n hn' t ht => (abs_entry_le_frob ((hn n).M t - h.M t) i k).trans (hN n hn' t ht)⟩
  have hM_bd : ∀ i k : Fin 2, ∀ t ∈ Icc 0 lv.T, |h.M t i k| ≤ BM := fun i k t ht =>
    (abs_entry_le_frob (h.M t) i k).trans (htM ht)
  have he00 := unif_mul' zero_le_one zero_le_one (he_bd 0) (he_bd 0) (he_unif 0) (he_unif 0)
  have he11 := unif_mul' zero_le_one zero_le_one (he_bd 1) (he_bd 1) (he_unif 1) (he_unif 1)
  have he01 := unif_mul' zero_le_one zero_le_one (he_bd 0) (he_bd 1) (he_unif 0) (he_unif 1)
  have unif_add_h : ∀ {an bn : ℕ → ℝ → ℝ} {a b : ℝ → ℝ},
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |an n t - a t| ≤ ε) →
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |bn n t - b t| ≤ ε) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |(an n t + bn n t) - (a t + b t)| ≤ ε := by
    intro an bn a b ha hb ε hε
    obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hb (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' t ht => ?_⟩
    have : (an n t + bn n t) - (a t + b t) = (an n t - a t) + (bn n t - b t) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith [hN₁ n ((le_max_left _ _).trans hn') t ht, hN₂ n ((le_max_right _ _).trans hn') t ht])
  have unif_sub_h : ∀ {an bn : ℕ → ℝ → ℝ} {a b : ℝ → ℝ},
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |an n t - a t| ≤ ε) →
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |bn n t - b t| ≤ ε) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |(an n t - bn n t) - (a t - b t)| ≤ ε := by
    intro an bn a b ha hb ε hε
    obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hb (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' t ht => ?_⟩
    have : (an n t - bn n t) - (a t - b t) = (an n t - a t) - (bn n t - b t) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith [hN₁ n ((le_max_left _ _).trans hn') t ht, hN₂ n ((le_max_right _ _).trans hn') t ht])
  have hbStar_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε := by
    have hb_eq : ∀ (A G : ℝ → Mat2) (t : ℝ), Frame.bStar A G t =
        (A t 1 0 + A t 0 1) * (Frame.e G t 0 * Frame.e G t 0 - Frame.e G t 1 * Frame.e G t 1) +
        (2 * (A t 1 1 - A t 0 0)) * (Frame.e G t 0 * Frame.e G t 1) := fun A G t => by
      simp only [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hM2 : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |2 * ((hn n).M t 1 1 - (hn n).M t 0 0) - 2 * (h.M t 1 1 - h.M t 0 0)| ≤ ε := by
      have hs := unif_sub_h (hM_unif 1 1) (hM_unif 0 0)
      intro ε hε; obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
      refine ⟨N, fun n hn' t ht => ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]; linarith [hN n hn' t ht]
    have ht1 := unif_mul' (by positivity : 0 ≤ 2 * BM) (by norm_num : (0 : ℝ) ≤ 2)
      (fun t ht => (abs_add_le _ _).trans (by linarith [hM_bd 1 0 t ht, hM_bd 0 1 t ht]))
      (fun t ht => (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul]; nlinarith [he_bd 0 t ht, he_bd 1 t ht, abs_nonneg (Frame.e h.F t 0), abs_nonneg (Frame.e h.F t 1)]))
      (unif_add_h (hM_unif 1 0) (hM_unif 0 1)) (unif_sub_h he00 he11)
    have ht2 := unif_mul' (by positivity : 0 ≤ 4 * BM) zero_le_one
      (fun t ht => by rw [abs_mul, abs_of_pos two_pos]; linarith [(abs_sub _ _).trans (add_le_add (hM_bd 1 1 t ht) (hM_bd 0 0 t ht))])
      (fun t ht => by rw [abs_mul]; nlinarith [he_bd 0 t ht, he_bd 1 t ht, abs_nonneg (Frame.e h.F t 0), abs_nonneg (Frame.e h.F t 1)])
      hM2 he01
    have hall := unif_add_h ht1 ht2
    intro ε hε; obtain ⟨N, hN⟩ := hall ε hε
    exact ⟨N, fun n hn' t ht => by rw [hb_eq, hb_eq]; exact hN n hn' t ht⟩
  have hchi_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.chi (hn n).M (hn n).F t - Frame.chi h.M h.F t| ≤ ε := by
    have hchi_eq : ∀ (A G : ℝ → Mat2) (t : ℝ), Frame.chi A G t =
        (A t 0 0 * (Frame.e G t 0 * Frame.e G t 0) + A t 1 1 * (Frame.e G t 1 * Frame.e G t 1)) +
        (A t 0 1 + A t 1 0) * (Frame.e G t 0 * Frame.e G t 1) := fun A G t => by
      simp only [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have ha := unif_mul' hBM zero_le_one (hM_bd 0 0)
      (fun t ht => by rw [abs_mul]; nlinarith [he_bd 0 t ht, abs_nonneg (Frame.e h.F t 0)]) (hM_unif 0 0) he00
    have hb := unif_mul' hBM zero_le_one (hM_bd 1 1)
      (fun t ht => by rw [abs_mul]; nlinarith [he_bd 1 t ht, abs_nonneg (Frame.e h.F t 1)]) (hM_unif 1 1) he11
    have hc := unif_mul' (by positivity : 0 ≤ 2 * BM) zero_le_one
      (fun t ht => (abs_add_le _ _).trans (by linarith [hM_bd 0 1 t ht, hM_bd 1 0 t ht]))
      (fun t ht => by rw [abs_mul]; nlinarith [he_bd 0 t ht, he_bd 1 t ht, abs_nonneg (Frame.e h.F t 0), abs_nonneg (Frame.e h.F t 1)])
      (unif_add_h (hM_unif 0 1) (hM_unif 1 0)) he01
    have hall := unif_add_h (unif_add_h ha hb) hc
    intro ε hε; obtain ⟨N, hN⟩ := hall ε hε
    exact ⟨N, fun n hn' t ht => by rw [hchi_eq, hchi_eq]; exact hN n hn' t ht⟩
  exact ⟨hg_unif, hbStar_unif, hchi_unif, hnu_unif, hs_unif⟩

/-- Uniform convergence of `tOfS` along any uniformly convergent sequence of `s`-parameters. -/
theorem tOfS_unif_tendsto {K : OldConsts} {τ cr Cr lamf : ℝ} {L1 : ℝ} {j : ℕ}
    (hL1 : 1 ≤ L1)
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ} {cfn : ℕ → Coeffs} {cf : Coeffs}
    (holdn : ∀ n, OldHyp K τ (level L1 j) (hn n).M (hn n).F (hn n).b0)
    (hold : OldHyp K τ (level L1 j) h.M h.F h.b0)
    (hJn : ∀ n, Joint (level L1 j) lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint (level L1 j) lamf τ cr Cr h t0 cf)
    (hconv : StripInput.Tendsto (level L1 j) τ hn h)
    {I : Set ℝ} {σn : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hσn : ∀ n, ∀ i ∈ I, σn n i ∈ Icc (cfn n).s0 0)
    (hσ : ∀ i ∈ I, σ i ∈ Icc cf.s0 0)
    (hσ_conv : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |σn n i - σ i| ≤ δ) :
    ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I,
      |tOfS (level L1 j) (hn n) (t0n n) (cfn n) (σn n i) -
        tOfS (level L1 j) h t0 cf (σ i)| ≤ δ := by
  set lv := level L1 j
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hH_pos : 0 < lv.H := lt_of_lt_of_le one_pos level_H_ge_one
  obtain ⟨_, _, _, hnu_unif, hs_unif⟩ := frame_unif_tendsto hL1 holdn hold hconv
  have hnu_c : ∀ (G : ℝ → Mat2) (M' : ℝ → Mat2) (b' : ℝ → ℝ), OldHyp K τ lv M' G b' →
      ContinuousOn (lv.nu G) (Icc 0 lv.T) := fun G M' b' ho => by
    have hGc : ContinuousOn G (Icc 0 lv.T) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => fun _ ht' => (ho.flow.entry ht' i k).continuousWithinAt
    exact (continuousOn_const.mul ((((continuousOn_entry hGc 0 0).pow 2).add
      ((continuousOn_entry hGc 1 0).pow 2)).sqrt)).div_const _
  have hnu_cont := hnu_c _ _ _ hold
  have hnu_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.nu h.F t := fun t ht =>
    div_pos (mul_pos hH_pos (hold.flow.g_pos hold.trace ht)) (hold.flow.g_pos hold.trace ⟨hT_nn, le_rfl⟩)
  obtain ⟨tm, htm, hνm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_nn) hnu_cont
  set νm := lv.nu h.F tm
  have hνm_pos : 0 < νm := hnu_pos tm htm
  obtain ⟨N_nu, hN_nu⟩ := hnu_unif (νm / 2) (by positivity)
  have hsn_lower : ∀ n ≥ N_nu, ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      (νm / 2) * |t₁ - t₂| ≤ |lv.s (hn n).F t₁ - lv.s (hn n).F t₂| := fun n hn' t₁ ht₁ t₂ ht₂ => by
    have hstep : ∀ a ∈ Icc 0 lv.T, ∀ b ∈ Icc 0 lv.T, a ≤ b →
        (νm / 2) * (b - a) ≤ lv.s (hn n).F b - lv.s (hn n).F a := fun a ha b hb hab => by
      unfold Level.s
      have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume a b :=
        ((hnu_c _ _ _ (holdn n)).mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      have hi2 : IntervalIntegrable (lv.nu (hn n).F) volume b lv.T :=
        ((hnu_c _ _ _ (holdn n)).mono (Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc hb.2
      have hdiff : (-∫ u in b..lv.T, lv.nu (hn n).F u) - (-∫ u in a..lv.T, lv.nu (hn n).F u) =
          ∫ u in a..b, lv.nu (hn n).F u := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [hdiff]
      have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := νm / 2)) hi1
        fun u hu => by
          have hu' : u ∈ Icc 0 lv.T := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
          have h1 := (abs_le.1 (hN_nu n hn' u hu')).1
          have h2 : νm ≤ lv.nu h.F u := hνm hu'
          linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.2 hle),
        abs_sub_comm (lv.s (hn n).F t₁), abs_of_nonneg (by have := hstep t₁ ht₁ t₂ ht₂ hle; nlinarith)]
      exact hstep t₁ ht₁ t₂ ht₂ hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (by have := hstep t₂ ht₂ t₁ ht₁ hle; nlinarith)]
      exact hstep t₂ ht₂ t₁ ht₁ hle
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := hσ_conv (δ * νm / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hs_unif (δ * νm / 4) (by positivity)
  refine ⟨max N_nu (max N₁ N₂), fun n hn' i hi => ?_⟩
  obtain ⟨htn, hstn⟩ := tOfS_spec hT_nn (holdn n) (hJn n) (hσn n i hi)
  obtain ⟨ht, hst⟩ := tOfS_spec hT_nn hold hJ (hσ i hi)
  have h1 := hsn_lower n ((le_max_left _ _).trans hn')
    (tOfS lv (hn n) (t0n n) (cfn n) (σn n i)) ⟨(hJn n).t0_pos.le.trans htn.1, htn.2⟩
    (tOfS lv h t0 cf (σ i)) ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩
  rw [hstn] at h1
  have h2 : |σn n i - lv.s (hn n).F (tOfS lv h t0 cf (σ i))| ≤ δ * νm / 2 := by
    calc |σn n i - lv.s (hn n).F (tOfS lv h t0 cf (σ i))|
        = |(σn n i - σ i) + (lv.s h.F (tOfS lv h t0 cf (σ i)) - lv.s (hn n).F (tOfS lv h t0 cf (σ i)))| := by
          rw [hst]; ring_nf
      _ ≤ |σn n i - σ i| + |lv.s (hn n).F (tOfS lv h t0 cf (σ i)) - lv.s h.F (tOfS lv h t0 cf (σ i))| := by
          rw [abs_sub_comm (lv.s (hn n).F _)]; exact abs_add_le _ _
      _ ≤ δ * νm / 4 + δ * νm / 4 := add_le_add
          (hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') i hi)
          (hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') _ ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩)
      _ = δ * νm / 2 := by ring
  exact le_of_mul_le_mul_left (by linarith : (νm / 2) * _ ≤ (νm / 2) * δ) (by positivity)

/-- Uniform `C^0` convergence of `V0` along any uniformly convergent sequence of times in `[0, T]`. -/
theorem V0_unif_tendsto_of_time_seq {K : OldConsts} {τ c₁ CV : ℝ} {lv : Level}
    {hn : ℕ → StripInput} {h : StripInput}
    (hT_nn : 0 ≤ lv.T)
    (hadm : h.Admissible K τ c₁ CV lv)
    (hconv : StripInput.Tendsto lv τ hn h)
    {I : Set ℝ} {tn : ℕ → ℝ → ℝ} {t : ℝ → ℝ}
    (htn : ∀ n, ∀ i ∈ I, tn n i ∈ Icc 0 lv.T)
    (ht : ∀ i ∈ I, t i ∈ Icc 0 lv.T)
    (ht_conv : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |tn n i - t i| ≤ δ) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, ∀ p ∈ sqrSet (2 * lv.Rb),
      ‖(hn n).V0 (tn n i) p - h.V0 (t i) p‖ ≤ ε := by
  -- First get uniform continuity in time of `h.V0` on compact `Icc 0 lv.T` (uniformly in `p ∈ sqr (2 * lv.Rb)`)!
  have hV0_unif_t : ∀ ε > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      |t₁ - t₂| ≤ δ → ∀ p ∈ sqrSet (2 * lv.Rb), ‖h.V0 t₁ p - h.V0 t₂ p‖ ≤ ε := by
    intro ε hε
    have hex : ∀ s : ℝ, ∃ η > 0, s ∈ Icc 0 lv.T → ∀ t' ∈ Icc 0 lv.T, |t' - s| < η →
        ∀ p ∈ sqrSet (2 * lv.Rb), ‖h.V0 t' p - h.V0 s p‖ ≤ ε / 2 := fun s => by
      by_cases hs : s ∈ Icc 0 lv.T
      · obtain ⟨η, hη, hη_bd⟩ := hadm.V0.cont 0 s hs (ε / 2) (by positivity)
        refine ⟨η, hη, fun _ t' ht' hd p hp => ?_⟩
        have h1 := hη_bd t' ht' hd p hp
        have hle : ‖h.V0 t' p - h.V0 s p‖ ≤
            ‖iteratedFDerivWithin ℝ 0 (h.V0 t') (sqr (2 * lv.Rb)) p -
              iteratedFDerivWithin ℝ 0 (h.V0 s) (sqr (2 * lv.Rb)) p‖ := by
          have hv := ContinuousMultilinearMap.le_opNorm
            (iteratedFDerivWithin ℝ 0 (h.V0 t') (sqr (2 * lv.Rb)) p -
              iteratedFDerivWithin ℝ 0 (h.V0 s) (sqr (2 * lv.Rb)) p) Fin.elim0
          simpa [iteratedFDerivWithin_zero_apply] using hv
        exact hle.trans h1
      · exact ⟨1, one_pos, fun h' => absurd h' hs⟩
    choose η hη_pos hη_bd using hex
    have hcov : Icc 0 lv.T ⊆ ⋃ s ∈ Icc 0 lv.T, Metric.ball s (η s / 2) := fun s hs =>
      Set.mem_biUnion hs (Metric.mem_ball_self (by have := hη_pos s; positivity))
    obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun s _ => Metric.isOpen_ball) hcov
    let F : Finset ℝ := hF_fin.toFinset
    have hF_sub' : ∀ s ∈ F, s ∈ Icc 0 lv.T := fun s hs => hF_sub (hF_fin.mem_toFinset.1 hs)
    have hF_cov' : Icc 0 lv.T ⊆ ⋃ s ∈ F, Metric.ball s (η s / 2) := fun x hx => by
      obtain ⟨s, hs, hxb⟩ := Set.mem_iUnion₂.1 (hF_cov hx)
      exact Set.mem_iUnion₂.2 ⟨s, hF_fin.mem_toFinset.2 hs, hxb⟩
    have hF_ne : F.Nonempty := by
      rcases F.eq_empty_or_nonempty with h_empty | hne
      · exfalso; have := hF_cov' (left_mem_Icc.2 hT_nn); simp [h_empty] at this
      · exact hne
    set δ := (F.image (fun s => η s / 2)).min' (hF_ne.image _) / 2
    have hδ_pos : 0 < δ := by
      have hpos : ∀ x ∈ F.image (fun s => η s / 2), 0 < x := by
        intro x hx
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
        have := hη_pos s; positivity
      have := hpos _ (Finset.min'_mem _ (hF_ne.image _))
      positivity
    refine ⟨δ, hδ_pos, fun t₁ ht₁ t₂ ht₂ hd p hp => ?_⟩
    obtain ⟨s, hsF, hs_ball⟩ := Set.mem_iUnion₂.1 (hF_cov' ht₂)
    have hs_mem : s ∈ Icc 0 lv.T := hF_sub' s hsF
    have hηs : 2 * δ ≤ η s / 2 := by
      have h1 : (F.image (fun s => η s / 2)).min' (hF_ne.image _) ≤ η s / 2 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsF)
      dsimp only [δ]; linarith
    have ht₂s : |t₂ - s| < η s / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs_ball
    have ht₁s : |t₁ - s| < η s := by
      calc |t₁ - s| = |(t₁ - t₂) + (t₂ - s)| := by ring_nf
        _ ≤ |t₁ - t₂| + |t₂ - s| := abs_add_le _ _
        _ < δ + η s / 2 := by linarith
        _ ≤ η s := by linarith
    have h1 := hη_bd s hs_mem t₁ ht₁ ht₁s p hp
    have h2 := hη_bd s hs_mem t₂ ht₂ (by linarith [hη_pos s]) p hp
    calc ‖h.V0 t₁ p - h.V0 t₂ p‖ = ‖(h.V0 t₁ p - h.V0 s p) - (h.V0 t₂ p - h.V0 s p)‖ := by abel_nf
      _ ≤ ‖h.V0 t₁ p - h.V0 s p‖ + ‖h.V0 t₂ p - h.V0 s p‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := hV0_unif_t (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := ht_conv δ hδ
  obtain ⟨N₂, hN₂⟩ := hconv.2.2.1 0 (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn' i hi p hp => ?_⟩
  have h1 : ‖(hn n).V0 (tn n i) p - h.V0 (tn n i) p‖ ≤ ε / 2 := by
    have hbd := hN₂ n ((le_max_right _ _).trans hn') (tn n i) (htn n i hi) p hp
    have hv := ContinuousMultilinearMap.le_opNorm
      (iteratedFDerivWithin ℝ 0 ((hn n).V0 (tn n i)) (sqr (2 * lv.Rb)) p -
        iteratedFDerivWithin ℝ 0 (h.V0 (tn n i)) (sqr (2 * lv.Rb)) p) Fin.elim0
    simp only [Fin.prod_univ_zero, mul_one, sub_apply, iteratedFDerivWithin_zero_apply] at hv
    exact hv.trans hbd
  have h2 := hU (tn n i) (htn n i hi) (t i) (ht i hi) (hN₁ n ((le_max_left _ _).trans hn') i hi) p hp
  calc ‖(hn n).V0 (tn n i) p - h.V0 (t i) p‖
      = ‖((hn n).V0 (tn n i) p - h.V0 (tn n i) p) + (h.V0 (tn n i) p - h.V0 (t i) p)‖ := by abel_nf
    _ ≤ ‖(hn n).V0 (tn n i) p - h.V0 (tn n i) p‖ + ‖h.V0 (tn n i) p - h.V0 (t i) p‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-! ### 4. Concrete definitions of `Ve` and `Φ`, and proof of `(B5.1)` -/

/-- Concrete truncated early field `V^e` on `[0, t₀]` (`sqg.tex` l.2275). -/
def VeFun (ϱ : GevreyBump) (L1 : ℝ) (j : ℕ) (h : StripInput) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (truncField2D ϱ (level L1 j).Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) p,
   truncField2D ϱ (level L1 j).Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) p)

/-- Opaque-`Rb` wrapper around `perField2D` to avoid `npowRec` `maxRecDepth` on `(level L1 j).Rb`
(`lv.Q ^ 1000`). -/
def perField2DSafe (ϱ : GevreyBump) (Rb Λ₀ lam : ℝ) (N : ℕ) (Λ₂ : ℝ)
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if h : 0 < Rb ∧ 0 ≤ Λ₀ ∧ 0 < N ∧ ContinuousOn f (sqrSet (2 * Rb)) then
    perField2D ϱ h.1 h.2.1 h.2.2.2 lam h.2.2.1 Λ₂ p
  else 0

lemma perField2DSafe_eq (ϱ : GevreyBump) {Rb Λ₀ lam : ℝ} {N : ℕ} {Λ₂ : ℝ}
    {f : ℝ × ℝ → ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    (hf : ContinuousOn f (sqrSet (2 * Rb))) (p : ℝ × ℝ) :
    perField2DSafe ϱ Rb Λ₀ lam N Λ₂ f p = perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ p := by
  unfold perField2DSafe
  have hcond : 0 < Rb ∧ 0 ≤ Λ₀ ∧ 0 < N ∧ ContinuousOn f (sqrSet (2 * Rb)) := ⟨hRb, hΛ₀, hN, hf⟩
  exact dite_eq_left hcond

/-- Concrete periodized late field `Φ` on `[s₀, 0]` (`sqg.tex` l.2349–2350), extended by `0` outside
admissible `(h, s)`. -/
def PhiFun (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamf : ℝ) (L1 : ℝ) (j : ℕ)
    (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs)
    (h : StripInput) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if _hok : 1 ≤ L1 ∧ h ∈ 𝒦 ∧ s ∈ Icc (cf h).s0 0 ∧
      h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h) then
    let lv := level L1 j
    let t := tOfS lv h (t0 h) (cf h) s
    (lv.nu h.F t)⁻¹ •
      (perField2DSafe ϱ lv.Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).1) p,
       perField2DSafe ϱ lv.Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).2) p)
  else 0

/-- Helper: `PhiFun` unfolds cleanly when `h ∈ 𝒦` and `s ∈ Icc (cf h).s0 0`. -/
lemma PhiFun_eq {ϱ : GevreyBump} {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j : ℕ}
    {𝒦 : Set StripInput} {t0 : StripInput → ℝ} {cf : StripInput → Coeffs}
    {h : StripInput} {s : ℝ}
    (hL1 : 1 ≤ L1) (hh : h ∈ 𝒦) (hs : s ∈ Icc (cf h).s0 0)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h))
    (p : ℝ × ℝ) :
    PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf h s p =
      ((level L1 j).nu h.F (tOfS (level L1 j) h (t0 h) (cf h) s))⁻¹ •
        (perField2DSafe ϱ (level L1 j).Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j)
          (fun q => (h.V0 (tOfS (level L1 j) h (t0 h) (cf h) s) q).1) p,
         perField2DSafe ϱ (level L1 j).Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j)
          (fun q => (h.V0 (tOfS (level L1 j) h (t0 h) (cf h) s) q).2) p) := by
  unfold PhiFun
  have hcond : 1 ≤ L1 ∧ h ∈ 𝒦 ∧ s ∈ Icc (cf h).s0 0 ∧
      h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h) :=
    ⟨hL1, hh, hs, hadm, hJ⟩
  exact dite_eq_left hcond

/-- Part 1 of `(B5.1)`: all `VeFun` properties (`Ve_smooth`, `Ve_cont`, `Ve_bd`, half-error
`hearlyfield_half` on `[0, lv.T]`, `earlyfield`, and `Ve` convergence). -/
private theorem fieldInst_Ve (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (_hcr : 0 < cr) (hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 160000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Ve := VeFun ϱ L1 j
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h),
        ContDiff ℝ ∞ (Ve h t) ∧ ∀ p, Ve h t (-p) = -Ve h t p) ∧
      (∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ve h a.1) a.2) (Icc 0 (t0 h) ×ˢ univ)) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), FieldCmLe m (Ve h t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 lv.T, ∀ i ≤ m, ∀ p ∈ sqrSet (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ lv.Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1)
          (sqrSet (lv.Rb / 2)) p‖ ≤ (1 / 2) * exp (-lv.calM') ∧
        ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ lv.Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2)
          (sqrSet (lv.Rb / 2)) p‖ ≤ (1 / 2) * exp (-lv.calM')) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i (fun z => Ve h t z - h.V0 t z) (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM')) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ Icc (0 : ℝ) 1,
          FieldCmLe m (fun p => Ve (hn n) (u * t0 (hn n)) p - Ve h (u * t0 h) p) ε) := by
  -- Extract bump Gevrey constant `Cϱ > 0`
  obtain ⟨Cϱ₀, hϱ_gev₀⟩ := ϱ.gevrey
  set Cϱ : ℝ := max 1 Cϱ₀
  have hCϱ_pos : 0 < Cϱ := by positivity
  have hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
    fun n x => (hϱ_gev₀ n x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by
        have h0 := hϱ_gev₀ 0 0
        simp only [iteratedDeriv_zero, ϱ.one 0 (by norm_num), abs_one, Nat.factorial_zero, Nat.cast_one,
          one_pow, mul_one, zero_add, pow_one] at h0
        linarith) (le_max_right _ _) _) (sq_nonneg _))
  set Ctot : ℝ := cutGevreyConst Cϱ CV
  have hCtot_pos : 0 < Ctot := cutGevreyConst_pos Cϱ CV
  -- Collect all asymptotic thresholds in `L = Params.L L1 j` (since `L1 ≤ Params.L L1 j`)
  obtain ⟨Lm_sc, hLm_sc, hsc⟩ := slow_basic_scales
  set c_trunc : ℝ := (1 / exp 1) * √(π / Ctot)
  obtain ⟨Lm_tr, hLm_tr, htr⟩ := gevrey_trunc_exp c_trunc (by positivity)
  obtain ⟨Lm_Q1, hLm_Q1, hQ1⟩ := slow_const_le_Q
    (max (64 * (4 * π) ^ m * CV + (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) + 100)
      (max ((16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) * 16384 *
        (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * 2 + 100)
        (max (100 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 4 * π / lamlo + 100)
          (max ((√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) * (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) *
              (64 * CV) * 2 + 100)
            (max (20 * exp 1 * √(2 * Cϱ / lamlo) + 100)
              ((3000 * (m : ℝ) + 82005) + 100))))))
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / 100) (by norm_num) (by norm_num)
  set L₀ : ℝ := max 3 (max Lm_sc (max Lm_tr (max Lm_Q1 Lm_D1)))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  have hL_sc : Lm_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_tr : Lm_tr ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_Q1 : Lm_Q1 ≤ Params.L L1 j := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  have hRb_lv : Rb = (level L1 j).Rb := hRb_eq
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨M', hM'_eq⟩ : ∃ M' : ℝ, M' = lv.calM' := ⟨lv.calM', rfl⟩
  have hQ_pow_nat : ∀ k : ℕ, lv.Q ^ k = lv.Q ^ (k : ℝ) := fun k => (rpow_natCast lv.Q k).symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
    rw [hRb_eq]; unfold Level.Rb; rw [hQ_pow_nat 1000]; norm_num
  have hd_val : d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by
    rw [hd_eq]; unfold Level.d Level.calM; rw [hQ_pow_nat 10000]; norm_num
  have hcalM'_val : M' = lv.Q ^ (10001 : ℝ) := by
    rw [hM'_eq]; unfold Level.calM'; rw [hQ_pow_nat 10001]; norm_num
  have hRb_pos : 0 < Rb := by rw [hRb_val]; positivity
  have hd_pos : 0 < d := by rw [hd_val]; positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₂_pos : 0 < Lambda2 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hN_pos : 0 < slowN L1 j := Nat.ceil_pos.2 (rpow_pos_of_pos hD_pos _)
  have hN_pos_r : (0 : ℝ) < (slowN L1 j : ℝ) := Nat.cast_pos.2 hN_pos
  have hN_ge : lv.D ^ (6 / 5 : ℝ) ≤ (slowN L1 j : ℝ) := Nat.le_ceil _
  have hQ_big := hQ1 L1 j hL1 hj hL_Q1
  have hD_big1 := hD1 L1 j hL1 hj hL_D1
  have hbasic := hsc L1 j hL1 hj hL_sc
  have hD_15 : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD_big1
  have hD_ge_Q : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D := by
    have h1 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    linarith
  have hd_le_2Rb : d ≤ 2 * Rb := by
    rw [hd_val, hRb_val]
    have h1 : (1 : ℝ) ≤ 100 * lv.Q ^ (10000 : ℝ) := by
      have hq : (1 : ℝ) ≤ lv.Q ^ (10000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
      linarith only [hq]
    have h2 : lv.D / (100 * lv.Q ^ (10000 : ℝ)) ≤ lv.D := div_le_self hD_pos.le h1
    have h3 : (1 : ℝ) ≤ lv.Q ^ (1000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
    nlinarith only [h2, h3, hD_pos]
  have hd_ge_Q : lv.Q ≤ d := by
    rw [hd_val, le_div_iff₀ (by positivity : (0 : ℝ) < 100 * lv.Q ^ (10000 : ℝ))]
    have h1 : lv.Q * (100 * lv.Q ^ (10000 : ℝ)) = 100 * lv.Q ^ (10001 : ℝ) := by
      have hmul : lv.Q * lv.Q ^ (10000 : ℝ) = lv.Q ^ (10001 : ℝ) := by
        rw [show lv.Q * lv.Q ^ (10000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (10000 : ℝ) by rw [rpow_one],
          ← rpow_add hQ_pos]; norm_num
      calc lv.Q * (100 * lv.Q ^ (10000 : ℝ)) = 100 * (lv.Q * lv.Q ^ (10000 : ℝ)) := by ring
        _ = 100 * lv.Q ^ (10001 : ℝ) := by rw [hmul]
    rw [h1]
    have h2 : lv.Q ^ (10001 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    linarith only [h2, hD_ge_Q]
  have hRb_ge_Q : lv.Q ≤ Rb := by
    have h1 : lv.Q ≤ d := hd_ge_Q
    have h2 : d ≤ lv.D := by
      rw [hd_val]; exact div_le_self hD_pos.le (by
        have hq : (1 : ℝ) ≤ lv.Q ^ (10000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
        linarith only [hq])
    have h3 : lv.D ≤ Rb := by
      rw [hRb_val]
      have hq : (1 : ℝ) ≤ lv.Q ^ (1000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
      nlinarith only [hq, hD_pos]
    linarith only [h1, h2, h3]
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := by
    change lv.Q ^ (40000 : ℝ) / lv.D ≤ 1; rw [div_le_one hD_pos]
    calc lv.Q ^ (40000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      _ ≤ (1 / 100) * lv.D := hD_ge_Q
      _ ≤ lv.D := by linarith only [hD_pos]
  have hΛ₂_le1 : Lambda2 L1 j ≤ 1 := by
    change lv.Q ^ (70000 : ℝ) / lv.D ≤ 1; rw [div_le_one hD_pos]
    calc lv.Q ^ (70000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      _ ≤ (1 / 100) * lv.D := hD_ge_Q
      _ ≤ lv.D := by linarith only [hD_pos]
  have hΛ₀Rb : Lambda0 L1 j * Rb = lv.Q ^ (41000 : ℝ) := by
    rw [hRb_val]; unfold Lambda0
    change (lv.Q ^ (40000 : ℝ) / lv.D) * (lv.D * lv.Q ^ (1000 : ℝ)) = _
    field_simp [hD_pos.ne']
    rw [← rpow_add hQ_pos]; norm_num
  have hΛ₂Rb : Lambda2 L1 j * Rb = lv.Q ^ (71000 : ℝ) := by
    rw [hRb_eq, mul_comm]; exact Rb_mul_Lambda2_eq L1 j
  have hRb_div_N : Rb / (slowN L1 j : ℝ) ≤ 1 := by
    rw [hRb_val, div_le_one hN_pos_r]
    have hDsp : lv.D ^ (6 / 5 : ℝ) = lv.D * lv.D ^ (1 / 5 : ℝ) := by
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, rpow_add hD_pos, rpow_one]
    have hQ1000 : lv.Q ^ (1000 : ℝ) ≤ lv.D ^ (1 / 5 : ℝ) := by
      calc lv.Q ^ (1000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        _ ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD_15
        _ ≤ lv.D ^ (1 / 5 : ℝ) := by linarith [rpow_pos_of_pos hD_pos (1 / 5 : ℝ)]
    calc lv.D * lv.Q ^ (1000 : ℝ) ≤ lv.D * lv.D ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left hQ1000 hD_pos.le
      _ = lv.D ^ (6 / 5 : ℝ) := hDsp.symm
      _ ≤ (slowN L1 j : ℝ) := hN_ge
  -- Unpack `hQ_big` components
  have hQ_c1 : 64 * (4 * π) ^ m * CV + (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) + 100 ≤ lv.Q :=
    (le_max_left _ _).trans hQ_big
  have hQ_c2 : (16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) * 16384 *
      (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * 2 + 100 ≤ lv.Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQ_c3 : 100 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 4 * π / lamlo + 100 ≤ lv.Q :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQ_c4 : (√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) * (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) *
      (64 * CV) * 2 + 100 ≤ lv.Q :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQ_c5 : 20 * exp 1 * √(2 * Cϱ / lamlo) + 100 ≤ lv.Q :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQ_c6 : (3000 * (m : ℝ) + 82005) + 100 ≤ lv.Q :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hcalM'_eq : M' = calM' L1 j := by rw [hM'_eq]; exact (calM'_eq_pow L1 j).symm
  -- Helper: `lv.Q ^ A ≤ (1/2) * exp (9 * M')` whenever `A + 2 ≤ lv.Q` and `0 ≤ A`!
  have hQ_rpow_le_exp9 : ∀ A : ℝ, 0 ≤ A → A + 2 ≤ lv.Q → lv.Q ^ A ≤ (1 / 2) * exp (9 * M') := fun A hA hAQ => by
    have hlogQ : log lv.Q ≤ lv.Q := by linarith [Real.log_le_sub_one_of_pos hQ_pos]
    have hQ2 : lv.Q ^ 2 ≤ M' := by
      rw [hcalM'_val, hQ_pow_nat 2]
      exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hlog2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hexp_le : log 2 + A * log lv.Q ≤ 9 * M' := by
      have h1 : A * log lv.Q ≤ A * lv.Q := mul_le_mul_of_nonneg_left hlogQ hA
      have h2 : A * lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hAQ, hQ_pos]
      have hQ2_ge1 : (1 : ℝ) ≤ lv.Q ^ 2 := by nlinarith only [hQ_ge1]
      linarith only [hlog2, h1, h2, hQ2, hQ2_ge1]
    calc lv.Q ^ A = exp (A * log lv.Q) := by rw [rpow_def_of_pos hQ_pos, mul_comm]
      _ = (1 / 2) * exp (log 2 + A * log lv.Q) := by rw [exp_add, exp_log two_pos]; ring
      _ ≤ (1 / 2) * exp (9 * M') := mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp_le) (by norm_num)
  -- Helper A: `VeFun` difference in `C^m` from `C^0` difference of `V0`
  set C_Ve : ℝ := (√2) ^ m * (4 * Lambda0 L1 j ^ 2) * (max 1 (2 * π * √2 * Lambda0 L1 j)) ^ m * (16 * Rb ^ 2) + 1
  have hCVe_pos : 0 < C_Ve := by positivity
  have hVe_diff_cm : ∀ {h₁ h₂ : StripInput} {t₁ t₂ δ : ℝ},
      h₁ ∈ 𝒦 → h₂ ∈ 𝒦 → t₁ ∈ Icc 0 lv.T → t₂ ∈ Icc 0 lv.T → 0 ≤ δ →
      (∀ p ∈ sqrSet (2 * Rb), ‖h₁.V0 t₁ p - h₂.V0 t₂ p‖ ≤ δ) →
      FieldCmLe m (fun p => VeFun ϱ L1 j h₁ t₁ p - VeFun ϱ L1 j h₂ t₂ p) (C_Ve * δ) := by
    intro h₁ h₂ t₁ t₂ δ hh₁ hh₂ ht₁ ht₂ hδ hsup
    have hc1 := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 h₁ hh₁).1.V0) ht₁
    have hc2 := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 h₂ hh₂).1.V0) ht₂
    have hsup1 : ∀ p ∈ sqrSet (2 * Rb), |(h₁.V0 t₁ p).1 - (h₂.V0 t₂ p).1| ≤ δ := fun p hp => by
      have h := hsup p hp; rw [Prod.norm_def, max_le_iff] at h; simpa [Real.norm_eq_abs] using h.1
    have hsup2 : ∀ p ∈ sqrSet (2 * Rb), |(h₁.V0 t₁ p).2 - (h₂.V0 t₂ p).2| ≤ δ := fun p hp => by
      have h := hsup p hp; rw [Prod.norm_def, max_le_iff] at h; simpa [Real.norm_eq_abs] using h.2
    have hsub1 : (fun p => (VeFun ϱ L1 j h₁ t₁ p - VeFun ϱ L1 j h₂ t₂ p).1) =
        truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h₁.V0 t₁ q).1 - (h₂.V0 t₂ q).1) := by
      ext p; unfold VeFun; rw [← hRb_lv]
      exact truncField2D_sub ϱ hRb_pos hΛ₀_pos.le hc1.1.1.continuousOn hc2.1.1.continuousOn p
    have hsub2 : (fun p => (VeFun ϱ L1 j h₁ t₁ p - VeFun ϱ L1 j h₂ t₂ p).2) =
        truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h₁.V0 t₁ q).2 - (h₂.V0 t₂ q).2) := by
      ext p; unfold VeFun; rw [← hRb_lv]
      exact truncField2D_sub ϱ hRb_pos hΛ₀_pos.le hc1.1.2.continuousOn hc2.1.2.continuousOn p
    have hb1 := truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le hδ
      (hc1.1.1.continuousOn.sub hc2.1.1.continuousOn) hsup1
    have hb2 := truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le hδ
      (hc1.1.2.continuousOn.sub hc2.1.2.continuousOn) hsup2
    have hbd_k : ∀ k ≤ m,
        (√2) ^ k * (4 * Lambda0 L1 j ^ 2) * (2 * π * √2 * Lambda0 L1 j) ^ k * (16 * Rb ^ 2 * δ) ≤
        C_Ve * δ := fun k hk => by
      have hsq2 : (√2) ^ k ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hk
      have hmul : (2 * π * √2 * Lambda0 L1 j) ^ k ≤ (max 1 (2 * π * √2 * Lambda0 L1 j)) ^ m :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans
          (pow_le_pow_right₀ (le_max_left _ _) hk)
      have hcoef : (√2) ^ k * (4 * Lambda0 L1 j ^ 2) * (2 * π * √2 * Lambda0 L1 j) ^ k * (16 * Rb ^ 2) ≤ C_Ve := by
        dsimp only [C_Ve]
        have := mul_le_mul (mul_le_mul_of_nonneg_right hsq2 (by positivity : 0 ≤ 4 * Lambda0 L1 j ^ 2))
          hmul (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 16 * Rb ^ 2)
        linarith
      calc _ = ((√2) ^ k * (4 * Lambda0 L1 j ^ 2) * (2 * π * √2 * Lambda0 L1 j) ^ k * (16 * Rb ^ 2)) * δ := by ring
        _ ≤ C_Ve * δ := mul_le_mul_of_nonneg_right hcoef hδ
    change FieldCmLe m (fun p => ((VeFun ϱ L1 j h₁ t₁ p - VeFun ϱ L1 j h₂ t₂ p).1,
      (VeFun ϱ L1 j h₁ t₁ p - VeFun ϱ L1 j h₂ t₂ p).2)) (C_Ve * δ)
    exact fieldCmLe_of_components
      (by rw [hsub1]; exact hb1.1.of_le (by simp))
      (by rw [hsub2]; exact hb2.1.of_le (by simp))
      (fun k hk q => by rw [hsub1]; exact (hb1.2 k q).trans (hbd_k k hk))
      (fun k hk q => by rw [hsub2]; exact (hb2.2 k q).trans (hbd_k k hk))
  -- (1) `Ve_smooth` (for all `t ∈ Icc 0 lv.T`, hence `Icc 0 (t0 h)`)
  have hVe_smooth_all : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 lv.T,
      ContDiff ℝ ∞ (VeFun ϱ L1 j h t) ∧ ∀ p, VeFun ϱ L1 j h t (-p) = -VeFun ϱ L1 j h t p := by
    intro h hh t ht
    have hcomp := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 h hh).1.V0) ht
    have hsm1 := (truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le
      (by positivity) hcomp.1.1.continuousOn hcomp.2.2.2.1).1
    have hsm2 := (truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le
      (by positivity) hcomp.1.2.continuousOn hcomp.2.2.2.2).1
    unfold VeFun; rw [← hRb_lv]
    refine ⟨hsm1.prodMk hsm2, fun p => Prod.ext ?_ ?_⟩
    · exact truncField2D_odd ϱ hRb_pos hcomp.1.1.continuousOn hcomp.2.1.1 p
    · exact truncField2D_odd ϱ hRb_pos hcomp.1.2.continuousOn hcomp.2.1.2 p
  have hVe_smooth : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h),
      ContDiff ℝ ∞ (VeFun ϱ L1 j h t) ∧ ∀ p, VeFun ϱ L1 j h t (-p) = -VeFun ϱ L1 j h t p :=
    fun h hh t ht => hVe_smooth_all h hh t ⟨ht.1, ht.2.trans (h𝒦 h hh).2.t0_lt.le⟩
  -- (2) `Ve_cont`
  have hVe_cont : ∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
      (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (VeFun ϱ L1 j h a.1) a.2) (Icc 0 (t0 h) ×ˢ univ) := by
    intro h hh i hi
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    apply continuousOn_iteratedFDeriv_of_unif_cont
    · intro t ht; exact (hVe_smooth h hh t ht).1.of_le (by simp)
    · intro t₀ ht₀ ε hε
      obtain ⟨η, hη, hη_bd⟩ := hadm.V0.cont 0 t₀ ⟨ht₀.1, ht₀.2.trans hJ.t0_lt.le⟩ (ε / C_Ve) (by positivity)
      refine ⟨η, hη, fun t ht hd p => ?_⟩
      have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans hJ.t0_lt.le⟩
      have ht₀T : t₀ ∈ Icc 0 lv.T := ⟨ht₀.1, ht₀.2.trans hJ.t0_lt.le⟩
      have hcd_t : ContDiff ℝ i (VeFun ϱ L1 j h t) := (hVe_smooth h hh t ht).1.of_le (by simp)
      have hcd_t₀ : ContDiff ℝ i (VeFun ϱ L1 j h t₀) := (hVe_smooth h hh t₀ ht₀).1.of_le (by simp)
      have hsub_ifd : iteratedFDeriv ℝ i (VeFun ϱ L1 j h t) p - iteratedFDeriv ℝ i (VeFun ϱ L1 j h t₀) p =
          iteratedFDeriv ℝ i (fun q => VeFun ϱ L1 j h t q - VeFun ϱ L1 j h t₀ q) p :=
        (congrFun (iteratedFDeriv_sub hcd_t hcd_t₀) p).symm
      rw [hsub_ifd]
      have hsup : ∀ q ∈ sqrSet (2 * Rb), ‖h.V0 t q - h.V0 t₀ q‖ ≤ ε / C_Ve := fun q hq => by
        rw [hRb_eq] at hq
        have hbd := hη_bd t htT hd q hq
        have hv := ContinuousMultilinearMap.le_opNorm
          (iteratedFDerivWithin ℝ 0 (h.V0 t) (sqr (2 * lv.Rb)) q -
            iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) q) Fin.elim0
        simp only [Fin.prod_univ_zero, mul_one, sub_apply, iteratedFDerivWithin_zero_apply] at hv
        exact hv.trans hbd
      have hcm := hVe_diff_cm hh hh htT ht₀T (by positivity) hsup
      have h1 := hcm.2 i hi p
      rwa [mul_div_cancel₀ _ hCVe_pos.ne'] at h1
  -- (3) `Ve_bd`
  have hVe_bd : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), FieldCmLe m (VeFun ϱ L1 j h t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ)) := by
    intro h hh t ht
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans hJ.t0_lt.le⟩
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    set M := (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV
    have hM_nn : 0 ≤ M := by positivity
    have hb1 := truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le hM_nn hc.1.1.continuousOn hc.2.2.2.1
    have hb2 := truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le hM_nn hc.1.2.continuousOn hc.2.2.2.2
    have hbd_k : ∀ k ≤ m,
        (√2) ^ k * (4 * Lambda0 L1 j ^ 2) * (2 * π * √2 * Lambda0 L1 j) ^ k * (16 * Rb ^ 2 * M) ≤
        lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) := fun k hk => by
      have h1 : (√2) ^ k * (2 * π * √2 * Lambda0 L1 j) ^ k = (4 * π * Lambda0 L1 j) ^ k := by
        rw [← mul_pow]
        refine congrArg (· ^ k) ?_
        calc √2 * (2 * π * √2 * Lambda0 L1 j) = 2 * π * (√2 * √2) * Lambda0 L1 j := by ring
          _ = 4 * π * Lambda0 L1 j := by rw [Real.mul_self_sqrt (by norm_num)]; ring
      have h2 : (4 * π * Lambda0 L1 j) ^ k ≤ (4 * π) ^ m := by
        have h4pi : 1 ≤ 4 * π := by linarith [Real.pi_gt_three]
        calc (4 * π * Lambda0 L1 j) ^ k ≤ (4 * π * 1) ^ k :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hΛ₀_le1 (by positivity)) k
          _ = (4 * π) ^ k := by rw [mul_one]
          _ ≤ (4 * π) ^ m := pow_le_pow_right₀ h4pi hk
      have hconst : 64 * (4 * π) ^ m * CV ≤ lv.Q := by
        have hpos2 : 0 ≤ (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) := by positivity
        linarith
      have hQ82 : lv.Q * (Lambda0 L1 j * Rb) ^ 2 ≤ lv.Q ^ Cm := by
        rw [hΛ₀Rb, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le]
        have hmul : lv.Q * lv.Q ^ ((41000 : ℝ) * (2 : ℕ)) = lv.Q ^ (82001 : ℝ) := by
          rw [show lv.Q * lv.Q ^ ((41000 : ℝ) * (2 : ℕ)) = lv.Q ^ (1 : ℝ) * lv.Q ^ ((41000 : ℝ) * (2 : ℕ)) by rw [rpow_one],
            ← rpow_add hQ_pos]; norm_num
        rw [hmul]
        exact rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith only [hCm])
      calc (√2) ^ k * (4 * Lambda0 L1 j ^ 2) * (2 * π * √2 * Lambda0 L1 j) ^ k * (16 * Rb ^ 2 * M)
          = 64 * ((√2) ^ k * (2 * π * √2 * Lambda0 L1 j) ^ k) * CV * (Lambda0 L1 j * Rb) ^ 2 / lv.D ^ (9 / 10 : ℝ) := by
            dsimp only [M]; ring
        _ ≤ (64 * (4 * π) ^ m * CV) * (Lambda0 L1 j * Rb) ^ 2 / lv.D ^ (9 / 10 : ℝ) := by
            rw [h1]
            refine div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos hD_pos _).le
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 64)) hCV.le
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ ≤ lv.Q * (Lambda0 L1 j * Rb) ^ 2 / lv.D ^ (9 / 10 : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (sq_nonneg _)) (rpow_pos_of_pos hD_pos _).le
        _ ≤ lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) :=
            div_le_div_of_nonneg_right hQ82 (rpow_pos_of_pos hD_pos _).le
    unfold VeFun; rw [← hRb_lv]
    exact fieldCmLe_of_components (hb1.1.of_le (by simp)) (hb2.1.of_le (by simp))
      (fun k hk q => (hb1.2 k q).trans (hbd_k k hk)) (fun k hk q => (hb2.2 k q).trans (hbd_k k hk))
  -- (4) `earlyfield` (proved for ALL `t ∈ Icc 0 lv.T` with `(1/2) * exp (-lv.calM')` so `latefield` reuses it!)
  have hearlyfield_half : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 lv.T, ∀ i ≤ m, ∀ p ∈ sqrSet (Rb / 2),
      ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1)
        (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') ∧
      ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2)
        (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') := by
    intro h hh t ht i hi p hp
    have hV0_Rd : GevreyField lv.T (2 * Rb) ((lv.D ^ (9 / 10 : ℝ))⁻¹) CV d h.V0 := by
      rw [hRb_eq, hd_eq]; exact (h𝒦 h hh).1.V0
    have hc := gevreyField_comp_props (by positivity) hV0_Rd ht
    set size := (lv.D ^ (9 / 10 : ℝ))⁻¹
    have hsize : 0 ≤ size := by positivity
    have htr1 := truncField2D_gevrey_cm_and_err ϱ hRb_pos hsize hCV hd_pos hd_le_2Rb hCϱ_pos hΛ₀_pos.le
      hϱ_gev hc.1.1 hc.2.2.1.1 i
    have htr2 := truncField2D_gevrey_cm_and_err ϱ hRb_pos hsize hCV hd_pos hd_le_2Rb hCϱ_pos hΛ₀_pos.le
      hϱ_gev hc.1.2 hc.2.2.1.2 i
    set α : ℝ := (2 / exp 1) * √(π * d / Ctot)
    have hα_pos : 0 < α := by positivity
    -- Show `α / 4 ≥ 1` (since `π * d / Ctot ≥ 4 * exp 2`)
    have hα4_ge1 : 1 ≤ α / 4 := by
      have hd_big : 4 * exp 2 * Ctot / π ≤ d := by
        have h1 : 4 * exp 2 * Ctot / π ≤ lv.Q := by linarith [show (0 : ℝ) ≤ 100 * Cϱ * exp 2 / lamlo + 4 * π / lamlo + 100 by positivity]
        exact h1.trans hd_ge_Q
      have hsq : 4 * exp 2 ≤ π * d / Ctot := by
        rw [le_div_iff₀ hCtot_pos]
        have := (div_le_iff₀ pi_pos).1 hd_big
        linarith
      have hrt : 2 * exp 1 ≤ √(π * d / Ctot) := by
        calc 2 * exp 1 = √((2 * exp 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ = √(4 * exp 2) := congrArg Real.sqrt (by rw [mul_pow, ← exp_natCast_mul]; norm_num)
          _ ≤ √(π * d / Ctot) := Real.sqrt_le_sqrt hsq
      dsimp only [α]
      have he1 : 0 < exp 1 := exp_pos 1
      have : 4 ≤ (2 / exp 1) * √(π * d / Ctot) := by
        calc (4 : ℝ) = (2 / exp 1) * (2 * exp 1) := by field_simp [he1.ne']; ring
          _ ≤ (2 / exp 1) * √(π * d / Ctot) := mul_le_mul_of_nonneg_left hrt (by positivity)
      linarith
    -- Show `exp (-(α / 2) * √(Lambda0 L1 j)) ≤ exp (-10 * M')`
    have hexp_tr : exp (-(α / 2) * √(Lambda0 L1 j)) ≤ exp (-10 * M') := by
      have heq : -(α / 2) * √(Lambda0 L1 j) = -c_trunc * √(d * Lambda0 L1 j) := by
        dsimp only [α, c_trunc]
        have h1 : √(π * d / Ctot) = √(π / Ctot) * √d := by
          rw [show π * d / Ctot = (π / Ctot) * d by ring, Real.sqrt_mul (by positivity)]
        rw [h1, Real.sqrt_mul hd_pos.le]; ring
      rw [heq, hd_eq, hcalM'_eq]
      exact htr L1 j hL1 hj hL_tr
    -- Show `K_int ≤ lv.Q ^ (22001 : ℝ)`
    have hK_le : (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π * √2) ^ i *
        (((Nat.factorial (2 * i) : ℝ) / (α / 4) ^ (2 * i)) * (16384 / α ^ 4)) ≤ lv.Q ^ (22001 : ℝ) := by
      have hsize_le1 : size ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow hD_ge1 (by norm_num))
      have hα_pow4 : α ^ 4 = (16 / exp 4) * (π / Ctot) ^ 2 * d ^ 2 := by
        have hrt4 : (√(π * d / Ctot)) ^ 4 = (π * d / Ctot) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
        have he4 : (exp 1) ^ 4 = exp 4 := by rw [← exp_natCast_mul]; norm_num
        dsimp only [α]
        rw [mul_pow, div_pow, hrt4, he4]
        ring
      have hRb_div_d : Rb ^ 2 / d ^ 2 = 100 ^ 2 * lv.Q ^ (22000 : ℝ) := by
        rw [hRb_val, hd_val]
        have hQne : lv.Q ^ (10000 : ℝ) ≠ 0 := (rpow_pos_of_pos hQ_pos _).ne'
        have hDne : lv.D ≠ 0 := hD_pos.ne'
        have hmul : (lv.Q ^ (1000 : ℝ)) ^ 2 * (lv.Q ^ (10000 : ℝ)) ^ 2 = lv.Q ^ (22000 : ℝ) := by
          rw [← rpow_natCast (lv.Q ^ (1000 : ℝ)) 2, ← rpow_natCast (lv.Q ^ (10000 : ℝ)) 2,
            ← rpow_mul hQ_pos.le, ← rpow_mul hQ_pos.le, ← rpow_add hQ_pos]
          norm_num
        calc (lv.D * lv.Q ^ (1000 : ℝ)) ^ 2 / (lv.D / (100 * lv.Q ^ (10000 : ℝ))) ^ 2
            = 100 ^ 2 * ((lv.Q ^ (1000 : ℝ)) ^ 2 * (lv.Q ^ (10000 : ℝ)) ^ 2) := by
              field_simp [hDne, hQne]
          _ = 100 ^ 2 * lv.Q ^ (22000 : ℝ) := by rw [hmul]
      have hRb_α4 : Rb ^ 2 / α ^ 4 = (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * lv.Q ^ (22000 : ℝ) := by
        rw [hα_pow4]
        have h1 : Rb ^ 2 / ((16 / exp 4) * (π / Ctot) ^ 2 * d ^ 2) =
            (exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * (Rb ^ 2 / d ^ 2) := by
          field_simp [pi_pos.ne', hCtot_pos.ne', (exp_pos 4).ne', hd_pos.ne']
        rw [h1, hRb_div_d]; ring
      have hfac_le : (Nat.factorial (2 * i) : ℝ) / (α / 4) ^ (2 * i) ≤ (Nat.factorial (2 * m) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (α / 4) ^ (2 * i) := one_le_pow₀ hα4_ge1
        exact (div_le_self (by positivity) h1).trans (by exact_mod_cast Nat.factorial_le (by omega))
      have hrt2 : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
      have h2pi_le : (2 * π * √2) ^ i ≤ (2 * π * √2) ^ m := by
        have h1 : 1 ≤ 2 * π * √2 := by nlinarith only [Real.pi_gt_three, hrt2]
        exact pow_le_pow_right₀ h1 hi
      have hconst_le : (16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) * 16384 *
          (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) ≤ lv.Q := by
        linarith [show (0 : ℝ) ≤ (16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) * 16384 *
          (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) by positivity]
      have hrewrite : (16 * Rb ^ 2 * size * Ctot * exp 2) * (2 * π * √2) ^ i *
          (((Nat.factorial (2 * i) : ℝ) / (α / 4) ^ (2 * i)) * (16384 / α ^ 4)) =
          size * ((16 * Ctot * exp 2) * (2 * π * √2) ^ i * ((Nat.factorial (2 * i) : ℝ) / (α / 4) ^ (2 * i)) *
            16384 * (Rb ^ 2 / α ^ 4)) := by ring
      rw [hrewrite, hRb_α4]
      calc size * ((16 * Ctot * exp 2) * (2 * π * √2) ^ i * ((Nat.factorial (2 * i) : ℝ) / (α / 4) ^ (2 * i)) *
              16384 * ((100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * lv.Q ^ (22000 : ℝ)))
          ≤ 1 * ((16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) *
              16384 * ((100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2)) * lv.Q ^ (22000 : ℝ))) := by
            refine mul_le_mul hsize_le1 ?_ (by positivity) zero_le_one
            have h1 := mul_le_mul_of_nonneg_left h2pi_le (by positivity : 0 ≤ 16 * Ctot * exp 2)
            have h2 := mul_le_mul h1 hfac_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by norm_num)) (by positivity)
        _ = ((16 * Ctot * exp 2) * (2 * π * √2) ^ m * (Nat.factorial (2 * m) : ℝ) * 16384 *
              (100 ^ 2 * exp 4 * Ctot ^ 2 / (16 * π ^ 2))) * lv.Q ^ (22000 : ℝ) := by ring
        _ ≤ lv.Q * lv.Q ^ (22000 : ℝ) := mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = lv.Q ^ (22001 : ℝ) := by
            rw [show lv.Q * lv.Q ^ (22000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (22000 : ℝ) by rw [rpow_one],
              ← rpow_add hQ_pos]; norm_num
    have hfinal : lv.Q ^ (22001 : ℝ) * exp (-10 * M') ≤ (1 / 2) * exp (-M') := by
      have h1 := hQ_rpow_le_exp9 22001 (by norm_num) (by linarith only [hQ_c6, show (0 : ℝ) ≤ 3000 * (m : ℝ) by positivity])
      calc lv.Q ^ (22001 : ℝ) * exp (-10 * M')
          ≤ ((1 / 2) * exp (9 * M')) * exp (-10 * M') :=
            mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ = (1 / 2) * exp (-M') := by
            rw [mul_assoc, ← exp_add]
            exact congrArg (fun x => (1 / 2) * exp x) (by ring)
    exact ⟨(htr1.2.2 p hp).trans ((mul_le_mul hK_le hexp_tr (exp_pos _).le (by positivity)).trans hfinal),
      (htr2.2.2 p hp).trans ((mul_le_mul hK_le hexp_tr (exp_pos _).le (by positivity)).trans hfinal)⟩
  have hearlyfield : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
      ‖iteratedFDerivWithin ℝ i (fun z => VeFun ϱ L1 j h t z - h.V0 t z) (sqr (lv.Rb / 2)) p‖ ≤
        exp (-lv.calM') := by
    intro h hh t ht i hi p hp
    rw [sqr_eq_sqrSet, ← hRb_eq] at hp ⊢
    rw [← hM'_eq]
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans (h𝒦 h hh).2.t0_lt.le⟩
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 h hh).1.V0) htT
    have hsm := (hVe_smooth h hh t ht).1
    have hsub_sqr : sqrSet (Rb / 2) ⊆ sqrSet (2 * Rb) := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h1 := hearlyfield_half h hh t htT i hi p hp
    have hfun_eq : (fun z => VeFun ϱ L1 j h t z - h.V0 t z) =
        fun z => (truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1,
                  truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2) := by
      ext z <;> simp [VeFun, hRb_lv]
    rw [hfun_eq]
    have hcd1 : ContDiffOn ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1) (sqrSet (Rb / 2)) := by
      have h1_cd : ContDiffOn ℝ i (fun z => (VeFun ϱ L1 j h t z).1 - (h.V0 t z).1) (sqrSet (Rb / 2)) :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hsm |>.contDiffOn.sub (hc.1.1.mono hsub_sqr)).of_le (by simp)
      refine h1_cd.congr fun z _ => by simp [VeFun, hRb_lv]
    have hcd2 : ContDiffOn ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2) (sqrSet (Rb / 2)) := by
      have h2_cd : ContDiffOn ℝ i (fun z => (VeFun ϱ L1 j h t z).2 - (h.V0 t z).2) (sqrSet (Rb / 2)) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hsm |>.contDiffOn.sub (hc.1.2.mono hsub_sqr)).of_le (by simp)
      refine h2_cd.congr fun z _ => by simp [VeFun, hRb_lv]
    have hprod := iteratedFDerivWithin_prod_norm_le (uniqueDiffOn_sqrSet (by positivity)) hp hcd1 hcd2
      (by positivity) h1.1 h1.2
    exact hprod.trans (by linarith only [exp_pos (-M')])
  have hVe_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u ∈ Icc (0 : ℝ) 1,
        FieldCmLe m (fun p => VeFun ϱ L1 j (hn n) (u * t0 (hn n)) p - VeFun ϱ L1 j h (u * t0 h) p) ε := by
    intro hn h hhn hh hconv ε hε
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam_lo
    obtain ⟨ht0_tend, _, _⟩ := joint_continuous lv (lt_of_lt_of_le zero_lt_one level_H_ge_one)
      lamf τ cr Cr hlamf_pos hτ K hn h (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
      (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old
      (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv
    have ht_conv : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ u ∈ Icc (0 : ℝ) 1, |u * t0 (hn n) - u * t0 h| ≤ δ := by
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht0_tend δ hδ
      refine ⟨N, fun n hn' u hu => ?_⟩
      rw [← mul_sub, abs_mul, abs_of_nonneg hu.1]
      have h1 : |t0 (hn n) - t0 h| < δ := by simpa [Real.dist_eq] using hN n hn'
      exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by linarith only [h1, hδ])
    obtain ⟨N, hN⟩ := V0_unif_tendsto_of_time_seq hT_nn hadm hconv
      (I := Icc (0 : ℝ) 1) (tn := fun n u => u * t0 (hn n)) (t := fun u => u * t0 h)
      (fun n u hu => ⟨mul_nonneg hu.1 (h𝒦 (hn n) (hhn n)).2.t0_pos.le,
        (mul_le_of_le_one_left (h𝒦 (hn n) (hhn n)).2.t0_pos.le hu.2).trans (h𝒦 (hn n) (hhn n)).2.t0_lt.le⟩)
      (fun u hu => ⟨mul_nonneg hu.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hu.2).trans hJ.t0_lt.le⟩)
      ht_conv (ε / C_Ve) (by positivity)
    refine ⟨N, fun n hn' u hu => ?_⟩
    have hcm := hVe_diff_cm (hhn n) hh
      ⟨mul_nonneg hu.1 (h𝒦 (hn n) (hhn n)).2.t0_pos.le,
        (mul_le_of_le_one_left (h𝒦 (hn n) (hhn n)).2.t0_pos.le hu.2).trans (h𝒦 (hn n) (hhn n)).2.t0_lt.le⟩
      ⟨mul_nonneg hu.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hu.2).trans hJ.t0_lt.le⟩
      (by positivity) (fun p hp => hN n hn' u hu p (hRb_eq ▸ hp))
    rwa [mul_div_cancel₀ _ hCVe_pos.ne'] at hcm
  exact ⟨hVe_smooth, hVe_cont, hVe_bd,
    fun h hh t ht i hi p hp => by
      rw [← hRb_eq] at hp ⊢; rw [← hM'_eq]; exact hearlyfield_half h hh t ht i hi p hp,
    hearlyfield, hVe_tendsto⟩

/-- Part 2 of `(B5.1)`: `Φ_smooth`, `Φ_cont`, `Φ_bd`, and `Φ` convergence. -/
private theorem fieldInst_Phi_main (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 160000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
      (∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0,
        ContDiff ℝ ∞ (Φ h s) ∧ PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (Φ h s) ∧
          ∀ p, Φ h s (-p) = -Φ h s p) ∧
      (∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Φ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ)) ∧
      (∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0, FieldCmLe m (Φ h s) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
          (∀ u ∈ Icc (0 : ℝ) 1,
            FieldCmLe m (fun p => Φ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) u) p -
              Φ h (timeI (cf h).s0 (lv.se lamf) u) p) ε) ∧
          (∀ s ∈ Icc (lv.se lamf) 0, FieldCmLe m (fun p => Φ (hn n) s p - Φ h s p) ε)) := by
  obtain ⟨Lm_Q1, hLm_Q1, hQ1⟩ := slow_const_le_Q
    (64 * (4 * π) ^ m * CV + (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) + 100)
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / 100) (by norm_num) (by norm_num)
  set L₀ : ℝ := max 3 (max Lm_Q1 Lm_D1)
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  have hL_Q1 : Lm_Q1 ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  have hRb_lv : Rb = (level L1 j).Rb := hRb_eq
  have hQ_pow_nat : ∀ k : ℕ, lv.Q ^ k = lv.Q ^ (k : ℝ) := fun k => (rpow_natCast lv.Q k).symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
    rw [hRb_eq]; unfold Level.Rb; rw [hQ_pow_nat 1000]; norm_num
  have hRb_pos : 0 < Rb := by rw [hRb_val]; positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₂_pos : 0 < Lambda2 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hN_pos : 0 < slowN L1 j := Nat.ceil_pos.2 (rpow_pos_of_pos hD_pos _)
  have hN_pos_r : (0 : ℝ) < (slowN L1 j : ℝ) := Nat.cast_pos.2 hN_pos
  have hN_ge : lv.D ^ (6 / 5 : ℝ) ≤ (slowN L1 j : ℝ) := Nat.le_ceil _
  have hQ_c1 : 64 * (4 * π) ^ m * CV + (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) + 100 ≤ lv.Q :=
    hQ1 L1 j hL1 hj hL_Q1
  have hD_15 : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD1 L1 j hL1 hj hL_D1
  have hD_ge_Q : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D := by
    have h1 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    linarith only [hD_15, h1]
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := by
    change lv.Q ^ (40000 : ℝ) / lv.D ≤ 1; rw [div_le_one hD_pos]
    calc lv.Q ^ (40000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      _ ≤ (1 / 100) * lv.D := hD_ge_Q
      _ ≤ lv.D := by linarith only [hD_pos]
  have hΛ₂_le1 : Lambda2 L1 j ≤ 1 := by
    change lv.Q ^ (70000 : ℝ) / lv.D ≤ 1; rw [div_le_one hD_pos]
    calc lv.Q ^ (70000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      _ ≤ (1 / 100) * lv.D := hD_ge_Q
      _ ≤ lv.D := by linarith only [hD_pos]
  have hΛ₀Rb : Lambda0 L1 j * Rb = lv.Q ^ (41000 : ℝ) := by
    rw [hRb_val]; unfold Lambda0
    change (lv.Q ^ (40000 : ℝ) / lv.D) * (lv.D * lv.Q ^ (1000 : ℝ)) = _
    field_simp [hD_pos.ne']
    rw [← rpow_add hQ_pos]; norm_num
  have hΛ₂Rb : Lambda2 L1 j * Rb = lv.Q ^ (71000 : ℝ) := by
    rw [hRb_eq, mul_comm]; exact Rb_mul_Lambda2_eq L1 j
  have hRb_div_N : Rb / (slowN L1 j : ℝ) ≤ 1 := by
    rw [hRb_val, div_le_one hN_pos_r]
    have hDsp : lv.D ^ (6 / 5 : ℝ) = lv.D * lv.D ^ (1 / 5 : ℝ) := by
      rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num, rpow_add hD_pos, rpow_one]
    have hQ1000 : lv.Q ^ (1000 : ℝ) ≤ lv.D ^ (1 / 5 : ℝ) := by
      calc lv.Q ^ (1000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        _ ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD_15
        _ ≤ lv.D ^ (1 / 5 : ℝ) := by linarith [rpow_pos_of_pos hD_pos (1 / 5 : ℝ)]
    calc lv.D * lv.Q ^ (1000 : ℝ) ≤ lv.D * lv.D ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_left hQ1000 hD_pos.le
      _ = lv.D ^ (6 / 5 : ℝ) := hDsp.symm
      _ ≤ (slowN L1 j : ℝ) := hN_ge
  -- (5) `Φ_smooth`
  set Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
  have hΦ_smooth : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0,
      ContDiff ℝ ∞ (Φ h s) ∧ PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (Φ h s) ∧
        ∀ p, Φ h s (-p) = -Φ h s p := by
    intro h hh s hs
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hlam_bd := (joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ).1 s hs
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    set t := tOfS lv h (t0 h) (cf h) s
    have ht_spec := (tOfS_spec hT_nn hadm.old hJ hs).1
    have htT : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_spec.1, ht_spec.2⟩
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    have hΦ_eq : Φ h s = (lv.nu h.F t)⁻¹ • fun p =>
        (perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) p,
         perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) p) := by
      ext p
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh hs hadm hJ p, ← hRb_lv]
        simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.1.continuousOn p]
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh hs hadm hJ p, ← hRb_lv]
        simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.2.continuousOn p]
    have hp1 := perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.1.continuousOn
    have hp2 := perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.2.continuousOn
    rw [hΦ_eq]
    refine ⟨contDiff_const.smul (hp1.1.prodMk hp2.1), fun q => ?_, fun p => ?_⟩
    · simp only [Pi.smul_apply]
      change (lv.nu h.F t)⁻¹ •
        (perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) (q.1 + 2 * π * (slowN L1 j : ℝ), q.2),
         perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) (q.1 + 2 * π * (slowN L1 j : ℝ), q.2)) = _
      rw [hp1.2.1 q, hp2.2.1 q]
    · ext
      · simp only [Pi.smul_apply, Prod.smul_fst, Prod.fst_neg, smul_eq_mul, hp1.2.2.1 hc.2.1.1 p, mul_neg]
      · simp only [Pi.smul_apply, Prod.smul_snd, Prod.snd_neg, smul_eq_mul, hp2.2.2.1 hc.2.1.2 p, mul_neg]
  -- (7) `Φ_bd` (proved before `Φ_cont` so `Φ_cont` and `fields_tendsto` can use the uniform `C^m` bound!)
  have hΦ_bd : ∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0, FieldCmLe m (Φ h s) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ)) := by
    intro h hh s hs
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    have hlam_bd := hjb.1 s hs
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    set t := tOfS lv h (t0 h) (cf h) s
    have ht_spec := (tOfS_spec hT_nn hadm.old hJ hs).1
    have htT : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_spec.1, ht_spec.2⟩
    have hnu_lo := hjb.2.1 t ht_spec
    have hnu_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) hnu_lo
    have hnu_inv : (lv.nu h.F t)⁻¹ ≤ (1 / √lamlo) * lv.Q ^ (1500 : ℝ) := by
      have := inv_anti₀ (by positivity : 0 < √lamlo / lv.Q ^ (1500 : ℝ)) hnu_lo
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using this
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    have hΦ_eq : Φ h s = fun p =>
        ((lv.nu h.F t)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) p,
         (lv.nu h.F t)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn ((cf h).lam s) hN_pos (Lambda2 L1 j) p) := by
      ext p
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh hs hadm hJ p, ← hRb_lv]
        simp only [Prod.smul_fst, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.1.continuousOn p]
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh hs hadm hJ p, ← hRb_lv]
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.2.continuousOn p]
    have hp1 := perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.1.continuousOn
    have hp2 := perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.2.continuousOn
    have hcomp_bd : ∀ {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))),
        (∀ p ∈ sqrSet (2 * Rb), |f p| ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) →
        ∀ k ≤ m, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ k (fun q => (lv.nu h.F t)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hf ((cf h).lam s) hN_pos (Lambda2 L1 j) q) p‖ ≤
            lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) := by
      intro f hf hsup k hk p
      have hp := perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hf
      have hsmul_eq : (fun q => (lv.nu h.F t)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hf ((cf h).lam s) hN_pos (Lambda2 L1 j) q) =
          (lv.nu h.F t)⁻¹ • perField2D ϱ hRb_pos hΛ₀_pos.le hf ((cf h).lam s) hN_pos (Lambda2 L1 j) := rfl
      rw [hsmul_eq, iteratedFDeriv_const_smul_apply (hp.1.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hnu_pos)]
      have hbox := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hsup
      have hRb_fac : Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ 3 * lv.Q ^ (71000 : ℝ) := by
        have hQ71_ge1 : (1 : ℝ) ≤ lv.Q ^ (71000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
        calc Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
            = 2 * (Lambda2 L1 j * Rb) + Rb / (slowN L1 j : ℝ) := by ring
          _ ≤ 2 * lv.Q ^ (71000 : ℝ) + 1 := by rw [hΛ₂Rb]; linarith
          _ ≤ 3 * lv.Q ^ (71000 : ℝ) := by linarith
      have hsq2 : (√2) ^ k ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hk
      have hlam_sum : (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k ≤ (1 + 2 * π) ^ m :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith only [pi_pos, hΛ₀_le1, hΛ₂_le1]) k).trans
          (pow_le_pow_right₀ (by linarith only [Real.pi_gt_three]) hk)
      have hbox' : (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
          64 * CV * lv.Q ^ (82000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
        refine hbox.trans_eq ?_
        rw [hΛ₀Rb, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le, div_eq_mul_inv]
        norm_num; ring
      have hconst : (√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV) ≤ lv.Q := by
        linarith [show (0 : ℝ) ≤ 64 * (4 * π) ^ m * CV by positivity]
      have hQ_tot : lv.Q * (lv.Q ^ (1500 : ℝ) * lv.Q ^ (3000 : ℝ) * lv.Q ^ (71000 : ℝ) * lv.Q ^ (82000 : ℝ)) ≤ lv.Q ^ Cm := by
        rw [show lv.Q * (lv.Q ^ (1500 : ℝ) * lv.Q ^ (3000 : ℝ) * lv.Q ^ (71000 : ℝ) * lv.Q ^ (82000 : ℝ)) =
          lv.Q ^ (1 : ℝ) * lv.Q ^ (1500 : ℝ) * lv.Q ^ (3000 : ℝ) * lv.Q ^ (71000 : ℝ) * lv.Q ^ (82000 : ℝ) by rw [rpow_one]; ring,
          ← rpow_add hQ_pos, ← rpow_add hQ_pos, ← rpow_add hQ_pos, ← rpow_add hQ_pos]
        exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num; linarith only [hCm])
      have hmain : (lv.nu h.F t)⁻¹ * ((√2) ^ k * ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
          (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k *
          ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
          lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) := by
        have hrew : (lv.nu h.F t)⁻¹ * ((√2) ^ k * ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
            (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k *
            ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) =
            (√2) ^ k * (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k * (lv.nu h.F t)⁻¹ * (cf h).lam s *
            (1 / π) * (Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) *
            (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) := by ring
        rw [hrew]
        have h1 := mul_le_mul hsq2 hlam_sum (by positivity) (by positivity)
        have h2 := mul_le_mul h1 hnu_inv (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hlam_bd.2 hlam_pos.le (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1 / π)
        have h5 := mul_le_mul h4 hRb_fac (by positivity) (by positivity)
        have h6 := mul_le_mul h5 hbox' (integral_nonneg fun _ => norm_nonneg _) (by positivity)
        refine h6.trans ?_
        calc _ = ((√2) ^ m * (1 + 2 * π) ^ m * (1 / √lamlo) * (3 / π) * (64 * CV)) *
              (lv.Q ^ (1500 : ℝ) * lv.Q ^ (3000 : ℝ) * lv.Q ^ (71000 : ℝ) * lv.Q ^ (82000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by ring
          _ ≤ lv.Q * (lv.Q ^ (1500 : ℝ) * lv.Q ^ (3000 : ℝ) * lv.Q ^ (71000 : ℝ) * lv.Q ^ (82000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (rpow_pos_of_pos hD_pos _).le
          _ ≤ lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) :=
              div_le_div_of_nonneg_right hQ_tot (rpow_pos_of_pos hD_pos _).le
      exact (mul_le_mul_of_nonneg_left (hp.2.2.2 k p) (inv_pos.2 hnu_pos).le).trans hmain
    rw [hΦ_eq]
    exact fieldCmLe_of_components
      (contDiff_const.mul (hp1.1.of_le (by simp))) (contDiff_const.mul (hp2.1.of_le (by simp)))
      (hcomp_bd hc.1.1.continuousOn hc.2.2.2.1) (hcomp_bd hc.1.2.continuousOn hc.2.2.2.2)
  -- Helper B: `Φ` difference in `C^m` from `|(ν₁)⁻¹ - (ν₂)⁻¹|`, `sup ‖V0₁ - V0₂‖`, and `|λ₁ - λ₂|`
  set S_modes : Finset ℤ := (perModeFinset (slowN L1 j) (Lambda2 L1 j)).filter (fun k : ℤ => |(k : ℝ) / (slowN L1 j)| ≤ Lambda2 L1 j)
  set C_P_sup : ℝ := (√2) ^ m * (lv.Q ^ (3000 : ℝ) * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
      (max 1 (Lambda2 L1 j + 2 * π * Lambda0 L1 j)) ^ m * (64 * (Lambda0 L1 j * Rb) ^ 2) + 1
  set C_P_lam : ℝ := (√2) ^ m * (max 1 (Lambda2 L1 j + 2 * π * Lambda0 L1 j)) ^ m *
      ((S_modes.card : ℝ) * (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j))) *
      (64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)) + 1
  set C_nu_inv : ℝ := (1 / √lamlo) * lv.Q ^ (1500 : ℝ)
  set C_P_bd : ℝ := C_P_sup * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)
  have hPhi_diff_cm : ∀ {h₁ h₂ : StripInput} {s₁ s₂ : ℝ},
      h₁ ∈ 𝒦 → h₂ ∈ 𝒦 → s₁ ∈ Icc (cf h₁).s0 0 → s₂ ∈ Icc (cf h₂).s0 0 →
      let t₁ := tOfS lv h₁ (t0 h₁) (cf h₁) s₁
      let t₂ := tOfS lv h₂ (t0 h₂) (cf h₂) s₂
      ∀ {δν δV δlam : ℝ}, 0 ≤ δν → 0 ≤ δV → 0 ≤ δlam →
      |(lv.nu h₁.F t₁)⁻¹ - (lv.nu h₂.F t₂)⁻¹| ≤ δν →
      (∀ p ∈ sqrSet (2 * Rb), ‖h₁.V0 t₁ p - h₂.V0 t₂ p‖ ≤ δV) →
      |(cf h₁).lam s₁ - (cf h₂).lam s₂| ≤ δlam →
      FieldCmLe m (fun p => Φ h₁ s₁ p - Φ h₂ s₂ p)
        (C_P_bd * δν + C_nu_inv * C_P_sup * δV + C_nu_inv * C_P_lam * δlam) := by
    intro h₁ h₂ s₁ s₂ hh₁ hh₂ hs₁ hs₂ t₁ t₂ δν δV δlam hδν hδV hδlam hdν hdV hdlam
    obtain ⟨hadm1, hJ1⟩ := h𝒦 h₁ hh₁
    obtain ⟨hadm2, hJ2⟩ := h𝒦 h₂ hh₂
    have hjb1 := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm1.old hJ1
    have hjb2 := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm2.old hJ2
    have ht1_spec := (tOfS_spec hT_nn hadm1.old hJ1 hs₁).1
    have ht2_spec := (tOfS_spec hT_nn hadm2.old hJ2 hs₂).1
    have ht1T : t₁ ∈ Icc 0 lv.T := ⟨hJ1.t0_pos.le.trans ht1_spec.1, ht1_spec.2⟩
    have ht2T : t₂ ∈ Icc 0 lv.T := ⟨hJ2.t0_pos.le.trans ht2_spec.1, ht2_spec.2⟩
    have hlam1_bd := hjb1.1 s₁ hs₁
    have hlam2_bd := hjb2.1 s₂ hs₂
    have hlam1_pos : 0 < (cf h₁).lam s₁ := lt_of_lt_of_le hlamlo hlam1_bd.1
    have hlam2_pos : 0 < (cf h₂).lam s₂ := lt_of_lt_of_le hlamlo hlam2_bd.1
    have hnu2_lo := hjb2.2.1 t₂ ht2_spec
    have hnu2_pos : 0 < lv.nu h₂.F t₂ := lt_of_lt_of_le (by positivity) hnu2_lo
    have hnu2_inv : (lv.nu h₂.F t₂)⁻¹ ≤ C_nu_inv := by
      have := inv_anti₀ (by positivity : 0 < √lamlo / lv.Q ^ (1500 : ℝ)) hnu2_lo
      simpa [C_nu_inv, div_eq_mul_inv, mul_comm, mul_left_comm] using this
    have hc1 := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm1.V0) ht1T
    have hc2 := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm2.V0) ht2T
    -- Componentwise bound helper
    have hcomp_diff : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}
        (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb))) (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb))),
        (∀ p ∈ sqrSet (2 * Rb), |f₁ p| ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) →
        (∀ p ∈ sqrSet (2 * Rb), |f₂ p| ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) →
        (∀ p ∈ sqrSet (2 * Rb), |f₁ p - f₂ p| ≤ δV) →
        ∀ k ≤ m, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ k (fun q =>
              (lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hf₁ ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q -
              (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hf₂ ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) q) p‖ ≤
            C_P_bd * δν + C_nu_inv * C_P_sup * δV + C_nu_inv * C_P_lam * δlam := by
      intro f₁ f₂ hf₁ hf₂ hsup1 hsup2 hsubV k hk p
      set P11 := perField2D ϱ hRb_pos hΛ₀_pos.le hf₁ ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j)
      set P21 := perField2D ϱ hRb_pos hΛ₀_pos.le hf₂ ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j)
      set P22 := perField2D ϱ hRb_pos hΛ₀_pos.le hf₂ ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j)
      have hcd11 := (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le hf₁).1
      have hcd21 := (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le hf₂).1
      have hcd22 := (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam2_pos hN_pos hΛ₂_pos.le hf₂).1
      -- Split into 3 terms
      let fA : ℝ × ℝ → ℝ := fun q => ((lv.nu h₁.F t₁)⁻¹ - (lv.nu h₂.F t₂)⁻¹) * P11 q
      let fB : ℝ × ℝ → ℝ := fun q => (lv.nu h₂.F t₂)⁻¹ * (P11 q - P21 q)
      let fC : ℝ × ℝ → ℝ := fun q => (lv.nu h₂.F t₂)⁻¹ * (P21 q - P22 q)
      have hfun_eq : (fun q => (lv.nu h₁.F t₁)⁻¹ * P11 q - (lv.nu h₂.F t₂)⁻¹ * P22 q) =
          fA + fun q => fB q + fC q := by
        ext q; simp only [Pi.add_apply, fA, fB, fC]; ring
      rw [hfun_eq]
      have hA_cd : ContDiffAt ℝ k fA p :=
        contDiffAt_const.mul (hcd11.contDiffAt.of_le (by simp))
      have hB_cd : ContDiffAt ℝ k fB p :=
        contDiffAt_const.mul ((hcd11.contDiffAt.of_le (by simp)).sub (hcd21.contDiffAt.of_le (by simp)))
      have hC_cd : ContDiffAt ℝ k fC p :=
        contDiffAt_const.mul ((hcd21.contDiffAt.of_le (by simp)).sub (hcd22.contDiffAt.of_le (by simp)))
      rw [iteratedFDeriv_add_apply hA_cd (hB_cd.add hC_cd)]
      have hBC_add : iteratedFDeriv ℝ k (fun q => fB q + fC q) p =
          iteratedFDeriv ℝ k fB p + iteratedFDeriv ℝ k fC p :=
        iteratedFDeriv_add_apply hB_cd hC_cd
      rw [hBC_add, add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · -- Term 1: `((ν₁)⁻¹ - (ν₂)⁻¹) * P11`
        change ‖iteratedFDeriv ℝ k (((lv.nu h₁.F t₁)⁻¹ - (lv.nu h₂.F t₂)⁻¹) • P11) p‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply (hcd11.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs]
        have hp := (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le hf₁).2.2.2 k p
        have hbox := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hsup1
        have hsq2 : (√2) ^ k ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hk
        have hpow : (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k ≤ (max 1 (Lambda2 L1 j + 2 * π * Lambda0 L1 j)) ^ m :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
        have hP11_le : ‖iteratedFDeriv ℝ k P11 p‖ ≤ C_P_bd := by
          refine hp.trans ?_
          have hlam_m : (cf h₁).lam s₁ * Rb / π ≤ lv.Q ^ (3000 : ℝ) * Rb / π :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam1_bd.2 hRb_pos.le) pi_pos.le
          have h1 := mul_le_mul hsq2 hlam_m (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
          have h3 := mul_le_mul h2 hpow (by positivity) (by positivity)
          have h4 := mul_le_mul h3 hbox (integral_nonneg fun _ => norm_nonneg _) (by positivity)
          refine h4.trans ?_
          dsimp only [C_P_bd, C_P_sup]
          have hnn : 0 ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV := by positivity
          nlinarith only [hnn]
        calc |(lv.nu h₁.F t₁)⁻¹ - (lv.nu h₂.F t₂)⁻¹| * ‖iteratedFDeriv ℝ k P11 p‖
            ≤ δν * C_P_bd := mul_le_mul hdν hP11_le (norm_nonneg _) hδν
          _ = C_P_bd * δν := mul_comm _ _
      · -- Term 2: `(ν₂)⁻¹ * (P11 - P21)`
        have hsub : (fun q => P11 q - P21 q) = perField2D ϱ hRb_pos hΛ₀_pos.le (hf₁.sub hf₂) ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) := by
          ext q; exact perField2D_sub_f ϱ hRb_pos hΛ₀_pos.le hf₁ hf₂ ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q
        have hsm2 : fB =
            (lv.nu h₂.F t₂)⁻¹ • perField2D ϱ hRb_pos hΛ₀_pos.le (hf₁.sub hf₂) ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) := by
          ext q; simp only [fB, Pi.smul_apply, smul_eq_mul]; rw [← congrFun hsub q]
        rw [hsm2, iteratedFDeriv_const_smul_apply ((perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le (hf₁.sub hf₂)).1.contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnu2_pos)]
        have hp := (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le (hf₁.sub hf₂)).2.2.2 k p
        have hbox := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le hδV hsubV
        have hsq2 : (√2) ^ k ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hk
        have hpow : (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k ≤ (max 1 (Lambda2 L1 j + 2 * π * Lambda0 L1 j)) ^ m :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
        have hdiff_le : ‖iteratedFDeriv ℝ k (perField2D ϱ hRb_pos hΛ₀_pos.le (hf₁.sub hf₂) ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j)) p‖ ≤ C_P_sup * δV := by
          refine hp.trans ?_
          have hlam_m : (cf h₁).lam s₁ * Rb / π ≤ lv.Q ^ (3000 : ℝ) * Rb / π :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam1_bd.2 hRb_pos.le) pi_pos.le
          have h1 := mul_le_mul hsq2 hlam_m (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
          have h3 := mul_le_mul h2 hpow (by positivity) (by positivity)
          have h4 := mul_le_mul h3 hbox (integral_nonneg fun _ => norm_nonneg _) (by positivity)
          refine h4.trans ?_
          dsimp only [C_P_sup]; nlinarith only [hδV]
        calc (lv.nu h₂.F t₂)⁻¹ * _ ≤ C_nu_inv * (C_P_sup * δV) :=
              mul_le_mul hnu2_inv hdiff_le (norm_nonneg _) (by positivity)
          _ = C_nu_inv * C_P_sup * δV := by ring
      · -- Term 3: `(ν₂)⁻¹ * (P21 - P22)`
        change ‖iteratedFDeriv ℝ k ((lv.nu h₂.F t₂)⁻¹ • (fun q => P21 q - P22 q)) p‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply ((hcd21.contDiffAt.of_le (by simp)).sub (hcd22.contDiffAt.of_le (by simp))),
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnu2_pos)]
        have hlam_bd' := perField2D_sub_lam_cm_bound ϱ hRb_pos hΛ₀_pos.le hN_pos hΛ₂_pos.le hf₂ hlam1_pos hlam2_pos k p
        have hsum_le : (∑ km ∈ S_modes, ∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j),
            ‖perLineCoeff ϱ Rb ((cf h₁).lam s₁) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km -
              perLineCoeff ϱ Rb ((cf h₂).lam s₂) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km‖) ≤
            (S_modes.card : ℝ) * (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) *
              (64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)) * δlam := by
          have hnorm_int : (∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j),
              ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖) ≤
              64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) := by
            have h1 : ∀ η ∈ Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j),
                ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖ ≤
                2 * Lambda0 L1 j * (16 * Rb ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)) := fun η _ => by
              rw [scalarSliceLine_norm_eq]
              have hint := norm_setIntegral_le_of_norm_le_const
                (μ := volume) (s := Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j))
                (f := fun ξ => ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) (e2ProdCLE.symm (ξ, η))‖)
                (C := 16 * Rb ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV))
                isCompact_Icc.measure_lt_top (fun ξ _ => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                  exact norm_fourier_cutField2D_le_sup ϱ hRb_pos (by positivity) hsup2 _)
              rw [Real.norm_eq_abs] at hint
              refine (le_abs_self _).trans (hint.trans ?_)
              rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hΛ₀_pos])]
              exact le_of_eq (by ring)
            have hint2 := norm_setIntegral_le_of_norm_le_const
              (μ := volume) (s := Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j))
              (f := fun η => ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖)
              (C := 2 * Lambda0 L1 j * (16 * Rb ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)))
              isCompact_Icc.measure_lt_top (fun η hη => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact h1 η hη)
            rw [Real.norm_eq_abs] at hint2
            refine (le_abs_self _).trans (hint2.trans ?_)
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hΛ₀_pos])]
            exact le_of_eq (by ring)
          have hterm : ∀ km ∈ S_modes,
              (∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j),
                ‖perLineCoeff ϱ Rb ((cf h₁).lam s₁) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km -
                  perLineCoeff ϱ Rb ((cf h₂).lam s₂) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km‖) ≤
              (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) *
                (64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)) * δlam := by
            intro km hkm
            have hkm_le : |(km : ℝ) / (slowN L1 j : ℝ)| ≤ Lambda2 L1 j := (Finset.mem_filter.1 hkm).2
            have hkm_abs : |(km : ℝ)| / (slowN L1 j : ℝ) ≤ Lambda2 L1 j := by
              rwa [abs_div, abs_of_pos hN_pos_r] at hkm_le
            have hK_le : Rb / (π * slowN L1 j) + (cf h₁).lam s₁ * Rb ^ 2 * |(km : ℝ)| / (π * (slowN L1 j : ℝ) ^ 2) ≤
                Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) := by
              refine add_le_add le_rfl ?_
              have heq : (cf h₁).lam s₁ * Rb ^ 2 * |(km : ℝ)| / (π * (slowN L1 j : ℝ) ^ 2) =
                  ((cf h₁).lam s₁ * Rb ^ 2 / (π * slowN L1 j)) * (|(km : ℝ)| / (slowN L1 j : ℝ)) := by
                field_simp [pi_pos.ne', hN_pos_r.ne']
              rw [heq]
              calc _ ≤ (lv.Q ^ (3000 : ℝ) * Rb ^ 2 / (π * slowN L1 j)) * Lambda2 L1 j :=
                    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam1_bd.2 (sq_nonneg _)) (by positivity))
                      hkm_abs (by positivity) (by positivity)
                _ = lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) := by ring
            set K0 := Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)
            have hint_sl : IntegrableOn (fun η => ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖)
                (Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j)) volume :=
              (scalarSliceLine_continuous_eta ϱ hRb_pos hΛ₀_pos.le hf₂).norm.continuousOn.integrableOn_Icc
            have hint_lhs : IntegrableOn (fun η =>
                ‖perLineCoeff ϱ Rb ((cf h₁).lam s₁) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km -
                  perLineCoeff ϱ Rb ((cf h₂).lam s₂) (slowN L1 j) (scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η) km‖)
                (Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j)) volume := by
              have hsc : ∀ lam : ℝ, 0 < lam → Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam (slowN L1 j) u km) :=
                fun lam hlam => by
                  rw [Metric.continuous_iff]; intro u ε hε
                  set Lc := lam * Rb / (π * slowN L1 j)
                  refine ⟨ε / Lc, by positivity, fun v hv => ?_⟩
                  rw [dist_eq_norm] at hv ⊢; rw [← perLineCoeff_sub]
                  exact (perLineCoeff_norm_le ϱ hRb_pos hlam hN_pos (v - u) km).trans_lt
                    (by calc Lc * ‖v - u‖ < Lc * (ε / Lc) := mul_lt_mul_of_pos_left hv (by positivity)
                          _ = ε := mul_div_cancel₀ _ (by positivity))
              exact (((hsc _ hlam1_pos).comp (scalarSliceLine_continuous_eta ϱ hRb_pos hΛ₀_pos.le hf₂)).sub
                ((hsc _ hlam2_pos).comp (scalarSliceLine_continuous_eta ϱ hRb_pos hΛ₀_pos.le hf₂))).norm.continuousOn.integrableOn_Icc
            calc (∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j), _)
                ≤ ∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j), (K0 * δlam) * ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖ :=
                  setIntegral_mono_on hint_lhs (hint_sl.const_mul _) measurableSet_Icc fun η _ =>
                    (perLineCoeff_sub_lam_norm_le ϱ hRb_pos hlam1_pos hN_pos _ km).trans
                      (mul_le_mul_of_nonneg_right (mul_le_mul hK_le hdlam (abs_nonneg _) (by positivity)) (norm_nonneg _))
              _ = (K0 * δlam) * ∫ η in Set.Icc (-Lambda0 L1 j) (Lambda0 L1 j), ‖scalarSliceLine ϱ hRb_pos hΛ₀_pos.le hf₂ η‖ :=
                  integral_const_mul _ _
              _ ≤ (K0 * δlam) * (64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)) :=
                  mul_le_mul_of_nonneg_left hnorm_int (by positivity)
              _ = _ := by ring
          calc (∑ km ∈ S_modes, _) ≤ ∑ _km ∈ S_modes, _ := Finset.sum_le_sum hterm
            _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        have hsq2 : (√2) ^ k ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hk
        have hpow : (Lambda2 L1 j + 2 * π * Lambda0 L1 j) ^ k ≤ (max 1 (Lambda2 L1 j + 2 * π * Lambda0 L1 j)) ^ m :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) k).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
        have hdiff_le : ‖iteratedFDeriv ℝ k (fun q => P21 q - P22 q) p‖ ≤ C_P_lam * δlam := by
          refine hlam_bd'.trans ?_
          have h1 := mul_le_mul (mul_le_mul hsq2 hpow (by positivity) (by positivity)) hsum_le
            (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) (by positivity)
          refine h1.trans ?_
          dsimp only [C_P_lam]; nlinarith only [hδlam]
        calc (lv.nu h₂.F t₂)⁻¹ * _ ≤ C_nu_inv * (C_P_lam * δlam) :=
              mul_le_mul hnu2_inv hdiff_le (norm_nonneg _) (by positivity)
          _ = C_nu_inv * C_P_lam * δlam := by ring
    have hΦ1_eq : Φ h₁ s₁ = fun p =>
        ((lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.1.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) p,
         (lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.2.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) p) := by
      ext p
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh₁ hs₁ hadm1 hJ1 p, ← hRb_lv]
        simp only [Prod.smul_fst, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc1.1.1.continuousOn p]
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh₁ hs₁ hadm1 hJ1 p, ← hRb_lv]
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc1.1.2.continuousOn p]
    have hΦ2_eq : Φ h₂ s₂ = fun p =>
        ((lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.1.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) p,
         (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.2.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) p) := by
      ext p
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh₂ hs₂ hadm2 hJ2 p, ← hRb_lv]
        simp only [Prod.smul_fst, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc2.1.1.continuousOn p]
      · dsimp only [Φ]; rw [PhiFun_eq hL1 hh₂ hs₂ hadm2 hJ2 p, ← hRb_lv]
        simp only [Prod.smul_snd, smul_eq_mul]
        rw [perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc2.1.2.continuousOn p]
    have hcd1 : ContDiff ℝ m (Φ h₁ s₁) := (hΦ_smooth h₁ hh₁ s₁ hs₁).1.of_le (by simp)
    have hcd2 : ContDiff ℝ m (Φ h₂ s₂) := (hΦ_smooth h₂ hh₂ s₂ hs₂).1.of_le (by simp)
    refine ⟨hcd1.sub hcd2, fun k hk p => ?_⟩
    have hfun_prod : (fun q => Φ h₁ s₁ q - Φ h₂ s₂ q) = fun q =>
        ((lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.1.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q -
          (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.1.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) q,
         (lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.2.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q -
          (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.2.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) q) := by
      ext q <;> simp [hΦ1_eq, hΦ2_eq]
    rw [hfun_prod]
    have hcd_c1 : ContDiffAt ℝ k (fun q =>
        (lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.1.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q -
          (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.1.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) q) p :=
      (contDiffAt_const.mul ((perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le hc1.1.1.continuousOn).1.contDiffAt.of_le (by simp))).sub
        (contDiffAt_const.mul ((perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam2_pos hN_pos hΛ₂_pos.le hc2.1.1.continuousOn).1.contDiffAt.of_le (by simp)))
    have hcd_c2 : ContDiffAt ℝ k (fun q =>
        (lv.nu h₁.F t₁)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc1.1.2.continuousOn ((cf h₁).lam s₁) hN_pos (Lambda2 L1 j) q -
          (lv.nu h₂.F t₂)⁻¹ * perField2D ϱ hRb_pos hΛ₀_pos.le hc2.1.2.continuousOn ((cf h₂).lam s₂) hN_pos (Lambda2 L1 j) q) p :=
      (contDiffAt_const.mul ((perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam1_pos hN_pos hΛ₂_pos.le hc1.1.2.continuousOn).1.contDiffAt.of_le (by simp))).sub
        (contDiffAt_const.mul ((perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam2_pos hN_pos hΛ₂_pos.le hc2.1.2.continuousOn).1.contDiffAt.of_le (by simp)))
    exact iteratedFDeriv_prod_norm_le hcd_c1 hcd_c2 (by positivity)
      (hcomp_diff hc1.1.1.continuousOn hc2.1.1.continuousOn hc1.2.2.2.1 hc2.2.2.2.1
        (fun q hq => by have h := hdV q hq; rw [Prod.norm_def, max_le_iff] at h; simpa [Real.norm_eq_abs] using h.1) k hk p)
      (hcomp_diff hc1.1.2.continuousOn hc2.1.2.continuousOn hc1.2.2.2.2 hc2.2.2.2.2
        (fun q hq => by have h := hdV q hq; rw [Prod.norm_def, max_le_iff] at h; simpa [Real.norm_eq_abs] using h.2) k hk p)
  -- (6) `Φ_cont`
  have hΦ_cont : ∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
      (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Φ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ) := by
    intro h hh i hi
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    apply continuousOn_iteratedFDeriv_of_unif_cont
    · intro s hs; exact (hΦ_smooth h hh s hs).1.of_le (by simp)
    · intro s₀ hs₀ ε hε
      have ht_cont := tOfS_continuousOn hT_nn (lt_of_lt_of_le one_pos level_H_ge_one) hadm.old hJ
      have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
        continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hadm.old.flow.entry ht a b).continuousWithinAt
      have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) :=
        (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
      have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
        (continuousOn_const.mul hg_cont).div_const (lv.R h.F)
      have hnu_inv_cont : ContinuousOn (fun s => (lv.nu h.F (tOfS lv h (t0 h) (cf h) s))⁻¹) (Icc (cf h).s0 0) :=
        (hnu_cont.comp ht_cont (fun s hs => by
          have ht := (tOfS_spec hT_nn hadm.old hJ hs).1; exact ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩)).inv₀
          fun s hs => by
            have ht := (tOfS_spec hT_nn hadm.old hJ hs).1
            exact (lt_of_lt_of_le (by positivity) ((joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ).2.1 _ ht)).ne'
      have hlam_cont : ContinuousOn (cf h).lam (Icc (cf h).s0 0) :=
        fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt
      set t₀ := tOfS lv h (t0 h) (cf h) s₀
      have ht₀_spec := (tOfS_spec hT_nn hadm.old hJ hs₀).1
      have ht₀T : t₀ ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht₀_spec.1, ht₀_spec.2⟩
      set δν := ε / (3 * (C_P_bd + 1))
      set δV := ε / (3 * (C_nu_inv * C_P_sup + 1))
      set δlam := ε / (3 * (C_nu_inv * C_P_lam + 1))
      obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hnu_inv_cont s₀ hs₀) δν (by positivity)
      obtain ⟨η₂, hη₂, h2⟩ := hadm.V0.cont 0 t₀ ht₀T δV (by positivity)
      obtain ⟨η₃, hη₃, h3⟩ := Metric.continuousWithinAt_iff.1 (ht_cont s₀ hs₀) η₂ hη₂
      obtain ⟨η₄, hη₄, h4⟩ := Metric.continuousWithinAt_iff.1 (hlam_cont s₀ hs₀) δlam (by positivity)
      refine ⟨min η₁ (min η₃ η₄), lt_min hη₁ (lt_min hη₃ hη₄), fun s hs hd p => ?_⟩
      have hd1 : dist s s₀ < η₁ := by rw [Real.dist_eq]; exact hd.trans_le (min_le_left _ _)
      have hd3 : dist s s₀ < η₃ := by rw [Real.dist_eq]; exact hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hd4 : dist s s₀ < η₄ := by rw [Real.dist_eq]; exact hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hcd_s : ContDiff ℝ i (Φ h s) := (hΦ_smooth h hh s hs).1.of_le (by simp)
      have hcd_s₀ : ContDiff ℝ i (Φ h s₀) := (hΦ_smooth h hh s₀ hs₀).1.of_le (by simp)
      have hsub_ifd : iteratedFDeriv ℝ i (Φ h s) p - iteratedFDeriv ℝ i (Φ h s₀) p =
          iteratedFDeriv ℝ i (fun q => Φ h s q - Φ h s₀ q) p :=
        (congrFun (iteratedFDeriv_sub hcd_s hcd_s₀) p).symm
      rw [hsub_ifd]
      have ht_spec := (tOfS_spec hT_nn hadm.old hJ hs).1
      have htT : tOfS lv h (t0 h) (cf h) s ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_spec.1, ht_spec.2⟩
      have hV_bd : ∀ q ∈ sqrSet (2 * Rb), ‖h.V0 (tOfS lv h (t0 h) (cf h) s) q - h.V0 t₀ q‖ ≤ δV := fun q hq => by
        rw [hRb_eq] at hq
        have ht_close : |tOfS lv h (t0 h) (cf h) s - t₀| < η₂ := by simpa [Real.dist_eq] using h3 hs hd3
        have hb := h2 _ htT ht_close q hq
        have hv := ContinuousMultilinearMap.le_opNorm
          (iteratedFDerivWithin ℝ 0 (h.V0 (tOfS lv h (t0 h) (cf h) s)) (sqr (2 * lv.Rb)) q -
            iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) q) Fin.elim0
        simp only [Fin.prod_univ_zero, mul_one, sub_apply, iteratedFDerivWithin_zero_apply] at hv
        exact hv.trans hb
      have hcm := hPhi_diff_cm (δν := δν) (δV := δV) (δlam := δlam) hh hh hs hs₀
        (by positivity) (by positivity) (by positivity)
        (by simpa [Real.dist_eq] using (h1 hs hd1).le) hV_bd (by simpa [Real.dist_eq] using (h4 hs hd4).le)
      refine (hcm.2 i hi p).trans ?_
      have hA : C_P_bd * δν ≤ ε / 3 := by
        dsimp only [δν]
        calc C_P_bd * (ε / (3 * (C_P_bd + 1))) ≤ (C_P_bd + 1) * (ε / (3 * (C_P_bd + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_P_bd + 1 ≠ 0 by positivity]
      have hB : C_nu_inv * C_P_sup * δV ≤ ε / 3 := by
        dsimp only [δV]
        calc C_nu_inv * C_P_sup * (ε / (3 * (C_nu_inv * C_P_sup + 1)))
            ≤ (C_nu_inv * C_P_sup + 1) * (ε / (3 * (C_nu_inv * C_P_sup + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_nu_inv * C_P_sup + 1 ≠ 0 by positivity]
      have hC : C_nu_inv * C_P_lam * δlam ≤ ε / 3 := by
        dsimp only [δlam]
        calc C_nu_inv * C_P_lam * (ε / (3 * (C_nu_inv * C_P_lam + 1)))
            ≤ (C_nu_inv * C_P_lam + 1) * (ε / (3 * (C_nu_inv * C_P_lam + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_nu_inv * C_P_lam + 1 ≠ 0 by positivity]
      linarith only [hA, hB, hC]
  -- (9b) `Φ` convergence
  have hPhi_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
        (∀ u ∈ Icc (0 : ℝ) 1,
          FieldCmLe m (fun p => Φ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) u) p -
            Φ h (timeI (cf h).s0 (lv.se lamf) u) p) ε) ∧
        (∀ s ∈ Icc (lv.se lamf) 0, FieldCmLe m (fun p => Φ (hn n) s p - Φ h s p) ε) := by
    intro hn h hhn hh hconv ε hε
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo hlam_lo
    have hjc := joint_continuous lv (lt_of_lt_of_le zero_lt_one level_H_ge_one)
      lamf τ cr Cr hlamf_pos hτ K hn h (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
      (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old
      (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv
    obtain ⟨_, hs0_tend, hcf_tend⟩ := hjc
    obtain ⟨_, _, _, hnu_unif, _⟩ := frame_unif_tendsto hL1 (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old hconv
    have hse_neg : lv.se lamf < 0 := by
      obtain ⟨te, _, hte_lt, hte_eq⟩ := hJ.te
      have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
      unfold Level.se; rw [← hte_eq, ← hsT]
      exact hJ.s_mono ⟨by linarith [hJ.t0_pos], hte_lt.le⟩ ⟨hT_nn, le_rfl⟩ hte_lt
    -- Generic `Φ` convergence along any sequence `(σn, σ)` in `Icc s0 0` with `σn → σ` and `lam_n(σn) → lam(σ)`
    have hPhi_family : ∀ (I : Set ℝ) (σn : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
        (∀ n, ∀ i ∈ I, σn n i ∈ Icc (cf (hn n)).s0 0) →
        (∀ i ∈ I, σ i ∈ Icc (cf h).s0 0) →
        (∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |σn n i - σ i| ≤ δ) →
        (∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |(cf (hn n)).lam (σn n i) - (cf h).lam (σ i)| ≤ δ) →
        ∃ N, ∀ n ≥ N, ∀ i ∈ I, FieldCmLe m (fun p => Φ (hn n) (σn n i) p - Φ h (σ i) p) ε := by
      intro I σn σ hσn hσ hσ_conv hlam_conv
      have ht_unif := tOfS_unif_tendsto hL1
        (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old
        (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv hσn hσ hσ_conv
      set δν := ε / (3 * (C_P_bd + 1))
      set δV := ε / (3 * (C_nu_inv * C_P_sup + 1))
      set δlam := ε / (3 * (C_nu_inv * C_P_lam + 1))
      have hnu_inv_conv : ∃ Nν, ∀ n ≥ Nν, ∀ i ∈ I,
          |(lv.nu (hn n).F (tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (σn n i)))⁻¹ -
            (lv.nu h.F (tOfS lv h (t0 h) (cf h) (σ i)))⁻¹| ≤ δν := by
        have hF_cont : ContinuousOn h.F (Icc 0 lv.T) :=
          continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hadm.old.flow.entry ht a b).continuousWithinAt
        have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) :=
          (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
        have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
          (continuousOn_const.mul hg_cont).div_const (lv.R h.F)
        have hnu_uc := isCompact_Icc.uniformContinuousOn_of_continuous hnu_cont
        set ν_lo := √lamlo / lv.Q ^ (1500 : ℝ)
        have hνlo_pos : 0 < ν_lo := by positivity
        set η_nu := δν * ν_lo ^ 2
        obtain ⟨δ_t, hδ_t, huc⟩ := Metric.uniformContinuousOn_iff.1 hnu_uc (η_nu / 2) (by positivity)
        obtain ⟨N1, hN1⟩ := hnu_unif (η_nu / 2) (by positivity)
        obtain ⟨N2, hN2⟩ := ht_unif (δ_t / 2) (by positivity)
        refine ⟨max N1 N2, fun n hn' i hi => ?_⟩
        set tn := tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (σn n i)
        set t := tOfS lv h (t0 h) (cf h) (σ i)
        have htn_spec := (tOfS_spec hT_nn (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2 (hσn n i hi)).1
        have ht_spec := (tOfS_spec hT_nn hadm.old hJ (hσ i hi)).1
        have htnT : tn ∈ Icc 0 lv.T := ⟨(h𝒦 (hn n) (hhn n)).2.t0_pos.le.trans htn_spec.1, htn_spec.2⟩
        have htT : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_spec.1, ht_spec.2⟩
        have hnu_n_lo : ν_lo ≤ lv.nu (hn n).F tn :=
          (joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2).2.1 tn htn_spec
        have hnu_h_lo : ν_lo ≤ lv.nu h.F t :=
          (joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ).2.1 t ht_spec
        have hnu_diff : |lv.nu (hn n).F tn - lv.nu h.F t| ≤ η_nu := by
          have h1 := hN1 n ((le_max_left _ _).trans hn') tn htnT
          have h2 : |lv.nu h.F tn - lv.nu h.F t| < η_nu / 2 := by
            have hd := hN2 n ((le_max_right _ _).trans hn') i hi
            simpa [Real.dist_eq] using huc tn htnT t htT (by rw [Real.dist_eq]; linarith only [hd, hδ_t])
          calc |lv.nu (hn n).F tn - lv.nu h.F t|
              = |(lv.nu (hn n).F tn - lv.nu h.F tn) + (lv.nu h.F tn - lv.nu h.F t)| := by ring_nf
            _ ≤ |lv.nu (hn n).F tn - lv.nu h.F tn| + |lv.nu h.F tn - lv.nu h.F t| := abs_add_le _ _
            _ ≤ η_nu := by linarith only [h1, h2]
        have hne1 : lv.nu (hn n).F tn ≠ 0 := (lt_of_lt_of_le hνlo_pos hnu_n_lo).ne'
        have hne2 : lv.nu h.F t ≠ 0 := (lt_of_lt_of_le hνlo_pos hnu_h_lo).ne'
        have heq : (lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹ = (lv.nu h.F t - lv.nu (hn n).F tn) / (lv.nu (hn n).F tn * lv.nu h.F t) := by
          field_simp [hne1, hne2]
        rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos (lt_of_lt_of_le hνlo_pos hnu_n_lo) (lt_of_lt_of_le hνlo_pos hnu_h_lo))]
        have hden : ν_lo ^ 2 ≤ lv.nu (hn n).F tn * lv.nu h.F t := by nlinarith only [hnu_n_lo, hnu_h_lo, hνlo_pos]
        calc _ ≤ η_nu / ν_lo ^ 2 := div_le_div₀ (by positivity) hnu_diff (sq_pos_of_pos hνlo_pos) hden
          _ = δν := by dsimp only [η_nu]; field_simp [hνlo_pos.ne']
      obtain ⟨Nν, hNν⟩ := hnu_inv_conv
      obtain ⟨NV, hNV⟩ := V0_unif_tendsto_of_time_seq hT_nn hadm hconv
        (I := I)
        (tn := fun n i => tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (σn n i))
        (t := fun i => tOfS lv h (t0 h) (cf h) (σ i))
        (fun n i hi => by
          have ht := (tOfS_spec hT_nn (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2 (hσn n i hi)).1
          exact ⟨(h𝒦 (hn n) (hhn n)).2.t0_pos.le.trans ht.1, ht.2⟩)
        (fun i hi => by
          have ht := (tOfS_spec hT_nn hadm.old hJ (hσ i hi)).1; exact ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩)
        ht_unif δV (by positivity)
      obtain ⟨Nlam, hNlam⟩ := hlam_conv δlam (by positivity)
      refine ⟨max Nν (max NV Nlam), fun n hn' i hi => ?_⟩
      have hcm := hPhi_diff_cm (δν := δν) (δV := δV) (δlam := δlam) (hhn n) hh (hσn n i hi) (hσ i hi)
        (by positivity) (by positivity) (by positivity)
        (hNν n ((le_max_left _ _).trans hn') i hi)
        (fun p hp => hNV n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') i hi p (hRb_eq ▸ hp))
        (hNlam n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') i hi)
      refine ⟨hcm.1, fun k hk p => (hcm.2 k hk p).trans ?_⟩
      have hA : C_P_bd * δν ≤ ε / 3 := by
        dsimp only [δν]
        calc C_P_bd * (ε / (3 * (C_P_bd + 1))) ≤ (C_P_bd + 1) * (ε / (3 * (C_P_bd + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_P_bd + 1 ≠ 0 by positivity]
      have hB : C_nu_inv * C_P_sup * δV ≤ ε / 3 := by
        dsimp only [δV]
        calc C_nu_inv * C_P_sup * (ε / (3 * (C_nu_inv * C_P_sup + 1)))
            ≤ (C_nu_inv * C_P_sup + 1) * (ε / (3 * (C_nu_inv * C_P_sup + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_nu_inv * C_P_sup + 1 ≠ 0 by positivity]
      have hC : C_nu_inv * C_P_lam * δlam ≤ ε / 3 := by
        dsimp only [δlam]
        calc C_nu_inv * C_P_lam * (ε / (3 * (C_nu_inv * C_P_lam + 1)))
            ≤ (C_nu_inv * C_P_lam + 1) * (ε / (3 * (C_nu_inv * C_P_lam + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 3 := by field_simp [show C_nu_inv * C_P_lam + 1 ≠ 0 by positivity]
      linarith only [hA, hB, hC]
    have hPhi_I := hPhi_family (Icc (0 : ℝ) 1)
      (fun n u => timeI (cf (hn n)).s0 (lv.se lamf) u)
      (fun u => timeI (cf h).s0 (lv.se lamf) u)
      (fun n u hu => by
        unfold timeI
        have hlt : (cf (hn n)).s0 < lv.se lamf := by rw [(h𝒦 (hn n) (hhn n)).2.s0_eq]; exact (h𝒦 (hn n) (hhn n)).2.s0_lt
        exact ⟨by nlinarith only [hu.1, hlt], by nlinarith only [hu.2, hse_neg, hlt]⟩)
      (fun u hu => by
        unfold timeI
        have hlt : (cf h).s0 < lv.se lamf := by rw [hJ.s0_eq]; exact hJ.s0_lt
        exact ⟨by nlinarith only [hu.1, hlt], by nlinarith only [hu.2, hse_neg, hlt]⟩)
      (fun δ hδ => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs0_tend δ hδ
        refine ⟨N, fun n hn' u hu => ?_⟩
        have heq : timeI (cf (hn n)).s0 (lv.se lamf) u - timeI (cf h).s0 (lv.se lamf) u =
            (1 - u) * ((cf (hn n)).s0 - (cf h).s0) := by unfold timeI; ring
        rw [heq, abs_mul, abs_of_nonneg (by linarith only [hu.2])]
        have h1 : |(cf (hn n)).s0 - (cf h).s0| < δ := by simpa [Real.dist_eq] using hN n hn'
        nlinarith only [hu.1, hu.2, h1, hδ])
      (fun δ hδ => by
        obtain ⟨N, hN⟩ := hcf_tend δ hδ
        exact ⟨N, fun n hn' u hu => ((hN n hn').1 u hu).1⟩)
    have hPhi_J := hPhi_family (Icc (lv.se lamf) 0)
      (fun _ s => s) (fun s => s)
      (fun n s hs => ⟨((h𝒦 (hn n) (hhn n)).2.s0_eq ▸ (h𝒦 (hn n) (hhn n)).2.s0_lt).le.trans hs.1, hs.2⟩)
      (fun s hs => ⟨(hJ.s0_eq ▸ hJ.s0_lt).le.trans hs.1, hs.2⟩)
      (fun δ hδ => ⟨0, fun _ _ _ _ => by simp [hδ.le]⟩)
      (fun δ hδ => by
        obtain ⟨N, hN⟩ := hcf_tend δ hδ
        exact ⟨N, fun n hn' s hs => ((hN n hn').2 s hs).1⟩)
    obtain ⟨N₂, hN₂⟩ := hPhi_I
    obtain ⟨N₃, hN₃⟩ := hPhi_J
    exact ⟨max N₂ N₃, fun n hn' => ⟨fun u hu => hN₂ n ((le_max_left _ _).trans hn') u hu,
      fun s hs => hN₃ n ((le_max_right _ _).trans hn') s hs⟩⟩
  exact ⟨hΦ_smooth, hΦ_cont, hΦ_bd, hPhi_tendsto⟩

/-- Part 3 of `(B5.1)`: `latefield` approximation error on `sqr (lv.Rb / 2)` for `t ∈ [t₀, T]`. -/
private theorem fieldInst_Phi_late (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 lv.T, ∀ i ≤ m, ∀ p ∈ sqrSet (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ lv.Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1)
          (sqrSet (lv.Rb / 2)) p‖ ≤ (1 / 2) * exp (-lv.calM') ∧
        ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ lv.Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2)
          (sqrSet (lv.Rb / 2)) p‖ ≤ (1 / 2) * exp (-lv.calM')) →
      ∀ h ∈ 𝒦, ∀ t ∈ Icc (t0 h) lv.T, ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i
          (fun z : ℝ × ℝ => lv.nu h.F t • Φ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * z.1, z.2) - h.V0 t z)
          (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM') := by
  obtain ⟨Cϱ₀, hϱ_gev₀⟩ := ϱ.gevrey
  set Cϱ : ℝ := max 1 Cϱ₀
  have hCϱ_pos : 0 < Cϱ := by positivity
  have hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
    fun n x => (hϱ_gev₀ n x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by
        have h0 := hϱ_gev₀ 0 0
        simp only [iteratedDeriv_zero, ϱ.one 0 (by norm_num), abs_one, Nat.factorial_zero, Nat.cast_one,
          one_pow, mul_one, zero_add, pow_one] at h0
        linarith) (le_max_right _ _) _) (sq_nonneg _))
  set Ctot : ℝ := cutGevreyConst Cϱ CV
  have hCtot_pos : 0 < Ctot := cutGevreyConst_pos Cϱ CV
  obtain ⟨Lm_sc, hLm_sc, hsc⟩ := slow_basic_scales
  obtain ⟨Lm_Q1, hLm_Q1, hQ1⟩ := slow_const_le_Q
    (max (100 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 4 * π / lamlo + 100)
      (max ((√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) * (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) *
          (64 * CV) * 2 + 100)
        (max (20 * exp 1 * √(2 * Cϱ / lamlo) + 100)
          ((3000 * (m : ℝ) + 82005) + 100))))
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / 100) (by norm_num) (by norm_num)
  set L₀ : ℝ := max 3 (max Lm_sc (max Lm_Q1 Lm_D1))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 hearly_half => ?_⟩
  have hL_sc : Lm_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_Q1 : Lm_Q1 ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  set Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  have hRb_lv : Rb = (level L1 j).Rb := hRb_eq
  obtain ⟨M', hM'_eq⟩ : ∃ M' : ℝ, M' = lv.calM' := ⟨lv.calM', rfl⟩
  have hQ_pow_nat : ∀ k : ℕ, lv.Q ^ k = lv.Q ^ (k : ℝ) := fun k => (rpow_natCast lv.Q k).symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by
    rw [hRb_eq]; unfold Level.Rb; rw [hQ_pow_nat 1000]; norm_num
  have hcalM'_val : M' = lv.Q ^ (10001 : ℝ) := by
    rw [hM'_eq]; unfold Level.calM'; rw [hQ_pow_nat 10001]; norm_num
  have hRb_pos : 0 < Rb := by rw [hRb_val]; positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₂_pos : 0 < Lambda2 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hN_pos : 0 < slowN L1 j := Nat.ceil_pos.2 (rpow_pos_of_pos hD_pos _)
  have hQ_big := hQ1 L1 j hL1 hj hL_Q1
  have hQ_c3 : 100 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 4 * π / lamlo + 100 ≤ lv.Q :=
    (le_max_left _ _).trans hQ_big
  have hQ_c4 : (√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) * (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) *
      (64 * CV) * 2 + 100 ≤ lv.Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQ_c5 : 20 * exp 1 * √(2 * Cϱ / lamlo) + 100 ≤ lv.Q :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQ_c6 : (3000 * (m : ℝ) + 82005) + 100 ≤ lv.Q :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hD_15 : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD1 L1 j hL1 hj hL_D1
  have hD_ge_Q : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D := by
    have h1 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    linarith only [hD_15, h1]
  have hbasic := hsc L1 j hL1 hj hL_sc
  have hRb_ge_Q : lv.Q ≤ Rb := by
    rw [hRb_val]
    have hq1 : lv.Q ≤ lv.Q ^ (100000 : ℝ) := by
      calc lv.Q = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hq2 : (1 : ℝ) ≤ lv.Q ^ (1000 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
    nlinarith only [hq1, hD_ge_Q, hq2, hD_pos]
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := by
    change lv.Q ^ (40000 : ℝ) / lv.D ≤ 1; rw [div_le_one hD_pos]
    calc lv.Q ^ (40000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      _ ≤ (1 / 100) * lv.D := hD_ge_Q
      _ ≤ lv.D := by linarith only [hD_pos]
  have hΛ₀Rb : Lambda0 L1 j * Rb = lv.Q ^ (41000 : ℝ) := by
    rw [hRb_val]; unfold Lambda0
    change (lv.Q ^ (40000 : ℝ) / lv.D) * (lv.D * lv.Q ^ (1000 : ℝ)) = _
    field_simp [hD_pos.ne']
    rw [← rpow_add hQ_pos]; norm_num
  have hΛ₂Rb : Lambda2 L1 j * Rb = lv.Q ^ (71000 : ℝ) := by
    rw [hRb_eq, mul_comm]; exact Rb_mul_Lambda2_eq L1 j
  have hQ_rpow_le_exp9 : ∀ A : ℝ, 0 ≤ A → A + 2 ≤ lv.Q → lv.Q ^ A ≤ (1 / 2) * exp (9 * M') := fun A hA hAQ => by
    have hlogQ : log lv.Q ≤ lv.Q := by linarith [Real.log_le_sub_one_of_pos hQ_pos]
    have hQ2 : lv.Q ^ 2 ≤ M' := by
      rw [hcalM'_val, hQ_pow_nat 2]
      exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hlog2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hexp_le : log 2 + A * log lv.Q ≤ 9 * M' := by
      have h1 : A * log lv.Q ≤ A * lv.Q := mul_le_mul_of_nonneg_left hlogQ hA
      have h2 : A * lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hAQ, hQ_pos]
      have hQ2_ge1 : (1 : ℝ) ≤ lv.Q ^ 2 := by nlinarith only [hQ_ge1]
      linarith only [hlog2, h1, h2, hQ2, hQ2_ge1]
    calc lv.Q ^ A = exp (A * log lv.Q) := by rw [rpow_def_of_pos hQ_pos, mul_comm]
      _ = (1 / 2) * exp (log 2 + A * log lv.Q) := by rw [exp_add, exp_log two_pos]; ring
      _ ≤ (1 / 2) * exp (9 * M') := mul_le_mul_of_nonneg_left (exp_le_exp.2 hexp_le) (by norm_num)
  have hearlyfield_half : ∀ h ∈ 𝒦, ∀ t ∈ Icc 0 lv.T, ∀ i ≤ m, ∀ p ∈ sqrSet (Rb / 2),
      ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1) z - (h.V0 t z).1)
        (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') ∧
      ‖iteratedFDerivWithin ℝ i (fun z => truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2) z - (h.V0 t z).2)
        (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') := fun h hh t ht i hi p hp => by
    have h0 := hearly_half h hh t ht i hi p (hRb_eq ▸ hp)
    simpa only [← hRb_eq, ← hM'_eq] using h0
  -- (8) `latefield`
  suffices hlate : ∀ h ∈ 𝒦, ∀ t ∈ Icc (t0 h) lv.T, ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
      ‖iteratedFDerivWithin ℝ i
        (fun z : ℝ × ℝ => lv.nu h.F t • Φ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * z.1, z.2) - h.V0 t z)
        (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM') from hlate
  · intro h hh t ht i hi p hp
    rw [sqr_eq_sqrSet, ← hRb_eq] at hp ⊢
    rw [← hM'_eq]
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have htT : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩
    have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    set s := lv.s h.F t
    have hs : s ∈ Icc (cf h).s0 0 := by
      rw [hJ.s0_eq, ← hsT]
      exact ⟨hJ.s_mono.monotoneOn ⟨hJ.t0_pos.le, hJ.t0_lt.le⟩ htT ht.1,
        hJ.s_mono.monotoneOn htT ⟨hT_nn, le_rfl⟩ ht.2⟩
    have htOfS : tOfS (level L1 j) h (t0 h) (cf h) s = t := tOfS_s_eq hT_nn hadm.old hJ ht
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    set lam := (cf h).lam s
    have hlam_bd := hjb.1 s hs
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlamlo hlam_bd.1
    have hnu_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) (hjb.2.1 t ht)
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    have hΦ_cancel : ∀ z : ℝ × ℝ,
        lv.nu h.F t • Φ h s (lam * z.1, z.2) =
          (perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2),
           perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2)) := fun z => by
      dsimp only [Φ]
      rw [PhiFun_eq hL1 hh hs hadm hJ (lam * z.1, z.2), htOfS, ← hRb_lv]
      ext
      · change lv.nu h.F t * ((lv.nu h.F t)⁻¹ * perField2DSafe ϱ Rb (Lambda0 L1 j) lam (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).1) (lam * z.1, z.2)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hnu_pos.ne', one_mul]
        exact perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.1.continuousOn _
      · change lv.nu h.F t * ((lv.nu h.F t)⁻¹ * perField2DSafe ϱ Rb (Lambda0 L1 j) lam (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).2) (lam * z.1, z.2)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hnu_pos.ne', one_mul]
        exact perField2DSafe_eq ϱ hRb_pos hΛ₀_pos.le hN_pos hc.1.2.continuousOn _
    -- Check `hfit` and `hsep` for `perField2D_match_trunc`
    have hfit : lam * Rb < π * (slowN L1 j : ℝ) := by
      have h1 : 10 * lv.Rb ≤ 2 * π * (slowN L1 j : ℝ) / lam := hbasic.2.1 lam hlam_pos hlam_bd.2
      rw [← hRb_eq] at h1
      have h2 : 10 * Rb * lam ≤ 2 * π * (slowN L1 j : ℝ) := (le_div_iff₀ hlam_pos).1 h1
      linarith [mul_pos hlam_pos hRb_pos]
    have hsep : 2 * Lambda0 L1 j ≤ lam * Lambda2 L1 j / (2 * π) := by
      have hratio : Lambda2 L1 j = lv.Q ^ (30000 : ℝ) * Lambda0 L1 j := by
        change lv.Q ^ (70000 : ℝ) / lv.D = lv.Q ^ (30000 : ℝ) * (lv.Q ^ (40000 : ℝ) / lv.D)
        rw [show (70000 : ℝ) = 30000 + 40000 by norm_num, rpow_add hQ_pos]; ring
      rw [hratio]
      have hQ30 : 4 * π / lamlo ≤ lv.Q ^ (30000 : ℝ) := by
        have h1 : 4 * π / lamlo ≤ lv.Q := by linarith only [hQ_c3, show (0 : ℝ) ≤ 100 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 100 by positivity]
        calc 4 * π / lamlo ≤ lv.Q := h1
          _ = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ lv.Q ^ (30000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have h2 : 4 * π ≤ lam * lv.Q ^ (30000 : ℝ) := by
        have : 4 * π ≤ lamlo * lv.Q ^ (30000 : ℝ) := (div_le_iff₀ hlamlo).1 hQ30 |> fun h => by linarith
        exact this.trans (mul_le_mul_of_nonneg_right hlam_bd.1 (by positivity))
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith only [h2, hΛ₀_pos]
    -- Match bound for each component
    have hcomp_match : ∀ {f : ℝ × ℝ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (sqrSet (2 * Rb)))
        (hsup : ∀ q ∈ sqrSet (2 * Rb), |f q| ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV),
        ‖iteratedFDerivWithin ℝ i
            (fun z : ℝ × ℝ => perField2D ϱ hRb_pos hΛ₀_pos.le hf_cd.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2) -
              truncField2D ϱ Rb (Lambda0 L1 j) f z)
            (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') := by
      intro f hf_cd hsup
      have hm := perField2D_match_trunc ϱ hCϱ_pos hϱ_gev hRb_pos hΛ₀_pos.le hlam_pos hN_pos hfit hΛ₂_pos hsep hf_cd.continuousOn i p hp
      set α := (2 / exp 1) * √(Rb * lam / (2 * Cϱ))
      have hα_pos : 0 < α := by positivity
      have hα4_ge1 : 1 ≤ α / 4 := by
        have hRb_big : 8 * Cϱ * exp 2 / lamlo ≤ Rb := by
          have hsplit_c : 100 * Cϱ * exp 2 / lamlo = 8 * Cϱ * exp 2 / lamlo + 92 * Cϱ * exp 2 / lamlo := by ring
          have h1 : 8 * Cϱ * exp 2 / lamlo ≤ lv.Q := by
            linarith only [hQ_c3, hsplit_c, show (0 : ℝ) ≤ 92 * Cϱ * exp 2 / lamlo + 4 * exp 2 * Ctot / π + 4 * π / lamlo + 100 by positivity]
          exact h1.trans hRb_ge_Q
        have hsq : 4 * exp 2 ≤ Rb * lam / (2 * Cϱ) := by
          rw [le_div_iff₀ (by positivity : 0 < 2 * Cϱ)]
          have h1 := (div_le_iff₀ hlamlo).1 hRb_big
          have h2 : 8 * Cϱ * exp 2 ≤ Rb * lam := h1.trans (mul_le_mul_of_nonneg_left hlam_bd.1 hRb_pos.le)
          linarith only [h2]
        have hrt : 2 * exp 1 ≤ √(Rb * lam / (2 * Cϱ)) := by
          calc 2 * exp 1 = √((2 * exp 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ = √(4 * exp 2) := congrArg Real.sqrt (by rw [mul_pow, ← exp_natCast_mul]; norm_num)
            _ ≤ √(Rb * lam / (2 * Cϱ)) := Real.sqrt_le_sqrt hsq
        dsimp only [α]
        have : 4 ≤ (2 / exp 1) * √(Rb * lam / (2 * Cϱ)) := by
          calc (4 : ℝ) = (2 / exp 1) * (2 * exp 1) := by field_simp [(exp_pos 1).ne']; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hrt (by positivity)
        linarith only [this]
      -- Exponential decay: `(α / 4) * √Λ₂ ≥ 10 * M'`
      have hexp_m : exp (-(α / 4) * √(Lambda2 L1 j)) ≤ exp (-10 * M') := by
        apply exp_le_exp.2
        have h1 : (α / 4) * √(Lambda2 L1 j) = (1 / (2 * exp 1)) * √(lam / (2 * Cϱ)) * √(Rb * Lambda2 L1 j) := by
          dsimp only [α]
          have hsq : √(Rb * lam / (2 * Cϱ)) = √(lam / (2 * Cϱ)) * √Rb := by
            rw [show Rb * lam / (2 * Cϱ) = (lam / (2 * Cϱ)) * Rb by ring, Real.sqrt_mul (by positivity)]
          rw [hsq, Real.sqrt_mul hRb_pos.le]; ring
        have hrt71 : √(Rb * Lambda2 L1 j) = lv.Q ^ (35500 : ℝ) := by
          rw [mul_comm, hΛ₂Rb, show (35500 : ℝ) = 71000 / 2 by norm_num, Real.sqrt_eq_rpow, ← rpow_mul hQ_pos.le]
          norm_num
        have hlam_rt : √(lamlo / (2 * Cϱ)) ≤ √(lam / (2 * Cϱ)) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlam_bd.1 (by positivity))
        have hQ25 : 20 * exp 1 / √(lamlo / (2 * Cϱ)) ≤ lv.Q ^ (25499 : ℝ) := by
          have hinv : 1 / √(lamlo / (2 * Cϱ)) = √(2 * Cϱ / lamlo) := by
            rw [Real.sqrt_div hlamlo.le, Real.sqrt_div (by positivity), one_div_div]
          have h2 : 20 * exp 1 / √(lamlo / (2 * Cϱ)) = 20 * exp 1 * √(2 * Cϱ / lamlo) := by
            rw [div_eq_mul_inv, ← one_div, hinv]
          rw [h2]
          calc 20 * exp 1 * √(2 * Cϱ / lamlo) ≤ lv.Q := by linarith only [hQ_c5]
            _ = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
            _ ≤ lv.Q ^ (25499 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have hsplit : lv.Q ^ (35500 : ℝ) = lv.Q ^ (10001 : ℝ) * lv.Q ^ (25499 : ℝ) := by
          rw [← rpow_add hQ_pos]; norm_num
        have h10 : 10 * M' ≤ (α / 4) * √(Lambda2 L1 j) := by
          rw [h1, hrt71, hsplit, hcalM'_val]
          have hge : 10 ≤ (1 / (2 * exp 1)) * √(lamlo / (2 * Cϱ)) * lv.Q ^ (25499 : ℝ) := by
            have h3 := mul_le_mul_of_nonneg_left hQ25 (by positivity : 0 ≤ (1 / (2 * exp 1)) * √(lamlo / (2 * Cϱ)))
            have h4 : (1 / (2 * exp 1)) * √(lamlo / (2 * Cϱ)) * (20 * exp 1 / √(lamlo / (2 * Cϱ))) = 10 := by
              have hrt_pos : 0 < √(lamlo / (2 * Cϱ)) := Real.sqrt_pos.2 (by positivity)
              field_simp [(exp_pos 1).ne', hrt_pos.ne']; ring
            linarith only [h3, h4]
          have hge2 : 10 ≤ (1 / (2 * exp 1)) * √(lam / (2 * Cϱ)) * lv.Q ^ (25499 : ℝ) :=
            hge.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_rt (by positivity)) (by positivity))
          have := mul_le_mul_of_nonneg_left hge2 (rpow_pos_of_pos hQ_pos (10001 : ℝ)).le
          linarith only [this]
        linarith only [h10]
      -- Prefactor bound `≤ lv.Q ^ (3000 * m + 82001)`
      have hsum_bd : (∑ k ∈ Finset.range (i + 1), (Nat.choose i k : ℝ) * lam ^ k * (2 * π * Lambda0 L1 j) ^ (i - k) *
          ((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k))) ≤
          2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ)) := by
        have hterm : ∀ k ∈ Finset.range (i + 1),
            (Nat.choose i k : ℝ) * lam ^ k * (2 * π * Lambda0 L1 j) ^ (i - k) *
              ((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) ≤
            (Nat.choose i k : ℝ) * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))) := fun k hk => by
          have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hkm : k ≤ m := hki.trans hi
          have hlamk : lam ^ k ≤ lv.Q ^ ((3000 : ℝ) * (m : ℝ)) := by
            calc lam ^ k ≤ (lv.Q ^ (3000 : ℝ)) ^ k := pow_le_pow_left₀ hlam_pos.le hlam_bd.2 k
              _ = lv.Q ^ ((3000 : ℝ) * (k : ℝ)) := by rw [← rpow_natCast, ← rpow_mul hQ_pos.le]
              _ ≤ lv.Q ^ ((3000 : ℝ) * (m : ℝ)) := rpow_le_rpow_of_exponent_le hQ_ge1 (by
                  have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
                  linarith)
          have h2pi : (2 * π * Lambda0 L1 j) ^ (i - k) ≤ (2 * π) ^ m :=
            (pow_le_pow_left₀ (by positivity) (by nlinarith only [pi_pos, hΛ₀_le1]) _).trans
              (pow_le_pow_right₀ (by linarith only [Real.pi_gt_three]) (by omega))
          have hfac : (Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k) ≤ (Nat.factorial (2 * m) : ℝ) :=
            (div_le_self (by positivity) (one_le_pow₀ hα4_ge1)).trans (by exact_mod_cast Nat.factorial_le (by omega))
          have h1 := mul_le_mul hlamk h2pi (by positivity) (by positivity)
          have h2 := mul_le_mul h1 hfac (by positivity) (by positivity)
          calc _ = (Nat.choose i k : ℝ) * (lam ^ k * (2 * π * Lambda0 L1 j) ^ (i - k) *
                ((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k))) := by ring
            _ ≤ (Nat.choose i k : ℝ) * (lv.Q ^ ((3000 : ℝ) * (m : ℝ)) * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        calc (∑ k ∈ Finset.range (i + 1), _)
            ≤ ∑ k ∈ Finset.range (i + 1), (Nat.choose i k : ℝ) * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))) :=
              Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.range (i + 1), (Nat.choose i k : ℝ)) * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))) :=
              (Finset.sum_mul _ _ _).symm
          _ = (2 : ℝ) ^ i * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))) :=
              congrArg (fun x => x * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))))
                (by norm_cast; exact Nat.sum_range_choose i)
          _ ≤ 2 ^ m * ((2 * π) ^ m * (Nat.factorial (2 * m) : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ))) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
          _ = _ := by ring
      have hbox := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hsup
      have hbox' : (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
          64 * CV * lv.Q ^ (82000 : ℝ) := by
        refine hbox.trans ?_
        rw [hΛ₀Rb, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le]
        have hDinv : (lv.D ^ (9 / 10 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow hD_ge1 (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hDinv (show 0 ≤ 64 * lv.Q ^ (82000 : ℝ) * CV by positivity)
        have heq_rhs : 64 * lv.Q ^ ((41000 : ℝ) * (2 : ℕ)) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) =
            (64 * lv.Q ^ (82000 : ℝ) * CV) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by norm_num; ring
        rw [heq_rhs]
        linarith only [hmul]
      have hpref : (√2) ^ i * (8 * Cϱ ^ 2 * exp 4 / π) *
          (∑ k ∈ Finset.range (i + 1), (Nat.choose i k : ℝ) * lam ^ k * (2 * π * Lambda0 L1 j) ^ (i - k) *
            ((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k))) *
          (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
          lv.Q ^ ((3000 * (m : ℝ) + 82001) : ℝ) := by
        have hsq2 : (√2) ^ i ≤ (√2) ^ m := pow_le_pow_right₀ (by norm_num [Real.le_sqrt]) hi
        have h1 := mul_le_mul_of_nonneg_right hsq2 (by positivity : 0 ≤ 8 * Cϱ ^ 2 * exp 4 / π)
        have h2 := mul_le_mul h1 hsum_bd (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have h3 := mul_le_mul h2 hbox' (integral_nonneg fun _ => norm_nonneg _) (by positivity)
        have hconst : (√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) *
            (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) * (64 * CV) ≤ lv.Q := by
          linarith only [hQ_c4, show (0 : ℝ) ≤ (√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) *
            (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) * (64 * CV) by positivity]
        refine h3.trans ?_
        calc _ = ((√2) ^ m * (8 * Cϱ ^ 2 * exp 4 / π) * (2 ^ m * (2 * π) ^ m * (Nat.factorial (2 * m) : ℝ)) * (64 * CV)) *
              (lv.Q ^ ((3000 : ℝ) * (m : ℝ)) * lv.Q ^ (82000 : ℝ)) := by ring
          _ ≤ lv.Q * (lv.Q ^ ((3000 : ℝ) * (m : ℝ)) * lv.Q ^ (82000 : ℝ)) := mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = lv.Q ^ ((3000 * (m : ℝ) + 82001) : ℝ) := by
              rw [show lv.Q * (lv.Q ^ ((3000 : ℝ) * (m : ℝ)) * lv.Q ^ (82000 : ℝ)) =
                lv.Q ^ (1 : ℝ) * lv.Q ^ ((3000 : ℝ) * (m : ℝ)) * lv.Q ^ (82000 : ℝ) by rw [rpow_one]; ring,
                ← rpow_add hQ_pos, ← rpow_add hQ_pos]
              exact congrArg (fun x => lv.Q ^ x) (by ring)
      have hfinal : lv.Q ^ ((3000 * (m : ℝ) + 82001) : ℝ) * exp (-10 * M') ≤ (1 / 2) * exp (-M') := by
        have h1 := hQ_rpow_le_exp9 (3000 * (m : ℝ) + 82001) (by positivity) (by linarith only [hQ_c6])
        calc _ ≤ ((1 / 2) * exp (9 * M')) * exp (-10 * M') :=
              mul_le_mul_of_nonneg_right h1 (exp_pos _).le
          _ = (1 / 2) * exp (-M') := by
            rw [mul_assoc, ← exp_add]
            exact congrArg (fun x => (1 / 2) * exp x) (by ring)
      exact hm.trans ((mul_le_mul hpref hexp_m (exp_pos _).le (by positivity)).trans hfinal)
    -- Combine `perField2D - truncField2D` (≤ 1/2 exp(-M')) and `truncField2D - V0` (≤ 1/2 exp(-M'))!
    have ht_half := hearlyfield_half h hh t htT i hi p hp
    have hm1 := hcomp_match hc.1.1 hc.2.2.2.1
    have hm2 := hcomp_match hc.1.2 hc.2.2.2.2
    have hsub_sqr : sqrSet (Rb / 2) ⊆ sqrSet (2 * Rb) := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hL_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (lam * z.1, z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
    have hp1_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2)) :=
      (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.1.continuousOn).1.comp hL_cd
    have hp2_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2)) :=
      (perField2D_smooth_per_odd_and_cm ϱ hRb_pos hΛ₀_pos.le hlam_pos hN_pos hΛ₂_pos.le hc.1.2.continuousOn).1.comp hL_cd
    have htr1_cd : ContDiff ℝ ∞ (truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).1)) :=
      (truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le (by positivity) hc.1.1.continuousOn hc.2.2.2.1).1
    have htr2_cd : ContDiff ℝ ∞ (truncField2D ϱ Rb (Lambda0 L1 j) (fun q => (h.V0 t q).2)) :=
      (truncField2D_smooth_odd_and_sup_bound ϱ hRb_pos hΛ₀_pos.le (by positivity) hc.1.2.continuousOn hc.2.2.2.2).1
    have hfun_eq : (fun z : ℝ × ℝ => lv.nu h.F t • Φ h s (lam * z.1, z.2) - h.V0 t z) =
        fun z => (perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2) - (h.V0 t z).1,
                  perField2D ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn lam hN_pos (Lambda2 L1 j) (lam * z.1, z.2) - (h.V0 t z).2) := by
      ext z <;> simp [hΦ_cancel z]
    rw [hfun_eq]
    have htri : ∀ {a b c : ℝ × ℝ → ℝ},
        ContDiffOn ℝ i a (sqrSet (Rb / 2)) → ContDiffOn ℝ i b (sqrSet (Rb / 2)) →
        ContDiffOn ℝ i c (sqrSet (Rb / 2)) →
        ‖iteratedFDerivWithin ℝ i (fun z => a z - b z) (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') →
        ‖iteratedFDerivWithin ℝ i (fun z => b z - c z) (sqrSet (Rb / 2)) p‖ ≤ (1 / 2) * exp (-M') →
        ‖iteratedFDerivWithin ℝ i (fun z => a z - c z) (sqrSet (Rb / 2)) p‖ ≤ exp (-M') := by
      intro a b c ha hb hc' h1 h2
      have hsum : (fun z => a z - c z) = (fun z => a z - b z) + (fun z => b z - c z) := by
        ext z; simp only [Pi.add_apply]; ring
      rw [hsum, iteratedFDerivWithin_add_apply (ha.sub hb p hp) (hb.sub hc' p hp) (uniqueDiffOn_sqrSet (by positivity)) hp]
      exact (norm_add_le _ _).trans (by linarith only [h1, h2])
    exact iteratedFDerivWithin_prod_norm_le (uniqueDiffOn_sqrSet (by positivity)) hp
      ((hp1_cd.contDiffOn.sub (hc.1.1.mono hsub_sqr)).of_le (by simp))
      ((hp2_cd.contDiffOn.sub (hc.1.2.mono hsub_sqr)).of_le (by simp))
      (exp_pos _).le
      (htri (hp1_cd.contDiffOn.of_le (by simp)) (htr1_cd.contDiffOn.of_le (by simp))
        ((hc.1.1.mono hsub_sqr).of_le (by simp)) hm1 ht_half.1)
      (htri (hp2_cd.contDiffOn.of_le (by simp)) (htr2_cd.contDiffOn.of_le (by simp))
        ((hc.1.2.mono hsub_sqr).of_le (by simp)) hm2 ht_half.2)

/-- Master `(B5.1)` theorem: for `Cm ≥ 160000` and `L1` sufficiently large, `VeFun` and `PhiFun`
satisfy ALL 9 `(B5.1)` obligations of `SlowB5`! -/
theorem fieldInst_all (ϱ : GevreyBump) (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 160000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Ve := VeFun ϱ L1 j
      let Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h),
        ContDiff ℝ ∞ (Ve h t) ∧ ∀ p, Ve h t (-p) = -Ve h t p) ∧
      (∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ve h a.1) a.2) (Icc 0 (t0 h) ×ˢ univ)) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), FieldCmLe m (Ve h t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc 0 (t0 h), ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i (fun z => Ve h t z - h.V0 t z) (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM')) ∧
      (∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0,
        ContDiff ℝ ∞ (Φ h s) ∧ PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (Φ h s) ∧
          ∀ p, Φ h s (-p) = -Φ h s p) ∧
      (∀ h ∈ 𝒦, ∀ i ≤ m, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Φ h a.1) a.2) (Icc (cf h).s0 0 ×ˢ univ)) ∧
      (∀ h ∈ 𝒦, ∀ s ∈ Icc (cf h).s0 0, FieldCmLe m (Φ h s) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ h ∈ 𝒦, ∀ t ∈ Icc (t0 h) lv.T, ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
        ‖iteratedFDerivWithin ℝ i
          (fun z : ℝ × ℝ => lv.nu h.F t • Φ h (lv.s h.F t) ((cf h).lam (lv.s h.F t) * z.1, z.2) - h.V0 t z)
          (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM')) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
          (∀ u ∈ Icc (0 : ℝ) 1,
            FieldCmLe m (fun p => Ve (hn n) (u * t0 (hn n)) p - Ve h (u * t0 h) p) ε ∧
            FieldCmLe m (fun p => Φ (hn n) (timeI (cf (hn n)).s0 (lv.se lamf) u) p -
              Φ h (timeI (cf h).s0 (lv.se lamf) u) p) ε) ∧
          (∀ s ∈ Icc (lv.se lamf) 0, FieldCmLe m (fun p => Φ (hn n) s p - Φ h s p) ε)) := by
  obtain ⟨L1₀, hL1₀, hVe⟩ := fieldInst_Ve ϱ K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m Cm hCm
  obtain ⟨L2₀, hL2₀, hPhiM⟩ := fieldInst_Phi_main ϱ K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m Cm hCm
  obtain ⟨L3₀, hL3₀, hPhiL⟩ := fieldInst_Phi_late ϱ K τ c₁ CV cr Cr lamlo lamhi hCV hcr hlamlo hlamhi m
  refine ⟨max L1₀ (max L2₀ L3₀), hL1₀.trans (le_max_left _ _),
    fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  obtain ⟨hVe_sm, hVe_ct, hVe_bd, hhalf, hVe_err, hVe_tend⟩ :=
    hVe L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_left _ _).trans hL_ge) hlam_lo hlam_hi h𝒦
  obtain ⟨hPhi_sm, hPhi_ct, hPhi_bd, hPhi_tend⟩ :=
    hPhiM L1 j lamf 𝒦 t0 cf hL1 hj (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge) hlam_lo hlam_hi h𝒦
  have hPhi_late :=
    hPhiL L1 j lamf 𝒦 t0 cf hL1 hj (((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge) hlam_lo hlam_hi h𝒦 hhalf
  refine ⟨hVe_sm, hVe_ct, hVe_bd, hVe_err, hPhi_sm, hPhi_ct, hPhi_bd, hPhi_late, ?_⟩
  intro hn h hhn hh hconv ε hε
  obtain ⟨N₁, hN₁⟩ := hVe_tend hn h hhn hh hconv ε hε
  obtain ⟨N₂, hN₂⟩ := hPhi_tend hn h hhn hh hconv ε hε
  exact ⟨max N₁ N₂, fun n hn' =>
    ⟨fun u hu => ⟨hN₁ n ((le_max_left _ _).trans hn') u hu, (hN₂ n ((le_max_right _ _).trans hn')).1 u hu⟩,
     fun s hs => (hN₂ n ((le_max_right _ _).trans hn')).2 s hs⟩⟩

end SQG.Slow
