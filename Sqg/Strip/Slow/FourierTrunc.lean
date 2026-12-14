/-
`sqg.tex`, Section 12 (`s:slow`, lines 2266–2279): 1D/2D Fourier integration by parts,
exact Gevrey-2 Fourier decay `(e:fieldfourier)`, and 2D Fourier truncation preserving
reality and oddness with exact Fourier-inversion error bound `(e:earlyfield)` via Mathlib's
`Continuous.fourierInv_fourier_eq` and `Real.fourier_deriv`.

Flat minimal import (`Sqg.Strip.Slow.WienerAlg` → `Mathlib`) — zero diamond risk.
All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Slow.WienerAlg
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open Real Set MeasureTheory Filter FourierTransform
open Complex (I)
open scoped Topology RealInnerProductSpace

noncomputable section

namespace SQG.Slow

/-! ### 1. 1D `n`-fold Fourier integration by parts & Gevrey-2 decay -/

/-- `n`-fold Fourier integration by parts on `ℝ`:
`𝓕 (iteratedDeriv n f) ξ = (2π i ξ)^n · 𝓕 f ξ`. -/
theorem fourier_iteratedDeriv {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f)
    (hint : ∀ k ≤ n, Integrable (iteratedDeriv k f)) (ξ : ℝ) :
    𝓕 (iteratedDeriv n f) ξ = (2 * ↑π * I * ↑ξ) ^ n * 𝓕 f ξ := by
  induction n generalizing f with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    have hdiff_n : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
    have hstep := Real.fourier_deriv (hint n (Nat.le_succ n)) hdiff_n
      (by simpa [iteratedDeriv_succ] using hint (n + 1) le_rfl)
    have hstep_ξ := congrFun hstep ξ
    rw [← iteratedDeriv_succ] at hstep_ξ
    rw [hstep_ξ, smul_eq_mul,
      ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) (fun k hk => hint k (hk.trans (Nat.le_succ n)))]
    rw [pow_succ']
    ring

/-- Frequency decay bound from `n`-fold integration by parts on `ℝ`:
for `ξ ≠ 0`, `‖𝓕 f ξ‖ ≤ (∫ x, ‖iteratedDeriv n f x‖) / (2π |ξ|)^n`. -/
theorem norm_fourier_le_iteratedDeriv {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f)
    (hint : ∀ k ≤ n, Integrable (iteratedDeriv k f)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (∫ x : ℝ, ‖iteratedDeriv n f x‖) / (2 * π * |ξ|) ^ n := by
  have h1 := fourier_iteratedDeriv hf hint ξ
  have hnorm_fac : ‖(2 * ↑π * I * ↑ξ) ^ n‖ = (2 * π * |ξ|) ^ n := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos pi_pos, mul_one]
  have hpos : 0 < (2 * π * |ξ|) ^ n := pow_pos (by positivity) n
  have h2 := Real.norm_fourier_le_integral_norm (iteratedDeriv n f) ξ
  rw [h1, norm_mul, hnorm_fac] at h2
  rw [le_div_iff₀' hpos]
  exact h2

/-- **1D Gevrey-2 Fourier decay**: if `f : ℝ → ℂ` is `C^∞`, supported in `[-R, R]` (`0 < R`),
and satisfies `‖iteratedDeriv n f x‖ ≤ M * C^(n+1) * (n!)^2 / d^n` everywhere, then
`‖𝓕 f ξ‖ ≤ (2 R M C e²) · exp(-(2/e) √(2π d |ξ| / C))` for all `ξ : ℝ`. -/
theorem gevrey_1d_fourier_decay {f : ℝ → ℂ} {R M C d : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hC : 0 < C) (hd : 0 < d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ x : ℝ, R < |x| → f x = 0)
    (hgev : ∀ (n : ℕ) (x : ℝ), ‖iteratedDeriv n f x‖ ≤ M * C ^ (n + 1) * (Nat.factorial n : ℝ) ^ 2 / d ^ n) :
    ∀ ξ : ℝ, ‖𝓕 f ξ‖ ≤
      (2 * R * M * C * exp 2) * exp (-(2 / exp 1) * √(2 * π * d * |ξ| / C)) := by
  have hsupp_k : ∀ (k : ℕ) (x : ℝ), R < |x| → iteratedDeriv k f x = 0 := by
    intro k x hx
    have hopen : IsOpen {t : ℝ | R < |t|} := isOpen_lt continuous_const continuous_abs
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) (fun t ht => hsupp t ht)
    rw [hev.iteratedDeriv_eq k]
    simp
  have hint_k : ∀ k : ℕ, Integrable (iteratedDeriv k f) ∧
      (∫ x : ℝ, ‖iteratedDeriv k f x‖) ≤
        2 * R * (M * C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 2 / d ^ k) := by
    intro k
    have hcont : Continuous (iteratedDeriv k f) :=
      hf.continuous_iteratedDeriv k (by simp)
    set Bk : ℝ := M * C ^ (k + 1) * (Nat.factorial k : ℝ) ^ 2 / d ^ k
    have hBk_nn : 0 ≤ Bk := by positivity
    have hcomp : HasCompactSupport (iteratedDeriv k f) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx => by
        by_contra hnot
        have hgt : R < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hx (hsupp_k k x hgt)
    refine ⟨hcont.integrable_of_hasCompactSupport hcomp, ?_⟩
    have hdom : ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ (Icc (-R) R).indicator (fun _ => Bk) x := by
      intro x
      by_cases hx : x ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hx]; exact hgev k x
      · rw [Set.indicator_of_notMem hx]
        have hgt : R < |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hsupp_k k x hgt, norm_zero]
    have hI_int : Integrable ((Icc (-R) R).indicator (fun _ => Bk)) volume :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hle := integral_mono (hcont.integrable_of_hasCompactSupport hcomp).norm hI_int hdom
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
    have h2R : R - -R = 2 * R := by ring
    rwa [h2R] at hle
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [abs_zero, mul_zero, zero_div, Real.sqrt_zero, exp_zero, mul_one]
    have h0 := (Real.norm_fourier_le_integral_norm f 0).trans (by
      simpa [iteratedDeriv_zero] using (hint_k 0).2)
    have he2 : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
    calc ‖𝓕 f 0‖ ≤ 2 * R * (M * C) := h0
      _ = 2 * R * M * C * 1 := by ring
      _ ≤ 2 * R * M * C * exp 2 := mul_le_mul_of_nonneg_left he2 (by positivity)
  · have hstep : ∀ n : ℕ, ‖𝓕 f ξ‖ ≤
        (2 * R * M * C) * C ^ n * (Nat.factorial n : ℝ) ^ 2 / (2 * π * d * |ξ|) ^ n := by
      intro n
      have h1 := norm_fourier_le_iteratedDeriv (n := n) (hf.of_le (by simp)) (fun k _ => (hint_k k).1) hξ
      have h2 := div_le_div_of_nonneg_right (hint_k n).2
        (pow_nonneg (show 0 ≤ 2 * π * |ξ| by positivity) n)
      refine (h1.trans h2).trans_eq ?_
      rw [← mul_div_assoc, div_div, pow_succ, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    have hres := gevrey_fourier_decay (v := ‖𝓕 f ξ‖) (A := 2 * R * M * C) (C := C)
      (R := 2 * π * d * |ξ|) (by positivity) hC (by positivity) hstep
    simpa [mul_assoc] using hres

/-! ### 2. 2D Fourier truncation: reality, oddness, exact inversion error & `(e:fieldfourier)` -/

/-- 2D Euclidean plane `EuclideanSpace ℝ (Fin 2)` used for Mathlib's 2D Fourier inversion. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Frequency-truncated inverse Fourier transform of a real function `f : E2 → ℝ` onto a
measurable frequency set `S : Set E2`. -/
def fourierTrunc2D (S : Set E2) (f : E2 → ℝ) (v : E2) : ℝ :=
  (∫ w in S, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * 𝓕 (fun x : E2 => (f x : ℂ)) w).re

/-- Hermitian symmetry of the 2D Fourier transform of a real function:
`𝓕 f(-w) = conj(𝓕 f(w))`. -/
theorem fourier2D_real_conj (f : E2 → ℝ) (w : E2) :
    𝓕 (fun x : E2 => (f x : ℂ)) (-w) = starRingEnd ℂ (𝓕 (fun x : E2 => (f x : ℂ)) w) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right, mul_neg,
    Complex.conj_ofReal, Complex.conj_I]
  congr 2; push_cast; ring

/-- For an odd real function `f : E2 → ℝ`, `𝓕 f` is odd and purely imaginary (`Re = 0`). -/
theorem fourier2D_odd_imag {f : E2 → ℝ} (hodd : ∀ x : E2, f (-x) = -f x) (w : E2) :
    𝓕 (fun x : E2 => (f x : ℂ)) (-w) = -𝓕 (fun x : E2 => (f x : ℂ)) w ∧
    (𝓕 (fun x : E2 => (f x : ℂ)) w).re = 0 := by
  have hneg : 𝓕 (fun x : E2 => (f x : ℂ)) (-w) = -𝓕 (fun x : E2 => (f x : ℂ)) w := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg]
    rw [← integral_neg_eq_self (fun x : E2 =>
      Complex.exp (↑(-2 * π * ⟪x, -w⟫) * I) • (f x : ℂ))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, inner_neg_left, inner_neg_right, neg_neg, hodd x, Complex.ofReal_neg,
      mul_neg]
  refine ⟨hneg, ?_⟩
  have hconj := fourier2D_real_conj f w
  rw [hneg] at hconj
  have hre := congrArg Complex.re hconj
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

private lemma integral_conj_eq_self {S : Set E2} {g : E2 → ℂ}
    (hneg : (∫ w in S, g (-w)) = ∫ w in S, g w)
    (hconj : ∀ w, starRingEnd ℂ (g (-w)) = g w) :
    starRingEnd ℂ (∫ w in S, g w) = ∫ w in S, g w := by
  calc starRingEnd ℂ (∫ w in S, g w)
      = starRingEnd ℂ (∫ w in S, g (-w)) := congrArg (starRingEnd ℂ) hneg.symm
    _ = ∫ w in S, starRingEnd ℂ (g (-w)) := (integral_conj (f := fun w => g (-w))).symm
    _ = ∫ w in S, g w := integral_congr_ae (ae_of_all _ fun w => hconj w)

/-- For a measurable symmetric frequency set `S` (`-S = S`) and an odd real function `f : E2 → ℝ`,
the Fourier truncation `fourierTrunc2D S f` is **odd** and equals the exact complex truncated
integral (its imaginary part vanishes identically!). -/
theorem fourierTrunc2D_real_and_odd {S : Set E2} (hSm : MeasurableSet S)
    (hS : ∀ w, -w ∈ S ↔ w ∈ S) {f : E2 → ℝ} (hodd : ∀ x : E2, f (-x) = -f x) (v : E2) :
    ((fourierTrunc2D S f v : ℂ)) =
      (∫ w in S, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * 𝓕 (fun x : E2 => (f x : ℂ)) w) ∧
    fourierTrunc2D S f (-v) = -fourierTrunc2D S f v := by
  let g : E2 → ℂ := fun w => Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * 𝓕 (fun x : E2 => (f x : ℂ)) w
  have hg_conj : ∀ w : E2, starRingEnd ℂ (g (-w)) = g w := by
    intro w
    dsimp only [g]
    rw [map_mul, ← Complex.exp_conj, fourier2D_real_conj f w]
    simp only [inner_neg_right, mul_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    congr 2; push_cast; ring
  have hind_neg : ∀ w : E2, S.indicator g (-w) = S.indicator (fun u => g (-u)) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem ((hS w).2 hw), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (fun h => hw ((hS w).1 h)), Set.indicator_of_notMem hw]
  have hneg_int : (∫ w in S, g (-w)) = ∫ w in S, g w := by
    rw [← integral_indicator hSm, ← integral_indicator hSm]
    let negE : E2 ≃ₗᵢ[ℝ] E2 := LinearIsometryEquiv.neg ℝ
    have hcomp := negE.measurePreserving.integral_comp negE.toHomeomorph.measurableEmbedding
      (S.indicator g)
    refine (integral_congr_ae (ae_of_all _ fun w => (hind_neg w).symm)).trans ?_
    exact hcomp
  have hconj_eq : starRingEnd ℂ (∫ w in S, g w) = ∫ w in S, g w :=
    integral_conj_eq_self hneg_int hg_conj
  have him_zero : (∫ w in S, g w).im = 0 := by
    have him := congrArg Complex.im hconj_eq
    simp only [Complex.conj_im] at him
    linarith
  have hreal : ((fourierTrunc2D S f v : ℂ)) = ∫ w in S, g w := by
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im, him_zero]
  refine ⟨hreal, ?_⟩
  unfold fourierTrunc2D
  have hneg_v : (∫ w in S, Complex.exp (↑(2 * π * ⟪-v, w⟫) * I) *
      𝓕 (fun x : E2 => (f x : ℂ)) w) = -(∫ w in S, g w) := by
    rw [← hneg_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only [g]
    rw [(fourier2D_odd_imag hodd w).1]
    simp only [inner_neg_left, inner_neg_right, mul_neg, neg_neg]
  rw [hneg_v, Complex.neg_re]

/-- **Exact 2D Fourier truncation error** (`(e:earlyfield)`, `sqg.tex` line 2240) via Mathlib's
`Continuous.fourierInv_fourier_eq`: for continuous integrable `f : E2 → ℝ` with integrable `𝓕 f`
and measurable symmetric `S`,
`|fourierTrunc2D S f v - f v| ≤ ∫ w in Sᶜ, ‖𝓕 f w‖`. -/
theorem fourierTrunc2D_sub_le {S : Set E2} (hSm : MeasurableSet S)
    {f : E2 → ℝ} (hcont : Continuous f) (hf_int : Integrable f)
    (hhat_int : Integrable (𝓕 (fun x : E2 => (f x : ℂ)))) (v : E2) :
    |fourierTrunc2D S f v - f v| ≤ ∫ w in Sᶜ, ‖𝓕 (fun x : E2 => (f x : ℂ)) w‖ := by
  let fℂ : E2 → ℂ := fun x => (f x : ℂ)
  have hfℂ_cont : Continuous fℂ := Complex.continuous_ofReal.comp hcont
  have hfℂ_int : Integrable fℂ := hf_int.ofReal
  have hinv := hfℂ_cont.fourierInv_fourier_eq hfℂ_int hhat_int
  have hfv : (f v : ℂ) = ∫ w : E2, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * 𝓕 fℂ w := by
    have h1 : 𝓕⁻ (𝓕 fℂ) v = fℂ v := congrFun hinv v
    rw [Real.fourierInv_eq'] at h1
    change fℂ v = _
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm w v]
  let g : E2 → ℂ := fun w => Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * 𝓕 fℂ w
  have hg_int : Integrable g := by
    have h1 : Integrable (fun w : E2 => ‖𝓕 fℂ w‖) := hhat_int.norm
    have hmeas : AEStronglyMeasurable g volume := by
      have hc : Continuous (fun w : E2 => Complex.exp (↑(2 * π * ⟪v, w⟫) * I)) := by fun_prop
      exact hc.aestronglyMeasurable.mul hhat_int.aestronglyMeasurable
    refine h1.mono' hmeas (ae_of_all _ fun w => ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : (∫ w in S, g w) + (∫ w in Sᶜ, g w) = ∫ w : E2, g w :=
    integral_add_compl hSm hg_int
  have hdiff : (∫ w in S, g w) - (f v : ℂ) = -(∫ w in Sᶜ, g w) := by
    rw [hfv, ← hsplit]; ring
  have hre_diff : fourierTrunc2D S f v - f v = (-(∫ w in Sᶜ, g w)).re := by
    unfold fourierTrunc2D
    have := congrArg Complex.re hdiff
    simpa only [Complex.sub_re, Complex.ofReal_re] using this
  rw [hre_diff, Complex.neg_re, abs_neg]
  calc |(∫ w in Sᶜ, g w).re| ≤ ‖∫ w in Sᶜ, g w‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ w in Sᶜ, ‖g w‖ := norm_integral_le_integral_norm _
    _ = ∫ w in Sᶜ, ‖𝓕 fℂ w‖ := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Measure-preserving equivalence `E2 ≃ᵐ ℝ × ℝ` (via `PiLp.toLp` and `finTwoArrow`). -/
def e2ProdEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

lemma volume_preserving_e2Prod : MeasurePreserving e2ProdEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- Coordinate-0 `n`-fold Fourier integration by parts on `E2`. -/
theorem fourier2D_ibp_coord0 {f : E2 → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) (w : E2) :
    (2 * π * |w 0|) ^ n * ‖𝓕 f w‖ ≤
      ∫ v : E2, ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0)‖ := by
  have hprod_to : ∀ p : ℝ × ℝ, e2ProdEquiv.symm p 0 = p.1 ∧ e2ProdEquiv.symm p 1 = p.2 := by
    intro p; constructor <;> rfl
  have hinner : ∀ p : ℝ × ℝ, ⟪e2ProdEquiv.symm p, w⟫ = p.1 * w 0 + p.2 * w 1 := by
    intro p
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, (hprod_to p).1, (hprod_to p).2, mul_comm]
  have hsymm_contDiff : ContDiff ℝ (⊤ : ℕ∞) (e2ProdEquiv.symm : ℝ × ℝ → E2) := by
    let L : ℝ × ℝ →L[ℝ] E2 :=
      ContinuousLinearMap.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
        (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)))
    have hL : (e2ProdEquiv.symm : ℝ × ℝ → E2) = L := by
      ext p i; fin_cases i <;> rfl
    rw [hL]; exact L.contDiff
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f (e2ProdEquiv.symm p)) :=
    hf.comp hsymm_contDiff
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R > 0, ∀ p : ℝ × ℝ,
      (R < |p.1| ∨ R < |p.2|) → f (e2ProdEquiv.symm p) = 0 := by
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : E2)
    refine ⟨max M 1, by positivity, fun p hp => ?_⟩
    by_contra hne
    have hmem : e2ProdEquiv.symm p ∈ Metric.closedBall (0 : E2) M := hM (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h0 : |p.1| ≤ ‖e2ProdEquiv.symm p‖ := by
      have := PiLp.norm_apply_le (e2ProdEquiv.symm p) 0
      simpa [(hprod_to p).1] using this
    have h1 : |p.2| ≤ ‖e2ProdEquiv.symm p‖ := by
      have := PiLp.norm_apply_le (e2ProdEquiv.symm p) 1
      simpa [(hprod_to p).2] using this
    rcases hp with h | h <;> linarith [le_max_left M 1]
  have hslice_int : ∀ (g : ℝ × ℝ → ℂ), Continuous g →
      (∀ p : ℝ × ℝ, (R < |p.1| ∨ R < |p.2|) → g p = 0) → Integrable g := by
    intro g hgc hgs
    have hcs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
        fun p hp => by
          by_contra hnot
          have hgt : R < |p.1| ∨ R < |p.2| := by
            simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          exact hp (hgs p hgt)
    exact hgc.integrable_of_hasCompactSupport hcs
  have hcont_d0 : Continuous (fun p : ℝ × ℝ =>
      iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1) := by
    have heq : ∀ m : ℕ, ∀ p : ℝ × ℝ,
        iteratedDeriv m (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1 =
          iteratedFDeriv ℝ m (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q)) p (fun _ => (1, 0)) := by
      intro m
      induction m with
      | zero => intro p; simp [iteratedDeriv_zero]
      | succ k ih =>
        intro p
        rw [iteratedDeriv_succ]
        have hfun : iteratedDeriv k (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) =
            fun t : ℝ => iteratedFDeriv ℝ k (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q)) (t, p.2)
              (fun _ => (1, 0)) := by
          ext t; exact ih (t, p.2)
        rw [hfun]
        have hcd_k : ContDiff ℝ 1 (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q))) :=
          (hg_cd.iteratedFDeriv_right (m := 1) (by simp)).of_le le_rfl
        have h1 := (hcd_k.differentiable one_ne_zero (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
          LinearMap.mkContinuous
            { toFun := fun L => L (fun _ => (1, 0))
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            1 (fun L => by
              have h10 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
              simpa [h10] using L.le_opNorm (fun _ => ((1, 0) : ℝ × ℝ)))
        have hderiv : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ k
            (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q)) (t, p.2) (fun _ => (1, 0)))
            (fderiv ℝ (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q))) (p.1, p.2)
              (1, 0) (fun _ => (1, 0))) p.1 :=
          ev.hasFDerivAt.comp_hasDerivAt p.1 h1
        rw [hderiv.deriv, iteratedFDeriv_succ_apply_left]; rfl
    have heq_fun : (fun p : ℝ × ℝ => iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1) =
        fun p : ℝ × ℝ => iteratedFDeriv ℝ n (fun q : ℝ × ℝ => f (e2ProdEquiv.symm q)) p
          (fun _ => (1, 0)) := funext (heq n)
    rw [heq_fun]
    let evn : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun L => L (fun _ => (1, 0))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun L => by
          have h10 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
          simpa [h10] using L.le_opNorm (fun _ => ((1, 0) : ℝ × ℝ)))
    exact evn.continuous.comp (hg_cd.continuous_iteratedFDeriv (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
  have hsupp_d0 : ∀ p : ℝ × ℝ, (R < |p.1| ∨ R < |p.2|) →
      iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1 = 0 := by
    intro p hp
    rcases hp with h1 | h2
    · have hopen : IsOpen {t : ℝ | R < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) =ᶠ[𝓝 p.1] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds h1) fun t ht => hR_supp (t, p.2) (Or.inl ht)
      rw [hev.iteratedDeriv_eq n]; simp
    · have heq0 : (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) = fun _ => (0 : ℂ) := by
        ext t; exact hR_supp (t, p.2) (Or.inr h2)
      rw [heq0]; simp
  have hd0_int : Integrable (fun p : ℝ × ℝ =>
      ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1‖) :=
    (hslice_int _ hcont_d0 hsupp_d0).norm
  have hF_fub : 𝓕 f w = ∫ y : ℝ, Complex.exp (↑(-2 * π * (y * w 1)) * I) *
      𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0) := by
    rw [Real.fourier_eq', ← volume_preserving_e2Prod.symm.integral_comp
      e2ProdEquiv.symm.measurableEmbedding]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (↑(-2 * π * (p.1 * w 0 + p.2 * w 1)) * I) * f (e2ProdEquiv.symm p)) :=
      hslice_int _ (by fun_prop) fun p hp => by rw [hR_supp p hp, mul_zero]
    have heq_f : (fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * ⟪e2ProdEquiv.symm p, w⟫) * I) •
        f (e2ProdEquiv.symm p)) =
        fun p : ℝ × ℝ => Complex.exp (↑(-2 * π * (p.1 * w 0 + p.2 * w 1)) * I) *
          f (e2ProdEquiv.symm p) := by
      ext p; rw [hinner p, smul_eq_mul]
    rw [heq_f, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hbound : (2 * π * |w 0|) ^ n * ‖𝓕 f w‖ ≤
      ∫ y : ℝ, ∫ x : ℝ, ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, y))) x‖ := by
    by_cases hw0 : w 0 = 0
    · cases n with
      | zero =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        have h1 := Real.norm_fourier_le_integral_norm f w
        rw [← volume_preserving_e2Prod.symm.integral_comp e2ProdEquiv.symm.measurableEmbedding] at h1
        have hi : Integrable (fun p : ℝ × ℝ => ‖f (e2ProdEquiv.symm p)‖) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact (hslice_int _ hg_cd.continuous hR_supp).norm
        rw [Measure.volume_eq_prod, integral_prod_symm _ hi] at h1
        exact h1
      | succ n =>
        simp only [hw0, abs_zero, mul_zero, zero_pow (Nat.succ_ne_zero n), zero_mul]
        exact integral_nonneg fun y => integral_nonneg fun x => norm_nonneg _
    · rw [hF_fub]
      have hstep : ∀ y : ℝ, (2 * π * |w 0|) ^ n *
          ‖Complex.exp (↑(-2 * π * (y * w 1)) * I) *
            𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)‖ ≤
          ∫ x : ℝ, ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, y))) x‖ := by
        intro y
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hcd_x : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) :=
          hg_cd.comp (contDiff_id.prodMk contDiff_const)
        have hint_x : ∀ k ≤ n, Integrable (iteratedDeriv k (fun x : ℝ => f (e2ProdEquiv.symm (x, y)))) := by
          intro k _
          have hc := hcd_x.continuous_iteratedDeriv k (by simp)
          have hcs : HasCompactSupport (iteratedDeriv k (fun x : ℝ => f (e2ProdEquiv.symm (x, y)))) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx => by
              by_contra hnot
              have hgt : R < |x| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
                rcases hnot with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hopen : IsOpen {t : ℝ | R < |t|} := isOpen_lt continuous_const continuous_abs
              have hev : (fun t : ℝ => f (e2ProdEquiv.symm (t, y))) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
                Filter.eventually_of_mem (hopen.mem_nhds hgt) fun t ht => hR_supp (t, y) (Or.inl ht)
              exact hx (by rw [hev.iteratedDeriv_eq k]; simp)
          exact hc.integrable_of_hasCompactSupport hcs
        have h1d := norm_fourier_le_iteratedDeriv (hcd_x.of_le (by simp)) hint_x hw0
        have hpos : 0 < (2 * π * |w 0|) ^ n := pow_pos (by positivity) n
        exact (le_div_iff₀' hpos).1 h1d
      have hLHS_int : Integrable (fun y : ℝ => (2 * π * |w 0|) ^ n *
          ‖Complex.exp (↑(-2 * π * (y * w 1)) * I) *
            𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)‖) := by
        have hd0_int_prod : Integrable (fun p : ℝ × ℝ =>
            ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1‖)
            (volume.prod volume) := by
          rwa [← Measure.volume_eq_prod]
        refine (hd0_int_prod.integral_prod_right).mono' ?_ (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hstep y)
        have hmeas_F : AEStronglyMeasurable
            (fun y : ℝ => 𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)) volume := by
          have h1 : Continuous (fun p : ℝ × ℝ =>
              Complex.exp (↑(-2 * π * (p.1 * w 0)) * I) * f (e2ProdEquiv.symm p)) := by fun_prop
          have h2 : (fun y : ℝ => 𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)) =
              fun y : ℝ => ∫ x : ℝ, Complex.exp (↑(-2 * π * (x * w 0)) * I) *
                f (e2ProdEquiv.symm (x, y)) := by
            ext y; rw [Real.fourier_eq']
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm x (w 0)]
          rw [h2]
          exact (StronglyMeasurable.integral_prod_left' h1.stronglyMeasurable).aestronglyMeasurable
        have hc1 : Continuous (fun y : ℝ => Complex.exp (↑(-2 * π * (y * w 1)) * I)) := by fun_prop
        exact (hc1.aestronglyMeasurable.mul hmeas_F).norm.const_mul _
      have hd0_int_prod : Integrable (fun p : ℝ × ℝ =>
          ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, p.2))) p.1‖)
          (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      calc (2 * π * |w 0|) ^ n * ‖∫ y : ℝ, Complex.exp (↑(-2 * π * (y * w 1)) * I) *
            𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)‖
          ≤ (2 * π * |w 0|) ^ n * ∫ y : ℝ, ‖Complex.exp (↑(-2 * π * (y * w 1)) * I) *
              𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ = ∫ y : ℝ, (2 * π * |w 0|) ^ n * ‖Complex.exp (↑(-2 * π * (y * w 1)) * I) *
              𝓕 (fun x : ℝ => f (e2ProdEquiv.symm (x, y))) (w 0)‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ y : ℝ, ∫ x : ℝ, ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, y))) x‖ :=
            integral_mono hLHS_int hd0_int_prod.integral_prod_right hstep
  refine hbound.trans_eq ?_
  rw [← volume_preserving_e2Prod.symm.integral_comp e2ProdEquiv.symm.measurableEmbedding,
    Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  rfl

/-- Coordinate swap linear isometry `(x, y) ↦ (y, x)` on `E2`. -/
def swapE2 : E2 ≃ₗᵢ[ℝ] E2 where
  toFun v := WithLp.toLp 2 ![v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖v 1‖ ^ 2 + ‖v 0‖ ^ 2) = √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    congr 1; ring

/-- Coordinate-1 `n`-fold Fourier integration by parts on `E2` (from `fourier2D_ibp_coord0`
via the coordinate swap isometry `swapE2`). -/
theorem fourier2D_ibp_coord1 {f : E2 → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f) (w : E2) :
    (2 * π * |w 1|) ^ n * ‖𝓕 f w‖ ≤
      ∫ v : E2, ‖iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1)‖ := by
  have hswap0 : ∀ v : E2, (swapE2 v) 0 = v 1 := fun _ => rfl
  have hswap1 : ∀ v : E2, (swapE2 v) 1 = v 0 := fun _ => rfl
  have hswap_invol : ∀ v : E2, swapE2 (swapE2 v) = v := fun v => by
    ext i; fin_cases i <;> rfl
  have hswap_pair : ∀ x y : ℝ, swapE2 (e2ProdEquiv.symm (x, y)) = e2ProdEquiv.symm (y, x) := by
    intro x y; ext i; fin_cases i <;> rfl
  have hf_swap : ContDiff ℝ (⊤ : ℕ∞) (f ∘ swapE2) := hf.comp swapE2.toContinuousLinearMap.contDiff
  have hsupp_swap : HasCompactSupport (f ∘ swapE2) :=
    hsupp.comp_homeomorph swapE2.toHomeomorph
  have h0 := fourier2D_ibp_coord0 (n := n) hf_swap hsupp_swap (swapE2 w)
  rw [hswap0 w, Real.fourier_comp_linearIsometry swapE2 f (swapE2 w), hswap_invol w] at h0
  refine h0.trans_eq ?_
  have hmp : MeasurePreserving swapE2 volume volume := swapE2.measurePreserving
  rw [← hmp.integral_comp swapE2.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [Function.comp_apply, hswap0, hswap1, hswap_pair]

private lemma deriv_ofReal_comp (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s : ℝ => (g s : ℂ)) t = ((deriv g t : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g t
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun s : ℝ => (g s : ℂ)) t := by
      intro hc
      have hre : DifferentiableAt ℝ (fun s : ℝ => ((g s : ℂ)).re) t :=
        Complex.reCLM.differentiableAt.comp t hc
      exact hg (by simpa using hre)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hnd,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => (g s : ℂ)) t = ((iteratedDeriv n g t : ℝ) : ℂ) := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ => (g s : ℂ)) =
        fun s : ℝ => ((iteratedDeriv k g s : ℝ) : ℂ) := funext ih
    rw [hfun, deriv_ofReal_comp]

/-- **2D Gevrey-2 Fourier decay `(e:fieldfourier)`** (`sqg.tex` line 2270):
if `f : E2 → ℝ` is `C^∞`, supported in `{v | |v 0| ≤ 2 Rb ∧ |v 1| ≤ 2 Rb}` (`0 < Rb`), and
for every `n : ℕ` and `v : E2`, both coordinate `n`-th derivatives are bounded by
`M * C^(n+1) * (n!)^2 / d^n`, then for every `w : E2`:
`‖𝓕 f w‖ ≤ (16 Rb² M C e²) · exp(-(2/e) √(π d (|w 0| + |w 1|) / C))`. -/
theorem gevrey_2d_fourier_decay {f : E2 → ℝ} {Rb M C d : ℝ}
    (hRb : 0 < Rb) (hM : 0 ≤ M) (hC : 0 < C) (hd : 0 < d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ v : E2, (2 * Rb < |v 0| ∨ 2 * Rb < |v 1|) → f v = 0)
    (hgev0 : ∀ (n : ℕ) (v : E2),
      |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0)| ≤
        M * C ^ (n + 1) * (Nat.factorial n : ℝ) ^ 2 / d ^ n)
    (hgev1 : ∀ (n : ℕ) (v : E2),
      |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1)| ≤
        M * C ^ (n + 1) * (Nat.factorial n : ℝ) ^ 2 / d ^ n) (w : E2) :
    ‖𝓕 (fun v : E2 => (f v : ℂ)) w‖ ≤
      (16 * Rb ^ 2 * M * C * exp 2) *
        exp (-(2 / exp 1) * √(π * d * (|w 0| + |w 1|) / C)) := by
  let fℂ : E2 → ℂ := fun v => (f v : ℂ)
  have hfℂ : ContDiff ℝ (⊤ : ℕ∞) fℂ := Complex.ofRealCLM.contDiff.comp hf
  let box : Set E2 := e2ProdEquiv ⁻¹' (Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb))
  have hbox_meas : MeasurableSet box :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage e2ProdEquiv.measurable
  have hbox_vol : volume.real box = 16 * Rb ^ 2 := by
    have h1 := volume_preserving_e2Prod.measure_preimage
      (s := Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb))
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, h1, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbox_comp : IsCompact box := by
    have hcont : Continuous (e2ProdEquiv.symm : ℝ × ℝ → E2) := by
      let L : ℝ × ℝ →L[ℝ] E2 :=
        ContinuousLinearMap.comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
          (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)))
      have hL : (e2ProdEquiv.symm : ℝ × ℝ → E2) = L := by ext p i; fin_cases i <;> rfl
      rw [hL]; exact L.continuous
    have himg : box = e2ProdEquiv.symm '' (Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb)) := by
      ext v; constructor
      · intro hv; exact ⟨e2ProdEquiv v, hv, e2ProdEquiv.symm_apply_apply v⟩
      · rintro ⟨p, hp, rfl⟩; simpa [box] using hp
    rw [himg]
    exact ((isCompact_Icc.prod isCompact_Icc).image hcont)
  have hmem_box : ∀ v : E2, v ∉ box → 2 * Rb < |v 0| ∨ 2 * Rb < |v 1| := by
    intro v hv
    simp only [box, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hv
    have h0 : (e2ProdEquiv v).1 = v 0 := rfl
    have h1 : (e2ProdEquiv v).2 = v 1 := rfl
    rw [h0, h1] at hv
    rcases hv with (h | h) | (h | h)
    · left; rw [abs_of_neg (by linarith)]; linarith
    · left; rw [abs_of_pos (by linarith)]; linarith
    · right; rw [abs_of_neg (by linarith)]; linarith
    · right; rw [abs_of_pos (by linarith)]; linarith
  have hsuppℂ : HasCompactSupport fℂ :=
    HasCompactSupport.of_support_subset_isCompact hbox_comp fun v hv => by
      by_contra hnot
      exact hv (by simp [fℂ, hsupp v (hmem_box v hnot)])
  -- Helper: bounding `∫ v : E2, ‖g v‖` when `g` vanishes outside `box` and `‖g v‖ ≤ B`
  have hint_box : ∀ (g : E2 → ℝ), (∀ v, 0 ≤ g v) → (∀ v, g v ≤ M * C ^ 1 * 1 / 1 ∨ True) →
      ∀ (B : ℝ), 0 ≤ B → (∀ v ∈ box, g v ≤ B) → (∀ v, v ∉ box → g v = 0) →
      Integrable g → (∫ v : E2, g v) ≤ 16 * Rb ^ 2 * B := by
    intro g _ _ B hB hB_on hzero hg_int
    have hdom : ∀ v : E2, g v ≤ box.indicator (fun _ => B) v := fun v => by
      by_cases hv : v ∈ box
      · rw [Set.indicator_of_mem hv]; exact hB_on v hv
      · rw [Set.indicator_of_notMem hv, hzero v hv]
    have hbox_fin : volume box ≠ ⊤ := by
      have h1 := volume_preserving_e2Prod.measure_preimage
        (s := Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb))
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      rw [h1, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hI_int : Integrable (box.indicator (fun _ => B)) volume :=
      (integrableOn_const hbox_fin).integrable_indicator hbox_meas
    have hle := integral_mono hg_int hI_int hdom
    rw [integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, hbox_vol] at hle
    exact hle
  -- Check `|w 0| + |w 1| = 0` vs `> 0`
  by_cases hw0 : |w 0| + |w 1| = 0
  · rw [hw0, mul_zero, zero_div, Real.sqrt_zero, mul_zero, exp_zero, mul_one]
    have h0 := Real.norm_fourier_le_integral_norm fℂ w
    have hbd : (∫ v : E2, ‖fℂ v‖) ≤ 16 * Rb ^ 2 * (M * C) := by
      apply hint_box (fun v => ‖fℂ v‖) (fun _ => norm_nonneg _) (fun _ => Or.inr trivial) (M * C)
        (by positivity)
      · intro v _
        have h := hgev0 0 v
        simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one,
          pow_zero, div_one] at h
        have hv : e2ProdEquiv.symm (v 0, v 1) = v := e2ProdEquiv.symm_apply_apply v
        rw [hv] at h
        simpa [fℂ] using h
      · intro v hv; simp [fℂ, hsupp v (hmem_box v hv)]
      · exact (hfℂ.continuous.integrable_of_hasCompactSupport hsuppℂ).norm
    have he2 : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num)
    calc ‖𝓕 fℂ w‖ ≤ 16 * Rb ^ 2 * (M * C) := h0.trans hbd
      _ = 16 * Rb ^ 2 * M * C * 1 := by ring
      _ ≤ 16 * Rb ^ 2 * M * C * exp 2 := mul_le_mul_of_nonneg_left he2 (by positivity)
  · have hsum_pos : 0 < |w 0| + |w 1| :=
      lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hw0)
    -- Apply `gevrey_fourier_decay` with `A = 16 Rb² M C`, `R = π d (|w 0| + |w 1|)`!
    have hstep : ∀ n : ℕ, ‖𝓕 fℂ w‖ ≤
        (16 * Rb ^ 2 * M * C) * C ^ n * (Nat.factorial n : ℝ) ^ 2 /
          (π * d * (|w 0| + |w 1|)) ^ n := by
      intro n
      set Bn : ℝ := M * C ^ (n + 1) * (Nat.factorial n : ℝ) ^ 2 / d ^ n
      have hBn_nn : 0 ≤ Bn := by positivity
      -- Pick the larger coordinate `|w 0| ≥ (|w 0| + |w 1|)/2` or `|w 1| ≥ (|w 0| + |w 1|)/2`
      rcases le_total |w 1| |w 0| with h01 | h10
      · have hbig : (|w 0| + |w 1|) / 2 ≤ |w 0| := by linarith
        have hpos : 0 < (π * (|w 0| + |w 1|)) ^ n := pow_pos (by positivity) n
        have hpow_le : (π * (|w 0| + |w 1|)) ^ n ≤ (2 * π * |w 0|) ^ n :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [pi_pos]) n
        have hibp := fourier2D_ibp_coord0 (n := n) hfℂ hsuppℂ w
        have hint_bd : (∫ v : E2, ‖iteratedDeriv n (fun t : ℝ => fℂ (e2ProdEquiv.symm (t, v 1))) (v 0)‖) ≤
            16 * Rb ^ 2 * Bn := by
          have hcomp_re : ∀ v : E2, ‖iteratedDeriv n (fun t : ℝ => fℂ (e2ProdEquiv.symm (t, v 1))) (v 0)‖ =
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0)| := by
            intro v
            rw [iteratedDeriv_ofReal_comp n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0),
              Complex.norm_real, Real.norm_eq_abs]
          simp_rw [hcomp_re]
          -- Bound by `16 Rb² * Bn` via `integral_le` on `box`
          have hzero : ∀ v : E2, v ∉ box →
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0)| = 0 := by
            intro v hv
            rcases hmem_box v hv with h1 | h2
            · have hopen : IsOpen {t : ℝ | 2 * Rb < |t|} := isOpen_lt continuous_const continuous_abs
              have hev : (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) =ᶠ[𝓝 (v 0)] fun _ => (0 : ℝ) :=
                Filter.eventually_of_mem (hopen.mem_nhds h1) fun t ht =>
                  hsupp (e2ProdEquiv.symm (t, v 1)) (Or.inl ht)
              rw [hev.iteratedDeriv_eq n]; simp
            · have heq0 : (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) = fun _ => (0 : ℝ) := by
                ext t; exact hsupp (e2ProdEquiv.symm (t, v 1)) (Or.inr h2)
              rw [heq0]; simp
          by_cases hint : Integrable (fun v : E2 =>
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (t, v 1))) (v 0)|)
          · exact hint_box _ (fun _ => abs_nonneg _) (fun _ => Or.inr trivial) Bn hBn_nn
              (fun v _ => hgev0 n v) hzero hint
          · rw [integral_undef hint]; positivity
        have hmul_le : (π * (|w 0| + |w 1|)) ^ n * ‖𝓕 fℂ w‖ ≤ 16 * Rb ^ 2 * Bn :=
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans (hibp.trans hint_bd)
        have hdiv : ‖𝓕 fℂ w‖ ≤ (16 * Rb ^ 2 * Bn) / (π * (|w 0| + |w 1|)) ^ n :=
          (le_div_iff₀' hpos).2 hmul_le
        refine hdiv.trans_eq ?_
        dsimp only [Bn]
        rw [← mul_div_assoc, div_div, pow_succ, mul_pow, mul_pow, mul_pow]
        ring
      · have hbig : (|w 0| + |w 1|) / 2 ≤ |w 1| := by linarith
        have hpos : 0 < (π * (|w 0| + |w 1|)) ^ n := pow_pos (by positivity) n
        have hpow_le : (π * (|w 0| + |w 1|)) ^ n ≤ (2 * π * |w 1|) ^ n :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [pi_pos]) n
        have hibp := fourier2D_ibp_coord1 (n := n) hfℂ hsuppℂ w
        have hint_bd : (∫ v : E2, ‖iteratedDeriv n (fun t : ℝ => fℂ (e2ProdEquiv.symm (v 0, t))) (v 1)‖) ≤
            16 * Rb ^ 2 * Bn := by
          have hcomp_re : ∀ v : E2, ‖iteratedDeriv n (fun t : ℝ => fℂ (e2ProdEquiv.symm (v 0, t))) (v 1)‖ =
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1)| := by
            intro v
            rw [iteratedDeriv_ofReal_comp n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1),
              Complex.norm_real, Real.norm_eq_abs]
          simp_rw [hcomp_re]
          have hzero : ∀ v : E2, v ∉ box →
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1)| = 0 := by
            intro v hv
            rcases hmem_box v hv with h1 | h2
            · have heq0 : (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) = fun _ => (0 : ℝ) := by
                ext t; exact hsupp (e2ProdEquiv.symm (v 0, t)) (Or.inl h1)
              rw [heq0]; simp
            · have hopen : IsOpen {t : ℝ | 2 * Rb < |t|} := isOpen_lt continuous_const continuous_abs
              have hev : (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) =ᶠ[𝓝 (v 1)] fun _ => (0 : ℝ) :=
                Filter.eventually_of_mem (hopen.mem_nhds h2) fun t ht =>
                  hsupp (e2ProdEquiv.symm (v 0, t)) (Or.inr ht)
              rw [hev.iteratedDeriv_eq n]; simp
          by_cases hint : Integrable (fun v : E2 =>
              |iteratedDeriv n (fun t : ℝ => f (e2ProdEquiv.symm (v 0, t))) (v 1)|)
          · exact hint_box _ (fun _ => abs_nonneg _) (fun _ => Or.inr trivial) Bn hBn_nn
              (fun v _ => hgev1 n v) hzero hint
          · rw [integral_undef hint]; positivity
        have hmul_le : (π * (|w 0| + |w 1|)) ^ n * ‖𝓕 fℂ w‖ ≤ 16 * Rb ^ 2 * Bn :=
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans (hibp.trans hint_bd)
        have hdiv : ‖𝓕 fℂ w‖ ≤ (16 * Rb ^ 2 * Bn) / (π * (|w 0| + |w 1|)) ^ n :=
          (le_div_iff₀' hpos).2 hmul_le
        refine hdiv.trans_eq ?_
        dsimp only [Bn]
        rw [← mul_div_assoc, div_div, pow_succ, mul_pow, mul_pow, mul_pow]
        ring
    have hres := gevrey_fourier_decay (v := ‖𝓕 fℂ w‖) (A := 16 * Rb ^ 2 * M * C) (C := C)
      (R := π * d * (|w 0| + |w 1|)) (by positivity) hC (by positivity) hstep
    simpa [mul_assoc] using hres

/-! ### 3. Stretched-exponential 1D & 2D tail integral bounds -/

/-- Exact 1D stretched-exponential integral on `(0, ∞)`:
`∫_{x > 0} exp(-β √x) dx = 2 / β²` for `β > 0`. -/
theorem integrableOn_exp_neg_sqrt_Ioi {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ => exp (-β * √x)) (Ioi 0) volume ∧
    (∫ x in Ioi (0 : ℝ), exp (-β * √x)) = 2 / β ^ 2 := by
  let g : ℝ → ℝ := fun x => -(2 / β ^ 2) * (β * √x + 1) * exp (-β * √x)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    (Continuous.continuousWithinAt (by fun_prop))
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (exp (-β * √x)) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √x)) x := by
      simpa [one_div] using Real.hasDerivAt_sqrt hx_ne
    have hlin : HasDerivAt (fun t => β * √t + 1) (β * (1 / (2 * √x))) x := by
      simpa using (hsqrt.const_mul β).add_const 1
    have hexp : HasDerivAt (fun t => exp (-β * √t))
        (exp (-β * √x) * (-β * (1 / (2 * √x)))) x :=
      (hsqrt.const_mul (-β)).exp
    have hprod := (hlin.const_mul (-(2 / β ^ 2))).mul hexp
    have hsimp : -(2 / β ^ 2) * (β * (1 / (2 * √x))) * exp (-β * √x) +
        -(2 / β ^ 2) * (β * √x + 1) * (exp (-β * √x) * (-β * (1 / (2 * √x)))) =
        exp (-β * √x) := by
      have hsq_pos : 0 < √x := Real.sqrt_pos.2 hx
      field_simp [hβ.ne', hsq_pos.ne']
      ring
    exact hprod.congr_deriv hsimp
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(2 / β ^ 2) * ((β * u + 1) * exp (-β * u))) atTop (𝓝 0) := by
      have hlin_exp : Tendsto (fun u : ℝ => (β * u) * exp (-(β * u))) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := h.comp (tendsto_id.const_mul_atTop hβ)
        simpa [Function.comp_def, pow_one] using hcomp
      have hexp0 : Tendsto (fun u : ℝ => exp (-(β * u))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ))
      have hsum : Tendsto (fun u : ℝ => (β * u) * exp (-(β * u)) + exp (-(β * u))) atTop (𝓝 (0 + 0)) :=
        hlin_exp.add hexp0
      have heq : (fun u : ℝ => -(2 / β ^ 2) * ((β * u + 1) * exp (-β * u))) =
          fun u : ℝ => -(2 / β ^ 2) * ((β * u) * exp (-(β * u)) + exp (-(β * u))) := by
        ext u; rw [neg_mul β u, add_mul, one_mul]
      rw [heq]
      simpa using (hsum.const_mul (-(2 / β ^ 2)))
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨max b 0 ^ 2, fun x hx => by
        calc b ≤ max b 0 := le_max_left _ _
          _ = √(max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
          _ ≤ √x := Real.sqrt_le_sqrt hx⟩
    have hcomp := h1.comp hsqrt_top
    simpa [g, Function.comp_def, mul_assoc] using hcomp
  have hint := integrableOn_Ioi_deriv_of_nonneg hg_cont hg_deriv
    (fun x _ => (exp_pos _).le) hg_tendsto
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hg_cont hg_deriv
    (fun x _ => (exp_pos _).le) hg_tendsto
  refine ⟨hint, ?_⟩
  rw [hval]
  simp [g]

/-- Exact 1D stretched-exponential integral on `ℝ`:
`∫_{x : ℝ} exp(-β √|x|) dx = 4 / β²` for `β > 0`. -/
theorem integrable_exp_neg_sqrt_abs {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ => exp (-β * √|x|)) volume ∧
    (∫ x : ℝ, exp (-β * √|x|)) = 4 / β ^ 2 := by
  obtain ⟨hpos_int, hpos_val⟩ := integrableOn_exp_neg_sqrt_Ioi hβ
  have hpos_abs : IntegrableOn (fun x : ℝ => exp (-β * √|x|)) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), exp (-β * √|x|)) = 2 / β ^ 2 := by
    have hcongr : EqOn (fun x : ℝ => exp (-β * √|x|)) (fun x : ℝ => exp (-β * √x)) (Ioi 0) :=
      fun x hx => by dsimp only; rw [abs_of_pos hx]
    exact ⟨hpos_int.congr_fun hcongr.symm measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi hcongr).trans hpos_val⟩
  have hneg_abs : IntegrableOn (fun x : ℝ => exp (-β * √|x|)) (Iio 0) volume ∧
      (∫ x in Iio (0 : ℝ), exp (-β * √|x|)) = 2 / β ^ 2 := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have himg : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    have h1 : IntegrableOn (fun x : ℝ => exp (-β * √|-x|)) (Iio 0) volume := by
      rw [← himg]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2 hpos_abs.1
    have h2 : (∫ x in Iio (0 : ℝ), exp (-β * √|-x|)) = ∫ x in Ioi (0 : ℝ), exp (-β * √|x|) := by
      rw [← himg]
      exact hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun y : ℝ => exp (-β * √|y|)) (Ioi 0)
    simp_rw [abs_neg] at h1 h2
    exact ⟨h1, h2.trans hpos_abs.2⟩
  have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
  have hIic_eq : (volume.restrict (Iic (0 : ℝ))) = volume.restrict (Iio (0 : ℝ)) :=
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm
  have hIic_int : IntegrableOn (fun x : ℝ => exp (-β * √|x|)) (Ioi (0 : ℝ))ᶜ volume := by
    rw [hcompl, IntegrableOn, hIic_eq]; exact hneg_abs.1
  have hint : Integrable (fun x : ℝ => exp (-β * √|x|)) volume :=
    integrableOn_univ.1 (by simpa [union_compl_self] using hpos_abs.1.union hIic_int)
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hint, hpos_abs.2, hcompl,
    setIntegral_congr_set Iio_ae_eq_Iic.symm, hneg_abs.2]
  ring

/-- **2D stretched-exponential polynomial-weighted tail integral bound**:
for `α > 0`, `Λ ≥ 0`, `k : ℕ`, letting `S = {w : E2 | |w 0| ≤ Λ ∧ |w 1| ≤ Λ}`:
1. `w ↦ (|w 0| + |w 1|)^k * exp(-α √(|w 0| + |w 1|))` is integrable on `E2`,
2. Its integral over `Sᶜ` is bounded by `((8 k / α)^{2k} * (16384 / α⁴)) * exp(-(α / 2) √Λ)`. -/
theorem gevrey_2d_tail_integral_bound {α Λ : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun w : E2 => (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) volume ∧
    (∫ w in ({w : E2 | |w 0| ≤ Λ ∧ |w 1| ≤ Λ})ᶜ,
      (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) ≤
      (((Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)) * (16384 / α ^ 4)) *
        exp (-(α / 2) * √Λ) := by
  set β : ℝ := α / (4 * √2)
  have hβ : 0 < β := by positivity
  obtain ⟨h1d_int, h1d_val⟩ := integrable_exp_neg_sqrt_abs hβ
  have hprod_int : Integrable (fun p : ℝ × ℝ => exp (-β * √|p.1|) * exp (-β * √|p.2|)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1d_int.mul_prod h1d_int
  have hE2_int : Integrable (fun w : E2 => exp (-β * √|w 0|) * exp (-β * √|w 1|)) volume := by
    have hcomp := (volume_preserving_e2Prod.integrable_comp_emb e2ProdEquiv.measurableEmbedding).2 hprod_int
    exact hcomp
  have hE2_val : (∫ w : E2, exp (-β * √|w 0|) * exp (-β * √|w 1|)) = 16384 / α ^ 4 := by
    have h1 := volume_preserving_e2Prod.integral_comp e2ProdEquiv.measurableEmbedding
      (fun p : ℝ × ℝ => exp (-β * √|p.1|) * exp (-β * √|p.2|))
    have h2 : (∫ p : ℝ × ℝ, exp (-β * √|p.1|) * exp (-β * √|p.2|)) = (4 / β ^ 2) ^ 2 := by
      rw [Measure.volume_eq_prod,
        integral_prod_mul (f := fun x : ℝ => exp (-β * √|x|)) (g := fun y : ℝ => exp (-β * √|y|)),
        h1d_val]
      ring
    change (∫ w : E2, (fun p : ℝ × ℝ => exp (-β * √|p.1|) * exp (-β * √|p.2|)) (e2ProdEquiv w)) = _
    rw [h1, h2]
    dsimp only [β]
    have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_4 : (√2 : ℝ) ^ 4 = 4 := by
      calc (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hsq2]; norm_num
    field_simp [hα.ne']
    nlinarith [hsq2_4]
  have hsqrt_split : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √a + √b ≤ √2 * √(a + b) := by
    intro a b ha hb
    have hsq : (√a + √b) ^ 2 ≤ (√2 * √(a + b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (add_nonneg ha hb)]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hpoly_bound : ∀ u : ℝ, 0 ≤ u →
      u ^ k * exp (-(α / 4) * √u) ≤ (Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k) := by
    intro u hu
    have hu_eq : u ^ k = (√u) ^ (2 * k) := by
      rw [pow_mul, Real.sq_sqrt hu]
    rw [hu_eq]
    exact pow_mul_exp_neg_le (show 0 < α / 4 by positivity) (Real.sqrt_nonneg u) (2 * k)
  set Ck : ℝ := (Nat.factorial (2 * k) : ℝ) / (α / 4) ^ (2 * k)
  have hCk_nn : 0 ≤ Ck := by positivity
  have hdom_all : ∀ w : E2,
      (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|)) ≤
        Ck * (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by
    intro w
    set s : ℝ := |w 0| + |w 1|
    have hs : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hexp_split : exp (-α * √s) =
        exp (-(α / 2) * √s) * exp (-(α / 4) * √s) * exp (-(α / 4) * √s) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 : exp (-(α / 2) * √s) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [Real.sqrt_nonneg s])
    have h2 := hpoly_bound s hs
    have h3 : exp (-(α / 4) * √s) ≤ exp (-β * √|w 0|) * exp (-β * √|w 1|) := by
      rw [← exp_add]
      apply exp_le_exp.2
      have hsp := hsqrt_split |w 0| |w 1| (abs_nonneg _) (abs_nonneg _)
      have hsq2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
      have hdiv : (√|w 0| + √|w 1|) / √2 ≤ √s := (div_le_iff₀' hsq2_pos).2 hsp
      have hcalc : -β * √|w 0| + -β * √|w 1| = -(α / 4) * ((√|w 0| + √|w 1|) / √2) := by
        dsimp only [β]; field_simp [hsq2_pos.ne']; ring
      rw [hcalc]
      nlinarith
    calc s ^ k * exp (-α * √s)
        = exp (-(α / 2) * √s) * (s ^ k * exp (-(α / 4) * √s)) * exp (-(α / 4) * √s) := by
          rw [hexp_split]; ring
      _ ≤ 1 * Ck * (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by
          gcongr
      _ = Ck * (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by ring
  have hcont_w : Continuous (fun w : E2 => (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) := by
    have hc0 : Continuous (fun w : E2 => w 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hc1 : Continuous (fun w : E2 => w 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  have hint_all : Integrable (fun w : E2 => (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|))) volume :=
    (hE2_int.const_mul Ck).mono' hcont_w.aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hdom_all w)
  refine ⟨hint_all, ?_⟩
  set S : Set E2 := {w : E2 | |w 0| ≤ Λ ∧ |w 1| ≤ Λ}
  have hdom_compl : ∀ w ∈ Sᶜ,
      (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|)) ≤
        (Ck * exp (-(α / 2) * √Λ)) *
          (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by
    intro w hw
    have hΛ_le : Λ ≤ |w 0| + |w 1| := by
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hw
      rcases hw with h | h <;> linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    set s : ℝ := |w 0| + |w 1|
    have hs : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hexp_split : exp (-α * √s) =
        exp (-(α / 2) * √s) * exp (-(α / 4) * √s) * exp (-(α / 4) * √s) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 : exp (-(α / 2) * √s) ≤ exp (-(α / 2) * √Λ) :=
      exp_le_exp.2 (by nlinarith [Real.sqrt_le_sqrt hΛ_le])
    have h2 := hpoly_bound s hs
    have h3 : exp (-(α / 4) * √s) ≤ exp (-β * √|w 0|) * exp (-β * √|w 1|) := by
      rw [← exp_add]
      apply exp_le_exp.2
      have hsp := hsqrt_split |w 0| |w 1| (abs_nonneg _) (abs_nonneg _)
      have hsq2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
      have hdiv : (√|w 0| + √|w 1|) / √2 ≤ √s := (div_le_iff₀' hsq2_pos).2 hsp
      have hcalc : -β * √|w 0| + -β * √|w 1| = -(α / 4) * ((√|w 0| + √|w 1|) / √2) := by
        dsimp only [β]; field_simp [hsq2_pos.ne']; ring
      rw [hcalc]
      nlinarith
    calc s ^ k * exp (-α * √s)
        = exp (-(α / 2) * √s) * (s ^ k * exp (-(α / 4) * √s)) * exp (-(α / 4) * √s) := by
          rw [hexp_split]; ring
      _ ≤ exp (-(α / 2) * √Λ) * Ck *
            (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by gcongr
      _ = (Ck * exp (-(α / 2) * √Λ)) *
            (exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by ring
  have hS_meas : MeasurableSet S := by
    have hc0 : Continuous (fun w : E2 => |w 0|) := (EuclideanSpace.proj (0 : Fin 2)).continuous.abs
    have hc1 : Continuous (fun w : E2 => |w 1|) := (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
    exact (isClosed_le hc0 continuous_const).measurableSet.inter
      (isClosed_le hc1 continuous_const).measurableSet
  calc (∫ w in Sᶜ, (|w 0| + |w 1|) ^ k * exp (-α * √(|w 0| + |w 1|)))
      ≤ ∫ w in Sᶜ, (Ck * exp (-(α / 2) * √Λ)) *
          (exp (-β * √|w 0|) * exp (-β * √|w 1|)) :=
        setIntegral_mono_on hint_all.integrableOn
          ((hE2_int.const_mul _).integrableOn) hS_meas.compl hdom_compl
    _ = (Ck * exp (-(α / 2) * √Λ)) *
          (∫ w in Sᶜ, exp (-β * √|w 0|) * exp (-β * √|w 1|)) := integral_const_mul _ _
    _ ≤ (Ck * exp (-(α / 2) * √Λ)) *
          (∫ w : E2, exp (-β * √|w 0|) * exp (-β * √|w 1|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact setIntegral_le_integral hE2_int (ae_of_all _ fun w => by positivity)
    _ = (Ck * (16384 / α ^ 4)) * exp (-(α / 2) * √Λ) := by
        rw [hE2_val]; ring

/-! ### 4. Parametric Fourier integral `C^n` smoothness & `C^m` truncation error -/

section ParametricFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- Linear phase functional `u ↦ (2π i) ⟪u, w⟫` as a real continuous linear map `V →L[ℝ] ℂ`. -/
def phaseCLM (w : V) : V →L[ℝ] ℂ :=
  ((2 * π : ℂ) * I) • (Complex.ofRealCLM.comp (innerSL ℝ w))

lemma phaseCLM_apply (w u : V) :
    phaseCLM w u = (↑(2 * π * ⟪u, w⟫) : ℂ) * I := by
  change ((2 * π : ℂ) * I) * (⟪w, u⟫ : ℂ) = _
  rw [real_inner_comm]
  push_cast; ring

lemma norm_phaseCLM_le (w : V) : ‖phaseCLM w‖ ≤ 2 * π * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [phaseCLM_apply, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |⟪u, w⟫| ≤ 2 * π * (‖u‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w) (by positivity)
    _ = 2 * π * ‖w‖ * ‖u‖ := by ring

/-- `k`-th multilinear phase factor `(h₁, …, hₖ) ↦ (∏ j, (2π i ⟪h_j, w⟫)) • c`. -/
def phaseML (k : ℕ) (w : V) (c : F) : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F :=
  MultilinearMap.mkContinuous
    { toFun := fun h => (∏ j : Fin k, phaseCLM w (h j)) • c
      map_update_add' := fun h i x y => by
        classical
        have h1 : ∀ z : V, (∏ j : Fin k, phaseCLM w (Function.update h i z j)) =
            phaseCLM w z * ∏ j ∈ Finset.univ.erase i, phaseCLM w (h j) := by
          intro z
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h1 (x + y), h1 x, h1 y, map_add, add_mul, add_smul]
      map_update_smul' := fun h i a x => by
        classical
        have h1 : ∀ z : V, (∏ j : Fin k, phaseCLM w (Function.update h i z j)) =
            phaseCLM w z * ∏ j ∈ Finset.univ.erase i, phaseCLM w (h j) := by
          intro z
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h1 (a • x), h1 x, map_smul, Complex.real_smul, mul_assoc, ← smul_assoc]
        rfl }
    ((2 * π * ‖w‖) ^ k * ‖c‖) fun h => by
      change ‖(∏ j : Fin k, phaseCLM w (h j)) • c‖ ≤ _
      rw [norm_smul, norm_prod]
      have hprod : (∏ j : Fin k, ‖phaseCLM w (h j)‖) ≤ (2 * π * ‖w‖) ^ k * ∏ j : Fin k, ‖h j‖ := by
        calc (∏ j : Fin k, ‖phaseCLM w (h j)‖)
            ≤ ∏ j : Fin k, ((2 * π * ‖w‖) * ‖h j‖) := by
              gcongr with j
              exact ((phaseCLM w).le_opNorm (h j)).trans
                (mul_le_mul_of_nonneg_right (norm_phaseCLM_le w) (norm_nonneg _))
          _ = (2 * π * ‖w‖) ^ k * ∏ j : Fin k, ‖h j‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (∏ j : Fin k, ‖phaseCLM w (h j)‖) * ‖c‖
          ≤ ((2 * π * ‖w‖) ^ k * ∏ j : Fin k, ‖h j‖) * ‖c‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ = (2 * π * ‖w‖) ^ k * ‖c‖ * ∏ j : Fin k, ‖h j‖ := by ring

@[simp] lemma phaseML_apply (k : ℕ) (w : V) (c : F) (h : Fin k → V) :
    phaseML k w c h = (∏ j : Fin k, phaseCLM w (h j)) • c := rfl

lemma norm_phaseML_le (k : ℕ) (w : V) (c : F) :
    ‖phaseML k w c‖ ≤ (2 * π * ‖w‖) ^ k * ‖c‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

lemma phaseML_continuous (k : ℕ) :
    Continuous (fun p : V × F => phaseML k p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨w₀, c₀⟩
  -- Continuity in `(w, c)` via explicit Lipschitz / multilinear norm estimate
  -- Since `phaseML k w c` is polynomial in `w` and linear in `c`, use `Metric.continuousAt_iff`.
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- Telescoping bound for `phaseML k w c - phaseML k w₀ c₀`
  let M : ℝ := (2 * π * (‖w₀‖ + 1)) ^ k
  have hM_pos : 0 < M := by positivity
  set δ₁ : ℝ := min 1 (ε / (2 * (M + 1) * (‖c₀‖ + 1)))
  -- For `‖w - w₀‖ ≤ 1`, `‖phaseML k w c - phaseML k w₀ c₀‖`
  -- `≤ ‖phaseML k w (c - c₀)‖ + ‖phaseML k w c₀ - phaseML k w₀ c₀‖`
  -- where the second term is `≤ k * (2π (‖w₀‖ + 1))^{k-1} * (2π ‖w - w₀‖) * ‖c₀‖`.
  set L_w : ℝ := (k : ℝ) * (2 * π) ^ k * (‖w₀‖ + 1) ^ k * (‖c₀‖ + 1) + 1
  have hLw_pos : 0 < L_w := by positivity
  refine ⟨min 1 (min (ε / (2 * (M + 1))) (ε / (2 * L_w))), by positivity, fun ⟨w, c⟩ hdist => ?_⟩
  have hdw : ‖w - w₀‖ < min 1 (min (ε / (2 * (M + 1))) (ε / (2 * L_w))) := by
    have := (Prod.dist_eq (x := (w, c)) (y := (w₀, c₀))) ▸ hdist
    exact (le_max_left _ _).trans_lt (by simpa [dist_eq_norm] using this)
  have hdc : ‖c - c₀‖ < min 1 (min (ε / (2 * (M + 1))) (ε / (2 * L_w))) := by
    have := (Prod.dist_eq (x := (w, c)) (y := (w₀, c₀))) ▸ hdist
    exact (le_max_right _ _).trans_lt (by simpa [dist_eq_norm] using this)
  have hw_le : ‖w‖ ≤ ‖w₀‖ + 1 := by
    have := norm_sub_le w w₀
    have hw1 : ‖w - w₀‖ ≤ 1 := (hdw.le).trans (min_le_left _ _)
    have : ‖w‖ - ‖w₀‖ ≤ ‖w - w₀‖ := norm_sub_norm_le w w₀
    linarith
  have hdiff_split : phaseML k w c - phaseML k w₀ c₀ =
      phaseML k w (c - c₀) + (phaseML k w c₀ - phaseML k w₀ c₀) := by
    ext h; simp [phaseML, smul_sub]
  rw [dist_eq_norm, hdiff_split]
  have hterm1 : ‖phaseML k w (c - c₀)‖ < ε / 2 := by
    have h1 := norm_phaseML_le k w (c - c₀)
    have h2 : (2 * π * ‖w‖) ^ k ≤ M :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [pi_pos]) k
    have h3 : ‖c - c₀‖ < ε / (2 * (M + 1)) :=
      hdc.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc ‖phaseML k w (c - c₀)‖ ≤ (2 * π * ‖w‖) ^ k * ‖c - c₀‖ := h1
      _ ≤ M * ‖c - c₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (M + 1) * ‖c - c₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left h3 (by positivity)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < M + 1 by positivity).ne']
  have hterm2 : ‖phaseML k w c₀ - phaseML k w₀ c₀‖ < ε / 2 := by
    have hlip_prod : ∀ (n : ℕ) (a b : Fin n → ℂ) (B : ℝ), 0 ≤ B →
        (∀ i, ‖a i‖ ≤ B) → (∀ i, ‖b i‖ ≤ B) →
        ‖(∏ i, a i) - (∏ i, b i)‖ ≤ ∑ i : Fin n, B ^ (n - 1) * ‖a i - b i‖ := by
      intro n
      induction n with
      | zero => intro a b B _ _ _; simp
      | succ n ih =>
        intro a b B hB ha hb
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
        have hsplit : a 0 * (∏ i : Fin n, a i.succ) - b 0 * (∏ i : Fin n, b i.succ) =
            (a 0 - b 0) * (∏ i : Fin n, a i.succ) +
              b 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ)) := by ring
        rw [hsplit]
        have hp1 : ‖∏ i : Fin n, a i.succ‖ ≤ B ^ n := by
          rw [norm_prod]
          calc (∏ i : Fin n, ‖a i.succ‖) ≤ ∏ _ : Fin n, B := by
                gcongr with i; exact ha i.succ
            _ = B ^ n := by simp
        have hih := ih (fun i => a i.succ) (fun i => b i.succ) B hB
          (fun i => ha i.succ) (fun i => hb i.succ)
        calc ‖(a 0 - b 0) * (∏ i : Fin n, a i.succ) +
              b 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ))‖
            ≤ ‖(a 0 - b 0) * (∏ i : Fin n, a i.succ)‖ +
              ‖b 0 * ((∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ))‖ := norm_add_le _ _
          _ = ‖a 0 - b 0‖ * ‖∏ i : Fin n, a i.succ‖ +
              ‖b 0‖ * ‖(∏ i : Fin n, a i.succ) - (∏ i : Fin n, b i.succ)‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ ‖a 0 - b 0‖ * B ^ n +
              B * ∑ i : Fin n, B ^ (n - 1) * ‖a i.succ - b i.succ‖ := by
              gcongr; exact hb 0
          _ = B ^ n * ‖a 0 - b 0‖ + ∑ i : Fin n, (B * B ^ (n - 1)) * ‖a i.succ - b i.succ‖ := by
              rw [Finset.mul_sum]; congr 1
              · ring
              · refine Finset.sum_congr rfl fun i _ => by ring
          _ = B ^ n * ‖a 0 - b 0‖ + ∑ i : Fin n, B ^ n * ‖a i.succ - b i.succ‖ := by
              cases n with
              | zero => simp
              | succ m =>
                congr 1; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Nat.add_sub_cancel, ← pow_succ']
    have hnorm_le : ‖phaseML k w c₀ - phaseML k w₀ c₀‖ ≤
        (k : ℝ) * (2 * π * (‖w₀‖ + 1)) ^ (k - 1) * (2 * π * ‖w - w₀‖) * ‖c₀‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun h => ?_
      rw [sub_apply, phaseML_apply, phaseML_apply, ← sub_smul, norm_smul]
      set B : ℝ := 2 * π * (‖w₀‖ + 1)
      -- Rescale each `h j`: directly apply `hlip_prod` after noting `phaseCLM w (h j) - phaseCLM w₀ (h j) = phaseCLM (w - w₀) (h j)`
      have hdiff_clm : ∀ j : Fin k, phaseCLM w (h j) - phaseCLM w₀ (h j) = phaseCLM (w - w₀) (h j) := by
        intro j; simp only [phaseCLM_apply, inner_sub_right, mul_sub]; push_cast; ring
      -- Factor out `∏ j, ‖h j‖` cleanly:
      by_cases h0 : ∃ j : Fin k, h j = 0
      · obtain ⟨j₀, hj₀⟩ := h0
        have hp_zero : ∀ u : V, (∏ j : Fin k, phaseCLM u (h j)) = 0 := fun u =>
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀, map_zero])
        rw [hp_zero w, hp_zero w₀, sub_self, norm_zero, zero_mul]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · push Not at h0
        have hpos_h : ∀ j : Fin k, 0 < ‖h j‖ := fun j => norm_pos_iff.2 (h0 j)
        let u : Fin k → V := fun j => (‖h j‖⁻¹) • h j
        have hu_norm : ∀ j : Fin k, ‖u j‖ = 1 := fun j => by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos_h j).ne']
        have hscale : ∀ z : V, (∏ j : Fin k, phaseCLM z (h j)) =
            ((∏ j : Fin k, ‖h j‖ : ℝ) : ℂ) * (∏ j : Fin k, phaseCLM z (u j)) := by
          intro z
          have heq : ∀ j : Fin k, phaseCLM z (h j) = ((‖h j‖ : ℝ) : ℂ) * phaseCLM z (u j) := by
            intro j
            have : h j = ‖h j‖ • u j := by simp [u, smul_smul, mul_inv_cancel₀ (hpos_h j).ne']
            conv_lhs => rw [this]
            rw [map_smul, Complex.real_smul]
          simp_rw [heq, Finset.prod_mul_distrib, Complex.ofReal_prod]
        rw [hscale w, hscale w₀, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
        have ha : ∀ j : Fin k, ‖phaseCLM w (u j)‖ ≤ B := fun j => by
          calc ‖phaseCLM w (u j)‖ ≤ ‖phaseCLM w‖ * ‖u j‖ := (phaseCLM w).le_opNorm _
            _ ≤ (2 * π * ‖w‖) * 1 := by rw [hu_norm j]; exact mul_le_mul_of_nonneg_right (norm_phaseCLM_le w) zero_le_one
            _ ≤ B := by dsimp only [B]; nlinarith [pi_pos]
        have hb : ∀ j : Fin k, ‖phaseCLM w₀ (u j)‖ ≤ B := fun j => by
          calc ‖phaseCLM w₀ (u j)‖ ≤ ‖phaseCLM w₀‖ * ‖u j‖ := (phaseCLM w₀).le_opNorm _
            _ ≤ (2 * π * ‖w₀‖) * 1 := by rw [hu_norm j]; exact mul_le_mul_of_nonneg_right (norm_phaseCLM_le w₀) zero_le_one
            _ ≤ B := by dsimp only [B]; nlinarith [pi_pos]
        have hstep := hlip_prod k (fun j => phaseCLM w (u j)) (fun j => phaseCLM w₀ (u j)) B
          (by positivity) ha hb
        have hsum_le : (∑ j : Fin k, B ^ (k - 1) * ‖phaseCLM w (u j) - phaseCLM w₀ (u j)‖) ≤
            (k : ℝ) * B ^ (k - 1) * (2 * π * ‖w - w₀‖) := by
          calc (∑ j : Fin k, B ^ (k - 1) * ‖phaseCLM w (u j) - phaseCLM w₀ (u j)‖)
              ≤ ∑ _ : Fin k, B ^ (k - 1) * (2 * π * ‖w - w₀‖) := by
                refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
                have : phaseCLM w (u j) - phaseCLM w₀ (u j) = phaseCLM (w - w₀) (u j) := by
                  simp only [phaseCLM_apply, inner_sub_right, mul_sub]; push_cast; ring
                rw [this]
                calc ‖phaseCLM (w - w₀) (u j)‖ ≤ ‖phaseCLM (w - w₀)‖ * ‖u j‖ :=
                      (phaseCLM (w - w₀)).le_opNorm _
                  _ ≤ (2 * π * ‖w - w₀‖) * 1 := by
                      rw [hu_norm j]; exact mul_le_mul_of_nonneg_right (norm_phaseCLM_le _) zero_le_one
                  _ = 2 * π * ‖w - w₀‖ := mul_one _
            _ = (k : ℝ) * B ^ (k - 1) * (2 * π * ‖w - w₀‖) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        calc (∏ j : Fin k, ‖h j‖) * ‖(∏ j : Fin k, phaseCLM w (u j)) -
              (∏ j : Fin k, phaseCLM w₀ (u j))‖ * ‖c₀‖
            ≤ (∏ j : Fin k, ‖h j‖) * ((k : ℝ) * B ^ (k - 1) * (2 * π * ‖w - w₀‖)) * ‖c₀‖ := by
              gcongr
              exact hstep.trans hsum_le
          _ = (k : ℝ) * B ^ (k - 1) * (2 * π * ‖w - w₀‖) * ‖c₀‖ * ∏ j : Fin k, ‖h j‖ := by ring
    have hcoeff_le : (k : ℝ) * (2 * π * (‖w₀‖ + 1)) ^ (k - 1) * (2 * π) * ‖c₀‖ ≤ L_w := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        exact hLw_pos.le
      | succ m =>
        have h1 : (2 * π * (‖w₀‖ + 1)) ^ m * (2 * π) ≤ (2 * π) ^ (m + 1) * (‖w₀‖ + 1) ^ (m + 1) := by
          rw [mul_pow, pow_succ, pow_succ]
          have hge1 : (1 : ℝ) ≤ ‖w₀‖ + 1 := by linarith [norm_nonneg w₀]
          calc (2 * π) ^ m * (‖w₀‖ + 1) ^ m * (2 * π)
              = (2 * π) ^ m * (2 * π) * ((‖w₀‖ + 1) ^ m * 1) := by ring
            _ ≤ (2 * π) ^ m * (2 * π) * ((‖w₀‖ + 1) ^ m * (‖w₀‖ + 1)) := by gcongr
        dsimp only [L_w]
        rw [Nat.add_sub_cancel]
        have h2 : ((m + 1 : ℕ) : ℝ) * ((2 * π * (‖w₀‖ + 1)) ^ m * (2 * π)) * ‖c₀‖ ≤
            ((m + 1 : ℕ) : ℝ) * ((2 * π) ^ (m + 1) * (‖w₀‖ + 1) ^ (m + 1)) * (‖c₀‖ + 1) := by
          gcongr; linarith
        linarith
    have hdw' : ‖w - w₀‖ < ε / (2 * L_w) :=
      hdw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖phaseML k w c₀ - phaseML k w₀ c₀‖
        ≤ ((k : ℝ) * (2 * π * (‖w₀‖ + 1)) ^ (k - 1) * (2 * π) * ‖c₀‖) * ‖w - w₀‖ := by
          linarith [hnorm_le]
      _ ≤ L_w * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ < L_w * (ε / (2 * L_w)) := mul_lt_mul_of_pos_left hdw' hLw_pos
      _ = ε / 2 := by field_simp [hLw_pos.ne']
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Exact Fréchet derivative of `v ↦ exp(2π i ⟪v, w⟫) • phaseML k w c` in terms of
`phaseML (k + 1) w c`. -/
lemma hasFDerivAt_exp_phaseML (k : ℕ) (w v : V) (c : F) :
    HasFDerivAt (fun x : V => Complex.exp (phaseCLM w x) • phaseML k w c)
      (Complex.exp (phaseCLM w v) •
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) F)
          (phaseML (k + 1) w c)) v := by
  have hexp : HasFDerivAt (fun x : V => Complex.exp (phaseCLM w x))
      (Complex.exp (phaseCLM w v) • phaseCLM w) v := by
    have h1 := ((Complex.hasDerivAt_exp (phaseCLM w v)).hasFDerivAt.restrictScalars ℝ).comp
      v (phaseCLM w).hasFDerivAt
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ
        (Complex.exp (phaseCLM w v))).restrictScalars ℝ).comp (phaseCLM w) =
        Complex.exp (phaseCLM w v) • phaseCLM w := by
      ext u
      change (phaseCLM w u) * Complex.exp (phaseCLM w v) = Complex.exp (phaseCLM w v) * phaseCLM w u
      ring
    rw [heq] at h1
    exact h1
  let S : ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F :=
    LinearMap.mkContinuous
      { toFun := fun z => z • phaseML k w c
        map_add' := fun z₁ z₂ => add_smul z₁ z₂ _
        map_smul' := fun r z => by
          change ((r : ℝ) * z) • phaseML k w c = r • (z • phaseML k w c)
          ext h
          change ((r : ℂ) * z) • phaseML k w c h = r • (z • phaseML k w c h)
          rw [← Complex.real_smul, smul_assoc] }
      ‖phaseML k w c‖ (fun z => by
        change ‖z • phaseML k w c‖ ≤ ‖phaseML k w c‖ * ‖z‖
        rw [norm_smul, mul_comm])
  have hcomp := S.hasFDerivAt.comp v hexp
  have hderiv_eq : S.comp (Complex.exp (phaseCLM w v) • phaseCLM w) =
      Complex.exp (phaseCLM w v) •
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) F)
          (phaseML (k + 1) w c) := by
    ext u h
    change (Complex.exp (phaseCLM w v) * phaseCLM w u) • phaseML k w c h =
      Complex.exp (phaseCLM w v) • phaseML (k + 1) w c (Fin.cons u h)
    simp only [phaseML_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul]
  rw [hderiv_eq] at hcomp
  exact hcomp

/-- **Generic parametric Fourier integral `C^n` smoothness and `iteratedFDeriv` bound**:
for ANY real inner product space `V`, complex Banach space `F`, measure `μ` on `V`, and
`g : V → F` with `AEStronglyMeasurable g μ` and `∀ j ≤ n, Integrable (fun w => (2π ‖w‖)^j * ‖g w‖) μ`,
the inverse Fourier integral `I(v) = ∫ w, exp(2π i ⟪v, w⟫) • g w ∂μ` is `ContDiff ℝ n` with
exact `k`-th Fréchet derivative formula and operator norm bound:
`‖iteratedFDeriv ℝ k I v‖ ≤ ∫ w, (2 * π * ‖w‖) ^ k * ‖g w‖ ∂μ` for all `k ≤ n`. -/
theorem fourierIntegral_contDiff_and_bound [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [CompleteSpace F] {μ : Measure V} {g : V → F} {n : ℕ}
    (hg_meas : AEStronglyMeasurable g μ)
    (hg_int : ∀ j ≤ n, Integrable (fun w : V => (2 * π * ‖w‖) ^ j * ‖g w‖) μ) :
    ContDiff ℝ n (fun v : V => ∫ w : V, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • g w ∂μ) ∧
    ∀ k ≤ n, ∀ v : V,
      iteratedFDeriv ℝ k (fun x : V => ∫ w : V, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • g w ∂μ) v =
        ∫ w : V, Complex.exp (phaseCLM w v) • phaseML k w (g w) ∂μ ∧
      ‖iteratedFDeriv ℝ k (fun x : V => ∫ w : V, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • g w ∂μ) v‖ ≤
        ∫ w : V, (2 * π * ‖w‖) ^ k * ‖g w‖ ∂μ := by
  let f : V → F := fun v => ∫ w : V, Complex.exp (phaseCLM w v) • g w ∂μ
  have hf_eq : (fun v : V => ∫ w : V, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • g w ∂μ) = f := by
    ext v; exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [phaseCLM_apply])
  rw [hf_eq]
  -- Helper: integrability & measurability of `w ↦ exp(phaseCLM w v) • phaseML k w (g w)` for `k ≤ n`
  have hterm_meas : ∀ (k : ℕ) (v : V), AEStronglyMeasurable
      (fun w : V => Complex.exp (phaseCLM w v) • phaseML k w (g w)) μ := by
    intro k v
    have hc_exp : Continuous (fun w : V => Complex.exp (phaseCLM w v)) := by
      have : (fun w : V => Complex.exp (phaseCLM w v)) =
          fun w => Complex.exp ((↑(2 * π * ⟪v, w⟫) : ℂ) * I) := by
        ext w; rw [phaseCLM_apply]
      rw [this]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)
    have hml_meas : AEStronglyMeasurable (fun w : V => phaseML k w (g w)) μ := by
      have h1 : ∀ (φ : V × F → ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F),
          Continuous φ → AEStronglyMeasurable (fun w : V => φ (w, g w)) μ := fun φ hφ =>
        hφ.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk hg_meas)
      exact h1 (fun p => phaseML k p.1 p.2) (phaseML_continuous k)
    exact hc_exp.aestronglyMeasurable.smul hml_meas
  have hterm_norm : ∀ (k : ℕ) (v w : V),
      ‖Complex.exp (phaseCLM w v) • phaseML k w (g w)‖ ≤ (2 * π * ‖w‖) ^ k * ‖g w‖ := by
    intro k v w
    rw [norm_smul, phaseCLM_apply, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_phaseML_le k w (g w)
  have hterm_int : ∀ k ≤ n, ∀ v : V, Integrable
      (fun w : V => Complex.exp (phaseCLM w v) • phaseML k w (g w)) μ := fun k hk v =>
    (hg_int k hk).mono' (hterm_meas k v) (ae_of_all _ fun w => hterm_norm k v w)
  -- First prove the exact `iteratedFDeriv` identity and continuity of `iteratedFDeriv ℝ k f`
  -- by induction on `k ≤ n`!
  have hind : ∀ k ≤ n,
      (∀ v : V, iteratedFDeriv ℝ k f v =
        ∫ w : V, Complex.exp (phaseCLM w v) • phaseML k w (g w) ∂μ) ∧
      (∀ j < k, Differentiable ℝ (iteratedFDeriv ℝ j f)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun v => ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      ext h
      simp only [iteratedFDeriv_zero_apply]
      have hcomm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) F h).integral_comp_comm
        (hterm_int 0 hk v)
      change f v = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) F h)
        (∫ w : V, Complex.exp (phaseCLM w v) • phaseML 0 w (g w) ∂μ)
      rw [← hcomm]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp [phaseML]
    | succ k ih =>
      obtain ⟨h_eq_k, h_diff_lt⟩ := ih (Nat.le_of_succ_le hk)
      -- Differentiate `v ↦ ∫ w, exp(phaseCLM w v) • phaseML k w (g w) ∂μ` under the integral sign!
      set E_curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) F
      have hderiv_k : ∀ v : V, HasFDerivAt (iteratedFDeriv ℝ k f)
          (∫ w : V, Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w)) ∂μ) v := by
        intro v
        have hfun_eq : iteratedFDeriv ℝ k f =
            fun x : V => ∫ w : V, Complex.exp (phaseCLM w x) • phaseML k w (g w) ∂μ :=
          funext h_eq_k
        rw [hfun_eq]
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
          (bound := fun w : V => (2 * π * ‖w‖) ^ (k + 1) * ‖g w‖)
          Filter.univ_mem
          (Filter.Eventually.of_forall fun x => hterm_meas k x)
          (hterm_int k (Nat.le_of_succ_le hk) v)
          ?_ ?_ (hg_int (k + 1) hk)
          (ae_of_all _ fun w x _ => hasFDerivAt_exp_phaseML k w x (g w))
        · have h1 := hterm_meas (k + 1) v
          have h2 : (fun w : V => Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w))) =
              fun w : V => E_curry (Complex.exp (phaseCLM w v) • phaseML (k + 1) w (g w)) := by
            funext w; ext u h; rfl
          rw [h2]
          exact E_curry.continuous.comp_aestronglyMeasurable h1
        · refine ae_of_all _ fun w x _ => ?_
          rw [norm_smul, phaseCLM_apply, Complex.norm_exp_ofReal_mul_I, one_mul,
            LinearIsometryEquiv.norm_map]
          exact norm_phaseML_le (k + 1) w (g w)
      refine ⟨fun v => ?_, fun j hj => ?_⟩
      · let _ : NormedAddCommGroup (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) :=
          inferInstance
        let _ : NormedSpace ℝ (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) :=
          inferInstance
        have hfderiv_eq : fderiv ℝ (iteratedFDeriv ℝ k f) v =
            ∫ w : V, Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w)) ∂μ :=
          (hderiv_k v).fderiv
        have hint_E : Integrable
            (fun w : V => Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w))) μ := by
          have h2 : (fun w : V => Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w))) =
              fun w : V => E_curry (Complex.exp (phaseCLM w v) • phaseML (k + 1) w (g w)) := by
            funext w; ext u h; rfl
          rw [h2]
          refine (hg_int (k + 1) hk).mono'
            (E_curry.continuous.comp_aestronglyMeasurable (hterm_meas (k + 1) v))
            (ae_of_all _ fun w => ?_)
          rw [LinearIsometryEquiv.norm_map]
          exact hterm_norm (k + 1) v w
        ext h
        rw [iteratedFDeriv_succ_apply_left, hfderiv_eq]
        let evL : (V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) →L[ℝ] F :=
          LinearMap.mkContinuous
            { toFun := fun (L : V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => V) F) =>
                L (h 0) (Fin.tail h)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            (‖h 0‖ * ∏ i : Fin k, ‖Fin.tail h i‖) fun L => by
              change ‖L (h 0) (Fin.tail h)‖ ≤ _
              calc ‖L (h 0) (Fin.tail h)‖
                  ≤ ‖L (h 0)‖ * ∏ i : Fin k, ‖Fin.tail h i‖ := (L (h 0)).le_opNorm _
                _ ≤ (‖L‖ * ‖h 0‖) * ∏ i : Fin k, ‖Fin.tail h i‖ :=
                    mul_le_mul_of_nonneg_right (L.le_opNorm _)
                      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                _ = (‖h 0‖ * ∏ i : Fin k, ‖Fin.tail h i‖) * ‖L‖ := by ring
        let evR : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => V) F →L[ℝ] F :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => V) F h
        change evL (∫ w : V, Complex.exp (phaseCLM w v) • E_curry (phaseML (k + 1) w (g w)) ∂μ) =
          evR (∫ w : V, Complex.exp (phaseCLM w v) • phaseML (k + 1) w (g w) ∂μ)
        rw [← evL.integral_comp_comm hint_E, ← evR.integral_comp_comm (hterm_int (k + 1) hk v)]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        change Complex.exp (phaseCLM w v) • phaseML (k + 1) w (g w) (Fin.cons (h 0) (Fin.tail h)) =
          Complex.exp (phaseCLM w v) • phaseML (k + 1) w (g w) h
        rw [Fin.cons_self_tail]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
        · exact h_diff_lt j hlt
        · exact fun v => (hderiv_k v).differentiableAt
  -- Continuity of `iteratedFDeriv ℝ n f` via `continuous_of_dominated`
  have hcont_n : Continuous (iteratedFDeriv ℝ n f) := by
    have hfun_eq : iteratedFDeriv ℝ n f =
        fun v : V => ∫ w : V, Complex.exp (phaseCLM w v) • phaseML n w (g w) ∂μ :=
      funext (hind n le_rfl).1
    rw [hfun_eq]
    refine continuous_of_dominated (bound := fun w : V => (2 * π * ‖w‖) ^ n * ‖g w‖)
      (fun v => hterm_meas n v)
      (fun v => ae_of_all _ fun w => hterm_norm n v w)
      (hg_int n le_rfl)
      (ae_of_all _ fun w => ?_)
    have hc : Continuous (fun v : V => Complex.exp (phaseCLM w v)) :=
      Complex.continuous_exp.comp (phaseCLM w).continuous
    exact hc.smul continuous_const
  refine ⟨contDiff_iff_continuous_differentiable.2 ⟨fun m hm => ?_, fun m hm => ?_⟩,
    fun k hk v => ?_⟩
  · have hmn : m ≤ n := by exact_mod_cast hm
    rcases lt_or_eq_of_le hmn with hlt | rfl
    · exact ((hind n le_rfl).2 m hlt).continuous
    · exact hcont_n
  · have hmn : m < n := by exact_mod_cast hm
    exact (hind n le_rfl).2 m hmn
  · have heq := (hind k hk).1 v
    refine ⟨heq, ?_⟩
    rw [heq]
    calc ‖∫ w : V, Complex.exp (phaseCLM w v) • phaseML k w (g w) ∂μ‖
        ≤ ∫ w : V, ‖Complex.exp (phaseCLM w v) • phaseML k w (g w)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : V, (2 * π * ‖w‖) ^ k * ‖g w‖ ∂μ :=
          integral_mono (hterm_int k hk v).norm (hg_int k hk) (fun w => hterm_norm k v w)

end ParametricFourier

/-- **2D Fourier truncation `C^∞` smoothness, global `C^m` bound, and exact `C^m` error**
(`(e:earlyfield)`, `sqg.tex` lines 2240 & 2266–2279):
for any measurable set `S : Set E2` and continuous integrable `f : E2 → ℝ`:
1. If `∀ k ≤ m, IntegrableOn (fun w => (2π ‖w‖)^k * ‖𝓕 fℂ w‖) S volume`, then `fourierTrunc2D S f`
   is `ContDiff ℝ m` with `‖iteratedFDeriv ℝ k (fourierTrunc2D S f) v‖ ≤ ∫ w in S, (2π ‖w‖)^k * ‖𝓕 fℂ w‖`.
2. If moreover `∀ k ≤ m, Integrable (fun w => (2π ‖w‖)^k * ‖𝓕 fℂ w‖) volume`, then `f` and
   `fourierTrunc2D S f - f` are `ContDiff ℝ m`, and for every `k ≤ m` and `v : E2`:
   `‖iteratedFDeriv ℝ k (fun x => fourierTrunc2D S f x - f x) v‖ ≤ ∫ w in Sᶜ, (2π ‖w‖)^k * ‖𝓕 fℂ w‖`. -/
theorem fourierTrunc2D_cm_bounds {S : Set E2} (hSm : MeasurableSet S)
    {f : E2 → ℝ} (hcont : Continuous f) (hf_int : Integrable f) {m : ℕ}
    (hhat_int : ∀ k ≤ m, Integrable (fun w : E2 => (2 * π * ‖w‖) ^ k *
      ‖𝓕 (fun x : E2 => (f x : ℂ)) w‖) volume) :
    ContDiff ℝ m (fourierTrunc2D S f) ∧
    (∀ k ≤ m, ∀ v : E2,
      ‖iteratedFDeriv ℝ k (fourierTrunc2D S f) v‖ ≤
        ∫ w in S, (2 * π * ‖w‖) ^ k * ‖𝓕 (fun x : E2 => (f x : ℂ)) w‖) ∧
    (∀ k ≤ m, ∀ v : E2,
      ‖iteratedFDeriv ℝ k (fun x => fourierTrunc2D S f x - f x) v‖ ≤
        ∫ w in Sᶜ, (2 * π * ‖w‖) ^ k * ‖𝓕 (fun x : E2 => (f x : ℂ)) w‖) := by
  let fℂ : E2 → ℂ := fun x => (f x : ℂ)
  let Fhat : E2 → ℂ := 𝓕 fℂ
  have hfℂ_int : Integrable fℂ := hf_int.ofReal
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) hfℂ_int
  have hFhat_int : Integrable Fhat := by
    have h0 := hhat_int 0 (Nat.zero_le m)
    simp only [pow_zero, one_mul] at h0
    exact h0.mono' hFhat_cont.aestronglyMeasurable (ae_of_all _ fun w => le_rfl)
  -- Apply `fourierIntegral_contDiff_and_bound` on `volume.restrict S` and `volume.restrict Sᶜ`
  have hS := fourierIntegral_contDiff_and_bound (μ := volume.restrict S) (g := Fhat) (n := m)
    hFhat_cont.aestronglyMeasurable (fun j hj => (hhat_int j hj).integrableOn)
  have hSc := fourierIntegral_contDiff_and_bound (μ := volume.restrict Sᶜ) (g := Fhat) (n := m)
    hFhat_cont.aestronglyMeasurable (fun j hj => (hhat_int j hj).integrableOn)
  have htrunc_eq : fourierTrunc2D S f =
      Complex.reCLM ∘ (fun v : E2 => ∫ w in S, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) := by
    ext v; rfl
  have hdiff_eq : (fun x : E2 => fourierTrunc2D S f x - f x) =
      (-Complex.reCLM) ∘ (fun v : E2 => ∫ w in Sᶜ, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) := by
    ext v
    have hinv := (Complex.continuous_ofReal.comp hcont).fourierInv_fourier_eq hfℂ_int hFhat_int
    have hfv : (f v : ℂ) = ∫ w : E2, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w := by
      have h1 : 𝓕⁻ (𝓕 fℂ) v = fℂ v := congrFun hinv v
      rw [Real.fourierInv_eq'] at h1
      change fℂ v = _
      rw [← h1]
      exact integral_congr_ae (ae_of_all _ fun w => by dsimp only; rw [real_inner_comm w v])
    have hg_int : Integrable (fun w : E2 => Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) := by
      refine hFhat_int.norm.mono' ?_ (ae_of_all _ fun w => ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)).aestronglyMeasurable.smul
          hFhat_cont.aestronglyMeasurable)
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsplit := integral_add_compl hSm hg_int
    have hsub : (∫ w in S, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) - (f v : ℂ) =
        -(∫ w in Sᶜ, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w) := by
      rw [hfv, ← hsplit]; ring
    have hre := congrArg Complex.re hsub
    change (∫ w in S, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) * Fhat w).re - f v =
      -(∫ w in Sᶜ, Complex.exp (↑(2 * π * ⟪v, w⟫) * I) • Fhat w).re
    simpa only [smul_eq_mul, Complex.sub_re, Complex.ofReal_re, Complex.neg_re] using hre
  have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  refine ⟨?_, fun k hk v => ?_, fun k hk v => ?_⟩
  · rw [htrunc_eq]; exact Complex.reCLM.contDiff.comp hS.1
  · rw [htrunc_eq, Complex.reCLM.iteratedFDeriv_comp_left hS.1.contDiffAt (by exact_mod_cast hk)]
    calc ‖Complex.reCLM.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun x => ∫ w in S, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v)‖
        ≤ ‖Complex.reCLM‖ *
          ‖iteratedFDeriv ℝ k (fun x => ∫ w in S, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ∫ w in S, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ :=
          mul_le_mul hnorm_re (hS.2 k hk v).2 (norm_nonneg _) zero_le_one
      _ = ∫ w in S, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ := one_mul _
  · rw [hdiff_eq, (-Complex.reCLM).iteratedFDeriv_comp_left hSc.1.contDiffAt (by exact_mod_cast hk)]
    calc ‖(-Complex.reCLM).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fun x => ∫ w in Sᶜ, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v)‖
        ≤ ‖-Complex.reCLM‖ *
          ‖iteratedFDeriv ℝ k (fun x => ∫ w in Sᶜ, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • Fhat w) v‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ∫ w in Sᶜ, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ := by
          rw [norm_neg]
          exact mul_le_mul hnorm_re (hSc.2 k hk v).2 (norm_nonneg _) zero_le_one
      _ = ∫ w in Sᶜ, (2 * π * ‖w‖) ^ k * ‖Fhat w‖ := one_mul _

end SQG.Slow

