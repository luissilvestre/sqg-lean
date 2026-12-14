/-
Horizontal rescaling (`λ ↔ 1`), `dxT` linearity and `d → ∞` convergence on `PerX N ∧ ContDiffOn ℝ 1`
functions, and `Coeffs.OK` integrating-factor bounds for `SQG.NonlinClose`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`),
with flat import `Sqg.Strip.NonlinClose.SobolevRep` (+ `Sqg.Strip.Passage` for `Coeffs.OK`).
-/
import Sqg.Strip.NonlinClose.SobolevRep
import Sqg.Strip.Passage

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### 1. Horizontal rescaling (`CmLe`, `ZeroExt`, `HmLeJ`, `graphVel`, `Tcut`) -/

lemma cmLe_scaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {Z : ℝ × ℝ → ℝ} {δ c : ℝ}
    (hZ : CmLe P m Z δ) :
    CmLe P m (fun q => Z (c * q.1, q.2)) ((max 1 |c|) ^ m * δ) := by
  have hδ0 : 0 ≤ δ := by
    have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E := by
      refine ⟨trivial, ?_⟩
      rw [profile_E_eq_union hP]; exact Or.inr ⟨hP.lo_lt_hi.le, le_rfl⟩
    exact (norm_nonneg _).trans (hZ.2 0 (Nat.zero_le _) _ hmem)
  refine ⟨hZ.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun a ha => ⟨trivial, ha.2⟩), fun i hi q hq => ?_⟩
  have hsc := Rescale.norm_iteratedFDerivWithin_scaleX_le (c := c) (uniqueDiffOn_univ_prod_E hP) hZ.1 i hi q hq.2
  have hpow : (max 1 |c|) ^ i ≤ (max 1 |c|) ^ m := pow_le_pow_right₀ (le_max_left 1 |c|) hi
  calc ‖iteratedFDerivWithin ℝ i (fun a => Z (c * a.1, a.2)) (univ ×ˢ P.E) q‖
      ≤ (max 1 |c|) ^ i * ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) (c * q.1, q.2)‖ := hsc
    _ ≤ (max 1 |c|) ^ m * δ := mul_le_mul hpow (hZ.2 i hi (c * q.1, q.2) ⟨trivial, hq.2⟩) (norm_nonneg _) (by positivity)

lemma zeroExt_scaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {q : ℝ × ℝ → ℝ} (c : ℝ)
    (hq : ZeroExt P m q) : ZeroExt P m (fun a => q (c * a.1, a.2)) := by
  have hU := uniqueDiffOn_univ_prod_E hP
  refine ⟨hq.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun a ha => ⟨trivial, ha.2⟩), fun i hi a ha => ?_⟩
  have hpre : (⇑(Rescale.scaleXCLM c) ⁻¹' ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
    ext p; simp [Rescale.scaleXCLM_apply]
  have hfun : (fun p : ℝ × ℝ => q (c * p.1, p.2)) = q ∘ ⇑(Rescale.scaleXCLM c) := by
    ext p; simp [Rescale.scaleXCLM_apply]
  have haE : a.2 ∈ P.E := by
    rw [profile_E_eq_symE]
    rcases ha with h | h <;> exact ⟨by linarith [hP.lo_lt_hi], by linarith [hP.lo_lt_hi]⟩
  have hi_le : (i : WithTop ℕ∞) ≤ ((m - 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (show i ≤ m - 1 by omega)
  rw [hfun]
  have hcomp := (Rescale.scaleXCLM c).iteratedFDerivWithin_comp_right hq.1 hU (by rwa [hpre])
    (x := a) (by simp [Rescale.scaleXCLM_apply, haE]) hi_le
  rw [hpre, Rescale.scaleXCLM_apply] at hcomp
  rw [hcomp, hq.2 i hi (c * a.1, a.2) ha]
  ext v; simp

private lemma isTest_bdd_dxy {N : ℝ} {P : Profile} (hN : 0 < N) (_hP : P.IsStrip)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) (i j : ℕ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, |dxy i j ψ q| ≤ M := by
  have h2πN : 0 < 2 * π * N := by positivity
  have hcont : Continuous (dxy i j ψ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
      (fun l => if (l : ℕ) < i then (1, 0) else (0, 1))).continuous.comp
      (hψ.1.continuous_iteratedFDeriv (by simp))
  obtain ⟨δ, hδ, hzero⟩ := hψ.2.2
  have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun q => ?_⟩
  by_cases hqy : P.hi - δ / 2 < |q.2|
  · have hopen : IsOpen {p : ℝ × ℝ | P.hi - δ < |p.2|} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
    have hfeq : ψ =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds (by show P.hi - δ < |q.2|; linarith))
        fun p hp => hzero p (Or.inr hp.le)
    have h0 : iteratedFDeriv ℝ (i + j) ψ q = 0 := by
      rw [(hfeq.iteratedFDeriv ℝ (i + j)).eq_of_nhds]
      cases h : i + j with
      | zero =>
        ext v; simp
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
    dsimp only [dxy]; rw [h0]; simp
  · push Not at hqy
    set x₀ := toIocMod h2πN 0 q.1
    let k : ℤ := -toIocDiv h2πN 0 q.1
    have hk : q.1 = x₀ + (-k : ℤ) * (2 * π * N) := by
      have h1 : x₀ - q.1 = (k : ℝ) * (2 * π * N) := by simp [k, x₀, zsmul_eq_mul]
      push_cast; linarith
    have hx₀_mem : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
      have hm := toIocMod_mem_Ioc h2πN 0 q.1
      exact ⟨hm.1.le, by linarith [hm.2]⟩
    have hper_shift : (fun p : ℝ × ℝ => ψ (p + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)))) = ψ := by
      ext p
      have hp : Function.Periodic (fun t => ψ (t, p.2)) (2 * π * N) := fun t => hψ.2.1 (t, p.2)
      change ψ (p.1 + ((-k : ℤ) : ℝ) * (2 * π * N), p.2 + 0) = ψ p
      rw [add_zero]; exact hp.int_mul (-k) p.1
    have hderiv_eq : iteratedFDeriv ℝ (i + j) ψ q = iteratedFDeriv ℝ (i + j) ψ (x₀, q.2) := by
      have hit := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := ψ)
        ((((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) (x₀, q.2)
      rw [hper_shift] at hit
      have hpt : (x₀, q.2) + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)) = q :=
        Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp)
      rw [hpt] at hit; exact hit.symm
    have hmem : (x₀, q.2) ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ Icc (-P.hi) P.hi :=
      ⟨hx₀_mem, abs_le.1 (by linarith)⟩
    dsimp only [dxy]; rw [hderiv_eq]
    have := (hM (x₀, q.2) hmem).trans (le_max_left M 0)
    rwa [Real.norm_eq_abs] at this

/-- Forward rescaling of `HmLeJ` from period `2πN` to `2πN'` (`N' = K * (N / lam)`):
`ft(X, y) = f(lam * X, y)`. -/
theorem hmLeJ_rescale_up {P : Profile} (hP : P.IsStrip) {N lam : ℝ} {K m J : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) (hK : 1 ≤ K)
    {f : ℝ × ℝ → ℝ} {η : ℝ} (hf_per : PerX N f) (hf : HmLeJ N P m J f η) :
    let N' : ℝ := (K : ℝ) * (N / lam)
    let s : ℝ := √(K : ℝ) * max (lam ^ m / √lam) (1 / √lam)
    HmLeJ N' P m J (fun q => f (lam * q.1, q.2)) (s * η) := by
  intro N' s
  have hE_meas : MeasurableSet P.E := by rw [profile_E_eq_symE]; exact measurableSet_symE hP.lo_pos
  have h2πN : 0 < 2 * π * N := by positivity
  have hPlam : 0 < 2 * π * N / lam := div_pos h2πN hlam
  have h2πN'_eq : 2 * π * N' = (K : ℝ) * (2 * π * N / lam) := by dsimp only [N']; ring
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hs_pos : 0 < s := by
    have h1 : 0 < 1 / √lam := by positivity
    exact mul_pos (Real.sqrt_pos.2 hKpos) (lt_of_lt_of_le h1 (le_max_right _ _))
  have hft_int : Integrable (fun q => f (lam * q.1, q.2)) (cylMeasure N' P) := by
    unfold cylMeasure; rw [h2πN'_eq]
    have h1 : Integrable (fun q => f (lam * q.1, q.2))
        ((volume.restrict (Ioc 0 (2 * π * N / lam))).prod (volume.restrict P.E)) := by
      rw [Rescale.integrable_prod_scaleX_iff (a := 0) (b := 2 * π * N / lam) hlam f]
      have hf1 : Integrable f ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) := hf.1
      simpa only [mul_zero, mul_div_cancel₀ _ hlam.ne'] using hf1
    exact Rescale.integrable_prod_period_mul hPlam K (fun x y => by
      have harg : lam * (x + 2 * π * N / lam) = lam * x + 2 * π * N := by field_simp [hlam.ne']
      rw [harg]; exact hf_per (lam * x, y)) h1
  refine ⟨hft_int, ?_⟩
  have hwl : ∀ i j : ℕ, i ≤ m →
      weakL2 N' P i j (fun q => f (lam * q.1, q.2)) ≤ ENNReal.ofReal s * weakL2 N P i j f := by
    intro i j him
    refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
    have hψ_sq_int : Integrable (fun q => ψ q ^ 2)
        ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) := by
      rw [← h2πN'_eq]
      exact (isCylTest_memLp hP.lo_pos hψ_test).integrable_sq
    have havg := Rescale.test_avg_up (P := 2 * π * N) (lam := lam) (K := K) (E := P.E)
      h2πN hlam hK hE_meas (fun x y => hf_per (x, y)) hf.1 hψ_test.1
      (fun x y => by rw [← h2πN'_eq]; exact hψ_test.2.1 (x, y))
      (by rwa [← h2πN'_eq]) hψ_sq_int (isTest_bdd_dxy (by positivity) hP hψ_test)
    set ψ_avg : ℝ × ℝ → ℝ := fun q =>
      (√((K : ℝ) * lam))⁻¹ * ∑ k ∈ Finset.range K, ψ (q.1 / lam + (k : ℝ) * (2 * π * N / lam), q.2)
    have hψavg_test : IsTest N P ψ_avg := by
      obtain ⟨δ, hδ, hzero⟩ := hψ_test.2.2
      exact ⟨havg.1, fun q => havg.2.1 q.1 q.2, δ, hδ, fun q hq => havg.2.2.1 q fun x => hzero (x, q.2) hq⟩
    have hid := havg.2.2.2.2 i j
    have hlami_le : √(K : ℝ) * lam ^ i / √lam ≤ s := by
      have hdiv_le : lam ^ i / √lam ≤ max (lam ^ m / √lam) (1 / √lam) := by
        rcases le_total lam 1 with hle1 | hge1
        · exact (div_le_div_of_nonneg_right (pow_le_one₀ hlam.le hle1) (Real.sqrt_nonneg lam)).trans
            (le_max_right _ _)
        · exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ hge1 him) (Real.sqrt_nonneg lam)).trans
            (le_max_left _ _)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le (Real.sqrt_nonneg _)
    have hbd_real : |∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂(cylMeasure N' P)| ≤
        s * |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)| := by
      have hrew : ∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂(cylMeasure N' P) =
          √(K : ℝ) * lam ^ i / √lam * ∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P) := by
        unfold cylMeasure; rw [h2πN'_eq]; exact hid
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hlami_le (abs_nonneg _)
    calc ENNReal.ofReal |∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂(cylMeasure N' P)|
        ≤ ENNReal.ofReal (s * |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)|) :=
          ENNReal.ofReal_le_ofReal hbd_real
      _ = ENNReal.ofReal s * ENNReal.ofReal |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)| :=
          ENNReal.ofReal_mul hs_pos.le
      _ ≤ ENNReal.ofReal s * weakL2 N P i j f := by
          gcongr
          exact le_iSup (fun p : {p : ℝ × ℝ → ℝ // IsTest N P p ∧ ∫ q, p q ^ 2 ∂(cylMeasure N P) ≤ 1} =>
            ENNReal.ofReal |∫ q, f q * dxy i j p.1 q ∂(cylMeasure N P)|) ⟨ψ_avg, hψavg_test, havg.2.2.2.1⟩
  calc hmSq N' P m J (fun q => f (lam * q.1, q.2))
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ENNReal.ofReal (s ^ 2) * weakL2 N P i j f ^ 2 := by
        unfold hmSq
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc weakL2 N' P i j (fun q => f (lam * q.1, q.2)) ^ 2
            ≤ (ENNReal.ofReal s * weakL2 N P i j f) ^ 2 := by gcongr; exact hwl i j him
          _ = ENNReal.ofReal (s ^ 2) * weakL2 N P i j f ^ 2 := by
              rw [mul_pow, ← ENNReal.ofReal_pow hs_pos.le 2]
    _ = ENNReal.ofReal (s ^ 2) * hmSq N P m J f := by
        unfold hmSq; simp_rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (η ^ 2) := by gcongr; exact hf.2
    _ = ENNReal.ofReal ((s * η) ^ 2) := by rw [← ENNReal.ofReal_mul (sq_nonneg s), ← mul_pow]

/-- Backward rescaling of `HmLeJ` from period `2πN'` (`N' = K * (N / lam)`) back to `2πN`:
`g(x, y) = gt(x / lam, y)` for `(N / lam)`-periodic `gt`. -/
theorem hmLeJ_rescale_down {P : Profile} (hP : P.IsStrip) {N lam : ℝ} {K m J : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) (hK : 1 ≤ K)
    {gt : ℝ × ℝ → ℝ} {A : ℝ} (hgt_per : PerX (N / lam) gt)
    (hgt : HmLeJ ((K : ℝ) * (N / lam)) P m J gt A) :
    let r : ℝ := (√(K : ℝ))⁻¹ * max (√lam) (√lam / lam ^ m)
    HmLeJ N P m J (fun q => gt (q.1 / lam, q.2)) (r * A) := by
  intro r
  set N' : ℝ := (K : ℝ) * (N / lam)
  have hE_meas : MeasurableSet P.E := by rw [profile_E_eq_symE]; exact measurableSet_symE hP.lo_pos
  have h2πN : 0 < 2 * π * N := by positivity
  have h2πN'_eq : 2 * π * N' = (K : ℝ) * (2 * π * N / lam) := by dsimp only [N']; ring
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hr_pos : 0 < r := mul_pos (inv_pos.2 (Real.sqrt_pos.2 hKpos))
    (lt_of_lt_of_le (Real.sqrt_pos.2 hlam) (le_max_left _ _))
  have hgt_int' : Integrable gt ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) := by
    rw [← h2πN'_eq]; exact hgt.1
  have hdown_int : Integrable (fun q => gt (q.1 / lam, q.2)) (cylMeasure N P) := by
    have h0 := Rescale.test_scale_down (P := 2 * π * N) (lam := lam) (K := K) (E := P.E)
      h2πN hlam hK hE_meas (fun x y => by
        have hrew : 2 * π * N / lam = 2 * π * (N / lam) := by ring
        rw [hrew]; exact hgt_per (x, y))
      hgt_int' (contDiff_const (c := (0 : ℝ))) (fun _ _ => rfl)
      (by simp only [sq, mul_zero, integral_zero, zero_le_one])
      (by simp only [sq, mul_zero]; exact integrable_zero _ _ _)
      (fun i j => ⟨0, fun q => by
        have h0 : iteratedFDeriv ℝ (i + j) (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
          cases h : i + j with
          | zero => ext v; simp
          | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
        rw [h0]; simp⟩)
    exact h0.2.2.2.2.1
  refine ⟨hdown_int, ?_⟩
  have hwl : ∀ i j : ℕ, i ≤ m →
      weakL2 N P i j (fun q => gt (q.1 / lam, q.2)) ≤ ENNReal.ofReal r * weakL2 N' P i j gt := by
    intro i j him
    refine iSup_le fun ⟨φ, hφ_test, hφ_L2⟩ => ?_
    have hφ_sq_int : Integrable (fun q => φ q ^ 2)
        ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) :=
      (isCylTest_memLp hP.lo_pos hφ_test).integrable_sq
    have hsc := Rescale.test_scale_down (P := 2 * π * N) (lam := lam) (K := K) (E := P.E)
      h2πN hlam hK hE_meas (fun x y => by
        have hrew : 2 * π * N / lam = 2 * π * (N / lam) := by ring
        rw [hrew]; exact hgt_per (x, y))
      hgt_int' hφ_test.1 (fun x y => hφ_test.2.1 (x, y)) hφ_L2 hφ_sq_int
      (isTest_bdd_dxy hN hP hφ_test)
    set φt : ℝ × ℝ → ℝ := fun q => (√((K : ℝ) / lam))⁻¹ * φ (lam * q.1, q.2)
    have hφt_test : IsTest N' P φt := by
      obtain ⟨δ, hδ, hzero⟩ := hφ_test.2.2
      exact ⟨hsc.1, fun q => by rw [h2πN'_eq]; exact hsc.2.1 q.1 q.2, δ, hδ,
        fun q hq => hsc.2.2.1 q fun x => hzero (x, q.2) hq⟩
    have hφt_L2 : ∫ q, φt q ^ 2 ∂(cylMeasure N' P) ≤ 1 := by
      unfold cylMeasure; rw [h2πN'_eq]; exact hsc.2.2.2.1
    have hid := hsc.2.2.2.2.2 i j
    have hlami_le : (√(K : ℝ))⁻¹ * (√lam / lam ^ i) ≤ r := by
      have hdiv_le : √lam / lam ^ i ≤ max (√lam) (√lam / lam ^ m) := by
        rcases le_total lam 1 with hle1 | hge1
        · have hpow : lam ^ m ≤ lam ^ i := pow_le_pow_of_le_one hlam.le hle1 him
          exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg lam) (pow_pos hlam m) hpow).trans (le_max_right _ _)
        · have hpow : (1 : ℝ) ≤ lam ^ i := one_le_pow₀ hge1
          exact (div_le_self (Real.sqrt_nonneg lam) hpow).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have hbd_real : |∫ q, gt (q.1 / lam, q.2) * dxy i j φ q ∂(cylMeasure N P)| ≤
        r * |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)| := by
      have hrew : ∫ q, gt (q.1 / lam, q.2) * dxy i j φ q ∂(cylMeasure N P) =
          (√(K : ℝ))⁻¹ * (√lam / lam ^ i) * ∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P) := by
        unfold cylMeasure; rw [h2πN'_eq]; exact hid
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hlami_le (abs_nonneg _)
    calc ENNReal.ofReal |∫ q, gt (q.1 / lam, q.2) * dxy i j φ q ∂(cylMeasure N P)|
        ≤ ENNReal.ofReal (r * |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)|) :=
          ENNReal.ofReal_le_ofReal hbd_real
      _ = ENNReal.ofReal r * ENNReal.ofReal |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)| :=
          ENNReal.ofReal_mul hr_pos.le
      _ ≤ ENNReal.ofReal r * weakL2 N' P i j gt := by
          gcongr
          exact le_iSup (fun p : {p : ℝ × ℝ → ℝ // IsTest N' P p ∧ ∫ q, p q ^ 2 ∂(cylMeasure N' P) ≤ 1} =>
            ENNReal.ofReal |∫ q, gt q * dxy i j p.1 q ∂(cylMeasure N' P)|) ⟨φt, hφt_test, hφt_L2⟩
  calc hmSq N P m J (fun q => gt (q.1 / lam, q.2))
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1),
          ENNReal.ofReal (r ^ 2) * weakL2 N' P i j gt ^ 2 := by
        unfold hmSq
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        calc weakL2 N P i j (fun q => gt (q.1 / lam, q.2)) ^ 2
            ≤ (ENNReal.ofReal r * weakL2 N' P i j gt) ^ 2 := by gcongr; exact hwl i j him
          _ = ENNReal.ofReal (r ^ 2) * weakL2 N' P i j gt ^ 2 := by
              rw [mul_pow, ← ENNReal.ofReal_pow hr_pos.le 2]
    _ = ENNReal.ofReal (r ^ 2) * hmSq N' P m J gt := by
        unfold hmSq; simp_rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (A ^ 2) := by gcongr; exact hgt.2
    _ = ENNReal.ofReal ((r * A) ^ 2) := by rw [← ENNReal.ofReal_mul (sq_nonneg r), ← mul_pow]

lemma graphVel_scaleX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ}
    (hlam : lam ≠ 0) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  have hθ : physScalar P lam Z = physScalar P 1 (fun a => Z (lam * a.1, a.2)) := by
    ext z; dsimp only [physScalar, graphScalar]
    have hiff : (∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2) ↔ (∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2) := by
      simp only [one_mul]
    by_cases h : ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2
    · simp only [h, ↓reduceIte, one_mul]
    · have h' : ¬ ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := fun hh => h (hiff.2 hh)
      simp only [h, h', ↓reduceIte]
  simp only [graphVel, hθ, div_one, mul_div_cancel₀ _ hlam]

lemma graphVel_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (N : ℝ) {lam : ℝ}
    {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) : PerX N (graphVel ϱ k P lam Z) := by
  intro q
  have hθ_shift : ∀ w : ℝ × ℝ, physScalar P lam Z (w.1 + 2 * π * N / lam, w.2) = physScalar P lam Z w := by
    intro w; dsimp only [physScalar, graphScalar]
    by_cases hlam : lam = 0
    · subst hlam; simp
    · have harg : lam * (w.1 + 2 * π * N / lam) = lam * w.1 + 2 * π * N := by field_simp
      have hZ_eq : ∀ y, Z (lam * (w.1 + 2 * π * N / lam), y) = Z (lam * w.1, y) := fun y => by
        rw [harg]; exact hZ (lam * w.1, y)
      simp_rw [hZ_eq]
  have hKd_shift : ∀ (d : ℝ) (z : ℝ × ℝ),
      Kd ϱ d (physScalar P lam Z) (z.1 + 2 * π * N / lam, z.2) = Kd ϱ d (physScalar P lam Z) z := fun d z => by
    have hnp_shift : ∀ w : ℝ × ℝ, nearPotential ϱ d (physScalar P lam Z) (w.1 + 2 * π * N / lam, w.2) =
        nearPotential ϱ d (physScalar P lam Z) w := fun w => by
      rw [NearPot.nearPotential_eq_sub, NearPot.nearPotential_eq_sub]
      congr 1; ext u; congr 1
      have h1 : (w.1 + 2 * π * N / lam, w.2) - u = ((w - u).1 + 2 * π * N / lam, (w - u).2) := by
        ext <;> simp [sub_eq_add_neg]; ring
      rw [h1, hθ_shift]
    have hfeq : (fun w : ℝ × ℝ => nearPotential ϱ d (physScalar P lam Z) (w + (2 * π * N / lam, 0))) =
        nearPotential ϱ d (physScalar P lam Z) := funext fun w => by
      change nearPotential ϱ d (physScalar P lam Z) (w.1 + 2 * π * N / lam, w.2 + 0) = _
      rw [add_zero]; exact hnp_shift w
    have hfd : fderiv ℝ (fun w : ℝ × ℝ => nearPotential ϱ d (physScalar P lam Z) (w + (2 * π * N / lam, 0))) z =
        fderiv ℝ (nearPotential ϱ d (physScalar P lam Z)) (z + (2 * π * N / lam, 0)) :=
      fderiv_comp_add_right (2 * π * N / lam, (0 : ℝ))
    rw [hfeq] at hfd
    dsimp only [Kd]
    have hpt : z + (2 * π * N / lam, (0 : ℝ)) = (z.1 + 2 * π * N / lam, z.2) := Prod.ext rfl (add_zero _)
    rw [hpt] at hfd; rw [← hfd]
  have hself_shift : ∀ z : ℝ × ℝ,
      selfVel ϱ k (physScalar P lam Z) (z.1 + 2 * π * N / lam, z.2) = selfVel ϱ k (physScalar P lam Z) z := fun z => by
    cases k with
    | some d => exact hKd_shift d z
    | none =>
      dsimp only [selfVel, fullVel]
      congr 1; funext d; exact hKd_shift d z
  dsimp only [graphVel]
  rw [hZ q, add_div]
  exact hself_shift (q.1 / lam, q.2 + Z q)

lemma Tcut_scaleX (ϱ : GevreyBump) (d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (P : Profile) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z q a =
      Tcut ϱ d 1 P (fun p => Z (lam * p.1, p.2)) (fun p => q (lam * p.1, p.2)) (a.1 / lam, a.2) := by
  unfold Tcut
  have h1 := Measure.integral_comp_mul_left (g := fun x' : ℝ =>
    ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) lam
  rw [abs_of_pos (inv_pos.2 hlam), smul_eq_mul] at h1
  have h2 : (∫ x' : ℝ, ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) =
      lam * ∫ u : ℝ, ∫ y' in P.E,
        Gcut ϱ d ((a.1 - lam * u) / lam, a.2 - y' + Z a - Z (lam * u, y')) * q (lam * u, y') / lam := by
    have hmul := congrArg (fun z => lam * z) h1
    field_simp [hlam.ne'] at hmul
    linarith
  rw [h2, ← integral_const_mul]
  congr 1; ext u
  rw [← integral_const_mul]
  congr 1; ext y'
  have hsub : (a.1 - lam * u) / lam = a.1 / lam - u := by field_simp [hlam.ne']
  rw [hsub, mul_div_cancel₀ _ hlam.ne']
  field_simp [hlam.ne']

lemma Tcut_perX (ϱ : GevreyBump) (d lam N : ℝ) (P : Profile) {Z q : ℝ × ℝ → ℝ}
    (hZ : PerX N Z) (hq : PerX N q) : PerX N (Tcut ϱ d lam P Z q) := fun a => by
  unfold Tcut
  have hch := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => ∫ y' in P.E,
      Gcut ϱ d ((a.1 + 2 * π * N - x') / lam, a.2 - y' + Z (a.1 + 2 * π * N, a.2) - Z (x', y')) *
      q (x', y') / lam) (2 * π * N)
  rw [← hch]
  congr 1; ext x'; congr 1; ext y'
  have h1 : a.1 + 2 * π * N - (x' + 2 * π * N) = a.1 - x' := by ring
  rw [h1, hZ a, hZ (x', y'), hq (x', y')]

lemma dxT_perX (ϱ : GevreyBump) (k : Option ℝ) (lam N : ℝ) (P : Profile) {Z q : ℝ × ℝ → ℝ}
    (hZ : PerX N Z) (hq : PerX N q) : PerX N (dxT ϱ k lam P Z q) := fun a => by
  have hT_per : ∀ d : ℝ, deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) (a.1 + 2 * π * N) =
      deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := fun d => by
    have hshift : (fun x => Tcut ϱ d lam P Z q (x + 2 * π * N, a.2)) =
        fun x => Tcut ϱ d lam P Z q (x, a.2) := funext fun x => Tcut_perX ϱ d lam N P hZ hq (x, a.2)
    have hcomp := deriv_comp_add_const (f := fun x => Tcut ϱ d lam P Z q (x, a.2)) (2 * π * N) a.1
    rw [hshift] at hcomp; exact hcomp.symm
  cases k with
  | some d => exact hT_per d
  | none =>
    dsimp only [dxT]
    congr 1; funext d; exact hT_per d

/-! ### 2. `dxT` differentiability, linearity, `d → ∞` convergence, and full scaling -/

/-- Any `PerX N` `ContDiffOn ℝ 1` function on `univ ×ˢ P.E` is globally `C¹`-bounded on `univ ×ˢ P.E`. -/
theorem c1_bdd_of_perX_contDiffOn {P : Profile} (hP : P.IsStrip) {N : ℝ} (hN : 0 < N)
    {q : ℝ × ℝ → ℝ} (hq_per : PerX N q) (hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E)) :
    ∃ M : ℝ, 0 ≤ M ∧ CmLe P 1 q M := by
  have h2πN : 0 < 2 * π * N := by positivity
  have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
    rw [profile_E_eq_symE]; exact isCompact_Icc.prod (isCompact_symE hP.lo_pos)
  have hU := uniqueDiffOn_univ_prod_E hP
  have hcont0 : ContinuousOn q (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
    hq_cd1.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)
  have hcont1 : ContinuousOn (iteratedFDerivWithin ℝ 1 q (univ ×ˢ P.E)) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
    (hq_cd1.continuousOn_iteratedFDerivWithin (by simp) hU).mono (prod_mono (subset_univ _) subset_rfl)
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont0
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hcont1
  refine ⟨max 0 (max M0 M1), le_max_left _ _, hq_cd1, fun i hi a ha => ?_⟩
  set x₀ := toIocMod h2πN 0 a.1
  let k : ℤ := -toIocDiv h2πN 0 a.1
  have hk : a.1 = x₀ + (-k : ℤ) * (2 * π * N) := by
    have h1 : x₀ - a.1 = (k : ℝ) * (2 * π * N) := by simp [k, x₀, zsmul_eq_mul]
    push_cast; linarith
  have hx₀_mem : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
    have hm := toIocMod_mem_Ioc h2πN 0 a.1
    exact ⟨hm.1.le, by linarith [hm.2]⟩
  have hmemK : (x₀, a.2) ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := ⟨hx₀_mem, ha.2⟩
  have hshift_eq : ∀ p : ℝ × ℝ, q (p + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) = q p := fun p => by
    have hp : Function.Periodic (fun t => q (t, p.2)) (2 * π * N) := fun t => hq_per (t, p.2)
    change q (p.1 + ((-k : ℤ) : ℝ) * (2 * π * N), p.2 + 0) = q p
    rw [add_zero]; exact hp.int_mul (-k) p.1
  have hpt : (x₀, a.2) + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)) = a :=
    Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp)
  have hnat : i = 0 ∨ i = 1 := by omega
  rcases hnat with rfl | rfl
  · rw [norm_iteratedFDerivWithin_zero, ← hpt, hshift_eq]
    exact (hM0 (x₀, a.2) hmemK).trans ((le_max_left M0 M1).trans (le_max_right _ _))
  · rw [norm_iteratedFDerivWithin_one q (hU a ha)]
    have hdiff_a : HasFDerivWithinAt q (fderivWithin ℝ q (univ ×ˢ P.E) a) (univ ×ˢ P.E)
        ((x₀, a.2) + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) := by
      rw [hpt]; exact (hq_cd1.differentiableOn (by simp) a ha).hasFDerivWithinAt
    have hadd_deriv : HasFDerivWithinAt (fun p : ℝ × ℝ => p + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (univ ×ˢ P.E) (x₀, a.2) :=
      ((hasFDerivAt_id (x₀, a.2)).add_const _).hasFDerivWithinAt
    have hmaps : MapsTo (fun p : ℝ × ℝ => p + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ)))
        (univ ×ˢ P.E) (univ ×ˢ P.E) := fun p hp => ⟨trivial, by simpa using hp.2⟩
    have hcomp := hdiff_a.comp (x₀, a.2) hadd_deriv hmaps
    have hfun : (q ∘ fun p : ℝ × ℝ => p + (((-k : ℤ) : ℝ) * (2 * π * N), (0 : ℝ))) = q := funext hshift_eq
    rw [hfun] at hcomp
    have hfeq : fderivWithin ℝ q (univ ×ˢ P.E) (x₀, a.2) = fderivWithin ℝ q (univ ×ˢ P.E) a := by
      simpa using hcomp.fderivWithin (hU (x₀, a.2) ⟨trivial, ha.2⟩)
    rw [← hfeq, ← norm_iteratedFDerivWithin_one q (hU (x₀, a.2) ⟨trivial, ha.2⟩)]
    exact (hM1 (x₀, a.2) hmemK).trans ((le_max_right M0 M1).trans (le_max_right _ _))

/-- Pointwise integrability of the `Tcut` kernel at `lam = 1` for globally `C²` small `Ze`
(`‖D^i Ze‖ ≤ 1/4`) and bounded continuous `q` on `univ ×ˢ P.E`. -/
lemma Tcut_integrable_prod (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsStrip)
    {Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    {q : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hq_cont : ContinuousOn q (univ ×ˢ P.E))
    (hq_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q p| ≤ M) (a : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q p)
      (volume.prod (volume.restrict P.E)) := by
  have hE_meas : MeasurableSet P.E := by rw [profile_E_eq_symE]; exact measurableSet_symE hP.lo_pos
  have hZe_lip : ∀ p : ℝ × ℝ, |Ze a - Ze p| ≤ (1 / 4) * (|a.1 - p.1| + |a.2 - p.2|) := fun p => by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ze) (s := univ)
      (fun x _ => hZe_cd.differentiable (by simp) x)
      (fun x _ => by simpa [norm_iteratedFDeriv_one] using hZe_bd 1 (by omega) x)
      convex_univ (mem_univ p) (mem_univ a)
    rw [Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub] at hmv
    have hmax : max |a.1 - p.1| |a.2 - p.2| ≤ |a.1 - p.1| + |a.2 - p.2| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    linarith
  have hint_rpow : ∀ R : ℝ, 0 < R →
      Integrable ((Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ)))) volume := fun R hR => by
    rw [integrable_indicator_iff measurableSet_Icc]
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpos : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 h1).congr_fun
        (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
    have hneg : IntegrableOn (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
      have h1' : IntegrableOn (fun s : ℝ => |-s| ^ (-(1 / 2 : ℝ))) ((fun s => -s) ⁻¹' Icc 0 R) volume :=
        hpos.comp_neg
      have hpre : (fun s : ℝ => -s) ⁻¹' Icc (0 : ℝ) R = Icc (-R) 0 := by
        ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hpre] at h1'; simpa only [abs_neg] using h1'
    rw [(Icc_union_Icc_eq_Icc (by linarith) hR.le).symm]; exact hneg.union hpos
  set R := |a.2| + P.hi + 1
  have hR : 0 < R := by have := hP.lo_pos.trans hP.lo_lt_hi; positivity
  have h1u : Integrable (fun u : ℝ => (Icc (-d) d).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.1 - u)) volume :=
    (hint_rpow d hd).comp_sub_left a.1
  have h1v : Integrable (fun y' : ℝ => (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - y'))
      (volume.restrict P.E) := ((hint_rpow R hR).comp_sub_left a.2).integrableOn
  have hdom := (h1u.mul_prod h1v).const_mul (M / (2 * π * √(2 / 5)))
  have hmeas_G : Measurable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p)) :=
    (NearPot.Gcut_measurable ϱ d).comp
      (((continuous_const.sub continuous_fst).prodMk
        (((continuous_const.sub continuous_snd).add continuous_const).sub hZe_cd.continuous)).measurable)
  have hmeas_q : AEStronglyMeasurable q (volume.prod (volume.restrict P.E)) := by
    have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeq]; exact hq_cont.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
  refine hdom.mono' (hmeas_G.aestronglyMeasurable.mul hmeas_q) ?_
  have hae_u : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.1 ≠ a.1 :=
    Measure.quasiMeasurePreserving_fst.ae (by
      rw [ae_iff, show {x : ℝ | ¬x ≠ a.1} = {a.1} by ext x; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) a.1)
  have hae_v : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ≠ a.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (by
      rw [ae_iff, show {y : ℝ | ¬y ≠ a.2} = {a.2} by ext y; simp]; exact measure_singleton (μ := (volume : Measure ℝ)) a.2))
  have hae_E : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
  filter_upwards [hae_u, hae_v, hae_E] with p hpu hpv hpE
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
  have hq_p : |q p| ≤ M := hq_bd p ⟨mem_univ _, hpE⟩
  by_cases hdu : d ≤ |a.1 - p.1|
  · rw [NearPot.Gcut_eq_zero_of_abs_ge ϱ hd (Or.inl hdu), zero_mul]
    have hi1 : 0 ≤ (Icc (-d) d).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.1 - p.1) :=
      indicator_nonneg (fun _ _ => by positivity) _
    have hi2 : 0 ≤ (Icc (-R) R).indicator (fun s : ℝ => |s| ^ (-(1 / 2 : ℝ))) (a.2 - p.2) :=
      indicator_nonneg (fun _ _ => by positivity) _
    positivity
  · push Not at hdu
    have hmem_u : a.1 - p.1 ∈ Icc (-d) d := abs_le.1 hdu.le
    have hmem_v : a.2 - p.2 ∈ Icc (-R) R := abs_le.1 <| by
      have h1 : |a.2 - p.2| ≤ |a.2| + |p.2| := abs_sub _ _
      have h2 : |p.2| ≤ P.hi := hpE.2
      dsimp only [R]; linarith
    rw [indicator_of_mem hmem_u, indicator_of_mem hmem_v]
    set u := a.1 - p.1; set v := a.2 - p.2; set δ := Ze a - Ze p
    have hu0 : 0 < |u| := abs_pos.2 (sub_ne_zero.2 hpu.symm)
    have hv0 : 0 < |v| := abs_pos.2 (sub_ne_zero.2 hpv.symm)
    have hδ_le : |δ| ≤ (1 / 4) * (|u| + |v|) := hZe_lip p
    have hrad_lb : (1 / 5) * (u ^ 2 + v ^ 2) ≤ u ^ 2 + (v + δ) ^ 2 := by
      rcases le_total |v| (2 * |u|) with h1 | h1
      · nlinarith [sq_nonneg (v + δ), sq_abs u, sq_abs v]
      · have hδ_v : |δ| ≤ (3 / 8) * |v| := by linarith
        have hvd : (5 / 8) * |v| ≤ |v + δ| := by
          have := abs_sub_abs_le_abs_sub v (-δ); rw [sub_neg_eq_add, abs_neg] at this; linarith
        have hsq1 : ((5 / 8) * |v|) ^ 2 ≤ (v + δ) ^ 2 := by
          rw [← sq_abs (v + δ)]; exact pow_le_pow_left₀ (by positivity) hvd 2
        nlinarith [sq_abs u, sq_abs v]
    have hamgm : 2 * |u| * |v| ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    have hsq_lb : (2 / 5) * (|u| * |v|) ≤ u ^ 2 + (v + δ) ^ 2 := by linarith
    have hsqrt_lb : √(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) ≤ √(u ^ 2 + (v + δ) ^ 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hsq_lb
    have hnum : ϱ.toFun (u / d) * ϱ.toFun ((v + δ) / d) ≤ 1 := by
      have r1 := ϱ.range (u / d); have r2 := ϱ.range ((v + δ) / d); nlinarith
    have hG_le : Gcut ϱ d (u, v + δ) ≤ (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
      unfold Gcut
      have hden_pos : 0 < 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) := by positivity
      have hden_le : 2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ))) ≤ 2 * π * √(u ^ 2 + (v + δ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
      calc ϱ.toFun (u / d) * ϱ.toFun ((v + δ) / d) / (2 * π * √(u ^ 2 + (v + δ) ^ 2))
          ≤ 1 / (2 * π * √(u ^ 2 + (v + δ) ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / (2 * π * (√(2 / 5) * (|u| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)))) :=
            one_div_le_one_div_of_le hden_pos hden_le
        _ = (2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
            rw [rpow_neg hu0.le, rpow_neg hv0.le]; field_simp
    have harg_eq : a.2 - p.2 + Ze a - Ze p = v + δ := by dsimp only [v, δ]; ring
    rw [harg_eq]
    calc Gcut ϱ d (u, v + δ) * |q p|
        ≤ ((2 * π * √(2 / 5))⁻¹ * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)))) * M :=
          mul_le_mul hG_le hq_p (abs_nonneg _) (by positivity)
      _ = M / (2 * π * √(2 / 5)) * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by ring

lemma Tcut_linear_q (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsStrip)
    {Ze : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    {q₁ q₂ : ℝ × ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hq₁_cont : ContinuousOn q₁ (univ ×ˢ P.E)) (hq₂_cont : ContinuousOn q₂ (univ ×ˢ P.E))
    (hq₁_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q₁ p| ≤ M₁)
    (hq₂_bd : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q₂ p| ≤ M₂)
    (t : ℝ) (a : ℝ × ℝ) :
    (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * (q₁ (u, y') + t * q₂ (u, y'))) =
      (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * q₁ (u, y')) +
      t * (∫ u, ∫ y' in P.E, Gcut ϱ d (a.1 - u, a.2 - y' + Ze a - Ze (u, y')) * q₂ (u, y')) := by
  have h1 := Tcut_integrable_prod ϱ hd hP hZe_cd hZe_bd hM₁ hq₁_cont hq₁_bd a
  have h2 := Tcut_integrable_prod ϱ hd hP hZe_cd hZe_bd hM₂ hq₂_cont hq₂_bd a
  have h12 : Integrable (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * (q₁ p + t * q₂ p))
      (volume.prod (volume.restrict P.E)) :=
    (h1.add (h2.const_mul t)).congr (Eventually.of_forall fun p => by dsimp only [Pi.add_apply]; ring)
  rw [← integral_prod _ h12, ← integral_prod _ h1, ← integral_prod _ h2]
  have hfun : (fun p : ℝ × ℝ => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * (q₁ p + t * q₂ p)) =
      fun p => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q₁ p +
        t * (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Ze a - Ze p) * q₂ p) := funext fun _ => by ring
  rw [hfun, integral_add h1 (h2.const_mul t), integral_const_mul]

/-- Uniform convergence of `d' ↦ dxT ϱ (some d') 1 P Ze qe a` as `d' → ∞` on `univ ×ˢ P.E`
for globally `C²` small `Ze` (`‖D^i Ze‖ ≤ 1/4`) and globally `C¹` bounded `qe`. -/
theorem dxT_one_tendstoUniformlyOn (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Ze qe : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hqe_cd : ContDiff ℝ (1 : ℕ) qe) {Mq : ℝ} (hMq_nn : 0 ≤ Mq)
    (hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq) :
    let D : ℝ → ℝ × ℝ → ℝ := fun d' a => deriv (fun x =>
      ∫ x', ∫ y' in P.E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1
    (∀ a : ℝ × ℝ, a.2 ∈ P.E → ∃ L : ℝ, Tendsto (fun d' => D d' a) atTop (𝓝 L)) ∧
    TendstoUniformlyOn D (fun a => limUnder atTop (fun d' => D d' a)) atTop (univ ×ˢ P.E) := by
  intro D
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : 0 < P.hi := hlo.trans hlt
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_ker, hC_ker_pos, hKer⟩ := TailDxT.tailKernel_contDiff_and_bound ϱ hhi 0
  obtain ⟨hγ_cd, hγ_eq, hγ_bd, _⟩ := TailDxT.clampY_props hhi
  set d₀ : ℝ := max (4 * (P.hi + 1)) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (le_max_right _ _)
  have hqe_abs : ∀ p : ℝ × ℝ, |qe p| ≤ Mq := fun p => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_bd 0 (Nat.zero_le 1) p
  have hcauchy : ∀ (a : ℝ × ℝ), a.2 ∈ P.E → ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ →
      |D d₁ a - D d₂ a| ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
    intro a haE d₁ d₂ hd₁ hd12
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd12
    have hd₁_hi : 4 * (P.hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
    have hd₂_hi : 4 * (P.hi + 1) ≤ d₂ := hd₁_hi.trans hd12
    let Kker : ℝ × ℝ → ℝ × ℝ → ℝ := fun x q' =>
      (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
        TailDxT.invRad (x.1 - q'.1, TailDxT.clampY P.hi hhi x.2 - q'.2 + Ze (x.1, TailDxT.clampY P.hi hhi x.2) - Ze q')
    let G : ℝ × ℝ → ℝ := fun x => ∫ q' in (univ : Set ℝ) ×ˢ P.E, Kker x q' * qe q'
    have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := by
      rw [hE_eq]; exact union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) P.E volume :=
      integrableOn_const (hs := ((measure_mono hE_sub).trans_lt measure_Icc_lt_top).ne)
    let B₀ : ℝ × ℝ → ℝ := fun q' => if |a.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0
    let B₁ : ℝ × ℝ → ℝ := fun q' => C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) * Mq
    have hB₀_int : IntegrableOn B₀ ((univ : Set ℝ) ×ˢ P.E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have h1d : Integrable (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) volume := by
        have heq : (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 * Mq else 0) =
            (Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2))).indicator (fun _ => (2 * π)⁻¹ * 2 * Mq) := by
          ext u; by_cases h : |a.1 - u| ≤ d₂ + 2
          · have hm : u ∈ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := by have := abs_le.1 h; exact ⟨by linarith, by linarith⟩
            simp only [h, ↓reduceIte, indicator_of_mem hm]
          · have hm : u ∉ Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2)) := fun hm =>
              h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩)
            simp only [h, ↓reduceIte, indicator_of_notMem hm]
        rw [heq, integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      exact (h1d.mul_prod hconstE).congr (Eventually.of_forall fun _ => by dsimp only [B₀]; split_ifs <;> ring)
    have htail := FlatCut.tail_inv_sq_integrable_and_eq (show 0 < d₁ / 3 by positivity)
    have hB₁_int : IntegrableOn B₁ ((univ : Set ℝ) ×ˢ P.E) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact (((htail.1.comp_sub_left a.1).const_mul (C_ker * Mq)).mul_prod hconstE).congr
        (Eventually.of_forall fun _ => by dsimp only [B₁]; split_ifs <;> ring)
    have hF_cd : ∀ q' : ℝ × ℝ, ContDiffOn ℝ (1 : ℕ) (fun x => Kker x q' * qe q') (Metric.ball a 1) := fun q' => by
      refine (ContDiff.contDiffOn ?_).mul contDiffOn_const
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hlt_h : |x.1 - q'.1| < d₁ / 2
      · have hopen : IsOpen {p : ℝ × ℝ | |p.1 - q'.1| < d₁ / 2} :=
          isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
        have hloc : (fun p => Kker p q') =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hlt_h] with p hp
          have h1 : |(p.1 - q'.1) / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
          have h2 : |(p.1 - q'.1) / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
          dsimp only [Kker]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, mul_zero, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hloc
      · push Not at hlt_h
        have hne : x.1 - q'.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt_h; linarith
        have hw : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × ℝ =>
            (2 * π)⁻¹ * (ϱ.toFun ((p.1 - q'.1) / d₁) - ϱ.toFun ((p.1 - q'.1) / d₂))) x :=
          (contDiff_const.mul ((ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₁)).sub
            (ϱ.smooth.comp ((contDiff_fst.sub contDiff_const).div_const d₂)))).of_le
              (WithTop.coe_le_coe.2 le_top) |>.contDiffAt
        have hg : ContDiffAt ℝ (1 : ℕ) (fun p : ℝ × ℝ =>
            (p.1 - q'.1, TailDxT.clampY P.hi hhi p.2 - q'.2 + Ze (p.1, TailDxT.clampY P.hi hhi p.2) - Ze q')) x :=
          (((contDiff_fst.sub contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)).prodMk
            ((((hγ_cd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const).add
              ((hZe_cd.of_le (by norm_cast)).comp ((contDiff_fst.prodMk (hγ_cd.comp contDiff_snd)).of_le
                (WithTop.coe_le_coe.2 le_top))) |>.sub contDiff_const)).contDiffAt
        have hinv : ContDiffAt ℝ (1 : ℕ) TailDxT.invRad
            (x.1 - q'.1, TailDxT.clampY P.hi hhi x.2 - q'.2 + Ze (x.1, TailDxT.clampY P.hi hhi x.2) - Ze q') :=
          (TailDxT.contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
            ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
        exact hw.mul (ContDiffAt.comp (g := TailDxT.invRad) x hinv hg)
    have hF_meas : ∀ j ≤ 1, ∀ x ∈ Metric.ball a 1,
        AEStronglyMeasurable (fun q' : ℝ × ℝ => iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x)
          (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) := fun j hj x _ => by
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => Kker z.1 z.2
      have hH_cd : ContDiff ℝ (1 : ℕ) H := by
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hlt_h : |z.1.1 - z.2.1| < d₁ / 2
        · have hopen : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.1 - p.2.1| < d₁ / 2} :=
            isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub
              (continuous_fst.comp continuous_snd))) continuous_const
          have hloc : H =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hlt_h] with p hp
            have h1 : |(p.1.1 - p.2.1) / d₁| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith
            have h2 : |(p.1.1 - p.2.1) / d₂| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith
            dsimp only [H, Kker]; rw [ϱ.one _ h1, ϱ.one _ h2, sub_self, mul_zero, zero_mul]
          exact contDiffAt_const.congr_of_eventuallyEq hloc
        · push Not at hlt_h
          have hne : z.1.1 - z.2.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt_h; linarith
          have hdiff : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
            (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
          have hw : ContDiffAt ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (2 * π)⁻¹ * (ϱ.toFun ((p.1.1 - p.2.1) / d₁) - ϱ.toFun ((p.1.1 - p.2.1) / d₂))) z :=
            (contDiff_const.mul ((ϱ.smooth.comp (hdiff.div_const d₁)).sub
              (ϱ.smooth.comp (hdiff.div_const d₂)))).of_le (WithTop.coe_le_coe.2 le_top) |>.contDiffAt
          have hg : ContDiffAt ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (p.1.1 - p.2.1, TailDxT.clampY P.hi hhi p.1.2 - p.2.2 +
                Ze (p.1.1, TailDxT.clampY P.hi hhi p.1.2) - Ze p.2)) z :=
            ((hdiff.of_le (WithTop.coe_le_coe.2 le_top)).prodMk
              ((((hγ_cd.comp (contDiff_snd.comp contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).sub
                ((contDiff_snd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))).add
                ((hZe_cd.of_le (by norm_cast)).comp
                  (((contDiff_fst.comp contDiff_fst).prodMk (hγ_cd.comp (contDiff_snd.comp contDiff_fst))).of_le
                    (WithTop.coe_le_coe.2 le_top))) |>.sub
                ((hZe_cd.of_le (by norm_cast)).comp (contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top))))).contDiffAt
          have hinv : ContDiffAt ℝ (1 : ℕ) TailDxT.invRad
              (z.1.1 - z.2.1, TailDxT.clampY P.hi hhi z.1.2 - z.2.2 +
                Ze (z.1.1, TailDxT.clampY P.hi hhi z.1.2) - Ze z.2) :=
            (TailDxT.contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
              ((isOpen_ne.preimage continuous_fst).mem_nhds hne)
          exact hw.mul (ContDiffAt.comp (g := TailDxT.invRad) z hinv hg)
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hslice : ∀ q' : ℝ × ℝ, iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x =
          qe q' • ((iteratedFDeriv ℝ j H (x, q')).compContinuousLinearMap (fun _ => inlL)) := fun q' => by
        have hK_cd : ContDiff ℝ (1 : ℕ) (fun p : ℝ × ℝ => H (p, q')) :=
          hH_cd.comp (contDiff_id.prodMk contDiff_const)
        have hsm : (fun p : ℝ × ℝ => Kker p q' * qe q') = fun p => qe q' • H (p, q') :=
          funext fun p => by simp [H, smul_eq_mul, mul_comm]
        rw [hsm, iteratedFDeriv_const_smul_apply' ((hK_cd.of_le (by exact_mod_cast hj)).contDiffAt)]
        congr 1
        have heq : (fun p : ℝ × ℝ => H (p, q')) = (fun z => H (z + ((0 : ℝ × ℝ), q'))) ∘ ⇑inlL := by
          ext p; simp [inlL]
        rw [heq]
        have hcomp := inlL.iteratedFDeriv_comp_right
          (f := fun z => H (z + ((0 : ℝ × ℝ), q')))
          ((hH_cd.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ × ℝ), q'))))).of_le (by exact_mod_cast hj))
          (x := x) (i := j) le_rfl
        rw [hcomp, iteratedFDeriv_comp_add_right]
        have hpt : inlL x + ((0 : ℝ × ℝ), q') = (x, q') := by ext <;> simp [inlL]
        rw [hpt]
      have hH_cont : Continuous (fun q' : ℝ × ℝ =>
          (iteratedFDeriv ℝ j H (x, q')).compContinuousLinearMap (fun _ => inlL)) :=
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inlL)).continuous.comp
          ((hH_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).comp (continuous_const.prodMk continuous_id))
      simp_rw [hslice]
      exact (hqe_cd.continuous.smul hH_cont).aestronglyMeasurable
    have hF_bd0 : ∀ᵐ q' ∂(volume.restrict ((univ : Set ℝ) ×ˢ P.E)), ∀ x ∈ Metric.ball a 1,
        ‖Kker x q' * qe q'‖ ≤ B₀ q' := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' x hx
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).2.1 a x hx
      exact (mul_le_mul h1 (hqe_abs q') (abs_nonneg _) (by split_ifs <;> positivity)).trans_eq
        (by dsimp only [B₀]; split_ifs <;> ring)
    have hF_bd1 : ∀ j, 1 ≤ j → j ≤ 1 → ∀ᵐ q' ∂(volume.restrict ((univ : Set ℝ) ×ˢ P.E)), ∀ x ∈ Metric.ball a 1,
        ‖iteratedFDeriv ℝ j (fun p => Kker p q' * qe q') x‖ ≤ B₁ q' := fun j hj1 hj2 => by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q' hq' x hx
      have hK_cd := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).1
      have hsm : (fun p : ℝ × ℝ => Kker p q' * qe q') = fun p => qe q' • Kker p q' :=
        funext fun p => by simp [smul_eq_mul, mul_comm]
      rw [hsm, iteratedFDeriv_const_smul_apply' ((hK_cd.of_le (by exact_mod_cast hj2)).contDiffAt), norm_smul, Real.norm_eq_abs]
      have h1 := (hKer hd₁ hd12 hZe_cd hZe_bd q' hq'.2.2).2.2 a x hx j hj1 hj2
      calc |qe q'| * ‖iteratedFDeriv ℝ j (fun p => Kker p q') x‖
          ≤ Mq * (C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹)) :=
            mul_le_mul (hqe_abs q') h1 (norm_nonneg _) hMq_nn
        _ = B₁ q' := by dsimp only [B₁]; ring
    obtain ⟨hG_cd, _, hG_bd1⟩ := TailDxT.contDiffOn_ball_integral_of_dominated hB₀_int hB₁_int zero_lt_one 1
      (fun x q' => Kker x q' * qe q') hF_cd hF_meas hF_bd0 hF_bd1
    have hG_eq : ∀ x : ℝ, |x - a.1| < 1 →
        G (x, a.2) =
          (∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) -
          (∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) := by
      intro x hx
      have hcl : TailDxT.clampY P.hi hhi a.2 = a.2 := hγ_eq a.2 (by linarith [haE.2])
      have h1 := Tcut_integrable_prod ϱ hd₁_pos hP hZe_cd hZe_bd hMq_nn hqe_cd.continuous.continuousOn
        (fun p _ => hqe_abs p) (x, a.2)
      have h2 := Tcut_integrable_prod ϱ hd₂_pos hP hZe_cd hZe_bd hMq_nn hqe_cd.continuous.continuousOn
        (fun p _ => hqe_abs p) (x, a.2)
      rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
      have hmeq : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      dsimp only [G]; rw [← hmeq]
      refine integral_congr_ae ?_
      have hae_E : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict P.E)), p.2 ∈ P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
      filter_upwards [hae_E] with q' hq'E
      have hvy_le : ∀ d' : ℝ, 4 * (P.hi + 1) ≤ d' →
          |(a.2 - q'.2 + Ze (x, a.2) - Ze q') / d'| ≤ 1 / 2 := fun d' hd' => by
        have hd'_pos : 0 < d' := by linarith
        have hZ1 : |Ze (x, a.2)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (by omega) (x, a.2)
        have hZ2 : |Ze q'| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (by omega) q'
        have ha2 : |a.2| ≤ P.hi := haE.2
        have hq2 : |q'.2| ≤ P.hi := hq'E.2
        have htri : |a.2 - q'.2 + Ze (x, a.2) - Ze q'| ≤ 2 * P.hi + 1 / 2 := by
          calc |a.2 - q'.2 + Ze (x, a.2) - Ze q'|
              = |(a.2 - q'.2) + (Ze (x, a.2) - Ze q')| := by ring_nf
            _ ≤ |a.2 - q'.2| + |Ze (x, a.2) - Ze q'| := abs_add_le _ _
            _ ≤ (|a.2| + |q'.2|) + (|Ze (x, a.2)| + |Ze q'|) := add_le_add (abs_sub _ _) (abs_sub _ _)
            _ ≤ 2 * P.hi + 1 / 2 := by linarith
        rw [abs_div, abs_of_pos hd'_pos, div_le_iff₀ hd'_pos]; linarith
      dsimp only [Kker, Gcut]
      rw [hcl, ϱ.one _ (hvy_le d₁ hd₁_hi), ϱ.one _ (hvy_le d₂ hd₂_hi), mul_one, mul_one,
        TailDxT.invRad_eq_inv_sqrt]
      ring
    have hD1_diff : DifferentiableAt ℝ (fun x =>
        ∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 := by
      have hd := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd₁_hi hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd haE.2
      simpa only [← hE_eq] using hd
    have hD2_diff : DifferentiableAt ℝ (fun x =>
        ∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1 := by
      have hd := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd₂_hi hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd haE.2
      simpa only [← hE_eq] using hd
    have hG_ev : (fun x => G (x, a.2)) =ᶠ[𝓝 a.1] fun x =>
        (∫ x', ∫ y' in P.E, Gcut ϱ d₁ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) -
        (∫ x', ∫ y' in P.E, Gcut ϱ d₂ (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) := by
      filter_upwards [Metric.ball_mem_nhds a.1 zero_lt_one] with x hx
      exact hG_eq x (by simpa [Real.dist_eq] using hx)
    have hderiv_sub : deriv (fun x => G (x, a.2)) a.1 = D d₁ a - D d₂ a := by
      rw [hG_ev.deriv_eq]; exact deriv_sub hD1_diff hD2_diff
    have hG_diff_a : DifferentiableAt ℝ G a :=
      (hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).differentiableAt (by simp)
    have hG_dx : deriv (fun x => G (x, a.2)) a.1 = fderiv ℝ G a (1, 0) := by
      have hcomp := hG_diff_a.hasFDerivAt.comp_hasDerivAt a.1 ((hasDerivAt_id a.1).prodMk (hasDerivAt_const a.1 a.2))
      exact hcomp.deriv
    have hB1_eval : (∫ q' in (univ : Set ℝ) ×ˢ P.E, B₁ q') ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hB1_eq : (∫ q', B₁ q' ∂((volume : Measure ℝ).prod (volume.restrict P.E))) =
          (C_ker * Mq) * (∫ u : ℝ, if |a.1 - u| ≤ d₁ / 3 then 0 else (|a.1 - u| ^ 2)⁻¹) * (volume P.E).toReal := by
        have heq : B₁ = fun q' : ℝ × ℝ =>
            ((C_ker * Mq) * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹)) * (1 : ℝ) :=
          funext fun _ => by dsimp only [B₁]; split_ifs <;> ring
        rw [heq, MeasureTheory.integral_prod_mul (f := fun u : ℝ =>
          (C_ker * Mq) * (if |a.1 - u| ≤ d₁ / 3 then 0 else (|a.1 - u| ^ 2)⁻¹)) (g := fun _ : ℝ => (1 : ℝ)),
          integral_const_mul]
        simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply_univ]
      rw [hB1_eq]
      have h1d_eq : (∫ u : ℝ, if |a.1 - u| ≤ d₁ / 3 then 0 else (|a.1 - u| ^ 2)⁻¹) = 6 / d₁ := by
        have hch := MeasureTheory.integral_sub_left_eq_self
          (fun u : ℝ => if |u| ≤ d₁ / 3 then 0 else (|u| ^ 2)⁻¹) (volume : Measure ℝ) a.1
        rw [hch, htail.2]; field_simp [hd₁_pos.ne']; ring
      have hvol_E : (volume P.E).toReal ≤ 2 * P.hi := by
        have hle : volume P.E ≤ volume (Icc (-P.hi) P.hi) := measure_mono hE_sub
        have h1 := ENNReal.toReal_mono measure_Icc_lt_top.ne hle
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
        linarith
      rw [h1d_eq]
      have hnn : 0 ≤ C_ker * Mq * (6 / d₁) := by positivity
      calc C_ker * Mq * (6 / d₁) * (volume P.E).toReal
          ≤ C_ker * Mq * (6 / d₁) * (2 * P.hi) := mul_le_mul_of_nonneg_left hvol_E hnn
        _ = C_ker * Mq * (12 * P.hi) / d₁ := by ring
    have hnorm_G : |D d₁ a - D d₂ a| ≤ ‖iteratedFDeriv ℝ 1 G a‖ := by
      rw [← hderiv_sub, hG_dx, norm_iteratedFDeriv_one]
      calc |fderiv ℝ G a (1, 0)| = ‖fderiv ℝ G a (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ G a‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ G a‖ := by simp [Prod.norm_def]
    exact hnorm_G.trans ((hG_bd1 1 le_rfl le_rfl a (Metric.mem_ball_self zero_lt_one)).trans hB1_eval)
  -- Pointwise Cauchy implies pointwise convergence in `ℝ`, AND uniform Cauchy implies `TendstoUniformlyOn`!
  have hpt_conv : ∀ a : ℝ × ℝ, a.2 ∈ P.E → ∃ L : ℝ, Tendsto (fun d' => D d' a) atTop (𝓝 L) := fun a haE => by
    have hCauchySeq : Cauchy (Filter.map (fun d' => D d' a) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      set R := max d₀ (2 * (C_ker * Mq * (12 * P.hi) + 1) / ε)
      refine ⟨(fun d' => D d' a) '' Ici R, Filter.image_mem_map (mem_atTop R), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      have hd₁_ge : d₀ ≤ d₁ := (le_max_left _ _).trans hd₁
      have hd₂_ge : d₀ ≤ d₂ := (le_max_left _ _).trans hd₂
      have hbd_R : C_ker * Mq * (12 * P.hi) / R < ε := by
        have hR_pos : 0 < R := lt_of_lt_of_le hd₀_pos (le_max_left _ _)
        have hR_ge : 2 * (C_ker * Mq * (12 * P.hi) + 1) / ε ≤ R := le_max_right _ _
        rw [div_lt_iff₀ hR_pos]
        have hmul := (div_le_iff₀ hε).1 hR_ge
        have hnn : 0 ≤ C_ker * Mq * (12 * P.hi) := by positivity
        linarith
      rw [Real.dist_eq]
      rcases le_total d₁ d₂ with hle | hle
      · refine (hcauchy a haE d₁ d₂ hd₁_ge hle).trans_lt ?_
        exact (div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le hd₀_pos (le_max_left _ _)) hd₁).trans_lt hbd_R
      · rw [abs_sub_comm]
        refine (hcauchy a haE d₂ d₁ hd₂_ge hle).trans_lt ?_
        exact (div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le hd₀_pos (le_max_left _ _)) hd₂).trans_lt hbd_R
    exact CompleteSpace.complete hCauchySeq
  refine ⟨hpt_conv, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set R := max d₀ (2 * (C_ker * Mq * (12 * P.hi) + 1) / ε)
  filter_upwards [eventually_ge_atTop R] with d₁ hd₁ a ha
  have hd₁_ge : d₀ ≤ d₁ := (le_max_left _ _).trans hd₁
  obtain ⟨L, hL⟩ := hpt_conv a ha.2
  rw [hL.limUnder_eq, Real.dist_eq, abs_sub_comm]
  have hle_lim : |D d₁ a - L| ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
    have htend : Tendsto (fun d₂ => |D d₁ a - D d₂ a|) atTop (𝓝 |D d₁ a - L|) :=
      (tendsto_const_nhds.sub hL).abs
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop d₁] with d₂ hd12
    exact hcauchy a ha.2 d₁ d₂ hd₁_ge hd12
  have hbd_R : C_ker * Mq * (12 * P.hi) / R < ε := by
    have hR_pos : 0 < R := lt_of_lt_of_le hd₀_pos (le_max_left _ _)
    have hR_ge : 2 * (C_ker * Mq * (12 * P.hi) + 1) / ε ≤ R := le_max_right _ _
    rw [div_lt_iff₀ hR_pos]
    have hmul := (div_le_iff₀ hε).1 hR_ge
    have hnn : 0 ≤ C_ker * Mq * (12 * P.hi) := by positivity
    linarith
  exact hle_lim.trans_lt ((div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le hd₀_pos (le_max_left _ _)) hd₁).trans_lt hbd_R)

/-- Convergence of `d' ↦ dxT ϱ (some d') 1 P Ze qe a` as `d' → ∞` for globally `C²` small `Ze`
(`‖D^i Ze‖ ≤ 1/4`) and globally `C¹` bounded `qe`. -/
theorem dxT_one_tendsto_atTop (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Ze qe : ℝ × ℝ → ℝ} (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4)
    (hqe_cd : ContDiff ℝ (1 : ℕ) qe) {Mq : ℝ} (hMq_nn : 0 ≤ Mq)
    (hqe_bd : ∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq)
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    let D : ℝ → ℝ := fun d' => deriv (fun x =>
      ∫ x', ∫ y' in P.E, Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')) a.1
    ∃ L : ℝ, Tendsto D atTop (𝓝 L) :=
  (dxT_one_tendstoUniformlyOn ϱ hP hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd).1 a haE

/-- Threshold `ε_ext > 0` for a strip profile `P` so `CmLe P 2 Z ε_ext` ensures `‖D^i (stripExtOp Z)‖ ≤ 1/4`. -/
def stripExtSmallEps {P : Profile} (hP : P.IsStrip) : ℝ :=
  (4 * (StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2).choose)⁻¹

lemma stripExtSmallEps_pos {P : Profile} (hP : P.IsStrip) : 0 < stripExtSmallEps hP := by
  unfold stripExtSmallEps
  have hpos := (StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2).choose_spec.1
  positivity

/-- Full `dxT` properties for `Z` small in `C^2` (`CmLe P 2 Zt (stripExtSmallEps hP)` where
`Zt(X, y) = Z(lam * X, y)`), `lam > 0`, and any `PerX N`, `ContDiffOn ℝ 1` functions `q, q₁, q₂`:
1. `Tcut ϱ d lam P Z q` is `DifferentiableAt ℝ` in `x` for all `d ≥ 4 * (P.hi + 1)`;
2. `d' ↦ dxT ϱ (some d') lam P Z q a` converges as `d' → ∞`;
3. `lam * dxT ϱ k lam P Z q a = dxT ϱ k 1 P Zt qt (a.1 / lam, a.2)` for BOTH `some d` AND `none`;
4. `dxT ϱ k lam P Z (q₁ + t * q₂) a = dxT ϱ k lam P Z q₁ a + t * dxT ϱ k lam P Z q₂ a` for BOTH
   `some d` (`d ≥ 4 * (P.hi + 1)`) AND `none`! -/
theorem dxT_props_of_c1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {N lam : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) {Z : ℝ × ℝ → ℝ}
    (hZt_Cm : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP)) :
    (∀ {q : ℝ × ℝ → ℝ}, PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      ∀ {a : ℝ × ℝ}, a.2 ∈ P.E →
        (∀ d ≥ 4 * (P.hi + 1), DifferentiableAt ℝ (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) ∧
        (∃ L : ℝ, Tendsto (fun d' => dxT ϱ (some d') lam P Z q a) atTop (𝓝 L)) ∧
        (∀ k : Option ℝ, lam * dxT ϱ k lam P Z q a =
          dxT ϱ k 1 P (fun p => Z (lam * p.1, p.2)) (fun p => q (lam * p.1, p.2)) (a.1 / lam, a.2))) ∧
    (∀ {q₁ q₂ : ℝ × ℝ → ℝ}, PerX N q₁ → ContDiffOn ℝ (1 : ℕ) q₁ (univ ×ˢ P.E) →
      PerX N q₂ → ContDiffOn ℝ (1 : ℕ) q₂ (univ ×ˢ P.E) →
      ∀ (k : Option ℝ), KindOK (4 * (P.hi + 1)) k → ∀ (t : ℝ) {a : ℝ × ℝ}, a.2 ∈ P.E →
        dxT ϱ k lam P Z (fun p => q₁ p + t * q₂ p) a =
          dxT ϱ k lam P Z q₁ a + t * dxT ϱ k lam P Z q₂ a) := by
  have hlo := hP.lo_pos
  have hlt := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hlo hlt 2 Zt
  have hExt2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose_spec
  set C2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose
  have hC2_pos : 0 < C2 := hExt2.1
  have hZe_res := hExt2.2 Zt (stripExtSmallEps hP) (stripExtSmallEps_pos hP).le
    (by rw [← hE_eq]; exact hZt_Cm.1) (by rw [← hE_eq]; exact hZt_Cm.2)
  have hZe_cd : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p =>
    (hZe_res.2 i hi p).trans (by
      have hmul : C2 * stripExtSmallEps hP = 1 / 4 := by
        dsimp only [stripExtSmallEps, C2]
        have hne : (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose ≠ 0 := hC2_pos.ne'
        field_simp [hne]
      exact hmul.le)
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Zt p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hlo hlt 2 Zt (by rwa [← hE_eq])
  have hmk_qe : ∀ {q : ℝ × ℝ → ℝ}, PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      ∃ (qe : ℝ × ℝ → ℝ) (Mq : ℝ), 0 ≤ Mq ∧ ContDiff ℝ (1 : ℕ) qe ∧
        (∀ i ≤ 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i qe p‖ ≤ Mq) ∧
        (∀ p : ℝ × ℝ, p.2 ∈ P.E → qe p = q (lam * p.1, p.2)) := by
    intro q hq_per hq_cd1
    let qt : ℝ × ℝ → ℝ := fun p => q (lam * p.1, p.2)
    have hqt_per : PerX (N / lam) qt := fun p => by
      dsimp only [qt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
      exact hq_per (lam * p.1, p.2)
    have hqt_cd1 : ContDiffOn ℝ (1 : ℕ) qt (univ ×ˢ P.E) :=
      hq_cd1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩
    obtain ⟨M1, hM1_nn, hqt_Cm⟩ := c1_bdd_of_perX_contDiffOn hP (div_pos hN hlam) hqt_per hqt_cd1
    obtain ⟨C1, hC1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hlo hlt 1
    let qe := StripExt.stripExtOp P.lo P.hi hlo hlt 1 qt
    have hqe_res := hExt1 qt M1 hM1_nn (by rw [← hE_eq]; exact hqt_Cm.1) (by rw [← hE_eq]; exact hqt_Cm.2)
    exact ⟨qe, C1 * M1, by positivity, hqe_res.1, hqe_res.2, fun p hp =>
      StripExt.stripExtOp_eq_of_mem hlo hlt 1 qt (by rwa [← hE_eq])⟩
  have hT_eq_ext : ∀ {q qe : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, p.2 ∈ P.E → qe p = q (lam * p.1, p.2)) →
      ∀ (d : ℝ) {a : ℝ × ℝ}, a.2 ∈ P.E →
        (fun x => Tcut ϱ d 1 P Zt (fun p => q (lam * p.1, p.2)) (x, a.2)) =
        fun x => ∫ x', ∫ y' in P.E, Gcut ϱ d (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y') := by
    intro q qe hqe_eq d a haE
    ext x; unfold Tcut; simp only [div_one]
    congr 1; ext x'
    refine setIntegral_congr_fun (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc) fun y' hy' => ?_
    rw [hZe_eq (x, a.2) haE, hZe_eq (x', y') hy', hqe_eq (x', y') hy']
  have hpart1 : ∀ {q : ℝ × ℝ → ℝ}, PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
      ∀ {a : ℝ × ℝ}, a.2 ∈ P.E →
        (∀ d ≥ 4 * (P.hi + 1), DifferentiableAt ℝ (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) ∧
        (∃ L : ℝ, Tendsto (fun d' => dxT ϱ (some d') lam P Z q a) atTop (𝓝 L)) ∧
        (∀ k : Option ℝ, lam * dxT ϱ k lam P Z q a =
          dxT ϱ k 1 P Zt (fun p => q (lam * p.1, p.2)) (a.1 / lam, a.2)) := by
    intro q hq_per hq_cd1 a haE
    obtain ⟨qe, Mq, hMq_nn, hqe_cd, hqe_bd, hqe_eq⟩ := hmk_qe hq_per hq_cd1
    have hdiff_one : ∀ d ≥ 4 * (P.hi + 1),
        DifferentiableAt ℝ (fun X => Tcut ϱ d 1 P Zt (fun p => q (lam * p.1, p.2)) (X, a.2)) (a.1 / lam) := fun d hd => by
      rw [hT_eq_ext hqe_eq d haE]
      have h := TailDxT.Tcut_differentiableAt_x ϱ hlo hlt hd hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd (a := (a.1 / lam, a.2)) haE.2
      simpa only [← hE_eq] using h
    have hdiff_lam : ∀ d ≥ 4 * (P.hi + 1),
        DifferentiableAt ℝ (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 := fun d hd => by
      have hfun : (fun x => Tcut ϱ d lam P Z q (x, a.2)) =
          (fun X => Tcut ϱ d 1 P Zt (fun p => q (lam * p.1, p.2)) (X, a.2)) ∘ (fun x => x / lam) :=
        funext fun x => Tcut_scaleX ϱ d hlam P Z q (x, a.2)
      rw [hfun]
      exact (hdiff_one d hd).comp a.1 (differentiableAt_id.div_const lam)
    have hdx_some_scale : ∀ d : ℝ,
        lam * dxT ϱ (some d) lam P Z q a =
          dxT ϱ (some d) 1 P Zt (fun p => q (lam * p.1, p.2)) (a.1 / lam, a.2) := fun d => by
      dsimp only [dxT]
      have hfun : (fun x => Tcut ϱ d lam P Z q (x, a.2)) =
          fun x => Tcut ϱ d 1 P Zt (fun p => q (lam * p.1, p.2)) (lam⁻¹ * x, a.2) :=
        funext fun x => by rw [Tcut_scaleX ϱ d hlam P Z q (x, a.2), div_eq_inv_mul]
      rw [hfun]
      have hcm := deriv_comp_mul_left lam⁻¹
        (f := fun X => Tcut ϱ d 1 P Zt (fun p => q (lam * p.1, p.2)) (X, a.2)) (x := a.1)
      rw [hcm, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← div_eq_inv_mul]
    obtain ⟨L1, hL1⟩ := dxT_one_tendsto_atTop ϱ hP hZe_cd hZe_bd hqe_cd hMq_nn hqe_bd (a := (a.1 / lam, a.2)) haE
    have hL1_dx : Tendsto (fun d' => dxT ϱ (some d') 1 P Zt (fun p => q (lam * p.1, p.2)) (a.1 / lam, a.2)) atTop (𝓝 L1) :=
      hL1.congr fun d' => by dsimp only [dxT]; rw [hT_eq_ext hqe_eq d' haE]
    have hL_lam : Tendsto (fun d' => dxT ϱ (some d') lam P Z q a) atTop (𝓝 (lam⁻¹ * L1)) := by
      refine (hL1_dx.const_mul lam⁻¹).congr fun d' => ?_
      rw [← hdx_some_scale d', ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    refine ⟨hdiff_lam, ⟨lam⁻¹ * L1, hL_lam⟩, fun k => ?_⟩
    cases k with
    | some d => exact hdx_some_scale d
    | none =>
      dsimp only [dxT] at hL_lam hL1_dx ⊢
      rw [hL_lam.limUnder_eq, hL1_dx.limUnder_eq, mul_inv_cancel_left₀ hlam.ne']
  refine ⟨hpart1, fun {q₁ q₂} hq₁_per hq₁_cd hq₂_per hq₂_cd k hk t a haE => ?_⟩
  have hlin_some : ∀ d ≥ 4 * (P.hi + 1),
      dxT ϱ (some d) lam P Z (fun p => q₁ p + t * q₂ p) a =
        dxT ϱ (some d) lam P Z q₁ a + t * dxT ϱ (some d) lam P Z q₂ a := fun d hd => by
    have hd_pos : 0 < d := by have := hP.lo_pos.trans hP.lo_lt_hi; linarith
    obtain ⟨qe₁, M₁, hM₁, hqe₁_cd, hqe₁_bd, hqe₁_eq⟩ := hmk_qe hq₁_per hq₁_cd
    obtain ⟨qe₂, M₂, hM₂, hqe₂_cd, hqe₂_bd, hqe₂_eq⟩ := hmk_qe hq₂_per hq₂_cd
    have hT_lin : (fun x => Tcut ϱ d lam P Z (fun p => q₁ p + t * q₂ p) (x, a.2)) =
        fun x => Tcut ϱ d lam P Z q₁ (x, a.2) + t * Tcut ϱ d lam P Z q₂ (x, a.2) := by
      ext x
      rw [Tcut_scaleX ϱ d hlam P Z (fun p => q₁ p + t * q₂ p) (x, a.2),
        Tcut_scaleX ϱ d hlam P Z q₁ (x, a.2), Tcut_scaleX ϱ d hlam P Z q₂ (x, a.2)]
      have h1 := hT_eq_ext hqe₁_eq d haE
      have h2 := hT_eq_ext hqe₂_eq d haE
      have h12 : (fun p : ℝ × ℝ => q₁ (lam * p.1, p.2) + t * q₂ (lam * p.1, p.2)) =
          fun p => (fun u => q₁ u + t * q₂ u) (lam * p.1, p.2) := rfl
      have h3 := hT_eq_ext (q := fun u => q₁ u + t * q₂ u) (qe := fun p => qe₁ p + t * qe₂ p)
        (fun p hp => by simp only [hqe₁_eq p hp, hqe₂_eq p hp]) d haE
      rw [congrFun h3 (x / lam), congrFun h1 (x / lam), congrFun h2 (x / lam)]
      exact Tcut_linear_q ϱ hd_pos hP hZe_cd hZe_bd hM₁ hM₂
        hqe₁_cd.continuous.continuousOn hqe₂_cd.continuous.continuousOn
        (fun p _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe₁_bd 0 (Nat.zero_le 1) p)
        (fun p _ => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe₂_bd 0 (Nat.zero_le 1) p)
        t (x / lam, a.2)
    have hd1 := (hpart1 hq₁_per hq₁_cd haE).1 d hd
    have hd2 := (hpart1 hq₂_per hq₂_cd haE).1 d hd
    dsimp only [dxT]
    rw [hT_lin, deriv_fun_add hd1 (hd2.const_mul t), deriv_const_mul t hd2]
  cases k with
  | some d => exact hlin_some d hk
  | none =>
    have hq12_per : PerX N (fun p => q₁ p + t * q₂ p) := fun p => by dsimp only; rw [hq₁_per p, hq₂_per p]
    have hq12_cd : ContDiffOn ℝ (1 : ℕ) (fun p => q₁ p + t * q₂ p) (univ ×ˢ P.E) :=
      hq₁_cd.add (contDiffOn_const.mul hq₂_cd)
    obtain ⟨L1, hL1⟩ := (hpart1 hq₁_per hq₁_cd haE).2.1
    obtain ⟨L2, hL2⟩ := (hpart1 hq₂_per hq₂_cd haE).2.1
    have hL12 : Tendsto (fun d' => dxT ϱ (some d') lam P Z (fun p => q₁ p + t * q₂ p) a)
        atTop (𝓝 (L1 + t * L2)) := by
      refine (hL1.add (hL2.const_mul t)).congr' ?_
      filter_upwards [eventually_ge_atTop (4 * (P.hi + 1))] with d' hd'
      exact (hlin_some d' hd').symm
    dsimp only [dxT] at hL1 hL2 hL12 ⊢
    rw [hL12.limUnder_eq, hL1.limUnder_eq, hL2.limUnder_eq]

/-! ### 3. `Coeffs.OK` integrating-factor bounds for `cf.lam` -/

/-- From `cf.OK cr Cr lv lamf` (`0 < cr`, `0 < lamf`, `LevelOK lv`), `cf.lam` is continuous and
satisfies `lamf ≤ cf.lam s ≤ lv.Q ^ 3000` on `Icc cf.s0 0`. -/
theorem coeffs_lam_bounds {cr Cr : ℝ} {lv : Level} {lamf : ℝ} {cf : Coeffs}
    (hcr : 0 < cr) (hlamf : 0 < lamf) (hL : 0 < lv.L) (hlv : LevelOK lv) (hcf : cf.OK cr Cr lv lamf) :
    cf.s0 ≤ 0 ∧ ContinuousOn cf.lam (Icc cf.s0 0) ∧
    ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ 3000 := by
  have hQ_pos : 0 < lv.Q := by rw [hlv.Q_eq]; positivity
  have hl_pos : 0 < lv.l := by rw [hlv.l_eq]; positivity
  have hs0_le : cf.s0 ≤ 0 := by
    have h1 := hcf.s0_lower
    have hpos : 0 < cr * lv.Q * lv.l ^ 11 := by positivity
    linarith
  have hlam_cont : ContinuousOn cf.lam (Icc cf.s0 0) := fun s hs =>
    (hcf.lam_deriv s hs).continuousWithinAt
  have heta_nn : ∀ s ∈ Icc cf.s0 0, 0 ≤ cf.eta s := fun s hs =>
    le_trans (by positivity) (hcf.eta_bd s hs).1
  let F : ℝ → ℝ := fun s => exp (∫ t in cf.s0..s, cf.eta t) * cf.lam s
  have hint : ∀ a b, a ∈ Icc cf.s0 0 → b ∈ Icc cf.s0 0 → IntervalIntegrable cf.eta volume a b :=
    fun a b ha hb => (hcf.eta_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hF_cont : ContinuousOn F (Icc cf.s0 0) := by
    have hI_cont : ContinuousOn (fun u => ∫ t in cf.s0..u, cf.eta t) (Icc cf.s0 0) := by
      have h1 : IntegrableOn cf.eta (uIcc cf.s0 0) volume := by
        rw [uIcc_of_le hs0_le]; exact hcf.eta_cont.integrableOn_Icc
      have h2 := intervalIntegral.continuousOn_primitive_interval h1
      rwa [uIcc_of_le hs0_le] at h2
    exact (Real.continuous_exp.comp_continuousOn hI_cont).mul hlam_cont
  have hF_deriv_oo : ∀ u ∈ Ioo cf.s0 0, HasDerivAt F 0 u := fun u hu => by
    have hu_cc : u ∈ Icc cf.s0 0 := Ioo_subset_Icc_self hu
    have hlam_d : HasDerivAt cf.lam (-(cf.eta u * cf.lam u)) u :=
      (hcf.lam_deriv u hu_cc).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have heta_ca : ContinuousAt cf.eta u := (hcf.eta_cont u hu_cc).continuousAt (Icc_mem_nhds hu.1 hu.2)
    have hInt_d : HasDerivAt (fun s => ∫ t in cf.s0..s, cf.eta t) (cf.eta u) u :=
      intervalIntegral.integral_hasDerivAt_right (hint cf.s0 u ⟨le_rfl, hs0_le⟩ hu_cc)
        ((hcf.eta_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu) heta_ca
    have hmul := (hInt_d.exp).mul hlam_d
    have h0 : exp (∫ t in cf.s0..u, cf.eta t) * cf.eta u * cf.lam u +
        exp (∫ t in cf.s0..u, cf.eta t) * -(cf.eta u * cf.lam u) = 0 := by ring
    rwa [h0] at hmul
  have hF_eq_s0 : ∀ u ∈ Icc cf.s0 0, F u = F cf.s0 := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hlt
        (hF_cont.mono (Icc_subset_Icc le_rfl hu.2))
        (fun t ht => hF_deriv_oo t ⟨ht.1, ht.2.trans_le hu.2⟩)
      have hdiff : u - cf.s0 ≠ 0 := sub_ne_zero.2 hlt.ne'
      have h0 : (F u - F cf.s0) / (u - cf.s0) = 0 := hslope.symm
      rw [div_eq_zero_iff] at h0
      linarith [h0.resolve_right hdiff]
  refine ⟨hs0_le, hlam_cont, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs0_le with hs00 | _
  · have hseq : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    subst hseq
    have hlam_eq : cf.lam 0 = lv.Q ^ 3000 := by rw [← hs00]; exact hcf.lam_s0
    rw [hcf.lam_0] at hlam_eq ⊢
    exact ⟨le_rfl, hlam_eq.le⟩
  · have hF_s : F s = F cf.s0 := hF_eq_s0 s hs
    have hF_0 : F 0 = F cf.s0 := hF_eq_s0 0 ⟨hs0_le, le_rfl⟩
    have hFs0_eq : F cf.s0 = lv.Q ^ 3000 := by
      dsimp only [F]; rw [intervalIntegral.integral_same, Real.exp_zero, one_mul, hcf.lam_s0]
    have hI_s_nn : 0 ≤ ∫ t in cf.s0..s, cf.eta t :=
      intervalIntegral.integral_nonneg hs.1 fun t ht => heta_nn t ⟨ht.1, ht.2.trans hs.2⟩
    have hI_0_ge : ∫ t in cf.s0..s, cf.eta t ≤ ∫ t in cf.s0..0, cf.eta t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint cf.s0 s ⟨le_rfl, hs0_le⟩ hs) (hint s 0 hs ⟨hs0_le, le_rfl⟩)
      have htail_nn : 0 ≤ ∫ t in s..0, cf.eta t :=
        intervalIntegral.integral_nonneg hs.2 fun t ht => heta_nn t ⟨hs.1.trans ht.1, ht.2⟩
      linarith
    constructor
    · -- `lamf ≤ cf.lam s`
      have hFs0 : exp (∫ t in cf.s0..s, cf.eta t) * cf.lam s = exp (∫ t in cf.s0..0, cf.eta t) * lamf := by
        have := hF_s.trans hF_0.symm
        dsimp only [F] at this; rwa [hcf.lam_0] at this
      have hexp_le : exp (∫ t in cf.s0..s, cf.eta t) ≤ exp (∫ t in cf.s0..0, cf.eta t) :=
        Real.exp_le_exp.2 hI_0_ge
      nlinarith [Real.exp_pos (∫ t in cf.s0..s, cf.eta t), hlamf, hFs0, hexp_le]
    · -- `cf.lam s ≤ lv.Q ^ 3000`
      have hFs : exp (∫ t in cf.s0..s, cf.eta t) * cf.lam s = lv.Q ^ 3000 := hF_s.trans hFs0_eq
      have hexp_ge1 : 1 ≤ exp (∫ t in cf.s0..s, cf.eta t) := Real.one_le_exp hI_s_nn
      have hlam_nn : 0 ≤ cf.lam s := by
        have hpos : 0 < exp (∫ t in cf.s0..s, cf.eta t) * cf.lam s := by rw [hFs]; positivity
        exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hpos |>.le
      nlinarith

end SQG.NonlinClose
