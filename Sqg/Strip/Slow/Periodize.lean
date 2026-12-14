import Sqg.Strip.Slow.FieldPrep
import Mathlib.Analysis.Fourier.AddCircle

/-!
# 1D Gevrey-2 Periodization & Late Periodic Field Composition (`sqg.tex` §12, l.2344–2367)

Provides the remaining Category C/D periodization and late-field machinery for `SQG.slow`:

1. **Section 1 (`RiemannTail`):**
   * `bumpHat ϱ w := 𝓕 (fun t => (ϱ.toFun t : ℂ)) w`: continuous, even, real-valued, `‖bumpHat ϱ w‖ ≤ 2`,
     and 1D Gevrey-2 stretched-exponential decay via `gevrey_1d_fourier_decay`.
   * **`periodization_riemann_tail_le`:** `N`-independent Riemann-sum comparison bound
     `(1/N) * ∑'_{|k/N| > Λ} |k/N|^m * exp(-α √|k/N|) ≤ ((2m)! / (α/4)^{2m}) * (16 / α^2) * exp(-(α/4) √Λ)`
     (canceling BOTH `N` and `λ Rb` in `sqg.tex` l.2354–2357!).
2. **Section 2 (`PerLineToPer`):**
   * Generic 1D Gevrey-2 periodization `perLineCoeff` and `perLineToPer : WienerLine 0 F → WienerPer N ρ F`
     retaining modes `|k / N| ≤ Λ₂`, with norm bound `exp(ρ Λ₂) * (lam * Rb / π) * (2 Λ₂ + 1/N) * ‖u‖`,
     frequency support, linearity, joint continuity in `(lam, u)`, `IsRealPer`/`IsOddPer` (for `JetC`),
     and exact Fourier-series matching (`perLineToPer_match_eval_sub` via `AddCircle.hasSum_fourier_series_of_summable`
     + `perLineToPer_match_iteratedDeriv`).
3. **Section 3 (`LateFieldPer`):**
   * `scalarSliceLine`, `perFieldSlice`, `perField2D` (for `Φ`), `perFieldSliceJet`, and `fieldCompPer`
     (vertical-Fourier composition in `WienerPer N ρ (JetC i lo hi)`), with smoothness, `2πN`-periodicity,
     oddness, global `C^k` bounds, continuity in `(lam, f)`, matching against `truncField2D` on `sqrSet (Rb / 2)`
     (giving `(e:latefield)`), and exact physical evaluation `fieldCompPer_eval_zero`.
-/

open MeasureTheory Filter Topology Real
open Complex (I)
open scoped ContDiff ENNReal Classical FourierTransform RealInnerProductSpace

noncomputable section

namespace SQG.Slow

/-! ### 1. Bump Fourier transform & `N`-independent Riemann-sum tail bound -/

section RiemannTail

private lemma integral_count_eq_tsum {α E : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : α → E} (hf : Integrable f Measure.count) :
    ∫ a : α, f a ∂Measure.count = ∑' a : α, f a := by
  rw [integral_countable hf]
  refine tsum_congr fun a => ?_
  rw [Measure.real, Measure.count_singleton]; simp

private lemma integrable_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- 1D Fourier transform of the Gevrey bump `ϱ`. -/
def bumpHat (ϱ : GevreyBump) (w : ℝ) : ℂ :=
  𝓕 (fun t : ℝ => (ϱ.toFun t : ℂ)) w

lemma bump_integrable (ϱ : GevreyBump) : Integrable (fun t : ℝ => (ϱ.toFun t : ℂ)) volume := by
  have hcont : Continuous (fun t : ℝ => (ϱ.toFun t : ℂ)) :=
    Complex.continuous_ofReal.comp ϱ.smooth.continuous
  have hcs : HasCompactSupport (fun t : ℝ => (ϱ.toFun t : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => by
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hgt : 1 < |t| := by
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨r, hr_lt, hr⟩ := ϱ.support
      exact ht (by simp [hr t (le_trans hr_lt.le hgt.le)])
  exact hcont.integrable_of_hasCompactSupport hcs

lemma bumpHat_continuous (ϱ : GevreyBump) : Continuous (bumpHat ϱ) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_fst.inner continuous_snd) (bump_integrable ϱ)

lemma bumpHat_even (ϱ : GevreyBump) (w : ℝ) : bumpHat ϱ (-w) = bumpHat ϱ w := by
  unfold bumpHat
  rw [Real.fourier_eq', Real.fourier_eq']
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hstep := hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t : ℝ => Complex.exp (↑(-2 * π * ⟪t, -w⟫) * I) • (ϱ.toFun t : ℂ))
  rw [← hstep]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [MeasurableEquiv.neg_apply, ϱ.even, inner_neg_left, inner_neg_right, neg_neg]

lemma bumpHat_conj (ϱ : GevreyBump) (w : ℝ) : starRingEnd ℂ (bumpHat ϱ w) = bumpHat ϱ w := by
  have h1 : starRingEnd ℂ (bumpHat ϱ w) = bumpHat ϱ (-w) := by
    unfold bumpHat
    rw [Real.fourier_eq', Real.fourier_eq']
    have hint : Integrable (fun t : ℝ => Complex.exp (↑(-2 * π * ⟪t, w⟫) * I) • (ϱ.toFun t : ℂ)) volume :=
      (bump_integrable ϱ).norm.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).aestronglyMeasurable).smul
          (bump_integrable ϱ).aestronglyMeasurable)
        (ae_of_all _ fun t => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    change Complex.conjCLE.toContinuousLinearMap
      (∫ v : ℝ, Complex.exp (↑(-2 * π * ⟪v, w⟫) * I) • (ϱ.toFun v : ℂ)) = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change starRingEnd ℂ (Complex.exp (↑(-2 * π * ⟪t, w⟫) * I) * (ϱ.toFun t : ℂ)) =
      Complex.exp (↑(-2 * π * ⟪t, -w⟫) * I) * (ϱ.toFun t : ℂ)
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    rw [inner_neg_right]; push_cast; ring
  rw [h1, bumpHat_even]

lemma bumpHat_norm_le_two (ϱ : GevreyBump) (w : ℝ) : ‖bumpHat ϱ w‖ ≤ 2 := by
  unfold bumpHat
  rw [Real.fourier_eq']
  have hzero : ∀ t : ℝ, t ∉ Set.Icc (-1 : ℝ) 1 →
      Complex.exp (↑(-2 * π * ⟪t, w⟫) * I) • (ϱ.toFun t : ℂ) = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hgt : 1 < |t| := by
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨r, hr_lt, hr⟩ := ϱ.support
    simp [hr t (le_trans hr_lt.le hgt.le)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖Complex.exp (↑(-2 * π * ⟪t, w⟫) * I) • (ϱ.toFun t : ℂ)‖ ≤ 1 := fun t _ => by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ϱ.range t).1]
    exact (ϱ.range t).2
  have hvol : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  calc ‖∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (↑(-2 * π * ⟪t, w⟫) * I) • (ϱ.toFun t : ℂ)‖
      ≤ 1 * volume.real (Set.Icc (-1 : ℝ) 1) := norm_setIntegral_le_of_norm_le_const (by simp) hpt
    _ = 2 := by rw [hvol]; ring

lemma bumpHat_gevrey_decay (ϱ : GevreyBump) {Cϱ : ℝ} (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (w : ℝ) :
    ‖bumpHat ϱ w‖ ≤ (2 * Cϱ * exp 2) * exp (-(2 / exp 1) * √(2 * π * |w| / Cϱ)) := by
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (ϱ.toFun t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ϱ.smooth
  have hsupp : ∀ x : ℝ, (1 : ℝ) < |x| → (ϱ.toFun x : ℂ) = 0 := by
    intro x hx
    obtain ⟨r, hr_lt, hr⟩ := ϱ.support
    simp [hr x (le_trans hr_lt.le hx.le)]
  have hiter_re : ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun t : ℝ => (ϱ.toFun t : ℂ)) x = ((iteratedDeriv n ϱ.toFun x : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun t : ℝ => (ϱ.toFun t : ℂ)) =
          fun t => ((iteratedDeriv k ϱ.toFun t : ℝ) : ℂ) := funext ih
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k ϱ.toFun) x :=
        ((ϱ.smooth.of_le (by exact_mod_cast le_top : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiable_iteratedDeriv k
          (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv
  have hgev : ∀ (n : ℕ) (x : ℝ),
      ‖iteratedDeriv n (fun t : ℝ => (ϱ.toFun t : ℂ)) x‖ ≤
        1 * Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (1 : ℝ) ^ n := by
    intro n x
    rw [hiter_re n x, Complex.norm_real, Real.norm_eq_abs, one_mul, one_pow, div_one]
    exact hϱ_gev n x
  have h := gevrey_1d_fourier_decay (f := fun t : ℝ => (ϱ.toFun t : ℂ)) (R := 1) (M := 1)
    (C := Cϱ) (d := 1) zero_lt_one zero_le_one hCϱ zero_lt_one hf_cd hsupp hgev w
  simpa [bumpHat] using h

/-- Elementary helper: `x^m * exp(-β √x) ≤ (2m)! / β^{2m}` for `β > 0`, `x ≥ 0`. -/
lemma pow_mul_exp_neg_sqrt_le {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * exp (-β * √x) ≤ (Nat.factorial (2 * m) : ℝ) / β ^ (2 * m) := by
  have h := pow_mul_exp_neg_le hβ (Real.sqrt_nonneg x) (2 * m)
  have hsq : (√x) ^ (2 * m) = x ^ m := by
    rw [pow_mul, Real.sq_sqrt hx]
  rwa [hsq] at h

/-- **`N`-independent Riemann-sum tail bound (`sqg.tex` l.2357):**
for `N ≥ 1`, `α > 0`, `Λ ≥ 0`, `m : ℕ`:
1. `k ↦ |k / N|^m * exp(-α √|k / N|)` is summable on `ℤ`;
2. `(1 / N) * ∑'_{|k/N| > Λ} |k / N|^m * exp(-α √|k / N|) ≤ ((2m)! / (α/4)^{2m}) * (16 / α^2) * exp(-(α/4) √Λ)`.

Crucially, the factor `1 / N` cancels the lattice density cleanly against `∫_0^∞ exp(-(α/2) √t) dt = 8 / α^2`,
so there is **NO** `N^2` blowup! -/
theorem periodization_riemann_tail_le {N : ℕ} (hN : 0 < N) {α Λ : ℝ}
    (hα : 0 < α) (hΛ : 0 ≤ Λ) (m : ℕ) :
    Summable (fun k : ℤ => |(k : ℝ) / N| ^ m * exp (-α * √|(k : ℝ) / N|)) ∧
    (1 / (N : ℝ)) *
      ∑' k : ℤ, (if Λ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ m * exp (-α * √|(k : ℝ) / N|) else 0) ≤
      ((Nat.factorial (2 * m) : ℝ) / (α / 4) ^ (2 * m)) * (16 / α ^ 2) * exp (-(α / 4) * √Λ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  -- Step 1: Riemann-sum upper bound for `n ↦ (1 / N) * exp(-(α / 2) √((n + 1) / N))`
  obtain ⟨hint_oi, hval_oi⟩ := integrableOn_exp_neg_sqrt_Ioi (β := α / 2) (by positivity)
  have hriem_fin : ∀ s : Finset ℕ,
      ∑ n ∈ s, (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N)) ≤ 8 / α ^ 2 := by
    intro s
    let I : ℕ → Set ℝ := fun n => Set.Ioc ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)
    have hterm : ∀ n : ℕ, (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N)) ≤
        ∫ t in I n, exp (-(α / 2) * √t) := by
      intro n
      have hlen : (((n + 1 : ℕ) : ℝ) / N) - ((n : ℝ) / N) = 1 / (N : ℝ) := by
        push_cast; field_simp [hN_pos.ne']; ring
      have hsub : I n ⊆ Set.Ioi (0 : ℝ) := fun t ht =>
        lt_of_le_of_lt (by positivity) ht.1
      have hint_n : IntegrableOn (fun t : ℝ => exp (-(α / 2) * √t)) (I n) volume :=
        hint_oi.mono_set hsub
      have hconst_eq : (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N)) =
          ∫ _t in I n, exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, hlen,
          ENNReal.toReal_ofReal (by positivity)]
      rw [hconst_eq]
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        hint_n measurableSet_Ioc fun t ht => ?_
      apply exp_le_exp.2
      have hsq : √t ≤ √(((n + 1 : ℕ) : ℝ) / N) := Real.sqrt_le_sqrt ht.2
      nlinarith
    have hdisj : Set.PairwiseDisjoint (s : Set ℕ) I := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      intro t hta htb
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : ((a + 1 : ℕ) : ℝ) / N ≤ (b : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hN_pos.le
        linarith [hta.2, htb.1]
      · have hle : ((b + 1 : ℕ) : ℝ) / N ≤ (a : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hN_pos.le
        linarith [htb.2, hta.1]
    have hsub_u : (⋃ n ∈ s, I n) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      rcases ht with ⟨n, _, htn⟩
      exact lt_of_le_of_lt (by positivity) htn.1
    calc ∑ n ∈ s, (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))
        ≤ ∑ n ∈ s, ∫ t in I n, exp (-(α / 2) * √t) := Finset.sum_le_sum fun n _ => hterm n
      _ = ∫ t in (⋃ n ∈ s, I n), exp (-(α / 2) * √t) :=
          (integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) hdisj
            (fun n _ => hint_oi.mono_set (fun t ht => lt_of_le_of_lt (by positivity) ht.1))).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), exp (-(α / 2) * √t) :=
          setIntegral_mono_set hint_oi (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ hsub_u)
      _ = 2 / (α / 2) ^ 2 := hval_oi
      _ = 8 / α ^ 2 := by field_simp [hα.ne']; ring
  have hsum_nat : Summable (fun n : ℕ => (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) :=
    summable_of_sum_le (fun _ => by positivity) hriem_fin
  have htsum_nat_le : (∑' n : ℕ, (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) ≤ 8 / α ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) hriem_fin
  -- Step 2: Pointwise bound on `x^m * exp(-α √x)`
  set M_m : ℝ := (Nat.factorial (2 * m) : ℝ) / (α / 4) ^ (2 * m)
  have hM_nn : 0 ≤ M_m := by positivity
  have hpt_all : ∀ x : ℝ, 0 ≤ x →
      x ^ m * exp (-α * √x) ≤ M_m * exp (-(α / 2) * √x) := fun x hx => by
    have hsplit : exp (-α * √x) = exp (-(α / 4) * √x) * exp (-(α / 4) * √x) * exp (-(α / 2) * √x) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 : x ^ m * exp (-(α / 4) * √x) ≤ M_m := pow_mul_exp_neg_sqrt_le (by positivity) hx m
    have h2 : exp (-(α / 4) * √x) ≤ 1 := exp_le_one_iff.2 (by nlinarith [Real.sqrt_nonneg x])
    calc x ^ m * exp (-α * √x)
        = (x ^ m * exp (-(α / 4) * √x)) * exp (-(α / 4) * √x) * exp (-(α / 2) * √x) := by rw [hsplit]; ring
      _ ≤ M_m * 1 * exp (-(α / 2) * √x) := by gcongr
      _ = M_m * exp (-(α / 2) * √x) := by ring
  have hpt_tail : ∀ x : ℝ, Λ < x →
      x ^ m * exp (-α * √x) ≤ M_m * exp (-(α / 4) * √Λ) * exp (-(α / 2) * √x) := fun x hx => by
    have hx_nn : 0 ≤ x := hΛ.trans hx.le
    have hsplit : exp (-α * √x) = exp (-(α / 4) * √x) * exp (-(α / 4) * √x) * exp (-(α / 2) * √x) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have h1 : x ^ m * exp (-(α / 4) * √x) ≤ M_m := pow_mul_exp_neg_sqrt_le (by positivity) hx_nn m
    have h2 : exp (-(α / 4) * √x) ≤ exp (-(α / 4) * √Λ) :=
      exp_le_exp.2 (by nlinarith [Real.sqrt_le_sqrt hx.le])
    calc x ^ m * exp (-α * √x)
        = (x ^ m * exp (-(α / 4) * √x)) * exp (-(α / 4) * √x) * exp (-(α / 2) * √x) := by rw [hsplit]; ring
      _ ≤ M_m * exp (-(α / 4) * √Λ) * exp (-(α / 2) * √x) := by gcongr
  -- Step 3: Summability on `ℤ` via `summable_int_iff_summable_nat_and_neg`
  have hsum_nat_exp : Summable (fun n : ℕ => exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) := by
    have h := hsum_nat.mul_left (N : ℝ)
    refine h.congr fun n => ?_
    field_simp [hN_pos.ne']
  have hsum_full_nat : Summable (fun n : ℕ => |((n : ℤ) : ℝ) / N| ^ m * exp (-α * √|((n : ℤ) : ℝ) / N|)) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hsum_nat_exp.mul_left M_m)
    have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ) / N := by positivity
    have habs : |(((n + 1 : ℕ) : ℤ) : ℝ) / N| = ((n + 1 : ℕ) : ℝ) / N := by
      rw [Int.cast_natCast, abs_of_nonneg hpos]
    rw [habs]
    exact hpt_all (((n + 1 : ℕ) : ℝ) / N) hpos
  have hsum_int : Summable (fun k : ℤ => |(k : ℝ) / N| ^ m * exp (-α * √|(k : ℝ) / N|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_full_nat, hsum_full_nat.congr fun n => ?_⟩
    simp [neg_div, abs_neg]
  refine ⟨hsum_int, ?_⟩
  -- Step 4: Bound the tail sum by splitting `k = 0`, `k = n + 1`, `k = -(n + 1)`
  let f : ℤ → ℝ := fun k =>
    if Λ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ m * exp (-α * √|(k : ℝ) / N|) else 0
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k => by dsimp only [f]; split_ifs <;> positivity
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nn (fun k => by dsimp only [f]; split_ifs; exact le_rfl; positivity) hsum_int
  have hf_even : ∀ k : ℤ, f (-k) = f k := fun k => by
    dsimp only [f]; simp [neg_div, abs_neg]
  have hf0 : f 0 = 0 := by
    dsimp only [f]; simp [not_lt.2 hΛ]
  have hf_pos_sum : Summable (fun n : ℕ => f (n + 1 : ℕ)) := by
    have h1 := (summable_int_iff_summable_nat_and_neg.1 hf_sum).1
    exact (summable_nat_add_iff 1).2 h1
  have hsplit_int : ∑' k : ℤ, f k = 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
    have hneg_sum : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
      hf_pos_sum.congr fun n => by rw [← hf_even]; congr 1
    have h1 := tsum_of_add_one_of_neg_add_one hf_pos_sum hneg_sum
    have heq_neg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (n + 1 : ℕ) :=
      tsum_congr fun n => by rw [← hf_even]; congr 1
    have hpos_eq : (∑' n : ℕ, f ((n : ℤ) + 1)) = ∑' n : ℕ, f (n + 1 : ℕ) :=
      tsum_congr fun n => by congr 1
    rw [h1, hf0, heq_neg, hpos_eq]; ring
  rw [hsplit_int, show (1 / (N : ℝ)) * (2 * ∑' n : ℕ, f (n + 1 : ℕ)) =
    2 * ∑' n : ℕ, (1 / (N : ℝ)) * f (n + 1 : ℕ) by rw [tsum_mul_left]; ring]
  have hterm_le : ∀ n : ℕ,
      (1 / (N : ℝ)) * f (n + 1 : ℕ) ≤
        (M_m * exp (-(α / 4) * √Λ)) * ((1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) := by
    intro n
    dsimp only [f]
    have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ) / N := by positivity
    have habs : |(((n + 1 : ℕ) : ℤ) : ℝ) / N| = ((n + 1 : ℕ) : ℝ) / N := by
      rw [Int.cast_natCast, abs_of_nonneg hpos]
    rw [habs]
    split_ifs with hgt
    · calc (1 / (N : ℝ)) * ((((n + 1 : ℕ) : ℝ) / N) ^ m * exp (-α * √(((n + 1 : ℕ) : ℝ) / N)))
          ≤ (1 / (N : ℝ)) * (M_m * exp (-(α / 4) * √Λ) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) :=
            mul_le_mul_of_nonneg_left (hpt_tail _ hgt) (by positivity)
        _ = (M_m * exp (-(α / 4) * √Λ)) * ((1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) := by ring
    · rw [mul_zero]; positivity
  have hsum_le : (∑' n : ℕ, (1 / (N : ℝ)) * f (n + 1 : ℕ)) ≤
      (M_m * exp (-(α / 4) * √Λ)) * (8 / α ^ 2) := by
    calc (∑' n : ℕ, (1 / (N : ℝ)) * f (n + 1 : ℕ))
        ≤ ∑' n : ℕ, (M_m * exp (-(α / 4) * √Λ)) *
            ((1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N))) :=
          (hf_pos_sum.mul_left _).tsum_le_tsum hterm_le (hsum_nat.mul_left _)
      _ = (M_m * exp (-(α / 4) * √Λ)) *
            ∑' n : ℕ, (1 / (N : ℝ)) * exp (-(α / 2) * √(((n + 1 : ℕ) : ℝ) / N)) := tsum_mul_left
      _ ≤ (M_m * exp (-(α / 4) * √Λ)) * (8 / α ^ 2) :=
          mul_le_mul_of_nonneg_left htsum_nat_le (by positivity)
  calc 2 * ∑' n : ℕ, (1 / (N : ℝ)) * f (n + 1 : ℕ)
      ≤ 2 * ((M_m * exp (-(α / 4) * √Λ)) * (8 / α ^ 2)) := mul_le_mul_of_nonneg_left hsum_le zero_le_two
    _ = M_m * (16 / α ^ 2) * exp (-(α / 4) * √Λ) := by ring

end RiemannTail

/-! ### 2. Generic 1D Gevrey-2 periodization `WienerLine 0 F → WienerPer N ρ F` -/

section PerLineToPer

/-- Mode-`k` Fourier coefficient of `x ↦ ϱ(x / (λ Rb)) • wienerLineEval u (x / λ)` on `[-π N, π N]`:
`(λ Rb / (2π N)) • ∫ ξ, bumpHat ϱ (Rb * (λ k / (2π N) - ξ)) • u ξ`. -/
def perLineCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) (N : ℕ) (u : WienerLine 0 F) (k : ℤ) : F :=
  ((lam * Rb / (2 * π * N) : ℝ) : ℂ) •
    ∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ

lemma perLineCoeff_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) (N : ℕ)
    (u : WienerLine 0 F) (k : ℤ) :
    Integrable (fun ξ : ℝ => bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ) volume := by
  obtain ⟨hm, hi⟩ := wienerLine_integrable_weight u
  have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
    simpa only [zero_mul, exp_zero, one_mul] using hi
  refine (hu_norm.const_mul 2).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact ((bumpHat_continuous ϱ).comp
      (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.smul hm
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)

lemma perLineCoeff_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) {Rb lam : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N) (u : WienerLine 0 F) (k : ℤ) :
    ‖perLineCoeff ϱ Rb lam N u k‖ ≤ (lam * Rb / (π * N)) * ‖u‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  unfold perLineCoeff
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
    simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2
  have hnorm_u : (∫ ξ : ℝ, ‖(u : ℝ → F) ξ‖) = ‖u‖ := by
    rw [wienerLine_norm_eq]; simp only [zero_mul, exp_zero, one_mul]
  have hint_le : ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖ ≤
      2 * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc (∫ ξ : ℝ, ‖bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖)
        ≤ ∫ ξ : ℝ, 2 * ‖(u : ℝ → F) ξ‖ :=
          integral_mono (perLineCoeff_integrable ϱ Rb lam N u k).norm (hu_norm.const_mul 2) fun ξ => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)
      _ = 2 * ∫ ξ : ℝ, ‖(u : ℝ → F) ξ‖ := integral_const_mul _ _
      _ = 2 * ‖u‖ := by rw [hnorm_u]
  calc lam * Rb / (2 * π * N) *
        ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖
      ≤ lam * Rb / (2 * π * N) * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (lam * Rb / (π * N)) * ‖u‖ := by field_simp [pi_pos.ne', hN_pos.ne']

/-- Gevrey-2 tail decay of `perLineCoeff` when `u` is supported in `|ξ| ≤ Λ_in` and
`2 Λ_in ≤ λ |k / N| / (2π)`. -/
theorem perLineCoeff_gevrey_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) {Cϱ Rb lam Λ_in : ℝ} {N : ℕ}
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N)
    {u : WienerLine 0 F} (hsupp : HasFreqSupportLine Λ_in u)
    {k : ℤ} (hsep : 2 * Λ_in ≤ lam * |(k : ℝ) / N| / (2 * π)) :
    ‖perLineCoeff ϱ Rb lam N u k‖ ≤
      (lam * Rb / (2 * π * N)) * (2 * Cϱ * exp 2) *
        exp (-(2 / exp 1) * √(Rb * lam / (2 * Cϱ) * |(k : ℝ) / N|)) * ‖u‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  unfold perLineCoeff
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
    simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2
  have hnorm_u : (∫ ξ : ℝ, ‖(u : ℝ → F) ξ‖) = ‖u‖ := by
    rw [wienerLine_norm_eq]; simp only [zero_mul, exp_zero, one_mul]
  set B : ℝ := (2 * Cϱ * exp 2) * exp (-(2 / exp 1) * √(Rb * lam / (2 * Cϱ) * |(k : ℝ) / N|))
  have hB_nn : 0 ≤ B := by positivity
  have hint_le : ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖ ≤
      B * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ ξ : ℝ, ‖bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖) ≤
        ∫ ξ : ℝ, B * ‖(u : ℝ → F) ξ‖ := by
      refine integral_mono_ae (perLineCoeff_integrable ϱ Rb lam N u k).norm (hu_norm.const_mul B) ?_
      filter_upwards [hsupp] with ξ hξ
      by_cases hgt : Λ_in < |ξ|
      · rw [hξ hgt, smul_zero, norm_zero, mul_zero]
      · push Not at hgt
        rw [norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hdiff_ge : lam * |(k : ℝ) / N| / (4 * π) ≤ |lam * (k : ℝ) / (2 * π * N) - ξ| := by
          have h1 : |lam * (k : ℝ) / (2 * π * N)| = lam * |(k : ℝ) / N| / (2 * π) := by
            rw [show lam * (k : ℝ) / (2 * π * N) = (lam / (2 * π)) * ((k : ℝ) / N) by ring,
              abs_mul, abs_of_pos (by positivity : 0 < lam / (2 * π))]; ring
          have htri := abs_sub_abs_le_abs_sub (lam * (k : ℝ) / (2 * π * N)) ξ
          rw [h1] at htri
          have hhalf : lam * |(k : ℝ) / N| / (2 * π) = 2 * (lam * |(k : ℝ) / N| / (4 * π)) := by ring
          linarith
        have harg_ge : Rb * lam / (2 * Cϱ) * |(k : ℝ) / N| ≤
            2 * π * |Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)| / Cϱ := by
          rw [abs_mul, abs_of_pos hRb]
          have hmul : 2 * π * (Rb * (lam * |(k : ℝ) / N| / (4 * π))) ≤
              2 * π * (Rb * |lam * (k : ℝ) / (2 * π * N) - ξ|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_ge hRb.le) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hmul hCϱ.le
          refine le_trans ?_ hdiv
          apply le_of_eq
          field_simp [pi_pos.ne', hCϱ.ne']
          ring
        refine (bumpHat_gevrey_decay ϱ hCϱ hϱ_gev _).trans ?_
        dsimp only [B]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
        have hsq := Real.sqrt_le_sqrt harg_ge
        have hneg : -(2 / exp 1) ≤ 0 := by linarith [div_pos zero_lt_two (exp_pos 1)]
        exact mul_le_mul_of_nonpos_left hsq hneg
    rw [integral_const_mul, hnorm_u] at hmono
    exact hmono
  calc lam * Rb / (2 * π * N) *
        ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ‖
      ≤ lam * Rb / (2 * π * N) * (B * ‖u‖) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = lam * Rb / (2 * π * N) * (2 * Cϱ * exp 2) *
          exp (-(2 / exp 1) * √(Rb * lam / (2 * Cϱ) * |(k : ℝ) / N|)) * ‖u‖ := by
        dsimp only [B]; ring

lemma perLineCoeff_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) (N : ℕ)
    (u v : WienerLine 0 F) (k : ℤ) :
    perLineCoeff ϱ Rb lam N (u - v) k = perLineCoeff ϱ Rb lam N u k - perLineCoeff ϱ Rb lam N v k := by
  unfold perLineCoeff
  rw [← smul_sub]
  congr 1
  rw [← integral_sub (perLineCoeff_integrable ϱ Rb lam N u k) (perLineCoeff_integrable ϱ Rb lam N v k)]
  refine integral_congr_ae ?_
  filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_sub u v)] with ξ hξ
  rw [hξ, Pi.sub_apply, smul_sub]

/-- Finite mode set `{k : ℤ | |k / N| ≤ Λ₂}` as a `Finset ℤ`. -/
def perModeFinset (N : ℕ) (Λ₂ : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈(N : ℝ) * Λ₂⌉) ⌈(N : ℝ) * Λ₂⌉

lemma mem_perModeFinset_of_le {N : ℕ} (hN : 0 < N) {Λ₂ : ℝ} {k : ℤ}
    (hk : |(k : ℝ) / N| ≤ Λ₂) : k ∈ perModeFinset N Λ₂ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos] at hk
  rw [perModeFinset, Finset.mem_Icc]
  have h1 : (k : ℝ) ≤ (⌈(N : ℝ) * Λ₂⌉ : ℝ) := (le_abs_self _).trans (hk.trans (by
    rw [mul_comm]; exact Int.le_ceil _))
  have h2 : (-⌈(N : ℝ) * Λ₂⌉ : ℝ) ≤ (k : ℝ) := by
    have hnk : -(k : ℝ) ≤ (⌈(N : ℝ) * Λ₂⌉ : ℝ) := (neg_le_abs _).trans (hk.trans (by
      rw [mul_comm]; exact Int.le_ceil _))
    linarith
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

lemma card_perMode_le {N : ℕ} (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂) :
    (((perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)).card : ℝ) ≤ 2 * (N : ℝ) * Λ₂ + 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set M : ℕ := ⌊(N : ℝ) * Λ₂⌋₊
  have hsub : (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂) ⊆
      Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk
    have hle := (Finset.mem_filter.1 hk).2
    rw [abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos, mul_comm] at hle
    rw [Finset.mem_Icc]
    have habs_int : k.natAbs ≤ M := by
      apply Nat.le_floor
      have hcast : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [hcast]
    have h1 : |k| ≤ (M : ℤ) := by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.2 habs_int
    exact abs_le.1 h1
  have hcard : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) = 2 * (M : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : (0 : ℤ) ≤ (M : ℤ) + 1 - -(M : ℤ) := by omega
    have htoNat : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [htoNat]; push_cast; ring
  calc (((perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)).card : ℝ)
      ≤ ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = 2 * (M : ℝ) + 1 := hcard
    _ ≤ 2 * ((N : ℝ) * Λ₂) + 1 := by
        gcongr; exact Nat.floor_le (by positivity)
    _ = 2 * (N : ℝ) * Λ₂ + 1 := by ring

/-- Truncated 1D Gevrey-2 periodization `WienerLine 0 F → WienerPer N ρ F` retaining modes `|k/N| ≤ Λ₂`. -/
def perLineToPer {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) {N : ℕ} (hN : 0 < N)
    (ρ Λ₂ : ℝ) (u : WienerLine 0 F) : WienerPer N ρ F :=
  let a : ℤ → F := fun k => if |(k : ℝ) / N| ≤ Λ₂ then perLineCoeff ϱ Rb lam N u k else 0
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
    refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
    have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (mem_perModeFinset_of_le hN hle)
    simp [a, hnot]
  wienerPerOf a hsum

lemma perLineToPer_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) {N : ℕ} (hN : 0 < N)
    (ρ Λ₂ : ℝ) (u : WienerLine 0 F) (k : ℤ) :
    (perLineToPer ϱ Rb lam hN ρ Λ₂ u : ℤ → F) k =
      if |(k : ℝ) / N| ≤ Λ₂ then perLineCoeff ϱ Rb lam N u k else 0 := by
  unfold perLineToPer
  exact wienerPerOf_apply _ k

lemma perLineToPer_hasFreqSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) {N : ℕ} (hN : 0 < N)
    (ρ Λ₂ : ℝ) (u : WienerLine 0 F) :
    HasFreqSupportPer N Λ₂ (perLineToPer ϱ Rb lam hN ρ Λ₂ u) := by
  intro k hk
  rw [perLineToPer_apply, ite_eq_right (fun hle => (not_le.2 hk hle).elim)]

lemma perLineToPer_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) (Rb lam : ℝ) {N : ℕ} (hN : 0 < N)
    (ρ Λ₂ : ℝ) (u v : WienerLine 0 F) :
    perLineToPer ϱ Rb lam hN ρ Λ₂ (u - v) =
      perLineToPer ϱ Rb lam hN ρ Λ₂ u - perLineToPer ϱ Rb lam hN ρ Λ₂ v := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have hsub := (ae_perWeight_iff _).1
    (Lp.coeFn_sub (perLineToPer ϱ Rb lam hN ρ Λ₂ u) (perLineToPer ϱ Rb lam hN ρ Λ₂ v)) k
  rw [hsub, Pi.sub_apply, perLineToPer_apply, perLineToPer_apply, perLineToPer_apply]
  split_ifs
  · exact perLineCoeff_sub ϱ Rb lam N u v k
  · simp

/-- Exact weighted `ℓ¹` norm bound for `perLineToPer`:
`‖perLineToPer ... u‖ ≤ exp(ρ Λ₂) * (lam * Rb / π) * (2 Λ₂ + 1 / N) * ‖u‖`. -/
theorem perLineToPer_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) {Rb lam ρ Λ₂ : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N) (hρ : 0 ≤ ρ) (hΛ₂ : 0 ≤ Λ₂)
    (u : WienerLine 0 F) :
    ‖perLineToPer ϱ Rb lam hN ρ Λ₂ u‖ ≤
      exp (ρ * Λ₂) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * ‖u‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [wienerPer_norm_eq, perNorm]
  let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
  have hzero : ∀ k : ℤ, k ∉ S →
      exp (ρ * |(k : ℝ) / N|) * ‖(perLineToPer ϱ Rb lam hN ρ Λ₂ u : ℤ → F) k‖ = 0 := by
    intro k hk
    rw [perLineToPer_apply]
    have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (Finset.mem_filter.2 ⟨mem_perModeFinset_of_le hN hle, hle⟩)
    simp [hnot]
  rw [tsum_eq_sum hzero]
  set B : ℝ := exp (ρ * Λ₂) * ((lam * Rb / (π * N)) * ‖u‖)
  have hterm : ∀ k ∈ S, exp (ρ * |(k : ℝ) / N|) * ‖(perLineToPer ϱ Rb lam hN ρ Λ₂ u : ℤ → F) k‖ ≤ B := by
    intro k hk
    have hle := (Finset.mem_filter.1 hk).2
    rw [perLineToPer_apply]; simp only [hle, ↓reduceIte]
    have hexp : exp (ρ * |(k : ℝ) / N|) ≤ exp (ρ * Λ₂) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hρ)
    exact mul_le_mul hexp (perLineCoeff_norm_le ϱ hRb hlam hN u k) (norm_nonneg _) (exp_pos _).le
  calc (∑ k ∈ S, exp (ρ * |(k : ℝ) / N|) * ‖(perLineToPer ϱ Rb lam hN ρ Λ₂ u : ℤ → F) k‖)
      ≤ ∑ _k ∈ S, B := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * B := by simp
    _ ≤ (2 * (N : ℝ) * Λ₂ + 1) * B := mul_le_mul_of_nonneg_right (card_perMode_le hN hΛ₂) (by positivity)
    _ = exp (ρ * Λ₂) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * ‖u‖ := by
        dsimp only [B]; field_simp [hN_pos.ne', pi_pos.ne']

/-- Joint continuity of `(lam, u) ↦ perLineToPer ϱ Rb lam hN ρ Λ₂ u` on `{lam > 0} × WienerLine 0 F`. -/
theorem perLineToPer_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) {Rb ρ Λ₂ : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hN : 0 < N) (hρ : 0 ≤ ρ) (hΛ₂ : 0 ≤ Λ₂) :
    ContinuousOn (fun p : ℝ × WienerLine 0 F => perLineToPer ϱ Rb p.1 hN ρ Λ₂ p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [continuousOn_iff_continuous_domRestrict]
  -- Continuity at any `(lam₀, u₀)` with `0 < lam₀`
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨lam₀, u₀⟩, hlam₀, _⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- For `lam ∈ (lam₀ / 2, 2 * lam₀)`, use linearity in `u` plus DCT on `perLineCoeff` in `lam`
  have hcoeff_cont : ∀ k : ℤ,
      ContinuousAt (fun lam : ℝ => perLineCoeff ϱ Rb lam N u₀ k) lam₀ := fun k => by
    unfold perLineCoeff
    have hsc : ContinuousAt (fun lam : ℝ => ((lam * Rb / (2 * π * N) : ℝ) : ℂ)) lam₀ :=
      (Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).div_const _)).continuousAt
    have hint_cont : ContinuousAt (fun lam : ℝ =>
        ∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u₀ : ℝ → F) ξ) lam₀ := by
      have hu_norm : Integrable (fun ξ : ℝ => ‖(u₀ : ℝ → F) ξ‖) volume := by
        simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u₀).2
      refine continuousAt_of_dominated (bound := fun ξ => 2 * ‖(u₀ : ℝ → F) ξ‖) ?_ ?_ (hu_norm.const_mul 2) ?_
      · exact Eventually.of_forall fun lam => (perLineCoeff_integrable ϱ Rb lam N u₀ k).aestronglyMeasurable
      · exact Eventually.of_forall fun lam => ae_of_all _ fun ξ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)
      · exact ae_of_all _ fun ξ =>
          ((bumpHat_continuous ϱ).comp (continuous_const.mul
            (((continuous_id.mul continuous_const).div_const _).sub continuous_const))).continuousAt.smul continuousAt_const
    exact hsc.smul hint_cont
  let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
  have hlam_cont : ContinuousAt (fun lam : ℝ => perLineToPer ϱ Rb lam hN ρ Λ₂ u₀) lam₀ := by
    rw [Metric.continuousAt_iff']
    intro δ hδ
    have hS_pos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    set W : ℝ := exp (ρ * Λ₂) * ((S.card : ℝ) + 1)
    have hW_pos : 0 < W := by positivity
    have hfilt : ∀ k ∈ S, ∀ᶠ lam in 𝓝 lam₀,
        ‖perLineCoeff ϱ Rb lam N u₀ k - perLineCoeff ϱ Rb lam₀ N u₀ k‖ < δ / (2 * W) := fun k _ => by
      have h := Metric.continuousAt_iff'.1 (hcoeff_cont k) (δ / (2 * W)) (by positivity)
      exact h.mono fun lam hlam => by simpa [dist_eq_norm] using hlam
    have hall : ∀ᶠ lam in 𝓝 lam₀, ∀ k ∈ S,
        ‖perLineCoeff ϱ Rb lam N u₀ k - perLineCoeff ϱ Rb lam₀ N u₀ k‖ < δ / (2 * W) :=
      Filter.eventually_all_finset S |>.2 hfilt
    filter_upwards [hall] with lam hlam
    rw [dist_eq_norm, wienerPer_norm_eq, perNorm]
    have hzero : ∀ k : ℤ, k ∉ S →
        exp (ρ * |(k : ℝ) / N|) * ‖((perLineToPer ϱ Rb lam hN ρ Λ₂ u₀ -
          perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀ : WienerPer N ρ F) : ℤ → F) k‖ = 0 := by
      intro k hk
      have hsub := (ae_perWeight_iff _).1
        (Lp.coeFn_sub (perLineToPer ϱ Rb lam hN ρ Λ₂ u₀) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀)) k
      have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (Finset.mem_filter.2 ⟨mem_perModeFinset_of_le hN hle, hle⟩)
      rw [hsub, Pi.sub_apply, perLineToPer_apply, perLineToPer_apply,
        ite_eq_right (fun h => (hnot h).elim), ite_eq_right (fun h => (hnot h).elim),
        sub_self, norm_zero, mul_zero]
    rw [tsum_eq_sum hzero]
    calc (∑ k ∈ S, exp (ρ * |(k : ℝ) / N|) *
            ‖((perLineToPer ϱ Rb lam hN ρ Λ₂ u₀ -
              perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀ : WienerPer N ρ F) : ℤ → F) k‖)
        ≤ ∑ _k ∈ S, exp (ρ * Λ₂) * (δ / (2 * W)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hle := (Finset.mem_filter.1 hk).2
          have hsub := (ae_perWeight_iff _).1
            (Lp.coeFn_sub (perLineToPer ϱ Rb lam hN ρ Λ₂ u₀) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀)) k
          rw [hsub, Pi.sub_apply, perLineToPer_apply, perLineToPer_apply]
          simp only [hle, ↓reduceIte]
          exact mul_le_mul (exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hρ))
            (hlam k hk).le (norm_nonneg _) (exp_pos _).le
      _ = (S.card : ℝ) * (exp (ρ * Λ₂) * (δ / (2 * W))) := by simp
      _ ≤ W * (δ / (2 * W)) := by
          have : (S.card : ℝ) * exp (ρ * Λ₂) ≤ W := by
            dsimp only [W]; nlinarith [exp_pos (ρ * Λ₂)]
          nlinarith [show 0 ≤ δ / (2 * W) by positivity]
      _ = δ / 2 := by field_simp [hW_pos.ne']
      _ < δ := by linarith
  -- Combine `lam`-continuity at `u₀` with Lipschitz bound in `u` for `lam ≤ 2 * lam₀`
  have hlam₀_pos : 0 < lam₀ := hlam₀
  set K_lip : ℝ := exp (ρ * Λ₂) * ((2 * lam₀) * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ))
  have hK_pos : 0 < K_lip := by positivity
  have hnhds1 : ∀ᶠ lam in 𝓝 lam₀,
      dist (perLineToPer ϱ Rb lam hN ρ Λ₂ u₀) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀) < ε / 2 :=
    Metric.continuousAt_iff'.1 hlam_cont (ε / 2) (by positivity)
  have hnhds2 : ∀ᶠ lam in 𝓝 lam₀, lam < 2 * lam₀ := Iio_mem_nhds (by linarith)
  have hnhds_lam : ∀ᶠ p : {q : ℝ × WienerLine 0 F // q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ} in
      𝓝 ⟨(lam₀, u₀), hlam₀, trivial⟩,
      dist (perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ u₀) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀) < ε / 2 ∧
      p.1.1 < 2 * lam₀ := by
    have hcont_fst : Continuous (fun p : {q : ℝ × WienerLine 0 F // q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ} => p.1.1) :=
      continuous_fst.comp continuous_subtypeVal
    exact (hcont_fst.continuousAt (x := ⟨(lam₀, u₀), hlam₀, trivial⟩)).eventually (hnhds1.and hnhds2)
  have hnhds_u : ∀ᶠ p : {q : ℝ × WienerLine 0 F // q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ} in
      𝓝 ⟨(lam₀, u₀), hlam₀, trivial⟩,
      ‖p.1.2 - u₀‖ < ε / (2 * K_lip) := by
    have hcont_snd : Continuous (fun p : {q : ℝ × WienerLine 0 F // q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ} => p.1.2) :=
      continuous_snd.comp continuous_subtypeVal
    have h := Metric.continuousAt_iff'.1 (hcont_snd.continuousAt (x := ⟨(lam₀, u₀), hlam₀, trivial⟩))
      (ε / (2 * K_lip)) (by positivity)
    exact h.mono fun p hp => by simpa [dist_eq_norm] using hp
  filter_upwards [hnhds_lam, hnhds_u] with p ⟨hp1, hp2⟩ hpu
  have hlam_p : 0 < p.1.1 := p.2.1
  have htri : dist (perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ p.1.2) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀) ≤
      ‖perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ p.1.2 - perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ u₀‖ +
        dist (perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ u₀) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hlip : ‖perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ p.1.2 - perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ u₀‖ ≤
      K_lip * ‖p.1.2 - u₀‖ := by
    rw [← perLineToPer_sub]
    refine (perLineToPer_norm_le ϱ hRb hlam_p hN hρ hΛ₂ (p.1.2 - u₀)).trans ?_
    dsimp only [K_lip]; gcongr
  have hpart1 : K_lip * ‖p.1.2 - u₀‖ < ε / 2 := by
    calc K_lip * ‖p.1.2 - u₀‖ < K_lip * (ε / (2 * K_lip)) := mul_lt_mul_of_pos_left hpu hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
  change dist (perLineToPer ϱ Rb p.1.1 hN ρ Λ₂ p.1.2) (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₀) < ε
  linarith

/-- `perLineToPer` preserves `IsReal` for `JetC i lo hi`. -/
theorem perLineToPer_isReal {i N : ℕ} {lo hi Rb lam ρ Λ₂ : ℝ} (hN : 0 < N)
    (ϱ : GevreyBump) {u : WienerLine 0 (JetC i lo hi)} (hu : IsRealLine u) :
    IsRealPer (perLineToPer ϱ Rb lam hN ρ Λ₂ u) := by
  intro k
  rw [perLineToPer_apply, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs with hle
  · unfold perLineCoeff
    symm
    rw [JetC.conjJet_smul, Complex.conj_ofReal]
    refine congrArg (fun x => ((lam * Rb / (2 * π * N) : ℝ) : ℂ) • x) ?_
    -- Pull `conjJetRLM` inside the integral and substitute `ξ ↦ -ξ`
    have hint := perLineCoeff_integrable ϱ Rb lam N u k
    change conjJetRLM (∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ) = _
    rw [← conjJetRLM.integral_comp_comm hint]
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun ξ : ℝ => bumpHat ϱ (Rb * (lam * ((-k : ℤ) : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with ξ hξ
    simp only [MeasurableEquiv.neg_apply, Int.cast_neg]
    change JetC.conjJet (bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ) =
      bumpHat ϱ (Rb * (lam * -(k : ℝ) / (2 * π * N) - -ξ)) • (u : ℝ → JetC i lo hi) (-ξ)
    rw [JetC.conjJet_smul, bumpHat_conj, hξ]
    refine congrArg (fun c => c • _) ?_
    rw [show Rb * (lam * -(k : ℝ) / (2 * π * N) - -ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) by ring,
      bumpHat_even]
  · ext r y; simp [JetC.conjJet]

/-- `perLineToPer` preserves `IsOdd` for `JetC i lo hi`. -/
theorem perLineToPer_isOdd {i N : ℕ} {lo hi Rb lam ρ Λ₂ : ℝ} (hN : 0 < N)
    (ϱ : GevreyBump) {u : WienerLine 0 (JetC i lo hi)} (hu : IsOddLine u) :
    IsOddPer (perLineToPer ϱ Rb lam hN ρ Λ₂ u) := by
  intro k
  rw [perLineToPer_apply, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs with hle
  · unfold perLineCoeff
    symm
    rw [JetC.negJet_smul, ← smul_neg]
    refine congrArg (fun x => ((lam * Rb / (2 * π * N) : ℝ) : ℂ) • x) ?_
    have hint := perLineCoeff_integrable ϱ Rb lam N u k
    change -(negJetRLM (∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ)) = _
    rw [← negJetRLM.integral_comp_comm hint, ← integral_neg]
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun ξ : ℝ => bumpHat ϱ (Rb * (lam * ((-k : ℤ) : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ)]
    refine integral_congr_ae ?_
    filter_upwards [hu] with ξ hξ
    simp only [MeasurableEquiv.neg_apply, Int.cast_neg]
    change -(JetC.negJet (bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → JetC i lo hi) ξ)) =
      bumpHat ϱ (Rb * (lam * -(k : ℝ) / (2 * π * N) - -ξ)) • (u : ℝ → JetC i lo hi) (-ξ)
    rw [JetC.negJet_smul, ← smul_neg, hξ]
    refine congrArg (fun c => c • _) ?_
    rw [show Rb * (lam * -(k : ℝ) / (2 * π * N) - -ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) by ring,
      bumpHat_even]
  · ext r y; simp [JetC.negJet]

/-- **Exact Fourier coefficient identification** on `AddCircle (2 * π * N)`:
for `φ : F →L[ℂ] ℂ`, `0 < Rb`, `0 < lam`, `0 < N`, `lam * Rb < π * N`, let `g` be the `(2π N)`-periodic
lift of `x ↦ ϱ(x / (lam * Rb)) • φ(wienerLineEval u (x / lam))` on `[-π N, π N]`.
Then `AddCircle.fourierCoeff g k = φ (perLineCoeff ϱ Rb lam N u k)` for every `k : ℤ`. -/
theorem perLineCoeff_eq_addCircle_fourierCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (ϱ : GevreyBump) {Rb lam : ℝ} {N : ℕ} (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N)
    (hfit : lam * Rb < π * N) (u : WienerLine 0 F) (φ : F →L[ℂ] ℂ)
    [hT : Fact (0 < 2 * π * (N : ℝ))] :
    let gfun : ℝ → ℂ := fun x => (ϱ.toFun (x / (lam * Rb)) : ℂ) * φ (wienerLineEval u (x / lam))
    let gper : AddCircle (2 * π * (N : ℝ)) → ℂ := AddCircle.liftIco (2 * π * (N : ℝ)) (-π * N) gfun
    Continuous gper ∧
    (∀ x ∈ Set.Ico (-π * N) (π * N), gper (x : AddCircle (2 * π * (N : ℝ))) = gfun x) ∧
    (∀ k : ℤ, AddCircle.fourierCoeff gper k = φ (perLineCoeff ϱ Rb lam N u k)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  intro gfun gper
  have hT_eq : -π * N + 2 * π * (N : ℝ) = π * N := by ring
  have hzero_out : ∀ x : ℝ, lam * Rb ≤ |x| → ϱ.toFun (x / (lam * Rb)) = 0 := by
    intro x hx
    obtain ⟨r, hr_lt, hr⟩ := ϱ.support
    apply hr
    rw [abs_div, abs_of_pos (by positivity : 0 < lam * Rb), le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hr_lt.le (by positivity)).trans (by linarith)
  have hcont_eval : Continuous (fun x : ℝ => wienerLineEval u (x / lam)) := by
    have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
      simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2
    have hcont_ev : Continuous (wienerLineEval u) := by
      refine continuous_of_dominated (bound := fun ξ => ‖(u : ℝ → F) ξ‖) ?_ ?_ hu_norm ?_
      · intro x
        exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight u).1
      · intro x; exact ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      · exact ae_of_all _ fun ξ =>
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)).smul continuous_const)
    exact hcont_ev.comp (continuous_id.div_const lam)
  have hgfun_cont : Continuous gfun :=
    (Complex.continuous_ofReal.comp (ϱ.smooth.continuous.comp (continuous_id.div_const _))).mul
      (φ.continuous.comp hcont_eval)
  have hend : gfun (-π * N) = gfun (-π * N + 2 * π * (N : ℝ)) := by
    rw [hT_eq]
    have h1 : ϱ.toFun ((-π * N) / (lam * Rb)) = 0 :=
      hzero_out _ (by rw [neg_mul, abs_neg, abs_of_pos (by positivity)]; linarith)
    have h2 : ϱ.toFun ((π * N) / (lam * Rb)) = 0 :=
      hzero_out _ (by rw [abs_of_pos (by positivity)]; linarith)
    dsimp only [gfun]
    rw [h1, h2]; simp
  have hgper_cont : Continuous gper :=
    AddCircle.liftIco_continuous hend hgfun_cont.continuousOn
  have hcoe : ∀ x ∈ Set.Ico (-π * N) (π * N), gper (x : AddCircle (2 * π * (N : ℝ))) = gfun x := fun x hx =>
    AddCircle.liftIco_coe_apply (by rwa [hT_eq])
  refine ⟨hgper_cont, hcoe, fun k => ?_⟩
  rw [AddCircle.fourierCoeff_eq_intervalIntegral gper k (-π * N), hT_eq]
  -- Replace `gper ↑x` by `gfun x` on `(-π N, π N)` (a.e. equal to `[-π N, π N]`)
  have hle_piN : -π * (N : ℝ) ≤ π * (N : ℝ) := by linarith [mul_pos pi_pos hN_pos]
  have hI_eq : (∫ x in (-π * N)..(π * N), (AddCircle.fourier (-k)) (x : AddCircle (2 * π * (N : ℝ))) • gper (x : AddCircle (2 * π * (N : ℝ)))) =
      ∫ x in (-π * N)..(π * N), Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * gfun x := by
    rw [intervalIntegral.integral_of_le hle_piN, intervalIntegral.integral_of_le hle_piN]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne_ae : ∀ᵐ x : ℝ ∂volume, x ≠ π * (N : ℝ) :=
      ae_iff.2 (by simp)
    filter_upwards [hne_ae] with x hne hx
    have hx_ico : x ∈ Set.Ico (-π * N) (π * N) :=
      ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
    rw [hcoe x hx_ico, AddCircle.fourier_coe_apply, smul_eq_mul]
    refine congrArg (fun z : ℂ => Complex.exp z * gfun x) ?_
    have harg : 2 * (π : ℂ) * I * ↑(-k) * ↑x / ↑(2 * π * (N : ℝ)) = ↑(-(x * (k : ℝ) / N)) * I := by
      have hneT : (2 * π * (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π * (N : ℝ)) ≠ 0)
      push_cast; field_simp [hneT]
    exact harg
  rw [hI_eq, intervalIntegral.integral_of_le hle_piN]
  -- Extend `Ioc (-π N) (π N)` to all of `ℝ` (integrand vanishes for `|x| ≥ lam * Rb`)
  have hcompl_zero : ∀ x : ℝ, x ∉ Set.Ioc (-π * N) (π * N) →
      Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * gfun x = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hge : lam * Rb ≤ |x| := by
      rcases hx with h1 | h2
      · rw [abs_of_nonpos (by linarith [mul_pos pi_pos hN_pos])]; linarith
      · rw [abs_of_pos (by linarith [mul_pos pi_pos hN_pos])]; linarith
    simp [gfun, hzero_out x hge]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero]
  -- Expand `φ (wienerLineEval u (x / lam))` as an integral over `ξ` and apply Fubini!
  have hu_norm : Integrable (fun ξ : ℝ => ‖(u : ℝ → F) ξ‖) volume := by
    simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2
  have hphi_eval : ∀ x : ℝ, φ (wienerLineEval u (x / lam)) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * (x / lam) * ξ) * I) * φ ((u : ℝ → F) ξ) := by
    intro x
    have hint_x : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * (x / lam) * ξ) * I) • (u : ℝ → F) ξ) volume :=
      hu_norm.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight u).1)
        (ae_of_all _ fun ξ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    unfold wienerLineEval
    change (φ.restrictScalars ℝ) (∫ ξ : ℝ, Complex.exp (↑(2 * π * (x / lam) * ξ) * I) • (u : ℝ → F) ξ) = _
    rw [← (φ.restrictScalars ℝ).integral_comp_comm hint_x]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    change φ (Complex.exp (↑(2 * π * (x / lam) * ξ) * I) • (u : ℝ → F) ξ) = _
    rw [φ.map_smul, smul_eq_mul]
  have hrew : (∫ x : ℝ, Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * gfun x) =
      ∫ x : ℝ, ∫ ξ : ℝ, (Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * (ϱ.toFun (x / (lam * Rb)) : ℂ) *
        Complex.exp (↑(2 * π * (x / lam) * ξ) * I)) * φ ((u : ℝ → F) ξ) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [gfun]
    rw [hphi_eval x, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ => by ring)
  rw [hrew]
  -- Fubini on `ℝ × ℝ`
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (Complex.exp (↑(-(p.1 * (k : ℝ) / N)) * I) * (ϱ.toFun (p.1 / (lam * Rb)) : ℂ) *
        Complex.exp (↑(2 * π * (p.1 / lam) * p.2) * I)) * φ ((u : ℝ → F) p.2))
      (volume.prod volume) := by
    have hϱ_int : Integrable (fun x : ℝ => ‖(ϱ.toFun (x / (lam * Rb)) : ℂ)‖) volume := by
      have h1 : Integrable (fun x : ℝ => (ϱ.toFun ((lam * Rb)⁻¹ * x) : ℂ)) volume :=
        (bump_integrable ϱ).comp_mul_left' (by positivity)
      have heq : (fun x : ℝ => ‖(ϱ.toFun (x / (lam * Rb)) : ℂ)‖) =
          fun x => ‖(ϱ.toFun ((lam * Rb)⁻¹ * x) : ℂ)‖ := by ext x; rw [div_eq_inv_mul]
      rw [heq]; exact h1.norm
    have hphi_int : Integrable (fun ξ : ℝ => ‖φ ((u : ℝ → F) ξ)‖) volume :=
      (hu_norm.const_mul ‖φ‖).mono' (φ.continuous.comp_aestronglyMeasurable (wienerLine_integrable_weight u).1).norm
        (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact φ.le_opNorm _)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ‖(ϱ.toFun (p.1 / (lam * Rb)) : ℂ)‖ * ‖φ ((u : ℝ → F) p.2)‖) (volume.prod volume) :=
      hϱ_int.mul_prod hphi_int
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hc : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (↑(-(p.1 * (k : ℝ) / N)) * I) * (ϱ.toFun (p.1 / (lam * Rb)) : ℂ) *
            Complex.exp (↑(2 * π * (p.1 / lam) * p.2) * I)) :=
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_fst.mul continuous_const).div_const _).neg).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp (ϱ.smooth.continuous.comp (continuous_fst.div_const _)))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_fst.div_const _)).mul continuous_snd)).mul continuous_const))
      have hmeas_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => φ ((u : ℝ → F) p.2)) (volume.prod volume) :=
        (φ.continuous.comp_aestronglyMeasurable (wienerLine_integrable_weight u).1).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact hc.aestronglyMeasurable.mul hmeas_snd
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        one_mul, mul_one]
  rw [integral_integral_swap hint_prod]
  -- Evaluate inner `x`-integral via substitution `x = (lam * Rb) * t`!
  have hinner : ∀ ξ : ℝ,
      (∫ x : ℝ, (Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * (ϱ.toFun (x / (lam * Rb)) : ℂ) *
          Complex.exp (↑(2 * π * (x / lam) * ξ) * I)) * φ ((u : ℝ → F) ξ)) =
        ((lam * Rb : ℝ) : ℂ) * bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) * φ ((u : ℝ → F) ξ) := by
    intro ξ
    rw [integral_mul_const]
    refine congrArg (fun z : ℂ => z * φ ((u : ℝ → F) ξ)) ?_
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ => Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * (ϱ.toFun (x / (lam * Rb)) : ℂ) *
        Complex.exp (↑(2 * π * (x / lam) * ξ) * I)) (lam * Rb)
    have hpos_c : |(lam * Rb)⁻¹| = (lam * Rb)⁻¹ := abs_of_pos (by positivity)
    rw [hpos_c] at hsub
    have hmul : (∫ x : ℝ, Complex.exp (↑(-(x * (k : ℝ) / N)) * I) * (ϱ.toFun (x / (lam * Rb)) : ℂ) *
          Complex.exp (↑(2 * π * (x / lam) * ξ) * I)) =
        ((lam * Rb : ℝ) : ℂ) * ∫ t : ℝ, Complex.exp (↑(-((lam * Rb * t) * (k : ℝ) / N)) * I) *
          (ϱ.toFun ((lam * Rb * t) / (lam * Rb)) : ℂ) *
          Complex.exp (↑(2 * π * ((lam * Rb * t) / lam) * ξ) * I) := by
      have h1 := congrArg (fun z : ℂ => ((lam * Rb : ℝ) : ℂ) * z) hsub
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one, one_mul] at h1
      exact h1.symm
    rw [hmul]
    refine congrArg (fun z : ℂ => ((lam * Rb : ℝ) : ℂ) * z) ?_
    unfold bumpHat
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hdiv1 : (lam * Rb * t) / (lam * Rb) = t := mul_div_cancel_left₀ t (by positivity)
    have hdiv2 : (lam * Rb * t) / lam = Rb * t := by field_simp [hlam.ne']
    rw [hdiv1, hdiv2, smul_eq_mul]
    have hexp_eq : Complex.exp (↑(-((lam * Rb * t) * (k : ℝ) / N)) * I) *
        Complex.exp (↑(2 * π * (Rb * t) * ξ) * I) =
        Complex.exp (↑(-2 * π * ⟪t, Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)⟫) * I) := by
      rw [← Complex.exp_add]
      congr 1
      have hreal : -((lam * Rb * t) * (k : ℝ) / N) + 2 * π * (Rb * t) * ξ =
          -2 * π * (t * (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ))) := by
        field_simp [pi_pos.ne', hN_pos.ne']; ring
      have hinner_t : ⟪t, Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)⟫ =
          t * (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) := by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hinner_t, ← hreal]; push_cast; ring
    calc Complex.exp (↑(-((lam * Rb * t) * (k : ℝ) / N)) * I) * (ϱ.toFun t : ℂ) *
          Complex.exp (↑(2 * π * (Rb * t) * ξ) * I)
        = (Complex.exp (↑(-((lam * Rb * t) * (k : ℝ) / N)) * I) *
            Complex.exp (↑(2 * π * (Rb * t) * ξ) * I)) * (ϱ.toFun t : ℂ) := by ring
      _ = Complex.exp (↑(-2 * π * ⟪t, Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)⟫) * I) *
            (ϱ.toFun t : ℂ) := by rw [hexp_eq]
  simp_rw [hinner]
  have hmul_in : (∫ ξ : ℝ, ((lam * Rb : ℝ) : ℂ) * bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) * φ ((u : ℝ → F) ξ)) =
      ∫ ξ : ℝ, ((lam * Rb : ℝ) : ℂ) * (bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) * φ ((u : ℝ → F) ξ)) :=
    integral_congr_ae (ae_of_all _ fun ξ => mul_assoc _ _ _)
  rw [hmul_in, integral_const_mul]
  -- Match `φ (perLineCoeff ϱ Rb lam N u k)`
  have hrhs : φ (perLineCoeff ϱ Rb lam N u k) =
      ((lam * Rb / (2 * π * N) : ℝ) : ℂ) *
        ∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) * φ ((u : ℝ → F) ξ) := by
    unfold perLineCoeff
    rw [φ.map_smul, smul_eq_mul]
    refine congrArg (fun z : ℂ => ((lam * Rb / (2 * π * N) : ℝ) : ℂ) * z) ?_
    have hcomm := (φ.restrictScalars ℝ).integral_comp_comm (perLineCoeff_integrable ϱ Rb lam N u k)
    change (φ.restrictScalars ℝ) (∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ) = _
    rw [← hcomm]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    change φ (bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) • (u : ℝ → F) ξ) = _
    rw [φ.map_smul, smul_eq_mul]
  rw [hrhs, Complex.real_smul, ← mul_assoc]
  have hsc : ((1 / (2 * π * (N : ℝ)) : ℝ) : ℂ) * ((lam * Rb : ℝ) : ℂ) =
      ((lam * Rb / (2 * π * (N : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by rw [one_div, inv_mul_eq_div])
  rw [hsc]

/-- **Exact 1D periodization error representation & `C^j` matching bound (`sqg.tex` l.2352–2357):**
under `lam * Rb < π * N`, `HasFreqSupportLine Λ_in u`, `0 ≤ Λ_in`, `0 < Λ₂`, and
`2 * Λ_in ≤ lam * Λ₂ / (2 * π)`, for any continuous linear functional `φ : F →L[ℂ] ℂ`:
1. On `|x| ≤ lam * Rb / 2`, `φ(wienerPerEval (perLineToPer ... u) x) - φ(wienerLineEval u (x / lam))`
   equals the smooth discarded Fourier tail `- ∑'_{|k/N| > Λ₂} exp(i x k / N) * φ(perLineCoeff ... k)`;
2. For every `j : ℕ` and `x ∈ Icc (-(lam * Rb / 2)) (lam * Rb / 2)`:
   `‖iteratedDerivWithin j (fun t => φ (wienerPerEval (perLineToPer ... u) t - wienerLineEval u (t / lam))) (Icc (-(lam * Rb / 2)) (lam * Rb / 2)) x‖ ≤`
   `‖φ‖ * (16 * Cϱ ^ 2 * exp 4 / π) * ((2j)! / (α / 4)^{2j}) * ‖u‖ * exp (-(α / 4) * √Λ₂)`
   where `α = (2 / exp 1) * √(Rb * lam / (2 * Cϱ))` — **COMPLETELY INDEPENDENT OF `N`!!** -/
theorem perLineToPer_match_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (ϱ : GevreyBump) {Cϱ Rb lam ρ Λ_in Λ₂ : ℝ} {N : ℕ}
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N)
    (hfit : lam * Rb < π * N) (hΛ₂ : 0 < Λ₂)
    {u : WienerLine 0 F} (hsupp : HasFreqSupportLine Λ_in u)
    (hsep : 2 * Λ_in ≤ lam * Λ₂ / (2 * π))
    (φ : F →L[ℂ] ℂ) :
    let α : ℝ := (2 / exp 1) * √(Rb * lam / (2 * Cϱ))
    let tail : ℤ → ℂ := fun k => if Λ₂ < |(k : ℝ) / N| then φ (perLineCoeff ϱ Rb lam N u k) else 0
    (∀ j : ℕ, Summable (fun k : ℤ => |(k : ℝ) / N| ^ j * ‖tail k‖)) ∧
    (∀ x : ℝ, |x| ≤ lam * Rb / 2 →
      φ (wienerPerEval (perLineToPer ϱ Rb lam hN ρ Λ₂ u) x) - φ (wienerLineEval u (x / lam)) =
        -(∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * tail k)) ∧
    (∀ (j : ℕ) (x : ℝ), |x| ≤ lam * Rb / 2 →
      ‖iteratedDerivWithin j
          (fun t : ℝ => φ (wienerPerEval (perLineToPer ϱ Rb lam hN ρ Λ₂ u) t) -
            φ (wienerLineEval u (t / lam)))
          (Set.Icc (-(lam * Rb / 2)) (lam * Rb / 2)) x‖ ≤
        ‖φ‖ * (8 * Cϱ ^ 2 * exp 4 / π) * ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) *
          ‖u‖ * exp (-(α / 4) * √Λ₂)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  intro α tail
  have hα_pos : 0 < α := by positivity
  -- Step 1: Bound `‖tail k‖` and establish summability of `|k/N|^j * ‖tail k‖` and `‖φ (perLineCoeff k)‖`
  have htail_pt : ∀ k : ℤ,
      ‖tail k‖ ≤ ‖φ‖ * (lam * Rb / (2 * π * N)) * (2 * Cϱ * exp 2) * ‖u‖ *
        (if Λ₂ < |(k : ℝ) / N| then exp (-α * √|(k : ℝ) / N|) else 0) := by
    intro k
    dsimp only [tail]
    split_ifs with hgt
    · have hsep_k : 2 * Λ_in ≤ lam * |(k : ℝ) / N| / (2 * π) :=
        hsep.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le hlam.le) (by positivity))
      have hgb := perLineCoeff_gevrey_bound ϱ hCϱ hϱ_gev hRb hlam hN hsupp hsep_k
      have harg : -(2 / exp 1) * √(Rb * lam / (2 * Cϱ) * |(k : ℝ) / N|) = -α * √|(k : ℝ) / N| := by
        dsimp only [α]
        rw [Real.sqrt_mul (by positivity)]; ring
      rw [harg] at hgb
      calc ‖φ (perLineCoeff ϱ Rb lam N u k)‖
          ≤ ‖φ‖ * ‖perLineCoeff ϱ Rb lam N u k‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * ((lam * Rb / (2 * π * N)) * (2 * Cϱ * exp 2) * exp (-α * √|(k : ℝ) / N|) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hgb (norm_nonneg _)
        _ = ‖φ‖ * (lam * Rb / (2 * π * N)) * (2 * Cϱ * exp 2) * ‖u‖ * exp (-α * √|(k : ℝ) / N|) := by ring
    · rw [norm_zero, mul_zero]
  have hsum_tail_j : ∀ j : ℕ, Summable (fun k : ℤ => |(k : ℝ) / N| ^ j * ‖tail k‖) ∧
      (∑' k : ℤ, |(k : ℝ) / N| ^ j * ‖tail k‖) ≤
        ‖φ‖ * (8 * Cϱ ^ 2 * exp 4 / π) * ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) *
          ‖u‖ * exp (-(α / 4) * √Λ₂) := by
    intro j
    obtain ⟨hriem_sum, hriem_bd⟩ := periodization_riemann_tail_le hN hα_pos hΛ₂.le j
    set C0 : ℝ := ‖φ‖ * (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * ‖u‖
    have hC0_nn : 0 ≤ C0 := by positivity
    have hdom : ∀ k : ℤ, |(k : ℝ) / N| ^ j * ‖tail k‖ ≤
        (C0 * (1 / (N : ℝ))) *
          (if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) := fun k => by
      have h1 := mul_le_mul_of_nonneg_left (htail_pt k) (pow_nonneg (abs_nonneg ((k : ℝ) / N)) j)
      refine h1.trans_eq ?_
      by_cases hgt : Λ₂ < |(k : ℝ) / N|
      · simp only [hgt, ↓reduceIte]; dsimp only [C0]; field_simp [hN_pos.ne', pi_pos.ne']
      · simp only [hgt, ↓reduceIte, mul_zero]
    have hsum_if : Summable (fun k : ℤ =>
        if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs; exact le_rfl; positivity) hriem_sum
    have hsj : Summable (fun k : ℤ => |(k : ℝ) / N| ^ j * ‖tail k‖) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hdom (hsum_if.mul_left _)
    refine ⟨hsj, ?_⟩
    have hle1 : (∑' k : ℤ, |(k : ℝ) / N| ^ j * ‖tail k‖) ≤
        C0 * ((1 / (N : ℝ)) * ∑' k : ℤ,
          if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) := by
      rw [← mul_assoc, ← tsum_mul_left]
      exact hsj.tsum_le_tsum hdom (hsum_if.mul_left _)
    refine hle1.trans ((mul_le_mul_of_nonneg_left hriem_bd hC0_nn).trans_eq ?_)
    -- Magic cancellation of `lam * Rb` against `α^2`!
    have hα_sq : α ^ 2 = (4 / (exp 1) ^ 2) * (Rb * lam / (2 * Cϱ)) := by
      dsimp only [α]
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp4 : exp 2 * (exp 1) ^ 2 = exp 4 := by
      rw [sq, ← exp_add, ← exp_add]; norm_num
    dsimp only [C0]
    have hcanc : (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / α ^ 2) = 8 * Cϱ ^ 2 * exp 4 / π := by
      rw [hα_sq]
      have hne_exp : exp 1 ≠ 0 := (exp_pos 1).ne'
      have h1 : (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / (4 / exp 1 ^ 2 * (Rb * lam / (2 * Cϱ)))) =
          8 * Cϱ ^ 2 * (exp 2 * exp 1 ^ 2) / π := by
        field_simp [pi_pos.ne', hRb.ne', hlam.ne', hCϱ.ne', hne_exp]; ring
      rw [h1, hexp4]
    calc ‖φ‖ * (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * ‖u‖ *
          ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j) * (16 / α ^ 2) * exp (-(α / 4) * √Λ₂))
        = ‖φ‖ * ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / α ^ 2)) *
            ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) * ‖u‖ * exp (-(α / 4) * √Λ₂) := by ring
      _ = ‖φ‖ * (8 * Cϱ ^ 2 * exp 4 / π) * ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) *
            ‖u‖ * exp (-(α / 4) * √Λ₂) := by rw [hcanc]
  -- Step 2: Summability of ALL Fourier coefficients `k ↦ φ (perLineCoeff ... k)` and exact Fourier inversion
  let T : ℝ := 2 * π * N
  have : Fact (0 < T) := ⟨by positivity⟩
  obtain ⟨hgper_cont, hgper_coe, hfc⟩ :=
    perLineCoeff_eq_addCircle_fourierCoeff ϱ hRb hlam hN hfit u φ
  set gper : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T (-π * N)
    (fun x => (ϱ.toFun (x / (lam * Rb)) : ℂ) * φ (wienerLineEval u (x / lam))), hgper_cont⟩
  have hfc' : ∀ k : ℤ, AddCircle.fourierCoeff (gper : AddCircle T → ℂ) k = φ (perLineCoeff ϱ Rb lam N u k) :=
    fun k => hfc k
  have hsum_fc : Summable (AddCircle.fourierCoeff (gper : AddCircle T → ℂ)) := by
    have hsum_norm : Summable (fun k : ℤ => ‖AddCircle.fourierCoeff (gper : AddCircle T → ℂ) k‖) := by
      have h0 := (hsum_tail_j 0).1
      simp only [pow_zero, one_mul] at h0
      have hdiff_sum : Summable (fun k : ℤ =>
          ‖AddCircle.fourierCoeff (gper : AddCircle T → ℂ) k‖ - ‖tail k‖) := by
        refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
        have hgt : Λ₂ < |(k : ℝ) / N| := lt_of_not_ge fun hle => hk (mem_perModeFinset_of_le hN hle)
        dsimp only [tail]
        rw [hfc' k]; simp only [hgt, ↓reduceIte, sub_self]
      exact (hdiff_sum.add h0).congr fun k => by ring
    exact hsum_norm.of_norm
  have hhasSum_C := AddCircle.hasSum_fourier_series_of_summable (f := gper) hsum_fc
  -- Exact pointwise identity on `|x| < π N` (in particular on `|x| < lam * Rb`)
  have hpt_id : ∀ x : ℝ, |x| < π * N →
      (ϱ.toFun (x / (lam * Rb)) : ℂ) * φ (wienerLineEval u (x / lam)) =
        φ (wienerPerEval (perLineToPer ϱ Rb lam hN ρ Λ₂ u) x) +
          ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * tail k := by
    intro x hx
    have hx_ico : x ∈ Set.Ico (-π * N) (π * N) := by
      rw [abs_lt] at hx; exact ⟨by linarith [hx.1], hx.2⟩
    have hhs_x := hhasSum_C.map (ContinuousMap.evalCLM ℂ (x : AddCircle T))
      (ContinuousMap.evalCLM ℂ (x : AddCircle T)).continuous
    have hval_x : gper (x : AddCircle T) =
        ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * φ (perLineCoeff ϱ Rb lam N u k) := by
      change (ContinuousMap.evalCLM ℂ (x : AddCircle T)) gper = _
      rw [← hhs_x.tsum_eq]
      refine tsum_congr fun k => ?_
      change AddCircle.fourierCoeff (gper : AddCircle T → ℂ) k *
        (AddCircle.fourier k) (x : AddCircle T) = _
      rw [hfc' k, AddCircle.fourier_coe_apply, mul_comm]
      congr 2
      dsimp only [T]
      have hneT : (2 * π * (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π * (N : ℝ)) ≠ 0)
      push_cast; field_simp [hneT]
    have hgper_x : gper (x : AddCircle T) =
        (ϱ.toFun (x / (lam * Rb)) : ℂ) * φ (wienerLineEval u (x / lam)) := hgper_coe x hx_ico
    rw [← hgper_x, hval_x]
    -- Split `∑' k` into `|k/N| ≤ Λ₂` (`perLineToPer`) and `|k/N| > Λ₂` (`tail`)
    have hsum_head : Summable (fun k : ℤ =>
        Complex.exp (↑(x * (k : ℝ) / N) * I) *
          (if |(k : ℝ) / N| ≤ Λ₂ then φ (perLineCoeff ϱ Rb lam N u k) else 0)) := by
      refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
      have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (mem_perModeFinset_of_le hN hle)
      simp [hnot]
    have hsum_tl : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) * tail k) := by
      have h0 := (hsum_tail_j 0).1
      simp only [pow_zero, one_mul] at h0
      exact (h0.congr fun k => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]).of_norm
    have hsplit : (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * φ (perLineCoeff ϱ Rb lam N u k)) =
        (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) *
          (if |(k : ℝ) / N| ≤ Λ₂ then φ (perLineCoeff ϱ Rb lam N u k) else 0)) +
        ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * tail k := by
      rw [← hsum_head.tsum_add hsum_tl]
      refine tsum_congr fun k => ?_
      dsimp only [tail]
      by_cases hle : |(k : ℝ) / N| ≤ Λ₂
      · simp [hle, not_lt.2 hle]
      · simp [hle, lt_of_not_ge hle]
    rw [hsplit]
    congr 1
    -- Identify the head sum with `φ (wienerPerEval (perLineToPer ...) x)`
    unfold wienerPerEval
    have hsum_eval : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) •
        (perLineToPer ϱ Rb lam hN ρ Λ₂ u : ℤ → F) k) := by
      refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
      have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (mem_perModeFinset_of_le hN hle)
      rw [perLineToPer_apply, ite_eq_right (fun h => (hnot h).elim), smul_zero]
    rw [φ.map_tsum hsum_eval]
    refine tsum_congr fun k => ?_
    rw [φ.map_smul, smul_eq_mul, perLineToPer_apply]
    split_ifs <;> simp
  have hsub_on_half : ∀ x : ℝ, |x| ≤ lam * Rb / 2 →
      φ (wienerPerEval (perLineToPer ϱ Rb lam hN ρ Λ₂ u) x) - φ (wienerLineEval u (x / lam)) =
        -(∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * tail k) := by
    intro x hx
    have h1 := hpt_id x (by nlinarith [mul_pos hlam hRb])
    have hϱ1 : ϱ.toFun (x / (lam * Rb)) = 1 := ϱ.one _ (by
      rw [abs_div, abs_of_pos (by positivity : 0 < lam * Rb), div_le_iff₀ (by positivity)]
      linarith)
    rw [hϱ1, Complex.ofReal_one, one_mul] at h1
    linear_combination -h1
  refine ⟨fun j => (hsum_tail_j j).1, hsub_on_half, fun j x hx => ?_⟩
  -- Step 3: Differentiate the smooth Fourier series `- ∑' k, exp(i x k / N) * tail k`
  -- Realize it via `fourierIntegral_contDiff_and_bound` on discrete measure `count.map (k ↦ k / (2π N))`!
  let emb : ℤ → ℝ := fun k => (k : ℝ) / (2 * π * N)
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h => by
    dsimp only [emb] at h
    have hne : (2 * π * (N : ℝ)) ≠ 0 := by positivity
    have := congrArg (fun t => t * (2 * π * N)) h
    rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at this
    exact_mod_cast this
  have hemb_meas : MeasurableEmbedding emb :=
    ⟨hemb_inj, measurable_of_countable emb, fun s _ => (Set.to_countable s |>.image emb).measurableSet⟩
  let μ : Measure ℝ := Measure.count.map emb
  let g : ℝ → ℂ := fun w => if h : ∃ k : ℤ, emb k = w then -(tail (Classical.choose h)) else 0
  have hg_emb : ∀ k : ℤ, g (emb k) = -(tail k) := fun k => by
    have hex : ∃ n : ℤ, emb n = emb k := ⟨k, rfl⟩
    dsimp only [g]; simp only [hex, ↓reduceDIte]; rw [hemb_inj (Classical.choose_spec hex)]
  have hg_meas : AEStronglyMeasurable g μ :=
    hemb_meas.aestronglyMeasurable_map_iff.2 (by
      have hcomp : g ∘ emb = fun k => -(tail k) := funext hg_emb
      rw [hcomp]; exact StronglyMeasurable.of_discrete.aestronglyMeasurable)
  have hpoly_int : ∀ r : ℕ, Integrable (fun w : ℝ => (2 * π * ‖w‖) ^ r * ‖g w‖) μ ∧
      (∫ w : ℝ, (2 * π * ‖w‖) ^ r * ‖g w‖ ∂μ) = ∑' k : ℤ, |(k : ℝ) / N| ^ r * ‖tail k‖ := by
    intro r
    have hcomp_eq : (fun k : ℤ => (2 * π * ‖emb k‖) ^ r * ‖g (emb k)‖) =
        fun k : ℤ => |(k : ℝ) / N| ^ r * ‖tail k‖ := by
      ext k
      rw [hg_emb k, norm_neg, Real.norm_eq_abs]
      have harg : 2 * π * |emb k| = |(k : ℝ) / N| := by
        dsimp only [emb]
        rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hN_pos]
        field_simp [pi_pos.ne', hN_pos.ne']
      rw [harg]
    have hint_c : Integrable (fun k : ℤ => |(k : ℝ) / N| ^ r * ‖tail k‖) Measure.count :=
      integrable_count_iff.2 ((hsum_tail_j r).1.congr fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) r) (norm_nonneg _))])
    have hint_μ : Integrable (fun w : ℝ => (2 * π * ‖w‖) ^ r * ‖g w‖) μ :=
      hemb_meas.integrable_map_iff.2 (by rwa [Function.comp_def, hcomp_eq])
    refine ⟨hint_μ, ?_⟩
    rw [hemb_meas.integral_map]
    change (∫ k : ℤ, (2 * π * ‖emb k‖) ^ r * ‖g (emb k)‖ ∂Measure.count) = _
    rw [hcomp_eq, integral_count_eq_tsum hint_c]
  have hS := fourierIntegral_contDiff_and_bound (V := ℝ) (F := ℂ) (μ := μ) (g := g) (n := j)
    hg_meas (fun r _ => (hpoly_int r).1)
  -- Identify the Fourier integral with `-(∑' k, exp(i x k / N) * tail k)`
  let Ftail : ℝ → ℂ := fun t => ∫ w : ℝ, Complex.exp (↑(2 * π * ⟪t, w⟫) * I) • g w ∂μ
  have hFtail_eq : ∀ t : ℝ, Ftail t = -(∑' k : ℤ, Complex.exp (↑(t * (k : ℝ) / N) * I) * tail k) := by
    intro t
    dsimp only [Ftail]
    rw [hemb_meas.integral_map]
    have hint_t : Integrable (fun k : ℤ => Complex.exp (↑(2 * π * ⟪t, emb k⟫) * I) • g (emb k)) Measure.count := by
      have h0 := (hsum_tail_j 0).1
      simp only [pow_zero, one_mul] at h0
      exact integrable_count_iff.2 (h0.congr fun k => by
        rw [hg_emb k, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg])
    rw [integral_count_eq_tsum hint_t, ← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [hg_emb k, smul_neg, smul_eq_mul]
    congr 2
    dsimp only [emb]
    have hinner_t : ⟪t, (k : ℝ) / (2 * π * N)⟫ = t * ((k : ℝ) / (2 * π * N)) := by
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner_t]
    congr 2
    field_simp [pi_pos.ne', hN_pos.ne']
  have heqOn : Set.EqOn
      (fun t : ℝ => φ (wienerPerEval (perLineToPer ϱ Rb lam hN ρ Λ₂ u) t) - φ (wienerLineEval u (t / lam)))
      Ftail (Set.Icc (-(lam * Rb / 2)) (lam * Rb / 2)) := by
    intro t ht
    dsimp only
    rw [hsub_on_half t (abs_le.2 ht), hFtail_eq t]
  have hx_mem : x ∈ Set.Icc (-(lam * Rb / 2)) (lam * Rb / 2) := abs_le.1 hx
  have hud : UniqueDiffOn ℝ (Set.Icc (-(lam * Rb / 2)) (lam * Rb / 2)) :=
    uniqueDiffOn_Icc (by linarith [mul_pos hlam hRb])
  rw [iteratedDerivWithin_congr heqOn hx_mem,
    iteratedDerivWithin_eq_iteratedDeriv hud hS.1.contDiffAt hx_mem,
    iteratedDeriv_eq_iteratedFDeriv]
  have hle_op : ‖iteratedFDeriv ℝ j Ftail x (fun _ => (1 : ℝ))‖ ≤ ‖iteratedFDeriv ℝ j Ftail x‖ := by
    simpa using ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ j Ftail x) (fun _ => (1 : ℝ))
  exact hle_op.trans (((hS.2 j le_rfl x).2).trans ((hpoly_int j).2.le.trans (hsum_tail_j j).2))

end PerLineToPer

/-! ### 3. Late periodic field `perField2D` and vertical-Fourier composition `fieldCompPer` -/

section LateFieldPer

private lemma cont_uncurry2_per {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {G : β × γ → δ} (hG : Continuous G)
    {a : α → β} (ha : Continuous a) {b : α → γ} (hb : Continuous b) :
    Continuous (fun x => G (a x, b x)) :=
  hG.comp (ha.prodMk hb)

private lemma contOn_comp_const_pair {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set (α × β)} {G : α × β → γ} (hG : ContinuousOn G s)
    (a : α) {b : ℝ → β} (hb : Continuous b) (hmem : ∀ x, (a, b x) ∈ s) :
    Continuous (fun x => G (a, b x)) :=
  hG.comp_continuous (continuous_const.prodMk hb) hmem

/-- Scalar horizontal-frequency slice `ξ ↦ 1_{|ξ| ≤ Λ₀} 𝓕(cutField2D ϱ Rb f)(ξ, η)`
in `WienerLine 0 ℂ`. -/
def scalarSliceLine (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (_hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    WienerLine 0 ℂ :=
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  let g : ℝ → ℂ := (Set.Icc (-Λ₀) Λ₀).indicator (fun ξ => Fhat (e2ProdCLE.symm (ξ, η)))
  have hcont_inner : Continuous (fun ξ : ℝ => Fhat (e2ProdCLE.symm (ξ, η))) :=
    hFhat_cont.comp (e2ProdCLE.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hmeas : AEStronglyMeasurable g volume :=
    hcont_inner.aestronglyMeasurable.indicator measurableSet_Icc
  have hint : Integrable (fun ξ : ℝ => exp (0 * |ξ|) * ‖g ξ‖) volume := by
    simp only [zero_mul, exp_zero, one_mul]
    have heq : (fun ξ : ℝ => ‖g ξ‖) =
        (Set.Icc (-Λ₀) Λ₀).indicator (fun ξ => ‖Fhat (e2ProdCLE.symm (ξ, η))‖) := by
      ext ξ; by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [g, hξ]
    rw [heq]
    exact (integrable_indicator_iff measurableSet_Icc).2 hcont_inner.norm.continuousOn.integrableOn_Icc
  wienerLineOf g hmeas hint

lemma scalarSliceLine_ae_eq (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    ∀ᵐ ξ ∂volume, (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ =
      (Set.Icc (-Λ₀) Λ₀).indicator
        (fun ξ => 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (e2ProdCLE.symm (ξ, η))) ξ := by
  unfold scalarSliceLine
  exact wienerLineOf_coeFn_ae _ _

lemma scalarSliceLine_hasFreqSupport (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    HasFreqSupportLine Λ₀ (scalarSliceLine ϱ hRb hΛ₀ hf η) := by
  filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η] with ξ hξ hgt
  rw [hξ, Set.indicator_of_notMem (fun hm => not_le.2 hgt (abs_le.2 hm))]

lemma scalarSliceLine_norm_eq (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (η : ℝ) :
    ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ =
      ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (e2ProdCLE.symm (ξ, η))‖ := by
  rw [wienerLine_norm_eq]
  simp only [zero_mul, exp_zero, one_mul]
  have h1 : (∫ ξ : ℝ, ‖(scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ‖) =
      ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
        (fun ξ => ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (e2ProdCLE.symm (ξ, η))‖) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η] with ξ hξ
    rw [hξ]; by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [hm]
  rw [h1, integral_indicator measurableSet_Icc]

lemma scalarSliceLine_continuous_eta (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    Continuous (fun η : ℝ => scalarSliceLine ϱ hRb hΛ₀ hf η) := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let Kset : Set (ℝ × ℝ) := Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (η₀ - 1) (η₀ + 1)
  have hK_comp : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hΦ_unif : UniformContinuousOn (fun q : ℝ × ℝ => Fhat (e2ProdCLE.symm q)) Kset :=
    hK_comp.uniformContinuousOn_of_continuous (hFhat_cont.comp e2ProdCLE.symm.continuous).continuousOn
  set W : ℝ := 2 * Λ₀ + 1
  have hW_pos : 0 < W := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 hΦ_unif (ε / (2 * W)) (by positivity)
  have hopen : IsOpen {η : ℝ | |η - η₀| < min 1 δ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds (by simp [hδ_pos])] with η hη
  have hη1 : |η - η₀| ≤ 1 := (lt_of_lt_of_le hη (min_le_left _ _)).le
  have hηδ : |η - η₀| < δ := lt_of_lt_of_le hη (min_le_right _ _)
  rw [dist_eq_norm, wienerLine_norm_eq]
  simp only [zero_mul, exp_zero, one_mul]
  have hdiff : (∫ ξ : ℝ, ‖((scalarSliceLine ϱ hRb hΛ₀ hf η - scalarSliceLine ϱ hRb hΛ₀ hf η₀ :
        WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) =
      ∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η)) - Fhat (e2ProdCLE.symm (ξ, η₀))‖ := by
    have h1 : (∫ ξ : ℝ, ‖((scalarSliceLine ϱ hRb hΛ₀ hf η - scalarSliceLine ϱ hRb hΛ₀ hf η₀ :
          WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) =
        ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
          (fun ξ => ‖Fhat (e2ProdCLE.symm (ξ, η)) - Fhat (e2ProdCLE.symm (ξ, η₀))‖) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_lineWeight_iff _).1
          (Lp.coeFn_sub (scalarSliceLine ϱ hRb hΛ₀ hf η) (scalarSliceLine ϱ hRb hΛ₀ hf η₀)),
        scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η, scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η₀] with ξ hs ha hb
      rw [hs, Pi.sub_apply, ha, hb]
      by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [hm, Fhat]
    rw [h1, integral_indicator measurableSet_Icc]
  rw [hdiff]
  have hpt : ∀ ξ ∈ Set.Icc (-Λ₀) Λ₀,
      ‖‖Fhat (e2ProdCLE.symm (ξ, η)) - Fhat (e2ProdCLE.symm (ξ, η₀))‖‖ ≤ ε / (2 * W) := fun ξ hξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hdist : dist (ξ, η) (ξ, η₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa using hδ_pos, by simpa [Real.dist_eq] using hηδ⟩
    have hm1 : (ξ, η) ∈ Kset := ⟨hξ, by rw [Set.mem_Icc]; rw [abs_le] at hη1; constructor <;> linarith⟩
    have hm0 : (ξ, η₀) ∈ Kset := ⟨hξ, by simp⟩
    exact (by simpa [dist_eq_norm] using hδ (ξ, η) hm1 (ξ, η₀) hm0 hdist : _ < _).le
  have hvol : volume.real (Set.Icc (-Λ₀) Λ₀) = 2 * Λ₀ := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  calc (∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η)) - Fhat (e2ProdCLE.symm (ξ, η₀))‖)
      ≤ ‖∫ ξ in Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm (ξ, η)) - Fhat (e2ProdCLE.symm (ξ, η₀))‖‖ := le_abs_self _
    _ ≤ (ε / (2 * W)) * volume.real (Set.Icc (-Λ₀) Λ₀) := norm_setIntegral_le_of_norm_le_const (by simp) hpt
    _ = (2 * Λ₀) * (ε / (2 * W)) := by rw [hvol]; ring
    _ ≤ W * (ε / (2 * W)) := by gcongr; dsimp only [W]; linarith
    _ = ε / 2 := by field_simp [hW_pos.ne']
    _ < ε := by linarith

lemma scalarSliceLine_sub_f (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb))) (η : ℝ) :
    scalarSliceLine ϱ hRb hΛ₀ hf₁ η - scalarSliceLine ϱ hRb hΛ₀ hf₂ η =
      scalarSliceLine ϱ hRb hΛ₀ (hf₁.sub hf₂) η := by
  have hint1 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₁).ofReal
  have hint2 : Integrable (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) volume :=
    (cutField2D_integrable ϱ hRb hf₂).ofReal
  have hfhat_sub : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) w =
      𝓕 (fun u : E2 => (cutField2D ϱ Rb f₁ u : ℂ)) w -
        𝓕 (fun u : E2 => (cutField2D ϱ Rb f₂ u : ℂ)) w := fun w => by
    have hfun : (fun u : E2 => (cutField2D ϱ Rb (fun q => f₁ q - f₂ q) u : ℂ)) =
        (fun u => (cutField2D ϱ Rb f₁ u : ℂ)) - (fun u => (cutField2D ϱ Rb f₂ u : ℂ)) := by
      ext u; simp [cutField2D_sub]
    rw [hfun]
    simp only [Real.fourier_eq', Pi.sub_apply, smul_sub]
    have hcont_exp : Continuous (fun u : E2 => Complex.exp (↑(-2 * π * ⟪u, w⟫) * I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    exact integral_sub
      (hint1.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint1.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
      (hint2.norm.mono' (hcont_exp.aestronglyMeasurable.smul hint2.aestronglyMeasurable)
        (ae_of_all _ fun u => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [(ae_lineWeight_iff _).1
      (Lp.coeFn_sub (scalarSliceLine ϱ hRb hΛ₀ hf₁ η) (scalarSliceLine ϱ hRb hΛ₀ hf₂ η)),
    scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf₁ η,
    scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf₂ η,
    scalarSliceLine_ae_eq ϱ hRb hΛ₀ (hf₁.sub hf₂) η] with ξ hs h1 h2 h12
  rw [hs, Pi.sub_apply, h1, h2, h12]
  by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀
  · simp only [Set.indicator_of_mem hm]
    exact (hfhat_sub (e2ProdCLE.symm (ξ, η))).symm
  · simp [hm]

/-- Periodized scalar horizontal slice `perLineToPer` applied to `scalarSliceLine` at frequency `η`. -/
def perFieldSlice (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) {N : ℕ} (hN : 0 < N) (ρ Λ₂ : ℝ) (η : ℝ) : WienerPer N ρ ℂ :=
  perLineToPer ϱ Rb lam hN ρ Λ₂ (scalarSliceLine ϱ hRb hΛ₀ hf η)

/-- **Late periodized scalar field `perField2D`** (`sqg.tex` l.2345–2350):
`2πN`-periodic in `x`, `C^∞` on `ℝ × ℝ`, odd if `f` is odd, and matching `truncField2D ϱ Rb Λ₀ f (X, Y)`
exponentially closely at `(x, y) = (lam * X, Y)` on `|X|, |Y| ≤ Rb / 2`. -/
def perField2D (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) {N : ℕ} (hN : 0 < N) (Λ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ η in Set.Icc (-Λ₀) Λ₀,
    Complex.exp (↑(2 * π * p.2 * η) * I) *
      wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) p.1).re

/-- Exact finite-sum Fourier representation of `perField2D` on `perModeFinset N Λ₂`. -/
lemma perField2D_eq_sum (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) {N : ℕ} (hN : 0 < N) (Λ₂ : ℝ) (p : ℝ × ℝ) :
    perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ p =
      (∑ k ∈ (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂),
        Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
          ∫ η in Set.Icc (-Λ₀) Λ₀,
            Complex.exp (↑(2 * π * p.2 * η) * I) *
              perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k).re := by
  let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
  unfold perField2D
  congr 1
  have hterm_cont : ∀ k : ℤ, Continuous (fun η : ℝ =>
      Complex.exp (↑(2 * π * p.2 * η) * I) *
        (Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
          perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k)) := fun k => by
    have hcoeff : Continuous (fun η : ℝ => perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k) := by
      have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
        -- `perLineCoeff` is a bounded linear map of `u` (continuous by norm bound)
        have hlin : ∀ u v : WienerLine 0 ℂ,
            ‖perLineCoeff ϱ Rb lam N u k - perLineCoeff ϱ Rb lam N v k‖ ≤
              (2 * |lam * Rb / (2 * π * N)|) * ‖u - v‖ := fun u v => by
          rw [← perLineCoeff_sub]
          unfold perLineCoeff
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have hu_norm : Integrable (fun ξ : ℝ => ‖((u - v : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) volume := by
            simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight (u - v)).2
          have hnorm_u : (∫ ξ : ℝ, ‖((u - v : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) = ‖u - v‖ := by
            rw [wienerLine_norm_eq]; simp only [zero_mul, exp_zero, one_mul]
          have hint_le : ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
              ((u - v : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖ ≤ 2 * ‖u - v‖ := by
            refine (norm_integral_le_integral_norm _).trans ?_
            calc _ ≤ ∫ ξ : ℝ, 2 * ‖((u - v : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖ :=
                  integral_mono (perLineCoeff_integrable ϱ Rb lam N (u - v) k).norm (hu_norm.const_mul 2) fun ξ => by
                    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)
              _ = 2 * ‖u - v‖ := by rw [integral_const_mul, hnorm_u]
          calc |lam * Rb / (2 * π * N)| * _ ≤ |lam * Rb / (2 * π * N)| * (2 * ‖u - v‖) :=
                mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
            _ = (2 * |lam * Rb / (2 * π * N)|) * ‖u - v‖ := by ring
        rw [Metric.continuous_iff]
        intro u ε hε
        refine ⟨ε / (2 * |lam * Rb / (2 * π * N)| + 1), by positivity, fun v hv => ?_⟩
        rw [dist_eq_norm] at hv ⊢
        calc ‖perLineCoeff ϱ Rb lam N v k - perLineCoeff ϱ Rb lam N u k‖
            ≤ (2 * |lam * Rb / (2 * π * N)|) * ‖v - u‖ := hlin v u
          _ ≤ (2 * |lam * Rb / (2 * π * N)| + 1) * ‖v - u‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (2 * |lam * Rb / (2 * π * N)| + 1) * (ε / (2 * |lam * Rb / (2 * π * N)| + 1)) :=
              mul_lt_mul_of_pos_left hv (by positivity)
          _ = ε := by field_simp [show (2 * |lam * Rb / (2 * π * N)| + 1) ≠ 0 by positivity]
      exact hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).mul (continuous_const.mul hcoeff)
  have heq_in : ∀ η : ℝ,
      Complex.exp (↑(2 * π * p.2 * η) * I) *
        wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) p.1 =
      ∑ k ∈ S, Complex.exp (↑(2 * π * p.2 * η) * I) *
        (Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
          perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k) := by
    intro η
    unfold wienerPerEval perFieldSlice
    have hzero : ∀ k : ℤ, k ∉ S →
        Complex.exp (↑(p.1 * (k : ℝ) / N) * I) •
          (perLineToPer ϱ Rb lam hN 0 Λ₂ (scalarSliceLine ϱ hRb hΛ₀ hf η) : ℤ → ℂ) k = 0 := by
      intro k hk
      have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (Finset.mem_filter.2 ⟨mem_perModeFinset_of_le hN hle, hle⟩)
      rw [perLineToPer_apply, ite_eq_right (fun h => (hnot h).elim), smul_zero]
    rw [tsum_eq_sum hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle := (Finset.mem_filter.1 hk).2
    rw [perLineToPer_apply, smul_eq_mul]; simp only [hle, ↓reduceIte]
  simp_rw [heq_in]
  rw [integral_finset_sum_aux S fun k _ => (hterm_cont k).continuousOn.integrableOn_Icc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => by ring

/-- `perField2D` is `C^∞`, `2πN`-periodic in `x`, and odd when `f` is odd, with explicit global `C^k` bound. -/
theorem perField2D_smooth_per_odd_and_cm (ϱ : GevreyBump) {Rb Λ₀ lam : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    ContDiff ℝ ∞ (perField2D ϱ hRb hΛ₀ hf lam hN Λ₂) ∧
    (∀ q : ℝ × ℝ, perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ (q.1 + 2 * π * (N : ℝ), q.2) =
      perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ q) ∧
    ((∀ p ∈ sqrSet (2 * Rb), f (-p) = -f p) →
      ∀ p : ℝ × ℝ, perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ (-p) = -perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ p) ∧
    (∀ (k : ℕ) (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ k (perField2D ϱ hRb hΛ₀ hf lam hN Λ₂) p‖ ≤
        (√2) ^ k * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * (Λ₂ + 2 * π * Λ₀) ^ k *
          ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  -- Express `perField2D` as `Re` of a finite sum of 2D Fourier integrals on `E2`!
  -- Specifically, for each `k ∈ S`, define the measure `μ_k = (volume.restrict (Icc (-Λ₀) Λ₀)).map (η ↦ e2ProdCLE.symm (k/(2πN), η))`!
  -- Even simpler: direct 1D/2D `fourierIntegral_contDiff_and_bound` on `ℝ × ℝ` via `e2ProdCLE.symm`!
  let embK : ℤ → ℝ → E2 := fun k η => e2ProdCLE.symm ((k : ℝ) / (2 * π * N), η)
  let cK : ℤ → ℝ → ℂ := fun k η => perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k
  have hcK_cont : ∀ k : ℤ, Continuous (cK k) := fun k => by
    have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
      rw [Metric.continuous_iff]
      intro u ε hε
      set K := (lam * Rb / (π * N))
      have hK_pos : 0 < K := by positivity
      refine ⟨ε / K, by positivity, fun v hv => ?_⟩
      rw [dist_eq_norm] at hv ⊢
      rw [← perLineCoeff_sub]
      calc ‖perLineCoeff ϱ Rb lam N (v - u) k‖ ≤ K * ‖v - u‖ := perLineCoeff_norm_le ϱ hRb hlam hN (v - u) k
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK_pos
        _ = ε := by field_simp [hK_pos.ne']
    exact hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)
  have hmode_cd : ∀ k ∈ S, ∀ m : ℕ,
      ContDiff ℝ m (fun p : ℝ × ℝ => Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * p.2 * η) * I) * cK k η) ∧
      ∀ (r : ℕ), r ≤ m → ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ r (fun p : ℝ × ℝ => Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
            ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * p.2 * η) * I) * cK k η) p‖ ≤
          (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖cK k η‖ := by
    intro k hk m
    have hk_le : |(k : ℝ) / N| ≤ Λ₂ := (Finset.mem_filter.1 hk).2
    have hemb_inj : Function.Injective (embK k) := fun η₁ η₂ h => by
      have := congrArg (fun v : E2 => v 1) h; exact this
    have hemb_meas : MeasurableEmbedding (embK k) :=
      (e2ProdCLE.symm.toHomeomorph.measurableEmbedding).comp
        (MeasurableEmbedding.prodMk_left ((k : ℝ) / (2 * π * (N : ℝ))) MeasurableEmbedding.id)
    let μk : Measure E2 := (volume.restrict (Set.Icc (-Λ₀) Λ₀)).map (embK k)
    let gk : E2 → ℂ := fun w => cK k (w 1)
    have hgk_meas : AEStronglyMeasurable gk μk :=
      ((hcK_cont k).comp (e2Coord 1).continuous).aestronglyMeasurable
    have hpoly : ∀ r : ℕ, Integrable (fun w : E2 => (2 * π * ‖w‖) ^ r * ‖gk w‖) μk ∧
        (∫ w : E2, (2 * π * ‖w‖) ^ r * ‖gk w‖ ∂μk) ≤
          (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖cK k η‖ := by
      intro r
      have hcont_c : Continuous (fun η : ℝ => (2 * π * ‖embK k η‖) ^ r * ‖gk (embK k η)‖) :=
        ((continuous_const.mul (e2ProdCLE.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).norm).pow r).mul (hcK_cont k).norm
      have hint_Icc : IntegrableOn (fun η : ℝ => (2 * π * ‖embK k η‖) ^ r * ‖gk (embK k η)‖)
          (Set.Icc (-Λ₀) Λ₀) volume := hcont_c.continuousOn.integrableOn_Icc
      have hint_μ : Integrable (fun w : E2 => (2 * π * ‖w‖) ^ r * ‖gk w‖) μk :=
        hemb_meas.integrable_map_iff.2 hint_Icc
      refine ⟨hint_μ, ?_⟩
      rw [hemb_meas.integral_map]
      have hint_cK : IntegrableOn (fun η : ℝ => ‖cK k η‖) (Set.Icc (-Λ₀) Λ₀) volume :=
        (hcK_cont k).norm.continuousOn.integrableOn_Icc
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_Icc (hint_cK.const_mul _) measurableSet_Icc fun η hη => ?_
      have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
      have hw_norm : 2 * π * ‖embK k η‖ ≤ Λ₂ + 2 * π * Λ₀ := by
        have hle : ‖embK k η‖ ≤ |(k : ℝ) / (2 * π * N)| + |η| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          change √(‖(k : ℝ) / (2 * π * N)‖ ^ 2 + ‖η‖ ^ 2) ≤ _
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have hsq : |(k : ℝ) / (2 * π * N)| ^ 2 + |η| ^ 2 ≤ (|(k : ℝ) / (2 * π * N)| + |η|) ^ 2 := by
            nlinarith [abs_nonneg ((k : ℝ) / (2 * π * N)), abs_nonneg η]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have h1 : 2 * π * |(k : ℝ) / (2 * π * N)| = |(k : ℝ) / N| := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hN_pos]
          field_simp [pi_pos.ne', hN_pos.ne']
        nlinarith [pi_pos]
      have hpow : (2 * π * ‖embK k η‖) ^ r ≤ (Λ₂ + 2 * π * Λ₀) ^ r :=
        pow_le_pow_left₀ (by positivity) hw_norm r
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    have hSk := fourierIntegral_contDiff_and_bound (V := E2) (F := ℂ) (μ := μk) (g := gk) (n := m)
      hgk_meas (fun r _ => (hpoly r).1)
    have hfun_eq : (fun p : ℝ × ℝ => Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * p.2 * η) * I) * cK k η) =
        (fun x : E2 => ∫ w : E2, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • gk w ∂μk) ∘
          (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) := by
      ext p
      dsimp only [Function.comp_apply]
      rw [hemb_meas.integral_map, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
      have hgk_at : gk (embK k η) = cK k η := rfl
      rw [hgk_at, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      have hinner : ⟪(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) p, embK k η⟫ = p.1 * ((k : ℝ) / (2 * π * N)) + p.2 * η := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        change star ((k : ℝ) / (2 * π * N)) * p.1 + star η * p.2 = _
        simp only [star_trivial]; ring
      rw [hinner]
      have hr : p.1 * (k : ℝ) / N + 2 * π * p.2 * η = 2 * π * (p.1 * ((k : ℝ) / (2 * π * N)) + p.2 * η) := by
        field_simp [pi_pos.ne', hN_pos.ne']
      rw [← hr]; push_cast; ring
    refine ⟨by rw [hfun_eq]; exact hSk.1.comp e2ProdCLE.symm.contDiff, fun r hr p => ?_⟩
    rw [hfun_eq, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right hSk.1 p (by exact_mod_cast hr)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le r
    calc ‖iteratedFDeriv ℝ r _ (e2ProdCLE.symm p)‖ * ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖
        ≤ (∫ w : E2, (2 * π * ‖w‖) ^ r * ‖gk w‖ ∂μk) * (√2) ^ r :=
          mul_le_mul (hSk.2 r hr _).2 hprod (by positivity) (integral_nonneg fun _ => by positivity)
      _ ≤ ((Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖cK k η‖) * (√2) ^ r :=
          mul_le_mul_of_nonneg_right (hpoly r).2 (by positivity)
      _ = (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖cK k η‖ := by ring
  have hsum_cd : ∀ m : ℕ,
      ContDiff ℝ m (fun p : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * p.2 * η) * I) * cK k η) := fun m =>
    ContDiff.sum fun k hk => (hmode_cd k hk m).1
  have hper_eq_re : perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ =
      Complex.reCLM ∘ (fun p : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(p.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * p.2 * η) * I) * cK k η) := by
    ext p; exact perField2D_eq_sum ϱ hRb hΛ₀ hf lam hN Λ₂ p
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Smoothness
    rw [hper_eq_re]
    exact contDiff_infty.2 fun m => Complex.reCLM.contDiff.comp (hsum_cd m)
  · -- `2πN`-periodicity
    intro q
    unfold perField2D
    refine congrArg Complex.re ?_
    refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
    rw [wienerPerEval_periodic hN]
  · -- Oddness when `f` is odd
    intro hodd p
    unfold perField2D
    rw [← Complex.neg_re, ← integral_neg]
    congr 1
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Icc (-Λ₀) Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀)) := by
      have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (-Λ₀) Λ₀ = Set.Icc (-Λ₀) Λ₀ := by
        ext η; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg_apply]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      conv_lhs => rw [← hpre]
      exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
    rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun η : ℝ => -(Complex.exp (↑(2 * π * p.2 * η) * I) *
        wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) p.1))]
    refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
    have hFhat_odd : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (-w) =
        -𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w := fun w => by
      have h1 := fourier2D_odd_imag (cutField2D_odd ϱ Rb hodd) w
      have h2 := fourier2D_real_conj (cutField2D ϱ Rb f) w
      rw [h2]; exact Complex.ext (by simp [h1]) (by simp)
    have heval_odd : wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ (-η)) (-p.1) =
        -wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) p.1 := by
      unfold wienerPerEval
      rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun k => ?_
      simp only [Equiv.neg_apply, perFieldSlice, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
      have harg : (-p.1) * -((k : ℝ) / N) = p.1 * (k : ℝ) / N := by ring
      rw [show (-p.1) * -(k : ℝ) / N = p.1 * (k : ℝ) / N by ring]
      split_ifs with hle
      · rw [smul_eq_mul, smul_eq_mul, ← mul_neg]
        congr 1
        unfold perLineCoeff
        rw [← smul_neg]
        congr 1
        rw [← integral_neg]
        have hmpR : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
          Measure.measurePreserving_neg volume
        rw [← hmpR.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun ξ : ℝ => -(bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
            (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ))]
        refine integral_congr_ae ?_
        filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf (-η),
          hmpR.quasiMeasurePreserving.ae (scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η)] with ξ h1 h2
        simp only [MeasurableEquiv.neg_apply] at h2 ⊢
        rw [h1, h2]
        by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
        · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξn, smul_eq_mul, smul_eq_mul]
          rw [Int.cast_neg, show Rb * (lam * -(k : ℝ) / (2 * π * N) - ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - -ξ)) by ring,
            bumpHat_even]
          have hsw : e2ProdCLE.symm (ξ, -η) = -(e2ProdCLE.symm (-ξ, η)) := by
            rw [e2ProdCLE_symm_neg_swap, neg_neg]
          rw [hsw, hFhat_odd]; ring
        · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξn]; simp
      · simp
    change Complex.exp (↑(2 * π * (-p.2) * η) * I) *
        wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) (-p.1) =
      -(Complex.exp (↑(2 * π * p.2 * (-η)) * I) *
        wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ (-η)) p.1)
    have hneg_ev : wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) (-p.1) =
        -wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ (-η)) p.1 := by
      unfold wienerPerEval
      rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun k => ?_
      simp only [Equiv.neg_apply, perFieldSlice, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
      rw [show (-p.1) * -(k : ℝ) / N = p.1 * (k : ℝ) / N by ring]
      split_ifs with hle
      · rw [smul_eq_mul, smul_eq_mul, ← mul_neg]
        congr 1; unfold perLineCoeff; rw [← smul_neg]; congr 1; rw [← integral_neg]
        have hmpR : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
          Measure.measurePreserving_neg volume
        rw [← hmpR.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun ξ : ℝ => -(bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
            (scalarSliceLine ϱ hRb hΛ₀ hf (-η) : ℝ → ℂ) ξ))]
        refine integral_congr_ae ?_
        filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η,
          hmpR.quasiMeasurePreserving.ae (scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf (-η))] with ξ h1 h2
        simp only [MeasurableEquiv.neg_apply] at h2 ⊢
        rw [h1, h2]
        by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
        · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
          rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξn, smul_eq_mul, smul_eq_mul]
          rw [Int.cast_neg, show Rb * (lam * -(k : ℝ) / (2 * π * N) - ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - -ξ)) by ring,
            bumpHat_even]
          have hsw : e2ProdCLE.symm (ξ, η) = -(e2ProdCLE.symm (-ξ, -η)) := by
            ext j; fin_cases j <;> change _ = -_ <;> simp [e2ProdCLE_symm_eq, e2ProdEquiv]
          rw [hsw, hFhat_odd]; ring
        · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξn]; simp
      · simp
    rw [hneg_ev, show (2 * π * (-p.2) * η : ℝ) = 2 * π * p.2 * (-η) by ring]
    ring
  · -- Global `C^k` bound
    intro r p
    rw [hper_eq_re, Complex.reCLM.iteratedFDeriv_comp_left (hsum_cd r).contDiffAt le_rfl]
    have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right hnorm_re (norm_nonneg _)).trans ?_
    rw [one_mul]
    -- Bound `iteratedFDeriv` of finite sum by sum of norms
    have hsum_fderiv : iteratedFDeriv ℝ r
        (fun q : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
          ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p =
        ∑ k ∈ S, iteratedFDeriv ℝ r
          (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
            ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p := by
      have hgen : ∀ (T : Finset ℤ), (∀ k ∈ T, ContDiffAt ℝ r
          (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
            ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p) →
          iteratedFDeriv ℝ r
            (fun q : ℝ × ℝ => ∑ k ∈ T, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p =
          ∑ k ∈ T, iteratedFDeriv ℝ r
            (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hcd_T
          have ha_cd := hcd_T a (Finset.mem_insert_self a s)
          have hs_cd : ContDiffAt ℝ r (fun q : ℝ × ℝ => ∑ k ∈ s,
              Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
                ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) p :=
            ContDiffAt.sum fun k hk => hcd_T k (Finset.mem_insert_of_mem hk)
          have hfun : (fun q : ℝ × ℝ => ∑ k ∈ insert a s,
              Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
                ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) =
              (fun q => Complex.exp (↑(q.1 * (a : ℝ) / N) * I) *
                ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK a η) +
              (fun q => ∑ k ∈ s, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
                ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * cK k η) := by
            ext q; exact Finset.sum_insert ha
          rw [hfun, iteratedFDeriv_add_apply ha_cd hs_cd, Finset.sum_insert ha,
            ih (fun k hk => hcd_T k (Finset.mem_insert_of_mem hk))]
      exact hgen S fun k hk => (hmode_cd k hk r).1.contDiffAt
    rw [hsum_fderiv]
    -- Fubini for `∫ η, ‖scalarSliceLine η‖ = ∫_{freqBox2D Λ₀} ‖Fhat‖`
    have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) =
        ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
      simp_rw [scalarSliceLine_norm_eq]
      have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
          (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
        (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
          ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
      have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
          (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
        rw [freqBox2D_eq_preimage]
        exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
      have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
          ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
        have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
          ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
        rw [heq]; exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
      rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
    have hmode_int : ∀ k ∈ S, (∫ η in Set.Icc (-Λ₀) Λ₀, ‖cK k η‖) ≤
        (lam * Rb / (π * N)) * ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := fun k _ => by
      rw [← hfub, ← integral_const_mul]
      refine setIntegral_mono_on (hcK_cont k).norm.continuousOn.integrableOn_Icc
        ((scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf).norm.continuousOn.integrableOn_Icc.const_mul _)
        measurableSet_Icc fun η _ => perLineCoeff_norm_le ϱ hRb hlam hN _ k
    calc ‖∑ k ∈ S, iteratedFDeriv ℝ r _ p‖
        ≤ ∑ k ∈ S, ‖iteratedFDeriv ℝ r _ p‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S, (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r *
            ((lam * Rb / (π * N)) * ∫ w in freqBox2D Λ₀, ‖Fhat w‖) :=
          Finset.sum_le_sum fun k hk =>
            ((hmode_cd k hk r).2 r le_rfl p).trans
              (mul_le_mul_of_nonneg_left (hmode_int k hk) (by positivity))
      _ = (S.card : ℝ) * ((√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r *
            ((lam * Rb / (π * N)) * ∫ w in freqBox2D Λ₀, ‖Fhat w‖)) := by simp
      _ ≤ (2 * (N : ℝ) * Λ₂ + 1) * ((√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r *
            ((lam * Rb / (π * N)) * ∫ w in freqBox2D Λ₀, ‖Fhat w‖)) :=
          mul_le_mul_of_nonneg_right (card_perMode_le hN hΛ₂) (by
            have : 0 ≤ ∫ w in freqBox2D Λ₀, ‖Fhat w‖ :=
              setIntegral_nonneg (measurableSet_freqBox2D Λ₀) fun _ _ => norm_nonneg _
            positivity)
      _ = (√2) ^ r * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * (Λ₂ + 2 * π * Λ₀) ^ r *
            ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
          field_simp [hN_pos.ne', pi_pos.ne']

set_option maxHeartbeats 400000 in
/-- **Matching bound `perField2D(lam * X, Y) - truncField2D(X, Y)` on `sqrSet (Rb / 2)`**
(combining with `truncField2D_gevrey_cm_and_err` immediately proves `SlowB5.latefield`!). -/
theorem perField2D_match_trunc (ϱ : GevreyBump) {Cϱ Rb Λ₀ lam Λ₂ : ℝ} {N : ℕ}
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hlam : 0 < lam) (hN : 0 < N)
    (hfit : lam * Rb < π * N) (hΛ₂ : 0 < Λ₂)
    (hsep : 2 * Λ₀ ≤ lam * Λ₂ / (2 * π))
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) (r : ℕ) :
    let α : ℝ := (2 / exp 1) * √(Rb * lam / (2 * Cϱ))
    ∀ p ∈ sqrSet (Rb / 2),
      ‖iteratedFDerivWithin ℝ r
          (fun z : ℝ × ℝ => perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ (lam * z.1, z.2) -
            truncField2D ϱ Rb Λ₀ f z)
          (sqrSet (Rb / 2)) p‖ ≤
        (√2) ^ r * (8 * Cϱ ^ 2 * exp 4 / π) *
          (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (r - j) *
            ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) *
          (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) *
          exp (-(α / 4) * √Λ₂) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  intro α p hp
  have hα_pos : 0 < α := by positivity
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  -- For each `η ∈ [-Λ₀, Λ₀]`, let `tailCoeff η k := if Λ₂ < |k/N| then perLineCoeff ... (scalarSliceLine η) k else 0`.
  -- By `perLineToPer_match_iteratedDeriv` (with `φ = id : ℂ →L[ℂ] ℂ`), on `|X| ≤ Rb / 2`:
  -- `perField2D(lam * X, Y) - truncField2D(X, Y) = Re (∫_{η ∈ [-Λ₀, Λ₀]} exp(2πi Y η) * (-∑' k, exp(i lam X k/N) * tailCoeff η k) dη)`.
  -- Realize this as `Re` of a single 2D Fourier integral on `E2` against the product measure `μ = (count.map emb) × (volume.restrict Icc)`!
  let tailC : ℤ × ℝ → ℂ := fun q =>
    if Λ₂ < |(q.1 : ℝ) / N| then -perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf q.2) q.1 else 0
  let emb2 : ℤ × ℝ → E2 := fun q => e2ProdCLE.symm (lam * (q.1 : ℝ) / (2 * π * N), q.2)
  have hemb2_inj : Function.Injective emb2 := fun ⟨k₁, η₁⟩ ⟨k₂, η₂⟩ h => by
    have h0 : lam * (k₁ : ℝ) / (2 * π * N) = lam * (k₂ : ℝ) / (2 * π * N) := congrArg (fun v : E2 => v 0) h
    have h1 : η₁ = η₂ := congrArg (fun v : E2 => v 1) h
    have hne : lam / (2 * π * N) ≠ 0 := by positivity
    have hk : (k₁ : ℝ) = (k₂ : ℝ) := by
      have : (lam / (2 * π * N)) * (k₁ : ℝ) = (lam / (2 * π * N)) * (k₂ : ℝ) := by
        simpa [div_mul_eq_mul_div] using h0
      exact mul_left_cancel₀ hne this
    exact Prod.ext (by exact_mod_cast hk) h1
  have hemb2_meas : MeasurableEmbedding emb2 := by
    have h1 : MeasurableEmbedding (fun k : ℤ => lam * (k : ℝ) / (2 * π * N)) :=
      ⟨fun k₁ k₂ h => by
        have hne : lam / (2 * π * N) ≠ 0 := by positivity
        have : (lam / (2 * π * N)) * (k₁ : ℝ) = (lam / (2 * π * N)) * (k₂ : ℝ) := by
          simpa [div_mul_eq_mul_div] using h
        exact_mod_cast mul_left_cancel₀ hne this,
      measurable_of_countable _, fun s _ => (Set.to_countable s |>.image _).measurableSet⟩
    have h2 : MeasurableEmbedding (Prod.map (fun k : ℤ => lam * (k : ℝ) / (2 * π * N)) (id : ℝ → ℝ)) :=
      h1.prodMap MeasurableEmbedding.id
    exact e2ProdCLE.symm.toHomeomorph.measurableEmbedding.comp h2
  let μ0 : Measure (ℤ × ℝ) := Measure.count.prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))
  let μ : Measure E2 := μ0.map emb2
  let G : E2 → ℂ := fun w => if h : ∃ q : ℤ × ℝ, emb2 q = w then tailC (Classical.choose h) else 0
  have hG_emb : ∀ q : ℤ × ℝ, G (emb2 q) = tailC q := fun q => by
    have hex : ∃ q', emb2 q' = emb2 q := ⟨q, rfl⟩
    dsimp only [G]; simp only [hex, ↓reduceDIte]; rw [hemb2_inj (Classical.choose_spec hex)]
  have htailC_meas : AEStronglyMeasurable tailC μ0 := by
    -- Continuous in `η` for each fixed `k : ℤ`, countable in `k`
    have hcont_k : ∀ k : ℤ, Continuous (fun η : ℝ => tailC (k, η)) := fun k => by
      dsimp only [tailC]
      split_ifs
      · have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
          rw [Metric.continuous_iff]
          intro u ε hε
          set K := lam * Rb / (π * N)
          have hK_pos : 0 < K := by positivity
          refine ⟨ε / K, by positivity, fun v hv => ?_⟩
          rw [dist_eq_norm] at hv ⊢
          rw [← perLineCoeff_sub]
          calc ‖perLineCoeff ϱ Rb lam N (v - u) k‖ ≤ K * ‖v - u‖ := perLineCoeff_norm_le ϱ hRb hlam hN (v - u) k
            _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK_pos
            _ = ε := by field_simp [hK_pos.ne']
        exact (hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)).neg
      · exact continuous_const
    have hcont_prod : Continuous tailC := by
      rw [continuous_iff_continuousAt]
      rintro ⟨k, η⟩
      have hnb : {k} ×ˢ Set.univ ∈ 𝓝 (k, η) :=
        IsOpen.mem_nhds ((isOpen_discrete _).prod isOpen_univ) ⟨rfl, trivial⟩
      have h1 : ContinuousAt (fun q : ℤ × ℝ => tailC (k, q.2)) (k, η) :=
        (hcont_k k).continuousAt.comp continuous_snd.continuousAt
      exact h1.congr (Filter.eventually_of_mem hnb fun q hq => by
        rcases q with ⟨k', η'⟩; obtain rfl : k' = k := hq.1; rfl)
    exact hcont_prod.aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G μ :=
    hemb2_meas.aestronglyMeasurable_map_iff.2 (by
      have hcomp : G ∘ emb2 = tailC := funext hG_emb
      rw [hcomp]; exact htailC_meas)
  -- Fubini for `∫ η, ‖scalarSliceLine η‖ = ∫_{freqBox2D Λ₀} ‖Fhat‖`
  have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) =
      ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
    simp_rw [scalarSliceLine_norm_eq]
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
      (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
      rw [freqBox2D_eq_preimage]
      exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
    have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
        ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
      have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
        ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
      rw [heq]; exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
  -- Moment bounds for `μ` and `G`!
  have hpoly : ∀ s : ℕ, Integrable (fun w : E2 => (2 * π * ‖w‖) ^ s * ‖G w‖) μ ∧
      (∫ w : E2, (2 * π * ‖w‖) ^ s * ‖G w‖ ∂μ) ≤
        (8 * Cϱ ^ 2 * exp 4 / π) *
          (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
            ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) *
          (∫ w in freqBox2D Λ₀, ‖Fhat w‖) * exp (-(α / 4) * √Λ₂) := by
    intro s
    -- Pointwise bound on `2π ‖emb2 (k, η)‖ ≤ lam |k/N| + 2π Λ₀` on `η ∈ Icc (-Λ₀) Λ₀`
    have hpt_bd : ∀ (k : ℤ) (η : ℝ), η ∈ Set.Icc (-Λ₀) Λ₀ →
        (2 * π * ‖emb2 (k, η)‖) ^ s * ‖tailC (k, η)‖ ≤
          ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2)) *
            (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              ((1 / (N : ℝ)) * (if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0))) *
            ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
      intro k η hη
      have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
      have hw_le : 2 * π * ‖emb2 (k, η)‖ ≤ lam * |(k : ℝ) / N| + 2 * π * Λ₀ := by
        have h1 : ‖emb2 (k, η)‖ ≤ |lam * (k : ℝ) / (2 * π * N)| + |η| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          change √(‖lam * (k : ℝ) / (2 * π * N)‖ ^ 2 + ‖η‖ ^ 2) ≤ _
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have hsq : |lam * (k : ℝ) / (2 * π * N)| ^ 2 + |η| ^ 2 ≤
              (|lam * (k : ℝ) / (2 * π * N)| + |η|) ^ 2 := by
            nlinarith [abs_nonneg (lam * (k : ℝ) / (2 * π * N)), abs_nonneg η]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have h2 : 2 * π * |lam * (k : ℝ) / (2 * π * N)| = lam * |(k : ℝ) / N| := by
          rw [show lam * (k : ℝ) / (2 * π * N) = (lam / (2 * π)) * ((k : ℝ) / N) by ring,
            abs_mul, abs_of_pos (by positivity : 0 < lam / (2 * π))]
          field_simp [pi_pos.ne']
        nlinarith [pi_pos]
      have hbinom : (2 * π * ‖emb2 (k, η)‖) ^ s ≤
          ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) * |(k : ℝ) / N| ^ j := by
        calc (2 * π * ‖emb2 (k, η)‖) ^ s
            ≤ (lam * |(k : ℝ) / N| + 2 * π * Λ₀) ^ s := pow_le_pow_left₀ (by positivity) hw_le s
          _ = ∑ j ∈ Finset.range (s + 1), (lam * |(k : ℝ) / N|) ^ j * (2 * π * Λ₀) ^ (s - j) * (Nat.choose s j : ℝ) :=
              add_pow _ _ _
          _ = ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) * |(k : ℝ) / N| ^ j := by
              refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
      dsimp only [tailC]
      split_ifs with hgt
      · rw [norm_neg]
        have hsep_k : 2 * Λ₀ ≤ lam * |(k : ℝ) / N| / (2 * π) :=
          hsep.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt.le hlam.le) (by positivity))
        have hgb := perLineCoeff_gevrey_bound ϱ hCϱ hϱ_gev hRb hlam hN
          (scalarSliceLine_hasFreqSupport ϱ hRb hΛ₀ hf η) hsep_k
        have harg : -(2 / exp 1) * √(Rb * lam / (2 * Cϱ) * |(k : ℝ) / N|) = -α * √|(k : ℝ) / N| := by
          dsimp only [α]; rw [Real.sqrt_mul (by positivity)]; ring
        rw [harg] at hgb
        calc (2 * π * ‖emb2 (k, η)‖) ^ s * ‖perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k‖
            ≤ (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) * |(k : ℝ) / N| ^ j) *
                ((lam * Rb / (2 * π * N)) * (2 * Cϱ * exp 2) * exp (-α * √|(k : ℝ) / N|) *
                  ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) := mul_le_mul hbinom hgb (norm_nonneg _) (by positivity)
          _ = ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2)) *
                (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
                  ((1 / (N : ℝ)) * (|(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|)))) *
                ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
              rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by field_simp [hN_pos.ne', pi_pos.ne']
      · simp
    -- Build product dominating function `gK k * ‖scalarSliceLine η‖` on `μ0`!
    let gK : ℤ → ℝ := fun k =>
      ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2)) *
        ∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
          ((1 / (N : ℝ)) * (if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0))
    have hgK_int : Integrable gK Measure.count := by
      refine (integrable_finset_sum_aux _ fun j _ => ?_).const_mul _
      obtain ⟨hsj, _⟩ := periodization_riemann_tail_le hN hα_pos hΛ₂.le j
      have hif : Summable (fun k : ℤ =>
          if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity) hsj
      have hint_if : Integrable (fun k : ℤ =>
          if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) Measure.count :=
        integrable_count_iff.2 (hif.congr fun k => by
          rw [Real.norm_eq_abs]
          by_cases hgt : Λ₂ < |(k : ℝ) / N|
          · simp only [hgt, ↓reduceIte, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) j) (exp_pos _).le)]
          · simp only [hgt, ↓reduceIte, abs_zero])
      exact (hint_if.const_mul _).const_mul _
    have hη_int : Integrable (fun η : ℝ => ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖)
        (volume.restrict (Set.Icc (-Λ₀) Λ₀)) :=
      (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf).norm.continuousOn.integrableOn_Icc
    have hdom_int : Integrable (fun q : ℤ × ℝ => gK q.1 * ‖scalarSliceLine ϱ hRb hΛ₀ hf q.2‖) μ0 :=
      hgK_int.mul_prod hη_int
    have hcomp_int : Integrable (fun q : ℤ × ℝ => (2 * π * ‖emb2 q‖) ^ s * ‖tailC q‖) μ0 := by
      refine hdom_int.mono' ?_ ?_
      · have hc : Continuous (fun q : ℤ × ℝ => (2 * π * ‖emb2 q‖) ^ s) := by
          have hemb_c : Continuous emb2 := by
            rw [continuous_iff_continuousAt]
            rintro ⟨k, η⟩
            have hnb : {k} ×ˢ Set.univ ∈ 𝓝 (k, η) :=
              IsOpen.mem_nhds ((isOpen_discrete _).prod isOpen_univ) ⟨rfl, trivial⟩
            have h1 : ContinuousAt (fun q : ℤ × ℝ => emb2 (k, q.2)) (k, η) :=
              (e2ProdCLE.symm.continuous.comp (continuous_const.prodMk continuous_snd)).continuousAt
            exact h1.congr (Filter.eventually_of_mem hnb fun q hq => by
              rcases q with ⟨k', η'⟩; obtain rfl : k' = k := hq.1; rfl)
          exact (continuous_const.mul hemb_c.norm).pow s
        exact hc.aestronglyMeasurable.mul htailC_meas.norm
      · have hae_snd : ∀ᵐ q : ℤ × ℝ ∂μ0, q.2 ∈ Set.Icc (-Λ₀) Λ₀ :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
        filter_upwards [hae_snd] with q hq
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt_bd q.1 q.2 hq
    have hint_μ : Integrable (fun w : E2 => (2 * π * ‖w‖) ^ s * ‖G w‖) μ :=
      hemb2_meas.integrable_map_iff.2 (hcomp_int.congr (ae_of_all _ fun q => by
        change (2 * π * ‖emb2 q‖) ^ s * ‖tailC q‖ = (2 * π * ‖emb2 q‖) ^ s * ‖G (emb2 q)‖
        rw [hG_emb q]))
    refine ⟨hint_μ, ?_⟩
    rw [hemb2_meas.integral_map]
    have hcomp_eq : (∫ q : ℤ × ℝ, (2 * π * ‖emb2 q‖) ^ s * ‖G (emb2 q)‖ ∂μ0) ≤
        ∫ q : ℤ × ℝ, gK q.1 * ‖scalarSliceLine ϱ hRb hΛ₀ hf q.2‖ ∂μ0 := by
      refine integral_mono_ae (hcomp_int.congr (ae_of_all _ fun q => by dsimp only; rw [hG_emb q])) hdom_int ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with q hq
      rw [hG_emb q]; exact hpt_bd q.1 q.2 hq
    refine hcomp_eq.trans ?_
    dsimp only [μ0]
    rw [MeasureTheory.integral_prod_mul gK (fun η => ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖),
      hfub, integral_count_eq_tsum hgK_int]
    -- Bound `∑' k, gK k` using `periodization_riemann_tail_le` + `lam * Rb` cancellation!
    have hgK_sum_le : (∑' k : ℤ, gK k) ≤
        (8 * Cϱ ^ 2 * exp 4 / π) *
          (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
            ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) * exp (-(α / 4) * √Λ₂) := by
      dsimp only [gK]
      rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ => by
        obtain ⟨hsj, _⟩ := periodization_riemann_tail_le hN hα_pos hΛ₂.le j
        have hif : Summable (fun k : ℤ =>
            if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
            (fun k => by split_ifs; exact le_rfl; positivity) hsj
        exact (hif.mul_left _).mul_left _]
      have hα_sq : α ^ 2 = (4 / (exp 1) ^ 2) * (Rb * lam / (2 * Cϱ)) := by
        dsimp only [α]; rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
      have hexp4 : exp 2 * (exp 1) ^ 2 = exp 4 := by
        rw [sq, ← exp_add, ← exp_add]; norm_num
      have hcanc : (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / α ^ 2) = 8 * Cϱ ^ 2 * exp 4 / π := by
        rw [hα_sq]
        have hne_exp : exp 1 ≠ 0 := (exp_pos 1).ne'
        have h1 : (lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / (4 / exp 1 ^ 2 * (Rb * lam / (2 * Cϱ)))) =
            8 * Cϱ ^ 2 * (exp 2 * exp 1 ^ 2) / π := by
          field_simp [pi_pos.ne', hRb.ne', hlam.ne', hCϱ.ne', hne_exp]; ring
        rw [h1, hexp4]
      have hsum_le : (∑ j ∈ Finset.range (s + 1), ∑' k : ℤ,
            (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              ((1 / (N : ℝ)) * (if Λ₂ < |(k : ℝ) / N| then |(k : ℝ) / N| ^ j * exp (-α * √|(k : ℝ) / N|) else 0))) ≤
          ∑ j ∈ Finset.range (s + 1),
            (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              (((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) * (16 / α ^ 2) * exp (-(α / 4) * √Λ₂)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [tsum_mul_left, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (periodization_riemann_tail_le hN hα_pos hΛ₂.le j).2 (by positivity)
      calc ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2)) *
            ∑ j ∈ Finset.range (s + 1), _
          ≤ ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2)) *
            ∑ j ∈ Finset.range (s + 1),
              (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
                (((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j)) * (16 / α ^ 2) * exp (-(α / 4) * √Λ₂)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((lam * Rb / (2 * π)) * (2 * Cϱ * exp 2) * (16 / α ^ 2)) *
            (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) * exp (-(α / 4) * √Λ₂) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (8 * Cϱ ^ 2 * exp 4 / π) *
            (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) * exp (-(α / 4) * √Λ₂) := by rw [hcanc]
    have hint_nn : 0 ≤ ∫ w in freqBox2D Λ₀, ‖Fhat w‖ :=
      setIntegral_nonneg (measurableSet_freqBox2D Λ₀) fun _ _ => norm_nonneg _
    calc (∑' k : ℤ, gK k) * (∫ w in freqBox2D Λ₀, ‖Fhat w‖)
        ≤ ((8 * Cϱ ^ 2 * exp 4 / π) *
            (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (s - j) *
              ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) * exp (-(α / 4) * √Λ₂)) *
            (∫ w in freqBox2D Λ₀, ‖Fhat w‖) := mul_le_mul_of_nonneg_right hgK_sum_le hint_nn
      _ = _ := by ring
  have hS := fourierIntegral_contDiff_and_bound (V := E2) (F := ℂ) (μ := μ) (g := G) (n := r)
    hG_meas (fun s _ => (hpoly s).1)
  let Fdiff : ℝ × ℝ → ℝ := fun z =>
    (∫ w : E2, Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, w⟫) * I) • G w ∂μ).re
  -- Show `perField2D(lam * z.1, z.2) - truncField2D z = Fdiff z` for ALL `z ∈ sqrSet (Rb / 2)`!
  have heqOn : Set.EqOn
      (fun z : ℝ × ℝ => perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ (lam * z.1, z.2) - truncField2D ϱ Rb Λ₀ f z)
      Fdiff (sqrSet (Rb / 2)) := by
    intro z hz
    have hzx : |lam * z.1| ≤ lam * Rb / 2 := by
      rw [abs_mul, abs_of_pos hlam]; nlinarith [hz.1]
    -- Compute `truncField2D z` as `(∫ η in Icc (-Λ₀) Λ₀, exp(2π i z.2 η) * wienerLineEval (scalarSliceLine η) z.1).re`
    have htrunc_eq : truncField2D ϱ Rb Λ₀ f z =
        (∫ η in Set.Icc (-Λ₀) Λ₀,
          Complex.exp (↑(2 * π * z.2 * η) * I) *
            wienerLineEval (scalarSliceLine ϱ hRb hΛ₀ hf η) z.1).re := by
      unfold truncField2D fourierTrunc2D
      congr 1
      have hint_2d : IntegrableOn (fun q : ℝ × ℝ =>
          Complex.exp (↑(2 * π * (z.1 * q.1 + z.2 * q.2)) * I) * Fhat (e2ProdCLE.symm q))
          (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).mul continuous_const)).mul
          (hFhat_cont.comp e2ProdCLE.symm.continuous)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hint_2d_p : Integrable (fun q : ℝ × ℝ =>
          Complex.exp (↑(2 * π * (z.1 * q.1 + z.2 * q.2)) * I) * Fhat (e2ProdCLE.symm q))
          ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_2d
      have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
          (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
        rw [freqBox2D_eq_preimage]
        exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
      have hinner_w : ∀ w : E2, ⟪e2ProdCLE.symm z, w⟫ = z.1 * (e2ProdEquiv w).1 + z.2 * (e2ProdEquiv w).2 := fun w => by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        change star (w 0) * z.1 + star (w 1) * z.2 = z.1 * (w 0) + z.2 * (w 1)
        simp only [star_trivial]; ring
      have h1 : (∫ w in freqBox2D Λ₀, Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, w⟫) * I) * Fhat w) =
          ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀,
            Complex.exp (↑(2 * π * (z.1 * q.1 + z.2 * q.2)) * I) * Fhat (e2ProdCLE.symm q) := by
        have heq : (fun w : E2 => Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, w⟫) * I) * Fhat w) =
            fun w => Complex.exp (↑(2 * π * (z.1 * (e2ProdEquiv w).1 + z.2 * (e2ProdEquiv w).2)) * I) *
              Fhat (e2ProdCLE.symm (e2ProdEquiv w)) := by
          ext w; rw [hinner_w w, e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
        rw [heq]
        exact hmp.integral_comp e2ProdEquiv.measurableEmbedding
          (fun q : ℝ × ℝ => Complex.exp (↑(2 * π * (z.1 * q.1 + z.2 * q.2)) * I) * Fhat (e2ProdCLE.symm q))
      rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_2d_p]
      refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
      unfold wienerLineEval
      have h2 : (∫ ξ : ℝ, Complex.exp (↑(2 * π * z.1 * ξ) * I) • (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ) =
          ∫ ξ in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * z.1 * ξ) * I) * Fhat (e2ProdCLE.symm (ξ, η)) := by
        have h3 : (∫ ξ : ℝ, Complex.exp (↑(2 * π * z.1 * ξ) * I) • (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ) =
            ∫ ξ : ℝ, (Set.Icc (-Λ₀) Λ₀).indicator
              (fun ξ => Complex.exp (↑(2 * π * z.1 * ξ) * I) * Fhat (e2ProdCLE.symm (ξ, η))) ξ := by
          refine integral_congr_ae ?_
          filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η] with ξ hξ
          rw [hξ, smul_eq_mul]; by_cases hm : ξ ∈ Set.Icc (-Λ₀) Λ₀ <;> simp [hm, Fhat]
        rw [h3, integral_indicator measurableSet_Icc]
      rw [h2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    -- Subtract `perField2D - truncField2D` and match with `Fdiff z`
    have hint_per : IntegrableOn (fun η : ℝ => Complex.exp (↑(2 * π * z.2 * η) * I) *
        wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) (lam * z.1)) (Set.Icc (-Λ₀) Λ₀) volume := by
      have hc : Continuous (fun η : ℝ => wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) (lam * z.1)) := by
        have h1 : Continuous (fun a : WienerPer N 0 ℂ => wienerPerEval a (lam * z.1)) := by
          rw [Metric.continuous_iff]
          intro a ε hε
          refine ⟨ε, hε, fun b hb => ?_⟩
          rw [dist_eq_norm] at hb ⊢
          have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
          have hb' := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
          have hba := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp (b - a)))
          simp only [zero_mul, exp_zero, one_mul] at ha hb' hba
          have hsa : Summable (fun k : ℤ => Complex.exp (↑(lam * z.1 * (k : ℝ) / N) * I) • (a : ℤ → ℂ) k) :=
            (ha.congr fun k => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]).of_norm
          have hsb : Summable (fun k : ℤ => Complex.exp (↑(lam * z.1 * (k : ℝ) / N) * I) • (b : ℤ → ℂ) k) :=
            (hb'.congr fun k => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]).of_norm
          have hsub : wienerPerEval b (lam * z.1) - wienerPerEval a (lam * z.1) = wienerPerEval (b - a) (lam * z.1) := by
            unfold wienerPerEval
            rw [← hsb.tsum_sub hsa]
            exact tsum_congr fun k => by
              rw [(ae_perWeight_iff _).1 (Lp.coeFn_sub b a) k, Pi.sub_apply, smul_sub]
          rw [hsub]
          unfold wienerPerEval
          calc ‖∑' k : ℤ, Complex.exp (↑(lam * z.1 * (k : ℝ) / N) * I) • ((b - a : WienerPer N 0 ℂ) : ℤ → ℂ) k‖
              ≤ ∑' k : ℤ, ‖Complex.exp (↑(lam * z.1 * (k : ℝ) / N) * I) • ((b - a : WienerPer N 0 ℂ) : ℤ → ℂ) k‖ :=
                norm_tsum_le_tsum_norm (hba.congr fun k => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
            _ = ∑' k : ℤ, ‖((b - a : WienerPer N 0 ℂ) : ℤ → ℂ) k‖ :=
                tsum_congr fun k => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
            _ = ‖b - a‖ := by rw [wienerPer_norm_eq, perNorm]; simp only [zero_mul, exp_zero, one_mul]
            _ < ε := hb
        have h2 : Continuous (fun η : ℝ => perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) :=
          contOn_comp_const_pair (perLineToPer_continuousOn (F := ℂ) ϱ hRb hN le_rfl hΛ₂.le)
            lam (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf) fun _ => ⟨hlam, trivial⟩
        exact h1.comp h2
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).mul hc).continuousOn.integrableOn_Icc
    have hint_line : IntegrableOn (fun η : ℝ => Complex.exp (↑(2 * π * z.2 * η) * I) *
        wienerLineEval (scalarSliceLine ϱ hRb hΛ₀ hf η) z.1) (Set.Icc (-Λ₀) Λ₀) volume := by
      have hc : Continuous (fun η : ℝ => wienerLineEval (scalarSliceLine ϱ hRb hΛ₀ hf η) z.1) := by
        have h1 : Continuous (fun u : WienerLine 0 ℂ => wienerLineEval u z.1) := by
          rw [Metric.continuous_iff]
          intro u ε hε
          refine ⟨ε, hε, fun v hv => ?_⟩
          rw [dist_eq_norm] at hv ⊢
          have hsub : wienerLineEval v z.1 - wienerLineEval u z.1 = wienerLineEval (v - u) z.1 := by
            unfold wienerLineEval
            have hiu : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * z.1 * ξ) * I) • (u : ℝ → ℂ) ξ) volume :=
              (by simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight u).2 :
                Integrable (fun ξ => ‖(u : ℝ → ℂ) ξ‖) volume).mono'
                (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                  (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
                  (wienerLine_integrable_weight u).1)
                (ae_of_all _ fun _ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
            have hiv : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * z.1 * ξ) * I) • (v : ℝ → ℂ) ξ) volume :=
              (by simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight v).2 :
                Integrable (fun ξ => ‖(v : ℝ → ℂ) ξ‖) volume).mono'
                (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                  (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
                  (wienerLine_integrable_weight v).1)
                (ae_of_all _ fun _ => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
            rw [← integral_sub hiv hiu]
            refine integral_congr_ae ?_
            filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_sub v u)] with ξ hξ
            rw [hξ, Pi.sub_apply, smul_sub]
          rw [hsub]
          refine (norm_integral_le_integral_norm _).trans_lt ?_
          have heq : (∫ ξ : ℝ, ‖Complex.exp (↑(2 * π * z.1 * ξ) * I) • ((v - u : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) =
              ‖v - u‖ := by
            rw [wienerLine_norm_eq]
            refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
            dsimp only
            rw [zero_mul, exp_zero, one_mul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          rwa [heq]
        exact h1.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).mul hc).continuousOn.integrableOn_Icc
    dsimp only [perField2D, Fdiff]
    rw [htrunc_eq, ← Complex.sub_re, ← integral_sub hint_per hint_line]
    congr 1
    -- Compute `∫ w, exp(2πi ⟪e2ProdCLE.symm z, w⟫) • G w ∂μ` by Fubini on `μ0 = count × volume.restrict`
    have hint_z : Integrable (fun q : ℤ × ℝ =>
        Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, emb2 q⟫) * I) • tailC q) μ0 := by
      have h0 := (hpoly 0).1
      rw [hemb2_meas.integrable_map_iff] at h0
      refine (h0.congr (ae_of_all _ fun q => by
        change (2 * π * ‖emb2 q‖) ^ 0 * ‖G (emb2 q)‖ = ‖tailC q‖
        rw [pow_zero, one_mul, hG_emb q])).mono' ?_ (ae_of_all _ fun q => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hc : Continuous (fun q : ℤ × ℝ => Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, emb2 q⟫) * I)) := by
        have hemb_c : Continuous emb2 := by
          rw [continuous_iff_continuousAt]
          rintro ⟨k, η⟩
          have hnb : {k} ×ˢ Set.univ ∈ 𝓝 (k, η) :=
            IsOpen.mem_nhds ((isOpen_discrete _).prod isOpen_univ) ⟨rfl, trivial⟩
          have h1 : ContinuousAt (fun q : ℤ × ℝ => emb2 (k, q.2)) (k, η) :=
            (e2ProdCLE.symm.continuous.comp (continuous_const.prodMk continuous_snd)).continuousAt
          exact h1.congr (Filter.eventually_of_mem hnb fun q hq => by
            rcases q with ⟨k', η'⟩; obtain rfl : k' = k := hq.1; rfl)
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner hemb_c))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul htailC_meas
    rw [hemb2_meas.integral_map]
    have hG_rew : (∫ q : ℤ × ℝ, Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, emb2 q⟫) * I) • G (emb2 q) ∂μ0) =
        ∫ q : ℤ × ℝ, Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, emb2 q⟫) * I) • tailC q ∂μ0 :=
      integral_congr_ae (ae_of_all _ fun q => by dsimp only; rw [hG_emb q])
    rw [hG_rew, MeasureTheory.integral_prod_symm _ hint_z]
    refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
    rw [← mul_sub]
    have hmatch := (perLineToPer_match_iteratedDeriv (ρ := 0) ϱ hCϱ hϱ_gev hRb hlam hN hfit hΛ₂
      (scalarSliceLine_hasFreqSupport ϱ hRb hΛ₀ hf η) hsep (ContinuousLinearMap.id ℂ ℂ)).2.1 (lam * z.1) hzx
    have hdiv : (lam * z.1) / lam = z.1 := mul_div_cancel_left₀ z.1 hlam.ne'
    rw [hdiv] at hmatch
    simp only [ContinuousLinearMap.id_apply] at hmatch
    change Complex.exp (↑(2 * π * z.2 * η) * I) *
        (wienerPerEval (perLineToPer ϱ Rb lam hN 0 Λ₂ (scalarSliceLine ϱ hRb hΛ₀ hf η)) (lam * z.1) -
          wienerLineEval (scalarSliceLine ϱ hRb hΛ₀ hf η) z.1) = _
    rw [hmatch]
    have hint_k : Integrable (fun k : ℤ => Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm z, emb2 (k, η)⟫) * I) • tailC (k, η))
        Measure.count := by
      have hs0 := (perLineToPer_match_iteratedDeriv (ρ := 0) ϱ hCϱ hϱ_gev hRb hlam hN hfit hΛ₂
        (scalarSliceLine_hasFreqSupport ϱ hRb hΛ₀ hf η) hsep (ContinuousLinearMap.id ℂ ℂ)).1 0
      simp only [pow_zero, one_mul] at hs0
      exact integrable_count_iff.2 (hs0.congr fun k => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
        dsimp only [tailC]; split_ifs <;> simp)
    rw [integral_count_eq_tsum hint_k, mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k => ?_
    dsimp only [tailC, emb2]
    have hinner : ⟪e2ProdCLE.symm z, e2ProdCLE.symm (lam * (k : ℝ) / (2 * π * N), η)⟫ =
        z.1 * (lam * (k : ℝ) / (2 * π * N)) + z.2 * η := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      change star (lam * (k : ℝ) / (2 * π * N)) * z.1 + star η * z.2 = _
      simp only [star_trivial]; ring
    rw [hinner]
    have hexp_eq : Complex.exp (↑(2 * π * z.2 * η) * I) * Complex.exp (↑(lam * z.1 * (k : ℝ) / N) * I) =
        Complex.exp (↑(2 * π * (z.1 * (lam * (k : ℝ) / (2 * π * N)) + z.2 * η)) * I) := by
      rw [← Complex.exp_add]; congr 1
      have hr : 2 * π * z.2 * η + lam * z.1 * (k : ℝ) / N =
          2 * π * (z.1 * (lam * (k : ℝ) / (2 * π * N)) + z.2 * η) := by
        field_simp [pi_pos.ne', hN_pos.ne']; ring
      rw [← hr]; push_cast; ring
    split_ifs
    · rw [smul_eq_mul, ← mul_assoc, hexp_eq, mul_neg]
    · simp
  -- Finish `iteratedFDerivWithin` bound using `heqOn`, `uniqueDiffOn_sqrSet`, and `hS`!
  have hFdiff_eq : Fdiff = Complex.reCLM ∘
      ((fun x : E2 => ∫ w : E2, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • G w ∂μ) ∘
        (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)) := rfl
  have hFdiff_cd : ContDiff ℝ r Fdiff := by
    rw [hFdiff_eq]; exact Complex.reCLM.contDiff.comp (hS.1.comp e2ProdCLE.symm.contDiff)
  rw [iteratedFDerivWithin_congr heqOn hp,
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_sqrSet (by positivity)) hFdiff_cd.contDiffAt hp,
    hFdiff_eq, Complex.reCLM.iteratedFDeriv_comp_left
      (hS.1.comp (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).contDiff).contDiffAt le_rfl]
  have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right hnorm_re (norm_nonneg _)).trans ?_
  rw [one_mul, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right hS.1 p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ r := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le r
  calc ‖iteratedFDeriv ℝ r _ (e2ProdCLE.symm p)‖ * ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖
      ≤ (∫ w : E2, (2 * π * ‖w‖) ^ r * ‖G w‖ ∂μ) * (√2) ^ r :=
        mul_le_mul (hS.2 r le_rfl _).2 hprod (by positivity) (integral_nonneg fun _ => by positivity)
    _ ≤ ((8 * Cϱ ^ 2 * exp 4 / π) *
          (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * lam ^ j * (2 * π * Λ₀) ^ (r - j) *
            ((Nat.factorial (2 * j) : ℝ) / (α / 4) ^ (2 * j))) *
          (∫ w in freqBox2D Λ₀, ‖Fhat w‖) * exp (-(α / 4) * √Λ₂)) * (√2) ^ r :=
        mul_le_mul_of_nonneg_right (hpoly r).2 (by positivity)
    _ = _ := by ring

/-- Difference of `perField2D` in `f` (linearity in `f`). -/
lemma perField2D_sub_f (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb)))
    (lam : ℝ) {N : ℕ} (hN : 0 < N) (Λ₂ : ℝ) (p : ℝ × ℝ) :
    perField2D ϱ hRb hΛ₀ hf₁ lam hN Λ₂ p - perField2D ϱ hRb hΛ₀ hf₂ lam hN Λ₂ p =
      perField2D ϱ hRb hΛ₀ (hf₁.sub hf₂) lam hN Λ₂ p := by
  rw [perField2D_eq_sum, perField2D_eq_sum, perField2D_eq_sum, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub]
  congr 1
  have hint_c : ∀ {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (sqrSet (2 * Rb))),
      IntegrableOn (fun η : ℝ => Complex.exp (↑(2 * π * p.2 * η) * I) *
        perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hg η) k) (Set.Icc (-Λ₀) Λ₀) volume := fun hg => by
    have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
      rw [Metric.continuous_iff]
      intro u ε hε
      set K := 2 * |lam * Rb / (2 * π * N)| + 1
      refine ⟨ε / K, by positivity, fun v hv => ?_⟩
      rw [dist_eq_norm] at hv ⊢
      rw [← perLineCoeff_sub]; unfold perLineCoeff
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hu_norm : Integrable (fun ξ : ℝ => ‖((v - u : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) volume := by
        simpa only [zero_mul, exp_zero, one_mul] using (wienerLine_integrable_weight (v - u)).2
      have hnorm_u : (∫ ξ : ℝ, ‖((v - u : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖) = ‖v - u‖ := by
        rw [wienerLine_norm_eq]; simp only [zero_mul, exp_zero, one_mul]
      have hint_le : ‖∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
          ((v - u : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖ ≤ 2 * ‖v - u‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        calc _ ≤ ∫ ξ : ℝ, 2 * ‖((v - u : WienerLine 0 ℂ) : ℝ → ℂ) ξ‖ :=
              integral_mono (perLineCoeff_integrable ϱ Rb lam N (v - u) k).norm (hu_norm.const_mul 2) fun ξ => by
                rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bumpHat_norm_le_two ϱ _) (norm_nonneg _)
          _ = 2 * ‖v - u‖ := by rw [integral_const_mul, hnorm_u]
      calc |lam * Rb / (2 * π * N)| * _ ≤ |lam * Rb / (2 * π * N)| * (2 * ‖v - u‖) :=
            mul_le_mul_of_nonneg_left hint_le (abs_nonneg _)
        _ ≤ K * ‖v - u‖ := by dsimp only [K]; nlinarith [norm_nonneg (v - u)]
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hv (by positivity)
        _ = ε := by field_simp [show K ≠ 0 by positivity]
    exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).mul
      (hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hg))).continuousOn.integrableOn_Icc
  rw [← integral_sub (hint_c hf₁) (hint_c hf₂)]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  rw [← mul_sub, ← perLineCoeff_sub, scalarSliceLine_sub_f]

/-- Difference of `perField2D` in `lam` in `C^r` norm (for `Φ_cont` and `fields_tendsto`!). -/
theorem perField2D_sub_lam_cm_bound (ϱ : GevreyBump) {Rb Λ₀ : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N) {Λ₂ : ℝ} (_hΛ₂ : 0 ≤ Λ₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam₁ lam₂ : ℝ} (hlam1 : 0 < lam₁) (hlam2 : 0 < lam₂) (r : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r
        (fun q : ℝ × ℝ => perField2D ϱ hRb hΛ₀ hf lam₁ hN Λ₂ q -
          perField2D ϱ hRb hΛ₀ hf lam₂ hN Λ₂ q) p‖ ≤
      (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r *
        ∑ k ∈ (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂),
          ∫ η in Set.Icc (-Λ₀) Λ₀,
            ‖perLineCoeff ϱ Rb lam₁ N (scalarSliceLine ϱ hRb hΛ₀ hf η) k -
              perLineCoeff ϱ Rb lam₂ N (scalarSliceLine ϱ hRb hΛ₀ hf η) k‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
  let dK : ℤ → ℝ → ℂ := fun k η =>
    perLineCoeff ϱ Rb lam₁ N (scalarSliceLine ϱ hRb hΛ₀ hf η) k -
      perLineCoeff ϱ Rb lam₂ N (scalarSliceLine ϱ hRb hΛ₀ hf η) k
  have hdK_cont : ∀ k : ℤ, Continuous (dK k) := fun k => by
    have hcont_c : ∀ lam : ℝ, 0 < lam → Continuous (fun η : ℝ =>
        perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k) := fun lam hlam => by
      have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
        rw [Metric.continuous_iff]
        intro u ε hε
        set K := lam * Rb / (π * N)
        have hK_pos : 0 < K := by positivity
        refine ⟨ε / K, by positivity, fun v hv => ?_⟩
        rw [dist_eq_norm] at hv ⊢
        rw [← perLineCoeff_sub]
        calc ‖perLineCoeff ϱ Rb lam N (v - u) k‖ ≤ K * ‖v - u‖ := perLineCoeff_norm_le ϱ hRb hlam hN (v - u) k
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK_pos
          _ = ε := by field_simp [hK_pos.ne']
      exact hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)
    exact (hcont_c lam₁ hlam1).sub (hcont_c lam₂ hlam2)
  let embK : ℤ → ℝ → E2 := fun k η => e2ProdCLE.symm ((k : ℝ) / (2 * π * N), η)
  have hmode_cd : ∀ k ∈ S,
      ContDiff ℝ r (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) ∧
      ‖iteratedFDeriv ℝ r (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
          ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p‖ ≤
        (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖ := by
    intro k hk
    have hk_le : |(k : ℝ) / N| ≤ Λ₂ := (Finset.mem_filter.1 hk).2
    have hemb_meas : MeasurableEmbedding (embK k) :=
      (e2ProdCLE.symm.toHomeomorph.measurableEmbedding).comp
        (MeasurableEmbedding.prodMk_left ((k : ℝ) / (2 * π * (N : ℝ))) MeasurableEmbedding.id)
    let μk : Measure E2 := (volume.restrict (Set.Icc (-Λ₀) Λ₀)).map (embK k)
    let gk : E2 → ℂ := fun w => dK k (w 1)
    have hgk_meas : AEStronglyMeasurable gk μk :=
      ((hdK_cont k).comp (e2Coord 1).continuous).aestronglyMeasurable
    have hpoly : ∀ s : ℕ, Integrable (fun w : E2 => (2 * π * ‖w‖) ^ s * ‖gk w‖) μk ∧
        (∫ w : E2, (2 * π * ‖w‖) ^ s * ‖gk w‖ ∂μk) ≤
          (Λ₂ + 2 * π * Λ₀) ^ s * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖ := fun s => by
      have hcont_c : Continuous (fun η : ℝ => (2 * π * ‖embK k η‖) ^ s * ‖gk (embK k η)‖) :=
        ((continuous_const.mul (e2ProdCLE.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).norm).pow s).mul (hdK_cont k).norm
      have hint_Icc : IntegrableOn (fun η : ℝ => (2 * π * ‖embK k η‖) ^ s * ‖gk (embK k η)‖)
          (Set.Icc (-Λ₀) Λ₀) volume := hcont_c.continuousOn.integrableOn_Icc
      refine ⟨hemb_meas.integrable_map_iff.2 hint_Icc, ?_⟩
      rw [hemb_meas.integral_map, ← integral_const_mul]
      refine setIntegral_mono_on hint_Icc
        ((hdK_cont k).norm.continuousOn.integrableOn_Icc.const_mul _) measurableSet_Icc fun η hη => ?_
      have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
      have hw_norm : 2 * π * ‖embK k η‖ ≤ Λ₂ + 2 * π * Λ₀ := by
        have h1 : ‖embK k η‖ ≤ |(k : ℝ) / (2 * π * N)| + |η| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          change √(‖(k : ℝ) / (2 * π * N)‖ ^ 2 + ‖η‖ ^ 2) ≤ _
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          have hsq : |(k : ℝ) / (2 * π * N)| ^ 2 + |η| ^ 2 ≤ (|(k : ℝ) / (2 * π * N)| + |η|) ^ 2 := by
            nlinarith [abs_nonneg ((k : ℝ) / (2 * π * N)), abs_nonneg η]
          exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
        have h2 : 2 * π * |(k : ℝ) / (2 * π * N)| = |(k : ℝ) / N| := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos hN_pos]
          field_simp [pi_pos.ne', hN_pos.ne']
        nlinarith [pi_pos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_norm s) (norm_nonneg _)
    have hSk := fourierIntegral_contDiff_and_bound (V := E2) (F := ℂ) (μ := μk) (g := gk) (n := r)
      hgk_meas (fun s _ => (hpoly s).1)
    have hfun_eq : (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) =
        (fun x : E2 => ∫ w : E2, Complex.exp (↑(2 * π * ⟪x, w⟫) * I) • gk w ∂μk) ∘
          (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2) := by
      ext q; dsimp only [Function.comp_apply]
      rw [hemb_meas.integral_map, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
      change _ = Complex.exp (↑(2 * π * ⟪e2ProdCLE.symm q, embK k η⟫) * I) * dK k η
      rw [← mul_assoc, ← Complex.exp_add]; congr 2
      have hinner : ⟪e2ProdCLE.symm q, embK k η⟫ = q.1 * ((k : ℝ) / (2 * π * N)) + q.2 * η := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        change star ((k : ℝ) / (2 * π * N)) * q.1 + star η * q.2 = _
        simp only [star_trivial]; ring
      rw [hinner]
      have hr : q.1 * (k : ℝ) / N + 2 * π * q.2 * η = 2 * π * (q.1 * ((k : ℝ) / (2 * π * N)) + q.2 * η) := by
        field_simp [pi_pos.ne', hN_pos.ne']
      rw [← hr]; push_cast; ring
    refine ⟨by rw [hfun_eq]; exact hSk.1.comp e2ProdCLE.symm.contDiff, ?_⟩
    rw [hfun_eq, (e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2).iteratedFDeriv_comp_right hSk.1 p le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖ ≤ (√2) ^ r := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) norm_e2ProdCLE_symm_le r
    calc ‖iteratedFDeriv ℝ r _ (e2ProdCLE.symm p)‖ * ∏ _j : Fin r, ‖(e2ProdCLE.symm : ℝ × ℝ →L[ℝ] E2)‖
        ≤ (∫ w : E2, (2 * π * ‖w‖) ^ r * ‖gk w‖ ∂μk) * (√2) ^ r :=
          mul_le_mul (hSk.2 r le_rfl _).2 hprod (by positivity) (integral_nonneg fun _ => by positivity)
      _ ≤ ((Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖) * (√2) ^ r :=
          mul_le_mul_of_nonneg_right (hpoly r).2 (by positivity)
      _ = (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖ := by ring
  have hdiff_eq : (fun q : ℝ × ℝ => perField2D ϱ hRb hΛ₀ hf lam₁ hN Λ₂ q -
        perField2D ϱ hRb hΛ₀ hf lam₂ hN Λ₂ q) =
      Complex.reCLM ∘ (fun q : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) := by
    ext q
    rw [perField2D_eq_sum, perField2D_eq_sum, ← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]; congr 1
    have hint_c : ∀ lam : ℝ, 0 < lam → IntegrableOn (fun η : ℝ => Complex.exp (↑(2 * π * q.2 * η) * I) *
        perLineCoeff ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) k) (Set.Icc (-Λ₀) Λ₀) volume := fun lam hlam => by
      have hsc : Continuous (fun u : WienerLine 0 ℂ => perLineCoeff ϱ Rb lam N u k) := by
        rw [Metric.continuous_iff]; intro u ε hε
        set K := lam * Rb / (π * N); have hK_pos : 0 < K := by positivity
        refine ⟨ε / K, by positivity, fun v hv => ?_⟩
        rw [dist_eq_norm] at hv ⊢; rw [← perLineCoeff_sub]
        calc ‖perLineCoeff ϱ Rb lam N (v - u) k‖ ≤ K * ‖v - u‖ := perLineCoeff_norm_le ϱ hRb hlam hN (v - u) k
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK_pos
          _ = ε := by field_simp [hK_pos.ne']
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).mul
        (hsc.comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf))).continuousOn.integrableOn_Icc
    rw [← integral_sub (hint_c lam₁ hlam1) (hint_c lam₂ hlam2)]
    refine setIntegral_congr_fun measurableSet_Icc fun η _ => by dsimp only [dK]; ring
  have hsum_cd : ContDiff ℝ r (fun q : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
      ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) :=
    ContDiff.sum fun k hk => (hmode_cd k hk).1
  rw [hdiff_eq, Complex.reCLM.iteratedFDeriv_comp_left hsum_cd.contDiffAt le_rfl]
  have hnorm_re : ‖Complex.reCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right hnorm_re (norm_nonneg _)).trans ?_
  rw [one_mul]
  have hsum_fderiv : iteratedFDeriv ℝ r
      (fun q : ℝ × ℝ => ∑ k ∈ S, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
        ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p =
      ∑ k ∈ S, iteratedFDeriv ℝ r
        (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
          ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p := by
    have hgen : ∀ (T : Finset ℤ), (∀ k ∈ T, ContDiffAt ℝ r
        (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
          ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p) →
        iteratedFDeriv ℝ r
          (fun q : ℝ × ℝ => ∑ k ∈ T, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
            ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p =
        ∑ k ∈ T, iteratedFDeriv ℝ r
          (fun q : ℝ × ℝ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
            ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hcd_T
        have ha_cd := hcd_T a (Finset.mem_insert_self a s)
        have hs_cd : ContDiffAt ℝ r (fun q : ℝ × ℝ => ∑ k ∈ s,
            Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) p :=
          ContDiffAt.sum fun k hk => hcd_T k (Finset.mem_insert_of_mem hk)
        have hfun : (fun q : ℝ × ℝ => ∑ k ∈ insert a s,
            Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) =
            (fun q => Complex.exp (↑(q.1 * (a : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK a η) +
            (fun q => ∑ k ∈ s, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) *
              ∫ η in Set.Icc (-Λ₀) Λ₀, Complex.exp (↑(2 * π * q.2 * η) * I) * dK k η) := by
          ext q; exact Finset.sum_insert ha
        rw [hfun, iteratedFDeriv_add_apply ha_cd hs_cd, Finset.sum_insert ha,
          ih (fun k hk => hcd_T k (Finset.mem_insert_of_mem hk))]
    exact hgen S fun k hk => (hmode_cd k hk).1.contDiffAt
  rw [hsum_fderiv]
  calc ‖∑ k ∈ S, iteratedFDeriv ℝ r _ p‖
      ≤ ∑ k ∈ S, ‖iteratedFDeriv ℝ r _ p‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖ :=
        Finset.sum_le_sum fun k hk => (hmode_cd k hk).2
    _ = (√2) ^ r * (Λ₂ + 2 * π * Λ₀) ^ r * ∑ k ∈ S, ∫ η in Set.Icc (-Λ₀) Λ₀, ‖dK k η‖ := by
        rw [Finset.mul_sum]

/-- Lift `perFieldSlice ... η : WienerPer N ρ ℂ` to `WienerPer N ρ (JetC i lo hi)` by
multiplying each mode by `JetC.expJet (2 * π * η)`. -/
def perFieldSliceJet {i N : ℕ} {lo hi ρ : ℝ} (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) (hN : 0 < N) (Λ₂ : ℝ) (η : ℝ) : WienerPer N ρ (JetC i lo hi) :=
  let sl : WienerPer N ρ ℂ := perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η
  let a : ℤ → JetC i lo hi := fun k => (sl : ℤ → ℂ) k • (JetC.expJet (2 * π * η) : JetC i lo hi)
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
    refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
    have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (mem_perModeFinset_of_le hN hle)
    have h0 : (sl : ℤ → ℂ) k = 0 := by
      dsimp only [sl, perFieldSlice]; rw [perLineToPer_apply, ite_eq_right (fun h => (hnot h).elim)]
    simp [a, h0]
  wienerPerOf a hsum

lemma perFieldSliceJet_apply {i N : ℕ} {lo hi ρ : ℝ} (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) (hN : 0 < N) (Λ₂ : ℝ) (η : ℝ) (k : ℤ) :
    (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η : ℤ → JetC i lo hi) k =
      (perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η : ℤ → ℂ) k • (JetC.expJet (2 * π * η) : JetC i lo hi) := by
  unfold perFieldSliceJet
  exact wienerPerOf_apply _ k

lemma perFieldSliceJet_norm_le {i N : ℕ} {lo hi ρ : ℝ} (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) (hρ : 0 ≤ ρ) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂) (η : ℝ) :
    ‖perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η‖ ≤
      exp (ρ * Λ₂ + 2 * π * |η|) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
        ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
  rw [wienerPer_norm_eq, perNorm]
  have heq : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) *
        ‖(perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η : ℤ → JetC i lo hi) k‖) =
      ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ *
        ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η‖ := by
    rw [wienerPer_norm_eq, perNorm, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [perFieldSliceJet_apply, norm_smul]; ring
  rw [heq]
  have hj : ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ ≤ exp (2 * π * |η|) := by
    have h := JetC.expJet_norm_le (i := i) (lo := lo) (hi := hi) (2 * π * η)
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  have hper := perLineToPer_norm_le ϱ hRb hlam hN hρ hΛ₂ (scalarSliceLine ϱ hRb hΛ₀ hf η)
  calc ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ * ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η‖
      ≤ exp (2 * π * |η|) * (exp (ρ * Λ₂) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) := mul_le_mul hj hper (norm_nonneg _) (exp_pos _).le
    _ = exp (ρ * Λ₂ + 2 * π * |η|) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
          ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by rw [exp_add]; ring

lemma perFieldSliceJet_continuous_eta {i N : ℕ} {lo hi ρ : ℝ} (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) (hρ : 0 ≤ ρ) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂) :
    Continuous (fun η : ℝ => perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η) := by
  have hsl_cont : Continuous (fun η : ℝ => perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η) :=
    contOn_comp_const_pair (perLineToPer_continuousOn (F := ℂ) ϱ hRb hN hρ hΛ₂)
      lam (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf) fun _ => ⟨hlam, trivial⟩
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- Bound `‖perFieldSliceJet η - perFieldSliceJet η₀‖` via triangle inequality in `(sl, expJet)`!
  have hnorm_split : ∀ η : ℝ,
      ‖perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η -
        perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η₀‖ ≤
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ +
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η) : JetC i lo hi) - JetC.expJet (2 * π * η₀)‖ := by
    intro η
    rw [wienerPer_norm_eq, perNorm]
    set s1 := perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η
    set s0 := perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀
    set e1 : JetC i lo hi := JetC.expJet (2 * π * η)
    set e0 : JetC i lo hi := JetC.expJet (2 * π * η₀)
    have hsum1 := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp (s1 - s0)))
    have hsum2 := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp s0))
    have hsum_L := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1
      (Lp.memLp (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η -
        perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η₀)))
    have hle : ∀ k : ℤ, exp (ρ * |(k : ℝ) / N|) *
          ‖((perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η -
            perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η₀ :
            WienerPer N ρ (JetC i lo hi)) : ℤ → JetC i lo hi) k‖ ≤
        (exp (ρ * |(k : ℝ) / N|) * ‖((s1 - s0 : WienerPer N ρ ℂ) : ℤ → ℂ) k‖) * ‖e1‖ +
        (exp (ρ * |(k : ℝ) / N|) * ‖(s0 : ℤ → ℂ) k‖) * ‖e1 - e0‖ := by
      intro k
      have hsub_j := (ae_perWeight_iff _).1 (Lp.coeFn_sub
        (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η)
        (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η₀)) k
      have hsub_s := (ae_perWeight_iff _).1 (Lp.coeFn_sub s1 s0) k
      rw [hsub_j, Pi.sub_apply, perFieldSliceJet_apply, perFieldSliceJet_apply, hsub_s, Pi.sub_apply]
      have htri : ‖(s1 : ℤ → ℂ) k • e1 - (s0 : ℤ → ℂ) k • e0‖ ≤
          ‖(s1 : ℤ → ℂ) k - (s0 : ℤ → ℂ) k‖ * ‖e1‖ + ‖(s0 : ℤ → ℂ) k‖ * ‖e1 - e0‖ := by
        have hrew : (s1 : ℤ → ℂ) k • e1 - (s0 : ℤ → ℂ) k • e0 =
            ((s1 : ℤ → ℂ) k - (s0 : ℤ → ℂ) k) • e1 + (s0 : ℤ → ℂ) k • (e1 - e0) := by
          rw [sub_smul, smul_sub]; abel
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
      calc exp (ρ * |(k : ℝ) / N|) * ‖(s1 : ℤ → ℂ) k • e1 - (s0 : ℤ → ℂ) k • e0‖
          ≤ exp (ρ * |(k : ℝ) / N|) * (‖(s1 : ℤ → ℂ) k - (s0 : ℤ → ℂ) k‖ * ‖e1‖ + ‖(s0 : ℤ → ℂ) k‖ * ‖e1 - e0‖) :=
            mul_le_mul_of_nonneg_left htri (exp_pos _).le
        _ = _ := by ring
    calc _ ≤ ∑' k : ℤ, ((exp (ρ * |(k : ℝ) / N|) * ‖((s1 - s0 : WienerPer N ρ ℂ) : ℤ → ℂ) k‖) * ‖e1‖ +
              (exp (ρ * |(k : ℝ) / N|) * ‖(s0 : ℤ → ℂ) k‖) * ‖e1 - e0‖) :=
            hsum_L.tsum_le_tsum hle ((hsum1.mul_right _).add (hsum2.mul_right _))
      _ = (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖((s1 - s0 : WienerPer N ρ ℂ) : ℤ → ℂ) k‖) * ‖e1‖ +
          (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖(s0 : ℤ → ℂ) k‖) * ‖e1 - e0‖ := by
            rw [(hsum1.mul_right _).tsum_add (hsum2.mul_right _), tsum_mul_right, tsum_mul_right]
      _ = ‖s1 - s0‖ * ‖e1‖ + ‖s0‖ * ‖e1 - e0‖ := by rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm]
  have hcont_rhs : Continuous (fun η : ℝ =>
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ +
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η) : JetC i lo hi) - JetC.expJet (2 * π * η₀)‖) :=
    ((hsl_cont.sub continuous_const).norm.mul
      (JetC.expJet_continuous.comp (continuous_const.mul continuous_id)).norm).add
      (continuous_const.mul ((JetC.expJet_continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).norm)
  have hval0 : ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀ - perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η₀) : JetC i lo hi)‖ +
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η₀‖ *
        ‖(JetC.expJet (2 * π * η₀) : JetC i lo hi) - JetC.expJet (2 * π * η₀)‖ = 0 := by simp
  have hnhds := (hcont_rhs.continuousAt (x := η₀)).eventually
    (Iio_mem_nhds (by dsimp only; rw [hval0]; exact hε))
  filter_upwards [hnhds] with η hη
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hnorm_split η) hη

/-- Continuity of `η ↦ expCompPer hρ (2π η) (F η) Z` when `F : ℝ → WienerPer N ρ (JetC i lo hi)` is continuous. -/
private lemma expCompPer_continuous_param {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    {F : ℝ → WienerPer N ρ (JetC i lo hi)} (hF : Continuous F)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    Continuous (fun η : ℝ => expCompPer hρ (2 * π * η) (F η) Z) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  let K : Set ℝ := Set.Icc (η₀ - 1) (η₀ + 1)
  have hK_mem : K ∈ 𝓝 η₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨MF, hMF_nn, hMF⟩ : ∃ MF ≥ 0, ∀ η ∈ K, ‖F η‖ ≤ MF := by
    obtain ⟨η₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith : η₀ - 1 ≤ η₀ + 1))
      hF.norm.continuousOn
    exact ⟨‖F η₁‖, norm_nonneg _, fun η hη => hmax hη⟩
  set W : ℝ := 2 * π * (|η₀| + 1)
  have hW_nn : 0 ≤ W := by positivity
  let term : ℕ → ℝ → WienerPer N ρ (JetC i lo hi) := fun n η =>
    ((I * ((2 * π * η : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) • powConvPer hρ (F η) Z n
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term n) K := fun n => by
    have hsc : Continuous (fun η : ℝ => (I * ((2 * π * η : ℝ) : ℂ)) ^ n / (Nat.factorial n : ℂ)) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).pow n).div_const _
    have hpow : Continuous (fun η : ℝ => powConvPer hρ (F η) Z n) :=
      cont_uncurry2_per (powConvPer_continuous hρ n) hF continuous_const
    exact (hsc.smul hpow).continuousOn
  let u : ℕ → ℝ := fun n => MF * (W * ‖Z‖) ^ n / (Nat.factorial n : ℝ)
  have hu_sum : Summable u :=
    ((Real.summable_pow_div_factorial (W * ‖Z‖)).mul_left MF).congr fun n => by dsimp only [u]; ring
  have hu_bd : ∀ n : ℕ, ∀ η ∈ K, ‖term n η‖ ≤ u n := fun n η hη => by
    dsimp only [term, u]
    rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    have hη_abs : |2 * π * η| ≤ W := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hle : |η| ≤ |η₀| + 1 := by
        rw [Set.mem_Icc] at hη
        have : |η - η₀| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [abs_sub_abs_le_abs_sub η η₀]
      dsimp only [W]; gcongr
    calc |2 * π * η| ^ n / (Nat.factorial n : ℝ) * ‖powConvPer hρ (F η) Z n‖
        ≤ W ^ n / (Nat.factorial n : ℝ) * (‖F η‖ * ‖Z‖ ^ n) :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hη_abs n) (Nat.cast_nonneg _))
            (powConvPer_norm_le hρ (F η) Z n) (norm_nonneg _) (by positivity)
      _ ≤ W ^ n / (Nat.factorial n : ℝ) * (MF * ‖Z‖ ^ n) := by gcongr; exact hMF η hη
      _ = MF * (W * ‖Z‖) ^ n / (Nat.factorial n : ℝ) := by rw [mul_pow W ‖Z‖]; ring
  exact (continuousOn_tsum hterm_cont hu_sum hu_bd).continuousAt hK_mem

/-- **Late periodic vertical-Fourier field composition `fieldCompPer`** in `WienerPer N ρ (JetC i lo hi)`:
realizes `perField2D(x, y + Z(x, y))` directly in `WienerPer N ρ (JetC i lo hi)`! -/
def fieldCompPer {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (lam : ℝ) (hN : 0 < N) (Λ₂ : ℝ)
    (Z : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  ∫ η in Set.Icc (-Λ₀) Λ₀,
    expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z

lemma fieldCompPer_integrableOn {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    IntegrableOn (fun η : ℝ => expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z)
      (Set.Icc (-Λ₀) Λ₀) volume :=
  (expCompPer_continuous_param hρ
    (perFieldSliceJet_continuous_eta ϱ hRb hΛ₀ hf hlam hN hρ hΛ₂) Z).continuousOn.integrableOn_Icc

/-- Norm bound for `fieldCompPer`. -/
theorem fieldCompPer_norm_le {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    ‖fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z‖ ≤
      exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
        ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ := by
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) =
      ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
    simp_rw [scalarSliceLine_norm_eq]
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
      (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
      rw [freqBox2D_eq_preimage]
      exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
    have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
        ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
      have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
        ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
      rw [heq]; exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
  unfold fieldCompPer
  refine (norm_integral_le_integral_norm _).trans ?_
  set C := exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ))
  have hmono : (∫ η in Set.Icc (-Λ₀) Λ₀,
        ‖expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z‖) ≤
      ∫ η in Set.Icc (-Λ₀) Λ₀, C * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
    refine setIntegral_mono_on (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z).norm
      ((scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf).norm.continuousOn.integrableOn_Icc.const_mul C)
      measurableSet_Icc fun η hη => ?_
    have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
    have h1 := expCompPer_norm_le hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z
    have h2 := perFieldSliceJet_norm_le (i := i) (lo := lo) (hi := hi) ϱ hRb hΛ₀ hf hlam hN hρ hΛ₂ η
    have h3 : |2 * π * η| = 2 * π * |η| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [h3] at h1
    calc ‖expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z‖
        ≤ ‖perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η‖ *
            exp (2 * π * |η| * ‖Z‖) := h1
      _ ≤ (exp (ρ * Λ₂ + 2 * π * |η|) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
            ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) * exp (2 * π * |η| * ‖Z‖) :=
            mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = (exp (ρ * Λ₂ + 2 * π * |η| * (1 + ‖Z‖)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ))) *
            ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
            have : exp (ρ * Λ₂ + 2 * π * |η|) * exp (2 * π * |η| * ‖Z‖) =
                exp (ρ * Λ₂ + 2 * π * |η| * (1 + ‖Z‖)) := by rw [← exp_add]; congr 1; ring
            calc _ = (exp (ρ * Λ₂ + 2 * π * |η|) * exp (2 * π * |η| * ‖Z‖)) * (lam * Rb / π) *
                  (2 * Λ₂ + 1 / (N : ℝ)) * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by ring
              _ = _ := by rw [this]
      _ ≤ C * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by dsimp only [C]; gcongr
  refine hmono.trans ?_
  rw [integral_const_mul, hfub]

/-- Lipschitz bound in `Z` for `fieldCompPer`. -/
theorem fieldCompPer_lip_Z {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ R : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    {Z₁ Z₂ : WienerPer N ρ (JetC i lo hi)} (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R) :
    ‖fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z₁ - fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z₂‖ ≤
      (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
        (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) *
        ‖Z₁ - Z₂‖ := by
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hfub : (∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) =
      ∫ w in freqBox2D Λ₀, ‖Fhat w‖ := by
    simp_rw [scalarSliceLine_norm_eq]
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
      (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
        ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
    have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
        (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
      rw [freqBox2D_eq_preimage]
      exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
    have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
        ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
      have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
        ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
      rw [heq]; exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]
  have hi1 := fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z₁
  have hi2 := fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z₂
  unfold fieldCompPer
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ?_
  set C := (2 * π * Λ₀) * exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + R)) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * ‖Z₁ - Z₂‖
  have hmono : (∫ η in Set.Icc (-Λ₀) Λ₀,
        ‖expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z₁ -
          expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z₂‖) ≤
      ∫ η in Set.Icc (-Λ₀) Λ₀, C * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
    refine setIntegral_mono_on (hi1.sub hi2).norm
      ((scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf).norm.continuousOn.integrableOn_Icc.const_mul C)
      measurableSet_Icc fun η hη => ?_
    have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
    have h1 := expCompPer_lip hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z₁ Z₂ hZ1 hZ2
    have h2 := perFieldSliceJet_norm_le (i := i) (lo := lo) (hi := hi) ϱ hRb hΛ₀ hf hlam hN hρ hΛ₂ η
    have h3 : |2 * π * η| = 2 * π * |η| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [h3] at h1
    calc ‖expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z₁ -
            expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z₂‖
        ≤ ‖perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η‖ *
            ((2 * π * |η|) * exp (2 * π * |η| * R)) * ‖Z₁ - Z₂‖ := h1.trans_eq (by ring)
      _ ≤ (exp (ρ * Λ₂ + 2 * π * |η|) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) *
            ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) * ((2 * π * |η|) * exp (2 * π * |η| * R)) * ‖Z₁ - Z₂‖ := by gcongr
      _ = ((2 * π * |η|) * exp (ρ * Λ₂ + 2 * π * |η| * (1 + R)) * (lam * Rb / π) *
            (2 * Λ₂ + 1 / (N : ℝ)) * ‖Z₁ - Z₂‖) * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
            have : exp (ρ * Λ₂ + 2 * π * |η|) * exp (2 * π * |η| * R) =
                exp (ρ * Λ₂ + 2 * π * |η| * (1 + R)) := by rw [← exp_add]; congr 1; ring
            calc _ = (2 * π * |η|) * (exp (ρ * Λ₂ + 2 * π * |η|) * exp (2 * π * |η| * R)) *
                  (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ)) * ‖Z₁ - Z₂‖ * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by ring
              _ = _ := by rw [this]
      _ ≤ C * ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by dsimp only [C]; gcongr
  refine hmono.trans ?_
  rw [integral_const_mul, hfub]
  dsimp only [C]; ring_nf; exact le_rfl

/-- Difference of `fieldCompPer` in `f` (linearity in `f`). -/
lemma fieldCompPer_sub_f {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : ContinuousOn f₁ (sqrSet (2 * Rb)))
    (hf₂ : ContinuousOn f₂ (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    fieldCompPer hρ ϱ hRb hΛ₀ hf₁ lam hN Λ₂ Z - fieldCompPer hρ ϱ hRb hΛ₀ hf₂ lam hN Λ₂ Z =
      fieldCompPer hρ ϱ hRb hΛ₀ (hf₁.sub hf₂) lam hN Λ₂ Z := by
  unfold fieldCompPer
  rw [← integral_sub (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf₁ hlam hN hΛ₂ Z)
    (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf₂ hlam hN hΛ₂ Z)]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  rw [← expCompPer_sub_left]
  congr 1
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub
    (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₁ lam hN Λ₂ η)
    (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf₂ lam hN Λ₂ η)) k
  rw [hsub, Pi.sub_apply, perFieldSliceJet_apply, perFieldSliceJet_apply, perFieldSliceJet_apply, ← sub_smul]
  congr 1
  unfold perFieldSlice
  rw [← scalarSliceLine_sub_f, perLineToPer_sub]
  exact ((ae_perWeight_iff _).1 (Lp.coeFn_sub _ _) k).symm

/-- Difference of `fieldCompPer` in `lam` (for `Gb_cont` and `Gb_tendsto`!). -/
theorem fieldCompPer_sub_lam_norm_le {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam₁ lam₂ : ℝ} (hlam1 : 0 < lam₁) (hlam2 : 0 < lam₂) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    ‖fieldCompPer hρ ϱ hRb hΛ₀ hf lam₁ hN Λ₂ Z - fieldCompPer hρ ϱ hRb hΛ₀ hf lam₂ hN Λ₂ Z‖ ≤
      exp (2 * π * Λ₀ * (1 + ‖Z‖)) *
        ∫ η in Set.Icc (-Λ₀) Λ₀,
          ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ := by
  have hi1 := fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam1 hN hΛ₂ Z
  have hi2 := fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam2 hN hΛ₂ Z
  unfold fieldCompPer
  rw [← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcont_sl : ∀ lam : ℝ, 0 < lam → Continuous (fun η : ℝ => perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η) :=
    fun lam hlam => contOn_comp_const_pair (perLineToPer_continuousOn (F := ℂ) ϱ hRb hN hρ hΛ₂)
      lam (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf) fun _ => ⟨hlam, trivial⟩
  have hint_rhs : IntegrableOn (fun η : ℝ =>
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖)
      (Set.Icc (-Λ₀) Λ₀) volume :=
    ((hcont_sl lam₁ hlam1).sub (hcont_sl lam₂ hlam2)).norm.continuousOn.integrableOn_Icc
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hi1.sub hi2).norm (hint_rhs.const_mul _) measurableSet_Icc fun η hη => ?_
  have hη_abs : |η| ≤ Λ₀ := abs_le.2 hη
  rw [← expCompPer_sub_left]
  have h1 := expCompPer_norm_le hρ (2 * π * η)
    (perFieldSliceJet ϱ hRb hΛ₀ hf lam₁ hN Λ₂ η - perFieldSliceJet ϱ hRb hΛ₀ hf lam₂ hN Λ₂ η) Z
  have h3 : |2 * π * η| = 2 * π * |η| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [h3] at h1
  have hslice_norm : ‖perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam₁ hN Λ₂ η -
      perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam₂ hN Λ₂ η‖ =
      ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ *
        ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ := by
    rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hsub1 := (ae_perWeight_iff _).1 (Lp.coeFn_sub
      (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam₁ hN Λ₂ η)
      (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam₂ hN Λ₂ η)) k
    have hsub2 := (ae_perWeight_iff _).1 (Lp.coeFn_sub
      (perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η) (perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η)) k
    rw [hsub1, Pi.sub_apply, perFieldSliceJet_apply, perFieldSliceJet_apply, ← sub_smul, norm_smul,
      hsub2, Pi.sub_apply]
    ring
  have hj : ‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ ≤ exp (2 * π * |η|) := by
    have h := JetC.expJet_norm_le (i := i) (lo := lo) (hi := hi) (2 * π * η)
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  calc ‖expCompPer hρ (2 * π * η) _ Z‖
      ≤ (‖(JetC.expJet (2 * π * η) : JetC i lo hi)‖ *
          ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖) *
          exp (2 * π * |η| * ‖Z‖) := by rw [← hslice_norm]; exact h1
    _ ≤ (exp (2 * π * |η|) *
          ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖) *
          exp (2 * π * |η| * ‖Z‖) := by gcongr
    _ = exp (2 * π * |η| * (1 + ‖Z‖)) *
          ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ := by
          have : exp (2 * π * |η|) * exp (2 * π * |η| * ‖Z‖) = exp (2 * π * |η| * (1 + ‖Z‖)) := by
            rw [← exp_add]; congr 1; ring
          calc _ = (exp (2 * π * |η|) * exp (2 * π * |η| * ‖Z‖)) *
                ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ := by ring
            _ = _ := by rw [this]
    _ ≤ exp (2 * π * Λ₀ * (1 + ‖Z‖)) *
          ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ := by gcongr

/-- `fieldCompPer` preserves `IsRealPer`. -/
theorem fieldCompPer_isReal {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    {Z : WienerPer N ρ (JetC i lo hi)} (hZ : IsRealPer Z) :
    IsRealPer (fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z) := by
  rw [isRealPer_iff_conjFlipPer]
  unfold fieldCompPer
  rw [← conjFlipPer.integral_comp_comm (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z)]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Icc (-Λ₀) Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀)) := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (-Λ₀) Λ₀ = Set.Icc (-Λ₀) Λ₀ := by
      ext η; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg_apply]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    conv_lhs => rw [← hpre]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
  rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun η => expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z)]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  have hslice_sc : ∀ k : ℤ,
      starRingEnd ℂ ((perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η : ℤ → ℂ) (-k)) =
        (perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ (-η) : ℤ → ℂ) k := by
    intro k
    unfold perFieldSlice
    rw [perLineToPer_apply, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
    split_ifs with hle
    · unfold perLineCoeff
      rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
      refine congrArg (fun z => ((lam * Rb / (2 * π * N) : ℝ) : ℂ) * z) ?_
      change Complex.conjCLE.toContinuousLinearMap
        (∫ ξ : ℝ, bumpHat ϱ (Rb * (lam * ((-k : ℤ) : ℝ) / (2 * π * N) - ξ)) •
          (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        (perLineCoeff_integrable ϱ Rb lam N (scalarSliceLine ϱ hRb hΛ₀ hf η) (-k))]
      have hmpR : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      rw [← hmpR.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ξ : ℝ => bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
          (scalarSliceLine ϱ hRb hΛ₀ hf (-η) : ℝ → ℂ) ξ)]
      refine integral_congr_ae ?_
      filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η,
        hmpR.quasiMeasurePreserving.ae (scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf (-η))] with ξ h1 h2
      simp only [MeasurableEquiv.neg_apply] at h2 ⊢
      change starRingEnd ℂ (bumpHat ϱ (Rb * (lam * (-(k : ℝ)) / (2 * π * N) - ξ)) *
        (scalarSliceLine ϱ hRb hΛ₀ hf η : ℝ → ℂ) ξ) =
        bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - -ξ)) *
        (scalarSliceLine ϱ hRb hΛ₀ hf (-η) : ℝ → ℂ) (-ξ)
      rw [h1, h2]
      by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
      · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξn, map_mul, bumpHat_conj]
        have harg2 : Rb * (lam * -(k : ℝ) / (2 * π * N) - ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - -ξ)) := by ring
        rw [harg2, bumpHat_even, e2ProdCLE_symm_neg_swap, neg_neg,
          fourier2D_real_conj (cutField2D ϱ Rb f) (e2ProdCLE.symm (ξ, η))]
      · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξn]; simp
    · simp
  have hslice : conjFlipPer (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η) =
      perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ (-η) := by
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    rw [conjFlipPer_apply, perFieldSliceJet_apply, perFieldSliceJet_apply,
      JetC.conjJet_smul, JetC.conjJet_expJet, hslice_sc k]
    have harg : -(2 * π * η) = 2 * π * -η := by ring
    rw [harg]
  have hcf_smul : ∀ (c : ℂ) (v : WienerPer N ρ (JetC i lo hi)),
      conjFlipPer (c • v) = (starRingEnd ℂ c) • conjFlipPer v := fun c v => by
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c v) (-k)
    have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_smul (starRingEnd ℂ c) (conjFlipPer v)) k
    rw [conjFlipPer_apply, h1, Pi.smul_apply, h2, Pi.smul_apply, conjFlipPer_apply, JetC.conjJet_smul]
  simp only [MeasurableEquiv.neg_apply]
  unfold expCompPer
  rw [conjFlipPer.map_tsum (expCompPer_summable hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z).of_norm]
  refine tsum_congr fun n => ?_
  rw [hcf_smul, conjFlipPer_powConv, hslice, (isRealPer_iff_conjFlipPer Z).1 hZ]
  congr 1
  rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
  have harg : (2 * π * (-η) : ℝ) = -(2 * π * η) := by ring
  rw [harg, Complex.ofReal_neg]; ring

/-- `fieldCompPer` preserves `IsOddPer` when `f` is odd and `Z` is `IsOddPer`. -/
theorem fieldCompPer_isOdd {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    (hodd : ∀ p ∈ sqrSet (2 * Rb), f (-p) = -f p)
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    {Z : WienerPer N ρ (JetC i lo hi)} (hZ : IsOddPer Z) :
    IsOddPer (fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z) := by
  rw [isOddPer_iff_negFlipPer]
  unfold fieldCompPer
  rw [← negFlipPer.integral_comp_comm (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z), ← integral_neg]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Icc (-Λ₀) Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀)) := by
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Icc (-Λ₀) Λ₀ = Set.Icc (-Λ₀) Λ₀ := by
      ext η; simp only [Set.mem_preimage, Set.mem_Icc, MeasurableEquiv.neg_apply]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    conv_lhs => rw [← hpre]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
  rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun η => -(expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z))]
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  have hFhat_odd : ∀ w : E2, 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) (-w) =
      -(𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w) := fun w => by
    have h1 := fourier2D_odd_imag (cutField2D_odd ϱ Rb hodd) w
    have h2 := fourier2D_real_conj (cutField2D ϱ Rb f) w
    rw [h2]; exact Complex.ext (by simp [h1]) (by simp)
  have hslice : negFlipPer (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η) =
      -(perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ (-η)) := by
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    have hneg := (ae_perWeight_iff _).1
      (Lp.coeFn_neg (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ (-η))) k
    rw [negFlipPer_apply, hneg, Pi.neg_apply, perFieldSliceJet_apply, perFieldSliceJet_apply,
      JetC.negJet_smul, JetC.negJet_expJet, ← neg_smul]
    have harg : -(2 * π * η) = 2 * π * -η := by ring
    rw [harg]
    congr 1
    unfold perFieldSlice
    rw [perLineToPer_apply, perLineToPer_apply, Int.cast_neg, neg_div, abs_neg]
    split_ifs with hle
    · unfold perLineCoeff
      rw [smul_eq_mul, smul_eq_mul, ← mul_neg]
      congr 1
      rw [← integral_neg]
      have hmpR : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      rw [← hmpR.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ξ : ℝ => -(bumpHat ϱ (Rb * (lam * (k : ℝ) / (2 * π * N) - ξ)) •
          (scalarSliceLine ϱ hRb hΛ₀ hf (-η) : ℝ → ℂ) ξ))]
      refine integral_congr_ae ?_
      filter_upwards [scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf η,
        hmpR.quasiMeasurePreserving.ae (scalarSliceLine_ae_eq ϱ hRb hΛ₀ hf (-η))] with ξ h1 h2
      simp only [MeasurableEquiv.neg_apply] at h2 ⊢
      rw [h1, h2]
      by_cases hξ : ξ ∈ Set.Icc (-Λ₀) Λ₀
      · have hξn : -ξ ∈ Set.Icc (-Λ₀) Λ₀ := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
        rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξn, smul_eq_mul, smul_eq_mul]
        have harg2 : Rb * (lam * -(k : ℝ) / (2 * π * N) - ξ) = -(Rb * (lam * (k : ℝ) / (2 * π * N) - -ξ)) := by ring
        rw [Int.cast_neg, harg2, bumpHat_even, e2ProdCLE_symm_neg_swap, hFhat_odd, mul_neg, neg_neg, neg_neg]
      · have hξn : -ξ ∉ Set.Icc (-Λ₀) Λ₀ := fun h => hξ ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξn]; simp
    · simp
  have hnf_smul : ∀ (c : ℂ) (v : WienerPer N ρ (JetC i lo hi)),
      negFlipPer (c • v) = c • negFlipPer v := fun c v => by
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c v) (-k)
    have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (negFlipPer v)) k
    rw [negFlipPer_apply, h1, Pi.smul_apply, h2, Pi.smul_apply, negFlipPer_apply, JetC.negJet_smul]
  have hpow_neg_p : ∀ (A B : WienerPer N ρ (JetC i lo hi)) (n : ℕ),
      powConvPer hρ (-A) (-B) n = -(((-1 : ℂ) ^ n) • powConvPer hρ A B n) := fun A B n => by
    induction n with
    | zero => simp [powConvPer]
    | succ k ih =>
      simp only [powConvPer]
      rw [ih, show -B = (-1 : ℂ) • B by simp,
        show -(((-1 : ℂ) ^ k) • powConvPer hρ A B k) = (-((-1 : ℂ) ^ k)) • powConvPer hρ A B k by simp [neg_smul],
        wienerPerConv_smul_left, wienerPerConv_smul_right, smul_smul, pow_succ, ← neg_smul]
      congr 1; ring
  simp only [MeasurableEquiv.neg_apply]
  unfold expCompPer
  rw [negFlipPer.map_tsum (expCompPer_summable hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z).of_norm,
    ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [hnf_smul, negFlipPer_powConv, hslice, (isOddPer_iff_negFlipPer Z).1 hZ, hpow_neg_p,
    smul_neg, smul_smul]
  congr 2
  have harg : (2 * π * (-η) : ℝ) = -(2 * π * η) := by ring
  rw [harg, Complex.ofReal_neg,
    show I * -↑(2 * π * η) = (I * ↑(2 * π * η)) * (-1) by ring, mul_pow]
  ring

/-- **Exact physical-space evaluation identity for `fieldCompPer`**:
for real `Z : WienerPer N ρ (JetC i lo hi)`,
`((wienerPerEval (fieldCompPer ... Z) x).val 0 y).re = perField2D ... (x, y + Z(x, y))`! -/
theorem fieldCompPer_eval_zero {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump) {Rb Λ₀ : ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam : ℝ} (hlam : 0 < lam) (hN : 0 < N) {Λ₂ : ℝ} (hΛ₂ : 0 ≤ Λ₂)
    {Z : WienerPer N ρ (JetC i lo hi)} (hZ : IsRealPer Z) (x : ℝ) (y : Eset lo hi) :
    ((wienerPerEval (fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z) x).val 0 y).re =
      perField2D ϱ hRb hΛ₀ hf lam hN Λ₂ (x, y.1 + ((wienerPerEval Z x).val 0 y).re) := by
  let evC : WienerPer N ρ (JetC i lo hi) →L[ℂ] ℂ := wienerPerPtCLM hρ x y
  let evR : WienerPer N ρ (JetC i lo hi) →L[ℝ] ℝ := Complex.reCLM.comp (evC.restrictScalars ℝ)
  change evR (fieldCompPer hρ ϱ hRb hΛ₀ hf lam hN Λ₂ Z) = _
  unfold fieldCompPer
  rw [← evR.integral_comp_comm (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z)]
  set zR : ℝ := ((wienerPerEval Z x).val 0 y).re
  have hzC : (wienerPerEval Z x).val 0 y = (zR : ℂ) :=
    Complex.ext rfl (by simp [isRealPer_eval_im_zero hρ hZ x y])
  have hint_outer : IntegrableOn (fun η : ℝ =>
      evC (expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z)) (Set.Icc (-Λ₀) Λ₀) volume :=
    (evC.restrictScalars ℝ).integrable_comp (fieldCompPer_integrableOn hρ ϱ hRb hΛ₀ hf hlam hN hΛ₂ Z)
  have hre := Complex.reCLM.integral_comp_comm hint_outer
  change (∫ η in Set.Icc (-Λ₀) Λ₀,
    Complex.reCLM (evC (expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z))) = _
  rw [hre, Complex.reCLM_apply]
  unfold perField2D
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun η _ => ?_
  change (wienerPerEval (expCompPer hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z) x).val 0 y = _
  rw [expCompPer_eval_zero hρ (2 * π * η) (perFieldSliceJet ϱ hRb hΛ₀ hf lam hN Λ₂ η) Z x y, hzC]
  -- Evaluate `(wienerPerEval (perFieldSliceJet ... η) x).val 0 y = wienerPerEval (perFieldSlice ... η) x * exp(2π i η y)`
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  have hsum_sl : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) •
      (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η : ℤ → JetC i lo hi) k) := by
    refine summable_of_ne_finset_zero (s := perModeFinset N Λ₂) fun k hk => ?_
    have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (mem_perModeFinset_of_le hN hle)
    rw [perFieldSliceJet_apply, perFieldSlice, perLineToPer_apply, ite_eq_right (fun h => (hnot h).elim), zero_smul, smul_zero]
  have hL : (wienerPerEval (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η) x).val 0 y =
      wienerPerEval (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η) x * Complex.exp (I * ↑(2 * π * η) * ↑y.1) := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) •
      (perFieldSliceJet (i := i) (lo := lo) (hi := hi) (ρ := ρ) ϱ hRb hΛ₀ hf lam hN Λ₂ η : ℤ → JetC i lo hi) k) = _
    rw [ev0.map_tsum hsum_sl]
    unfold wienerPerEval
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [ev0.map_smul, perFieldSliceJet_apply, ev0.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hexp0 : ev0 (JetC.expJet (i := i) (lo := lo) (hi := hi) (2 * π * η)) =
        Complex.exp (I * ↑(2 * π * η) * ↑y.1) := by
      change (I * ↑(2 * π * η)) ^ (0 : ℕ) * Complex.exp (I * ↑(2 * π * η) * ↑y.1) = _
      rw [pow_zero, one_mul]
    rw [hexp0]
    have hcoeff_eq : (perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η : ℤ → ℂ) k =
        (perFieldSlice ϱ hRb hΛ₀ hf lam hN 0 Λ₂ η : ℤ → ℂ) k := by
      simp only [perFieldSlice, perLineToPer_apply]
    rw [hcoeff_eq]; ring
  rw [hL, mul_assoc, ← Complex.exp_add, mul_comm]
  congr 1
  congr 1; push_cast; ring

end LateFieldPer

end SQG.Slow
