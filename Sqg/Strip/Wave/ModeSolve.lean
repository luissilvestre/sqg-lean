/-
Helper file for `Sqg/Strip/Wave.lean` (Batch 4, Lemma 8.1 `SQG.series` and `SQG.series_torus`):
Mode-`k` (`k ≥ 1`) linear inversion of `(j h - 𝓛) Z = g` on `OddGraph` single-harmonic modes
for both the strip shear (`GoodShear`) and the square-torus family (`SquareFam`):

- Part 1: `modeFun k A B`, `OddGraph`, `CmLe`, and `flatL` action via `WaveCosine.dxT_flat_trig`;
- Part 2: `contDiff_p_mul_of_contDiffOn_E` (zero-extension smoothness of `p * g` from `E` to `ℝ`);
- Part 3: Generic `Lp` Hilbert-space operator bridge (`shearOpCLM`) and `WaveInvert` L² solvers
  (`solve_pair_coercive_L2` for `k ≥ 2`, `solve_pair_resonant_L2` for `k = 1, j ≥ 2`);
- Part 4: Algebraic recovery `modeA`/`modeB` and `C^m` bootstrap (`solve_mode_strip`,
  `solve_mode_torus`) via `WaveFourier.bootstrap_gkerT_system`, with `A, B` and `L₀` completely
  independent of the derivative order `m`.
-/
import Sqg.Strip.Wave.SaddleSign
import Sqg.Strip.Wave.Invert

open Real Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG.WaveMode

/-! ### Part 1: Single-harmonic modes `modeFun`, symmetry, `CmLe`, and `flatL` action -/

/-- Single-harmonic `OddGraph` ansatz `-(cos(k x) A(y)) + sin(k x) B(y)`. -/
def modeFun (k : ℕ) (A B : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(cos ((k : ℝ) * q.1) * A q.2) + sin ((k : ℝ) * q.1) * B q.2

lemma oddGraph_modeFun {k : ℕ} {A B : ℝ → ℝ}
    (hA : ∀ y, A (-y) = -A y) (hB : ∀ y, B (-y) = B y) :
    OddGraph (modeFun k A B) := by
  intro q
  dsimp only [modeFun, Prod.fst_neg, Prod.snd_neg]
  rw [mul_neg, Real.cos_neg, Real.sin_neg, hA, hB]
  ring

lemma perX_one_modeFun (k : ℕ) (A B : ℝ → ℝ) : PerX 1 (modeFun k A B) := by
  intro q
  dsimp only [modeFun]
  have harg : (k : ℝ) * (q.1 + 2 * π * 1) = (k : ℝ) * q.1 + (k : ℕ) * (2 * π) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma half_shift_modeFun (k : ℕ) (A B : ℝ → ℝ) (q : ℝ × ℝ) :
    modeFun k A B (q.1 + π, q.2) = (-1 : ℝ) ^ k * modeFun k A B q := by
  dsimp only [modeFun]
  have harg : (k : ℝ) * (q.1 + π) = (k : ℝ) * q.1 + (k : ℕ) * π := by ring
  rw [harg, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  ring

/-- `iteratedDeriv i (fun x => cos (k * x))` and `sin (k * x)` are bounded by `k^i` for `k ≥ 1`. -/
lemma abs_iteratedDeriv_cos_mul_le {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (x : ℝ) :
    |iteratedDeriv i (fun t : ℝ => cos ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ i := by
  have h1 : iteratedDeriv i (fun t : ℝ => cos ((k : ℝ) * t)) x =
      (k : ℝ) ^ i * iteratedDeriv i Real.cos ((k : ℝ) * x) :=
    congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_cos.of_le le_top) (k : ℝ)) x
  rw [h1, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k)]
  exact (mul_le_mul_of_nonneg_left (WaveZ1.abs_iteratedDeriv_cos_le i _) (by positivity)).trans
    (by rw [mul_one])

lemma abs_iteratedDeriv_sin_mul_le {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (x : ℝ) :
    |iteratedDeriv i (fun t : ℝ => sin ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ i := by
  have h1 : iteratedDeriv i (fun t : ℝ => sin ((k : ℝ) * t)) x =
      (k : ℝ) ^ i * iteratedDeriv i Real.sin ((k : ℝ) * x) :=
    congrFun (iteratedDeriv_comp_const_mul (Real.contDiff_sin.of_le le_top) (k : ℝ)) x
  rw [h1, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k)]
  exact (mul_le_mul_of_nonneg_left (WaveZ1.abs_iteratedDeriv_sin_le i _) (by positivity)).trans
    (by rw [mul_one])

/-- `CmLe P m (modeFun k A B)` from `C^m` bounds on `A` and `B` on `P.E` (via extensions `A_ext, B_ext`
on `ℝ`). -/
lemma CmLe_modeFun_of_ext {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {k m : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 ≤ M)
    {A B A_ext B_ext : ℝ → ℝ}
    (hA_cd : ContDiff ℝ m A_ext) (hA_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i A_ext y| ≤ M)
    (hA_eq : ∀ y ∈ P.E, A y = A_ext y)
    (hB_cd : ContDiff ℝ m B_ext) (hB_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i B_ext y| ≤ M)
    (hB_eq : ∀ y ∈ P.E, B y = B_ext y) :
    CmLe P m (modeFun k A B) (2 * (2 ^ m * ((k : ℝ) ^ m * M))) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcos_cd : ContDiff ℝ m (fun x : ℝ => cos ((k : ℝ) * x)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hsin_cd : ContDiff ℝ m (fun x : ℝ => sin ((k : ℝ) * x)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hcos_bdd : ∀ i ≤ m, ∀ x, |iteratedDeriv i (fun t : ℝ => cos ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ m :=
    fun i hi x => (abs_iteratedDeriv_cos_mul_le hk i x).trans (pow_le_pow_right₀ hk1 hi)
  have hsin_bdd : ∀ i ≤ m, ∀ x, |iteratedDeriv i (fun t : ℝ => sin ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ m :=
    fun i hi x => (abs_iteratedDeriv_sin_mul_le hk i x).trans (pow_le_pow_right₀ hk1 hi)
  have h1 : CmLe P m (fun q : ℝ × ℝ => -(cos ((k : ℝ) * q.1) * A_ext q.2))
      (2 ^ m * (k : ℝ) ^ m * M) :=
    WaveZ1.CmLe_neg hlo hlt (WaveZ1.CmLe_of_mul_fst_snd hlo hlt (by positivity) hM
      hcos_cd hA_cd hcos_bdd (fun i hi y _ => hA_bdd i hi y))
  have h2 : CmLe P m (fun q : ℝ × ℝ => sin ((k : ℝ) * q.1) * B_ext q.2)
      (2 ^ m * (k : ℝ) ^ m * M) :=
    WaveZ1.CmLe_of_mul_fst_snd hlo hlt (by positivity) hM hsin_cd hB_cd hsin_bdd
      (fun i hi y _ => hB_bdd i hi y)
  have hsum : CmLe P m (modeFun k A_ext B_ext) (2 * (2 ^ m * ((k : ℝ) ^ m * M))) := by
    have h := WaveZ1.CmLe_add hlo hlt h1 h2
    have hCeq : 2 ^ m * (k : ℝ) ^ m * M + 2 ^ m * (k : ℝ) ^ m * M = 2 * (2 ^ m * ((k : ℝ) ^ m * M)) := by ring
    rw [hCeq] at h
    exact h
  exact WaveZ1.CmLe_congr hlo hlt (fun q hq => by
    dsimp only [modeFun]; rw [hA_eq q.2 hq, hB_eq q.2 hq]) hsum

/-- Exact action of `flatL ϱ S.P lamf 0` on `modeFun k A B` when `A` is odd, `B` is even,
and `A, B` are `L²` on `S.P.E`. -/
lemma flatL_modeFun_strip (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} (hlam : 0 < lamf) {k : ℕ} (hk : 1 ≤ k)
    {A B : ℝ → ℝ} (hA_odd : ∀ y, A (-y) = -A y) (hB_even : ∀ y, B (-y) = B y)
    (hA_L2 : MemLp A 2 (volume.restrict S.P.E)) (hB_L2 : MemLp B 2 (volume.restrict S.P.E))
    {a : ℝ × ℝ} (ha : a.2 ∈ S.P.E) :
    flatL ϱ S.P lamf 0 (modeFun k A B) a =
      -(cos ((k : ℝ) * a.1) * ((k : ℝ) * lamf *
          (S.U a.2 * B a.2 -
            Real.sign a.2 * S.God ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * B t)) |a.2|))) +
      sin ((k : ℝ) * a.1) * ((k : ℝ) * lamf *
          (-S.U a.2 * A a.2 +
            S.Gev ((k : ℝ) * lamf) (fun t => S.P.φ t * (S.P.φ t * A t)) |a.2|)) := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hab : S.P.lo ≤ S.P.hi := hP.lo_lt_hi.le
  set κ : ℝ := (k : ℝ) * lamf
  have hκ : 0 < κ := mul_pos (Nat.cast_pos.mpr (by omega)) hlam
  -- `graphAZ ϱ none S.P lamf 0 0 0 (x, y) = S.U y`
  have hAZ : ∀ x : ℝ, graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) = S.U a.2 := by
    intro x
    unfold graphAZ graphA selfVel
    have hflat : physScalar S.P lamf (fun _ => 0) = fun w => S.P.b w.2 :=
      funext fun w => graphScalar_flat S.P hP (lamf * w.1, w.2)
    have hfl : fullVel ϱ (fun w => S.P.b w.2) (x / lamf, a.2) = (stripU S.P a.2, 0) :=
      (fullVel_flat ϱ S.P hP (x / lamf, a.2)).limUnder_eq
    simp only [hflat, add_zero, zero_mul, Prod.fst_zero, hfl, hS.hU]
  -- Derivative of `x ↦ S.U a.2 * modeFun k A B (x, a.2)`
  have hderiv1 : deriv (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
        modeFun k A B (x, a.2)) a.1 =
      S.U a.2 * ((k : ℝ) * sin ((k : ℝ) * a.1) * A a.2 + (k : ℝ) * cos ((k : ℝ) * a.1) * B a.2) := by
    have hfun : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
          modeFun k A B (x, a.2)) =
        fun x => S.U a.2 * (-(cos ((k : ℝ) * x) * A a.2) + sin ((k : ℝ) * x) * B a.2) :=
      funext fun x => by rw [hAZ x]; rfl
    rw [hfun]
    have hcos : HasDerivAt (fun x : ℝ => cos ((k : ℝ) * x)) (-sin ((k : ℝ) * a.1) * (k : ℝ)) a.1 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos ((k : ℝ) * a.1)).comp a.1
        ((hasDerivAt_id a.1).const_mul (k : ℝ))
    have hsin : HasDerivAt (fun x : ℝ => sin ((k : ℝ) * x)) (cos ((k : ℝ) * a.1) * (k : ℝ)) a.1 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((k : ℝ) * a.1)).comp a.1
        ((hasDerivAt_id a.1).const_mul (k : ℝ))
    have htot : HasDerivAt (fun x : ℝ => S.U a.2 * (-(cos ((k : ℝ) * x) * A a.2) + sin ((k : ℝ) * x) * B a.2))
        (S.U a.2 * (-(-sin ((k : ℝ) * a.1) * (k : ℝ) * A a.2) + cos ((k : ℝ) * a.1) * (k : ℝ) * B a.2)) a.1 :=
      (((hcos.mul_const (A a.2)).neg).add (hsin.mul_const (B a.2))).const_mul (S.U a.2)
    rw [htot.deriv]; ring
  -- `dxT` via `WaveCosine.dxT_flat_trig`
  obtain ⟨Mp, hMp1, hMp⟩ := WaveSaddle.strip_p_bounded hP
  have hp_cont : Continuous S.P.p := WaveSaddle.strip_p_continuous hP
  have hpA_L2 : MemLp (fun y => S.P.p y * A y) 2 (volume.restrict S.P.E) := by
    refine (hA_L2.const_mul Mp).mono (hp_cont.aestronglyMeasurable.mul hA_L2.aestronglyMeasurable) ?_
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ Mp by linarith)]
    exact mul_le_mul_of_nonneg_right (hMp y) (abs_nonneg _)
  have hpB_L2 : MemLp (fun y => S.P.p y * B y) 2 (volume.restrict S.P.E) := by
    refine (hB_L2.const_mul Mp).mono (hp_cont.aestronglyMeasurable.mul hB_L2.aestronglyMeasurable) ?_
    filter_upwards with y
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ Mp by linarith)]
    exact mul_le_mul_of_nonneg_right (hMp y) (abs_nonneg _)
  have hdxT : dxT ϱ none lamf S.P (fun _ => 0) (fun q => S.P.p q.2 * modeFun k A B q) a =
      (k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y')) +
      (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y')) := by
    have hrew : (fun q : ℝ × ℝ => S.P.p q.2 * modeFun k A B q) =
        fun q => -(cos ((k : ℝ) * q.1) * (S.P.p q.2 * A q.2)) +
          sin ((k : ℝ) * q.1) * (S.P.p q.2 * B q.2) :=
      funext fun q => by dsimp only [modeFun]; ring
    rw [hrew]
    exact WaveCosine.dxT_flat_trig ϱ hP hlam hk hpA_L2 hpB_L2 a ha
  -- Convert `∫_{P.E} gker κ (y - y') * (p y' * A y')` to `Gev` and `God`!
  have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := WaveCosine.profile_E_eq_union hlo
  have hker_L2 : MemLp (fun y' => gker κ (a.2 - y')) 2 (volume.restrict S.P.E) := by
    have ha_le : |a.2| ≤ S.P.hi := ha.2
    have h0 := WaveKernel.gker_sub_memLp hκ le_rfl (show -S.P.hi ≤ S.P.hi by linarith) (abs_le.mp ha_le)
    exact h0.1.mono_measure (Measure.restrict_mono (fun y' (hy' : y' ∈ S.P.E) => abs_le.mp hy'.2) le_rfl)
  have hGev_eq : ∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y') =
      S.Gev κ (fun t => S.P.φ t * (S.P.φ t * A t)) |a.2| := by
    have hint : IntegrableOn (fun y' => gker κ (a.2 - y') * (S.P.p y' * A y')) S.P.E :=
      hker_L2.integrable_mul hpA_L2
    rw [hE_eq, setIntegral_union (Set.disjoint_left.mpr fun y' h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Icc (hint.mono_set (by rw [hE_eq]; exact subset_union_left))
      (hint.mono_set (by rw [hE_eq]; exact subset_union_right))]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y' => gker κ (a.2 - y') * (S.P.p y' * A y')) (a := S.P.lo) (b := S.P.hi)
    rw [← hcomp]
    have hi1 : IntervalIntegrable (fun y' => gker κ (a.2 - -y') * (S.P.p (-y') * A (-y'))) volume S.P.lo S.P.hi := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
      have hker_neg : MemLp (fun y' => gker κ ((-a.2) - y')) 2 (volume.restrict S.P.E) := by
        have h0 := WaveKernel.gker_sub_memLp hκ le_rfl (show -S.P.hi ≤ S.P.hi by linarith)
          (abs_le.mp (by rw [abs_neg]; exact ha.2))
        exact h0.1.mono_measure (Measure.restrict_mono (fun y' (hy' : y' ∈ S.P.E) => abs_le.mp hy'.2) le_rfl)
      have hint_E : IntegrableOn (fun y' => gker κ ((-a.2) - y') * (S.P.p y' * A y')) S.P.E :=
        hker_neg.integrable_mul hpA_L2
      have hint_pos : IntegrableOn (fun y' => gker κ ((-a.2) - y') * (S.P.p y' * A y')) (Icc S.P.lo S.P.hi) :=
        hint_E.mono_set (by rw [hE_eq]; exact subset_union_right)
      refine hint_pos.congr_fun (fun y' _ => ?_) measurableSet_Icc
      dsimp only
      rw [sub_neg_eq_add, WaveSaddle.strip_p_odd hP y', hA_odd y',
        show (-a.2) - y' = -(a.2 + y') by ring, WaveKernel.gker_even]
      ring
    have hi2 : IntervalIntegrable (fun y' => gker κ (a.2 - y') * (S.P.p y' * A y')) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hint.mono_set (by rw [hE_eq]; exact subset_union_right))
    rw [← intervalIntegral.integral_add hi1 hi2]
    unfold Shear.Gev
    rw [hS.hg]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    have hy'_pos : 0 < y' := lt_of_lt_of_le hlo (uIcc_of_le hab ▸ hy').1
    have hpA_even : S.P.p (-y') * A (-y') = S.P.p y' * A y' := by
      rw [WaveSaddle.strip_p_odd hP y', hA_odd y']; ring
    rw [hpA_even, sub_neg_eq_add]
    have hgk : gker κ (a.2 + y') + gker κ (a.2 - y') = gker κ (|a.2| - y') + gker κ (|a.2| + y') := by
      rcases le_or_gt 0 a.2 with h0 | h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg h0, show -a.2 - y' = -(a.2 + y') by ring,
          show -a.2 + y' = -(a.2 - y') by ring, WaveKernel.gker_even, WaveKernel.gker_even]
    simp only [Profile.p, Real.sign_of_pos hy'_pos, one_mul, sq]
    linear_combination (S.P.φ y' * S.P.φ y' * A y') * hgk
  have hGod_eq : ∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y') =
      Real.sign a.2 * S.God κ (fun t => S.P.φ t * (S.P.φ t * B t)) |a.2| := by
    have hint : IntegrableOn (fun y' => gker κ (a.2 - y') * (S.P.p y' * B y')) S.P.E :=
      hker_L2.integrable_mul hpB_L2
    rw [hE_eq, setIntegral_union (Set.disjoint_left.mpr fun y' h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Icc (hint.mono_set (by rw [hE_eq]; exact subset_union_left))
      (hint.mono_set (by rw [hE_eq]; exact subset_union_right))]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y' => gker κ (a.2 - y') * (S.P.p y' * B y')) (a := S.P.lo) (b := S.P.hi)
    rw [← hcomp]
    have hi1 : IntervalIntegrable (fun y' => gker κ (a.2 - -y') * (S.P.p (-y') * B (-y'))) volume S.P.lo S.P.hi := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
      have hker_neg : MemLp (fun y' => gker κ ((-a.2) - y')) 2 (volume.restrict S.P.E) := by
        have h0 := WaveKernel.gker_sub_memLp hκ le_rfl (show -S.P.hi ≤ S.P.hi by linarith)
          (abs_le.mp (by rw [abs_neg]; exact ha.2))
        exact h0.1.mono_measure (Measure.restrict_mono (fun y' (hy' : y' ∈ S.P.E) => abs_le.mp hy'.2) le_rfl)
      have hint_E : IntegrableOn (fun y' => -(gker κ ((-a.2) - y') * (S.P.p y' * B y'))) S.P.E :=
        (hker_neg.integrable_mul hpB_L2).neg
      have hint_pos : IntegrableOn (fun y' => -(gker κ ((-a.2) - y') * (S.P.p y' * B y'))) (Icc S.P.lo S.P.hi) :=
        hint_E.mono_set (by rw [hE_eq]; exact subset_union_right)
      refine hint_pos.congr_fun (fun y' _ => ?_) measurableSet_Icc
      dsimp only
      rw [sub_neg_eq_add, WaveSaddle.strip_p_odd hP y', hB_even y',
        show (-a.2) - y' = -(a.2 + y') by ring, WaveKernel.gker_even]
      ring
    have hi2 : IntervalIntegrable (fun y' => gker κ (a.2 - y') * (S.P.p y' * B y')) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hint.mono_set (by rw [hE_eq]; exact subset_union_right))
    rw [← intervalIntegral.integral_add hi1 hi2]
    unfold Shear.God
    rw [hS.hg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    have hy'_pos : 0 < y' := lt_of_lt_of_le hlo (uIcc_of_le hab ▸ hy').1
    have hpB_odd : S.P.p (-y') * B (-y') = -(S.P.p y' * B y') := by
      rw [WaveSaddle.strip_p_odd hP y', hB_even y']; ring
    rw [hpB_odd, sub_neg_eq_add]
    have hgk : gker κ (a.2 - y') - gker κ (a.2 + y') =
        Real.sign a.2 * (gker κ (|a.2| - y') - gker κ (|a.2| + y')) := by
      rcases lt_trichotomy a.2 0 with h0 | h0 | h0
      · rw [Real.sign_of_neg h0, abs_of_neg h0, show -a.2 - y' = -(a.2 + y') by ring,
          show -a.2 + y' = -(a.2 - y') by ring, WaveKernel.gker_even, WaveKernel.gker_even]; ring
      · rw [h0, Real.sign_zero, zero_mul, zero_sub, zero_add, WaveKernel.gker_even, sub_self]
      · rw [Real.sign_of_pos h0, abs_of_pos h0, one_mul]
    simp only [Profile.p, Real.sign_of_pos hy'_pos, one_mul, sq]
    linear_combination (S.P.φ y' * S.P.φ y' * B y') * hgk
  unfold flatL linF divΦ
  simp only [add_zero]
  have hfd0 : fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (a.1, a.2) = 0 := fderiv_const_apply (0 : ℝ × ℝ)
  rw [hfd0, show ((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)) = 0 from rfl,
    show ((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 1)) = 0 from rfl]
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, zero_mul]
  rw [hderiv1, hdxT, hGev_eq, hGod_eq]
  ring

/-! ### Part 2: Smooth zero-extension of `p * g` from `P.E` to `ℝ` -/

/-- If `p : ℝ → ℝ` is `C^∞` and vanishes outside `Ioo (-hi) (-lo) ∪ Ioo lo hi` (so every derivative
of `p` vanishes outside `Ioo (-hi) (-lo) ∪ Ioo lo hi`), and `g : ℝ → ℝ` is `ContDiffOn ℝ n` on
`E = Icc (-hi) (-lo) ∪ Icc lo hi` with `|iteratedDerivWithin i g E y| ≤ Mg`, then
`h(y) = if y ∈ E then p y * g y else 0` is `ContDiff ℝ n` on ALL of `ℝ` with
`|iteratedDeriv i h y| ≤ 2 ^ i * Mp * Mg`! -/
lemma contDiff_p_mul_of_contDiffOn_E {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {n : ℕ} {Mp Mg : ℝ} (hMp : 0 ≤ Mp) (hMg : 0 ≤ Mg)
    {p g : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p)
    (hp_zero : ∀ y : ℝ, y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi → p y = 0)
    (hp_bdd : ∀ i ≤ n, ∀ y : ℝ, |iteratedDeriv i p y| ≤ Mp)
    (hg_cd : ContDiffOn ℝ n g P.E)
    (hg_bdd : ∀ i ≤ n, ∀ y ∈ P.E, |iteratedDerivWithin i g P.E y| ≤ Mg) :
    let h : ℝ → ℝ := open Classical in fun y => if y ∈ P.E then p y * g y else 0
    ContDiff ℝ n h ∧
    (∀ i ≤ n, ∀ y : ℝ, |iteratedDeriv i h y| ≤ 2 ^ i * Mp * Mg) ∧
    (∀ y ∈ P.E, h y = p y * g y) := by
  classical
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hU_open : IsOpen (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := isOpen_Ioo.union isOpen_Ioo
  have hU_sub : Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi ⊆ P.E := by
    rw [hE_eq]; exact union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hUD : UniqueDiffOn ℝ P.E := WaveZ1.uniqueDiffOn_profile_E hlo hlt
  -- All derivatives of `p` vanish outside `U = Ioo (-hi) (-lo) ∪ Ioo lo hi`
  have hp_deriv_zero : ∀ (k : ℕ) (y : ℝ), y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi →
      iteratedDeriv k p y = 0 := by
    intro k
    induction k with
    | zero => intro y hy; rw [iteratedDeriv_zero]; exact hp_zero y hy
    | succ k ih =>
      intro y hy
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (iteratedDeriv k p) (deriv (iteratedDeriv k p) y) y :=
        (hp_cd.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasDerivAt
      have hseq : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 y) ∧ (∀ m, s m ≠ y) ∧
          ∀ m, s m ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
        have hnot1 : ¬ (-P.hi < y ∧ y < -P.lo) := fun h => hy (Or.inl h)
        have hnot2 : ¬ (P.lo < y ∧ y < P.hi) := fun h => hy (Or.inr h)
        by_cases hright : ∃ δ > 0, ∀ t ∈ Ioo y (y + δ), t ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi
        · obtain ⟨δ, hδ, hdisj⟩ := hright
          refine ⟨fun m => y + δ / ((m : ℝ) + 2), ?_, fun m => ?_, fun m => ?_⟩
          · have h0 : Tendsto (fun m : ℕ => δ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0
          · have hpos : 0 < δ / ((m : ℝ) + 2) := by positivity
            linarith
          · have hpos : 0 < δ / ((m : ℝ) + 2) := by positivity
            have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hlt_δ : δ / ((m : ℝ) + 2) < δ := by
              rw [div_lt_iff₀ (by linarith)]; nlinarith
            exact hdisj _ ⟨by linarith, by linarith⟩
        · have hleft : ∃ δ > 0, ∀ t ∈ Ioo (y - δ) y, t ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
            by_cases hy1 : y ≤ -P.hi
            · refine ⟨1, zero_lt_one, fun t ht hmem => ?_⟩
              rcases hmem with h | h <;> linarith [ht.2, h.1]
            · push Not at hy1
              have hy2 : -P.lo ≤ y := by by_contra h; push Not at h; exact hnot1 ⟨hy1, h⟩
              by_cases hy3 : y < P.lo
              · exfalso
                refine hright ⟨P.lo - y, by linarith, fun t ht hmem => ?_⟩
                rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2]
              · push Not at hy3
                by_cases hy4 : y = P.lo
                · subst hy4
                  refine ⟨P.lo, hlo, fun t ht hmem => ?_⟩
                  rcases hmem with h | h <;> linarith [ht.1, ht.2, h.1, h.2]
                · have hy5 : P.hi ≤ y := by
                    by_contra h; push Not at h; exact hnot2 ⟨lt_of_le_of_ne hy3 (Ne.symm hy4), h⟩
                  exfalso
                  refine hright ⟨1, zero_lt_one, fun t ht hmem => ?_⟩
                  rcases hmem with h | h <;> linarith [ht.1, h.2]
          obtain ⟨δ, hδ, hdisj⟩ := hleft
          refine ⟨fun m => y - δ / ((m : ℝ) + 2), ?_, fun m => ?_, fun m => ?_⟩
          · have h0 : Tendsto (fun m : ℕ => δ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          · have hpos : 0 < δ / ((m : ℝ) + 2) := by positivity
            linarith
          · have hpos : 0 < δ / ((m : ℝ) + 2) := by positivity
            have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hlt_δ : δ / ((m : ℝ) + 2) < δ := by
              rw [div_lt_iff₀ (by linarith)]; nlinarith
            exact hdisj _ ⟨by linarith, by linarith⟩
      obtain ⟨s, hs_lim, hs_ne, hs_out⟩ := hseq
      have hs_nhds : Tendsto s atTop (𝓝[≠] y) :=
        tendsto_nhdsWithin_iff.mpr ⟨hs_lim, Eventually.of_forall hs_ne⟩
      have hcomp := hd.tendsto_slope.comp hs_nhds
      have hzero_seq : (slope (iteratedDeriv k p) y ∘ s) = fun _ => (0 : ℝ) := funext fun m => by
        simp only [Function.comp_apply, slope_def_field, ih (s m) (hs_out m), ih y hy, sub_self, zero_div]
      rw [hzero_seq] at hcomp
      exact tendsto_nhds_unique hcomp tendsto_const_nhds
  -- Define explicit candidate `F k` for `iteratedDeriv k h`
  let h : ℝ → ℝ := fun y => if y ∈ P.E then p y * g y else 0
  let F : ℕ → ℝ → ℝ := fun k y =>
    if y ∈ P.E then
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iteratedDeriv j p y *
        iteratedDerivWithin (k - j) g P.E y
    else 0
  have hF0 : F 0 = h := funext fun y => by
    dsimp only [F, h]; by_cases hy : y ∈ P.E <;> simp [hy]
  -- Key step: `∀ k < n, ∀ y, HasDerivAt (F k) (F (k + 1) y) y`!
  have hF_deriv : ∀ k < n, ∀ y : ℝ, HasDerivAt (F k) (F (k + 1) y) y := by
    intro k hk y
    by_cases hyU : y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi
    · have hmem_nhds : P.E ∈ 𝓝 y := Filter.mem_of_superset (hU_open.mem_nhds hyU) hU_sub
      have hterm : ∀ j ∈ Finset.range (k + 1),
          HasDerivAt (fun t => (k.choose j : ℝ) * iteratedDeriv j p t *
            iteratedDerivWithin (k - j) g P.E t)
            ((k.choose j : ℝ) * iteratedDeriv (j + 1) p y * iteratedDerivWithin (k - j) g P.E y +
              (k.choose j : ℝ) * iteratedDeriv j p y * iteratedDerivWithin (k - j + 1) g P.E y) y := by
        intro j hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hkj_lt : k - j < n := by omega
        have hdp : HasDerivAt (iteratedDeriv j p) (iteratedDeriv (j + 1) p y) y := by
          rw [iteratedDeriv_succ]
          exact (hp_cd.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) y).hasDerivAt
        have hdg_w : HasDerivWithinAt (iteratedDerivWithin (k - j) g P.E)
            (iteratedDerivWithin (k - j + 1) g P.E y) P.E y := by
          rw [iteratedDerivWithin_succ]
          exact (hg_cd.differentiableOn_iteratedDerivWithin (by exact_mod_cast hkj_lt) hUD y
            (hU_sub hyU)).hasDerivWithinAt
        have hdg : HasDerivAt (iteratedDerivWithin (k - j) g P.E)
            (iteratedDerivWithin (k - j + 1) g P.E y) y :=
          hdg_w.hasDerivAt hmem_nhds
        refine ((hdp.const_mul (k.choose j : ℝ)).mul hdg).congr_deriv ?_
        ring
      have hsum := HasDerivAt.fun_sum hterm
      have hev : F k =ᶠ[𝓝 y] fun t =>
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iteratedDeriv j p t *
            iteratedDerivWithin (k - j) g P.E t := by
        filter_upwards [hmem_nhds] with t ht
        simp only [F, ht, ↓reduceIte]
      have hval : F (k + 1) y =
          ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * iteratedDeriv (j + 1) p y * iteratedDerivWithin (k - j) g P.E y +
              (k.choose j : ℝ) * iteratedDeriv j p y * iteratedDerivWithin (k - j + 1) g P.E y) := by
        simp only [F, hU_sub hyU, ↓reduceIte]
        rw [Finset.sum_add_distrib, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
        rw [Finset.sum_range_succ (f := fun j => (k.choose j : ℝ) * iteratedDeriv (j + 1) p y *
          iteratedDerivWithin (k - j) g P.E y)]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
        rw [Finset.sum_range_succ' (f := fun j => (k.choose j : ℝ) * iteratedDeriv j p y *
          iteratedDerivWithin (k - j + 1) g P.E y)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hmid : ∑ j ∈ Finset.range k,
            (((k + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) p y *
              iteratedDerivWithin (k + 1 - (j + 1)) g P.E y) =
            (∑ j ∈ Finset.range k, (k.choose j : ℝ) * iteratedDeriv (j + 1) p y *
              iteratedDerivWithin (k - j) g P.E y) +
            ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) p y *
              iteratedDerivWithin (k - (j + 1) + 1) g P.E y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < k := Finset.mem_range.mp hj
          have hsub1 : k + 1 - (j + 1) = k - j := by omega
          have hsub2 : k - (j + 1) + 1 = k - j := by omega
          rw [hsub1, hsub2, Nat.choose_succ_succ, Nat.cast_add]
          ring
        rw [hmid]; ring
      rw [hval]
      exact hsum.congr_of_eventuallyEq hev
    · have hFk_y : F k y = 0 := by
        dsimp only [F]; split_ifs
        · exact Finset.sum_eq_zero fun j _ => by rw [hp_deriv_zero j y hyU, mul_zero, zero_mul]
        · rfl
      have hFk1_y : F (k + 1) y = 0 := by
        dsimp only [F]; split_ifs
        · exact Finset.sum_eq_zero fun j _ => by rw [hp_deriv_zero j y hyU, mul_zero, zero_mul]
        · rfl
      rw [hFk1_y, hasDerivAt_iff_tendsto_slope_zero]
      have hbound_j : ∀ j ≤ k, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          |iteratedDeriv j p (y + t)| ≤ Mj * |t| ^ 2 := by
        intro j _
        obtain ⟨Mj0, hMj0⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hp_cd.continuous_iteratedDeriv (j + 2) (WithTop.coe_le_coe.mpr le_top)).continuousOn
            (s := Icc (y - 1) (y + 1)))
        refine ⟨max Mj0 0, le_max_right _ _, fun t ht => ?_⟩
        have hstep1 : ∀ s ∈ uIcc y (y + t), |iteratedDeriv (j + 1) p s| ≤ max Mj0 0 * |s - y| := by
          intro s hs
          have hsub : uIcc y s ⊆ Icc (y - 1) (y + 1) := by
            have hu : uIcc y (y + t) ⊆ Icc (y - 1) (y + 1) :=
              uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
            exact (uIcc_subset_uIcc left_mem_uIcc hs).trans hu
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := iteratedDeriv (j + 1) p)
            (f' := iteratedDeriv (j + 2) p) (C := max Mj0 0)
            (fun r _ => by
              have hder : iteratedDeriv (j + 2) p r = deriv (iteratedDeriv (j + 1) p) r := by
                rw [iteratedDeriv_succ]
              rw [hder]
              exact (hp_cd.differentiable_iteratedDeriv (j + 1)
                (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) r).hasDerivAt.hasDerivWithinAt)
            (fun r hr => (hMj0 r (hsub hr)).trans (le_max_left _ _))
            (convex_uIcc y s) left_mem_uIcc right_mem_uIcc
          simpa [Real.norm_eq_abs, hp_deriv_zero (j + 1) y hyU] using hmv
        have hmv2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := iteratedDeriv j p)
          (f' := iteratedDeriv (j + 1) p) (C := max Mj0 0 * |t|)
          (fun r _ => by
            have hder : iteratedDeriv (j + 1) p r = deriv (iteratedDeriv j p) r := by
              rw [iteratedDeriv_succ]
            rw [hder]
            exact (hp_cd.differentiable_iteratedDeriv j
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) r).hasDerivAt.hasDerivWithinAt)
          (fun r hr => by
            rw [Real.norm_eq_abs]
            have hry : |r - y| ≤ |t| := by
              rcases mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
            exact (hstep1 r hr).trans (mul_le_mul_of_nonneg_left hry (le_max_right _ _)))
          (convex_uIcc y (y + t)) left_mem_uIcc right_mem_uIcc
        simpa [Real.norm_eq_abs, hp_deriv_zero j y hyU, sq, mul_assoc] using hmv2
      choose Mj hMj_nn hMj_le using hbound_j
      set Ctot : ℝ := (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        (if hj : j ≤ k then Mj j hj else 0)) * Mg
      refine squeeze_zero_norm' (a := fun t : ℝ => Ctot * |t|) ?_ ?_
      · have hIoo : Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
          nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
        filter_upwards [hIoo, self_mem_nhdsWithin] with t ht ht0
        have ht_ne : t ≠ 0 := ht0
        rw [smul_eq_mul, hFk_y, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hyt : y + t ∈ P.E
        · simp only [F, hyt, ↓reduceIte]
          have hsum_le : |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iteratedDeriv j p (y + t) *
              iteratedDerivWithin (k - j) g P.E (y + t)| ≤ Ctot * |t| ^ 2 := by
            calc |∑ j ∈ Finset.range (k + 1), _|
                ≤ ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) * iteratedDeriv j p (y + t) *
                    iteratedDerivWithin (k - j) g P.E (y + t)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                    ((if hj : j ≤ k then Mj j hj else 0) * |t| ^ 2) * Mg := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  have hch_nn : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
                  simp only [hj_le, ↓reduceDIte, abs_mul, abs_of_nonneg hch_nn]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hMj_le j hj_le t ⟨ht.1.le, ht.2.le⟩) hch_nn)
                    (hg_bdd (k - j) (by omega) (y + t) hyt) (abs_nonneg _)
                    (mul_nonneg hch_nn (mul_nonneg (hMj_nn j hj_le) (sq_nonneg _)))
              _ = Ctot * |t| ^ 2 := by
                  dsimp only [Ctot]; rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun _ _ => by ring
          calc |t|⁻¹ * |∑ j ∈ Finset.range (k + 1), _|
              ≤ |t|⁻¹ * (Ctot * |t| ^ 2) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = Ctot * |t| := by
                have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
                field_simp
        · simp only [F, hyt, ↓reduceIte, abs_zero, mul_zero]
          have hCtot_nn : 0 ≤ Ctot := mul_nonneg (Finset.sum_nonneg fun j _ => by
            split_ifs with hj
            · exact mul_nonneg (Nat.cast_nonneg _) (hMj_nn j hj)
            · simp) hMg
          exact mul_nonneg hCtot_nn (abs_nonneg t)
      · have h0 : Tendsto (fun t : ℝ => Ctot * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 (Ctot * |0|)) :=
          (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
  -- Deduce `iteratedDeriv k h = F k` and `ContDiff ℝ r (F k)` for `k + r ≤ n`
  have hF_iter : ∀ k ≤ n, iteratedDeriv k h = F k := by
    intro k
    induction k with
    | zero => intro _; rw [iteratedDeriv_zero, hF0]
    | succ k ih =>
      intro hk
      rw [iteratedDeriv_succ, ih (by omega)]
      funext y
      exact (hF_deriv k (by omega) y).deriv
  have hF_cont : ∀ k ≤ n, Continuous (F k) := by
    intro k hk
    by_cases hkn : k < n
    · exact continuous_iff_continuousAt.mpr fun y => (hF_deriv k hkn y).continuousAt
    · have h1 : ContinuousOn (F k) P.E := by
        have hsum_c : ContinuousOn (fun y => ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            iteratedDeriv j p y * iteratedDerivWithin (k - j) g P.E y) P.E := by
          have hterm_c : ∀ j ∈ Finset.range (k + 1), ContinuousOn (fun y => (k.choose j : ℝ) *
              iteratedDeriv j p y * iteratedDerivWithin (k - j) g P.E y) P.E := fun j hj =>
            ((continuousOn_const.mul
              (hp_cd.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top)).continuousOn).mul
              (hg_cd.continuousOn_iteratedDerivWithin (by
                have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); exact_mod_cast (by omega : k - j ≤ n)) hUD))
          exact Finset.induction_on (Finset.range (k + 1)) (by simp [continuousOn_const])
            (fun a s _ ih h => by
              simp only [Finset.sum_insert ‹a ∉ s›]
              exact (h a (Finset.mem_insert_self a s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
            hterm_c
        exact hsum_c.congr fun y hy => by simp only [F, hy, ↓reduceIte]
      have h2 : ContinuousOn (F k) (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)ᶜ := by
        refine continuousOn_const (c := (0 : ℝ)).congr fun y hy => ?_
        dsimp only [F]; split_ifs
        · exact Finset.sum_eq_zero fun j _ => by rw [hp_deriv_zero j y hy, mul_zero, zero_mul]
        · rfl
      rw [← continuousOn_univ]
      have hu : (univ : Set ℝ) = P.E ∪ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)ᶜ := by
        ext y; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
        by_cases h : y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi
        · exact Or.inl (hU_sub h)
        · exact Or.inr h
      rw [hu]
      exact h1.union_of_isClosed h2 (by rw [hE_eq]; exact isClosed_Icc.union isClosed_Icc)
        hU_open.isClosed_compl
  have hF_cd : ∀ (r k : ℕ), k + r ≤ n → ContDiff ℝ r (F k) := by
    intro r
    induction r with
    | zero =>
      intro k hk
      exact contDiff_zero.mpr (hF_cont k (by omega))
    | succ r ih =>
      intro k hk
      rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hF_deriv k (by omega) y).differentiableAt, fun htop => absurd htop (by simp), ?_⟩
      have hd_eq : deriv (F k) = F (k + 1) := funext fun y => (hF_deriv k (by omega) y).deriv
      rw [hd_eq]
      exact ih (k + 1) (by omega)
  have hh_cd : ContDiff ℝ n h := by rw [← hF0]; exact hF_cd n 0 (by omega)
  refine ⟨hh_cd, fun i hi y => ?_, fun y hy => by simp only [hy, ↓reduceIte]⟩
  rw [hF_iter i hi]
  dsimp only [F]
  split_ifs with hy
  · calc |∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * iteratedDeriv j p y *
            iteratedDerivWithin (i - j) g P.E y|
        ≤ ∑ j ∈ Finset.range (i + 1), |(i.choose j : ℝ) * iteratedDeriv j p y *
            iteratedDerivWithin (i - j) g P.E y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (Mp * Mg) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hp_bdd j (hj_le.trans hi) y) (hg_bdd (i - j) (by omega) y hy) (abs_nonneg _) hMp)
            (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (Mp * Mg) := (Finset.sum_mul _ _ _).symm
      _ = 2 ^ i * Mp * Mg := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
  · rw [abs_zero]; positivity

/-! ### Part 3: Generic `Lp` Hilbert-space operator bridge and `WaveInvert` solvers -/

/-- The Hilbert space `L²(E₊)` with the standard inner product (`⟪u, v⟫ = (1/2) S.ip u v`). -/
abbrev ModeH (P : Profile) := Lp ℝ 2 (volume.restrict P.Eplus)

lemma ip_eq_two_inner {S : Shear} (hab : S.P.lo ≤ S.P.hi) (u v : ModeH S.P) :
    S.ip (u : ℝ → ℝ) (v : ℝ → ℝ) = 2 * ⟪u, v⟫_ℝ := by
  unfold Shear.ip
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
    L2.inner_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [mul_comm]

lemma ip_self_eq_two_norm_sq {S : Shear} (hab : S.P.lo ≤ S.P.hi) (u : ModeH S.P) :
    S.ip (u : ℝ → ℝ) (u : ℝ → ℝ) = 2 * ‖u‖ ^ 2 := by
  rw [ip_eq_two_inner hab, real_inner_self_eq_norm_sq]

/-- Build a bounded linear operator `ModeH S.P →L[ℝ] ModeH S.P` from any concrete map `T` on
`ℝ → ℝ` that preserves `S.L2`, preserves a.e. equality on `E₊`, is linear, and is `L²`-bounded. -/
def shearOpCLM {S : Shear} (hab : S.P.lo ≤ S.P.hi) (T : (ℝ → ℝ) → (ℝ → ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hL2 : ∀ e, S.L2 e → S.L2 (T e))
    (hcongr : ∀ e₁ e₂, e₁ =ᵐ[volume.restrict S.P.Eplus] e₂ →
      T e₁ =ᵐ[volume.restrict S.P.Eplus] T e₂)
    (hadd : ∀ e₁ e₂, S.L2 e₁ → S.L2 e₂ →
      T (fun y => e₁ y + e₂ y) =ᵐ[volume.restrict S.P.Eplus] fun y => T e₁ y + T e₂ y)
    (hsmul : ∀ (a : ℝ) (e : ℝ → ℝ), S.L2 e →
      T (fun y => a * e y) =ᵐ[volume.restrict S.P.Eplus] fun y => a * T e y)
    (hbdd : ∀ e, S.L2 e → S.ip (T e) (T e) ≤ M ^ 2 * S.ip e e) :
    ModeH S.P →L[ℝ] ModeH S.P :=
  LinearMap.mkContinuous
    { toFun := fun u => (hL2 u (Lp.memLp u)).toLp (T u)
      map_add' := fun u v => by
        apply Lp.ext
        have h1 : (((hL2 (⇑(u + v)) (Lp.memLp (u + v))).toLp (T ⇑(u + v)) : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
            T ⇑(u + v) := MemLp.coeFn_toLp _
        have h2 : T ⇑(u + v) =ᵐ[volume.restrict S.P.Eplus] T (fun y => u y + v y) :=
          hcongr _ _ (Lp.coeFn_add u v)
        have h3 : T (fun y => u y + v y) =ᵐ[volume.restrict S.P.Eplus] fun y => T u y + T v y :=
          hadd u v (Lp.memLp u) (Lp.memLp v)
        have h4 : (((hL2 u (Lp.memLp u)).toLp (T u) + (hL2 v (Lp.memLp v)).toLp (T v) : ModeH S.P) : ℝ → ℝ)
            =ᵐ[volume.restrict S.P.Eplus] fun y => T u y + T v y := by
          filter_upwards [Lp.coeFn_add ((hL2 u (Lp.memLp u)).toLp (T u)) ((hL2 v (Lp.memLp v)).toLp (T v)),
            MemLp.coeFn_toLp (hL2 u (Lp.memLp u)), MemLp.coeFn_toLp (hL2 v (Lp.memLp v))] with y hy hu hv
          rw [hy, Pi.add_apply, hu, hv]
        exact h1.trans (h2.trans (h3.trans h4.symm))
      map_smul' := fun a u => by
        apply Lp.ext
        have h1 : (((hL2 (⇑(a • u)) (Lp.memLp (a • u))).toLp (T ⇑(a • u)) : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
            T ⇑(a • u) := MemLp.coeFn_toLp _
        have h2 : T ⇑(a • u) =ᵐ[volume.restrict S.P.Eplus] T (fun y => a * u y) :=
          hcongr _ _ (Lp.coeFn_smul a u)
        have h3 : T (fun y => a * u y) =ᵐ[volume.restrict S.P.Eplus] fun y => a * T u y :=
          hsmul a u (Lp.memLp u)
        have h4 : (((a • (hL2 u (Lp.memLp u)).toLp (T u) : ModeH S.P) : ℝ → ℝ))
            =ᵐ[volume.restrict S.P.Eplus] fun y => a * T u y := by
          filter_upwards [Lp.coeFn_smul a ((hL2 u (Lp.memLp u)).toLp (T u)),
            MemLp.coeFn_toLp (hL2 u (Lp.memLp u))] with y hy hu
          rw [hy, Pi.smul_apply, smul_eq_mul, hu]
        exact h1.trans (h2.trans (h3.trans h4.symm)) }
    M
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(hL2 u (Lp.memLp u)).toLp (T u)‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
        have h1 : 2 * ‖(hL2 u (Lp.memLp u)).toLp (T u)‖ ^ 2 = S.ip (T u) (T u) := by
          rw [← ip_self_eq_two_norm_sq hab,
            WaveKernel.ip_congr_ae_left hab (MemLp.coeFn_toLp (hL2 u (Lp.memLp u))),
            WaveKernel.ip_congr_ae_right hab (MemLp.coeFn_toLp (hL2 u (Lp.memLp u)))]
        have h2 := hbdd u (Lp.memLp u)
        rw [ip_self_eq_two_norm_sq hab] at h2
        rw [mul_pow]; linarith
      nlinarith [norm_nonneg ((hL2 u (Lp.memLp u)).toLp (T u)), mul_nonneg hM (norm_nonneg u)])

lemma shearOpCLM_coeFn {S : Shear} (hab : S.P.lo ≤ S.P.hi) (T : (ℝ → ℝ) → (ℝ → ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hL2 : ∀ e, S.L2 e → S.L2 (T e))
    (hcongr : ∀ e₁ e₂, e₁ =ᵐ[volume.restrict S.P.Eplus] e₂ →
      T e₁ =ᵐ[volume.restrict S.P.Eplus] T e₂)
    (hadd : ∀ e₁ e₂, S.L2 e₁ → S.L2 e₂ →
      T (fun y => e₁ y + e₂ y) =ᵐ[volume.restrict S.P.Eplus] fun y => T e₁ y + T e₂ y)
    (hsmul : ∀ (a : ℝ) (e : ℝ → ℝ), S.L2 e →
      T (fun y => a * e y) =ᵐ[volume.restrict S.P.Eplus] fun y => a * T e y)
    (hbdd : ∀ e, S.L2 e → S.ip (T e) (T e) ≤ M ^ 2 * S.ip e e)
    (u : ModeH S.P) :
    ((shearOpCLM hab T hM hL2 hcongr hadd hsmul hbdd u : ModeH S.P) : ℝ → ℝ)
      =ᵐ[volume.restrict S.P.Eplus] T u :=
  MemLp.coeFn_toLp (hL2 u (Lp.memLp u))

/-- Construct symmetric bounded operators `D, K : ModeH S.P →L[ℝ] ModeH S.P` for `S.opD κ 0` and
`S.opK κ 0` from uniform `U`, `φ`, and kernel `L²` bounds (shared by strip AND torus!). -/
lemma shear_opD_opK_clm {S : Shear} (hab : S.P.lo ≤ S.P.hi) {κ MU Cφ MG : ℝ}
    (hMU : 0 ≤ MU) (hCφ : 0 ≤ Cφ) (hMG : 0 ≤ MG)
    (hU_meas : AEStronglyMeasurable S.U (volume.restrict S.P.Eplus)) (hU_bdd : ∀ y ∈ S.P.Eplus, |S.U y| ≤ MU)
    (hφ_meas : Measurable S.P.φ) (hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ)
    (hg_even : ∀ v, S.g κ (-v) = S.g κ v)
    (hg_meas : Measurable (S.g κ))
    (hg_mem : ∀ y ∈ S.P.Eplus, MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus) ∧
      MemLp (fun y' => S.g κ (y - y') - S.g κ (y + y')) 2 (volume.restrict S.P.Eplus))
    (hG_abs : ∀ e, S.L2 e → ∀ y ∈ S.P.Eplus,
      |S.Gev κ (fun t => S.P.φ t * e t) y| ≤ MG * √(S.ip e e) ∧
      |S.God κ (fun t => S.P.φ t * e t) y| ≤ MG * √(S.ip e e))
    (hD_L2 : ∀ e, S.L2 e → S.L2 (S.opD κ 0 e))
    (hK_L2 : ∀ e, S.L2 e → S.L2 (S.opK κ 0 e))
    (hGev_symm : ∀ u v, S.L2 u → S.L2 v →
      S.ip u (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y) =
      S.ip (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) v)
    (hGod_symm : ∀ u v, S.L2 u → S.L2 v →
      S.ip u (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y) =
      S.ip (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) v) :
    ∃ D K : ModeH S.P →L[ℝ] ModeH S.P,
      (∀ u, (D u : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ 0 u) ∧
      (∀ u, (K u : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opK κ 0 u) ∧
      (∀ u v, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ) ∧
      (∀ u v, ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ) ∧
      (∀ u, ‖K u‖ ≤ (√2 * MU + √(4 * (S.P.hi - S.P.lo)) * Cφ * MG) * ‖u‖) := by
  let _ := hg_even; let _ := hg_meas; let _ := hU_meas
  set M : ℝ := √2 * MU + √(4 * (S.P.hi - S.P.lo)) * Cφ * MG
  have hM : 0 ≤ M := by
    have : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hab
    positivity
  have hφe_L2 : ∀ e, S.L2 e → MemLp (fun t => S.P.φ t * e t) 2 (volume.restrict S.P.Eplus) := fun e he => by
    refine (he.const_mul Cφ).mono (hφ_meas.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCφ]
    exact mul_le_mul_of_nonneg_right (hφ_bdd y hy) (abs_nonneg _)
  have hGev_congr : ∀ e₁ e₂, e₁ =ᵐ[volume.restrict S.P.Eplus] e₂ →
      ∀ y, S.Gev κ (fun t => S.P.φ t * e₁ t) y = S.Gev κ (fun t => S.P.φ t * e₂ t) y := fun e₁ e₂ h y => by
    unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [h] with y' hy'; rw [hy']
  have hGod_congr : ∀ e₁ e₂, e₁ =ᵐ[volume.restrict S.P.Eplus] e₂ →
      ∀ y, S.God κ (fun t => S.P.φ t * e₁ t) y = S.God κ (fun t => S.P.φ t * e₂ t) y := fun e₁ e₂ h y => by
    unfold Shear.God
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [h] with y' hy'; rw [hy']
  have hM2 : 2 * MU ^ 2 + 4 * (S.P.hi - S.P.lo) * (Cφ * MG) ^ 2 ≤ M ^ 2 := by
    dsimp only [M]
    have hsq1 : (√2 * MU) ^ 2 = 2 * MU ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hsq2 : (√(4 * (S.P.hi - S.P.lo)) * Cφ * MG) ^ 2 = 4 * (S.P.hi - S.P.lo) * (Cφ * MG) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hcross : 0 ≤ √2 * MU * (√(4 * (S.P.hi - S.P.lo)) * Cφ * MG) := by
      have : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hab; positivity
    nlinarith
  have hD_bdd : ∀ e, S.L2 e → S.ip (S.opD κ 0 e) (S.opD κ 0 e) ≤ M ^ 2 * S.ip e e := by
    intro e he
    have hnn : 0 ≤ S.ip e e := WaveKernel.ip_nonneg hab e
    have hint : Integrable (fun y => S.opD κ 0 e y * S.opD κ 0 e y) (volume.restrict S.P.Eplus) :=
      (hD_L2 e he).integrable_mul (hD_L2 e he)
    have hdom_int : Integrable (fun y => 2 * MU ^ 2 * (e y * e y) + 2 * (Cφ * MG) ^ 2 * S.ip e e)
        (volume.restrict S.P.Eplus) :=
      ((he.integrable_mul he).const_mul (2 * MU ^ 2)).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hpw : ∀ y ∈ S.P.Eplus, S.opD κ 0 e y * S.opD κ 0 e y ≤
        2 * MU ^ 2 * (e y * e y) + 2 * (Cφ * MG) ^ 2 * S.ip e e := fun y hy => by
      have h1 : |S.opD κ 0 e y| ≤ MU * |e y| + Cφ * (MG * √(S.ip e e)) := by
        unfold Shear.opD Shear.UB
        simp only [zero_mul, add_zero]
        calc |(|S.U y| * e y) - S.P.φ y * S.Gev κ (fun t => S.P.φ t * e t) y|
            ≤ |(|S.U y| * e y)| + |S.P.φ y * S.Gev κ (fun t => S.P.φ t * e t) y| := abs_sub _ _
          _ = |S.U y| * |e y| + |S.P.φ y| * |S.Gev κ (fun t => S.P.φ t * e t) y| := by
              rw [abs_mul, abs_abs, abs_mul]
          _ ≤ MU * |e y| + Cφ * (MG * √(S.ip e e)) := add_le_add
              (mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _))
              (mul_le_mul (hφ_bdd y hy) (hG_abs e he y hy).1 (abs_nonneg _) hCφ)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      have h2ab : (MU * |e y| + Cφ * (MG * √(S.ip e e))) ^ 2 ≤
          2 * (MU * |e y|) ^ 2 + 2 * (Cφ * (MG * √(S.ip e e))) ^ 2 := by
        nlinarith [sq_nonneg (MU * |e y| - Cφ * (MG * √(S.ip e e)))]
      have hfin := hsq.trans h2ab
      rw [mul_pow, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hnn] at hfin
      nlinarith
    unfold Shear.ip
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hle := integral_mono_ae hint hdom_int
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hpw y hy)
    have hee_int : Integrable (fun y => 2 * MU ^ 2 * (e y * e y)) (volume.restrict S.P.Eplus) :=
      (he.integrable_mul he).const_mul (2 * MU ^ 2)
    rw [integral_add hee_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hle
    dsimp only [Profile.Eplus] at hle
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle
    have hip_e : S.ip e e = 2 * ∫ y in Icc S.P.lo S.P.hi, e y * e y := by
      unfold Shear.ip; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hgoal_rhs : 2 * ∫ y in S.P.lo..S.P.hi, e y * e y = S.ip e e := rfl
    rw [hgoal_rhs]
    nlinarith
  have hK_bdd : ∀ e, S.L2 e → S.ip (S.opK κ 0 e) (S.opK κ 0 e) ≤ M ^ 2 * S.ip e e := by
    intro e he
    have hnn : 0 ≤ S.ip e e := WaveKernel.ip_nonneg hab e
    have hint : Integrable (fun y => S.opK κ 0 e y * S.opK κ 0 e y) (volume.restrict S.P.Eplus) :=
      (hK_L2 e he).integrable_mul (hK_L2 e he)
    have hdom_int : Integrable (fun y => 2 * MU ^ 2 * (e y * e y) + 2 * (Cφ * MG) ^ 2 * S.ip e e)
        (volume.restrict S.P.Eplus) :=
      ((he.integrable_mul he).const_mul (2 * MU ^ 2)).add
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hpw : ∀ y ∈ S.P.Eplus, S.opK κ 0 e y * S.opK κ 0 e y ≤
        2 * MU ^ 2 * (e y * e y) + 2 * (Cφ * MG) ^ 2 * S.ip e e := fun y hy => by
      have h1 : |S.opK κ 0 e y| ≤ MU * |e y| + Cφ * (MG * √(S.ip e e)) := by
        unfold Shear.opK Shear.UB
        simp only [zero_mul, add_zero]
        calc |(|S.U y| * e y) - S.P.φ y * S.God κ (fun t => S.P.φ t * e t) y|
            ≤ |(|S.U y| * e y)| + |S.P.φ y * S.God κ (fun t => S.P.φ t * e t) y| := abs_sub _ _
          _ = |S.U y| * |e y| + |S.P.φ y| * |S.God κ (fun t => S.P.φ t * e t) y| := by
              rw [abs_mul, abs_abs, abs_mul]
          _ ≤ MU * |e y| + Cφ * (MG * √(S.ip e e)) := add_le_add
              (mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _))
              (mul_le_mul (hφ_bdd y hy) (hG_abs e he y hy).2 (abs_nonneg _) hCφ)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      have h2ab : (MU * |e y| + Cφ * (MG * √(S.ip e e))) ^ 2 ≤
          2 * (MU * |e y|) ^ 2 + 2 * (Cφ * (MG * √(S.ip e e))) ^ 2 := by
        nlinarith [sq_nonneg (MU * |e y| - Cφ * (MG * √(S.ip e e)))]
      have hfin := hsq.trans h2ab
      rw [mul_pow, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hnn] at hfin
      nlinarith
    unfold Shear.ip
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hle := integral_mono_ae hint hdom_int
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hpw y hy)
    have hee_int : Integrable (fun y => 2 * MU ^ 2 * (e y * e y)) (volume.restrict S.P.Eplus) :=
      (he.integrable_mul he).const_mul (2 * MU ^ 2)
    rw [integral_add hee_int (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hle
    dsimp only [Profile.Eplus] at hle
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle
    have hip_e : S.ip e e = 2 * ∫ y in Icc S.P.lo S.P.hi, e y * e y := by
      unfold Shear.ip; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hgoal_rhs : 2 * ∫ y in S.P.lo..S.P.hi, e y * e y = S.ip e e := rfl
    rw [hgoal_rhs]
    nlinarith
  have hD_add : ∀ e₁ e₂, S.L2 e₁ → S.L2 e₂ →
      S.opD κ 0 (fun y => e₁ y + e₂ y) =ᵐ[volume.restrict S.P.Eplus]
        fun y => S.opD κ 0 e₁ y + S.opD κ 0 e₂ y := fun e₁ e₂ h1 h2 => by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    unfold Shear.opD Shear.Gev
    have hi1 : IntervalIntegrable (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₁ y'))
        volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg_mem y hy).1.integrable_mul (hφe_L2 e₁ h1))
    have hi2 : IntervalIntegrable (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₂ y'))
        volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg_mem y hy).1.integrable_mul (hφe_L2 e₂ h2))
    have heq : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (e₁ y' + e₂ y'))) =
        fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₁ y') +
          (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e₂ y') := funext fun y' => by ring
    rw [heq, intervalIntegral.integral_add hi1 hi2]; ring
  have hK_add : ∀ e₁ e₂, S.L2 e₁ → S.L2 e₂ →
      S.opK κ 0 (fun y => e₁ y + e₂ y) =ᵐ[volume.restrict S.P.Eplus]
        fun y => S.opK κ 0 e₁ y + S.opK κ 0 e₂ y := fun e₁ e₂ h1 h2 => by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    unfold Shear.opK Shear.God
    have hi1 : IntervalIntegrable (fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e₁ y'))
        volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg_mem y hy).2.integrable_mul (hφe_L2 e₁ h1))
    have hi2 : IntervalIntegrable (fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e₂ y'))
        volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg_mem y hy).2.integrable_mul (hφe_L2 e₂ h2))
    have heq : (fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * (e₁ y' + e₂ y'))) =
        fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e₁ y') +
          (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e₂ y') := funext fun y' => by ring
    rw [heq, intervalIntegral.integral_add hi1 hi2]; ring
  have hD_smul : ∀ (a : ℝ) (e : ℝ → ℝ), S.L2 e →
      S.opD κ 0 (fun y => a * e y) =ᵐ[volume.restrict S.P.Eplus] fun y => a * S.opD κ 0 e y := fun a e _ =>
    Eventually.of_forall fun y => by
      unfold Shear.opD Shear.Gev
      have heq : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (a * e y'))) =
          fun y' => a * ((S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e y')) := funext fun y' => by ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
  have hK_smul : ∀ (a : ℝ) (e : ℝ → ℝ), S.L2 e →
      S.opK κ 0 (fun y => a * e y) =ᵐ[volume.restrict S.P.Eplus] fun y => a * S.opK κ 0 e y := fun a e _ =>
    Eventually.of_forall fun y => by
      unfold Shear.opK Shear.God
      have heq : (fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * (a * e y'))) =
          fun y' => a * ((S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e y')) := funext fun y' => by ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
  let D : ModeH S.P →L[ℝ] ModeH S.P :=
    shearOpCLM hab (S.opD κ 0) hM hD_L2
      (fun e₁ e₂ h => by filter_upwards [h] with y hy; unfold Shear.opD; rw [hy, hGev_congr e₁ e₂ h y])
      hD_add hD_smul hD_bdd
  let K : ModeH S.P →L[ℝ] ModeH S.P :=
    shearOpCLM hab (S.opK κ 0) hM hK_L2
      (fun e₁ e₂ h => by filter_upwards [h] with y hy; unfold Shear.opK; rw [hy, hGod_congr e₁ e₂ h y])
      hK_add hK_smul hK_bdd
  have hD_coe : ∀ u, (D u : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ 0 u := fun u =>
    shearOpCLM_coeFn hab (S.opD κ 0) hM hD_L2 _ hD_add hD_smul hD_bdd u
  have hK_coe : ∀ u, (K u : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opK κ 0 u := fun u =>
    shearOpCLM_coeFn hab (S.opK κ 0) hM hK_L2 _ hK_add hK_smul hK_bdd u
  -- Symmetry of `D` and `K` from `hGev_symm`, `hGod_symm`
  have hD_sym : ∀ u v : ModeH S.P, ⟪D u, v⟫_ℝ = ⟪u, D v⟫_ℝ := fun u v => by
    suffices S.ip (D u) v = S.ip u (D v) by
      rw [ip_eq_two_inner hab, ip_eq_two_inner hab] at this; linarith
    rw [WaveKernel.ip_congr_ae_left hab (hD_coe u), WaveKernel.ip_congr_ae_right hab (hD_coe v)]
    have hUB_meas : AEStronglyMeasurable (fun y => |S.UB 0 y|) (volume.restrict S.P.Eplus) := by
      simp only [Shear.UB, zero_mul, add_zero]
      exact continuous_abs.comp_aestronglyMeasurable hU_meas
    have hL : S.ip (S.opD κ 0 u) v =
        S.ip (fun y => |S.UB 0 y| * u y) v -
        S.ip (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) v := by
      unfold Shear.ip Shear.opD
      have h1 : IntervalIntegrable (fun y => (|S.UB 0 y| * u y) * v y) volume S.P.lo S.P.hi := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hUu : MemLp (fun y => |S.UB 0 y| * u y) 2 (volume.restrict S.P.Eplus) := by
          refine ((Lp.memLp u).const_mul MU).mono (hUB_meas.mul (Lp.memLp u).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          simp only [Shear.UB, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hMU]
          exact mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _)
        exact hUu.integrable_mul (Lp.memLp v)
      have h2 : IntervalIntegrable (fun y => (S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) * v y)
          volume S.P.lo S.P.hi := by
        have htot : IntervalIntegrable (fun y => S.opD κ 0 u y * v y) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((hD_L2 u (Lp.memLp u)).integrable_mul (Lp.memLp v))
        exact (h1.sub htot).congr fun y _ => by unfold Shear.opD; ring
      have heq : (fun y => (|S.UB 0 y| * u y - S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) * v y) =
          fun y => (|S.UB 0 y| * u y) * v y - (S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) * v y :=
        funext fun y => by ring
      rw [heq, intervalIntegral.integral_sub h1 h2]; ring
    have hR : S.ip u (S.opD κ 0 v) =
        S.ip u (fun y => |S.UB 0 y| * v y) -
        S.ip u (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y) := by
      unfold Shear.ip Shear.opD
      have h1 : IntervalIntegrable (fun y => u y * (|S.UB 0 y| * v y)) volume S.P.lo S.P.hi := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hUv : MemLp (fun y => |S.UB 0 y| * v y) 2 (volume.restrict S.P.Eplus) := by
          refine ((Lp.memLp v).const_mul MU).mono (hUB_meas.mul (Lp.memLp v).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          simp only [Shear.UB, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hMU]
          exact mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _)
        exact (Lp.memLp u).integrable_mul hUv
      have h2 : IntervalIntegrable (fun y => u y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y))
          volume S.P.lo S.P.hi := by
        have htot : IntervalIntegrable (fun y => u y * S.opD κ 0 v y) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((Lp.memLp u).integrable_mul (hD_L2 v (Lp.memLp v)))
        exact (h1.sub htot).congr fun y _ => by unfold Shear.opD; ring
      have heq : (fun y => u y * (|S.UB 0 y| * v y - S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y)) =
          fun y => u y * (|S.UB 0 y| * v y) - u y * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y) :=
        funext fun y => by ring
      rw [heq, intervalIntegral.integral_sub h1 h2]; ring
    rw [hL, hR, hGev_symm u v (Lp.memLp u) (Lp.memLp v)]
    have hUeq : S.ip (fun y => |S.UB 0 y| * u y) v = S.ip u (fun y => |S.UB 0 y| * v y) := by
      unfold Shear.ip; congr 1
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hUeq]
  have hK_sym : ∀ u v : ModeH S.P, ⟪K u, v⟫_ℝ = ⟪u, K v⟫_ℝ := fun u v => by
    suffices S.ip (K u) v = S.ip u (K v) by
      rw [ip_eq_two_inner hab, ip_eq_two_inner hab] at this; linarith
    rw [WaveKernel.ip_congr_ae_left hab (hK_coe u), WaveKernel.ip_congr_ae_right hab (hK_coe v)]
    have hUB_meas : AEStronglyMeasurable (fun y => |S.UB 0 y|) (volume.restrict S.P.Eplus) := by
      simp only [Shear.UB, zero_mul, add_zero]
      exact continuous_abs.comp_aestronglyMeasurable hU_meas
    have hL : S.ip (S.opK κ 0 u) v =
        S.ip (fun y => |S.UB 0 y| * u y) v -
        S.ip (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) v := by
      unfold Shear.ip Shear.opK
      have h1 : IntervalIntegrable (fun y => (|S.UB 0 y| * u y) * v y) volume S.P.lo S.P.hi := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hUu : MemLp (fun y => |S.UB 0 y| * u y) 2 (volume.restrict S.P.Eplus) := by
          refine ((Lp.memLp u).const_mul MU).mono (hUB_meas.mul (Lp.memLp u).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          simp only [Shear.UB, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hMU]
          exact mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _)
        exact hUu.integrable_mul (Lp.memLp v)
      have h2 : IntervalIntegrable (fun y => (S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) * v y)
          volume S.P.lo S.P.hi := by
        have htot : IntervalIntegrable (fun y => S.opK κ 0 u y * v y) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((hK_L2 u (Lp.memLp u)).integrable_mul (Lp.memLp v))
        exact (h1.sub htot).congr fun y _ => by unfold Shear.opK; ring
      have heq : (fun y => (|S.UB 0 y| * u y - S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) * v y) =
          fun y => (|S.UB 0 y| * u y) * v y - (S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) * v y :=
        funext fun y => by ring
      rw [heq, intervalIntegral.integral_sub h1 h2]; ring
    have hR : S.ip u (S.opK κ 0 v) =
        S.ip u (fun y => |S.UB 0 y| * v y) -
        S.ip u (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y) := by
      unfold Shear.ip Shear.opK
      have h1 : IntervalIntegrable (fun y => u y * (|S.UB 0 y| * v y)) volume S.P.lo S.P.hi := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hUv : MemLp (fun y => |S.UB 0 y| * v y) 2 (volume.restrict S.P.Eplus) := by
          refine ((Lp.memLp v).const_mul MU).mono (hUB_meas.mul (Lp.memLp v).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          simp only [Shear.UB, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hMU]
          exact mul_le_mul_of_nonneg_right (hU_bdd y hy) (abs_nonneg _)
        exact (Lp.memLp u).integrable_mul hUv
      have h2 : IntervalIntegrable (fun y => u y * (S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y))
          volume S.P.lo S.P.hi := by
        have htot : IntervalIntegrable (fun y => u y * S.opK κ 0 v y) volume S.P.lo S.P.hi :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((Lp.memLp u).integrable_mul (hK_L2 v (Lp.memLp v)))
        exact (h1.sub htot).congr fun y _ => by unfold Shear.opK; ring
      have heq : (fun y => u y * (|S.UB 0 y| * v y - S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y)) =
          fun y => u y * (|S.UB 0 y| * v y) - u y * (S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y) :=
        funext fun y => by ring
      rw [heq, intervalIntegral.integral_sub h1 h2]; ring
    rw [hL, hR, hGod_symm u v (Lp.memLp u) (Lp.memLp v)]
    have hUeq : S.ip (fun y => |S.UB 0 y| * u y) v = S.ip u (fun y => |S.UB 0 y| * v y) := by
      unfold Shear.ip; congr 1
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hUeq]
  have hK_norm_le : ∀ u, ‖K u‖ ≤ M * ‖u‖ := fun u =>
    (K.le_opNorm u).trans (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM _) (norm_nonneg u))
  exact ⟨D, K, hD_coe, hK_coe, hD_sym, hK_sym, hK_norm_le⟩

/-- Symmetry of `S.Gev` and `S.God` on `E₊` whenever the kernel `S.g κ` is even and integrable on
`[-(hi - lo), hi - lo]` (or `L²`-bounded on `E₊ × E₊` via `MemLp` in `y'` uniformly). -/
lemma shear_Gev_God_symm {S : Shear} (hab : S.P.lo ≤ S.P.hi) {κ Cφ MG : ℝ}
    (hCφ : 0 ≤ Cφ) (hMG : 0 ≤ MG)
    (hφ_meas : Measurable S.P.φ) (hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ)
    (hg_even : ∀ v, S.g κ (-v) = S.g κ v) (hg_meas : Measurable (S.g κ))
    (hg_mem : ∀ y ∈ S.P.Eplus,
      MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus) ∧
      MemLp (fun y' => S.g κ (y - y') - S.g κ (y + y')) 2 (volume.restrict S.P.Eplus))
    (hg_L2_unif : ∀ y ∈ S.P.Eplus,
      ∫ y' in S.P.Eplus, |S.g κ (y - y') + S.g κ (y + y')| ^ 2 ≤ MG ^ 2 ∧
      ∫ y' in S.P.Eplus, |S.g κ (y - y') - S.g κ (y + y')| ^ 2 ≤ MG ^ 2)
    {u v : ℝ → ℝ} (hu : S.L2 u) (hv : S.L2 v) :
    S.ip u (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * v t) y) =
      S.ip (fun y => S.P.φ y * S.Gev κ (fun t => S.P.φ t * u t) y) v ∧
    S.ip u (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * v t) y) =
      S.ip (fun y => S.P.φ y * S.God κ (fun t => S.P.φ t * u t) y) v := by
  have hφu : MemLp (fun t => S.P.φ t * u t) 2 (volume.restrict S.P.Eplus) := by
    refine (hu.const_mul Cφ).mono (hφ_meas.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCφ]
    exact mul_le_mul_of_nonneg_right (hφ_bdd y hy) (abs_nonneg _)
  have hφv : MemLp (fun t => S.P.φ t * v t) 2 (volume.restrict S.P.Eplus) := by
    refine (hv.const_mul Cφ).mono (hφ_meas.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCφ]
    exact mul_le_mul_of_nonneg_right (hφ_bdd y hy) (abs_nonneg _)
  have hsym_ker : ∀ (K : ℝ → ℝ → ℝ),
      Measurable (Function.uncurry K) →
      (∀ y y', K y y' = K y' y) →
      (∀ y ∈ S.P.Eplus, MemLp (fun y' => K y y') 2 (volume.restrict S.P.Eplus)) →
      (∀ y ∈ S.P.Eplus, ∫ y' in S.P.Eplus, |K y y'| ^ 2 ≤ MG ^ 2) →
      (∫ y in S.P.Eplus, (S.P.φ y * u y) * ∫ y' in S.P.Eplus, K y y' * (S.P.φ y' * v y')) =
      (∫ y in S.P.Eplus, (S.P.φ y * v y) * ∫ y' in S.P.Eplus, K y y' * (S.P.φ y' * u y')) := by
    intro K hK_meas hK_sym hK_mem hK_L2
    -- Prove product integrability of `(y, y') ↦ (φ u)(y) * K(y, y') * (φ v)(y')` on `E₊ × E₊` via Tonelli!
    have hprod_int : Integrable (fun q : ℝ × ℝ => (S.P.φ q.1 * u q.1) * (K q.1 q.2 * (S.P.φ q.2 * v q.2)))
        ((volume.restrict S.P.Eplus).prod (volume.restrict S.P.Eplus)) := by
      rw [MeasureTheory.integrable_prod_iff]
      · refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          exact ((hK_mem y hy).integrable_mul hφv).const_mul (S.P.φ y * u y)
        · have hdom : Integrable (fun y => |S.P.φ y * u y| * (MG * √(∫ y' in S.P.Eplus, (S.P.φ y' * v y') ^ 2)))
              (volume.restrict S.P.Eplus) := by
            have : IsFiniteMeasure (volume.restrict S.P.Eplus) := ⟨by
              rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
            exact (hφu.integrable one_le_two).abs.mul_const _
          refine hdom.mono' ?_ ?_
          · exact ((hφu.aestronglyMeasurable.comp_fst).mul
              (hK_meas.aestronglyMeasurable.mul (hφv.aestronglyMeasurable.comp_snd))).norm.integral_prod_right'
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            have hcs : ∫ y' in S.P.Eplus, ‖(S.P.φ y * u y) * (K y y' * (S.P.φ y' * v y'))‖ ≤
                |S.P.φ y * u y| * (MG * √(∫ y' in S.P.Eplus, (S.P.φ y' * v y') ^ 2)) := by
              have hrew : (fun y' => ‖(S.P.φ y * u y) * (K y y' * (S.P.φ y' * v y'))‖) =
                  fun y' => |S.P.φ y * u y| * (|K y y'| * |S.P.φ y' * v y'|) := funext fun y' => by
                simp only [Real.norm_eq_abs, abs_mul]
              rw [hrew, integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h2e : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
              have hcs2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
                (p := 2) (q := 2) Real.HolderConjugate.two_two
                (Eventually.of_forall fun _ => abs_nonneg _)
                (Eventually.of_forall fun _ => abs_nonneg _)
                (by rw [h2e]; exact (hK_mem y hy).abs) (by rw [h2e]; exact hφv.abs)
              have h1 : (∫ y' in S.P.Eplus, |K y y'| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ MG := by
                have h2eq : (fun y' : ℝ => |K y y'| ^ (2 : ℝ)) = fun y' => |K y y'| ^ (2 : ℕ) :=
                  funext fun y' => Real.rpow_two _
                rw [h2eq, ← Real.sqrt_eq_rpow]
                exact (Real.sqrt_le_sqrt (hK_L2 y hy)).trans (by rw [Real.sqrt_sq hMG])
              have h2 : (∫ y' in S.P.Eplus, |S.P.φ y' * v y'| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
                  √(∫ y' in S.P.Eplus, (S.P.φ y' * v y') ^ 2) := by
                have h2eq : (fun y' : ℝ => |S.P.φ y' * v y'| ^ (2 : ℝ)) = fun y' => (S.P.φ y' * v y') ^ (2 : ℕ) :=
                  funext fun y' => by rw [Real.rpow_two, sq_abs]
                rw [h2eq, ← Real.sqrt_eq_rpow]
              rw [h2] at hcs2
              exact hcs2.trans (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _))
            exact hcs
      · exact ((hφu.aestronglyMeasurable.comp_fst).mul
          (hK_meas.aestronglyMeasurable.mul (hφv.aestronglyMeasurable.comp_snd)))
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun y y' => (S.P.φ y * u y) * (K y y' * (S.P.φ y' * v y'))) hprod_int
    have hL_pull : (∫ y in S.P.Eplus, (S.P.φ y * u y) * ∫ y' in S.P.Eplus, K y y' * (S.P.φ y' * v y')) =
        ∫ y in S.P.Eplus, ∫ y' in S.P.Eplus, (S.P.φ y * u y) * (K y y' * (S.P.φ y' * v y')) :=
      integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
    have hR_pull : (∫ y in S.P.Eplus, (S.P.φ y * v y) * ∫ y' in S.P.Eplus, K y y' * (S.P.φ y' * u y')) =
        ∫ y in S.P.Eplus, ∫ y' in S.P.Eplus, (S.P.φ y * v y) * (K y y' * (S.P.φ y' * u y')) :=
      integral_congr_ae (Eventually.of_forall fun y => (integral_const_mul _ _).symm)
    rw [hL_pull, hR_pull, hswap]
    refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hK_sym y y']; ring
  constructor
  · unfold Shear.ip Shear.Gev
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    congr 1
    have hrew1 : (∫ y in Icc S.P.lo S.P.hi, u y * (S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * v y'))) =
        ∫ y in S.P.Eplus, (S.P.φ y * u y) * ∫ y' in S.P.Eplus, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * v y') :=
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [Profile.Eplus]; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]; ring)
    have hrew2 : (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * u y')) * v y) =
        ∫ y in S.P.Eplus, (S.P.φ y * v y) * ∫ y' in S.P.Eplus, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * u y') :=
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [Profile.Eplus]; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]; ring)
    dsimp only
    rw [hrew1, hrew2]
    exact hsym_ker (fun y y' => S.g κ (y - y') + S.g κ (y + y'))
      ((hg_meas.comp (measurable_fst.sub measurable_snd)).add (hg_meas.comp (measurable_fst.add measurable_snd)))
      (fun y y' => by rw [show y' - y = -(y - y') by ring, hg_even, add_comm y' y])
      (fun y hy => (hg_mem y hy).1) (fun y hy => (hg_L2_unif y hy).1)
  · unfold Shear.ip Shear.God
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    congr 1
    have hrew1 : (∫ y in Icc S.P.lo S.P.hi, u y * (S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * v y'))) =
        ∫ y in S.P.Eplus, (S.P.φ y * u y) * ∫ y' in S.P.Eplus, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * v y') :=
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [Profile.Eplus]; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]; ring)
    have hrew2 : (∫ y in Icc S.P.lo S.P.hi, (S.P.φ y * ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * u y')) * v y) =
        ∫ y in S.P.Eplus, (S.P.φ y * v y) * ∫ y' in S.P.Eplus, (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * u y') :=
      integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only [Profile.Eplus]; rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]; ring)
    dsimp only
    rw [hrew1, hrew2]
    exact hsym_ker (fun y y' => S.g κ (y - y') - S.g κ (y + y'))
      ((hg_meas.comp (measurable_fst.sub measurable_snd)).sub (hg_meas.comp (measurable_fst.add measurable_snd)))
      (fun y y' => by rw [show y' - y = -(y - y') by ring, hg_even, add_comm y' y])
      (fun y hy => (hg_mem y hy).2) (fun y hy => (hg_L2_unif y hy).2)

/-! ### Part 4: Algebraic recovery `modeA` / `modeB` from weighted `(e, f)` -/

/-- Explicit odd mode coefficient `A(y)` recovered from weighted `(e, f)` and RHS `(g₁, g₂)`
for `(j h - 𝓛) (modeFun k A B) = modeFun k g₁ g₂` (`κ = k lamf`, `γ = j h / κ`). -/
def modeA (S : Shear) (κ γ : ℝ) (e f g₁ g₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (S.U y * (S.Gev κ (fun t => S.P.φ t * e t) |y| + g₂ y / κ) +
    γ * (-(Real.sign y * S.God κ (fun t => S.P.φ t * f t) |y|) + g₁ y / κ)) /
    (S.U y ^ 2 + γ ^ 2)

/-- Explicit even mode coefficient `B(y)` recovered from weighted `(e, f)` and RHS `(g₁, g₂)`. -/
def modeB (S : Shear) (κ γ : ℝ) (e f g₁ g₂ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (S.U y * (Real.sign y * S.God κ (fun t => S.P.φ t * f t) |y| - g₁ y / κ) +
    γ * (S.Gev κ (fun t => S.P.φ t * e t) |y| + g₂ y / κ)) /
    (S.U y ^ 2 + γ ^ 2)

lemma modeA_odd_modeB_even {S : Shear} (hU_odd : ∀ y, S.U (-y) = -S.U y)
    {κ γ : ℝ} {e f g₁ g₂ : ℝ → ℝ}
    (hg1_odd : ∀ y, g₁ (-y) = -g₁ y) (hg2_even : ∀ y, g₂ (-y) = g₂ y) (y : ℝ) :
    modeA S κ γ e f g₁ g₂ (-y) = -modeA S κ γ e f g₁ g₂ y ∧
    modeB S κ γ e f g₁ g₂ (-y) = modeB S κ γ e f g₁ g₂ y := by
  unfold modeA modeB
  rw [hU_odd y, abs_neg, Real.sign_neg, hg1_odd y, hg2_even y, neg_sq]
  constructor <;> ring

/-- Algebraic verification of substitution (`sqg.tex` l.1563): if `γ e - K f = φ g₁ / κ` and
`γ f + D e = φ g₂ / κ` a.e. on `E₊`, then `φ * modeA = e` and `φ * modeB = f` a.e. on `E₊`,
and `(modeA, modeB)` solve the exact unweighted mode equations everywhere on `E`! -/
lemma modeAB_solves {S : Shear} (hlo : 0 < S.P.lo) (hab : S.P.lo ≤ S.P.hi)
    (hU_pos : ∀ y ∈ S.P.Eplus, 0 < S.U y)
    {κ γ : ℝ} (hγ : 0 < γ)
    {e f g₁ g₂ : ℝ → ℝ}
    (heq1 : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
      γ * e y - S.opK κ 0 f y = S.P.φ y * g₁ y / κ)
    (heq2 : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
      γ * f y + S.opD κ 0 e y = S.P.φ y * g₂ y / κ) :
    (∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeA S κ γ e f g₁ g₂ y = e y) ∧
    (∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeB S κ γ e f g₁ g₂ y = f y) ∧
    (∀ y ∈ S.P.E,
      γ * modeA S κ γ e f g₁ g₂ y - S.U y * modeB S κ γ e f g₁ g₂ y +
        Real.sign y * S.God κ (fun t => S.P.φ t * (S.P.φ t * modeB S κ γ e f g₁ g₂ t)) |y| = g₁ y / κ ∧
      γ * modeB S κ γ e f g₁ g₂ y + S.U y * modeA S κ γ e f g₁ g₂ y -
        S.Gev κ (fun t => S.P.φ t * (S.P.φ t * modeA S κ γ e f g₁ g₂ t)) |y| = g₂ y / κ) := by
  have hφA : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeA S κ γ e f g₁ g₂ y = e y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq1, heq2] with y hy h1 h2
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    have hUy : 0 < S.U y := hU_pos y hy
    have hUB : |S.UB 0 y| = S.U y := by simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hUy]
    simp only [Shear.opK, Shear.opD, hUB] at h1 h2
    unfold modeA
    rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, mul_div_assoc',
      div_eq_iff (by positivity : S.U y ^ 2 + γ ^ 2 ≠ 0)]
    linear_combination -γ * h1 - S.U y * h2
  have hφB : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeB S κ γ e f g₁ g₂ y = f y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heq1, heq2] with y hy h1 h2
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    have hUy : 0 < S.U y := hU_pos y hy
    have hUB : |S.UB 0 y| = S.U y := by simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hUy]
    simp only [Shear.opK, Shear.opD, hUB] at h1 h2
    unfold modeB
    rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, mul_div_assoc',
      div_eq_iff (by positivity : S.U y ^ 2 + γ ^ 2 ≠ 0)]
    linear_combination S.U y * h1 - γ * h2
  refine ⟨hφA, hφB, fun y _ => ?_⟩
  have hGev_eq : S.Gev κ (fun t => S.P.φ t * (S.P.φ t * modeA S κ γ e f g₁ g₂ t)) |y| =
      S.Gev κ (fun t => S.P.φ t * e t) |y| := by
    unfold Shear.Gev
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hφA] with t ht; rw [ht]
  have hGod_eq : S.God κ (fun t => S.P.φ t * (S.P.φ t * modeB S κ γ e f g₁ g₂ t)) |y| =
      S.God κ (fun t => S.P.φ t * f t) |y| := by
    unfold Shear.God
    rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hφB] with t ht; rw [ht]
  rw [hGev_eq, hGod_eq]
  have hden : S.U y ^ 2 + γ ^ 2 ≠ 0 := by positivity
  unfold modeA modeB
  constructor <;> (field_simp [hden]; ring)

/-! ### Part 5: `ContDiffOn` mode `C^m` bounds, strip coercivity, and full mode solvers -/

/-- Product `CmLe` bound when the vertical factor `ψ` is only `ContDiffOn ℝ m` on `P.E`. -/
lemma CmLe_of_mul_fst_snd_on {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {ϕ ψ : ℝ → ℝ} {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hϕ : ContDiff ℝ m ϕ) (hψ : ContDiffOn ℝ m ψ P.E)
    (hϕb : ∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j ϕ x| ≤ M1)
    (hψb : ∀ j ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin j ψ P.E y| ≤ M2) :
    CmLe P m (fun q : ℝ × ℝ => ϕ q.1 * ψ q.2) ((2 : ℝ) ^ m * M1 * M2) := by
  have huE : UniqueDiffOn ℝ P.E := WaveZ1.uniqueDiffOn_profile_E hlo hlt
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := WaveZ1.uniqueDiffOn_univ_prod_E hlo hlt
  have hpre : (ContinuousLinearMap.snd ℝ ℝ ℝ) ⁻¹' P.E = (univ : Set ℝ) ×ˢ P.E := by
    ext q; simp
  have hϕ2 : ContDiffOn ℝ m (fun q : ℝ × ℝ => ϕ q.1) (univ ×ˢ P.E) :=
    (hϕ.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff).contDiffOn
  have hψ2 : ContDiffOn ℝ m (fun q : ℝ × ℝ => ψ q.2) (univ ×ˢ P.E) :=
    hψ.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffOn (fun q hq => hq.2)
  refine ⟨hϕ2.mul hψ2, fun i hi q hq => ?_⟩
  have hmul := norm_iteratedFDerivWithin_mul_le hϕ2 hψ2 hu hq (by exact_mod_cast hi)
  refine hmul.trans ?_
  have hfst_le : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => ϕ p.1) (univ ×ˢ P.E) q‖ ≤ M1 := by
    intro j hj
    have hcdj : ContDiff ℝ j (fun p : ℝ × ℝ => ϕ p.1) :=
      (hϕ.of_le (by exact_mod_cast (hj.trans hi))).comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu hcdj.contDiffAt hq]
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right
      (hϕ.of_le (by exact_mod_cast (hj.trans hi))) q (i := j) (le_refl _)
    change ‖iteratedFDeriv ℝ j (ϕ ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) q‖ ≤ M1
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _k : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    calc |iteratedDeriv j ϕ q.1| * ∏ _k : Fin j, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
        ≤ M1 * 1 := mul_le_mul (hϕb j (hj.trans hi) q.1) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM1
      _ = M1 := mul_one M1
  have hsnd_le : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => ψ p.2) (univ ×ˢ P.E) q‖ ≤ M2 := by
    intro j hj
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDerivWithin_comp_right
      (hψ.of_le (by exact_mod_cast (hj.trans hi))) huE (by rw [hpre]; exact hu) hq.2 (i := j) (le_refl _)
    rw [hpre] at hcomp
    change ‖iteratedFDerivWithin ℝ j (ψ ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) (univ ×ˢ P.E) q‖ ≤ M2
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _k : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    calc |iteratedDerivWithin j ψ P.E q.2| * ∏ _k : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ M2 * 1 := mul_le_mul (hψb j (hj.trans hi) q.2 hq.2) hprod
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM2
      _ = M2 := mul_one M2
  calc ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => ϕ p.1) (univ ×ˢ P.E) q‖ *
          ‖iteratedFDerivWithin ℝ (i - j) (fun p : ℝ × ℝ => ψ p.2) (univ ×ˢ P.E) q‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (M1 * M2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hfst_le j hji
        have h2 := hsnd_le (i - j) (Nat.sub_le i j)
        calc (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun p : ℝ × ℝ => ϕ p.1) (univ ×ˢ P.E) q‖ *
              ‖iteratedFDerivWithin ℝ (i - j) (fun p : ℝ × ℝ => ψ p.2) (univ ×ˢ P.E) q‖
            ≤ (i.choose j : ℝ) * M1 * M2 := by gcongr
          _ = (i.choose j : ℝ) * (M1 * M2) := by ring
    _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M1 * M2) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ i * M1 * M2 := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ (2 : ℝ) ^ m * M1 * M2 := by
        have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
        gcongr

lemma CmLe_modeFun_on {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {k m : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 ≤ M) {A B : ℝ → ℝ}
    (hA_cd : ContDiffOn ℝ m A P.E) (hA_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i A P.E y| ≤ M)
    (hB_cd : ContDiffOn ℝ m B P.E) (hB_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i B P.E y| ≤ M) :
    CmLe P m (modeFun k A B) (2 * (2 ^ m * ((k : ℝ) ^ m * M))) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcos_cd : ContDiff ℝ m (fun x : ℝ => cos ((k : ℝ) * x)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hsin_cd : ContDiff ℝ m (fun x : ℝ => sin ((k : ℝ) * x)) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).of_le le_top
  have hcos_bdd : ∀ i ≤ m, ∀ x, |iteratedDeriv i (fun t : ℝ => cos ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ m :=
    fun i hi x => (abs_iteratedDeriv_cos_mul_le hk i x).trans (pow_le_pow_right₀ hk1 hi)
  have hsin_bdd : ∀ i ≤ m, ∀ x, |iteratedDeriv i (fun t : ℝ => sin ((k : ℝ) * t)) x| ≤ (k : ℝ) ^ m :=
    fun i hi x => (abs_iteratedDeriv_sin_mul_le hk i x).trans (pow_le_pow_right₀ hk1 hi)
  have h1 : CmLe P m (fun q : ℝ × ℝ => -(cos ((k : ℝ) * q.1) * A q.2)) (2 ^ m * (k : ℝ) ^ m * M) :=
    WaveZ1.CmLe_neg hlo hlt (CmLe_of_mul_fst_snd_on hlo hlt (by positivity) hM
      hcos_cd hA_cd hcos_bdd hA_bdd)
  have h2 : CmLe P m (fun q : ℝ × ℝ => sin ((k : ℝ) * q.1) * B q.2) (2 ^ m * (k : ℝ) ^ m * M) :=
    CmLe_of_mul_fst_snd_on hlo hlt (by positivity) hM hsin_cd hB_cd hsin_bdd hB_bdd
  have hsum := WaveZ1.CmLe_add hlo hlt h1 h2
  have hCeq : 2 ^ m * (k : ℝ) ^ m * M + 2 ^ m * (k : ℝ) ^ m * M = 2 * (2 ^ m * ((k : ℝ) ^ m * M)) := by ring
  rw [hCeq] at hsum
  exact hsum

/-- `C^m(P.E)` bounds for `A` and `B` from `C^m(ℝ)` bounds on `U, u1, u2` and `C^m(P.E)` bounds on `g₁, g₂`. -/
lemma contDiffOn_modeAB_of_u1_u2 {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {c κ₀ κ γ MU Mu Mg : ℝ}
    (hc : 0 < c) (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMU1 : 1 ≤ MU) (hMu : 0 ≤ Mu) (hMg : 0 ≤ Mg)
    {U u1 u2 g₁ g₂ A B : ℝ → ℝ}
    (hU_cd : ContDiff ℝ m U) (hU_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i U y| ≤ MU)
    (hU_low : ∀ y ∈ P.E, c ≤ |U y|)
    (hu1_cd : ContDiff ℝ m u1) (hu1_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i u1 y| ≤ Mu)
    (hu2_cd : ContDiff ℝ m u2) (hu2_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i u2 y| ≤ Mu)
    (hg1_cd : ContDiffOn ℝ m g₁ P.E) (hg1_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i g₁ P.E y| ≤ Mg)
    (hg2_cd : ContDiffOn ℝ m g₂ P.E) (hg2_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i g₂ P.E y| ≤ Mg)
    (hA_eq : ∀ y ∈ P.E, A y = (U y * (u1 y + g₂ y / κ) + γ * (-u2 y + g₁ y / κ)) / (U y ^ 2 + γ ^ 2))
    (hB_eq : ∀ y ∈ P.E, B y = (U y * (u2 y - g₁ y / κ) + γ * (u1 y + g₂ y / κ)) / (U y ^ 2 + γ ^ 2)) :
    let Mden : ℝ := 2 ^ m * MU * MU + 1
    let Mnum : ℝ := (2 ^ m * MU + 1) * (Mu + Mg / κ₀)
    let MAB : ℝ := 2 ^ m * Mnum * WaveZ1.Cinv m (c ^ 2) Mden
    ContDiffOn ℝ m A P.E ∧ ContDiffOn ℝ m B P.E ∧
    (∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i A P.E y| ≤ MAB ∧ |iteratedDerivWithin i B P.E y| ≤ MAB) := by
  intro Mden Mnum MAB
  have huE : UniqueDiffOn ℝ P.E := WaveZ1.uniqueDiffOn_profile_E hlo hlt
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hκ
  have hMden1 : 1 ≤ Mden := by
    have : 0 ≤ 2 ^ m * MU * MU := by positivity
    show 1 ≤ 2 ^ m * MU * MU + 1; linarith
  have hden_pos : ∀ y : ℝ, U y ^ 2 + γ ^ 2 ≠ 0 := fun y => by positivity
  have hden_cd : ContDiff ℝ m (fun y => U y ^ 2 + γ ^ 2) := (hU_cd.pow 2).add contDiff_const
  have hinv_cd : ContDiff ℝ m (fun y => (U y ^ 2 + γ ^ 2)⁻¹) := hden_cd.inv hden_pos
  have hden_bdd : ∀ i ≤ m, ∀ y : ℝ, |iteratedDeriv i (fun t => U t ^ 2 + γ ^ 2) y| ≤ Mden := by
    intro i hi y
    have hsq_eq : (fun t : ℝ => U t ^ 2 + γ ^ 2) = (fun t => U t * U t) + fun _ => γ ^ 2 := by
      funext t; simp [sq]
    rw [hsq_eq, iteratedDeriv_add ((hU_cd.mul hU_cd).of_le (by exact_mod_cast hi)).contDiffAt
      contDiffAt_const]
    have hsq_le := WaveZ1.iteratedDeriv_mul_le hU_cd.contDiffAt hU_cd.contDiffAt
      (by linarith) (by linarith) (fun k hk => hU_bdd k hk y) (fun k hk => hU_bdd k hk y) i hi
    have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
    cases i with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at hsq_le ⊢
      have hγsq : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le hγ1
      calc |U y * U y + γ ^ 2| ≤ |U y * U y| + |γ ^ 2| := abs_add_le _ _
        _ ≤ MU * MU + 1 := by rw [abs_of_nonneg (sq_nonneg γ)]; linarith
        _ ≤ Mden := by
          dsimp only [Mden]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
    | succ i' =>
      have hc0 : iteratedDeriv (i' + 1) (fun _ : ℝ => γ ^ 2) y = 0 := by
        rw [iteratedDeriv_succ']
        have : deriv (fun _ : ℝ => γ ^ 2) = fun _ => (0 : ℝ) := funext fun t => deriv_const t _
        rw [this]
        have h0 : ∀ n (x : ℝ), iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) x = 0 := by
          intro n; induction n with
          | zero => intro x; simp
          | succ n ih => intro x; rw [iteratedDeriv_succ, show iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih]; simp
        exact h0 i' y
      rw [hc0, add_zero]
      have h1 : (2 : ℝ) ^ (i' + 1) * MU * MU ≤ 2 ^ m * MU * MU := by gcongr
      dsimp only [Mden]; linarith
  have hinv_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i (fun t => (U t ^ 2 + γ ^ 2)⁻¹) P.E y| ≤
      WaveZ1.Cinv m (c ^ 2) Mden := fun i hi y hy => by
    rw [iteratedDerivWithin_eq_iteratedDeriv huE (hinv_cd.of_le (by exact_mod_cast hi)).contDiffAt hy]
    have hfy : c ^ 2 ≤ U y ^ 2 + γ ^ 2 := by
      have hsq : c ^ 2 ≤ U y ^ 2 := by rw [← sq_abs (U y)]; exact pow_le_pow_left₀ hc.le (hU_low y hy) 2
      nlinarith [sq_nonneg γ]
    exact WaveZ1.abs_iteratedDeriv_inv_comp_le (by positivity) hMden1 hden_cd hden_bdd hfy i hi
  -- Helper: bound `iteratedDerivWithin` of a product on `P.E`
  have hmul_on : ∀ {f1 f2 : ℝ → ℝ} {M1 M2 : ℝ}, 0 ≤ M1 → 0 ≤ M2 →
      ContDiffOn ℝ m f1 P.E → ContDiffOn ℝ m f2 P.E →
      (∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i f1 P.E y| ≤ M1) →
      (∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i f2 P.E y| ≤ M2) →
      ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i (fun t => f1 t * f2 t) P.E y| ≤ 2 ^ m * M1 * M2 := by
    intro f1 f2 M1 M2 hM1 hM2 hf1 hf2 hb1 hb2 i hi y hy
    change |iteratedDerivWithin i (f1 * f2) P.E y| ≤ _
    rw [iteratedDerivWithin_mul hy huE ((hf1.of_le (by exact_mod_cast hi)) y hy)
      ((hf2.of_le (by exact_mod_cast hi)) y hy)]
    calc |∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * iteratedDerivWithin j f1 P.E y *
            iteratedDerivWithin (i - j) f2 P.E y|
        ≤ ∑ j ∈ Finset.range (i + 1), |(i.choose j : ℝ) * iteratedDerivWithin j f1 P.E y *
            iteratedDerivWithin (i - j) f2 P.E y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (M1 * M2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hch : (0 : ℝ) ≤ (i.choose j : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_mul, abs_of_nonneg hch, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hb1 j (hji.trans hi) y hy) (hb2 (i - j) ((Nat.sub_le i j).trans hi) y hy)
              (abs_nonneg _) hM1) hch
      _ = (2 : ℝ) ^ i * M1 * M2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
      _ ≤ 2 ^ m * M1 * M2 := by
          have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
          gcongr
  -- Bounds on `w1 = u1 + g₂ / κ` and `w2 = u2 - g₁ / κ` and `-u2 + g₁ / κ`
  let w1 : ℝ → ℝ := fun y => u1 y + g₂ y / κ
  let w2 : ℝ → ℝ := fun y => u2 y - g₁ y / κ
  have hw1_cd : ContDiffOn ℝ m w1 P.E := hu1_cd.contDiffOn.add (hg2_cd.div_const κ)
  have hw2_cd : ContDiffOn ℝ m w2 P.E := hu2_cd.contDiffOn.sub (hg1_cd.div_const κ)
  have hdiv_const_le : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ m f P.E →
      (∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i f P.E y| ≤ Mg) →
      ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i (fun t => f t / κ) P.E y| ≤ Mg / κ₀ := by
    intro f hf hfb i hi y hy
    have heq : (fun t => f t / κ) = fun t => κ⁻¹ * f t := funext fun t => by ring
    have hcdi : ContDiffWithinAt ℝ i f P.E y := (hf.of_le (by exact_mod_cast hi)) y hy
    rw [heq, iteratedDerivWithin_const_mul hy huE κ⁻¹ hcdi,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hκ_pos.le)]
    calc κ⁻¹ * |iteratedDerivWithin i f P.E y| ≤ κ⁻¹ * Mg :=
          mul_le_mul_of_nonneg_left (hfb i hi y hy) (inv_nonneg.mpr hκ_pos.le)
      _ ≤ κ₀⁻¹ * Mg := mul_le_mul_of_nonneg_right (inv_anti₀ hκ₀ hκ) hMg
      _ = Mg / κ₀ := by ring
  have hw1_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i w1 P.E y| ≤ Mu + Mg / κ₀ := by
    intro i hi y hy
    have hadd : iteratedDerivWithin i w1 P.E y =
        iteratedDerivWithin i u1 P.E y + iteratedDerivWithin i (fun t => g₂ t / κ) P.E y :=
      iteratedDerivWithin_add hy huE ((hu1_cd.contDiffOn.of_le (by exact_mod_cast hi)) y hy)
        (((hg2_cd.div_const κ).of_le (by exact_mod_cast hi)) y hy)
    rw [hadd, iteratedDerivWithin_eq_iteratedDeriv huE (hu1_cd.of_le (by exact_mod_cast hi)).contDiffAt hy]
    exact (abs_add_le _ _).trans (add_le_add (hu1_bdd i hi y) (hdiv_const_le hg2_cd hg2_bdd i hi y hy))
  have hw2_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i w2 P.E y| ≤ Mu + Mg / κ₀ := by
    intro i hi y hy
    have hsub : iteratedDerivWithin i w2 P.E y =
        iteratedDerivWithin i u2 P.E y - iteratedDerivWithin i (fun t => g₁ t / κ) P.E y :=
      iteratedDerivWithin_sub hy huE ((hu2_cd.contDiffOn.of_le (by exact_mod_cast hi)) y hy)
        (((hg1_cd.div_const κ).of_le (by exact_mod_cast hi)) y hy)
    rw [hsub, iteratedDerivWithin_eq_iteratedDeriv huE (hu2_cd.of_le (by exact_mod_cast hi)).contDiffAt hy]
    exact (abs_sub _ _).trans (add_le_add (hu2_bdd i hi y) (hdiv_const_le hg1_cd hg1_bdd i hi y hy))
  have hU_on_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i U P.E y| ≤ MU := fun i hi y hy => by
    rw [iteratedDerivWithin_eq_iteratedDeriv huE (hU_cd.of_le (by exact_mod_cast hi)).contDiffAt hy]
    exact hU_bdd i hi y
  -- Numerators `numA = U * w1 - γ * w2`, `numB = U * w2 + γ * w1`
  let numA : ℝ → ℝ := fun y => U y * w1 y - γ * w2 y
  let numB : ℝ → ℝ := fun y => U y * w2 y + γ * w1 y
  have hnumA_cd : ContDiffOn ℝ m numA P.E := (hU_cd.contDiffOn.mul hw1_cd).sub (contDiffOn_const.mul hw2_cd)
  have hnumB_cd : ContDiffOn ℝ m numB P.E := (hU_cd.contDiffOn.mul hw2_cd).add (contDiffOn_const.mul hw1_cd)
  have hnumA_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i numA P.E y| ≤ Mnum := by
    intro i hi y hy
    have hsub : iteratedDerivWithin i numA P.E y =
        iteratedDerivWithin i (fun t => U t * w1 t) P.E y -
        iteratedDerivWithin i (fun t => γ * w2 t) P.E y :=
      iteratedDerivWithin_sub hy huE (((hU_cd.contDiffOn.mul hw1_cd).of_le (by exact_mod_cast hi)) y hy)
        (((contDiffOn_const.mul hw2_cd).of_le (by exact_mod_cast hi)) y hy)
    rw [hsub, iteratedDerivWithin_const_mul hy huE γ ((hw2_cd.of_le (by exact_mod_cast hi)) y hy)]
    have h1 := hmul_on (by linarith) (by positivity) hU_cd.contDiffOn hw1_cd hU_on_bdd hw1_bdd i hi y hy
    have h2 : |γ * iteratedDerivWithin i w2 P.E y| ≤ 1 * (Mu + Mg / κ₀) := by
      rw [abs_mul, abs_of_nonneg hγ0.le]
      exact mul_le_mul hγ1 (hw2_bdd i hi y hy) (abs_nonneg _) zero_le_one
    calc |iteratedDerivWithin i (fun t => U t * w1 t) P.E y - γ * iteratedDerivWithin i w2 P.E y|
        ≤ |iteratedDerivWithin i (fun t => U t * w1 t) P.E y| + |γ * iteratedDerivWithin i w2 P.E y| :=
          abs_sub _ _
      _ ≤ 2 ^ m * MU * (Mu + Mg / κ₀) + 1 * (Mu + Mg / κ₀) := add_le_add h1 h2
      _ = Mnum := by dsimp only [Mnum]; ring
  have hnumB_bdd : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i numB P.E y| ≤ Mnum := by
    intro i hi y hy
    have hadd : iteratedDerivWithin i numB P.E y =
        iteratedDerivWithin i (fun t => U t * w2 t) P.E y +
        iteratedDerivWithin i (fun t => γ * w1 t) P.E y :=
      iteratedDerivWithin_add hy huE (((hU_cd.contDiffOn.mul hw2_cd).of_le (by exact_mod_cast hi)) y hy)
        (((contDiffOn_const.mul hw1_cd).of_le (by exact_mod_cast hi)) y hy)
    rw [hadd, iteratedDerivWithin_const_mul hy huE γ ((hw1_cd.of_le (by exact_mod_cast hi)) y hy)]
    have h1 := hmul_on (by linarith) (by positivity) hU_cd.contDiffOn hw2_cd hU_on_bdd hw2_bdd i hi y hy
    have h2 : |γ * iteratedDerivWithin i w1 P.E y| ≤ 1 * (Mu + Mg / κ₀) := by
      rw [abs_mul, abs_of_nonneg hγ0.le]
      exact mul_le_mul hγ1 (hw1_bdd i hi y hy) (abs_nonneg _) zero_le_one
    calc |iteratedDerivWithin i (fun t => U t * w2 t) P.E y + γ * iteratedDerivWithin i w1 P.E y|
        ≤ |iteratedDerivWithin i (fun t => U t * w2 t) P.E y| + |γ * iteratedDerivWithin i w1 P.E y| :=
          abs_add_le _ _
      _ ≤ 2 ^ m * MU * (Mu + Mg / κ₀) + 1 * (Mu + Mg / κ₀) := add_le_add h1 h2
      _ = Mnum := by dsimp only [Mnum]; ring
  have hA_on : Set.EqOn A (fun y => numA y * (U y ^ 2 + γ ^ 2)⁻¹) P.E := fun y hy => by
    rw [hA_eq y hy, div_eq_mul_inv]; dsimp only [numA, w1, w2]; ring
  have hB_on : Set.EqOn B (fun y => numB y * (U y ^ 2 + γ ^ 2)⁻¹) P.E := fun y hy => by
    rw [hB_eq y hy, div_eq_mul_inv]
  have hA_cd : ContDiffOn ℝ m A P.E := (hnumA_cd.mul hinv_cd.contDiffOn).congr hA_on
  have hB_cd : ContDiffOn ℝ m B P.E := (hnumB_cd.mul hinv_cd.contDiffOn).congr hB_on
  have hMnum_nn : 0 ≤ Mnum := by dsimp only [Mnum]; positivity
  have hCinv_nn : 0 ≤ WaveZ1.Cinv m (c ^ 2) Mden := WaveZ1.Cinv_nonneg m (by positivity) (by linarith)
  refine ⟨hA_cd, hB_cd, fun i hi y hy => ⟨?_, ?_⟩⟩
  · rw [iteratedDerivWithin_congr hA_on hy]
    exact hmul_on hMnum_nn hCinv_nn hnumA_cd hinv_cd.contDiffOn hnumA_bdd hinv_bdd i hi y hy
  · rw [iteratedDerivWithin_congr hB_on hy]
    exact hmul_on hMnum_nn hCinv_nn hnumB_cd hinv_cd.contDiffOn hnumB_bdd hinv_bdd i hi y hy

/-- Elementary Lipschitz bound for `gker κ v` in `κ` for `0 < κ₀ ≤ κ₁ ≤ κ₂` and `v ≠ 0`:
`0 ≤ gker κ₁ v - gker κ₂ v ≤ 2 * ((κ₂² - κ₁²) / κ₀²) * gker (κ₀ / √2) v`. -/
lemma gker_sub_le {κ₀ κ₁ κ₂ v : ℝ} (hκ₀ : 0 < κ₀) (h1 : κ₀ ≤ κ₁) (h12 : κ₁ ≤ κ₂) (hv : v ≠ 0) :
    0 ≤ gker κ₁ v - gker κ₂ v ∧
    gker κ₁ v - gker κ₂ v ≤ 2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2) * gker (κ₀ / √2) v := by
  have hκ₁ : 0 < κ₁ := lt_of_lt_of_le hκ₀ h1
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ h12
  have hκ0s : 0 < κ₀ / √2 := by positivity
  have hge : gker κ₂ v ≤ gker κ₁ v := by
    have hsq : κ₁ ^ 2 ≤ κ₂ ^ 2 := by nlinarith
    exact WaveKernel.gker_anti hκ₁ hv hκ₂ hv (mul_le_mul_of_nonneg_right hsq (sq_nonneg v))
  refine ⟨sub_nonneg.mpr hge, ?_⟩
  unfold gker
  have hi1 := WaveKernel.gker_integrableOn hκ₁ hv
  have hi2 := WaveKernel.gker_integrableOn hκ₂ hv
  have hi0 := WaveKernel.gker_integrableOn hκ0s hv
  rw [← mul_sub, ← integral_sub hi1 hi2, mul_left_comm,
    ← integral_const_mul (2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (hi1.sub hi2) (hi0.const_mul _) measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := ht
  set a1 : ℝ := κ₁ ^ 2 * v ^ 2 / (4 * t)
  set a2 : ℝ := κ₂ ^ 2 * v ^ 2 / (4 * t)
  have ha1_nn : 0 ≤ a1 := by positivity
  have h1m : 1 - exp (-(a2 - a1)) ≤ a2 - a1 := by
    have := Real.add_one_le_exp (-(a2 - a1)); linarith
  have hu_exp : a1 ≤ 2 * exp (a1 / 2) := by
    have := Real.add_one_le_exp (a1 / 2); linarith
  have hdiff_eq : a2 - a1 = ((κ₂ ^ 2 - κ₁ ^ 2) / κ₁ ^ 2) * a1 := by
    dsimp only [a1, a2]; field_simp [hκ₁.ne', ht_pos.ne']
  have hhalf_le : (κ₀ / √2) ^ 2 * v ^ 2 / (4 * t) ≤ a1 / 2 := by
    dsimp only [a1]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : κ₀ ^ 2 ≤ κ₁ ^ 2 := by nlinarith
    have hdiv : κ₀ ^ 2 / 2 * v ^ 2 / (4 * t) = κ₀ ^ 2 * v ^ 2 / (4 * t) / 2 := by ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg v)) (by positivity)) (by norm_num)
  have hfactor : exp (-a1) - exp (-a2) ≤
      2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2) * exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t))) := by
    have hsub_eq : exp (-a1) - exp (-a2) = exp (-a1) * (1 - exp (-(a2 - a1))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hratio : (κ₂ ^ 2 - κ₁ ^ 2) / κ₁ ^ 2 ≤ (κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2 := by
      apply div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by nlinarith)
    have hprod_exp : exp (-a1) * exp (a1 / 2) = exp (-(a1 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_mono : exp (-(a1 / 2)) ≤ exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t))) :=
      Real.exp_le_exp.mpr (neg_le_neg hhalf_le)
    calc exp (-a1) - exp (-a2)
        = exp (-a1) * (1 - exp (-(a2 - a1))) := hsub_eq
      _ ≤ exp (-a1) * (a2 - a1) := mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le
      _ = ((κ₂ ^ 2 - κ₁ ^ 2) / κ₁ ^ 2) * (exp (-a1) * a1) := by rw [hdiff_eq]; ring
      _ ≤ ((κ₂ ^ 2 - κ₁ ^ 2) / κ₁ ^ 2) * (exp (-a1) * (2 * exp (a1 / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_exp (Real.exp_pos _).le) (by
            apply div_nonneg (by nlinarith) (by positivity))
      _ = 2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₁ ^ 2) * exp (-(a1 / 2)) := by
          rw [show exp (-a1) * (2 * exp (a1 / 2)) = 2 * (exp (-a1) * exp (a1 / 2)) by ring, hprod_exp]; ring
      _ ≤ 2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2) * exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num)) hexp_mono
            (Real.exp_pos _).le (by apply mul_nonneg (by norm_num); exact div_nonneg (by nlinarith) (by positivity))
  have h1e : exp (-t - κ₁ ^ 2 * v ^ 2 / (4 * t)) = exp (-t) * exp (-a1) := by
    dsimp only [a1]; rw [← Real.exp_add, sub_eq_add_neg]
  have h2e : exp (-t - κ₂ ^ 2 * v ^ 2 / (4 * t)) = exp (-t) * exp (-a2) := by
    dsimp only [a2]; rw [← Real.exp_add, sub_eq_add_neg]
  have h0e : exp (-t - (κ₀ / √2) ^ 2 * v ^ 2 / (4 * t)) =
      exp (-t) * exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t))) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [h1e, h2e, h0e, ← sub_div, ← mul_sub]
  have hrhs_eq : 2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2) *
      (exp (-t) * exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t))) / t) =
      exp (-t) * (2 * ((κ₂ ^ 2 - κ₁ ^ 2) / κ₀ ^ 2) * exp (-((κ₀ / √2) ^ 2 * v ^ 2 / (4 * t)))) / t := by
    ring
  rw [hrhs_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le) ht_pos.le

/-- For `L` sufficiently large (depending only on `S`), a tuned critical point forces
`3 / 4 * S.lamC < lamf`. -/
lemma strip_lamf_gt_three_quarters {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
      3 / 4 * S.lamC < lamf := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : 0 < S.lamC := hcross.1
  have hab : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  obtain ⟨Cproj, hproj_lo, _⟩ := frozen_away hS (S.lamC / 4) (by positivity)
  set M0 : ℝ := S.mstar (S.lamC / 2) 0
  obtain ⟨c', C', hc', hnear⟩ := nearcrit hS M0
  set C1 : ℝ := max C' 1
  have hC1 : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C0 : ℝ := max Cproj 1
  have hC0 : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max 1 (4 * C0 * C1), le_max_left _ _, fun L lamf q Pv hL hcr hnear_lam _ => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL_ge : 4 * C0 * C1 ≤ L := (le_max_right _ _).trans hL
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := hcr.z_pos
  have hlam_pos : 0 < lamf := by linarith
  have hμ_le : μ ≤ (4 * C0 * C1)⁻¹ := by
    dsimp only [μ]
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    exact inv_anti₀ (by positivity) (hL_ge.trans hpow)
  by_contra hle
  push Not at hle
  have hproj_le : S.projNorm μ q Pv ≤ Cproj :=
    hproj_lo lamf μ q Pv (by linarith) (by linarith) hcr
  -- `mstar lamf 0 ≤ mstar (S.lamC / 2) 0 = M0`
  have hm_le : S.mstar lamf 0 ≤ M0 := by
    unfold Shear.mstar M0
    have hφ_nn : 0 ≤ S.P.normSqφ := by
      unfold Profile.normSqφ
      have := intervalIntegral.integral_nonneg (μ := volume) hab (fun y _ => sq_nonneg (S.P.φ y))
      linarith
    have hlog : log (1 / lamf) ≤ log (1 / (S.lamC / 2)) :=
      log_le_log (div_pos zero_lt_one hlam_pos)
        (div_le_div_of_nonneg_left zero_le_one (by positivity) hnear_lam)
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hlog) (by positivity)
  have hP_le : S.ip Pv Pv ≤ C1 := by
    have h := (hnear lamf 0 μ q Pv hlam_pos le_rfl hcr hm_le).2.2.2
    rw [add_zero, div_one] at h
    exact h.trans (le_max_left _ _)
  have hqP : S.ip q Pv = μ⁻¹ := by
    have h1 : S.ip q (S.opD lamf 0 q) = -μ * S.ip q Pv := by
      rw [WaveKernel.ip_congr_ae_right hab hcr.eqD, WaveKernel.ip_smul_right]
    have h2 : -μ * S.ip q Pv = -1 := h1.symm.trans hcr.norm
    have h3 : μ * S.ip q Pv = 1 := by linarith
    field_simp [hμ_pos.ne']
    linarith
  have hcs := WaveKernel.ip_cauchy_schwarz hab hcr.q_L2 hcr.P_L2
  rw [hqP, abs_of_pos (inv_pos.mpr hμ_pos)] at hcs
  have hsq := pow_le_pow_left₀ (by positivity) hcs 2
  rw [mul_pow, Real.sq_sqrt (WaveKernel.ip_nonneg hab q),
    Real.sq_sqrt (WaveKernel.ip_nonneg hab Pv)] at hsq
  have hqq_ge : (μ ^ 2 * C1)⁻¹ ≤ S.ip q q := by
    have h1 : (μ⁻¹) ^ 2 ≤ S.ip q q * C1 :=
      hsq.trans (mul_le_mul_of_nonneg_left hP_le (WaveKernel.ip_nonneg hab q))
    rw [inv_pow] at h1
    rw [mul_inv, ← div_eq_mul_inv, div_le_iff₀ hC1]
    exact h1
  have hproj_ge : (2 * μ * C1)⁻¹ ≤ S.projNorm μ q Pv := by
    unfold Shear.projNorm
    have hP_nn : 0 ≤ S.ip Pv Pv := WaveKernel.ip_nonneg hab Pv
    calc (2 * μ * C1)⁻¹ = μ / 2 * (μ ^ 2 * C1)⁻¹ := by field_simp [hμ_pos.ne', hC1.ne']
      _ ≤ μ / 2 * S.ip q q := mul_le_mul_of_nonneg_left hqq_ge (by positivity)
      _ ≤ μ / 2 * (S.ip q q + S.ip Pv Pv) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlt_contr : 2 * C0 ≤ S.projNorm μ q Pv := by
    calc 2 * C0 = (2 * (4 * C0 * C1)⁻¹ * C1)⁻¹ := by field_simp [hC0.ne', hC1.ne']; ring
      _ ≤ (2 * μ * C1)⁻¹ := inv_anti₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le (by norm_num)) hC1.le)
      _ ≤ S.projNorm μ q Pv := hproj_ge
  have : Cproj ≤ C0 := le_max_left _ _
  linarith

/-- Uniform coercivity of `S.opD κ 0` on `[3 / 2 * S.lamC, k * S.lamC]` for `k ≥ 2`. -/
lemma strip_high_coerc {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {k : ℕ} (hk : 2 ≤ k) :
    ∃ cD : ℝ, 0 < cD ∧ ∀ κ : ℝ, 3 / 2 * S.lamC ≤ κ → κ ≤ (k : ℝ) * S.lamC →
      ∀ e : ℝ → ℝ, S.L2 e → cD * S.ip e e ≤ S.ip e (S.opD κ 0 e) := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : 0 < S.lamC := hcross.1
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hab : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  set κ₀ : ℝ := 3 / 2 * S.lamC
  set κ₁ : ℝ := (k : ℝ) * S.lamC
  have hκ₀ : 0 < κ₀ := by positivity
  have hκ₀_le : κ₀ ≤ κ₁ := by
    dsimp only [κ₀, κ₁]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  -- Step 1: `κ ↦ S.Delta κ 0` is Lipschitz (hence continuous) on `Icc κ₀ κ₁`
  obtain ⟨M0, hM0_nn, hM0_le⟩ := WaveKernel.strip_Gev_abs_le hS (by positivity : 0 < κ₀ / √2)
  have hφ_cont : Continuous S.P.φ := hS.strip.φ_smooth.continuous
  obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.continuousOn (s := S.P.Eplus))
  set Cφ : ℝ := max Cφ0 0
  have hCφ : 0 ≤ Cφ := le_max_right _ _
  have hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ := fun y hy => by
    have := hCφ0 y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  set L_D : ℝ := √(2 * (S.P.hi - S.P.lo)) * Cφ ^ 2 * (4 * κ₁ / κ₀ ^ 2) * M0
  have hL_D_nn : 0 ≤ L_D := by
    have : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hab
    positivity
  have hOp_diff : ∀ κa κb : ℝ, κ₀ ≤ κa → κa ≤ κb → κb ≤ κ₁ →
      ∀ e : ℝ → ℝ, S.L2 e → S.ip e e = 1 →
      |S.ip e (S.opD κa 0 e) - S.ip e (S.opD κb 0 e)| ≤ L_D * (κb - κa) := by
    intro κa κb hka hkab hkb e he hee
    have hκa : 0 < κa := lt_of_lt_of_le hκ₀ hka
    have hκb : 0 < κb := lt_of_lt_of_le hκa hkab
    have hba := hS.blocks κa 0 hκa le_rfl
    have hbb := hS.blocks κb 0 hκb le_rfl
    rw [← WaveKernel.ip_sub_right hab he (hba.D_L2 e he) (hbb.D_L2 e he)]
    have hsub_eq : (fun y => S.opD κa 0 e y - S.opD κb 0 e y) =
        fun y => -(S.P.φ y * (S.Gev κa (fun t => S.P.φ t * e t) y -
          S.Gev κb (fun t => S.P.φ t * e t) y)) := funext fun y => by
      unfold Shear.opD; ring
    have hGdiff_le : ∀ y ∈ S.P.Eplus,
        |S.Gev κa (fun t => S.P.φ t * e t) y - S.Gev κb (fun t => S.P.φ t * e t) y| ≤
        2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ) := by
      intro y hy
      have hφe : MemLp (fun t => S.P.φ t * e t) 2 (volume.restrict S.P.Eplus) := by
        refine (he.const_mul Cφ).mono (hφ_cont.measurable.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hCφ]
        exact mul_le_mul_of_nonneg_right (hφ_bdd t ht) (abs_nonneg _)
      have hka_mem := WaveKernel.strip_gker_ev_memLp hκa hlo hab hy
      have hkb_mem := WaveKernel.strip_gker_ev_memLp hκb hlo hab hy
      have hk0_mem := WaveKernel.strip_gker_ev_memLp (by positivity : 0 < κ₀ / √2) hlo hab hy
      have hka_int : Integrable (fun y' => (gker κa (y - y') + gker κa (y + y')) * (S.P.φ y' * e y'))
          (volume.restrict S.P.Eplus) := hka_mem.integrable_mul hφe
      have hkb_int : Integrable (fun y' => (gker κb (y - y') + gker κb (y + y')) * (S.P.φ y' * e y'))
          (volume.restrict S.P.Eplus) := hkb_mem.integrable_mul hφe
      unfold Shear.Gev
      rw [hS.hg, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
      dsimp only [Profile.Eplus] at hka_int hkb_int ⊢
      rw [← integral_sub hka_int hkb_int]
      have habs_int : |∫ y' in S.P.Eplus,
            ((gker κa (y - y') + gker κa (y + y')) * (S.P.φ y' * e y') -
              (gker κb (y - y') + gker κb (y + y')) * (S.P.φ y' * e y'))| ≤
          ∫ y' in S.P.Eplus, 2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) *
            ((gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y')) * |S.P.φ y' * e y'|) := by
        calc |∫ y' in S.P.Eplus, _|
            ≤ ∫ y' in S.P.Eplus, |((gker κa (y - y') + gker κa (y + y')) * (S.P.φ y' * e y') -
                (gker κb (y - y') + gker κb (y + y')) * (S.P.φ y' * e y'))| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ y' in S.P.Eplus, 2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) *
                ((gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y')) * |S.P.φ y' * e y'|) := by
              refine integral_mono_ae ((hka_mem.integrable_mul hφe).sub (hkb_mem.integrable_mul hφe)).abs
                ((hk0_mem.integrable_mul hφe.abs).const_mul _) ?_
              have hne_y : ∀ᵐ y' ∂(volume.restrict S.P.Eplus), y' ≠ y :=
                ae_restrict_of_ae (show ∀ᵐ y' ∂volume, y' ≠ y by simp [ae_iff])
              filter_upwards [ae_restrict_mem measurableSet_Icc, hne_y] with y' hy' hne
              have hsub_ne : y - y' ≠ 0 := sub_ne_zero.mpr hne.symm
              have hadd_ne : y + y' ≠ 0 := by linarith [hy.1, hy'.1]
              have hd1 := gker_sub_le hκ₀ hka hkab hsub_ne
              have hd2 := gker_sub_le hκ₀ hka hkab hadd_ne
              have hfact : (gker κa (y - y') + gker κa (y + y')) * (S.P.φ y' * e y') -
                  (gker κb (y - y') + gker κb (y + y')) * (S.P.φ y' * e y') =
                  ((gker κa (y - y') - gker κb (y - y')) + (gker κa (y + y') - gker κb (y + y'))) *
                    (S.P.φ y' * e y') := by ring
              rw [hfact, abs_mul, abs_of_nonneg (by linarith [hd1.1, hd2.1])]
              have hsum_le : (gker κa (y - y') - gker κb (y - y')) + (gker κa (y + y') - gker κb (y + y')) ≤
                  2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y')) := by
                linarith [hd1.2, hd2.2]
              calc _ ≤ (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) *
                      (gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y'))) * |S.P.φ y' * e y'| :=
                    mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
                _ = _ := by ring
      rw [integral_const_mul] at habs_int
      have hG0_le : ∫ y' in S.P.Eplus, (gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y')) * |S.P.φ y' * e y'| ≤ M0 * Cφ := by
        have hφabse : S.L2 (fun t => S.P.φ t * |e t|) := by
          refine ((WaveKernel.L2_abs he).const_mul Cφ).mono
            (hφ_cont.measurable.aestronglyMeasurable.mul (WaveKernel.L2_abs he).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hCφ]
          exact mul_le_mul_of_nonneg_right (hφ_bdd t ht) (abs_nonneg _)
        have hM := hM0_le (κ₀ / √2) le_rfl (fun t => S.P.φ t * |e t|) hφabse y hy
        have hip_le : S.ip (fun t => S.P.φ t * |e t|) (fun t => S.P.φ t * |e t|) ≤ Cφ ^ 2 := by
          unfold Shear.ip
          rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
          have h1 : ∫ t in S.P.Eplus, (S.P.φ t * |e t|) * (S.P.φ t * |e t|) ≤
              ∫ t in S.P.Eplus, Cφ ^ 2 * (e t * e t) := by
            refine setIntegral_mono_on (hφabse.integrable_mul hφabse)
              ((he.integrable_mul he).const_mul (Cφ ^ 2)) measurableSet_Icc fun t ht => ?_
            have hsq : S.P.φ t ^ 2 ≤ Cφ ^ 2 := by
              rw [← sq_abs (S.P.φ t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd t ht) 2
            have heq1 : (S.P.φ t * |e t|) * (S.P.φ t * |e t|) = S.P.φ t ^ 2 * (e t * e t) := by
              rw [show (S.P.φ t * |e t|) * (S.P.φ t * |e t|) = S.P.φ t ^ 2 * (|e t| ^ 2) by ring, sq_abs]; ring
            rw [heq1]
            exact mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
          rw [integral_const_mul] at h1
          have hip_e : 2 * ∫ t in S.P.Eplus, e t * e t = 1 := by
            have := hee; unfold Shear.ip at this
            rwa [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc] at this
          dsimp only [Profile.Eplus] at h1 hip_e
          nlinarith
        have hsqrt_le : √(S.ip (fun t => S.P.φ t * |e t|) (fun t => S.P.φ t * |e t|)) ≤ Cφ :=
          (Real.sqrt_le_sqrt hip_le).trans (by rw [Real.sqrt_sq hCφ])
        have hGe_eq : S.Gev (κ₀ / √2) (fun t => S.P.φ t * |e t|) y =
            ∫ y' in S.P.Eplus, (gker (κ₀ / √2) (y - y') + gker (κ₀ / √2) (y + y')) * |S.P.φ y' * e y'| := by
          unfold Shear.Gev
          rw [hS.hg, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
          refine setIntegral_congr_fun measurableSet_Icc fun y' hy' => ?_
          have hφ_nn : 0 ≤ S.P.φ y' := by
            by_cases hi : y' ∈ Ioo S.P.lo S.P.hi
            · exact (hS.strip.φ_pos y' hi).le
            · rw [hS.strip.φ_zero y' (by linarith [hy'.1]) hi]
          rw [abs_mul, abs_of_nonneg hφ_nn]
        rw [hGe_eq] at hM
        exact ((le_abs_self _).trans hM).trans (mul_le_mul_of_nonneg_left hsqrt_le hM0_nn.le)
      exact habs_int.trans (mul_le_mul_of_nonneg_left hG0_le (by
        apply mul_nonneg (by norm_num); exact div_nonneg (by nlinarith) (by positivity)))
    -- Now bound `|S.ip e (opD κa 0 e - opD κb 0 e)|` by Cauchy–Schwarz!
    have hdiff_L2 : S.L2 (fun y => S.opD κa 0 e y - S.opD κb 0 e y) :=
      (hba.D_L2 e he).sub (hbb.D_L2 e he)
    have hcs := WaveKernel.ip_cauchy_schwarz hab he hdiff_L2
    rw [hee, Real.sqrt_one, one_mul] at hcs
    have hnorm_diff : S.ip (fun y => S.opD κa 0 e y - S.opD κb 0 e y)
        (fun y => S.opD κa 0 e y - S.opD κb 0 e y) ≤
        (2 * (S.P.hi - S.P.lo)) * (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) ^ 2 := by
      unfold Shear.ip
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
      have hpw : ∀ y ∈ S.P.Eplus,
          (S.opD κa 0 e y - S.opD κb 0 e y) * (S.opD κa 0 e y - S.opD κb 0 e y) ≤
          (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) ^ 2 := fun y hy => by
        have h1 : |S.opD κa 0 e y - S.opD κb 0 e y| ≤ Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ)) := by
          have := congrFun hsub_eq y; rw [this, abs_neg, abs_mul]
          exact mul_le_mul (hφ_bdd y hy) (hGdiff_le y hy) (abs_nonneg _) hCφ
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, sq] at hsq; exact hsq
      have hdiff_sq_int : IntegrableOn (fun y => (S.opD κa 0 e y - S.opD κb 0 e y) * (S.opD κa 0 e y - S.opD κb 0 e y))
          S.P.Eplus := hdiff_L2.integrable_mul hdiff_L2
      have hle := setIntegral_mono_on hdiff_sq_int
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpw
      rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
      dsimp only [Profile.Eplus] at hle
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle
      nlinarith
    have hsqrt_le : √(S.ip (fun y => S.opD κa 0 e y - S.opD κb 0 e y)
        (fun y => S.opD κa 0 e y - S.opD κb 0 e y)) ≤ L_D * (κb - κa) := by
      have hfac_nn : 0 ≤ Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ)) := by
        apply mul_nonneg hCφ
        exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by nlinarith) (by positivity)))
          (mul_nonneg hM0_nn.le hCφ)
      have hsq_le : √(S.ip (fun y => S.opD κa 0 e y - S.opD κb 0 e y)
          (fun y => S.opD κa 0 e y - S.opD κb 0 e y)) ≤
          √(2 * (S.P.hi - S.P.lo)) * (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) := by
        calc _ ≤ √((2 * (S.P.hi - S.P.lo)) * (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) ^ 2) :=
              Real.sqrt_le_sqrt hnorm_diff
          _ = √(2 * (S.P.hi - S.P.lo)) * √((Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) ^ 2) :=
              Real.sqrt_mul (by linarith) _
          _ = √(2 * (S.P.hi - S.P.lo)) * (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ))) := by
              rw [Real.sqrt_sq hfac_nn]
      have hdiff_sq : κb ^ 2 - κa ^ 2 ≤ 2 * κ₁ * (κb - κa) := by
        have : κb ^ 2 - κa ^ 2 = (κb + κa) * (κb - κa) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine hsq_le.trans ?_
      dsimp only [L_D]
      have h1 : 2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) ≤ (4 * κ₁ / κ₀ ^ 2) * (κb - κa) := by
        rw [show (4 * κ₁ / κ₀ ^ 2) * (κb - κa) = 2 * ((2 * κ₁ * (κb - κa)) / κ₀ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff_sq (by positivity)) (by norm_num)
      calc √(2 * (S.P.hi - S.P.lo)) * (Cφ * (2 * ((κb ^ 2 - κa ^ 2) / κ₀ ^ 2) * (M0 * Cφ)))
          ≤ √(2 * (S.P.hi - S.P.lo)) * (Cφ * ((4 * κ₁ / κ₀ ^ 2) * (κb - κa) * (M0 * Cφ))) := by gcongr
        _ = _ := by ring
    exact hcs.trans hsqrt_le
  -- Step 2: `|S.Delta κa 0 - S.Delta κb 0| ≤ L_D * |κa - κb|` on `Icc κ₀ κ₁`
  have hS_ne : ∀ κ : ℝ, {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ 0 e) / (1 + 0)}.Nonempty := by
    intro κ
    have hnorm_pos : 0 < S.P.normSqφ := by
      unfold Profile.normSqφ
      have h1 : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by
        rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
        have hcont : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
          (hφ_cont.pow 2).continuousOn
        have hmid : (S.P.lo + S.P.hi) / 2 ∈ Ioo S.P.lo S.P.hi :=
          ⟨by linarith [hS.strip.lo_lt_hi], by linarith [hS.strip.lo_lt_hi]⟩
        have hpos_mid : 0 < S.P.φ ((S.P.lo + S.P.hi) / 2) ^ 2 :=
          sq_pos_of_pos (hS.strip.φ_pos _ hmid)
        rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
        exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (Eventually.of_forall fun y => sq_nonneg (S.P.φ y))
          ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)).mpr (by
            have hopen : IsOpen (Function.support (fun y => S.P.φ y ^ 2) ∩ Ioo S.P.lo S.P.hi) :=
              (isOpen_ne.preimage (hφ_cont.pow 2)).inter isOpen_Ioo
            exact hopen.measure_pos volume ⟨(S.P.lo + S.P.hi) / 2, hpos_mid.ne', hmid⟩)
      linarith
    have hu_L2 : S.L2 S.u := by
      have hφ_L2 : S.L2 S.P.φ := WaveKernel.L2_const_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd
      have heq_u : S.u = fun y => (√S.P.normSqφ)⁻¹ * S.P.φ y := funext fun y => by
        unfold Shear.u; ring
      rw [heq_u]
      exact WaveKernel.L2_smul _ hφ_L2
    have hu_ip : S.ip S.u S.u = 1 := by
      unfold Shear.ip Shear.u Profile.normSqφ at *
      have hIpos : 0 < ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2 := by linarith
      have heq : (fun y => S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2) *
          (S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2))) =
          fun y => (2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2)⁻¹ * (S.P.φ y ^ 2) := funext fun y => by
        rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hnorm_pos.le]; ring
      rw [heq, intervalIntegral.integral_const_mul]
      field_simp [hnorm_pos.ne', hIpos.ne']
    exact ⟨S.ip S.u (S.opD κ 0 S.u) / (1 + 0), S.u, hu_L2, hu_ip, rfl⟩
  have hS_bdd : ∀ κ : ℝ, 0 < κ →
      BddBelow {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ 0 e) / (1 + 0)} := by
    intro κ hκ
    have hblk := hS.blocks κ 0 hκ le_rfl
    refine ⟨-(C + S.mstar κ 0 * (S.ip S.u S.u)), ?_⟩
    rintro a ⟨e, he, hee, rfl⟩
    have hA := hblk.A_bound e e he he
    rw [hee, Real.sqrt_one, mul_one, mul_one] at hA
    have hm_nn : 0 ≤ S.mstar κ 0 := by
      unfold Shear.mstar Profile.normSqφ
      have h1 := intervalIntegral.integral_nonneg (μ := volume) hab (fun y _ => sq_nonneg (S.P.φ y))
      exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (le_max_right _ _)
    have hu_L2' : S.L2 S.u := by
      have hφ_L2 : S.L2 S.P.φ := WaveKernel.L2_const_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd
      have heq_u : S.u = fun y => (√S.P.normSqφ)⁻¹ * S.P.φ y := funext fun y => by
        unfold Shear.u; ring
      rw [heq_u]
      exact WaveKernel.L2_smul _ hφ_L2
    have hcs := WaveKernel.ip_cauchy_schwarz hab he hu_L2'
    rw [hee, Real.sqrt_one, one_mul] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, Real.sq_sqrt (WaveKernel.ip_nonneg hab S.u)] at hsq
    have hprod : S.ip e S.u * S.ip S.u e ≤ S.ip S.u S.u := by
      rw [WaveKernel.ip_symm S.u e, ← sq]; exact hsq
    have hlo_A := (abs_le.mp hA).1
    nlinarith
  have hDelta_le : ∀ κ : ℝ, 0 < κ → ∀ e : ℝ → ℝ, S.L2 e → S.Delta κ 0 * S.ip e e ≤ S.ip e (S.opD κ 0 e) := by
    intro κ hκ e he
    have hee_nn : 0 ≤ S.ip e e := WaveKernel.ip_nonneg hab e
    rcases eq_or_lt_of_le hee_nn with h0 | hpos
    · have hae : e =ᵐ[volume.restrict S.P.Eplus] 0 := by
        have hLp : ‖he.toLp e‖ ^ 2 = 0 := by
          have := ip_self_eq_two_norm_sq hab (he.toLp e)
          rw [WaveKernel.ip_congr_ae_left hab (MemLp.coeFn_toLp he),
            WaveKernel.ip_congr_ae_right hab (MemLp.coeFn_toLp he), ← h0] at this
          linarith
        have hzero : he.toLp e = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hLp)
        exact (MemLp.coeFn_toLp he).symm.trans (by rw [hzero]; exact Lp.coeFn_zero _ _ _)
      rw [← h0, mul_zero, WaveKernel.ip_congr_ae_left hab hae]
      unfold Shear.ip; simp
    · set c0 : ℝ := (√(S.ip e e))⁻¹
      have hc0 : 0 < c0 := by positivity
      have he1 : S.L2 (fun y => c0 * e y) := WaveKernel.L2_smul c0 he
      have hip1 : S.ip (fun y => c0 * e y) (fun y => c0 * e y) = 1 := by
        rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right]
        dsimp only [c0]
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hmem : S.ip (fun y => c0 * e y) (S.opD κ 0 (fun y => c0 * e y)) / (1 + 0) ∈
          {a | ∃ e', S.L2 e' ∧ S.ip e' e' = 1 ∧ a = S.ip e' (S.opD κ 0 e') / (1 + 0)} :=
        ⟨fun y => c0 * e y, he1, hip1, rfl⟩
      have hinf : S.Delta κ 0 ≤ S.ip (fun y => c0 * e y) (S.opD κ 0 (fun y => c0 * e y)) / (1 + 0) :=
        csInf_le (hS_bdd κ hκ) hmem
      have hsc : S.ip (fun y => c0 * e y) (S.opD κ 0 (fun y => c0 * e y)) = c0 ^ 2 * S.ip e (S.opD κ 0 e) := by
        have hop : S.opD κ 0 (fun y => c0 * e y) = fun y => c0 * S.opD κ 0 e y :=
          funext fun y => WaveKernel.opD_smul S κ 0 c0 e y
        rw [hop, WaveKernel.ip_smul_left, WaveKernel.ip_smul_right]; ring
      rw [hsc, add_zero, div_one] at hinf
      have hmul := mul_le_mul_of_nonneg_right hinf hpos.le
      dsimp only [c0] at hmul
      rw [inv_pow, Real.sq_sqrt hpos.le] at hmul
      have hr : (S.ip e e)⁻¹ * S.ip e (S.opD κ 0 e) * S.ip e e = S.ip e (S.opD κ 0 e) := by
        field_simp [hpos.ne']
      linarith
  have hDelta_lip : ∀ κa ∈ Icc κ₀ κ₁, ∀ κb ∈ Icc κ₀ κ₁, |S.Delta κa 0 - S.Delta κb 0| ≤ L_D * |κa - κb| := by
    have hone : ∀ κa κb : ℝ, κ₀ ≤ κa → κa ≤ κb → κb ≤ κ₁ → |S.Delta κa 0 - S.Delta κb 0| ≤ L_D * (κb - κa) := by
      intro κa κb hka hkab hkb
      have hκa : 0 < κa := lt_of_lt_of_le hκ₀ hka
      have hκb : 0 < κb := lt_of_lt_of_le hκa hkab
      rw [abs_le]; constructor
      · -- `S.Delta κb 0 - L_D * (κb - κa) ≤ S.Delta κa 0`
        have : S.Delta κb 0 - L_D * (κb - κa) ≤ S.Delta κa 0 := by
          refine le_csInf (hS_ne κa) ?_
          rintro a ⟨e, he, hee, rfl⟩
          rw [add_zero, div_one]
          have h1 := hDelta_le κb hκb e he
          rw [hee, mul_one] at h1
          have h2 := (abs_le.mp (hOp_diff κa κb hka hkab hkb e he hee)).1
          linarith
        linarith
      · -- `S.Delta κa 0 - S.Delta κb 0 ≤ L_D * (κb - κa)`
        have : S.Delta κa 0 - L_D * (κb - κa) ≤ S.Delta κb 0 := by
          refine le_csInf (hS_ne κb) ?_
          rintro a ⟨e, he, hee, rfl⟩
          rw [add_zero, div_one]
          have h1 := hDelta_le κa hκa e he
          rw [hee, mul_one] at h1
          have h2 := (abs_le.mp (hOp_diff κa κb hka hkab hkb e he hee)).2
          linarith
        linarith
    intro κa ha κb hb
    rcases le_total κa κb with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact hone κa κb ha.1 h hb.2
    · rw [abs_sub_comm (S.Delta κa 0), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hone κb κa hb.1 h ha.2
  have hDelta_cont : ContinuousOn (fun κ => S.Delta κ 0) (Icc κ₀ κ₁) := by
    rw [Metric.continuousOn_iff]
    intro κ hκ ε hε
    refine ⟨ε / (L_D + 1), by positivity, fun κ' hκ' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |S.Delta κ' 0 - S.Delta κ 0| ≤ L_D * |κ' - κ| := hDelta_lip κ' hκ' κ hκ
      _ ≤ (L_D + 1) * |κ' - κ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L_D + 1) * (ε / (L_D + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [(by positivity : L_D + 1 ≠ 0)]
  obtain ⟨κmin, hκmin_mem, hκmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨κ₀, left_mem_Icc.mpr hκ₀_le⟩ hDelta_cont
  have hΔ_pos : 0 < S.Delta κmin 0 :=
    hcross.2.2.2.2.2 κmin (by
      change S.lamC < κmin
      dsimp only [κ₀] at hκmin_mem; linarith [hκmin_mem.1])
  refine ⟨S.Delta κmin 0, hΔ_pos, fun κ hlo_κ hhi_κ e he => ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀ hlo_κ
  have h1 : S.Delta κmin 0 ≤ S.Delta κ 0 := hκmin_le ⟨hlo_κ, hhi_κ⟩
  exact (mul_le_mul_of_nonneg_right h1 (WaveKernel.ip_nonneg hab e)).trans (hDelta_le κ hκ_pos e he)

/-- Scaling derivative bound for `y ↦ f (c * y)`. -/
private lemma iteratedDeriv_comp_const_mul_le {f : ℝ → ℝ} {m : ℕ} {c M : ℝ}
    (hf : ContDiff ℝ m f) (hc : 0 < c) (_hM : 0 ≤ M)
    (hbdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j f y| ≤ M) :
    ContDiff ℝ m (fun y => f (c * y)) ∧
      ∀ j ≤ m, ∀ y, |iteratedDeriv j (fun t => f (c * t)) y| ≤ max 1 (c ^ m) * M := by
  refine ⟨hf.comp (contDiff_const.mul contDiff_id), fun j hj y => ?_⟩
  have h1 : iteratedDeriv j (fun t => f (c * t)) y = c ^ j * iteratedDeriv j f (c * y) :=
    congrFun (iteratedDeriv_comp_const_mul (hf.of_le (by exact_mod_cast hj)) c) y
  rw [h1, abs_mul, abs_pow, abs_of_pos hc]
  have hcj : c ^ j ≤ max 1 (c ^ m) := by
    rcases le_or_gt 1 c with hc1 | hc1
    · exact (pow_le_pow_right₀ hc1 hj).trans (le_max_right _ _)
    · exact (pow_le_one₀ hc.le hc1.le).trans (le_max_left _ _)
  exact mul_le_mul hcj (hbdd j hj (c * y)) (abs_nonneg _) (le_trans zero_le_one (le_max_left _ _))

/-- Split `gkerRaw κ v = gkerTRaw κ v - ∑'_{n ≠ 0} gkerRaw κ (v + 2π n)` on `[-3π/4, 3π/4]`. -/
private lemma gkerRaw_eq_gkerTRaw_sub_tail {κ v : ℝ} (hκ : 0 < κ)
    (hv : v ∈ Icc (-(3 * π / 4)) (3 * π / 4)) :
    WaveFourier.gkerRaw κ v = WaveFourier.gkerTRaw κ v -
      ∑' n : ℤ, if n = 0 then 0 else WaveFourier.gkerRaw κ (v + 2 * π * n) := by
  have h_inv_sq : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
    refine (WaveFourier.summable_inv_one_add_sq.mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  let f0 : ℤ → ℝ := fun n => if n = 0 then WaveFourier.gkerRaw κ v else 0
  let f1 : ℤ → ℝ := fun n => if n = 0 then 0 else WaveFourier.gkerRaw κ (v + 2 * π * n)
  have hf0_sum : Summable f0 := summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [f0, Finset.mem_singleton.not.mp hn]
  have hf1_sum : Summable f1 := by
    refine (h_inv_sq.mul_left (2 / (π ^ 3 * κ ^ 2))).of_nonneg_of_le (fun n => by
      dsimp only [f1]; split_ifs; exact le_rfl; exact WaveFourier.gkerRaw_nonneg _ _) fun n => ?_
    dsimp only [f1]
    split_ifs with hn
    · positivity
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hv_abs : |v| ≤ 3 * π / 4 := abs_le.mpr hv
      have hdist : π * |(n : ℝ)| ≤ |v + 2 * π * (n : ℝ)| := by
        have htri := abs_sub_abs_le_abs_add (2 * π * (n : ℝ)) v
        rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
        nlinarith [pi_pos]
      have hw_ne : v + 2 * π * (n : ℝ) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdist; nlinarith [pi_pos]
      have hsq : π ^ 2 * (n : ℝ) ^ 2 ≤ (v + 2 * π * (n : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hdist 2
        simpa [mul_pow, sq_abs] using h1
      calc WaveFourier.gkerRaw κ (v + 2 * π * n)
          ≤ 2 / (π * κ ^ 2 * (v + 2 * π * n) ^ 2) := WaveFourier.gkerRaw_le_inv_sq hκ hw_ne
        _ ≤ 2 / (π * κ ^ 2 * (π ^ 2 * (n : ℝ) ^ 2)) := by gcongr
        _ = 2 / (π ^ 3 * κ ^ 2) * (1 / (n : ℝ) ^ 2) := by ring
  have htot : WaveFourier.gkerTRaw κ v = (∑' n : ℤ, f0 n) + ∑' n : ℤ, f1 n := by
    unfold WaveFourier.gkerTRaw
    rw [← hf0_sum.tsum_add hf1_sum]
    refine tsum_congr fun n => ?_
    dsimp only [f0, f1]; split_ifs with hn
    · subst hn; simp
    · ring
  have hf0_eq : ∑' n : ℤ, f0 n = WaveFourier.gkerRaw κ v := by rw [tsum_ite_eq]
  linarith

/-- Scaled `MemLp` and `L²` bound on `[-π, π]` for strip functions supported in `R⁻¹ * E`. -/
private lemma strip_scaled_memLp {S : Shear} {R Cφ : ℝ}
    (hlo : 0 < S.P.lo) (hlt : S.P.lo < S.P.hi) (hR : 0 < R) (hhi_div_pi : S.P.hi / R ≤ π)
    (hφ_meas : Measurable S.P.φ) (hφ_even : ∀ y, S.P.φ (-y) = S.P.φ y)
    (hφ_abs_le : ∀ y, |S.P.φ y| ≤ Cφ)
    {f s : ℝ → ℝ} (hs_le : ∀ θ, |s θ| ≤ 1) (hs_meas : Measurable s) (hf_L2 : S.L2 f) :
    MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then s θ * S.P.φ (R * θ) * f (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π)) ∧
    ∫ θ in (-π)..π, (open Classical in if R * θ ∈ S.P.E then s θ * S.P.φ (R * θ) * f (R * |θ|) else 0) ^ 2 ≤
      R⁻¹ * Cφ ^ 2 * S.ip f f := by
  have hlo_div : 0 < S.P.lo / R := by positivity
  have hlt_div : S.P.lo / R < S.P.hi / R := div_lt_div_of_pos_right hlt hR
  let h : ℝ → ℝ := fun θ => open Classical in
    if R * θ ∈ S.P.E then s θ * S.P.φ (R * θ) * f (R * |θ|) else 0
  set Apos : Set ℝ := Icc (S.P.lo / R) (S.P.hi / R)
  set Aneg : Set ℝ := Icc (-(S.P.hi / R)) (-(S.P.lo / R))
  set As : Set ℝ := {θ : ℝ | R * θ ∈ S.P.E}
  have hE_scaled : ∀ θ : ℝ, R * θ ∈ S.P.E ↔ θ ∈ Aneg ∪ Apos := fun θ => by
    rw [WaveCosine.profile_E_eq_union hlo]
    simp only [Aneg, Apos, mem_union, mem_Icc]
    have hn1 : -(S.P.hi / R) = (-S.P.hi) / R := (neg_div _ _).symm
    have hn2 : -(S.P.lo / R) = (-S.P.lo) / R := (neg_div _ _).symm
    rw [hn1, hn2, div_le_iff₀ hR, le_div_iff₀ hR, div_le_iff₀ hR, le_div_iff₀ hR]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hAs_eq : As = Aneg ∪ Apos := by ext θ; exact hE_scaled θ
  have hAs_meas : MeasurableSet As := by rw [hAs_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hqmp_pos : QuasiMeasurePreserving (fun θ : ℝ => R * θ)
      (volume.restrict Apos) (volume.restrict S.P.Eplus) := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    have hpre : (fun θ : ℝ => R * θ) ⁻¹' S.P.Eplus = Apos := by
      ext θ; simp only [mem_preimage, Profile.Eplus, Apos, mem_Icc, div_le_iff₀ hR, le_div_iff₀ hR]
      constructor <;> intro ⟨a1, a2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmap : Measure.map (fun θ : ℝ => R * θ) (volume.restrict Apos) =
        ENNReal.ofReal R⁻¹ • volume.restrict S.P.Eplus := by
      have hEplus_meas : MeasurableSet S.P.Eplus := measurableSet_Icc
      rw [← hpre, ← Measure.restrict_map (measurable_const_mul R) hEplus_meas,
        Real.map_volume_mul_left hR.ne', abs_of_pos (inv_pos.mpr hR), Measure.restrict_smul]
    rw [hmap]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hf_pos_meas : AEStronglyMeasurable (fun θ => f (R * θ)) (volume.restrict Apos) :=
    hf_L2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_pos
  have hf_pos_sq_int : IntegrableOn (fun θ => f (R * θ) ^ 2) Apos := by
    have hii : IntervalIntegrable (fun y => f y ^ 2) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hf_L2.integrable_sq
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlt_div.le).mp (hii.comp_mul_left (c := R))
  have hmp_neg : MeasurePreserving Neg.neg (volume.restrict Aneg) (volume.restrict Apos) := by
    refine ⟨measurable_neg, ?_⟩
    have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Apos)
    have hpre : Neg.neg ⁻¹' Apos = Aneg := by
      ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
    rw [hpre] at h1; exact h1.map_eq
  have hmp_pos : MeasurePreserving Neg.neg (volume.restrict Apos) (volume.restrict Aneg) := by
    refine ⟨measurable_neg, ?_⟩
    have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Aneg)
    have hpre : Neg.neg ⁻¹' Aneg = Apos := by
      ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
    rw [hpre] at h1; exact h1.map_eq
  have hmeas_pos : AEStronglyMeasurable h (volume.restrict Apos) := by
    have h1 : AEStronglyMeasurable (fun θ => s θ * S.P.φ (R * θ) * f (R * θ)) (volume.restrict Apos) :=
      ((hs_meas.mul (hφ_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hf_pos_meas
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
    simp only [h, hθE, ↓reduceIte, abs_of_pos (lt_of_lt_of_le hlo_div hθ.1)]
  have hmeas_neg : AEStronglyMeasurable h (volume.restrict Aneg) := by
    have hf_neg_m := hf_pos_meas.comp_measurePreserving hmp_neg
    have h1 : AEStronglyMeasurable (fun θ => s θ * S.P.φ (R * θ) * f (R * (-θ))) (volume.restrict Aneg) :=
      ((hs_meas.mul (hφ_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hf_neg_m
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
    simp only [h, hθE, ↓reduceIte, abs_of_neg (lt_of_le_of_lt hθ.2 (neg_lt_zero.mpr hlo_div))]
  have hmeas_Icc : AEStronglyMeasurable h (volume.restrict (Icc (-π) π)) := by
    have hmeas_As : AEStronglyMeasurable h (volume.restrict As) := by
      rw [hAs_eq, aestronglyMeasurable_union_iff]; exact ⟨hmeas_neg, hmeas_pos⟩
    have hmeas_c : AEStronglyMeasurable h (volume.restrict Asᶜ) := by
      refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
      filter_upwards [ae_restrict_mem hAs_meas.compl] with θ hθ
      have hnot : R * θ ∉ S.P.E := hθ
      simp [h, hnot]
    exact (aestronglyMeasurable_union_iff.mpr ⟨hmeas_As, hmeas_c⟩).mono_measure
      (Measure.restrict_mono (fun _ _ => Classical.em _) le_rfl)
  have hsq_pos : IntegrableOn (fun θ => h θ ^ 2) Apos := by
    refine (hf_pos_sq_int.const_mul (Cφ ^ 2)).mono' (hmeas_pos.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [h, hθE, ↓reduceIte, abs_of_pos (lt_of_lt_of_le hlo_div hθ.1)]
    have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
      rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
  have hsq_neg : IntegrableOn (fun θ => h θ ^ 2) Aneg := by
    have hdom0 : IntegrableOn (fun θ => Cφ ^ 2 * f (R * (-θ)) ^ 2) Aneg :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr (hf_pos_sq_int.const_mul (Cφ ^ 2))
    refine hdom0.mono' (hmeas_neg.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [h, hθE, ↓reduceIte, abs_of_neg (lt_of_le_of_lt hθ.2 (neg_lt_zero.mpr hlo_div))]
    have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
      rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
  have hsq_As : IntegrableOn (fun θ => h θ ^ 2) As := by rw [hAs_eq]; exact hsq_neg.union hsq_pos
  have hsq_Icc : IntegrableOn (fun θ => h θ ^ 2) (Icc (-π) π) := by
    have hsq_c : IntegrableOn (fun θ => h θ ^ 2) Asᶜ := by
      refine (integrable_zero _ _ _).congr ?_
      filter_upwards [ae_restrict_mem hAs_meas.compl] with θ hθ
      have hnot : R * θ ∉ S.P.E := hθ
      simp [h, hnot]
    exact (hsq_As.union hsq_c).mono_set (fun _ _ => Classical.em _)
  refine ⟨(memLp_two_iff_integrable_sq hmeas_Icc).mpr hsq_Icc, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), setIntegral_congr_set Ioc_ae_eq_Icc]
  have hAs_sub : As ⊆ Icc (-π) π := fun θ hθ => by
    rw [hAs_eq] at hθ
    rcases hθ with hθ | hθ <;> exact ⟨by linarith [hθ.1, hhi_div_pi], by linarith [hθ.2, hhi_div_pi]⟩
  have hset_eq : ∫ θ in Icc (-π) π, h θ ^ 2 = ∫ θ in As, h θ ^ 2 :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hAs_sub
      (ae_of_all _ fun θ hθ => by have hnot : R * θ ∉ S.P.E := hθ.2; simp [h, hnot])
  have hdisj : Disjoint Aneg Apos := Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  rw [hset_eq, hAs_eq, setIntegral_union hdisj measurableSet_Icc hsq_neg hsq_pos]
  have hscale_int : ∫ θ in Apos, f (R * θ) ^ 2 = R⁻¹ * ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt_div.le,
      intervalIntegral.integral_comp_mul_left (fun y => f y ^ 2) hR.ne',
      mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne', smul_eq_mul]
  have hpos_le : ∫ θ in Apos, h θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by
    have h1 : ∫ θ in Apos, h θ ^ 2 ≤ Cφ ^ 2 * ∫ θ in Apos, f (R * θ) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_pos (hf_pos_sq_int.const_mul _) measurableSet_Icc fun θ hθ => ?_
      have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
      simp only [h, hθE, ↓reduceIte, abs_of_pos (lt_of_lt_of_le hlo_div hθ.1)]
      have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    rw [hscale_int] at h1; linarith
  have hneg_le : ∫ θ in Aneg, h θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by
    have hrefl : ∫ θ in Aneg, h θ ^ 2 = ∫ θ in Apos, h (-θ) ^ 2 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt_div.le]
      exact (intervalIntegral.integral_comp_neg (f := fun θ => h θ ^ 2)
        (a := S.P.lo / R) (b := S.P.hi / R)).symm
    have h1 : ∫ θ in Apos, h (-θ) ^ 2 ≤ Cφ ^ 2 * ∫ θ in Apos, f (R * θ) ^ 2 := by
      rw [← integral_const_mul]
      have hneg_sq_int : IntegrableOn (fun θ => h (-θ) ^ 2) Apos :=
        (hmp_pos.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hsq_neg
      refine setIntegral_mono_on hneg_sq_int (hf_pos_sq_int.const_mul _) measurableSet_Icc fun θ hθ => ?_
      have hθE : R * (-θ) ∈ S.P.E := by rw [hE_scaled]; left; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      classical
      dsimp only [h]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hθE hn), abs_neg, abs_of_pos (lt_of_lt_of_le hlo_div hθ.1), mul_neg, hφ_even]
      have hsp : (s (-θ) * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s (-θ) * S.P.φ (R * θ)), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le (-θ)) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    rw [hrefl]; rw [hscale_int] at h1; linarith
  have hip_eq : S.ip f f = 2 * ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by unfold Shear.ip; simp only [sq]
  rw [hip_eq]; linarith

/-- Identification of `R * (gkerTRawConv (κ*R) g - tailConv)` with `S.Gev κ` / `sign * S.God κ` on `[-π/4, π/4]`. -/
private lemma strip_conv_eq_Gev_God_gen {S : Shear} {c C R κ₀ κ Ctail : ℝ}
    (hS : GoodShear S c C) (hR : 0 < R) (hκ₀ : 0 < κ₀) (hκ_ge : κ₀ ≤ κ * R)
    (hhi_div : S.P.hi / R < π / 4)
    {Ktail : ℝ → ℝ} (hKtail_cd : ContDiff ℝ 0 Ktail) (hKtail_bdd0 : ∀ v : ℝ, |Ktail v| ≤ Ctail)
    (hKtail_eq : ∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4),
      Ktail v = ∑' n : ℤ, if n = 0 then 0 else WaveFourier.gkerRaw (κ * R) (v + 2 * π * n))
    {e f : ℝ → ℝ}
    (hg1_L2 : MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then S.P.φ (R * θ) * e (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π)))
    (hg2_L2 : MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then Real.sign θ * S.P.φ (R * θ) * f (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π))) :
    let g1 : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then S.P.φ (R * θ) * e (R * |θ|) else 0
    let g2 : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then Real.sign θ * S.P.φ (R * θ) * f (R * |θ|) else 0
    (∀ θ ∈ Icc (-(π / 4)) (π / 4),
      R * (WaveFourier.gkerTRawConv (κ * R) g1 θ - ∫ u in (-π)..π, g1 u * Ktail (θ - u)) =
        S.Gev κ (fun t => S.P.φ t * e t) (R * |θ|)) ∧
    (∀ θ ∈ Icc (-(π / 4)) (π / 4),
      R * (WaveFourier.gkerTRawConv (κ * R) g2 θ - ∫ u in (-π)..π, g2 u * Ktail (θ - u)) =
        Real.sign θ * S.God κ (fun t => S.P.φ t * f t) (R * |θ|)) := by
  intro g1 g2
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hlo_div : 0 < S.P.lo / R := by positivity
  have hlt_div : S.P.lo / R < S.P.hi / R := div_lt_div_of_pos_right hlt hR
  have hhi_div_pi : S.P.hi / R ≤ π := by linarith [pi_pos]
  set κR : ℝ := κ * R
  have hκ0 : 0 < κR := lt_of_lt_of_le hκ₀ hκ_ge
  have hE_scaled : ∀ θ : ℝ, R * θ ∈ S.P.E ↔
      θ ∈ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) ∪ Icc (S.P.lo / R) (S.P.hi / R) := fun θ => by
    rw [WaveCosine.profile_E_eq_union hlo]
    simp only [mem_union, mem_Icc]
    have hn1 : -(S.P.hi / R) = (-S.P.hi) / R := (neg_div _ _).symm
    have hn2 : -(S.P.lo / R) = (-S.P.lo) / R := (neg_div _ _).symm
    rw [hn1, hn2, div_le_iff₀ hR, le_div_iff₀ hR, div_le_iff₀ hR, le_div_iff₀ hR]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hgkerRaw_scale : ∀ v : ℝ, WaveFourier.gkerRaw κR v = gker κ (R * v) := fun v => by
    unfold WaveFourier.gkerRaw gker
    refine congrArg (fun fn => (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), fn t) (funext fun t => ?_)
    rw [show κR ^ 2 * v ^ 2 = κ ^ 2 * (R * v) ^ 2 by dsimp only [κR]; ring]
  have hg1_even : ∀ θ, g1 (-θ) = g1 θ := fun θ => by
    dsimp only [g1]
    have hE : R * (-θ) ∈ S.P.E ↔ R * θ ∈ S.P.E := by simp [Profile.E, mul_neg, abs_neg]
    rw [hE, mul_neg, hS.strip.φ_even, abs_neg]
  have hg2_odd : ∀ θ, g2 (-θ) = -g2 θ := fun θ => by
    dsimp only [g2]
    have hE : R * (-θ) ∈ S.P.E ↔ R * θ ∈ S.P.E := by simp [Profile.E, mul_neg, abs_neg]
    rw [hE, mul_neg, hS.strip.φ_even, abs_neg, Real.sign_neg]
    split_ifs <;> ring
  have hg1_supp : ∀ θ ∈ Icc (-π) π,
      θ ∉ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) → θ ∉ Icc (S.P.lo / R) (S.P.hi / R) → g1 θ = 0 := by
    intro θ _ h1 h2
    have hnot : R * θ ∉ S.P.E := by rw [hE_scaled]; exact not_or.mpr ⟨h1, h2⟩
    simp [g1, hnot]
  have hg2_supp : ∀ θ ∈ Icc (-π) π,
      θ ∉ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) → θ ∉ Icc (S.P.lo / R) (S.P.hi / R) → g2 θ = 0 := by
    intro θ _ h1 h2
    have hnot : R * θ ∉ S.P.E := by rw [hE_scaled]; exact not_or.mpr ⟨h1, h2⟩
    simp [g2, hnot]
  have hgker_split : ∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4),
      WaveFourier.gkerRaw κR v = WaveFourier.gkerTRaw κR v - Ktail v := fun v hv => by
    rw [hKtail_eq v hv]; exact gkerRaw_eq_gkerTRaw_sub_tail hκ0 hv
  have hK_memLp : ∀ θ : ℝ, MemLp (fun θ' => WaveFourier.gkerTRaw κR (θ - θ')) 2
      (volume.restrict (Icc (-π) π)) := fun θ => by
    have hC := WaveFourier.gkerTRaw_sub_memLp hκ0 θ
    exact hC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hC.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hKc_memLp : ∀ θ : ℝ, MemLp (fun θ' => Ktail (θ - θ')) 2 (volume.restrict (Icc (-π) π)) := fun θ =>
    MemLp.of_bound (hKtail_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      Ctail (Eventually.of_forall fun θ' => by rw [Real.norm_eq_abs]; exact hKtail_bdd0 (θ - θ'))
  have hraw_memLp : ∀ z : ℝ, MemLp (fun θ' => WaveFourier.gkerRaw κR (z - θ')) 2
      (volume.restrict (Icc (-π) π)) := fun z => by
    set M : ℝ := max π |z|
    have hz_mem : z ∈ Icc (-M) M :=
      ⟨by linarith [le_max_right π |z|, neg_abs_le z], by linarith [le_max_right π |z|, le_abs_self z]⟩
    exact (WaveKernel.gker_sub_memLp hκ₀ hκ_ge (by linarith [pi_pos, le_max_left π |z|]) hz_mem).1.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc (by linarith [le_max_left π |z|]) (le_max_left π |z|)) le_rfl)
  constructor
  · intro θ hθ
    have hsub_int : WaveFourier.gkerTRawConv κR g1 θ - ∫ u in (-π)..π, g1 u * Ktail (θ - u) =
        ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κR (θ - θ') - Ktail (θ - θ')) * g1 θ' := by
      unfold WaveFourier.gkerTRawConv
      have hi1 : IntervalIntegrable (fun θ' => WaveFourier.gkerTRaw κR (θ - θ') * g1 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hK_memLp θ).integrable_mul hg1_L2)
      have hi2 : IntervalIntegrable (fun θ' => Ktail (θ - θ') * g1 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hKc_memLp θ).integrable_mul hg1_L2)
      have ht1_comm : ∫ θ' in (-π)..π, g1 θ' * Ktail (θ - θ') = ∫ θ' in (-π)..π, Ktail (θ - θ') * g1 θ' :=
        intervalIntegral.integral_congr fun _ _ => mul_comm _ _
      rw [ht1_comm, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hcongr_raw : ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κR (θ - θ') - Ktail (θ - θ')) * g1 θ' =
        ∫ θ' in (-π)..π, WaveFourier.gkerRaw κR (θ - θ') * g1 θ' := by
      refine intervalIntegral.integral_congr fun θ' _ => ?_
      by_cases hmem : R * θ' ∈ S.P.E
      · have hθ' : θ' ∈ Icc (-(π / 4)) (π / 4) := by
          rw [hE_scaled] at hmem
          rcases hmem with h | h <;> exact ⟨by linarith [h.1, hhi_div], by linarith [h.2, hhi_div]⟩
        rw [hgker_split (θ - θ') ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩]
      · simp [g1, hmem]
    have hraw_int : ∀ z : ℝ, IntervalIntegrable (fun θ' => WaveFourier.gkerRaw κR (z - θ') * g1 θ') volume (-π) π :=
      fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hraw_memLp z).integrable_mul hg1_L2)
    rw [hsub_int, hcongr_raw,
      WaveZ1.integral_even_kernel_even_fun hlo_div hlt_div.le hhi_div_pi (WaveFourier.gkerRaw_even κR)
        hg1_even hg1_supp hraw_int θ]
    unfold Shear.Gev
    rw [hS.hg]
    have hscale : R * ∫ θ' in (S.P.lo / R)..(S.P.hi / R),
          (WaveFourier.gkerRaw κR (|θ| - θ') + WaveFourier.gkerRaw κR (|θ| + θ')) * g1 θ' =
        ∫ y' in S.P.lo..S.P.hi,
          (WaveFourier.gkerRaw κR (|θ| - y' / R) + WaveFourier.gkerRaw κR (|θ| + y' / R)) * g1 (y' / R) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y' => (WaveFourier.gkerRaw κR (|θ| - y' / R) + WaveFourier.gkerRaw κR (|θ| + y' / R)) * g1 (y' / R))
        hR.ne' (a := S.P.lo / R) (b := S.P.hi / R)
      simp only [mul_div_cancel₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne', smul_eq_mul] at hcomp
      have hmul := congrArg (R * ·) hcomp
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
    rw [hscale]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    rw [hgkerRaw_scale (|θ| - y' / R), hgkerRaw_scale (|θ| + y' / R),
      show R * (|θ| - y' / R) = R * |θ| - y' by field_simp,
      show R * (|θ| + y' / R) = R * |θ| + y' by field_simp]
    simp only [g1, mul_div_cancel₀ _ hR.ne', hy'E, ↓reduceIte, abs_div, abs_of_pos hR, abs_of_pos hy'pos]
  · intro θ hθ
    have hsub_int : WaveFourier.gkerTRawConv κR g2 θ - ∫ u in (-π)..π, g2 u * Ktail (θ - u) =
        ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κR (θ - θ') - Ktail (θ - θ')) * g2 θ' := by
      unfold WaveFourier.gkerTRawConv
      have hi1 : IntervalIntegrable (fun θ' => WaveFourier.gkerTRaw κR (θ - θ') * g2 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hK_memLp θ).integrable_mul hg2_L2)
      have hi2 : IntervalIntegrable (fun θ' => Ktail (θ - θ') * g2 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hKc_memLp θ).integrable_mul hg2_L2)
      have ht2_comm : ∫ θ' in (-π)..π, g2 θ' * Ktail (θ - θ') = ∫ θ' in (-π)..π, Ktail (θ - θ') * g2 θ' :=
        intervalIntegral.integral_congr fun _ _ => mul_comm _ _
      rw [ht2_comm, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hcongr_raw : ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κR (θ - θ') - Ktail (θ - θ')) * g2 θ' =
        ∫ θ' in (-π)..π, WaveFourier.gkerRaw κR (θ - θ') * g2 θ' := by
      refine intervalIntegral.integral_congr fun θ' _ => ?_
      by_cases hmem : R * θ' ∈ S.P.E
      · have hθ' : θ' ∈ Icc (-(π / 4)) (π / 4) := by
          rw [hE_scaled] at hmem
          rcases hmem with h | h <;> exact ⟨by linarith [h.1, hhi_div], by linarith [h.2, hhi_div]⟩
        rw [hgker_split (θ - θ') ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩]
      · simp [g2, hmem]
    have hraw_int : ∀ z : ℝ, IntervalIntegrable (fun θ' => WaveFourier.gkerRaw κR (z - θ') * g2 θ') volume (-π) π :=
      fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr ((hraw_memLp z).integrable_mul hg2_L2)
    rw [hsub_int, hcongr_raw,
      WaveZ1.integral_even_kernel_odd_fun hlo_div hlt_div.le hhi_div_pi (WaveFourier.gkerRaw_even κR)
        hg2_odd hg2_supp hraw_int θ]
    unfold Shear.God
    rw [hS.hg, mul_left_comm]
    congr 1
    have hscale : R * ∫ θ' in (S.P.lo / R)..(S.P.hi / R),
          (WaveFourier.gkerRaw κR (|θ| - θ') - WaveFourier.gkerRaw κR (|θ| + θ')) * g2 θ' =
        ∫ y' in S.P.lo..S.P.hi,
          (WaveFourier.gkerRaw κR (|θ| - y' / R) - WaveFourier.gkerRaw κR (|θ| + y' / R)) * g2 (y' / R) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y' => (WaveFourier.gkerRaw κR (|θ| - y' / R) - WaveFourier.gkerRaw κR (|θ| + y' / R)) * g2 (y' / R))
        hR.ne' (a := S.P.lo / R) (b := S.P.hi / R)
      simp only [mul_div_cancel₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne', smul_eq_mul] at hcomp
      have hmul := congrArg (R * ·) hcomp
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
    rw [hscale]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    rw [hgkerRaw_scale (|θ| - y' / R), hgkerRaw_scale (|θ| + y' / R),
      show R * (|θ| - y' / R) = R * |θ| - y' by field_simp,
      show R * (|θ| + y' / R) = R * |θ| + y' by field_simp]
    simp only [g2, mul_div_cancel₀ _ hR.ne', hy'E, ↓reduceIte, abs_div, abs_of_pos hR, abs_of_pos hy'pos,
      Real.sign_of_pos (div_pos hy'pos hR), one_mul]

/-- Oddness of `stripU P` for any strip profile `P`. -/
private lemma stripU_odd_loc {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    stripU P (-y) = -stripU P y := by
  unfold stripU
  have hneg := integral_neg_eq_self (fun z : ℝ => log |-y - z| * P.p z) volume
  have hfn : (fun z : ℝ => log |-y - -z| * P.p (-z)) = fun z => -(log |y - z| * P.p z) := funext fun z => by
    rw [show -y - -z = -(y - z) by ring, abs_neg, WaveSaddle.strip_p_odd hP z]; ring
  rw [hfn, integral_neg] at hneg
  rw [← hneg]; ring

set_option maxHeartbeats 600000 in
/-- Standalone `C^m` bootstrap for strip `(modeA, modeB)`: separated from `solve_mode_strip` so
both theorems elaborate fast with low heartbeats. -/
private lemma strip_modeAB_bootstrap {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (L₀ Cφ C_L2 : ℝ) (hL₀1 : 1 ≤ L₀) (hj_le_L₀ : (j : ℝ) ≤ L₀)
    (hCφ : 0 < Cφ) (hC_L2_nn : 0 ≤ C_L2)
    (hφ_abs_all : ∀ y : ℝ, |S.P.φ y| ≤ Cφ)
    (m : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (L lamf κ γ : ℝ), L₀ ≤ L → S.lamC / 2 ≤ lamf → lamf < S.lamC →
        κ = (k : ℝ) * lamf → γ = (j : ℝ) * (L ^ 12)⁻¹ / (k : ℝ) →
        ∀ (e f g₁ g₂ : ℝ → ℝ) (Mg : ℝ), 0 ≤ Mg →
          S.L2 e → S.L2 f →
          (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
          ContDiffOn ℝ (m + 3) g₁ S.P.E → ContDiffOn ℝ (m + 3) g₂ S.P.E →
          (∀ i ≤ m + 3, ∀ y ∈ S.P.E,
            |iteratedDerivWithin i g₁ S.P.E y| ≤ Mg ∧ |iteratedDerivWithin i g₂ S.P.E y| ≤ Mg) →
          (∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeA S κ γ e f g₁ g₂ y = e y) →
          (∀ᵐ y ∂(volume.restrict S.P.Eplus), S.P.φ y * modeB S κ γ e f g₁ g₂ y = f y) →
          let fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
          S.ip e e ≤ 2 * (C_L2 * fac * Mg) ^ 2 →
          S.ip f f ≤ 2 * (C_L2 * fac * Mg) ^ 2 →
          ContDiffOn ℝ m (modeA S κ γ e f g₁ g₂) S.P.E ∧
          ContDiffOn ℝ m (modeB S κ γ e f g₁ g₂) S.P.E ∧
          (∀ i ≤ m, ∀ y ∈ S.P.E,
            |iteratedDerivWithin i (modeA S κ γ e f g₁ g₂) S.P.E y| ≤ Cm * fac * Mg ∧
            |iteratedDerivWithin i (modeB S κ γ e f g₁ g₂) S.P.E y| ≤ Cm * fac * Mg) ∧
          CmLe S.P m (modeFun k (modeA S κ γ e f g₁ g₂) (modeB S κ γ e f g₁ g₂)) (Cm * fac * Mg) := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hlamC : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hκ_min_pos : 0 < S.lamC / 2 := by positivity
  have hφ_cont : Continuous S.P.φ := hP.φ_smooth.continuous
  have hU_odd : ∀ y : ℝ, S.U (-y) = -S.U y := fun y => by rw [hS.hU]; exact stripU_odd_loc hP y
  have hp_cd_inf : ContDiff ℝ ∞ S.P.p := by
    have heq : S.P.p = fun y => -deriv S.P.b y := funext fun y => by rw [hP.b_deriv y, neg_neg]
    rw [heq]; exact (contDiff_succ_iff_deriv.mp hP.b_smooth).2.2.neg
  have hp_zero_Ioo : ∀ y : ℝ, y ∉ Ioo (-S.P.hi) (-S.P.lo) ∪ Ioo S.P.lo S.P.hi → S.P.p y = 0 := fun y hy => by
    have hnotIoo : |y| ∉ Ioo S.P.lo S.P.hi := fun h => by
      rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at h; exact hy (Or.inr h)
      · rw [abs_of_neg h0] at h; exact hy (Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩)
    have hφ0 : S.P.φ y = 0 := by
      have h1 := hP.φ_zero |y| (abs_nonneg y) hnotIoo
      rcases le_or_gt 0 y with h0 | h0
      · rwa [abs_of_nonneg h0] at h1
      · rwa [abs_of_neg h0, hP.φ_even] at h1
    simp [Profile.p, hφ0]
  set R : ℝ := 8 * S.P.hi / π
  have hR : 0 < R := by have : 0 < S.P.hi := lt_trans hlo hlt; positivity
  have hhi_div : S.P.hi / R < π / 4 := by
    have hhi_pos : 0 < S.P.hi := lt_trans hlo hlt
    have h1 : S.P.hi / R = π / 8 := by dsimp only [R]; field_simp [hhi_pos.ne', pi_pos.ne']
    rw [h1]; linarith [pi_pos]
  have hhi_div_pi : S.P.hi / R ≤ π := by linarith [pi_pos]
  set κ₀_R : ℝ := (S.lamC / 2) * R
  have hκ₀_R : 0 < κ₀_R := mul_pos hκ_min_pos hR
  obtain ⟨U_ext, Mp, MU, hMp, hMU1, hp_cd3, hp_bdd3, hU_cd3, hU_bdd3, hU_eq_ext⟩ :=
    WaveZ1.stripP_and_U_smooth hP (m + 3)
  obtain ⟨Ctail, KtailFn, hCtail_nn, hKtail_ex⟩ := WaveFourier.KtailCut_smooth hκ₀_R (m + 3)
  set Mden_a : ℝ := 2 ^ (m + 3) * MU * MU + 1
  set Ma0 : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mp * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a
  set Rpow : ℝ := max 1 (R ^ (m + 3))
  set Rinvpow : ℝ := max 1 ((R⁻¹) ^ m)
  set Ma : ℝ := R * (Rpow * Ma0)
  set C_B0 : ℝ := √(R⁻¹ * Cφ ^ 2 * 2) * C_L2
  set C_Mt : ℝ := √(2 * π) * C_B0 * Ctail
  set Mpg_fac : ℝ := 2 ^ (m + 3) * Mp
  set Ms0_fac : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mpg_fac * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a
  set C_Ms : ℝ := 2 * Ms0_fac / (S.lamC / 2)
  set C_Mr : ℝ := Rpow * C_Ms + 2 * (2 ^ (m + 3) * Ma * C_Mt)
  set C_boot : ℝ := WaveFourier.Cemb * (max (1 / κ₀_R) 1 * max (WaveFourier.CbootStep κ₀_R Ma m) 0)
  set C_Mu : ℝ := R * Rinvpow * (C_boot * (C_B0 / √(2 * π) + C_Mr) + C_Mt)
  set Mden_m : ℝ := 2 ^ m * MU * MU + 1
  set C_MAB : ℝ := 2 ^ m * ((2 ^ m * MU + 1) * (C_Mu + 1 / (S.lamC / 2))) * WaveZ1.Cinv m (c ^ 2) Mden_m
  set Cm : ℝ := max 1 (max C_MAB (2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB))))
  have hMden_a1 : 1 ≤ Mden_a := by
    have : 0 ≤ 2 ^ (m + 3) * MU * MU := by positivity
    dsimp only [Mden_a]; linarith
  have hCinv_a_nn : 0 ≤ WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a :=
    WaveZ1.Cinv_nonneg (m + 3) (sq_pos_of_pos hS.c_pos) (by linarith)
  have hMa0_nn : 0 ≤ Ma0 := by dsimp only [Ma0]; positivity
  have hRpow_nn : 0 ≤ Rpow := le_trans zero_le_one (le_max_left _ _)
  have hRinvpow_nn : 0 ≤ Rinvpow := le_trans zero_le_one (le_max_left _ _)
  have hMa_nn : 0 ≤ Ma := by dsimp only [Ma]; positivity
  have hC_B0_nn : 0 ≤ C_B0 := mul_nonneg (Real.sqrt_nonneg _) hC_L2_nn
  have hC_Mt_nn : 0 ≤ C_Mt := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_B0_nn) hCtail_nn
  have hMs0_nn : 0 ≤ Ms0_fac := by dsimp only [Ms0_fac, Mpg_fac]; positivity
  have hC_Ms_nn : 0 ≤ C_Ms := by dsimp only [C_Ms]; positivity
  have hC_Mr_nn : 0 ≤ C_Mr := by dsimp only [C_Mr]; positivity
  have hC_boot_nn : 0 ≤ C_boot := by
    dsimp only [C_boot]
    have h1 := WaveFourier.Cemb_pos.le
    have h2 : 0 ≤ max (WaveFourier.CbootStep κ₀_R Ma m) 0 := le_max_right _ _
    positivity
  have hC_Mu_nn : 0 ≤ C_Mu := by dsimp only [C_Mu]; positivity
  have hMden_m1 : 1 ≤ Mden_m := by
    have : 0 ≤ 2 ^ m * MU * MU := by positivity
    dsimp only [Mden_m]; linarith
  have hCinv_m_nn : 0 ≤ WaveZ1.Cinv m (c ^ 2) Mden_m :=
    WaveZ1.Cinv_nonneg m (sq_pos_of_pos hS.c_pos) (by linarith)
  have hC_MAB_nn : 0 ≤ C_MAB := by dsimp only [C_MAB]; positivity
  refine ⟨Cm, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro L lamf κ γ hL hlam_lo hlam_hi hκ_eq hγ_eq e f g₁ g₂ Mg hMg he hf hg1_odd hg2_even
    hg1_cd hg2_cd hg_bdd hφA hφB fac he_ip hf_ip
  have hL1 : 1 ≤ L := le_trans hL₀1 hL
  have hL_ge_j : (j : ℝ) ≤ L := le_trans hj_le_L₀ hL
  have hfac1 : 1 ≤ fac := by
    dsimp only [fac]; split_ifs
    · exact one_le_pow₀ (one_le_pow₀ hL1)
    · exact le_rfl
  have hfac_nn : 0 ≤ fac := le_trans zero_le_one hfac1
  have hμ_pos : 0 < (L ^ 12)⁻¹ := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hγ_pos : 0 < γ := by
    rw [hγ_eq]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    positivity
  have hγ_le1 : γ ≤ 1 := by
    rw [hγ_eq]
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hj_le_L12 : (j : ℝ) ≤ L ^ 12 := hL_ge_j.trans hpow
    have h1 : (j : ℝ) * (L ^ 12)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hj_le_L12
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1).trans (by rwa [div_one])
  have hκ_ge : S.lamC / 2 ≤ κ := by
    rw [hκ_eq]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ_min_pos hκ_ge
  have hκR_ge : κ₀_R ≤ κ * R := mul_le_mul_of_nonneg_right hκ_ge hR.le
  set A : ℝ → ℝ := modeA S κ γ e f g₁ g₂
  set B : ℝ → ℝ := modeB S κ γ e f g₁ g₂
  set Ktail : ℝ → ℝ := KtailFn (κ * R)
  obtain ⟨hKtail_cd, hKtail_bdd, hKtail_eq⟩ := hKtail_ex hκR_ge
  let g1_b : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then S.P.φ (R * θ) * e (R * |θ|) else 0
  let g2_b : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then Real.sign θ * S.P.φ (R * θ) * f (R * |θ|) else 0
  -- L² bounds for `g1_b, g2_b`
  set B0 : ℝ := C_B0 * fac * Mg
  have hB0_nn : 0 ≤ B0 := by positivity
  have hg1_sc := strip_scaled_memLp hlo hlt hR hhi_div_pi hφ_cont.measurable hP.φ_even hφ_abs_all
    (s := fun _ => (1 : ℝ)) (fun _ => by simp) measurable_const he
  have hsign_meas : Measurable Real.sign := by
    unfold Real.sign
    exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  have hg2_sc := strip_scaled_memLp hlo hlt hR hhi_div_pi hφ_cont.measurable hP.φ_even hφ_abs_all
    (s := Real.sign) (fun θ => by
      rcases lt_trichotomy θ 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h])
    hsign_meas hf
  have hg1_L2 : MemLp g1_b 2 (volume.restrict (Icc (-π) π)) := by
    simpa only [g1_b, one_mul] using hg1_sc.1
  have hg2_L2 : MemLp g2_b 2 (volume.restrict (Icc (-π) π)) := hg2_sc.1
  have hg1_n : ∫ θ in (-π)..π, g1_b θ ^ 2 ≤ B0 ^ 2 := by
    have h1 : ∫ θ in (-π)..π, g1_b θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * S.ip e e := by
      simpa only [g1_b, one_mul] using hg1_sc.2
    refine h1.trans ((mul_le_mul_of_nonneg_left he_ip (by positivity)).trans ?_)
    have heq : R⁻¹ * Cφ ^ 2 * (2 * (C_L2 * fac * Mg) ^ 2) = B0 ^ 2 := by
      simp only [B0, C_B0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ R⁻¹ * Cφ ^ 2 * 2)]; ring
    exact heq.le
  have hg2_n : ∫ θ in (-π)..π, g2_b θ ^ 2 ≤ B0 ^ 2 := by
    refine hg2_sc.2.trans ((mul_le_mul_of_nonneg_left hf_ip (by positivity)).trans ?_)
    have heq : R⁻¹ * Cφ ^ 2 * (2 * (C_L2 * fac * Mg) ^ 2) = B0 ^ 2 := by
      simp only [B0, C_B0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ R⁻¹ * Cφ ^ 2 * 2)]; ring
    exact heq.le
  -- Tail convolutions `t1, t2`
  let t1 : ℝ → ℝ := fun θ => ∫ u in (-π)..π, g1_b u * Ktail (θ - u)
  let t2 : ℝ → ℝ := fun θ => ∫ u in (-π)..π, g2_b u * Ktail (θ - u)
  set Mt : ℝ := C_Mt * fac * Mg
  have hMt_nn : 0 ≤ Mt := by positivity
  have hL1_le : ∀ {g : ℝ → ℝ}, MemLp g 2 (volume.restrict (Icc (-π) π)) →
      ∫ θ' in (-π)..π, g θ' ^ 2 ≤ B0 ^ 2 → ∫ θ' in (-π)..π, |g θ'| ≤ √(2 * π) * B0 := by
    intro g hg_L2 hg_n
    have hcs := WaveKernel.abs_intervalIntegral_mul_le (by linarith [pi_pos]) (memLp_const (1 : ℝ)) hg_L2.norm
    simp only [Real.norm_eq_abs] at hcs
    have h1 : ∫ θ' in (-π)..π, (1 : ℝ) * |g θ'| = ∫ θ' in (-π)..π, |g θ'| :=
      intervalIntegral.integral_congr fun _ _ => one_mul _
    have h2 : ∫ θ' in (-π)..π, (1 : ℝ) ^ 2 = 2 * π := by simp [show π - (-π) = 2 * π by ring]
    have h3 : ∫ θ' in (-π)..π, |g θ'| ^ 2 = ∫ θ' in (-π)..π, g θ' ^ 2 :=
      intervalIntegral.integral_congr fun _ _ => sq_abs _
    have hnn : 0 ≤ ∫ θ' in (-π)..π, |g θ'| :=
      intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => abs_nonneg _
    rw [h1, abs_of_nonneg hnn, h2, h3] at hcs
    calc ∫ θ' in (-π)..π, |g θ'| ≤ √(2 * π) * √(∫ θ' in (-π)..π, g θ' ^ 2) := hcs
      _ ≤ √(2 * π) * √(B0 ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg_n) (Real.sqrt_nonneg _)
      _ = √(2 * π) * B0 := by rw [Real.sqrt_sq hB0_nn]
  obtain ⟨ht1_cd, _, ht1_bdd0⟩ := WaveFourier.contDiff_conv_integrable pi_pos
    (hg1_L2.integrable one_le_two) hKtail_cd hCtail_nn hKtail_bdd
  obtain ⟨ht2_cd, _, ht2_bdd0⟩ := WaveFourier.contDiff_conv_integrable pi_pos
    (hg2_L2.integrable one_le_two) hKtail_cd hCtail_nn hKtail_bdd
  have ht1_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i t1 θ| ≤ Mt := fun i hi θ =>
    (ht1_bdd0 i hi θ).trans ((mul_le_mul_of_nonneg_right (hL1_le hg1_L2 hg1_n) hCtail_nn).trans
      (by dsimp only [Mt, C_Mt, B0]; ring_nf; exact le_rfl))
  have ht2_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i t2 θ| ≤ Mt := fun i hi θ =>
    (ht2_bdd0 i hi θ).trans ((mul_le_mul_of_nonneg_right (hL1_le hg2_L2 hg2_n) hCtail_nn).trans
      (by dsimp only [Mt, C_Mt, B0]; ring_nf; exact le_rfl))
  obtain ⟨hA_eq_conv, hB_eq_conv⟩ := strip_conv_eq_Gev_God_gen hS hR hκ₀_R hκR_ge hhi_div
    (hKtail_cd.of_le (by simp)) (fun v => by simpa using hKtail_bdd 0 (Nat.zero_le _) v)
    hKtail_eq hg1_L2 hg2_L2
  -- Lower bound `c ≤ |U_ext y|` on `S.P.E` and vanishing outside `E`
  have hU_low_E : ∀ y ∈ S.P.E, c ≤ |U_ext y| := fun y hy => by
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := WaveCosine.profile_E_eq_union hlo
    rw [hE_eq] at hy
    have hy_in : y ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
      rcases hy with hy | hy <;> exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hU_eq_ext y hy_in, ← hS.hU]
    rcases hy with hy | hy
    · have h1 := hS.U_lower (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hU_odd y] at h1; linarith [neg_le_abs (S.U y)]
    · exact (hS.U_lower y hy).trans (le_abs_self _)
  have hsupp_U : ∀ y : ℝ, |U_ext y| < c → S.P.p y = 0 := fun y hy => by
    have hnotE : y ∉ S.P.E := fun hmem => not_le.mpr hy (hU_low_E y hmem)
    exact hp_zero_Ioo y fun hm => hnotE (by
      rw [WaveCosine.profile_E_eq_union hlo]
      rcases hm with h | h
      · exact Or.inl ⟨h.1.le, h.2.le⟩
      · exact Or.inr ⟨h.1.le, h.2.le⟩)
  -- Smooth multipliers `a1, a2` (scaled by `R`)
  obtain ⟨ha10_cd, ha20_cd, ha10_bdd, ha20_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hS.c_pos hMU1 hMp hγ_pos hγ_le1
      hU_cd3 hU_bdd3 hp_cd3 hp_bdd3 hsupp_U
  obtain ⟨ha1s_cd, ha1s_bdd⟩ := iteratedDeriv_comp_const_mul_le ha10_cd hR hMa0_nn ha10_bdd
  obtain ⟨ha2s_cd, ha2s_bdd⟩ := iteratedDeriv_comp_const_mul_le ha20_cd hR hMa0_nn ha20_bdd
  let a1_raw : ℝ → ℝ := fun θ => R * (S.P.p (R * θ) * U_ext (R * θ) / (U_ext (R * θ) ^ 2 + γ ^ 2))
  let a2_raw : ℝ → ℝ := fun θ => R * (γ * S.P.p (R * θ) / (U_ext (R * θ) ^ 2 + γ ^ 2))
  have ha1_raw_cd : ContDiff ℝ (m + 3) a1_raw := contDiff_const.mul ha1s_cd
  have ha2_raw_cd : ContDiff ℝ (m + 3) a2_raw := contDiff_const.mul ha2s_cd
  have ha1_raw_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i a1_raw θ| ≤ Ma := fun i hi θ => by
    dsimp only [a1_raw]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (ha1s_bdd i hi θ) hR.le
  have ha2_raw_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i a2_raw θ| ≤ Ma := fun i hi θ => by
    dsimp only [a2_raw]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (ha2s_bdd i hi θ) hR.le
  -- Smooth zero-extended RHS `pg1 = p * g₁`, `pg2 = p * g₂` and `s1_0, s2_0`
  let pg1 : ℝ → ℝ := fun y => open Classical in if y ∈ S.P.E then S.P.p y * g₁ y else 0
  let pg2 : ℝ → ℝ := fun y => open Classical in if y ∈ S.P.E then S.P.p y * g₂ y else 0
  have hpg1_all := contDiff_p_mul_of_contDiffOn_E hlo hlt hMp hMg hp_cd_inf hp_zero_Ioo hp_bdd3
    hg1_cd (fun i hi y hy => (hg_bdd i hi y hy).1)
  have hpg2_all := contDiff_p_mul_of_contDiffOn_E hlo hlt hMp hMg hp_cd_inf hp_zero_Ioo hp_bdd3
    hg2_cd (fun i hi y hy => (hg_bdd i hi y hy).2)
  have hpg1_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i pg1 y| ≤ Mpg_fac * Mg := fun i hi y =>
    (hpg1_all.2.1 i hi y).trans (by
      dsimp only [Mpg_fac]
      have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) hi
      gcongr)
  have hpg2_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i pg2 y| ≤ Mpg_fac * Mg := fun i hi y =>
    (hpg2_all.2.1 i hi y).trans (by
      dsimp only [Mpg_fac]
      have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) hi
      gcongr)
  have hpg1_supp : ∀ y, |U_ext y| < c → pg1 y = 0 := fun y hy => by
    dsimp only [pg1]; split_ifs with hE
    · rw [hsupp_U y hy, zero_mul]
    · rfl
  have hpg2_supp : ∀ y, |U_ext y| < c → pg2 y = 0 := fun y hy => by
    dsimp only [pg2]; split_ifs with hE
    · rw [hsupp_U y hy, zero_mul]
    · rfl
  obtain ⟨hq1U_cd, hq1γ_cd, hq1U_bdd, hq1γ_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hS.c_pos hMU1 (by positivity : 0 ≤ Mpg_fac * Mg) hγ_pos hγ_le1
      hU_cd3 hU_bdd3 hpg1_all.1 hpg1_bdd hpg1_supp
  obtain ⟨hq2U_cd, hq2γ_cd, hq2U_bdd, hq2γ_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hS.c_pos hMU1 (by positivity : 0 ≤ Mpg_fac * Mg) hγ_pos hγ_le1
      hU_cd3 hU_bdd3 hpg2_all.1 hpg2_bdd hpg2_supp
  let s1_0 : ℝ → ℝ := fun y =>
    κ⁻¹ * (pg2 y * U_ext y / (U_ext y ^ 2 + γ ^ 2) + γ * pg1 y / (U_ext y ^ 2 + γ ^ 2))
  let s2_0 : ℝ → ℝ := fun y =>
    κ⁻¹ * (γ * pg2 y / (U_ext y ^ 2 + γ ^ 2) - pg1 y * U_ext y / (U_ext y ^ 2 + γ ^ 2))
  have hs1_0_cd : ContDiff ℝ (m + 3) s1_0 := contDiff_const.mul (hq2U_cd.add hq1γ_cd)
  have hs2_0_cd : ContDiff ℝ (m + 3) s2_0 := contDiff_const.mul (hq2γ_cd.sub hq1U_cd)
  have hs1_0_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i s1_0 y| ≤ C_Ms * Mg := fun i hi y => by
    dsimp only [s1_0]
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
    have hadd := iteratedDeriv_add ((hq2U_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      ((hq1γ_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
    change κ⁻¹ * |iteratedDeriv i ((fun t => pg2 t * U_ext t / (U_ext t ^ 2 + γ ^ 2)) +
      fun t => γ * pg1 t / (U_ext t ^ 2 + γ ^ 2)) y| ≤ C_Ms * Mg
    rw [hadd]
    have hsum : |iteratedDeriv i (fun t => pg2 t * U_ext t / (U_ext t ^ 2 + γ ^ 2)) y +
        iteratedDeriv i (fun t => γ * pg1 t / (U_ext t ^ 2 + γ ^ 2)) y| ≤ 2 * (Ms0_fac * Mg) := by
      have h1 := hq2U_bdd i hi y; have h2 := hq1γ_bdd i hi y
      have hMs_eq : 2 ^ (m + 3) * (2 ^ (m + 3) * (Mpg_fac * Mg) * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a =
          Ms0_fac * Mg := by dsimp only [Ms0_fac]; ring
      rw [hMs_eq] at h1 h2
      exact (abs_add_le _ _).trans (by linarith)
    calc κ⁻¹ * _ ≤ (S.lamC / 2)⁻¹ * (2 * (Ms0_fac * Mg)) :=
          mul_le_mul (inv_anti₀ hκ_min_pos hκ_ge) hsum (abs_nonneg _) (by positivity)
      _ = C_Ms * Mg := by dsimp only [C_Ms]; ring
  have hs2_0_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i s2_0 y| ≤ C_Ms * Mg := fun i hi y => by
    dsimp only [s2_0]
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
    have hsub := iteratedDeriv_sub ((hq2γ_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      ((hq1U_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
    change κ⁻¹ * |iteratedDeriv i ((fun t => γ * pg2 t / (U_ext t ^ 2 + γ ^ 2)) -
      fun t => pg1 t * U_ext t / (U_ext t ^ 2 + γ ^ 2)) y| ≤ C_Ms * Mg
    rw [hsub]
    have hsum : |iteratedDeriv i (fun t => γ * pg2 t / (U_ext t ^ 2 + γ ^ 2)) y -
        iteratedDeriv i (fun t => pg1 t * U_ext t / (U_ext t ^ 2 + γ ^ 2)) y| ≤ 2 * (Ms0_fac * Mg) := by
      have h1 := hq2γ_bdd i hi y; have h2 := hq1U_bdd i hi y
      have hMs_eq : 2 ^ (m + 3) * (2 ^ (m + 3) * (Mpg_fac * Mg) * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a =
          Ms0_fac * Mg := by dsimp only [Ms0_fac]; ring
      rw [hMs_eq] at h1 h2
      exact (abs_sub _ _).trans (by linarith)
    calc κ⁻¹ * _ ≤ (S.lamC / 2)⁻¹ * (2 * (Ms0_fac * Mg)) :=
          mul_le_mul (inv_anti₀ hκ_min_pos hκ_ge) hsum (abs_nonneg _) (by positivity)
      _ = C_Ms * Mg := by dsimp only [C_Ms]; ring
  obtain ⟨hs1s_cd, hs1s_bdd⟩ := iteratedDeriv_comp_const_mul_le hs1_0_cd hR (by positivity) hs1_0_bdd
  obtain ⟨hs2s_cd, hs2s_bdd⟩ := iteratedDeriv_comp_const_mul_le hs2_0_cd hR (by positivity) hs2_0_bdd
  -- Support vanishing for `3π/4 ≤ |θ|`
  have hp_zero_far : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → S.P.p (R * θ) = 0 := fun θ hθ => by
    have hgt : S.P.hi < |R * θ| := by
      rw [abs_mul, abs_of_pos hR]
      have h1 : S.P.hi < R * (π / 4) := by rw [← div_lt_iff₀' hR]; exact hhi_div
      have h2 : R * (π / 4) < R * (3 * π / 4) := mul_lt_mul_of_pos_left (by linarith [pi_pos]) hR
      exact lt_of_lt_of_le (h1.trans h2) (mul_le_mul_of_nonneg_left hθ hR.le)
    exact hp_zero_Ioo (R * θ) fun hm => by
      rcases hm with h | h
      · rw [abs_of_neg (by linarith [h.2])] at hgt; linarith [h.1]
      · rw [abs_of_pos (by linarith [h.1])] at hgt; linarith [h.2]
  have ha1_raw_supp : ∀ θ, 3 * π / 4 ≤ |θ| → a1_raw θ = 0 := fun θ hθ => by simp [a1_raw, hp_zero_far θ hθ]
  have ha2_raw_supp : ∀ θ, 3 * π / 4 ≤ |θ| → a2_raw θ = 0 := fun θ hθ => by simp [a2_raw, hp_zero_far θ hθ]
  have hs1s_supp : ∀ θ, 3 * π / 4 ≤ |θ| → s1_0 (R * θ) = 0 := fun θ hθ => by
    simp [s1_0, pg1, pg2, hp_zero_far θ hθ]
  have hs2s_supp : ∀ θ, 3 * π / 4 ≤ |θ| → s2_0 (R * θ) = 0 := fun θ hθ => by
    simp [s2_0, pg1, pg2, hp_zero_far θ hθ]
  -- Full remainders `r1_raw, r2_raw`
  let r1_raw : ℝ → ℝ := fun θ => s1_0 (R * θ) - a1_raw θ * t1 θ + a2_raw θ * t2 θ
  let r2_raw : ℝ → ℝ := fun θ => s2_0 (R * θ) - a1_raw θ * t2 θ - a2_raw θ * t1 θ
  set Mr : ℝ := C_Mr * fac * Mg
  have hMr_nn : 0 ≤ Mr := by positivity
  have hr1_raw_cd : ContDiff ℝ (m + 3) r1_raw := (hs1s_cd.sub (ha1_raw_cd.mul ht1_cd)).add (ha2_raw_cd.mul ht2_cd)
  have hr2_raw_cd : ContDiff ℝ (m + 3) r2_raw := (hs2s_cd.sub (ha1_raw_cd.mul ht2_cd)).sub (ha2_raw_cd.mul ht1_cd)
  have hr1_raw_supp : ∀ θ, 3 * π / 4 ≤ |θ| → r1_raw θ = 0 := fun θ hθ => by
    simp [r1_raw, hs1s_supp θ hθ, ha1_raw_supp θ hθ, ha2_raw_supp θ hθ]
  have hr2_raw_supp : ∀ θ, 3 * π / 4 ≤ |θ| → r2_raw θ = 0 := fun θ hθ => by
    simp [r2_raw, hs2s_supp θ hθ, ha1_raw_supp θ hθ, ha2_raw_supp θ hθ]
  have hmul_ab_le : ∀ {f1 f2 : ℝ → ℝ}, ContDiff ℝ (m + 3) f1 → ContDiff ℝ (m + 3) f2 →
      (∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i f1 θ| ≤ Ma) →
      (∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i f2 θ| ≤ Mt) →
      ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i (fun t => f1 t * f2 t) θ| ≤ 2 ^ (m + 3) * Ma * Mt := by
    intro f1 f2 hf1 hf2 hb1 hb2 i hi θ
    refine (WaveZ1.iteratedDeriv_mul_le hf1.contDiffAt hf2.contDiffAt hMa_nn hMt_nn
      (fun l hl => hb1 l hl θ) (fun l hl => hb2 l hl θ) i hi).trans ?_
    have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) hi
    gcongr
  have hr1_raw_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i r1_raw θ| ≤ Mr := fun i hi θ => by
    have h1 := iteratedDeriv_add (((hs1s_cd.sub (ha1_raw_cd.mul ht1_cd)).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      (((ha2_raw_cd.mul ht2_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
    have h2 := iteratedDeriv_sub ((hs1s_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      (((ha1_raw_cd.mul ht1_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
    have hrew : iteratedDeriv i r1_raw θ =
        iteratedDeriv i (fun t => s1_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t1 t) θ +
        iteratedDeriv i (fun t => a2_raw t * t2 t) θ := by
      show iteratedDeriv i ((fun t => s1_0 (R * t) - a1_raw t * t1 t) +
        fun t => a2_raw t * t2 t) θ = _
      rw [h1]; exact congrArg (· + _) h2
    rw [hrew]
    have hs : |iteratedDeriv i (fun t => s1_0 (R * t)) θ| ≤ Rpow * C_Ms * fac * Mg := by
      refine (hs1s_bdd i hi θ).trans ?_
      rw [show Rpow * C_Ms * fac * Mg = fac * (Rpow * (C_Ms * Mg)) by ring]
      exact le_mul_of_one_le_left (by positivity) hfac1
    have hm1 := hmul_ab_le ha1_raw_cd ht1_cd ha1_raw_bdd ht1_bdd i hi θ
    have hm2 := hmul_ab_le ha2_raw_cd ht2_cd ha2_raw_bdd ht2_bdd i hi θ
    calc |iteratedDeriv i (fun t => s1_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t1 t) θ +
            iteratedDeriv i (fun t => a2_raw t * t2 t) θ|
        ≤ |iteratedDeriv i (fun t => s1_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t1 t) θ| +
            |iteratedDeriv i (fun t => a2_raw t * t2 t) θ| := abs_add_le _ _
      _ ≤ |iteratedDeriv i (fun t => s1_0 (R * t)) θ| + |iteratedDeriv i (fun t => a1_raw t * t1 t) θ| +
            |iteratedDeriv i (fun t => a2_raw t * t2 t) θ| := by linarith [abs_sub (iteratedDeriv i (fun t => s1_0 (R * t)) θ) (iteratedDeriv i (fun t => a1_raw t * t1 t) θ)]
      _ ≤ Rpow * C_Ms * fac * Mg + 2 ^ (m + 3) * Ma * Mt + 2 ^ (m + 3) * Ma * Mt := by linarith
      _ = Mr := by dsimp only [Mr, C_Mr, Mt]; ring
  have hr2_raw_bdd : ∀ i ≤ m + 3, ∀ θ, |iteratedDeriv i r2_raw θ| ≤ Mr := fun i hi θ => by
    have h1 := iteratedDeriv_sub (((hs2s_cd.sub (ha1_raw_cd.mul ht2_cd)).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      (((ha2_raw_cd.mul ht1_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
    have h2 := iteratedDeriv_sub ((hs2s_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      (((ha1_raw_cd.mul ht2_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
    have hrew : iteratedDeriv i r2_raw θ =
        iteratedDeriv i (fun t => s2_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t2 t) θ -
        iteratedDeriv i (fun t => a2_raw t * t1 t) θ := by
      show iteratedDeriv i ((fun t => s2_0 (R * t) - a1_raw t * t2 t) -
        fun t => a2_raw t * t1 t) θ = _
      rw [h1]; exact congrArg (· - _) h2
    rw [hrew]
    have hs : |iteratedDeriv i (fun t => s2_0 (R * t)) θ| ≤ Rpow * C_Ms * fac * Mg := by
      refine (hs2s_bdd i hi θ).trans ?_
      rw [show Rpow * C_Ms * fac * Mg = fac * (Rpow * (C_Ms * Mg)) by ring]
      exact le_mul_of_one_le_left (by positivity) hfac1
    have hm1 := hmul_ab_le ha1_raw_cd ht2_cd ha1_raw_bdd ht2_bdd i hi θ
    have hm2 := hmul_ab_le ha2_raw_cd ht1_cd ha2_raw_bdd ht1_bdd i hi θ
    calc |iteratedDeriv i (fun t => s2_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t2 t) θ -
            iteratedDeriv i (fun t => a2_raw t * t1 t) θ|
        ≤ |iteratedDeriv i (fun t => s2_0 (R * t)) θ - iteratedDeriv i (fun t => a1_raw t * t2 t) θ| +
            |iteratedDeriv i (fun t => a2_raw t * t1 t) θ| := abs_sub _ _
      _ ≤ |iteratedDeriv i (fun t => s2_0 (R * t)) θ| + |iteratedDeriv i (fun t => a1_raw t * t2 t) θ| +
            |iteratedDeriv i (fun t => a2_raw t * t1 t) θ| := by linarith [abs_sub (iteratedDeriv i (fun t => s2_0 (R * t)) θ) (iteratedDeriv i (fun t => a1_raw t * t2 t) θ)]
      _ ≤ Rpow * C_Ms * fac * Mg + 2 ^ (m + 3) * Ma * Mt + 2 ^ (m + 3) * Ma * Mt := by linarith
      _ = Mr := by dsimp only [Mr, C_Mr, Mt]; ring
  let a1 : ℝ → ℝ := WaveFourier.periodicExt a1_raw
  let a2 : ℝ → ℝ := WaveFourier.periodicExt a2_raw
  let r1 : ℝ → ℝ := WaveFourier.periodicExt r1_raw
  let r2 : ℝ → ℝ := WaveFourier.periodicExt r2_raw
  obtain ⟨ha1_cd, ha1_bdd⟩ := WaveFourier.contDiff_periodicExt ha1_raw_cd ha1_raw_supp hMa_nn ha1_raw_bdd
  obtain ⟨ha2_cd, ha2_bdd⟩ := WaveFourier.contDiff_periodicExt ha2_raw_cd ha2_raw_supp hMa_nn ha2_raw_bdd
  obtain ⟨hr1_cd, hr1_bdd⟩ := WaveFourier.contDiff_periodicExt hr1_raw_cd hr1_raw_supp hMr_nn hr1_raw_bdd
  obtain ⟨hr2_cd, hr2_bdd⟩ := WaveFourier.contDiff_periodicExt hr2_raw_cd hr2_raw_supp hMr_nn hr2_raw_bdd
  -- A.e. coupled bootstrap equations on `Icc (-π) π`
  set Apos : Set ℝ := Icc (S.P.lo / R) (S.P.hi / R)
  set Aneg : Set ℝ := Icc (-(S.P.hi / R)) (-(S.P.lo / R))
  set As : Set ℝ := {θ : ℝ | R * θ ∈ S.P.E}
  have hE_scaled : ∀ θ : ℝ, R * θ ∈ S.P.E ↔ θ ∈ Aneg ∪ Apos := fun θ => by
    rw [WaveCosine.profile_E_eq_union hlo]
    simp only [Aneg, Apos, mem_union, mem_Icc]
    have hn1 : -(S.P.hi / R) = (-S.P.hi) / R := (neg_div _ _).symm
    have hn2 : -(S.P.lo / R) = (-S.P.lo) / R := (neg_div _ _).symm
    rw [hn1, hn2, div_le_iff₀ hR, le_div_iff₀ hR, div_le_iff₀ hR, le_div_iff₀ hR]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  have hAs_eq : As = Aneg ∪ Apos := by ext θ; exact hE_scaled θ
  have hAs_meas : MeasurableSet As := by rw [hAs_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hlo_div : 0 < S.P.lo / R := by positivity
  have hqmp_pos : QuasiMeasurePreserving (fun θ : ℝ => R * θ)
      (volume.restrict Apos) (volume.restrict S.P.Eplus) := by
    refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
    have h1 : (fun θ : ℝ => R * θ) ⁻¹' S.P.Eplus = Apos := by
      ext θ; simp only [mem_preimage, Profile.Eplus, Apos, mem_Icc, div_le_iff₀ hR, le_div_iff₀ hR]
      constructor <;> intro ⟨a1, a2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmap : Measure.map (fun θ : ℝ => R * θ) (volume.restrict Apos) =
        ENNReal.ofReal R⁻¹ • volume.restrict S.P.Eplus := by
      have hEplus_meas : MeasurableSet S.P.Eplus := measurableSet_Icc
      rw [← h1, ← Measure.restrict_map (measurable_const_mul R) hEplus_meas,
        Real.map_volume_mul_left hR.ne', abs_of_pos (inv_pos.mpr hR), Measure.restrict_smul]
    rw [hmap]; exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have heq_pos : ∀ᵐ θ ∂(volume.restrict Apos),
      g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
      g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hqmp_pos.ae hφA, hqmp_pos.ae hφB] with θ hθ hA_y hB_y
    have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
    have hθ_pi4 : θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, hhi_div]⟩
    have hθ_pi : θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi4.1, pi_pos], by linarith [hθ_pi4.2, pi_pos]⟩
    have hy_mem : R * θ ∈ S.P.Eplus :=
      ⟨(div_le_iff₀ hR).mp hθ.1 |> fun h => by linarith, (le_div_iff₀ hR).mp hθ.2 |> fun h => by linarith⟩
    have hy_pos : 0 < R * θ := mul_pos hR hθ_pos
    have hyE : R * θ ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy_mem
    have hy_ext : R * θ ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
    have hU_eq_y : U_ext (R * θ) = S.U (R * θ) := by rw [hU_eq_ext _ hy_ext, hS.hU]
    have hp_y : S.P.p (R * θ) = S.P.φ (R * θ) ^ 2 := by simp [Profile.p, Real.sign_of_pos hy_pos]
    have ha1_eq : a1 θ = a1_raw θ := WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi
    have ha2_eq : a2 θ = a2_raw θ := WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi
    have hr1_eq : r1 θ = r1_raw θ := WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ_pi
    have hr2_eq : r2 θ = r2_raw θ := WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ_pi
    rw [ha1_eq, ha2_eq, hr1_eq, hr2_eq]
    have hconv1 := hA_eq_conv θ hθ_pi4
    have hconv2 := hB_eq_conv θ hθ_pi4
    rw [abs_of_pos hθ_pos] at hconv1
    rw [abs_of_pos hθ_pos, Real.sign_of_pos hθ_pos, one_mul] at hconv2
    have hg1_val : g1_b θ = S.P.p (R * θ) * modeA S κ γ e f g₁ g₂ (R * θ) := by
      classical
      dsimp only [g1_b]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hyE hn), abs_of_pos hθ_pos, hp_y, sq, mul_assoc, hA_y]
    have hg2_val : g2_b θ = S.P.p (R * θ) * modeB S κ γ e f g₁ g₂ (R * θ) := by
      classical
      dsimp only [g2_b]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hyE hn), abs_of_pos hθ_pos, Real.sign_of_pos hθ_pos, one_mul, hp_y, sq, mul_assoc, hB_y]
    rw [hg1_val, hg2_val]
    dsimp only [a1_raw, a2_raw, r1_raw, r2_raw, s1_0, s2_0, pg1, pg2, modeA, modeB]
    simp only [hyE, ↓reduceIte, hU_eq_y, abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul]
    rw [← hconv1, ← hconv2]
    constructor <;> ring
  have heq_neg : ∀ᵐ θ ∂(volume.restrict Aneg),
      g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
      g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict Aneg) (volume.restrict Apos) := by
      refine ⟨measurable_neg, ?_⟩
      have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Apos)
      have hpre : Neg.neg ⁻¹' Apos = Aneg := by
        ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
      rw [hpre] at h1; exact h1.map_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmp.quasiMeasurePreserving.ae heq_pos] with θ hθ hpos
    have hθ_pi4 : θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ.1, hhi_div], by linarith [hθ.2, pi_pos]⟩
    have hθ_pi : θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi4.1, pi_pos], by linarith [hθ_pi4.2, pi_pos]⟩
    have hneg_pi4 : -θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ_pi4.2], by linarith [hθ_pi4.1]⟩
    have hneg_pi : -θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi.2], by linarith [hθ_pi.1]⟩
    have hyE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
    have hnegyE : R * (-θ) ∈ S.P.E := by rw [hE_scaled]; exact Or.inr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hy_ext : R * θ ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
      rw [WaveCosine.profile_E_eq_union hlo] at hyE
      rcases hyE with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hnegy_ext : R * (-θ) ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
      rw [mul_neg]; exact ⟨by linarith [hy_ext.2], by linarith [hy_ext.1]⟩
    have hU_neg : U_ext (R * (-θ)) = -U_ext (R * θ) := by
      rw [hU_eq_ext _ hnegy_ext, hU_eq_ext _ hy_ext, mul_neg, stripU_odd_loc hP]
    have hp_neg : S.P.p (R * (-θ)) = -S.P.p (R * θ) := by
      simp [Profile.p, mul_neg, Real.sign_neg, hP.φ_even]
    have hg1_even : g1_b (-θ) = g1_b θ := by
      classical
      dsimp only [g1_b]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hnegyE hn), ite_eq_left_iff.mpr (fun hn => absurd hyE hn),
        mul_neg, hP.φ_even, abs_neg]
    have hg2_odd : g2_b (-θ) = -g2_b θ := by
      classical
      dsimp only [g2_b]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hnegyE hn), ite_eq_left_iff.mpr (fun hn => absurd hyE hn),
        mul_neg, hP.φ_even, abs_neg, Real.sign_neg]; ring
    have hA_neg : WaveFourier.gkerTRawConv (κ * R) g1_b (-θ) - t1 (-θ) =
        WaveFourier.gkerTRawConv (κ * R) g1_b θ - t1 θ := by
      have h1 := hA_eq_conv (-θ) hneg_pi4; have h2 := hA_eq_conv θ hθ_pi4
      rw [abs_neg] at h1; exact mul_left_cancel₀ hR.ne' (h1.trans h2.symm)
    have hB_neg : WaveFourier.gkerTRawConv (κ * R) g2_b (-θ) - t2 (-θ) =
        -(WaveFourier.gkerTRawConv (κ * R) g2_b θ - t2 θ) := by
      have h1 := hB_eq_conv (-θ) hneg_pi4; have h2 := hB_eq_conv θ hθ_pi4
      rw [abs_neg, Real.sign_neg] at h1
      exact mul_left_cancel₀ hR.ne' (by linarith : R * (WaveFourier.gkerTRawConv (κ * R) g2_b (-θ) - t2 (-θ)) =
        R * (-(WaveFourier.gkerTRawConv (κ * R) g2_b θ - t2 θ)))
    have hs1_neg : s1_0 (R * (-θ)) = s1_0 (R * θ) := by
      simp only [s1_0, pg1, pg2, hnegyE, hyE, ↓reduceIte]
      rw [hp_neg, hU_neg, show R * (-θ) = -(R * θ) by ring, hg1_odd, hg2_even, neg_sq]; ring
    have hs2_neg : s2_0 (R * (-θ)) = -s2_0 (R * θ) := by
      simp only [s2_0, pg1, pg2, hnegyE, hyE, ↓reduceIte]
      rw [hp_neg, hU_neg, show R * (-θ) = -(R * θ) by ring, hg1_odd, hg2_even, neg_sq]; ring
    have ha1r : a1_raw (-θ) = a1_raw θ := by dsimp only [a1_raw]; rw [hp_neg, hU_neg]; ring
    have ha2r : a2_raw (-θ) = -a2_raw θ := by dsimp only [a2_raw]; rw [hp_neg, hU_neg]; ring
    have hr1_neg : a1 (-θ) * WaveFourier.gkerTRawConv (κ * R) g1_b (-θ) -
          a2 (-θ) * WaveFourier.gkerTRawConv (κ * R) g2_b (-θ) + r1 (-θ) =
        a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ := by
      dsimp only [a1, a2, r1]
      rw [WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hneg_pi, WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ_pi,
        WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hneg_pi, WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hneg_pi,
        WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi, WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi]
      dsimp only [r1_raw]; rw [ha1r, ha2r, hs1_neg]
      linear_combination a1_raw θ * hA_neg + a2_raw θ * hB_neg
    have hr2_neg : a1 (-θ) * WaveFourier.gkerTRawConv (κ * R) g2_b (-θ) +
          a2 (-θ) * WaveFourier.gkerTRawConv (κ * R) g1_b (-θ) + r2 (-θ) =
        -(a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ) := by
      dsimp only [a1, a2, r2]
      rw [WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hneg_pi, WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ_pi,
        WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hneg_pi, WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hneg_pi,
        WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi, WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi]
      dsimp only [r2_raw]; rw [ha1r, ha2r, hs2_neg]
      linear_combination a1_raw θ * hB_neg - a2_raw θ * hA_neg
    rw [hg1_even, hg2_odd, hr1_neg, hr2_neg] at hpos
    exact ⟨hpos.1, by linarith [hpos.2]⟩
  have heq_all : ∀ᵐ θ ∂(volume.restrict (Icc (-π) π)),
      g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
      g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
    have heq_As : ∀ᵐ θ ∂(volume.restrict As),
        g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
        g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
      rw [hAs_eq, ae_restrict_union_iff]; exact ⟨heq_neg, heq_pos⟩
    have heq_compl : ∀ᵐ θ ∂(volume.restrict (Icc (-π) π \ As)),
        g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
        g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hAs_meas)] with θ hθ
      have hnotE : R * θ ∉ S.P.E := hθ.2
      have hp0 : S.P.p (R * θ) = 0 := hp_zero_Ioo (R * θ) fun hm => hnotE (by
        rw [WaveCosine.profile_E_eq_union hlo]
        rcases hm with h | h
        · exact Or.inl ⟨h.1.le, h.2.le⟩
        · exact Or.inr ⟨h.1.le, h.2.le⟩)
      dsimp only [a1, a2, r1, r2]
      rw [WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ.1,
        WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ.1,
        WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ.1,
        WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ.1]
      simp [g1_b, g2_b, a1_raw, a2_raw, r1_raw, r2_raw, s1_0, s2_0, pg1, pg2, hnotE, hp0]
    have hsub_u : Icc (-π) π ⊆ As ∪ (Icc (-π) π \ As) := fun θ hθ => by
      by_cases h : θ ∈ As
      · exact Or.inl h
      · exact Or.inr ⟨hθ, h⟩
    have hunion : ∀ᵐ θ ∂(volume.restrict (As ∪ (Icc (-π) π \ As))),
        g1_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ - a2 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + r1 θ ∧
        g2_b θ = a1 θ * WaveFourier.gkerTRawConv (κ * R) g2_b θ + a2 θ * WaveFourier.gkerTRawConv (κ * R) g1_b θ + r2 θ := by
      rw [ae_restrict_union_iff]; exact ⟨heq_As, heq_compl⟩
    exact ae_mono (Measure.restrict_mono hsub_u le_rfl) hunion
  -- Apply `WaveFourier.bootstrap_gkerT_system`!
  obtain ⟨hu1_cd, hu2_cd, hu_bdd⟩ := WaveFourier.bootstrap_gkerT_system
    hκ₀_R hκR_ge hB0_nn hMa_nn hMr_nn
    hg1_L2 hg2_L2 hg1_n hg2_n
    ha1_cd (WaveFourier.periodicExt_periodic _) ha1_bdd
    ha2_cd (WaveFourier.periodicExt_periodic _) ha2_bdd
    hr1_cd (WaveFourier.periodicExt_periodic _) hr1_bdd
    hr2_cd (WaveFourier.periodicExt_periodic _) hr2_bdd
    (heq_all.mono fun _ h => h.1) (heq_all.mono fun _ h => h.2)
  -- Rescale `u1_y(y) = R * (gkerTRawConv g1_b (y / R) - t1 (y / R))`, `u2_y(y) = ...`
  let u1_y : ℝ → ℝ := fun y => R * (WaveFourier.gkerTRawConv (κ * R) g1_b (R⁻¹ * y) - t1 (R⁻¹ * y))
  let u2_y : ℝ → ℝ := fun y => R * (WaveFourier.gkerTRawConv (κ * R) g2_b (R⁻¹ * y) - t2 (R⁻¹ * y))
  set Mdiff : ℝ := (C_boot * (C_B0 / √(2 * π) + C_Mr) + C_Mt) * fac * Mg
  have hMdiff_nn : 0 ≤ Mdiff := by positivity
  have hdiff1_cd : ContDiff ℝ m (fun θ => WaveFourier.gkerTRawConv (κ * R) g1_b θ - t1 θ) :=
    hu1_cd.sub (ht1_cd.of_le (by exact_mod_cast Nat.le_add_right m 3))
  have hdiff2_cd : ContDiff ℝ m (fun θ => WaveFourier.gkerTRawConv (κ * R) g2_b θ - t2 θ) :=
    hu2_cd.sub (ht2_cd.of_le (by exact_mod_cast Nat.le_add_right m 3))
  have hC_boot_ge : WaveFourier.Cemb * (max (1 / κ₀_R) 1 * WaveFourier.CbootStep κ₀_R Ma m) ≤ C_boot := by
    dsimp only [C_boot]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_trans zero_le_one (le_max_right _ _)))
      WaveFourier.Cemb_pos.le
  have hdiff1_bdd : ∀ i ≤ m, ∀ θ, |iteratedDeriv i (fun t => WaveFourier.gkerTRawConv (κ * R) g1_b t - t1 t) θ| ≤ Mdiff := by
    intro i hi θ
    have hsub := iteratedDeriv_sub ((hu1_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      ((ht1_cd.of_le (by exact_mod_cast (hi.trans (Nat.le_add_right m 3)))).contDiffAt (x := θ))
    change |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g1_b - t1) θ| ≤ Mdiff
    rw [hsub]
    have h1 := (hu_bdd i hi θ).1.trans (mul_le_mul_of_nonneg_right hC_boot_ge (by positivity))
    calc |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g1_b) θ - iteratedDeriv i t1 θ|
        ≤ |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g1_b) θ| + |iteratedDeriv i t1 θ| := abs_sub _ _
      _ ≤ C_boot * (B0 / √(2 * π) + Mr) + Mt := add_le_add h1 (ht1_bdd i (hi.trans (Nat.le_add_right m 3)) θ)
      _ = Mdiff := by dsimp only [Mdiff, B0, Mr, Mt]; ring
  have hdiff2_bdd : ∀ i ≤ m, ∀ θ, |iteratedDeriv i (fun t => WaveFourier.gkerTRawConv (κ * R) g2_b t - t2 t) θ| ≤ Mdiff := by
    intro i hi θ
    have hsub := iteratedDeriv_sub ((hu2_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := θ))
      ((ht2_cd.of_le (by exact_mod_cast (hi.trans (Nat.le_add_right m 3)))).contDiffAt (x := θ))
    change |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g2_b - t2) θ| ≤ Mdiff
    rw [hsub]
    have h1 := (hu_bdd i hi θ).2.trans (mul_le_mul_of_nonneg_right hC_boot_ge (by positivity))
    calc |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g2_b) θ - iteratedDeriv i t2 θ|
        ≤ |iteratedDeriv i (WaveFourier.gkerTRawConv (κ * R) g2_b) θ| + |iteratedDeriv i t2 θ| := abs_sub _ _
      _ ≤ C_boot * (B0 / √(2 * π) + Mr) + Mt := add_le_add h1 (ht2_bdd i (hi.trans (Nat.le_add_right m 3)) θ)
      _ = Mdiff := by dsimp only [Mdiff, B0, Mr, Mt]; ring
  obtain ⟨hs1y_cd, hs1y_bdd⟩ := iteratedDeriv_comp_const_mul_le hdiff1_cd (inv_pos.mpr hR) hMdiff_nn hdiff1_bdd
  obtain ⟨hs2y_cd, hs2y_bdd⟩ := iteratedDeriv_comp_const_mul_le hdiff2_cd (inv_pos.mpr hR) hMdiff_nn hdiff2_bdd
  have hu1y_cd : ContDiff ℝ m u1_y := contDiff_const.mul hs1y_cd
  have hu2y_cd : ContDiff ℝ m u2_y := contDiff_const.mul hs2y_cd
  have hu1y_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i u1_y y| ≤ C_Mu * fac * Mg := fun i hi y => by
    dsimp only [u1_y]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
    refine (mul_le_mul_of_nonneg_left (hs1y_bdd i hi y) hR.le).trans ?_
    dsimp only [C_Mu, Mdiff, Rinvpow]; ring_nf; exact le_rfl
  have hu2y_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i u2_y y| ≤ C_Mu * fac * Mg := fun i hi y => by
    dsimp only [u2_y]; rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
    refine (mul_le_mul_of_nonneg_left (hs2y_bdd i hi y) hR.le).trans ?_
    dsimp only [C_Mu, Mdiff, Rinvpow]; ring_nf; exact le_rfl
  -- Match `modeA, modeB` with `u1_y, u2_y` on `S.P.E` and apply `contDiffOn_modeAB_of_u1_u2`!
  have hAB_on : (∀ y ∈ S.P.E, A y = (U_ext y * (u1_y y + g₂ y / κ) + γ * (-u2_y y + g₁ y / κ)) / (U_ext y ^ 2 + γ ^ 2)) ∧
      (∀ y ∈ S.P.E, B y = (U_ext y * (u2_y y - g₁ y / κ) + γ * (u1_y y + g₂ y / κ)) / (U_ext y ^ 2 + γ ^ 2)) := by
    have hconv_y : ∀ y ∈ S.P.E, u1_y y = S.Gev κ (fun t => S.P.φ t * e t) |y| ∧
        u2_y y = Real.sign y * S.God κ (fun t => S.P.φ t * f t) |y| := fun y hy => by
      have hθ_mem : R⁻¹ * y ∈ Icc (-(π / 4)) (π / 4) := by
        have habs : |y| ≤ S.P.hi := hy.2
        have h1 : |R⁻¹ * y| ≤ π / 4 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
          exact (div_le_div_of_nonneg_right habs hR.le).trans hhi_div.le
        exact abs_le.mp h1
      have h1 := hA_eq_conv (R⁻¹ * y) hθ_mem
      have h2 := hB_eq_conv (R⁻¹ * y) hθ_mem
      have hRabs : R * |R⁻¹ * y| = |y| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hR), ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      have hsign : Real.sign (R⁻¹ * y) = Real.sign y := by
        rcases lt_trichotomy y 0 with hy0 | rfl | hy0
        · rw [Real.sign_of_neg hy0, Real.sign_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr hR) hy0)]
        · simp
        · rw [Real.sign_of_pos hy0, Real.sign_of_pos (mul_pos (inv_pos.mpr hR) hy0)]
      rw [hRabs] at h1 h2; rw [hsign] at h2
      exact ⟨h1, h2⟩
    constructor <;> intro y hy
    · have hy_ext : y ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
        have := abs_le.mp hy.2; exact ⟨by linarith, by linarith⟩
      have hUy : U_ext y = S.U y := by rw [hU_eq_ext y hy_ext, hS.hU]
      rw [hUy, (hconv_y y hy).1, (hconv_y y hy).2]; rfl
    · have hy_ext : y ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
        have := abs_le.mp hy.2; exact ⟨by linarith, by linarith⟩
      have hUy : U_ext y = S.U y := by rw [hU_eq_ext y hy_ext, hS.hU]
      rw [hUy, (hconv_y y hy).1, (hconv_y y hy).2]; rfl
  have hg1_cd_m : ContDiffOn ℝ m g₁ S.P.E := hg1_cd.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hg2_cd_m : ContDiffOn ℝ m g₂ S.P.E := hg2_cd.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hg1_bdd_m : ∀ i ≤ m, ∀ y ∈ S.P.E, |iteratedDerivWithin i g₁ S.P.E y| ≤ fac * Mg := fun i hi y hy =>
    (hg_bdd i (hi.trans (Nat.le_add_right m 3)) y hy).1.trans (le_mul_of_one_le_left hMg hfac1)
  have hg2_bdd_m : ∀ i ≤ m, ∀ y ∈ S.P.E, |iteratedDerivWithin i g₂ S.P.E y| ≤ fac * Mg := fun i hi y hy =>
    (hg_bdd i (hi.trans (Nat.le_add_right m 3)) y hy).2.trans (le_mul_of_one_le_left hMg hfac1)
  have hU_cd_m : ContDiff ℝ m U_ext := hU_cd3.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hU_bdd_m : ∀ i ≤ m, ∀ y, |iteratedDeriv i U_ext y| ≤ MU := fun i hi y =>
    hU_bdd3 i (hi.trans (Nat.le_add_right m 3)) y
  obtain ⟨hA_cd_m, hB_cd_m, hAB_bdd_m⟩ := contDiffOn_modeAB_of_u1_u2 hlo hlt
    hS.c_pos hκ_min_pos hκ_ge hγ_pos hγ_le1 hMU1
    (mul_nonneg (mul_nonneg hC_Mu_nn hfac_nn) hMg) (mul_nonneg hfac_nn hMg)
    hU_cd_m hU_bdd_m hU_low_E hu1y_cd hu1y_bdd hu2y_cd hu2y_bdd
    hg1_cd_m hg1_bdd_m hg2_cd_m hg2_bdd_m hAB_on.1 hAB_on.2
  have hMAB_eq : 2 ^ m * ((2 ^ m * MU + 1) * (C_Mu * fac * Mg + fac * Mg / (S.lamC / 2))) *
      WaveZ1.Cinv m (c ^ 2) Mden_m = C_MAB * fac * Mg := by
    dsimp only [C_MAB]; ring
  have hAB_le_MAB : ∀ i ≤ m, ∀ y ∈ S.P.E,
      |iteratedDerivWithin i A S.P.E y| ≤ C_MAB * fac * Mg ∧
      |iteratedDerivWithin i B S.P.E y| ≤ C_MAB * fac * Mg := fun i hi y hy => by
    have h := hAB_bdd_m i hi y hy; rw [hMAB_eq] at h; exact h
  have hC_MAB_le_Cm : C_MAB ≤ Cm := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCm_mode_le : 2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB)) ≤ Cm :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hCmLe_mode := CmLe_modeFun_on hlo hlt hk (by positivity : 0 ≤ C_MAB * fac * Mg)
    hA_cd_m (fun i hi y hy => (hAB_le_MAB i hi y hy).1)
    hB_cd_m (fun i hi y hy => (hAB_le_MAB i hi y hy).2)
  refine ⟨hA_cd_m, hB_cd_m, fun i hi y hy => ⟨?_, ?_⟩, ?_⟩
  · calc |iteratedDerivWithin i A S.P.E y| ≤ C_MAB * fac * Mg := (hAB_le_MAB i hi y hy).1
      _ = C_MAB * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hC_MAB_le_Cm (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring
  · calc |iteratedDerivWithin i B S.P.E y| ≤ C_MAB * fac * Mg := (hAB_le_MAB i hi y hy).2
      _ = C_MAB * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hC_MAB_le_Cm (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring
  · refine ⟨hCmLe_mode.1, fun i hi q hq => (hCmLe_mode.2 i hi q hq).trans ?_⟩
    calc 2 * (2 ^ m * ((k : ℝ) ^ m * (C_MAB * fac * Mg)))
        = (2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB))) * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hCm_mode_le (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring

set_option maxHeartbeats 600000 in
/-- **Strip mode-`k` solver (`j ≥ 2, k ≥ 1`):** solves `(j * (lamf * μ) - flatL) (modeFun k A B) = modeFun k g₁ g₂`
with `A, B` and `L₀` completely independent of the derivative order `m`, and `C^m` cost `1` for `k ≥ 2`
and `(L ^ 12) ^ 2` for `k = 1` (`sqg.tex` l.1558–1571). -/
theorem solve_mode_strip (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) :
    ∃ (L₀ : ℝ) (Cmode : ℕ → ℝ), 1 ≤ L₀ ∧ (∀ m, 0 < Cmode m) ∧
      ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
        S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
        ∀ (g₁ g₂ : ℝ → ℝ),
          (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
          (∀ m : ℕ, ContDiffOn ℝ m g₁ S.P.E ∧ ContDiffOn ℝ m g₂ S.P.E) →
          ∃ A B : ℝ → ℝ,
            (∀ y, A (-y) = -A y) ∧ (∀ y, B (-y) = B y) ∧
            (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
              (j : ℝ) * (lamf * (L ^ 12)⁻¹) * modeFun k A B a -
                flatL ϱ S.P lamf 0 (modeFun k A B) a = modeFun k g₁ g₂ a) ∧
            ∀ (m : ℕ) (Mg : ℝ), 0 ≤ Mg →
              (∀ i ≤ m + 3, ∀ y ∈ S.P.E,
                |iteratedDerivWithin i g₁ S.P.E y| ≤ Mg ∧ |iteratedDerivWithin i g₂ S.P.E y| ≤ Mg) →
              let fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
              ContDiffOn ℝ m A S.P.E ∧ ContDiffOn ℝ m B S.P.E ∧
              (∀ i ≤ m, ∀ y ∈ S.P.E,
                |iteratedDerivWithin i A S.P.E y| ≤ Cmode m * fac * Mg ∧
                |iteratedDerivWithin i B S.P.E y| ≤ Cmode m * fac * Mg) ∧
              CmLe S.P m (modeFun k A B) (Cmode m * fac * Mg) := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hab : S.P.lo ≤ S.P.hi := hlt.le
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC : 0 < S.lamC := hcross.1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hκ_min_pos : 0 < S.lamC / 2 := by positivity
  have hU_odd : ∀ y : ℝ, S.U (-y) = -S.U y := fun y => by rw [hS.hU]; exact stripU_odd_loc hP y
  obtain ⟨L_lam, hL_lam1, hlam_gt⟩ := strip_lamf_gt_three_quarters hS
  set L₀ : ℝ := max L_lam (j : ℝ)
  have hL₀1 : 1 ≤ L₀ := le_trans hL_lam1 (le_max_left _ _)
  obtain ⟨c_comp, _, hc_comp, hcomp⟩ := complement hS
  have hc_hi_ex : ∃ c_hi : ℝ, 0 < c_hi ∧
      (2 ≤ k → ∀ κ : ℝ, 3 / 2 * S.lamC ≤ κ → κ ≤ (k : ℝ) * S.lamC →
        ∀ e, S.L2 e → c_hi * S.ip e e ≤ S.ip e (S.opD κ 0 e)) := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨cD, hcD, hD⟩ := strip_high_coerc hS hk2
      exact ⟨cD, hcD, fun _ => hD⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hk2⟩
  obtain ⟨c_hi, hc_hi, hD_hi⟩ := hc_hi_ex
  set θ_lo : ℝ := min 1 ((S.lamC / 2) ^ 2 * log 2)
  have hθ_lo : 0 < θ_lo := lt_min zero_lt_one (mul_pos (sq_pos_of_pos hκ_min_pos) (Real.log_pos (by norm_num)))
  set c_K : ℝ := c * θ_lo
  have hc_K : 0 < c_K := mul_pos hS.c_pos hθ_lo
  set c_unif : ℝ := min c_K (min c_comp c_hi)
  have hc_unif : 0 < c_unif := lt_min hc_K (lt_min hc_comp hc_hi)
  obtain ⟨U0_ext, _, MU0, _, hMU0_1, _, _, hU0_cd, hU0_bdd, hU0_eq⟩ := WaveZ1.stripP_and_U_smooth hP 0
  have hU_bdd0 : ∀ y ∈ S.P.Eplus, |S.U y| ≤ MU0 := fun y hy => by
    have hy_in : y ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hS.hU, ← hU0_eq y hy_in]
    simpa using hU0_bdd 0 le_rfl y
  have hU_meas : AEStronglyMeasurable S.U (volume.restrict S.P.Eplus) := by
    refine hU0_cd.continuous.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [hS.hU, hU0_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  have hφ_cont : Continuous S.P.φ := hP.φ_smooth.continuous
  obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ_cont.continuousOn (s := S.P.Eplus))
  set Cφ : ℝ := max Cφ0 1
  have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bdd : ∀ y ∈ S.P.Eplus, |S.P.φ y| ≤ Cφ := fun y hy => by
    have := hCφ0 y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hφ_abs_all : ∀ y : ℝ, |S.P.φ y| ≤ Cφ := fun y => by
    have h2 : S.P.φ y = S.P.φ |y| := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hP.φ_even]
    rw [h2]
    by_cases hy : |y| ∈ Ioo S.P.lo S.P.hi
    · exact hφ_bdd |y| ⟨hy.1.le, hy.2.le⟩
    · rw [hP.φ_zero |y| (abs_nonneg y) hy, abs_zero]; exact hCφ.le
  obtain ⟨MG0, hMG0_pos, hMG0_le⟩ := WaveKernel.strip_Gev_abs_le hS hκ_min_pos
  set MG_op : ℝ := MG0 * Cφ
  have hMG_op_nn : 0 ≤ MG_op := mul_nonneg hMG0_pos.le hCφ.le
  set M_K_op : ℝ := √2 * MU0 + √(4 * (S.P.hi - S.P.lo)) * Cφ * MG_op
  set K_L2 : ℝ := √(2 * (6 * WaveKernel.Cgker ^ 2 * (S.lamC / 2) ^ (-(2 / 3 : ℝ)) * (S.P.hi - S.P.lo) ^ (1 / 3 : ℝ)) +
    2 * ((S.P.hi - S.P.lo) * gker (S.lamC / 2) (2 * S.P.lo) ^ 2))
  have hK_L2_nn : 0 ≤ K_L2 := Real.sqrt_nonneg _
  set C_s : ℝ := √(S.P.hi - S.P.lo) * Cφ / (S.lamC / 2)
  have hC_s_nn : 0 ≤ C_s := by
    have : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hab
    positivity
  set C_w_sq : ℝ := M_K_op ^ 2 / (2 * c_unif)
  have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  set C_e_fac : ℝ := (2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c_unif⁻¹) * (1 + c_unif⁻¹) * C_s
  have hC_e_fac_nn : 0 ≤ C_e_fac := by positivity
  set C_L2 : ℝ := max C_e_fac (c_unif⁻¹ * (C_e_fac + C_s))
  have hC_L2_nn : 0 ≤ C_L2 := le_trans hC_e_fac_nn (le_max_left _ _)
  -- Choose `Cmode : ℕ → ℝ` via standalone `strip_modeAB_bootstrap`!
  choose Cmode hCmode_pos hCmode_prop using
    strip_modeAB_bootstrap hS (show 1 ≤ j by omega) hk L₀ Cφ C_L2 hL₀1 (le_max_right _ _) hCφ hC_L2_nn hφ_abs_all
  refine ⟨L₀, Cmode, hL₀1, hCmode_pos, ?_⟩
  intro L lamf q Pv hL hcr hlam_lo hlam_hi g₁ g₂ hg1_odd hg2_even hg_cd_all
  have hL1 : 1 ≤ L := le_trans hL₀1 hL
  have hL_ge_j : (j : ℝ) ≤ L := le_trans (le_max_right _ _) hL
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := hcr.z_pos
  have hlam_pos : 0 < lamf := by linarith
  set κ : ℝ := (k : ℝ) * lamf
  set γ : ℝ := (j : ℝ) * μ / (k : ℝ)
  have hκ_ge : S.lamC / 2 ≤ κ := by
    dsimp only [κ]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ_min_pos hκ_ge
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ, μ]
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have hμ_le : (L ^ 12)⁻¹ ≤ (j : ℝ)⁻¹ := inv_anti₀ hj_pos (hL_ge_j.trans hpow)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (j : ℝ) * (L ^ 12)⁻¹ / (k : ℝ) ≤ (j : ℝ) * (j : ℝ)⁻¹ / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hμ_le hj_pos.le) zero_lt_one hk1
      _ = 1 := by field_simp [hj_pos.ne']
  -- Build bounded symmetric operators `D, K : ModeH S.P →L[ℝ] ModeH S.P` for `S.opD κ 0` and `S.opK κ 0`
  have hg_mem_L2 : ∀ y ∈ S.P.Eplus,
      MemLp (fun y' => S.g κ (y - y') + S.g κ (y + y')) 2 (volume.restrict S.P.Eplus) ∧
      MemLp (fun y' => S.g κ (y - y') - S.g κ (y + y')) 2 (volume.restrict S.P.Eplus) := fun y hy => by
    rw [hS.hg]
    have h1 := (WaveKernel.gker_sub_memLp hκ_min_pos hκ_ge hab hy).1
    have h2 := (WaveKernel.gker_add_memLp hκ_min_pos hκ_ge hlo hab hy).1
    exact ⟨h1.add h2, h1.sub h2⟩
  have hg_L2_unif : ∀ y ∈ S.P.Eplus,
      ∫ y' in S.P.Eplus, |S.g κ (y - y') + S.g κ (y + y')| ^ 2 ≤ K_L2 ^ 2 ∧
      ∫ y' in S.P.Eplus, |S.g κ (y - y') - S.g κ (y + y')| ^ 2 ≤ K_L2 ^ 2 := fun y hy => by
    rw [hS.hg]
    have h1 := WaveKernel.gker_sub_memLp hκ_min_pos hκ_ge hab hy
    have h2 := WaveKernel.gker_add_memLp hκ_min_pos hκ_ge hlo hab hy
    have hsq_add : ∀ a b : ℝ, |a + b| ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      rw [sq_abs]; nlinarith [sq_nonneg (a - b)]
    have hsq_sub : ∀ a b : ℝ, |a - b| ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
      rw [sq_abs]; nlinarith [sq_nonneg (a + b)]
    have hdom_int : Integrable (fun y' => 2 * gker κ (y - y') ^ 2 + 2 * gker κ (y + y') ^ 2) (volume.restrict S.P.Eplus) :=
      (h1.1.integrable_sq.const_mul 2).add (h2.1.integrable_sq.const_mul 2)
    have hdom_le : ∫ y' in S.P.Eplus, (2 * gker κ (y - y') ^ 2 + 2 * gker κ (y + y') ^ 2) ≤ K_L2 ^ 2 := by
      dsimp only [Profile.Eplus]
      rw [integral_add (h1.1.integrable_sq.const_mul 2) (h2.1.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
      have hKsq : K_L2 ^ 2 = 2 * (6 * WaveKernel.Cgker ^ 2 * (S.lamC / 2) ^ (-(2 / 3 : ℝ)) * (S.P.hi - S.P.lo) ^ (1 / 3 : ℝ)) +
          2 * ((S.P.hi - S.P.lo) * gker (S.lamC / 2) (2 * S.P.lo) ^ 2) :=
        Real.sq_sqrt (by have : 0 ≤ S.P.hi - S.P.lo := sub_nonneg.mpr hab; positivity)
      rw [hKsq]
      have h12 : ∫ a in Icc S.P.lo S.P.hi, gker κ (y - a) ^ 2 ≤
          6 * WaveKernel.Cgker ^ 2 * (S.lamC / 2) ^ (-(2 / 3 : ℝ)) * (S.P.hi - S.P.lo) ^ (1 / 3 : ℝ) := by
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]; exact h1.2
      have h22 : ∫ a in Icc S.P.lo S.P.hi, gker κ (y + a) ^ 2 ≤
          (S.P.hi - S.P.lo) * gker (S.lamC / 2) (2 * S.P.lo) ^ 2 := by
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]; exact h2.2
      linarith only [h12, h22]
    constructor
    · refine (integral_mono_ae ((h1.1.add h2.1).abs.integrable_sq) hdom_int
        (Eventually.of_forall fun y' => hsq_add _ _)).trans hdom_le
    · refine (integral_mono_ae ((h1.1.sub h2.1).abs.integrable_sq) hdom_int
        (Eventually.of_forall fun y' => hsq_sub _ _)).trans hdom_le
  have hG_abs_op : ∀ e, S.L2 e → ∀ y ∈ S.P.Eplus,
      |S.Gev κ (fun t => S.P.φ t * e t) y| ≤ MG_op * √(S.ip e e) ∧
      |S.God κ (fun t => S.P.φ t * e t) y| ≤ MG_op * √(S.ip e e) := fun e he y hy => by
    have hφe_L2 : S.L2 (fun t => S.P.φ t * e t) :=
      WaveKernel.L2_mul_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd he
    have hφe_abs_L2 : S.L2 (fun t => |S.P.φ t * e t|) := WaveKernel.L2_abs hφe_L2
    have hip_φe : S.ip (fun t => S.P.φ t * e t) (fun t => S.P.φ t * e t) ≤ Cφ ^ 2 * S.ip e e := by
      unfold Shear.ip
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
      have hle : ∫ t in S.P.Eplus, (S.P.φ t * e t) * (S.P.φ t * e t) ≤
          ∫ t in S.P.Eplus, Cφ ^ 2 * (e t * e t) := by
        refine setIntegral_mono_on (hφe_L2.integrable_mul hφe_L2)
          ((he.integrable_mul he).const_mul (Cφ ^ 2)) measurableSet_Icc fun t ht => ?_
        have hsq : S.P.φ t ^ 2 ≤ Cφ ^ 2 := by
          rw [← sq_abs (S.P.φ t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd t ht) 2
        rw [show (S.P.φ t * e t) * (S.P.φ t * e t) = S.P.φ t ^ 2 * (e t * e t) by ring]
        exact mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
      rw [integral_const_mul] at hle
      change ∫ t in Icc S.P.lo S.P.hi, (S.P.φ t * e t) * (S.P.φ t * e t) ≤
        Cφ ^ 2 * ∫ a in Icc S.P.lo S.P.hi, e a * e a at hle
      linarith
    have hsqrt_φe : √(S.ip (fun t => S.P.φ t * e t) (fun t => S.P.φ t * e t)) ≤ Cφ * √(S.ip e e) := by
      calc _ ≤ √(Cφ ^ 2 * S.ip e e) := Real.sqrt_le_sqrt hip_φe
        _ = √(Cφ ^ 2) * √(S.ip e e) := Real.sqrt_mul (sq_nonneg Cφ) _
        _ = Cφ * √(S.ip e e) := by rw [Real.sqrt_sq hCφ.le]
    have h1 : |S.Gev κ (fun t => S.P.φ t * e t) y| ≤ MG_op * √(S.ip e e) :=
      (hMG0_le κ hκ_ge _ hφe_L2 y hy).trans
        (by dsimp only [MG_op]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_φe hMG0_pos.le)
    have h2 : |S.God κ (fun t => S.P.φ t * e t) y| ≤ S.Gev κ (fun t => |S.P.φ t * e t|) y := by
      unfold Shear.God Shear.Gev
      rw [hS.hg, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
      have hsub_m := (hg_mem_L2 y hy).2; rw [hS.hg] at hsub_m
      have hadd_m := (hg_mem_L2 y hy).1; rw [hS.hg] at hadd_m
      calc |∫ y' in S.P.Eplus, (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * e y')|
          ≤ ∫ y' in S.P.Eplus, |(gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * e y')| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ y' in S.P.Eplus, (gker κ (y - y') + gker κ (y + y')) * |S.P.φ y' * e y'| := by
            refine integral_mono_ae (hsub_m.integrable_mul hφe_L2).abs (hadd_m.integrable_mul hφe_abs_L2) ?_
            refine Eventually.of_forall fun y' => ?_
            dsimp only
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hn1 := WaveKernel.gker_nonneg κ (y - y')
            have hn2 := WaveKernel.gker_nonneg κ (y + y')
            rw [abs_le]; constructor <;> linarith
    have h2' : |S.God κ (fun t => S.P.φ t * e t) y| ≤ MG_op * √(S.ip e e) := by
      have hMabs := hMG0_le κ hκ_ge _ hφe_abs_L2 y hy
      rw [WaveKernel.ip_abs_self] at hMabs
      exact h2.trans (((le_abs_self _).trans hMabs).trans
        (by dsimp only [MG_op]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsqrt_φe hMG0_pos.le))
    exact ⟨h1, h2'⟩
  have hblk_κ := hS.blocks κ 0 hκ_pos le_rfl
  obtain ⟨D, K, hD_coe, hK_coe, hD_sym, hK_sym, hK_norm_le⟩ := shear_opD_opK_clm hab
    (by linarith : 0 ≤ MU0) hCφ.le hMG_op_nn hU_meas hU_bdd0 hφ_cont.measurable hφ_bdd
    (fun v => by rw [hS.hg]; exact WaveKernel.gker_even κ v)
    (by rw [hS.hg]; exact WaveKernel.measurable_gker κ)
    hg_mem_L2 hG_abs_op hblk_κ.D_L2 hblk_κ.K_L2
    (fun u v hu hv => (shear_Gev_God_symm hab hCφ.le hK_L2_nn hφ_cont.measurable hφ_bdd
      (fun v => by rw [hS.hg]; exact WaveKernel.gker_even κ v)
      (by rw [hS.hg]; exact WaveKernel.measurable_gker κ) hg_mem_L2 hg_L2_unif hu hv).1)
    (fun u v hu hv => (shear_Gev_God_symm hab hCφ.le hK_L2_nn hφ_cont.measurable hφ_bdd
      (fun v => by rw [hS.hg]; exact WaveKernel.gker_even κ v)
      (by rw [hS.hg]; exact WaveKernel.measurable_gker κ) hg_mem_L2 hg_L2_unif hu hv).2)
  -- `K` coercivity on `ModeH S.P`: `c_unif * ‖u‖² ≤ ⟪K u, u⟫`
  have hK_coerc : ∀ u : ModeH S.P, c_unif * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ := fun u => by
    have hKlow := hblk_κ.K_lower u (Lp.memLp u)
    rw [add_zero, div_one] at hKlow
    have hθ_ge : θ_lo ≤ vartheta κ 0 := by
      unfold vartheta
      have hell_ge : log 2 ≤ ell κ := by
        unfold ell
        have hlog2_le1 : log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith [le_max_right (log (1 / κ)) 0]
      have hsq : (S.lamC / 2) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ_min_pos.le hκ_ge 2
      have hprod : (S.lamC / 2) ^ 2 * log 2 ≤ κ ^ 2 * ell κ :=
        mul_le_mul hsq hell_ge (Real.log_nonneg (by norm_num)) (sq_nonneg κ)
      simp only [zero_add]
      exact min_le_min le_rfl hprod
    have hθ_le1 : θ_lo ≤ 1 := min_le_left _ _
    have hip_u_le : S.ip S.u u ^ 2 ≤ S.ip u u := by
      have hnorm_pos : 0 < S.P.normSqφ := by
        unfold Profile.normSqφ
        have h1 : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 := by
          rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
            ← setIntegral_congr_set Ioo_ae_eq_Icc]
          have hmid : (S.P.lo + S.P.hi) / 2 ∈ Ioo S.P.lo S.P.hi := ⟨by linarith, by linarith⟩
          exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
            (Eventually.of_forall fun y => sq_nonneg (S.P.φ y))
            (((hφ_cont.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)).mpr (by
              exact ((isOpen_ne.preimage (hφ_cont.pow 2)).inter isOpen_Ioo).measure_pos volume
                ⟨(S.P.lo + S.P.hi) / 2, (sq_pos_of_pos (hP.φ_pos _ hmid)).ne', hmid⟩)
        linarith
      have hu_L2 : S.L2 S.u := by
        have hφ_L2 : S.L2 S.P.φ := WaveKernel.L2_const_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd
        have heq_u : S.u = fun y => (√S.P.normSqφ)⁻¹ * S.P.φ y := funext fun y => by unfold Shear.u; ring
        rw [heq_u]; exact WaveKernel.L2_smul _ hφ_L2
      have hu_ip : S.ip S.u S.u = 1 := by
        unfold Shear.ip Shear.u Profile.normSqφ at *
        have hIpos : 0 < ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2 := by linarith
        have heq : (fun y => S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2) *
            (S.P.φ y / √(2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2))) =
            fun y => (2 * ∫ t in S.P.lo..S.P.hi, S.P.φ t ^ 2)⁻¹ * S.P.φ y ^ 2 := funext fun y => by
          rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt hnorm_pos.le]; ring
        rw [heq, intervalIntegral.integral_const_mul]; field_simp [hnorm_pos.ne', hIpos.ne']
      have hcs := WaveKernel.ip_cauchy_schwarz hab hu_L2 (Lp.memLp u)
      rw [hu_ip, Real.sqrt_one, one_mul] at hcs
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs, Real.sq_sqrt (WaveKernel.ip_nonneg hab _)] at hsq
    have hK_ip : c_unif * S.ip u u ≤ S.ip u (S.opK κ 0 u) := by
      have hc_le : c_unif ≤ c_K := min_le_left _ _
      have h1 : θ_lo * S.ip u u ≤ vartheta κ 0 * S.ip S.u u ^ 2 + (S.ip u u - S.ip S.u u ^ 2) := by
        nlinarith [sq_nonneg (S.ip S.u u)]
      have h2 : c_K * S.ip u u ≤ c * (vartheta κ 0 * S.ip S.u u ^ 2 + (S.ip u u - S.ip S.u u ^ 2)) := by
        dsimp only [c_K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hS.c_pos.le
      exact (mul_le_mul_of_nonneg_right hc_le (WaveKernel.ip_nonneg hab _)).trans (h2.trans hKlow)
    rw [ip_self_eq_two_norm_sq hab, ← WaveKernel.ip_congr_ae_right hab (hK_coe u),
      ip_eq_two_inner hab, real_inner_comm] at hK_ip
    linarith
  -- Construct RHS `s1, s2 : ModeH S.P` for `s₁(y) = φ(y) g₁(y) / κ`, `s₂(y) = φ(y) g₂(y) / κ`
  have hg1_cont0 : ContinuousOn g₁ S.P.Eplus :=
    ((hg_cd_all 0).1.continuousOn).mono (by rw [WaveCosine.profile_E_eq_union hlo]; exact subset_union_right)
  have hg2_cont0 : ContinuousOn g₂ S.P.Eplus :=
    ((hg_cd_all 0).2.continuousOn).mono (by rw [WaveCosine.profile_E_eq_union hlo]; exact subset_union_right)
  obtain ⟨M0_1, hM0_1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg1_cont0
  obtain ⟨M0_2, hM0_2⟩ := isCompact_Icc.exists_bound_of_continuousOn hg2_cont0
  have hs1_L2 : S.L2 (fun y => S.P.φ y * g₁ y / κ) := by
    have h1 : S.L2 g₁ := WaveKernel.L2_const_bdd
      (hg1_cont0.aestronglyMeasurable measurableSet_Icc)
      (fun y hy => by have := hM0_1 y hy; rwa [Real.norm_eq_abs] at this)
    have heq : (fun y => S.P.φ y * g₁ y / κ) = fun y => κ⁻¹ * (S.P.φ y * g₁ y) := funext fun y => by ring
    rw [heq]
    exact WaveKernel.L2_smul κ⁻¹ (WaveKernel.L2_mul_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd h1)
  have hs2_L2 : S.L2 (fun y => S.P.φ y * g₂ y / κ) := by
    have h2 : S.L2 g₂ := WaveKernel.L2_const_bdd
      (hg2_cont0.aestronglyMeasurable measurableSet_Icc)
      (fun y hy => by have := hM0_2 y hy; rwa [Real.norm_eq_abs] at this)
    have heq : (fun y => S.P.φ y * g₂ y / κ) = fun y => κ⁻¹ * (S.P.φ y * g₂ y) := funext fun y => by ring
    rw [heq]
    exact WaveKernel.L2_smul κ⁻¹ (WaveKernel.L2_mul_bdd hφ_cont.measurable.aestronglyMeasurable hφ_bdd h2)
  set s₁ : ModeH S.P := hs1_L2.toLp (fun y => S.P.φ y * g₁ y / κ)
  set s₂ : ModeH S.P := hs2_L2.toLp (fun y => S.P.φ y * g₂ y / κ)
  -- Norm bound on `s₁, s₂` for ANY `Mg ≥ 0` bounding `|g₁|, |g₂|` on `E`
  have hs_norm_le : ∀ {Mg : ℝ}, 0 ≤ Mg →
      (∀ y ∈ S.P.E, |g₁ y| ≤ Mg ∧ |g₂ y| ≤ Mg) →
      ‖s₁‖ ≤ C_s * Mg ∧ ‖s₂‖ ≤ C_s * Mg := by
    intro Mg hMg hgb
    have hone : ∀ (g : ℝ → ℝ) (hsL2 : S.L2 (fun y => S.P.φ y * g y / κ)),
        (∀ y ∈ S.P.E, |g y| ≤ Mg) → ‖hsL2.toLp (fun y => S.P.φ y * g y / κ)‖ ≤ C_s * Mg := by
      intro g hsL2 hgb1
      have hsq : 2 * ‖hsL2.toLp (fun y => S.P.φ y * g y / κ)‖ ^ 2 ≤ 2 * (C_s * Mg) ^ 2 := by
        rw [← ip_self_eq_two_norm_sq hab,
          WaveKernel.ip_congr_ae_left hab (MemLp.coeFn_toLp hsL2),
          WaveKernel.ip_congr_ae_right hab (MemLp.coeFn_toLp hsL2)]
        unfold Shear.ip
        rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
        have hpw : ∀ y ∈ S.P.Eplus, (S.P.φ y * g y / κ) * (S.P.φ y * g y / κ) ≤ (Cφ * Mg / (S.lamC / 2)) ^ 2 := fun y hy => by
          have hyE : y ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy
          have h1 : |S.P.φ y * g y / κ| ≤ Cφ * Mg / (S.lamC / 2) := by
            rw [abs_div, abs_mul, abs_of_pos hκ_pos]
            exact div_le_div₀ (by positivity) (mul_le_mul (hφ_bdd y hy) (hgb1 y hyE) (abs_nonneg _) hCφ.le) hκ_min_pos hκ_ge
          have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs, sq] at hsq1
        have hint : IntegrableOn (fun y => (S.P.φ y * g y / κ) * (S.P.φ y * g y / κ)) S.P.Eplus :=
          hsL2.integrable_mul hsL2
        have hle := setIntegral_mono_on hint (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpw
        rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
        dsimp only [Profile.Eplus] at hle
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle
        have hCeq : 2 * (C_s * Mg) ^ 2 = 2 * ((S.P.hi - S.P.lo) * (Cφ * Mg / (S.lamC / 2)) ^ 2) := by
          dsimp only [C_s]
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]; ring
        rw [hCeq]; linarith
      nlinarith [norm_nonneg (hsL2.toLp (fun y => S.P.φ y * g y / κ)), mul_nonneg hC_s_nn hMg]
    exact ⟨hone g₁ hs1_L2 (fun y hy => (hgb y hy).1), hone g₂ hs2_L2 (fun y hy => (hgb y hy).2)⟩
  -- Solve `(eLp, fLp)` in `ModeH S.P` (split `k = 1` resonant vs `k ≥ 2` coercive)
  set fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
  have hsol_Lp : ∃ eLp fLp : ModeH S.P,
      γ • eLp - K fLp = s₁ ∧ γ • fLp + D eLp = s₂ ∧
      (∀ {Mg : ℝ}, 0 ≤ Mg → (∀ y ∈ S.P.E, |g₁ y| ≤ Mg ∧ |g₂ y| ≤ Mg) →
        ‖eLp‖ ≤ C_L2 * fac * Mg ∧ ‖fLp‖ ≤ C_L2 * fac * Mg) := by
    by_cases hk1 : k = 1
    · subst hk1
      have hκ_eq1 : κ = lamf := by dsimp only [κ]; simp
      have hγ_eq1 : γ = (j : ℝ) * μ := by dsimp only [γ]; simp
      set wLp : ModeH S.P := μ • hcr.q_L2.toLp q
      set PLp : ModeH S.P := hcr.P_L2.toLp Pv
      have hDw : D wLp = -(μ ^ 2) • PLp := by
        apply Lp.ext
        have h1 : (D wLp : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => μ * S.opD lamf 0 q y := by
          have hae := hD_coe wLp
          rw [hκ_eq1] at hae
          have hw_ae : (wLp : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => μ * q y :=
            (Lp.coeFn_smul μ (hcr.q_L2.toLp q)).trans
              ((MemLp.coeFn_toLp hcr.q_L2).mono fun y hy => by simp [Pi.smul_apply, smul_eq_mul, hy])
          have hD_congr : S.opD lamf 0 wLp =ᵐ[volume.restrict S.P.Eplus] S.opD lamf 0 (fun y => μ * q y) := by
            filter_upwards [hw_ae] with y hy
            unfold Shear.opD Shear.Gev
            rw [hy, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
              intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
            congr 2; refine integral_congr_ae ?_; filter_upwards [hw_ae] with t ht; rw [ht]
          exact hae.trans (hD_congr.trans (Eventually.of_forall fun y => WaveKernel.opD_smul S lamf 0 μ q y))
        have h2 : ((-(μ ^ 2) • PLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => -(μ ^ 2) * Pv y :=
          (Lp.coeFn_smul (-(μ ^ 2)) PLp).trans
            ((MemLp.coeFn_toLp hcr.P_L2).mono fun y hy => by
              dsimp only [PLp]; simp only [Pi.smul_apply, smul_eq_mul, hy])
        refine Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans ?_ h2.symm)
        filter_upwards [hcr.eqD] with y hy
        rw [hy]; ring
      have hKP : K PLp = wLp := by
        apply Lp.ext
        have h1 : (K PLp : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opK lamf 0 Pv := by
          have hae := hK_coe PLp
          rw [hκ_eq1] at hae
          have hP_ae := MemLp.coeFn_toLp hcr.P_L2
          refine hae.trans ?_
          filter_upwards [hP_ae] with y hy
          unfold Shear.opK Shear.God
          rw [hy, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
            intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
          congr 2; refine integral_congr_ae ?_; filter_upwards [hP_ae] with t ht; rw [ht]
        have h2 : (wLp : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => μ * q y :=
          (Lp.coeFn_smul μ (hcr.q_L2.toLp q)).trans
            ((MemLp.coeFn_toLp hcr.q_L2).mono fun y hy => by simp only [Pi.smul_apply, smul_eq_mul, hy])
        exact Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans hcr.eqK h2.symm)
      have hwP : ⟪wLp, PLp⟫_ℝ = 1 / 2 := by
        have h1 : S.ip q (S.opD lamf 0 q) = -μ * S.ip q Pv := by
          rw [WaveKernel.ip_congr_ae_right hab hcr.eqD, WaveKernel.ip_smul_right]
        have hqP : μ * S.ip q Pv = 1 := by linarith [hcr.norm]
        have hip : S.ip wLp PLp = 1 := by
          have hw_ae : (wLp : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => μ * q y :=
            (Lp.coeFn_smul μ (hcr.q_L2.toLp q)).trans
              ((MemLp.coeFn_toLp hcr.q_L2).mono fun y hy => by simp [Pi.smul_apply, smul_eq_mul, hy])
          rw [WaveKernel.ip_congr_ae_left hab hw_ae, WaveKernel.ip_congr_ae_right hab (MemLp.coeFn_toLp hcr.P_L2),
            WaveKernel.ip_smul_left]; exact hqP
        rw [ip_eq_two_inner hab] at hip; linarith
      have hDperp : ∀ u : ModeH S.P, ⟪u, PLp⟫_ℝ = 0 → c_unif * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ := fun u huP => by
        have hip0 : S.ip u Pv = 0 := by
          rw [← WaveKernel.ip_congr_ae_right hab (MemLp.coeFn_toLp hcr.P_L2), ip_eq_two_inner hab, huP, mul_zero]
        have h1 := ((hcomp lamf 0 μ q Pv hlam_pos le_rfl hcr).1 u (Lp.memLp u) hip0).1
        rw [add_zero, mul_one] at h1
        have hc_le : c_unif ≤ c_comp := le_trans (min_le_right _ _) (min_le_left _ _)
        have h2 : c_unif * S.ip u u ≤ S.ip u (S.opD κ 0 u) := by
          rw [hκ_eq1]; exact (mul_le_mul_of_nonneg_right hc_le (WaveKernel.ip_nonneg hab _)).trans h1
        rw [ip_self_eq_two_norm_sq hab, ← WaveKernel.ip_congr_ae_right hab (hD_coe u),
          ip_eq_two_inner hab, real_inner_comm] at h2
        linarith
      -- Bound `‖wLp‖ ^ 2 ≤ C_w_sq` via `‖wLp‖ = ‖K PLp‖ ≤ M_K_op * ‖PLp‖` and `c_unif * ‖PLp‖² ≤ ⟪K PLp, PLp⟫ = 1/2`
      have hw_norm_sq : ‖wLp‖ ^ 2 ≤ C_w_sq := by
        have hP_sq : ‖PLp‖ ^ 2 ≤ (2 * c_unif)⁻¹ := by
          have h1 := hK_coerc PLp
          rw [hKP, hwP] at h1
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
          linarith
        have hK_norm : ‖K PLp‖ ^ 2 ≤ M_K_op ^ 2 * ‖PLp‖ ^ 2 := by
          have h1 := hK_norm_le PLp
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [mul_pow] at hsq
        rw [← hKP]
        exact hK_norm.trans ((mul_le_mul_of_nonneg_left hP_sq (sq_nonneg _)).trans
          (by dsimp only [C_w_sq]; rw [div_eq_mul_inv]))
      obtain ⟨eLp, fLp, heq1, heq2, he_n, hf_n⟩ := WaveInvert.solve_resonant_pair
        hc_unif hμ_pos hj hD_sym hK_sym hK_coerc hDw hKP hwP hDperp s₁ s₂
      rw [← hγ_eq1] at heq1 heq2
      refine ⟨eLp, fLp, heq1, heq2, fun {Mg} hMg hgb => ?_⟩
      obtain ⟨hs1_le, hs2_le⟩ := hs_norm_le hMg hgb
      have hfac_eq : fac = (L ^ 12) ^ 2 := by dsimp only [fac]; simp
      have hμ_inv_sq : μ ^ 2 = fac⁻¹ := by dsimp only [μ]; rw [hfac_eq, inv_pow]
      have hfac1 : 1 ≤ fac := by rw [hfac_eq]; exact one_le_pow₀ (one_le_pow₀ hL1)
      have hjμ_le1 : (j : ℝ) * μ ≤ 1 := by rwa [← hγ_eq1]
      have he_le : ‖eLp‖ ≤ C_e_fac * fac * Mg := by
        have h1 : 2 * ‖wLp‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c_unif⁻¹ ≤
            (2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c_unif⁻¹) * fac := by
          have hdiv_eq : 2 * ‖wLp‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) =
              (2 * ‖wLp‖ ^ 2 / ((j : ℝ) ^ 2 - 1)) * fac := by
            rw [hμ_inv_sq]; field_simp [hj2_pos.ne', (by positivity : fac ≠ 0)]
          rw [hdiv_eq, add_mul]
          have hfirst : 2 * ‖wLp‖ ^ 2 / ((j : ℝ) ^ 2 - 1) ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) := by gcongr
          have hsec : c_unif⁻¹ ≤ c_unif⁻¹ * fac := by nlinarith [inv_pos.mpr hc_unif]
          nlinarith [mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ fac)]
        have h2 : ‖s₂‖ + (j : ℝ) * μ * c_unif⁻¹ * ‖s₁‖ ≤ (1 + c_unif⁻¹) * C_s * Mg := by
          have hjm : (j : ℝ) * μ * c_unif⁻¹ * ‖s₁‖ ≤ 1 * c_unif⁻¹ * (C_s * Mg) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hjμ_le1 (inv_nonneg.mpr hc_unif.le)) hs1_le
              (norm_nonneg _) (by positivity)
          linarith
        exact he_n.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by
          dsimp only [C_e_fac]; ring_nf; exact le_rfl))
      have hf_le : ‖fLp‖ ≤ C_L2 * fac * Mg := by
        have h1 : (j : ℝ) * μ * ‖eLp‖ + ‖s₁‖ ≤ (C_e_fac + C_s) * fac * Mg := by
          have ha : (j : ℝ) * μ * ‖eLp‖ ≤ 1 * (C_e_fac * fac * Mg) :=
            mul_le_mul hjμ_le1 he_le (norm_nonneg _) zero_le_one
          have hb : ‖s₁‖ ≤ C_s * fac * Mg := hs1_le.trans (by
            rw [show C_s * fac * Mg = fac * (C_s * Mg) by ring]
            exact le_mul_of_one_le_left (mul_nonneg hC_s_nn hMg) hfac1)
          linarith only [ha, hb]
        calc ‖fLp‖ ≤ c_unif⁻¹ * ((j : ℝ) * μ * ‖eLp‖ + ‖s₁‖) := hf_n
          _ ≤ c_unif⁻¹ * ((C_e_fac + C_s) * fac * Mg) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_unif.le)
          _ = (c_unif⁻¹ * (C_e_fac + C_s)) * (fac * Mg) := by ring
          _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_right C_e_fac _) (mul_nonneg (by positivity) hMg)
          _ = C_L2 * fac * Mg := by ring
      have hfac_nn : 0 ≤ fac := le_trans zero_le_one hfac1
      exact ⟨calc ‖eLp‖ ≤ C_e_fac * fac * Mg := he_le
        _ = C_e_fac * (fac * Mg) := by ring
        _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_left C_e_fac _) (mul_nonneg hfac_nn hMg)
        _ = C_L2 * fac * Mg := by ring, hf_le⟩
    · have hk2 : 2 ≤ k := by omega
      have hlam_34 : 3 / 4 * S.lamC < lamf := hlam_gt L lamf q Pv (le_trans (le_max_left _ _) hL) hcr hlam_lo hlam_hi
      have hκ_lo32 : 3 / 2 * S.lamC ≤ κ := by
        dsimp only [κ]
        have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith only [hlam_34, hk2_r, hlamC]
      have hκ_hi_k : κ ≤ (k : ℝ) * S.lamC := mul_le_mul_of_nonneg_left hlam_hi.le hk_pos.le
      have hD_coerc : ∀ u : ModeH S.P, c_unif * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ := fun u => by
        have h1 := hD_hi hk2 κ hκ_lo32 hκ_hi_k u (Lp.memLp u)
        have hc_le : c_unif ≤ c_hi := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 : c_unif * S.ip u u ≤ S.ip u (S.opD κ 0 u) :=
          (mul_le_mul_of_nonneg_right hc_le (WaveKernel.ip_nonneg hab _)).trans h1
        rw [ip_self_eq_two_norm_sq hab, ← WaveKernel.ip_congr_ae_right hab (hD_coe u),
          ip_eq_two_inner hab, real_inner_comm] at h2
        linarith
      obtain ⟨eLp, fLp, heq1, heq2, he_n, hf_n⟩ := WaveInvert.solve_coercive_pair
        hc_unif hγ_pos.le hD_sym hD_coerc hK_sym hK_coerc s₁ s₂
      refine ⟨eLp, fLp, heq1, heq2, fun {Mg} hMg hgb => ?_⟩
      obtain ⟨hs1_le, hs2_le⟩ := hs_norm_le hMg hgb
      have hfac_eq : fac = 1 := by dsimp only [fac]; simp [hk1]
      have he_le : ‖eLp‖ ≤ C_e_fac * fac * Mg := by
        have h1 : c_unif⁻¹ ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c_unif⁻¹ := by
          have : 0 ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) := by positivity
          linarith
        have h2 : ‖s₂‖ + γ * c_unif⁻¹ * ‖s₁‖ ≤ (1 + c_unif⁻¹) * C_s * Mg := by
          have hga : γ * c_unif⁻¹ * ‖s₁‖ ≤ 1 * c_unif⁻¹ * (C_s * Mg) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hγ_le1 (inv_nonneg.mpr hc_unif.le)) hs1_le
              (norm_nonneg _) (by positivity)
          linarith only [hs2_le, hga]
        rw [hfac_eq, mul_one]
        exact he_n.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by
          dsimp only [C_e_fac]; ring_nf; exact le_rfl))
      have hf_le : ‖fLp‖ ≤ C_L2 * fac * Mg := by
        have h1 : γ * ‖eLp‖ + ‖s₁‖ ≤ (C_e_fac + C_s) * fac * Mg := by
          have ha : γ * ‖eLp‖ ≤ 1 * (C_e_fac * fac * Mg) :=
            mul_le_mul hγ_le1 he_le (norm_nonneg _) zero_le_one
          have hb : ‖s₁‖ ≤ C_s * fac * Mg := by rw [hfac_eq, mul_one]; exact hs1_le
          linarith only [ha, hb]
        calc ‖fLp‖ ≤ c_unif⁻¹ * (γ * ‖eLp‖ + ‖s₁‖) := hf_n
          _ ≤ c_unif⁻¹ * ((C_e_fac + C_s) * fac * Mg) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_unif.le)
          _ = (c_unif⁻¹ * (C_e_fac + C_s)) * (fac * Mg) := by ring
          _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_right C_e_fac _) (by rw [hfac_eq, one_mul]; exact hMg)
          _ = C_L2 * fac * Mg := by ring
      have hfacMg : 0 ≤ fac * Mg := by rw [hfac_eq, one_mul]; exact hMg
      exact ⟨calc ‖eLp‖ ≤ C_e_fac * fac * Mg := he_le
        _ = C_e_fac * (fac * Mg) := by ring
        _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_left C_e_fac _) hfacMg
        _ = C_L2 * fac * Mg := by ring, hf_le⟩
  obtain ⟨eLp, fLp, heq1_Lp, heq2_Lp, hLp_norm⟩ := hsol_Lp
  -- Unpack a.e. equations on `E₊` and define `A = modeA`, `B = modeB`
  have heq1_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus), γ * eLp y - S.opK κ 0 fLp y = S.P.φ y * g₁ y / κ := by
    have hL : ((γ • eLp - K fLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
        fun y => γ * eLp y - S.opK κ 0 fLp y := by
      filter_upwards [Lp.coeFn_sub (γ • eLp) (K fLp), Lp.coeFn_smul γ eLp, hK_coe fLp] with y hsub hsm hK
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hK]
    have hR : (s₁ : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => S.P.φ y * g₁ y / κ := MemLp.coeFn_toLp hs1_L2
    exact hL.symm.trans ((by rw [heq1_Lp] : ((γ • eLp - K fLp : ModeH S.P) : ℝ → ℝ) = (s₁ : ℝ → ℝ)) ▸ hR)
  have heq2_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus), γ * fLp y + S.opD κ 0 eLp y = S.P.φ y * g₂ y / κ := by
    have hL : ((γ • fLp + D eLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
        fun y => γ * fLp y + S.opD κ 0 eLp y := by
      filter_upwards [Lp.coeFn_add (γ • fLp) (D eLp), Lp.coeFn_smul γ fLp, hD_coe eLp] with y hadd hsm hD
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hD]
    have hR : (s₂ : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] fun y => S.P.φ y * g₂ y / κ := MemLp.coeFn_toLp hs2_L2
    exact hL.symm.trans ((by rw [heq2_Lp] : ((γ • fLp + D eLp : ModeH S.P) : ℝ → ℝ) = (s₂ : ℝ → ℝ)) ▸ hR)
  have hU_pos : ∀ y ∈ S.P.Eplus, 0 < S.U y := fun y hy => lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
  obtain ⟨hφA, hφB, hAB_unw⟩ := modeAB_solves hlo hab hU_pos hγ_pos heq1_ae heq2_ae
  set A : ℝ → ℝ := modeA S κ γ eLp fLp g₁ g₂
  set B : ℝ → ℝ := modeB S κ γ eLp fLp g₁ g₂
  have hAB_par := fun y => modeA_odd_modeB_even hU_odd (κ := κ) (γ := γ) (e := eLp) (f := fLp) hg1_odd hg2_even y
  -- Verify `A, B` are `L²` on `S.P.E` (from `m = 0` continuity on `S.P.E` via `hCmode_prop 0`)
  have hMg3_ex : ∃ Mg3 : ℝ, 0 ≤ Mg3 ∧ ∀ i ≤ 3, ∀ y ∈ S.P.E,
      |iteratedDerivWithin i g₁ S.P.E y| ≤ Mg3 ∧ |iteratedDerivWithin i g₂ S.P.E y| ≤ Mg3 := by
    have hE_comp : IsCompact S.P.E := by
      rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
    have hbdd_i : ∀ i : ℕ, i ≤ 3 → ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y ∈ S.P.E,
        |iteratedDerivWithin i g₁ S.P.E y| ≤ Mi ∧ |iteratedDerivWithin i g₂ S.P.E y| ≤ Mi := fun i hi => by
      have hc1 : ContinuousOn (iteratedDerivWithin i g₁ S.P.E) S.P.E :=
        ((hg_cd_all 3).1.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) (WaveZ1.uniqueDiffOn_profile_E hlo hlt))
      have hc2 : ContinuousOn (iteratedDerivWithin i g₂ S.P.E) S.P.E :=
        ((hg_cd_all 3).2.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) (WaveZ1.uniqueDiffOn_profile_E hlo hlt))
      obtain ⟨M1, hM1⟩ := hE_comp.exists_bound_of_continuousOn hc1
      obtain ⟨M2, hM2⟩ := hE_comp.exists_bound_of_continuousOn hc2
      exact ⟨max 0 (max M1 M2), le_max_left _ _, fun y hy =>
        ⟨by have := hM1 y hy; rw [Real.norm_eq_abs] at this; exact this.trans ((le_max_left _ _).trans (le_max_right _ _)),
         by have := hM2 y hy; rw [Real.norm_eq_abs] at this; exact this.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
    choose Mi hMi_nn hMi_le using hbdd_i
    refine ⟨∑ i ∈ Finset.range 4, if hi : i ≤ 3 then Mi i hi else 0,
      Finset.sum_nonneg fun i _ => by split_ifs with hi; exact hMi_nn i hi; exact le_rfl, fun i hi y hy => ?_⟩
    have hle_sum : Mi i hi ≤ ∑ l ∈ Finset.range 4, if hl : l ≤ 3 then Mi l hl else 0 := by
      have := Finset.single_le_sum (s := Finset.range 4) (a := i)
        (f := fun l => if hl : l ≤ 3 then Mi l hl else 0)
        (fun l _ => by split_ifs with hl; exact hMi_nn l hl; exact le_rfl)
        (Finset.mem_range.mpr (by omega))
      simpa [hi] using this
    exact ⟨(hMi_le i hi y hy).1.trans hle_sum, (hMi_le i hi y hy).2.trans hle_sum⟩
  obtain ⟨Mg3, hMg3_nn, hMg3_le⟩ := hMg3_ex
  have hLp_n0 := hLp_norm hMg3_nn (fun y hy => by simpa [iteratedDerivWithin_zero] using hMg3_le 0 (Nat.zero_le 3) y hy)
  have hAB_cd0 := hCmode_prop 0 L lamf κ γ hL hlam_lo hlam_hi rfl rfl eLp fLp g₁ g₂ Mg3 hMg3_nn
    (Lp.memLp eLp) (Lp.memLp fLp) hg1_odd hg2_even (hg_cd_all 3).1 (hg_cd_all 3).2 hMg3_le hφA hφB
    (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_n0.1 2) (by norm_num))
    (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_n0.2 2) (by norm_num))
  have hA_L2_E : MemLp A 2 (volume.restrict S.P.E) := by
    have hE_meas : MeasurableSet S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc
    have : IsFiniteMeasure (volume.restrict S.P.E) := ⟨by
      rw [Measure.restrict_apply_univ, WaveCosine.profile_E_eq_union hlo]
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
    refine MemLp.of_bound (hAB_cd0.1.continuousOn.aestronglyMeasurable hE_meas) (Cmode 0 * fac * Mg3) ?_
    filter_upwards [ae_restrict_mem hE_meas] with y hy
    rw [Real.norm_eq_abs]; have h := (hAB_cd0.2.2.1 0 le_rfl y hy).1; rwa [iteratedDerivWithin_zero] at h
  have hB_L2_E : MemLp B 2 (volume.restrict S.P.E) := by
    have hE_meas : MeasurableSet S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc
    have : IsFiniteMeasure (volume.restrict S.P.E) := ⟨by
      rw [Measure.restrict_apply_univ, WaveCosine.profile_E_eq_union hlo]
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
    refine MemLp.of_bound (hAB_cd0.2.1.continuousOn.aestronglyMeasurable hE_meas) (Cmode 0 * fac * Mg3) ?_
    filter_upwards [ae_restrict_mem hE_meas] with y hy
    rw [Real.norm_eq_abs]; have h := (hAB_cd0.2.2.1 0 le_rfl y hy).2; rwa [iteratedDerivWithin_zero] at h
  refine ⟨A, B, fun y => (hAB_par y).1, fun y => (hAB_par y).2, ?_, ?_⟩
  · -- Pointwise PDE `(j * lamf * μ) * modeFun k A B - flatL (modeFun k A B) = modeFun k g₁ g₂`
    intro a ha
    have hfl := flatL_modeFun_strip ϱ hS hlam_pos hk (fun y => (hAB_par y).1) (fun y => (hAB_par y).2)
      hA_L2_E hB_L2_E ha
    have hunw := hAB_unw a.2 ha
    rw [hfl]
    dsimp only [modeFun]
    have hκγ : κ * γ = (j : ℝ) * (lamf * μ) := by dsimp only [κ, γ]; field_simp [hk_pos.ne']
    have h1 : (j : ℝ) * (lamf * μ) * A a.2 - κ * (S.U a.2 * B a.2 -
        Real.sign a.2 * S.God κ (fun t => S.P.φ t * (S.P.φ t * B t)) |a.2|) = g₁ a.2 := by
      have hmul := congrArg (κ * ·) hunw.1
      rw [mul_div_cancel₀ _ hκ_pos.ne'] at hmul
      linear_combination hmul - A a.2 * hκγ
    have h2 : (j : ℝ) * (lamf * μ) * B a.2 - κ * (-S.U a.2 * A a.2 +
        S.Gev κ (fun t => S.P.φ t * (S.P.φ t * A t)) |a.2|) = g₂ a.2 := by
      have hmul := congrArg (κ * ·) hunw.2
      rw [mul_div_cancel₀ _ hκ_pos.ne'] at hmul
      linear_combination hmul - B a.2 * hκγ
    change (j : ℝ) * (lamf * μ) * (-(cos ((k : ℝ) * a.1) * A a.2) + sin ((k : ℝ) * a.1) * B a.2) -
      (-(cos ((k : ℝ) * a.1) * (κ * (S.U a.2 * B a.2 -
          Real.sign a.2 * S.God κ (fun t => S.P.φ t * (S.P.φ t * B t)) |a.2|))) +
        sin ((k : ℝ) * a.1) * (κ * (-S.U a.2 * A a.2 +
          S.Gev κ (fun t => S.P.φ t * (S.P.φ t * A t)) |a.2|))) =
      -(cos ((k : ℝ) * a.1) * g₁ a.2) + sin ((k : ℝ) * a.1) * g₂ a.2
    linear_combination -cos ((k : ℝ) * a.1) * h1 + sin ((k : ℝ) * a.1) * h2
  · -- Quantitative `C^m` bounds for ALL `m` and `Mg`!
    intro m Mg hMg hg_bdd
    have hLp_nm := hLp_norm hMg (fun y hy => by
      simpa [iteratedDerivWithin_zero] using hg_bdd 0 (Nat.zero_le (m + 3)) y hy)
    exact hCmode_prop m L lamf κ γ hL hlam_lo hlam_hi rfl rfl eLp fLp g₁ g₂ Mg hMg
      (Lp.memLp eLp) (Lp.memLp fLp) hg1_odd hg2_even (hg_cd_all (m + 3)).1 (hg_cd_all (m + 3)).2
      hg_bdd hφA hφB
      (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_nm.1 2) (by norm_num))
      (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_nm.2 2) (by norm_num))

/-! ### Part 5c: Square-torus mode-`k` solver (`solve_mode_torus`) -/

private lemma periodicExt_eq_of_mem_radius {f : ℝ → ℝ} {r : ℝ} (hr : r < π)
    (hsupp : ∀ y, r ≤ |y| → f y = 0) {y : ℝ} (hy : y ∈ Icc (-π) π) :
    WaveFourier.periodicExt f y = f y := by
  unfold WaveFourier.periodicExt
  by_cases hy_neg : y = -π
  · subst hy_neg
    have h1 : toIocMod Real.two_pi_pos (-π) (-π) = π := by
      have h : toIocMod Real.two_pi_pos (-π) π = π :=
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have hper : toIocMod Real.two_pi_pos (-π) (-π) = toIocMod Real.two_pi_pos (-π) (-π + 2 * π) :=
        (toIocMod_add_right Real.two_pi_pos (-π) (-π)).symm
      rw [hper, show -π + 2 * π = π by ring, h]
    rw [h1, hsupp π (by rw [abs_of_pos pi_pos]; linarith),
      hsupp (-π) (by rw [abs_neg, abs_of_pos pi_pos]; linarith)]
  · have hy_ioc : y ∈ Ioc (-π) (-π + 2 * π) :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hy_neg), by linarith [hy.2]⟩
    rw [(toIocMod_eq_self Real.two_pi_pos).mpr hy_ioc]

private lemma contDiff_periodicExt_radius {f : ℝ → ℝ} {m : ℕ} {r M : ℝ}
    (hr0 : 0 < r) (hr : r < π)
    (hf : ContDiff ℝ m f) (hsupp : ∀ y, r ≤ |y| → f y = 0)
    (hM : 0 ≤ M) (hbdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) :
    ContDiff ℝ m (WaveFourier.periodicExt f) ∧
    ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (WaveFourier.periodicExt f) y| ≤ M := by
  have hloc : ∀ y : ℝ, ∃ k : ℤ,
      WaveFourier.periodicExt f =ᶠ[𝓝 y] (fun t => f (t - (k : ℝ) * (2 * π))) ∨
      WaveFourier.periodicExt f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    intro y
    set y₀ := toIocMod Real.two_pi_pos (-π) y
    set k := toIocDiv Real.two_pi_pos (-π) y
    have hy₀_mem : y₀ ∈ Ioc (-π) π := by
      have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      rwa [show -π + 2 * π = π by ring] at h
    have hy₀_eq : y₀ = y - (k : ℝ) * (2 * π) := by
      have h' : y₀ - y = -(k : ℝ) * (2 * π) := by simp [y₀, k, zsmul_eq_mul]
      linarith
    by_cases hmid : |y₀| < (r + π) / 2
    · refine ⟨k, Or.inl ?_⟩
      have hδ : 0 < (π - r) / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_ioc : t - (k : ℝ) * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
        rw [abs_lt] at hmid ht
        constructor <;> linarith
      have hmod : toIocMod Real.two_pi_pos (-π) t = t - (k : ℝ) * (2 * π) := by
        have h1 : t = (t - (k : ℝ) * (2 * π)) + k • (2 * π) := by simp [zsmul_eq_mul]
        conv_lhs => rw [h1]
        rw [toIocMod_add_zsmul, (toIocMod_eq_self Real.two_pi_pos).mpr ht_ioc]
      simp [WaveFourier.periodicExt, hmod]
    · refine ⟨0, Or.inr ?_⟩
      have hge : (r + π) / 2 ≤ |y₀| := not_lt.mp hmid
      have hδ : 0 < (π - r) / 4 := by linarith
      filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hmem_t : toIocMod Real.two_pi_pos (-π) t ∈ Ioc (-π) π := by
        have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) t
        rwa [show -π + 2 * π = π by ring] at h
      have hfar : r ≤ |toIocMod Real.two_pi_pos (-π) t| := by
        set t₀ := toIocMod Real.two_pi_pos (-π) t
        set m_t := toIocDiv Real.two_pi_pos (-π) t
        have ht₀_eq : t₀ = t - (m_t : ℝ) * (2 * π) := by
          have h' : t₀ - t = -(m_t : ℝ) * (2 * π) := by simp [t₀, m_t, zsmul_eq_mul]
          linarith
        have hdiff_mod : |(t₀ - y₀) + ((m_t - k : ℤ) : ℝ) * (2 * π)| < (π - r) / 4 := by
          have : (t₀ - y₀) + ((m_t - k : ℤ) : ℝ) * (2 * π) = t - y := by push_cast; linarith
          rwa [this]
        have hmk : m_t - k = -1 ∨ m_t - k = 0 ∨ m_t - k = 1 := by
          have h1 : |t₀ - y₀| ≤ 2 * π := by
            rw [abs_le]; constructor <;> linarith [hmem_t.1, hmem_t.2, hy₀_mem.1, hy₀_mem.2]
          have h2 : |((m_t - k : ℤ) : ℝ)| * (2 * π) ≤ 2 * π + (π - r) / 4 := by
            have htri := abs_sub_abs_le_abs_add (((m_t - k : ℤ) : ℝ) * (2 * π)) (t₀ - y₀)
            rw [add_comm, abs_mul, abs_of_pos Real.two_pi_pos] at htri
            linarith
          have h3 : |(m_t - k : ℤ)| < 2 := by
            have : (|((m_t - k : ℤ) : ℝ)|) < 2 := by nlinarith [pi_pos, hr0]
            exact_mod_cast this
          rw [abs_lt] at h3; omega
        rw [abs_lt] at hdiff_mod
        rcases hmk with hmk | hmk | hmk
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          have : π - (π - r) / 4 < t₀ := by linarith [hy₀_mem.1]
          rw [abs_of_pos (by linarith)]; linarith
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          rcases le_or_gt 0 y₀ with hy | hy
          · rw [abs_of_nonneg hy] at hge
            rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg hy] at hge
            rw [abs_of_neg (by linarith)]; linarith
        · rw [hmk] at hdiff_mod; push_cast at hdiff_mod
          have : t₀ < -π + (π - r) / 4 := by linarith [hy₀_mem.2]
          rw [abs_of_neg (by linarith)]; linarith
      exact hsupp _ hfar
  have hcd : ContDiff ℝ m (WaveFourier.periodicExt f) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨k, hk | hk⟩ := hloc y
    · exact (hf.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hk
    · exact contDiffAt_const.congr_of_eventuallyEq hk
  refine ⟨hcd, fun j hj y => ?_⟩
  obtain ⟨k, hk | hk⟩ := hloc y
  · have heq := hk.iteratedDeriv j
    rw [heq.self_of_nhds,
      show (fun t : ℝ => f (t - (k : ℝ) * (2 * π))) = fun t => f (t + -((k : ℝ) * (2 * π))) by
        funext t; rw [sub_eq_add_neg],
      iteratedDeriv_comp_add_const]
    exact hbdd j hj _
  · have heq := hk.iteratedDeriv j
    rw [heq.self_of_nhds, show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
      iteratedDeriv_const_zero, abs_zero]
    exact hM

private lemma gkerT_le_gkerT_one {κ v : ℝ} (hκ : 1 ≤ κ) (hne : ∀ n : ℤ, v + 2 * π * n ≠ 0) :
    gkerT κ v ≤ gkerT 1 v := by
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  exact (WaveKernel.gkerT_summable hκ0 hne).tsum_le_tsum
    (fun n => WaveKernel.gker_anti one_pos (hne n) hκ0 (hne n)
      (by have : 1 ≤ κ ^ 2 := one_le_pow₀ hκ; nlinarith [sq_nonneg (v + 2 * π * n)]))
    (WaveKernel.gkerT_summable one_pos hne)

private lemma torus_gkerT_ev_L2_bound {a κ : ℝ} (ha : 0 < a) (ha' : a < π / 4) (hκ : 1 ≤ κ) :
    ∃ MG : ℝ, 0 ≤ MG ∧ ∀ y ∈ Icc a (π - a),
      MemLp (fun y' => gkerT κ (y - y') + gkerT κ (y + y')) 2 (volume.restrict (Icc a (π - a))) ∧
      ∫ y' in a..(π - a), (gkerT κ (y - y') + gkerT κ (y + y')) ^ 2 ≤ MG ^ 2 := by
  have hab : a ≤ π - a := by linarith
  set Ctail : ℝ := 4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  have hCtail_nn : 0 ≤ Ctail := by
    have : 0 ≤ ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := tsum_nonneg fun _ => by positivity
    positivity
  set M1 : ℝ := 6 * WaveKernel.Cgker ^ 2 * (1 : ℝ) ^ (-(2 / 3 : ℝ)) * (π - a - a) ^ (1 / 3 : ℝ)
  set M2 : ℝ := (π - a - a) * gker 1 (2 * a) ^ 2
  set MG : ℝ := √(3 * (M1 + M2 + (π - a - a) * (2 * Ctail) ^ 2))
  have hM1_nn : 0 ≤ M1 := by
    have : 0 ≤ π - a - a := by linarith
    positivity
  have hM2_nn : 0 ≤ M2 := by
    have : 0 ≤ π - a - a := by linarith
    positivity
  have hMG_nn : 0 ≤ MG := Real.sqrt_nonneg _
  refine ⟨MG, hMG_nn, fun y hy => ?_⟩
  have hsub := WaveKernel.gker_sub_memLp one_pos le_rfl hab hy
  have hadd := WaveKernel.gker_add_memLp one_pos le_rfl ha hab hy
  have hdom : MemLp (fun y' => gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) 2
      (volume.restrict (Icc a (π - a))) := (hsub.1.add hadd.1).add (memLp_const _)
  have hae_le : ∀ᵐ y' ∂(volume.restrict (Icc a (π - a))),
      0 ≤ gkerT κ (y - y') + gkerT κ (y + y') ∧
      gkerT κ (y - y') + gkerT κ (y + y') ≤ gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail := by
    have hne : ∀ᵐ y' : ℝ, y' ≠ y := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with y' hy' hne'
    refine ⟨add_nonneg (WaveKernel.gkerT_nonneg _ _) (WaveKernel.gkerT_nonneg _ _), ?_⟩
    have hne_sub : ∀ n : ℤ, (y - y') + 2 * π * n ≠ 0 := fun n h0 => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp at h0; exact hne' (by linarith)
      · have habs : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have h1 : |y - y'| = 2 * π * |(n : ℝ)| := by
          have : y - y' = -(2 * π * (n : ℝ)) := by linarith
          rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos pi_pos]
        have h2 : |y - y'| ≤ π - 2 * a := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
        nlinarith [pi_pos, ha]
    have hne_add : ∀ n : ℤ, (y + y') + 2 * π * n ≠ 0 := fun n h0 => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp at h0; linarith [hy.1, hy'.1]
      · have habs : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have h1 : |y + y'| = 2 * π * |(n : ℝ)| := by
          have : y + y' = -(2 * π * (n : ℝ)) := by linarith
          rw [this, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos pi_pos]
        have h2 : |y + y'| ≤ 2 * π - 2 * a := by
          rw [abs_of_pos (by linarith [hy.1, hy'.1])]; linarith [hy.2, hy'.2]
        nlinarith [pi_pos, ha]
    have h1 : gkerT κ (y - y') ≤ gker 1 (y - y') + Ctail :=
      (gkerT_le_gkerT_one hκ hne_sub).trans
        (WaveKernel.gkerT_le_gker_add ha (sub_ne_zero.mpr (Ne.symm hne'))
          (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]))
    have h2 : gkerT κ (y + y') ≤ gker 1 (y + y') + Ctail :=
      (gkerT_le_gkerT_one hκ hne_add).trans
        (WaveKernel.gkerT_le_gker_add ha (by linarith [hy.1, hy'.1])
          (by rw [abs_of_pos (by linarith [hy.1, hy'.1])]; linarith [hy.2, hy'.2]))
    linarith
  have hmem : MemLp (fun y' => gkerT κ (y - y') + gkerT κ (y + y')) 2 (volume.restrict (Icc a (π - a))) := by
    refine hdom.mono' (((WaveKernel.measurable_gkerT κ).comp (measurable_const.sub measurable_id)).add
      ((WaveKernel.measurable_gkerT κ).comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
    filter_upwards [hae_le] with y' hy'
    rw [Real.norm_of_nonneg hy'.1]
    exact hy'.2
  refine ⟨hmem, ?_⟩
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hsq_dom : IntegrableOn (fun y' => 3 * (gker 1 (y - y') ^ 2 + gker 1 (y + y') ^ 2 + (2 * Ctail) ^ 2))
      (Icc a (π - a)) :=
    ((hsub.1.integrable_sq.add hadd.1.integrable_sq).add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul 3
  have hle_int : ∫ y' in Icc a (π - a), (gkerT κ (y - y') + gkerT κ (y + y')) ^ 2 ≤
      ∫ y' in Icc a (π - a), 3 * (gker 1 (y - y') ^ 2 + gker 1 (y + y') ^ 2 + (2 * Ctail) ^ 2) := by
    refine integral_mono_ae hmem.integrable_sq hsq_dom ?_
    filter_upwards [hae_le] with y' hy'
    have h1 := pow_le_pow_left₀ hy'.1 hy'.2 2
    have h2 : (gker 1 (y - y') + gker 1 (y + y') + 2 * Ctail) ^ 2 ≤
        3 * (gker 1 (y - y') ^ 2 + gker 1 (y + y') ^ 2 + (2 * Ctail) ^ 2) := by
      nlinarith [sq_nonneg (gker 1 (y - y') - gker 1 (y + y')),
        sq_nonneg (gker 1 (y - y') - 2 * Ctail), sq_nonneg (gker 1 (y + y') - 2 * Ctail)]
    exact h1.trans h2
  have hRHS_eq : ∫ y' in Icc a (π - a), 3 * (gker 1 (y - y') ^ 2 + gker 1 (y + y') ^ 2 + (2 * Ctail) ^ 2) =
      3 * ((∫ y' in a..(π - a), gker 1 (y - y') ^ 2) +
           (∫ y' in a..(π - a), gker 1 (y + y') ^ 2) +
           (π - a - a) * (2 * Ctail) ^ 2) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add (f := fun y' => gker 1 (y - y') ^ 2 + gker 1 (y + y') ^ 2)
        (g := fun _ => (2 * Ctail) ^ 2) (hsub.1.integrable_sq.add hadd.1.integrable_sq)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      integral_add (f := fun y' => gker 1 (y - y') ^ 2) (g := fun y' => gker 1 (y + y') ^ 2)
        hsub.1.integrable_sq hadd.1.integrable_sq,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
      setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
  rw [hRHS_eq] at hle_int
  have hMG_sq : MG ^ 2 = 3 * (M1 + M2 + (π - a - a) * (2 * Ctail) ^ 2) := by
    have hnn : 0 ≤ π - a - a := by linarith
    dsimp only [MG]; exact Real.sq_sqrt (by positivity)
  rw [hMG_sq]
  exact hle_int.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsub.2 hadd.2) le_rfl) (by norm_num))

private lemma torus_p_loc_smooth {P : Profile} (hP : P.IsTorus) {m : ℕ} {Mp : ℝ} (hMp : 0 ≤ Mp)
    (hp_bdd : ∀ i ≤ m, ∀ y : ℝ, |iteratedDeriv i (WaveZ1.torusP P) y| ≤ Mp) :
    let p_loc : ℝ → ℝ := fun y => if |y| ≤ π then WaveZ1.torusP P y else 0
    ContDiff ℝ ∞ p_loc ∧
    (∀ y, y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi → p_loc y = 0) ∧
    (∀ i ≤ m, ∀ y : ℝ, |iteratedDeriv i p_loc y| ≤ Mp) ∧
    (∀ y ∈ Icc (-π) π, p_loc y = WaveZ1.torusP P y) := by
  intro p_loc
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi : P.hi < π := hP.hi_lt_pi
  have htor_inf : ContDiff ℝ ∞ (WaveZ1.torusP P) := by
    have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
    rw [heq]
    exact ((contDiff_infty_iff_deriv.mp hP.b_smooth).2).neg
  have hzero_out : ∀ y : ℝ, y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi → p_loc y = 0 := by
    intro y hy
    dsimp only [p_loc]
    split_ifs with hpi
    · have hnotIoo : |y| ∉ Ioo P.lo P.hi := fun hm => hy (by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h] at hm; exact Or.inr hm
        · rw [abs_of_neg h] at hm; exact Or.inl ⟨by linarith [hm.2], by linarith [hm.1]⟩)
      have hφ0 : P.φ y = 0 := by
        rcases le_or_gt 0 y with h | h
        · exact hP.φ_zero y ⟨h, by rwa [abs_of_nonneg h] at hpi⟩ (by rwa [abs_of_nonneg h] at hnotIoo)
        · rw [← hP.φ_even]
          exact hP.φ_zero (-y) ⟨by linarith, by rwa [abs_of_neg h] at hpi⟩ (by rwa [abs_of_neg h] at hnotIoo)
      simp [WaveZ1.torusP, hφ0]
    · rfl
  have hloc : ∀ y : ℝ, p_loc =ᶠ[𝓝 y] WaveZ1.torusP P ∨ p_loc =ᶠ[𝓝 y] fun _ => (0 : ℝ) := fun y => by
    by_cases hy : |y| < π
    · left
      have hopen : IsOpen {t : ℝ | |t| < π} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hy] with t ht
      simp [p_loc, le_of_lt ht]
    · right
      have hgt : P.hi < |y| := lt_of_lt_of_le hhi (not_lt.mp hy)
      have hopen : IsOpen {t : ℝ | P.hi < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact hzero_out t fun hm => by
        rcases hm with h | h
        · have : |t| < P.hi := by rw [abs_lt]; constructor <;> linarith [h.1, h.2, hlo]
          linarith
        · have : |t| < P.hi := by rw [abs_lt]; constructor <;> linarith [h.1, h.2, hlo]
          linarith
  have hcd : ContDiff ℝ ∞ p_loc := by
    rw [contDiff_iff_contDiffAt]; intro y
    rcases hloc y with h | h
    · exact htor_inf.contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  refine ⟨hcd, hzero_out, fun i hi y => ?_, fun y hy => ?_⟩
  · rcases hloc y with h | h
    · rw [(h.iteratedDeriv i).self_of_nhds]; exact hp_bdd i hi y
    · rw [(h.iteratedDeriv i).self_of_nhds,
        show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl,
        iteratedDeriv_const_zero, abs_zero]; exact hMp
  · simp [p_loc, abs_le.mpr hy]

set_option maxHeartbeats 600000 in
/-- `C^m` bootstrap step for `solve_mode_torus` (for fixed `m`, producing `Cm` independent of `L, e, f, g₁, g₂`). -/
private lemma torus_modeAB_bootstrap {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    {L₀ Cφ C_L2 : ℝ} (hL₀1 : 1 ≤ L₀) (hj_le_L₀ : (j : ℝ) ≤ L₀) (hμ₀_L₀ : μ₀⁻¹ ≤ L₀)
    (hCφ : 0 < Cφ) (hC_L2_nn : 0 ≤ C_L2)
    (hφ_abs_all : ∀ μ ∈ Ioc 0 μ₀, ∀ y : ℝ, |(fam μ).φ y| ≤ Cφ) (m : ℕ) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ (L : ℝ) (e f g₁ g₂ : ℝ → ℝ) (Mg : ℝ),
        L₀ ≤ L → 0 ≤ Mg →
        let μ : ℝ := (L ^ 12)⁻¹
        let P : Profile := fam μ
        let S : Shear := torusShear P
        let κ : ℝ := (k : ℝ)
        let γ : ℝ := (j : ℝ) * μ / (k : ℝ)
        S.L2 e → S.L2 f →
        (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
        ContDiffOn ℝ (m + 3) g₁ P.E → ContDiffOn ℝ (m + 3) g₂ P.E →
        (∀ i ≤ m + 3, ∀ y ∈ P.E, |iteratedDerivWithin i g₁ P.E y| ≤ Mg ∧ |iteratedDerivWithin i g₂ P.E y| ≤ Mg) →
        (∀ᵐ y ∂(volume.restrict P.Eplus), P.φ y * modeA S κ γ e f g₁ g₂ y = e y) →
        (∀ᵐ y ∂(volume.restrict P.Eplus), P.φ y * modeB S κ γ e f g₁ g₂ y = f y) →
        let fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
        S.ip e e ≤ 2 * (C_L2 * fac * Mg) ^ 2 →
        S.ip f f ≤ 2 * (C_L2 * fac * Mg) ^ 2 →
        ContDiffOn ℝ m (modeA S κ γ e f g₁ g₂) P.E ∧ ContDiffOn ℝ m (modeB S κ γ e f g₁ g₂) P.E ∧
        (∀ i ≤ m, ∀ y ∈ P.E,
          |iteratedDerivWithin i (modeA S κ γ e f g₁ g₂) P.E y| ≤ Cm * fac * Mg ∧
          |iteratedDerivWithin i (modeB S κ γ e f g₁ g₂) P.E y| ≤ Cm * fac * Mg) ∧
        CmLe P m (modeFun k (modeA S κ γ e f g₁ g₂) (modeB S κ γ e f g₁ g₂)) (Cm * fac * Mg) := by
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hc : 0 < c := hF.c_pos
  have hpi_a_pos : 0 < π - a := by linarith
  have hpi_a_lt : π - a < π := by linarith
  obtain ⟨Mp, MU, hMp, hMU1, hPU⟩ := WaveZ1.squareFam_torusP_and_U_smooth hF (m + 3)
  set Mden_a : ℝ := 2 ^ (m + 3) * MU * MU + 1
  set Ma : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mp * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a
  set C_B0 : ℝ := √(Cφ ^ 2 * 2) * C_L2
  set Mpg_fac : ℝ := 2 ^ (m + 3) * Mp
  set Ms0_fac : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mpg_fac * MU) * WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a
  set C_Mr : ℝ := 2 * Ms0_fac
  set C_boot : ℝ := WaveFourier.Cemb * (max (1 / (1 : ℝ)) 1 * max (WaveFourier.CbootStep 1 Ma m) 0)
  set C_Mu : ℝ := C_boot * (C_B0 / √(2 * π) + C_Mr)
  set Mden_m : ℝ := 2 ^ m * MU * MU + 1
  set C_MAB : ℝ := 2 ^ m * ((2 ^ m * MU + 1) * (C_Mu + 1)) * WaveZ1.Cinv m (c ^ 2) Mden_m
  set Cm : ℝ := max 1 (max C_MAB (2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB))))
  have hMden_a1 : 1 ≤ Mden_a := by
    have : 0 ≤ 2 ^ (m + 3) * MU * MU := by positivity
    dsimp only [Mden_a]; linarith
  have hCinv_a_nn : 0 ≤ WaveZ1.Cinv (m + 3) (c ^ 2) Mden_a := WaveZ1.Cinv_nonneg (m + 3) (sq_pos_of_pos hc) (by linarith)
  have hMa_nn : 0 ≤ Ma := by dsimp only [Ma]; positivity
  have hC_B0_nn : 0 ≤ C_B0 := mul_nonneg (Real.sqrt_nonneg _) hC_L2_nn
  have hMs0_nn : 0 ≤ Ms0_fac := by dsimp only [Ms0_fac, Mpg_fac]; positivity
  have hC_Mr_nn : 0 ≤ C_Mr := by dsimp only [C_Mr]; positivity
  have hC_boot_nn : 0 ≤ C_boot := by
    dsimp only [C_boot]
    have h1 := WaveFourier.Cemb_pos.le
    have h2 : 0 ≤ max (WaveFourier.CbootStep 1 Ma m) 0 := le_max_right _ _
    positivity
  have hC_Mu_nn : 0 ≤ C_Mu := by dsimp only [C_Mu]; positivity
  have hMden_m1 : 1 ≤ Mden_m := by
    have : 0 ≤ 2 ^ m * MU * MU := by positivity
    dsimp only [Mden_m]; linarith
  have hCinv_m_nn : 0 ≤ WaveZ1.Cinv m (c ^ 2) Mden_m := WaveZ1.Cinv_nonneg m (sq_pos_of_pos hc) (by linarith)
  have hC_MAB_nn : 0 ≤ C_MAB := by dsimp only [C_MAB]; positivity
  refine ⟨Cm, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro L e f g₁ g₂ Mg hL hMg μ P S κ γ he hf hg1_odd hg2_even hg1_cd hg2_cd hg_bdd hφA hφB fac he_ip hf_ip
  have hL1 : 1 ≤ L := le_trans hL₀1 hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL_ge_j : (j : ℝ) ≤ L := le_trans hj_le_L₀ hL
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨hμ_pos, (inv_anti₀ hL0 hpow).trans ?_⟩
    rw [inv_le_comm₀ hL0 hF.μ₀_pos]; exact le_trans hμ₀_L₀ hL
  have hP : P.IsTorus := hF.torus μ hμ_mem
  have hlo_eq : P.lo = a := hF.lo_eq μ hμ_mem
  have hhi_eq : P.hi = π - a := hF.hi_eq μ hμ_mem
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi_le : P.hi ≤ π := hP.hi_lt_pi.le
  have hk_ge1 : (1 : ℝ) ≤ κ := by dsimp only [κ]; exact_mod_cast hk
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hk_ge1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]
    have hj_le_L12 : (j : ℝ) ≤ L ^ 12 := hL_ge_j.trans hpow
    have h1 : (j : ℝ) * μ ≤ 1 := by dsimp only [μ]; rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hj_le_L12
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hk_ge1).trans (by rwa [div_one])
  have hfac1 : 1 ≤ fac := by
    dsimp only [fac]; split_ifs
    · exact one_le_pow₀ (one_le_pow₀ hL1)
    · exact le_rfl
  have hfac_nn : 0 ≤ fac := le_trans zero_le_one hfac1
  obtain ⟨hP_cd3, hP_bdd3, hU_cd3, hU_bdd3⟩ := hPU μ hμ_mem
  set A : ℝ → ℝ := modeA S κ γ e f g₁ g₂
  set B : ℝ → ℝ := modeB S κ γ e f g₁ g₂
  let g1_b : ℝ → ℝ := fun y => open Classical in if y ∈ P.E then P.φ y * e |y| else 0
  let g2_b : ℝ → ℝ := fun y => open Classical in if y ∈ P.E then Real.sign y * P.φ y * f |y| else 0
  -- `L²` bounds on `Icc (-π) π` using `strip_scaled_memLp` with `R = 1`!
  set B0 : ℝ := C_B0 * fac * Mg
  have hB0_nn : 0 ≤ B0 := by positivity
  have hsign_meas : Measurable Real.sign := by
    unfold Real.sign
    exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)
  have hg1_sc := strip_scaled_memLp (S := S) (R := 1) hlo hlt one_pos (by change P.hi / 1 ≤ π; rw [div_one]; exact hhi_le)
    hP.φ_smooth.continuous.measurable hP.φ_even (hφ_abs_all μ hμ_mem)
    (s := fun _ => (1 : ℝ)) (fun _ => by simp) measurable_const he
  have hg2_sc := strip_scaled_memLp (S := S) (R := 1) hlo hlt one_pos (by change P.hi / 1 ≤ π; rw [div_one]; exact hhi_le)
    hP.φ_smooth.continuous.measurable hP.φ_even (hφ_abs_all μ hμ_mem)
    (s := Real.sign) (fun θ => by
      rcases lt_trichotomy θ 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h])
    hsign_meas hf
  have hg1_eq_sc : g1_b = fun θ => open Classical in if 1 * θ ∈ S.P.E then 1 * S.P.φ (1 * θ) * e (1 * |θ|) else 0 := by
    funext θ; dsimp only [g1_b, S, torusShear]; by_cases h : θ ∈ P.E <;> simp [h]
  have hg2_eq_sc : g2_b = fun θ => open Classical in if 1 * θ ∈ S.P.E then Real.sign θ * S.P.φ (1 * θ) * f (1 * |θ|) else 0 := by
    funext θ; dsimp only [g2_b, S, torusShear]; by_cases h : θ ∈ P.E <;> simp [h]
  have hg1_L2 : MemLp g1_b 2 (volume.restrict (Icc (-π) π)) := by rw [hg1_eq_sc]; exact hg1_sc.1
  have hg2_L2 : MemLp g2_b 2 (volume.restrict (Icc (-π) π)) := by rw [hg2_eq_sc]; exact hg2_sc.1
  have hg1_n : ∫ y in (-π)..π, g1_b y ^ 2 ≤ B0 ^ 2 := by
    have h1 : ∫ y in (-π)..π, g1_b y ^ 2 ≤ Cφ ^ 2 * S.ip e e := by
      rw [hg1_eq_sc]; simpa only [inv_one, one_mul] using hg1_sc.2
    refine h1.trans ((mul_le_mul_of_nonneg_left he_ip (by positivity)).trans ?_)
    have heq : Cφ ^ 2 * (2 * (C_L2 * fac * Mg) ^ 2) = B0 ^ 2 := by
      simp only [B0, C_B0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Cφ ^ 2 * 2)]; ring
    exact heq.le
  have hg2_n : ∫ y in (-π)..π, g2_b y ^ 2 ≤ B0 ^ 2 := by
    have h1 : ∫ y in (-π)..π, g2_b y ^ 2 ≤ Cφ ^ 2 * S.ip f f := by
      rw [hg2_eq_sc]; simpa only [inv_one, one_mul] using hg2_sc.2
    refine h1.trans ((mul_le_mul_of_nonneg_left hf_ip (by positivity)).trans ?_)
    have heq : Cφ ^ 2 * (2 * (C_L2 * fac * Mg) ^ 2) = B0 ^ 2 := by
      simp only [B0, C_B0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Cφ ^ 2 * 2)]; ring
    exact heq.le
  -- Convolution identities `gkerTRawConv κ g1_b y = S.Gev κ (φ * e) |y|`, `gkerTRawConv κ g2_b y = sign y * S.God κ (φ * f) |y|`
  have hE_neg : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hg1_even : ∀ y, g1_b (-y) = g1_b y := fun y => by
    dsimp only [g1_b]; by_cases h : y ∈ P.E
    · have h' : -y ∈ P.E := (hE_neg y).mpr h; simp only [h, h', ↓reduceIte, hP.φ_even, abs_neg]
    · have h' : -y ∉ P.E := fun hm => h ((hE_neg y).mp hm); simp only [h, h', ↓reduceIte]
  have hg2_odd : ∀ y, g2_b (-y) = -g2_b y := fun y => by
    dsimp only [g2_b]; by_cases h : y ∈ P.E
    · have h' : -y ∈ P.E := (hE_neg y).mpr h; simp only [h, h', ↓reduceIte, hP.φ_even, abs_neg, Real.sign_neg]; ring
    · have h' : -y ∉ P.E := fun hm => h ((hE_neg y).mp hm); simp only [h, h', ↓reduceIte, neg_zero]
  have hg1_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi → g1_b y = 0 := fun y _ h1 h2 => by
    have hnot : y ∉ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact not_or.mpr ⟨h1, h2⟩
    simp [g1_b, hnot]
  have hg2_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi → g2_b y = 0 := fun y _ h1 h2 => by
    have hnot : y ∉ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact not_or.mpr ⟨h1, h2⟩
    simp [g2_b, hnot]
  have hK_memLp : ∀ y : ℝ, MemLp (fun y' => WaveFourier.gkerTRaw κ (y - y')) 2 (volume.restrict (Icc (-π) π)) := fun y => by
    have hC := WaveFourier.gkerTRaw_sub_memLp hκ_pos y
    exact hC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hC.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hu1_eq : ∀ y : ℝ, WaveFourier.gkerTRawConv κ g1_b y = S.Gev κ (fun t => P.φ t * e t) |y| := fun y => by
    unfold WaveFourier.gkerTRawConv
    rw [WaveZ1.integral_even_kernel_even_fun hlo hlt.le hhi_le (WaveFourier.gkerTRaw_even κ) hg1_even hg1_supp
      (fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hK_memLp z).integrable_mul hg1_L2)) y]
    unfold Shear.Gev
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    simp only [g1_b, hy'E, ↓reduceIte, abs_of_pos hy'pos]; rfl
  have hu2_eq : ∀ y : ℝ, WaveFourier.gkerTRawConv κ g2_b y = Real.sign y * S.God κ (fun t => P.φ t * f t) |y| := fun y => by
    unfold WaveFourier.gkerTRawConv
    rw [WaveZ1.integral_even_kernel_odd_fun hlo hlt.le hhi_le (WaveFourier.gkerTRaw_even κ) hg2_odd hg2_supp
      (fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hK_memLp z).integrable_mul hg2_L2)) y]
    unfold Shear.God; congr 1
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    simp only [g2_b, hy'E, ↓reduceIte, abs_of_pos hy'pos, Real.sign_of_pos hy'pos, one_mul]; rfl
  -- Lower bound `c ≤ |torusU P y|` on `P.E` and vanishing outside `E`
  have hU_low_E : ∀ y ∈ P.E, c ≤ |torusU P y| := fun y hy => by
    rw [WaveCosine.profile_E_eq_union hlo] at hy
    rcases hy with hy | hy
    · have h1 := hF.U_lower μ hμ_mem (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hF.U_odd μ hμ_mem y] at h1; linarith [neg_le_abs (torusU P y)]
    · exact (hF.U_lower μ hμ_mem y hy).trans (le_abs_self _)
  have hsupp_U : ∀ y : ℝ, |torusU P y| < c → WaveZ1.torusP P y = 0 := fun y hy => by
    set y₀ := toIocMod Real.two_pi_pos (-π) y
    have hy₀_mem : y₀ ∈ Ioc (-π) π := by
      have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) y; rwa [show -π + 2 * π = π by ring] at h
    set k_d : ℤ := toIocDiv Real.two_pi_pos (-π) y
    have hy_eq : y = y₀ + (k_d : ℝ) * (2 * π) := by
      have h' : y₀ - y = -(k_d : ℝ) * (2 * π) := by simp [y₀, k_d, zsmul_eq_mul]
      linarith
    rw [hy_eq] at hy ⊢
    rw [(WaveZ1.torusU_periodic hP).int_mul k_d y₀] at hy
    rw [(WaveZ1.torusP_periodic hP).int_mul k_d y₀]
    have hnotE : y₀ ∉ P.E := fun hmem => not_le.mpr hy (hU_low_E y₀ hmem)
    have hnotIoo : |y₀| ∉ Ioo P.lo P.hi := fun hmem => hnotE ⟨hmem.1.le, hmem.2.le⟩
    have hφ0 : P.φ y₀ = 0 := by
      rcases le_or_gt 0 y₀ with h | h
      · rw [abs_of_nonneg h] at hnotIoo; exact hP.φ_zero y₀ ⟨h, hy₀_mem.2⟩ hnotIoo
      · rw [abs_of_neg h] at hnotIoo; rw [← hP.φ_even]; exact hP.φ_zero (-y₀) ⟨by linarith, by linarith [hy₀_mem.1]⟩ hnotIoo
    simp [WaveZ1.torusP, hφ0]
  -- Smooth `2π`-periodic multipliers `a1, a2`
  obtain ⟨ha1_cd, ha2_cd, ha1_bdd, ha2_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hc hMU1 hMp hγ_pos hγ_le1 hU_cd3 hU_bdd3 hP_cd3 hP_bdd3 hsupp_U
  let a1 : ℝ → ℝ := fun y => WaveZ1.torusP P y * torusU P y / (torusU P y ^ 2 + γ ^ 2)
  let a2 : ℝ → ℝ := fun y => γ * WaveZ1.torusP P y / (torusU P y ^ 2 + γ ^ 2)
  have ha1_per : Function.Periodic a1 (2 * π) := fun y => by
    dsimp only [a1]; rw [WaveZ1.torusP_periodic hP y, WaveZ1.torusU_periodic hP y]
  have ha2_per : Function.Periodic a2 (2 * π) := fun y => by
    dsimp only [a2]; rw [WaveZ1.torusP_periodic hP y, WaveZ1.torusU_periodic hP y]
  -- Smooth localized RHS `pg1, pg2` and `2π`-periodic `r1, r2`
  obtain ⟨hploc_inf, hploc_zero, hploc_bdd, hploc_eq⟩ := torus_p_loc_smooth hP hMp hP_bdd3
  let p_loc : ℝ → ℝ := fun y => if |y| ≤ π then WaveZ1.torusP P y else 0
  let pg1 : ℝ → ℝ := fun y => open Classical in if y ∈ P.E then p_loc y * g₁ y else 0
  let pg2 : ℝ → ℝ := fun y => open Classical in if y ∈ P.E then p_loc y * g₂ y else 0
  have hpg1_all := contDiff_p_mul_of_contDiffOn_E hlo hlt hMp hMg hploc_inf hploc_zero hploc_bdd
    hg1_cd (fun i hi y hy => (hg_bdd i hi y hy).1)
  have hpg2_all := contDiff_p_mul_of_contDiffOn_E hlo hlt hMp hMg hploc_inf hploc_zero hploc_bdd
    hg2_cd (fun i hi y hy => (hg_bdd i hi y hy).2)
  have hpg1_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i pg1 y| ≤ Mpg_fac * Mg := fun i hi y =>
    (hpg1_all.2.1 i hi y).trans (by
      dsimp only [Mpg_fac]; have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) hi; gcongr)
  have hpg2_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i pg2 y| ≤ Mpg_fac * Mg := fun i hi y =>
    (hpg2_all.2.1 i hi y).trans (by
      dsimp only [Mpg_fac]; have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (m + 3) := pow_le_pow_right₀ (by norm_num) hi; gcongr)
  have hpg1_suppU : ∀ y, |torusU P y| < c → pg1 y = 0 := fun y hy => by
    dsimp only [pg1]; split_ifs with hE
    · exact absurd (hU_low_E y hE) (not_le.mpr hy)
    · rfl
  have hpg2_suppU : ∀ y, |torusU P y| < c → pg2 y = 0 := fun y hy => by
    dsimp only [pg2]; split_ifs with hE
    · exact absurd (hU_low_E y hE) (not_le.mpr hy)
    · rfl
  obtain ⟨hq1U_cd, hq1γ_cd, hq1U_bdd, hq1γ_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hc hMU1 (by positivity : 0 ≤ Mpg_fac * Mg) hγ_pos hγ_le1
      hU_cd3 hU_bdd3 hpg1_all.1 hpg1_bdd hpg1_suppU
  obtain ⟨hq2U_cd, hq2γ_cd, hq2U_bdd, hq2γ_bdd⟩ :=
    WaveZ1.contDiff_and_bounds_coeff_a12 hc hMU1 (by positivity : 0 ≤ Mpg_fac * Mg) hγ_pos hγ_le1
      hU_cd3 hU_bdd3 hpg2_all.1 hpg2_bdd hpg2_suppU
  let s1_0 : ℝ → ℝ := fun y =>
    κ⁻¹ * (pg2 y * torusU P y / (torusU P y ^ 2 + γ ^ 2) + γ * pg1 y / (torusU P y ^ 2 + γ ^ 2))
  let s2_0 : ℝ → ℝ := fun y =>
    κ⁻¹ * (γ * pg2 y / (torusU P y ^ 2 + γ ^ 2) - pg1 y * torusU P y / (torusU P y ^ 2 + γ ^ 2))
  have hs1_0_cd : ContDiff ℝ (m + 3) s1_0 := contDiff_const.mul (hq2U_cd.add hq1γ_cd)
  have hs2_0_cd : ContDiff ℝ (m + 3) s2_0 := contDiff_const.mul (hq2γ_cd.sub hq1U_cd)
  set Mr : ℝ := C_Mr * fac * Mg
  have hMr_nn : 0 ≤ Mr := by positivity
  have hs1_0_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i s1_0 y| ≤ Mr := fun i hi y => by
    dsimp only [s1_0]
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
    have hadd := iteratedDeriv_add ((hq2U_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      ((hq1γ_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
    change κ⁻¹ * |iteratedDeriv i ((fun t => pg2 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) +
      fun t => γ * pg1 t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Mr
    rw [hadd]
    have hinv_le : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
    have hsum : |iteratedDeriv i (fun t => pg2 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y +
        iteratedDeriv i (fun t => γ * pg1 t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ 2 * (Ms0_fac * Mg) := by
      have h1 : |iteratedDeriv i (fun t => pg2 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Ms0_fac * Mg :=
        (hq2U_bdd i hi y).trans (by dsimp only [Ms0_fac, Mden_a]; ring_nf; exact le_rfl)
      have h2 : |iteratedDeriv i (fun t => γ * pg1 t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Ms0_fac * Mg :=
        (hq1γ_bdd i hi y).trans (by dsimp only [Ms0_fac, Mden_a]; ring_nf; exact le_rfl)
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ Ms0_fac * Mg + Ms0_fac * Mg := add_le_add h1 h2
        _ = 2 * (Ms0_fac * Mg) := by ring
    calc κ⁻¹ * |iteratedDeriv i (fun t => pg2 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y +
            iteratedDeriv i (fun t => γ * pg1 t / (torusU P t ^ 2 + γ ^ 2)) y|
        ≤ 1 * (2 * (Ms0_fac * Mg)) := mul_le_mul hinv_le hsum (abs_nonneg _) zero_le_one
      _ = C_Mr * Mg := by dsimp only [C_Mr]; ring
      _ ≤ C_Mr * fac * Mg := by
          rw [show C_Mr * fac * Mg = fac * (C_Mr * Mg) by ring]
          exact le_mul_of_one_le_left (mul_nonneg hC_Mr_nn hMg) hfac1
  have hs2_0_bdd : ∀ i ≤ m + 3, ∀ y, |iteratedDeriv i s2_0 y| ≤ Mr := fun i hi y => by
    dsimp only [s2_0]
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
    have hsub := iteratedDeriv_sub ((hq2γ_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      ((hq1U_cd.of_le (by exact_mod_cast hi)).contDiffAt (x := y))
    change κ⁻¹ * |iteratedDeriv i ((fun t => γ * pg2 t / (torusU P t ^ 2 + γ ^ 2)) -
      fun t => pg1 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Mr
    rw [hsub]
    have hinv_le : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
    have hsum : |iteratedDeriv i (fun t => γ * pg2 t / (torusU P t ^ 2 + γ ^ 2)) y -
        iteratedDeriv i (fun t => pg1 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ 2 * (Ms0_fac * Mg) := by
      have h1 : |iteratedDeriv i (fun t => γ * pg2 t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Ms0_fac * Mg :=
        (hq2γ_bdd i hi y).trans (by dsimp only [Ms0_fac, Mden_a]; ring_nf; exact le_rfl)
      have h2 : |iteratedDeriv i (fun t => pg1 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y| ≤ Ms0_fac * Mg :=
        (hq1U_bdd i hi y).trans (by dsimp only [Ms0_fac, Mden_a]; ring_nf; exact le_rfl)
      calc _ ≤ _ + _ := abs_sub _ _
        _ ≤ Ms0_fac * Mg + Ms0_fac * Mg := add_le_add h1 h2
        _ = 2 * (Ms0_fac * Mg) := by ring
    calc κ⁻¹ * |iteratedDeriv i (fun t => γ * pg2 t / (torusU P t ^ 2 + γ ^ 2)) y -
            iteratedDeriv i (fun t => pg1 t * torusU P t / (torusU P t ^ 2 + γ ^ 2)) y|
        ≤ 1 * (2 * (Ms0_fac * Mg)) := mul_le_mul hinv_le hsum (abs_nonneg _) zero_le_one
      _ = C_Mr * Mg := by dsimp only [C_Mr]; ring
      _ ≤ C_Mr * fac * Mg := by
          rw [show C_Mr * fac * Mg = fac * (C_Mr * Mg) by ring]
          exact le_mul_of_one_le_left (mul_nonneg hC_Mr_nn hMg) hfac1
  have hs_supp : ∀ y : ℝ, π - a ≤ |y| → s1_0 y = 0 ∧ s2_0 y = 0 := fun y hy => by
    have hnot : y ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := fun hm => by
      rcases hm with h | h
      · have : |y| < π - a := by rw [abs_lt]; constructor <;> linarith [h.1, h.2, hlo, hhi_eq]
        linarith
      · have : |y| < π - a := by rw [abs_lt]; constructor <;> linarith [h.1, h.2, hlo, hhi_eq]
        linarith
    have hp0 : p_loc y = 0 := hploc_zero y hnot
    have h1 : pg1 y = 0 := by dsimp only [pg1]; split_ifs <;> simp [hp0]
    have h2 : pg2 y = 0 := by dsimp only [pg2]; split_ifs <;> simp [hp0]
    simp [s1_0, s2_0, h1, h2]
  let r1 : ℝ → ℝ := WaveFourier.periodicExt s1_0
  let r2 : ℝ → ℝ := WaveFourier.periodicExt s2_0
  obtain ⟨hr1_cd, hr1_bdd⟩ := contDiff_periodicExt_radius hpi_a_pos hpi_a_lt hs1_0_cd
    (fun y hy => (hs_supp y hy).1) hMr_nn hs1_0_bdd
  obtain ⟨hr2_cd, hr2_bdd⟩ := contDiff_periodicExt_radius hpi_a_pos hpi_a_lt hs2_0_cd
    (fun y hy => (hs_supp y hy).2) hMr_nn hs2_0_bdd
  -- A.e. coupled equations on `Icc (-π) π`
  have heq_pos : ∀ᵐ y ∂(volume.restrict P.Eplus),
      g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
      g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hφA, hφB] with y hy hAe hBf
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    have hyE : y ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy
    have hy_pi : y ∈ Icc (-π) π := ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, hhi_le]⟩
    have hp_y : WaveZ1.torusP P y = P.φ y ^ 2 := by
      rw [WaveZ1.torusP_eq_p_on_Icc hP hy_pi]; simp [Profile.p, Real.sign_of_pos hy_pos]
    have hploc_y : p_loc y = WaveZ1.torusP P y := hploc_eq y hy_pi
    have hr1_y : r1 y = s1_0 y := periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).1) hy_pi
    have hr2_y : r2 y = s2_0 y := periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).2) hy_pi
    have hg1_y : g1_b y = P.φ y * e y := by simp [g1_b, hyE, abs_of_pos hy_pos]
    have hg2_y : g2_b y = P.φ y * f y := by simp [g2_b, hyE, abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
    have hu1_y : WaveFourier.gkerTRawConv κ g1_b y = S.Gev κ (fun t => P.φ t * e t) y := by
      rw [hu1_eq y, abs_of_pos hy_pos]
    have hu2_y : WaveFourier.gkerTRawConv κ g2_b y = S.God κ (fun t => P.φ t * f t) y := by
      rw [hu2_eq y, abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul]
    rw [hr1_y, hr2_y, hg1_y, hg2_y, hu1_y, hu2_y, ← hAe, ← hBf]
    simp only [A, B, modeA, modeB, a1, a2, s1_0, s2_0, pg1, pg2, hyE, ↓reduceIte, hploc_y, hp_y,
      abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, S, torusShear]
    constructor <;> ring
  have heq_neg : ∀ᵐ y ∂(volume.restrict (Icc (-P.hi) (-P.lo))),
      g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
      g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-P.hi) (-P.lo))) (volume.restrict P.Eplus) := by
      refine ⟨measurable_neg, ?_⟩
      have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := P.Eplus)
      have hpre : Neg.neg ⁻¹' P.Eplus = Icc (-P.hi) (-P.lo) := by
        ext x; simp only [mem_preimage, Profile.Eplus, mem_Icc]; constructor <;> intro ⟨x1, x2⟩ <;> constructor <;> linarith
      rw [hpre] at h1; exact h1.map_eq
    filter_upwards [ae_restrict_mem measurableSet_Icc, hmp.quasiMeasurePreserving.ae heq_pos] with y hy hpos
    have hy_pi : y ∈ Icc (-π) π := ⟨by linarith [hy.1, hhi_le], by linarith [hy.2, pi_pos]⟩
    have hnegy_pi : -y ∈ Icc (-π) π := ⟨by linarith [hy_pi.2], by linarith [hy_pi.1]⟩
    have hyE : y ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inl hy
    have hnegyE : -y ∈ P.E := hE_neg y |>.mpr hyE
    have hU_neg : torusU P (-y) = -torusU P y := hF.U_odd μ hμ_mem y
    have hp_neg : WaveZ1.torusP P (-y) = -WaveZ1.torusP P y := by
      unfold WaveZ1.torusP; rw [Real.sin_neg, Real.sign_neg, hP.φ_even]; ring
    have ha1_neg : a1 (-y) = a1 y := by dsimp only [a1]; rw [hp_neg, hU_neg]; ring
    have ha2_neg : a2 (-y) = -a2 y := by dsimp only [a2]; rw [hp_neg, hU_neg]; ring
    have hu1_neg : WaveFourier.gkerTRawConv κ g1_b (-y) = WaveFourier.gkerTRawConv κ g1_b y := by
      rw [hu1_eq, hu1_eq, abs_neg]
    have hu2_neg : WaveFourier.gkerTRawConv κ g2_b (-y) = -WaveFourier.gkerTRawConv κ g2_b y := by
      rw [hu2_eq, hu2_eq, abs_neg, Real.sign_neg]; ring
    have hp1 : p_loc (-y) = WaveZ1.torusP P (-y) := hploc_eq (-y) hnegy_pi
    have hp2 : p_loc y = WaveZ1.torusP P y := hploc_eq y hy_pi
    have hr1_neg : r1 (-y) = r1 y := by
      dsimp only [r1]
      rw [periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).1) hnegy_pi,
        periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).1) hy_pi]
      simp only [s1_0, pg1, pg2, hnegyE, hyE, ↓reduceIte]
      rw [hp1, hp2, hp_neg, hU_neg, hg1_odd, hg2_even, neg_sq]; ring
    have hr2_neg : r2 (-y) = -r2 y := by
      dsimp only [r2]
      rw [periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).2) hnegy_pi,
        periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).2) hy_pi]
      simp only [s2_0, pg1, pg2, hnegyE, hyE, ↓reduceIte]
      rw [hp1, hp2, hp_neg, hU_neg, hg1_odd, hg2_even, neg_sq]; ring
    rw [hg1_even, hg2_odd, ha1_neg, ha2_neg, hu1_neg, hu2_neg, hr1_neg, hr2_neg] at hpos
    exact ⟨by linarith [hpos.1], by linarith [hpos.2]⟩
  have heq_all : ∀ᵐ y ∂(volume.restrict (Icc (-π) π)),
      g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
      g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
    have hE_meas : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
    have heq_E : ∀ᵐ y ∂(volume.restrict P.E),
        g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
        g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
      rw [hE_eq, ae_restrict_union_iff]; exact ⟨heq_neg, heq_pos⟩
    have heq_compl : ∀ᵐ y ∂(volume.restrict (Icc (-π) π \ P.E)),
        g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
        g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hE_meas)] with y hy
      have hnotE : y ∉ P.E := hy.2
      have hnotIoo : |y| ∉ Ioo P.lo P.hi := fun hm => hnotE ⟨hm.1.le, hm.2.le⟩
      have hφ0 : P.φ y = 0 := by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h] at hnotIoo; exact hP.φ_zero y ⟨h, hy.1.2⟩ hnotIoo
        · rw [abs_of_neg h] at hnotIoo; rw [← hP.φ_even]; exact hP.φ_zero (-y) ⟨by linarith, by linarith [hy.1.1]⟩ hnotIoo
      have hp0 : WaveZ1.torusP P y = 0 := by simp [WaveZ1.torusP, hφ0]
      dsimp only [r1, r2]
      rw [periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).1) hy.1,
        periodicExt_eq_of_mem_radius hpi_a_lt (fun z hz => (hs_supp z hz).2) hy.1]
      simp [g1_b, g2_b, a1, a2, s1_0, s2_0, pg1, pg2, hnotE, hp0]
    have hsub_u : Icc (-π) π ⊆ P.E ∪ (Icc (-π) π \ P.E) := fun y hy => by
      by_cases h : y ∈ P.E; exact Or.inl h; exact Or.inr ⟨hy, h⟩
    have hunion : ∀ᵐ y ∂(volume.restrict (P.E ∪ (Icc (-π) π \ P.E))),
        g1_b y = a1 y * WaveFourier.gkerTRawConv κ g1_b y - a2 y * WaveFourier.gkerTRawConv κ g2_b y + r1 y ∧
        g2_b y = a1 y * WaveFourier.gkerTRawConv κ g2_b y + a2 y * WaveFourier.gkerTRawConv κ g1_b y + r2 y := by
      rw [ae_restrict_union_iff]; exact ⟨heq_E, heq_compl⟩
    exact ae_mono (Measure.restrict_mono hsub_u le_rfl) hunion
  -- Apply `WaveFourier.bootstrap_gkerT_system`!
  obtain ⟨hu1_cd, hu2_cd, hu_bdd⟩ := WaveFourier.bootstrap_gkerT_system
    (κ₀ := 1) (κ := κ) one_pos hk_ge1 hB0_nn hMa_nn hMr_nn
    hg1_L2 hg2_L2 hg1_n hg2_n
    ha1_cd ha1_per ha1_bdd ha2_cd ha2_per ha2_bdd
    hr1_cd (WaveFourier.periodicExt_periodic _) hr1_bdd
    hr2_cd (WaveFourier.periodicExt_periodic _) hr2_bdd
    (heq_all.mono fun _ h => h.1) (heq_all.mono fun _ h => h.2)
  have hC_boot_ge : WaveFourier.Cemb * (max (1 / (1 : ℝ)) 1 * WaveFourier.CbootStep 1 Ma m) ≤ C_boot := by
    dsimp only [C_boot]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) WaveFourier.Cemb_pos.le
  have hu1_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i (WaveFourier.gkerTRawConv κ g1_b) y| ≤ C_Mu * fac * Mg := fun i hi y =>
    (hu_bdd i hi y).1.trans ((mul_le_mul_of_nonneg_right hC_boot_ge (by positivity)).trans (by
      dsimp only [C_Mu, B0, Mr]; ring_nf; exact le_rfl))
  have hu2_bdd : ∀ i ≤ m, ∀ y, |iteratedDeriv i (WaveFourier.gkerTRawConv κ g2_b) y| ≤ C_Mu * fac * Mg := fun i hi y =>
    (hu_bdd i hi y).2.trans ((mul_le_mul_of_nonneg_right hC_boot_ge (by positivity)).trans (by
      dsimp only [C_Mu, B0, Mr]; ring_nf; exact le_rfl))
  have hAB_on : (∀ y ∈ P.E, A y = (torusU P y * (WaveFourier.gkerTRawConv κ g1_b y + g₂ y / κ) +
        γ * (-WaveFourier.gkerTRawConv κ g2_b y + g₁ y / κ)) / (torusU P y ^ 2 + γ ^ 2)) ∧
      (∀ y ∈ P.E, B y = (torusU P y * (WaveFourier.gkerTRawConv κ g2_b y - g₁ y / κ) +
        γ * (WaveFourier.gkerTRawConv κ g1_b y + g₂ y / κ)) / (torusU P y ^ 2 + γ ^ 2)) := by
    constructor <;> intro y _ <;> simp only [A, B, modeA, modeB, hu1_eq y, hu2_eq y, S, torusShear]
  have hg1_cd_m : ContDiffOn ℝ m g₁ P.E := hg1_cd.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hg2_cd_m : ContDiffOn ℝ m g₂ P.E := hg2_cd.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hg1_bdd_m : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i g₁ P.E y| ≤ fac * Mg := fun i hi y hy =>
    (hg_bdd i (hi.trans (Nat.le_add_right m 3)) y hy).1.trans (le_mul_of_one_le_left hMg hfac1)
  have hg2_bdd_m : ∀ i ≤ m, ∀ y ∈ P.E, |iteratedDerivWithin i g₂ P.E y| ≤ fac * Mg := fun i hi y hy =>
    (hg_bdd i (hi.trans (Nat.le_add_right m 3)) y hy).2.trans (le_mul_of_one_le_left hMg hfac1)
  have hU_cd_m : ContDiff ℝ m (torusU P) := hU_cd3.of_le (by exact_mod_cast Nat.le_add_right m 3)
  have hU_bdd_m : ∀ i ≤ m, ∀ y, |iteratedDeriv i (torusU P) y| ≤ MU := fun i hi y =>
    hU_bdd3 i (hi.trans (Nat.le_add_right m 3)) y
  obtain ⟨hA_cd_m, hB_cd_m, hAB_bdd_m⟩ := contDiffOn_modeAB_of_u1_u2 hlo hlt
    hc one_pos hk_ge1 hγ_pos hγ_le1 hMU1
    (mul_nonneg (mul_nonneg hC_Mu_nn hfac_nn) hMg) (mul_nonneg hfac_nn hMg)
    hU_cd_m hU_bdd_m hU_low_E hu1_cd hu1_bdd hu2_cd hu2_bdd
    hg1_cd_m hg1_bdd_m hg2_cd_m hg2_bdd_m hAB_on.1 hAB_on.2
  have hMAB_eq : 2 ^ m * ((2 ^ m * MU + 1) * (C_Mu * fac * Mg + fac * Mg / 1)) *
      WaveZ1.Cinv m (c ^ 2) Mden_m = C_MAB * fac * Mg := by
    dsimp only [C_MAB]; ring
  have hAB_le_MAB : ∀ i ≤ m, ∀ y ∈ P.E,
      |iteratedDerivWithin i A P.E y| ≤ C_MAB * fac * Mg ∧
      |iteratedDerivWithin i B P.E y| ≤ C_MAB * fac * Mg := fun i hi y hy => by
    have h := hAB_bdd_m i hi y hy; rw [hMAB_eq] at h; exact h
  have hC_MAB_le_Cm : C_MAB ≤ Cm := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCm_mode_le : 2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB)) ≤ Cm :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hCmLe_mode := CmLe_modeFun_on hlo hlt hk (by positivity : 0 ≤ C_MAB * fac * Mg)
    hA_cd_m (fun i hi y hy => (hAB_le_MAB i hi y hy).1)
    hB_cd_m (fun i hi y hy => (hAB_le_MAB i hi y hy).2)
  refine ⟨hA_cd_m, hB_cd_m, fun i hi y hy => ⟨?_, ?_⟩, ?_⟩
  · calc |iteratedDerivWithin i A P.E y| ≤ C_MAB * fac * Mg := (hAB_le_MAB i hi y hy).1
      _ = C_MAB * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hC_MAB_le_Cm (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring
  · calc |iteratedDerivWithin i B P.E y| ≤ C_MAB * fac * Mg := (hAB_le_MAB i hi y hy).2
      _ = C_MAB * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hC_MAB_le_Cm (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring
  · refine ⟨hCmLe_mode.1, fun i hi q hq => (hCmLe_mode.2 i hi q hq).trans ?_⟩
    calc 2 * (2 ^ m * ((k : ℝ) ^ m * (C_MAB * fac * Mg)))
        = (2 * (2 ^ m * ((k : ℝ) ^ m * C_MAB))) * (fac * Mg) := by ring
      _ ≤ Cm * (fac * Mg) := mul_le_mul_of_nonneg_right hCm_mode_le (mul_nonneg hfac_nn hMg)
      _ = Cm * fac * Mg := by ring

set_option maxHeartbeats 600000 in
/-- **Square-torus mode-`k` solver (`j ≥ 2, k ≥ 1`):** solves the unweighted torus mode-`k`
linearized equation at growth rate `j * μ` (`μ = L^{-12}`) with `A, B` and `L₀` independent of `m`,
and `C^m` cost `1` for `k ≥ 2` and `(L ^ 12) ^ 2` for `k = 1`. -/
theorem solve_mode_torus {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {j k : ℕ} (hj : 2 ≤ j) (hk : 1 ≤ k) :
    ∃ (L₀ : ℝ) (Cmode : ℕ → ℝ), 1 ≤ L₀ ∧ (∀ m, 0 < Cmode m) ∧
      ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
        (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv →
        ∀ (g₁ g₂ : ℝ → ℝ),
          (∀ y, g₁ (-y) = -g₁ y) → (∀ y, g₂ (-y) = g₂ y) →
          (∀ m : ℕ, ContDiffOn ℝ m g₁ (fam (L ^ 12)⁻¹).E ∧ ContDiffOn ℝ m g₂ (fam (L ^ 12)⁻¹).E) →
          ∃ (A B : ℝ → ℝ),
            (∀ y, A (-y) = -A y) ∧ (∀ y, B (-y) = B y) ∧
            (∀ y ∈ (fam (L ^ 12)⁻¹).E,
              (j : ℝ) * (L ^ 12)⁻¹ * A y -
                (k : ℝ) * (torusU (fam (L ^ 12)⁻¹) y * B y -
                  Real.sign y * (torusShear (fam (L ^ 12)⁻¹)).God (k : ℝ)
                    (fun t => (fam (L ^ 12)⁻¹).φ t ^ 2 * B t) |y|) = g₁ y ∧
              (j : ℝ) * (L ^ 12)⁻¹ * B y -
                (k : ℝ) * (-torusU (fam (L ^ 12)⁻¹) y * A y +
                  (torusShear (fam (L ^ 12)⁻¹)).Gev (k : ℝ)
                    (fun t => (fam (L ^ 12)⁻¹).φ t ^ 2 * A t) |y|) = g₂ y) ∧
            ∀ (m : ℕ) (Mg : ℝ), 0 ≤ Mg →
              (∀ i ≤ m + 3, ∀ y ∈ (fam (L ^ 12)⁻¹).E,
                |iteratedDerivWithin i g₁ (fam (L ^ 12)⁻¹).E y| ≤ Mg ∧
                |iteratedDerivWithin i g₂ (fam (L ^ 12)⁻¹).E y| ≤ Mg) →
              ContDiffOn ℝ m A (fam (L ^ 12)⁻¹).E ∧ ContDiffOn ℝ m B (fam (L ^ 12)⁻¹).E ∧
              (∀ i ≤ m, ∀ y ∈ (fam (L ^ 12)⁻¹).E,
                |iteratedDerivWithin i A (fam (L ^ 12)⁻¹).E y| ≤
                  Cmode m * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg ∧
                |iteratedDerivWithin i B (fam (L ^ 12)⁻¹).E y| ≤
                  Cmode m * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg) ∧
              CmLe (fam (L ^ 12)⁻¹) m (modeFun k A B)
                (Cmode m * (if k = 1 then (L ^ 12) ^ 2 else 1) * Mg) := by
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hab_a : a ≤ π - a := by linarith
  have hc : 0 < c := hF.c_pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk_ge1
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
  have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 - 1 := by nlinarith
  obtain ⟨Cφ0, hCφ0⟩ := hF.smooth 0
  set Cφ : ℝ := max Cφ0 1
  have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_abs_all : ∀ μ ∈ Ioc 0 μ₀, ∀ y : ℝ, |(fam μ).φ y| ≤ Cφ := fun μ hμ y =>
    (hCφ0 μ hμ y).trans (le_max_left _ _)
  obtain ⟨_, MU0, _, hMU0, hPU0⟩ := WaveZ1.squareFam_torusP_and_U_smooth hF 0
  obtain ⟨MG, hMG_nn, hMG_ev⟩ := torus_gkerT_ev_L2_bound ha ha' hk_ge1
  set MG_op : ℝ := MG * Cφ
  have hMG_op_nn : 0 ≤ MG_op := mul_nonneg hMG_nn hCφ.le
  set C_K : ℝ := √2 * MU0 + √(4 * (π - a - a)) * Cφ * MG_op
  have hC_K_nn : 0 ≤ C_K := by
    have : 0 ≤ π - a - a := by linarith
    positivity
  set C_w_sq : ℝ := C_K ^ 2 / (2 * c)
  have hC_w_sq_nn : 0 ≤ C_w_sq := by positivity
  set C_s : ℝ := Cφ * √(π - a - a)
  have hC_s_nn : 0 ≤ C_s := by
    have : 0 ≤ π - a - a := by linarith
    positivity
  set C_e_fac : ℝ := (2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c⁻¹) * (1 + c⁻¹) * C_s
  have hC_e_fac_nn : 0 ≤ C_e_fac := by positivity
  set C_L2 : ℝ := max C_e_fac (c⁻¹ * (C_e_fac + C_s))
  have hC_L2_nn : 0 ≤ C_L2 := le_trans hC_e_fac_nn (le_max_left _ _)
  set L₀ : ℝ := max 1 (max (j : ℝ) μ₀⁻¹)
  have hL₀1 : 1 ≤ L₀ := le_max_left _ _
  have hj_le_L₀ : (j : ℝ) ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hμ₀_L₀ : μ₀⁻¹ ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  -- Build `Cmode : ℕ → ℝ` via `torus_modeAB_bootstrap`
  have hCmode_ex := fun m : ℕ =>
    torus_modeAB_bootstrap hF (show 1 ≤ j by omega) hk hL₀1 hj_le_L₀ hμ₀_L₀ hCφ hC_L2_nn hφ_abs_all m
  choose Cmode hCmode_pos hCmode_prop using hCmode_ex
  refine ⟨L₀, Cmode, hL₀1, hCmode_pos, ?_⟩
  intro L q Pv hL hcr g₁ g₂ hg1_odd hg2_even hg_cd_all
  have hL1 : 1 ≤ L := le_trans hL₀1 hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨hμ_pos, (inv_anti₀ hL0 hpow).trans ?_⟩
    rw [inv_le_comm₀ hL0 hF.μ₀_pos]; exact le_trans hμ₀_L₀ hL
  set P : Profile := fam μ
  set S : Shear := torusShear P
  set κ : ℝ := (k : ℝ)
  set γ : ℝ := (j : ℝ) * μ / (k : ℝ)
  have hP : P.IsTorus := hF.torus μ hμ_mem
  have hlo_eq : P.lo = a := hF.lo_eq μ hμ_mem
  have hhi_eq : P.hi = π - a := hF.hi_eq μ hμ_mem
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hab : P.lo ≤ P.hi := hlt.le
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ, μ]
    have hj_le_L12 : (j : ℝ) ≤ L ^ 12 := (le_trans hj_le_L₀ hL).trans hpow
    have h1 : (j : ℝ) * (L ^ 12)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact hj_le_L12
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hk_ge1).trans (by rwa [div_one])
  -- Construct CLMs `D, K` via `shear_opD_opK_clm`
  have hforms := hF.forms μ hμ_mem k hk
  obtain ⟨_, _, hU_cd0, hU_bdd0⟩ := hPU0 μ hμ_mem
  have hU_bdd : ∀ y ∈ P.Eplus, |S.U y| ≤ MU0 := fun y _ => by simpa [S, torusShear] using hU_bdd0 0 le_rfl y
  have hφ_bdd : ∀ y ∈ P.Eplus, |P.φ y| ≤ Cφ := fun y _ => hφ_abs_all μ hμ_mem y
  have hK_ev : ∀ y ∈ P.Eplus, MemLp (fun t => S.g κ (y - t) + S.g κ (y + t)) 2 (volume.restrict P.Eplus) ∧
      ∫ t in P.lo..P.hi, (S.g κ (y - t) + S.g κ (y + t)) ^ 2 ≤ MG ^ 2 := fun y hy => by
    simp only [S, torusShear, Profile.Eplus, hlo_eq, hhi_eq] at hy ⊢
    exact hMG_ev y hy
  have hg_mem_L2 : ∀ y ∈ P.Eplus,
      MemLp (fun t => S.g κ (y - t) + S.g κ (y + t)) 2 (volume.restrict P.Eplus) ∧
      MemLp (fun t => S.g κ (y - t) - S.g κ (y + t)) 2 (volume.restrict P.Eplus) := fun y hy => by
    refine ⟨(hK_ev y hy).1, (hK_ev y hy).1.mono' (((WaveKernel.measurable_gkerT κ).comp (measurable_const.sub measurable_id)).sub
      ((WaveKernel.measurable_gkerT κ).comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_⟩
    filter_upwards with t
    dsimp only [S, torusShear]
    rw [Real.norm_eq_abs]
    have h1 := WaveKernel.gkerT_nonneg κ (y - t)
    have h2 := WaveKernel.gkerT_nonneg κ (y + t)
    rw [abs_le]; constructor <;> linarith
  have hG_abs_op : ∀ e, S.L2 e → ∀ y ∈ P.Eplus,
      |S.Gev κ (fun t => P.φ t * e t) y| ≤ MG_op * √(S.ip e e) ∧
      |S.God κ (fun t => P.φ t * e t) y| ≤ MG_op * √(S.ip e e) := by
    intro e he y hy
    have hφe_L2 : S.L2 (fun t => P.φ t * e t) :=
      WaveKernel.L2_mul_bdd hP.φ_smooth.continuous.measurable.aestronglyMeasurable hφ_bdd he
    have hip_φe : ∫ t in P.lo..P.hi, (P.φ t * e t) ^ 2 ≤ Cφ ^ 2 * S.ip e e := by
      have h1 : ∫ t in P.lo..P.hi, (P.φ t * e t) ^ 2 ≤ ∫ t in P.lo..P.hi, Cφ ^ 2 * (e t * e t) := by
        refine intervalIntegral.integral_mono_on hab
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hφe_L2.integrable_sq)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((he.integrable_mul he).const_mul _)) fun t ht => ?_
        have hsq : P.φ t ^ 2 ≤ Cφ ^ 2 := by rw [← sq_abs (P.φ t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd t ht) 2
        rw [mul_pow, ← sq]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h1
      have hip_eq : S.ip e e = 2 * ∫ t in P.lo..P.hi, e t * e t := rfl
      have hnn : 0 ≤ ∫ t in P.lo..P.hi, e t * e t := intervalIntegral.integral_nonneg hab fun t _ => mul_self_nonneg _
      nlinarith [sq_nonneg Cφ]
    have hbd_of : ∀ (Kfn : ℝ → ℝ), MemLp Kfn 2 (volume.restrict P.Eplus) →
        (∀ t ∈ P.Eplus, |Kfn t| ≤ S.g κ (y - t) + S.g κ (y + t)) →
        |∫ t in P.lo..P.hi, Kfn t * (P.φ t * e t)| ≤ MG_op * √(S.ip e e) := by
      intro Kfn hK_m hK_le
      have hcs := WaveKernel.abs_intervalIntegral_mul_le hab hK_m hφe_L2
      have hK_sq : ∫ t in P.lo..P.hi, Kfn t ^ 2 ≤ MG ^ 2 := by
        refine (intervalIntegral.integral_mono_on hab
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hK_m.integrable_sq)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hK_ev y hy).1.integrable_sq) fun t ht => ?_).trans (hK_ev y hy).2
        rw [← sq_abs (Kfn t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_le t ht) 2
      calc |∫ t in P.lo..P.hi, Kfn t * (P.φ t * e t)|
          ≤ √(∫ t in P.lo..P.hi, Kfn t ^ 2) * √(∫ t in P.lo..P.hi, (P.φ t * e t) ^ 2) := hcs
        _ ≤ √(MG ^ 2) * √(Cφ ^ 2 * S.ip e e) :=
            mul_le_mul (Real.sqrt_le_sqrt hK_sq) (Real.sqrt_le_sqrt hip_φe) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = MG * (Cφ * √(S.ip e e)) := by rw [Real.sqrt_sq hMG_nn, Real.sqrt_mul (sq_nonneg Cφ), Real.sqrt_sq hCφ.le]
        _ = MG_op * √(S.ip e e) := by dsimp only [MG_op]; ring
    refine ⟨hbd_of _ (hg_mem_L2 y hy).1 fun t _ => ?_, hbd_of _ (hg_mem_L2 y hy).2 fun t _ => ?_⟩
    · dsimp only [S, torusShear]
      rw [abs_of_nonneg (add_nonneg (WaveKernel.gkerT_nonneg κ _) (WaveKernel.gkerT_nonneg κ _))]
    · dsimp only [S, torusShear]
      have h1 := WaveKernel.gkerT_nonneg κ (y - t); have h2 := WaveKernel.gkerT_nonneg κ (y + t)
      rw [abs_le]; constructor <;> linarith
  have hg_L2_unif : ∀ y ∈ S.P.Eplus,
      ∫ t in S.P.Eplus, |S.g κ (y - t) + S.g κ (y + t)| ^ 2 ≤ MG ^ 2 ∧
      ∫ t in S.P.Eplus, |S.g κ (y - t) - S.g κ (y + t)| ^ 2 ≤ MG ^ 2 := fun y hy => by
    simp only [sq_abs]
    have hset : ∀ f : ℝ → ℝ, ∫ t in S.P.Eplus, f t = ∫ t in P.lo..P.hi, f t := fun f => by
      rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]; rfl
    rw [hset, hset]
    refine ⟨(hK_ev y hy).2, (intervalIntegral.integral_mono_on hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg_mem_L2 y hy).2.integrable_sq)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hK_ev y hy).1.integrable_sq) fun t _ => ?_).trans (hK_ev y hy).2⟩
    dsimp only [S, torusShear]
    have h1 := WaveKernel.gkerT_nonneg κ (y - t); have h2 := WaveKernel.gkerT_nonneg κ (y + t)
    nlinarith
  have hU_meas : AEStronglyMeasurable S.U (volume.restrict P.Eplus) := hU_cd0.continuous.aestronglyMeasurable
  obtain ⟨D, K, hD_coe, hK_coe, hD_sym, hK_sym, hK_norm_le⟩ := shear_opD_opK_clm hab
    (by linarith : 0 ≤ MU0) hCφ.le hMG_op_nn hU_meas hU_bdd hP.φ_smooth.continuous.measurable hφ_bdd
    (fun v => WaveKernel.gkerT_even κ v) (WaveKernel.measurable_gkerT κ)
    hg_mem_L2 hG_abs_op
    (fun e he => (hforms e he).1) (fun e he => (hforms e he).2.1)
    (fun u v hu hv => (shear_Gev_God_symm hab hCφ.le hMG_nn hP.φ_smooth.continuous.measurable hφ_bdd
      (fun v => WaveKernel.gkerT_even κ v) (WaveKernel.measurable_gkerT κ)
      hg_mem_L2 hg_L2_unif hu hv).1)
    (fun u v hu hv => (shear_Gev_God_symm hab hCφ.le hMG_nn hP.φ_smooth.continuous.measurable hφ_bdd
      (fun v => WaveKernel.gkerT_even κ v) (WaveKernel.measurable_gkerT κ)
      hg_mem_L2 hg_L2_unif hu hv).2)
  have habS : S.P.lo ≤ S.P.hi := hab
  have hK_coerc : ∀ u : ModeH S.P, c * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ := fun u => by
    have h1 := (hforms u (Lp.memLp u)).2.2.2.1
    change c * S.ip u u ≤ S.ip u (S.opK κ 0 u) at h1
    rw [ip_self_eq_two_norm_sq habS, ← WaveKernel.ip_congr_ae_right habS (hK_coe u),
      ip_eq_two_inner habS, real_inner_comm] at h1
    linarith
  -- RHS vectors `s₁, s₂ ∈ ModeH S.P`
  have hg1_cont0 : ContinuousOn g₁ P.Eplus :=
    (hg_cd_all 0).1.continuousOn.mono fun y hy => by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy
  have hg2_cont0 : ContinuousOn g₂ P.Eplus :=
    (hg_cd_all 0).2.continuousOn.mono fun y hy => by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy
  have : IsFiniteMeasure (volume.restrict S.P.Eplus) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hs1_L2 : S.L2 (fun y => P.φ y * g₁ y / κ) := by
    have hc1 : ContinuousOn (fun y => P.φ y * g₁ y / κ) P.Eplus :=
      (hP.φ_smooth.continuous.continuousOn.mul hg1_cont0).div_const κ
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
    exact MemLp.of_bound (hc1.aestronglyMeasurable measurableSet_Icc) M1 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hM1 y hy)
  have hs2_L2 : S.L2 (fun y => P.φ y * g₂ y / κ) := by
    have hc2 : ContinuousOn (fun y => P.φ y * g₂ y / κ) P.Eplus :=
      (hP.φ_smooth.continuous.continuousOn.mul hg2_cont0).div_const κ
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
    exact MemLp.of_bound (hc2.aestronglyMeasurable measurableSet_Icc) M2 (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hM2 y hy)
  set s₁ : ModeH S.P := hs1_L2.toLp (fun y => P.φ y * g₁ y / κ)
  set s₂ : ModeH S.P := hs2_L2.toLp (fun y => P.φ y * g₂ y / κ)
  have hs_norm_le : ∀ {Mg : ℝ}, 0 ≤ Mg → (∀ y ∈ P.E, |g₁ y| ≤ Mg ∧ |g₂ y| ≤ Mg) →
      ‖s₁‖ ≤ C_s * Mg ∧ ‖s₂‖ ≤ C_s * Mg := by
    intro Mg hMg hgb
    have hnorm_of : ∀ (g : ℝ → ℝ) (hs : S.L2 (fun y => P.φ y * g y / κ)),
        (∀ y ∈ P.E, |g y| ≤ Mg) → ‖hs.toLp (fun y => P.φ y * g y / κ)‖ ≤ C_s * Mg := by
      intro g hs hg
      have hsq : 2 * ‖hs.toLp (fun y => P.φ y * g y / κ)‖ ^ 2 ≤ 2 * (C_s * Mg) ^ 2 := by
        rw [← ip_self_eq_two_norm_sq habS,
          WaveKernel.ip_congr_ae_left habS (MemLp.coeFn_toLp hs),
          WaveKernel.ip_congr_ae_right habS (MemLp.coeFn_toLp hs)]
        unfold Shear.ip
        have hmono : ∫ y in P.lo..P.hi, (P.φ y * g y / κ) * (P.φ y * g y / κ) ≤
            ∫ _ in P.lo..P.hi, (Cφ * Mg) ^ 2 := by
          refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun y hy => ?_
          · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hs.integrable_mul hs)
          · have hyE : y ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy
            have h1 : |P.φ y * g y / κ| ≤ Cφ * Mg := by
              rw [abs_div, abs_mul, abs_of_pos hk_pos]
              calc |P.φ y| * |g y| / κ ≤ Cφ * Mg / 1 := by
                    exact div_le_div₀ (by positivity) (mul_le_mul (hφ_bdd y hy) (hg y hyE) (abs_nonneg _) hCφ.le)
                      zero_lt_one hk_ge1
                _ = Cφ * Mg := div_one _
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq, sq_abs] using h2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hCs_sq : (C_s * Mg) ^ 2 = (P.hi - P.lo) * (Cφ * Mg) ^ 2 := by
          simp only [C_s, hlo_eq, hhi_eq, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ π - a - a)]; ring
        change 2 * ∫ y in P.lo..P.hi, (P.φ y * g y / κ) * (P.φ y * g y / κ) ≤ 2 * (C_s * Mg) ^ 2
        rw [hCs_sq]; linarith
      have hsq' : ‖hs.toLp (fun y => P.φ y * g y / κ)‖ ^ 2 ≤ (C_s * Mg) ^ 2 := by linarith
      nlinarith [norm_nonneg (hs.toLp (fun y => P.φ y * g y / κ)), mul_nonneg hC_s_nn hMg]
    exact ⟨hnorm_of g₁ hs1_L2 (fun y hy => (hgb y hy).1), hnorm_of g₂ hs2_L2 (fun y hy => (hgb y hy).2)⟩
  set fac : ℝ := if k = 1 then (L ^ 12) ^ 2 else 1
  -- Solve `(eLp, fLp)` in `ModeH S.P` (split `k = 1` vs `k ≥ 2`)
  have hsol_Lp : ∃ eLp fLp : ModeH S.P,
      γ • eLp - K fLp = s₁ ∧ γ • fLp + D eLp = s₂ ∧
      ∀ {Mg : ℝ}, 0 ≤ Mg → (∀ y ∈ P.E, |g₁ y| ≤ Mg ∧ |g₂ y| ≤ Mg) →
        ‖eLp‖ ≤ C_L2 * fac * Mg ∧ ‖fLp‖ ≤ C_L2 * fac * Mg := by
    by_cases hk1 : k = 1
    · subst hk1
      have hκ1 : κ = 1 := by simp [κ]
      have hγ_eq : γ = (j : ℝ) * μ := by simp [γ]
      obtain ⟨q', Pv', hcr', hcomp', _, _⟩ := hF.first μ hμ_mem
      obtain ⟨_, _, hP_ae⟩ := hF.first_unique μ hμ_mem μ μ q q' Pv Pv' hcr hcr'
      set wLp : ModeH S.P := μ • (hcr.q_L2.toLp q)
      set PLp : ModeH S.P := hcr.P_L2.toLp Pv
      have hw_ae : (wLp : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] fun y => μ * q y :=
        (Lp.coeFn_smul μ (hcr.q_L2.toLp q)).trans
          ((MemLp.coeFn_toLp hcr.q_L2).mono fun y hy => by simp [Pi.smul_apply, smul_eq_mul, hy])
      have hDw : D wLp = -(μ ^ 2) • PLp := by
        apply Lp.ext
        have h1 : (D wLp : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] fun y => μ * S.opD 1 0 q y := by
          have hae := hD_coe wLp; rw [hκ1] at hae
          have hD_congr : S.opD 1 0 wLp =ᵐ[volume.restrict P.Eplus] S.opD 1 0 (fun y => μ * q y) := by
            filter_upwards [hw_ae] with y hy
            unfold Shear.opD Shear.Gev
            rw [hy, intervalIntegral.integral_of_le habS, setIntegral_congr_set Ioc_ae_eq_Icc,
              intervalIntegral.integral_of_le habS, setIntegral_congr_set Ioc_ae_eq_Icc]
            congr 2; refine integral_congr_ae ?_; filter_upwards [hw_ae] with t ht; rw [ht]
          exact hae.trans (hD_congr.trans (Eventually.of_forall fun y => WaveKernel.opD_smul S 1 0 μ q y))
        have h2 : ((-(μ ^ 2) • PLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] fun y => -(μ ^ 2) * Pv y :=
          (Lp.coeFn_smul (-(μ ^ 2)) PLp).trans
            ((MemLp.coeFn_toLp hcr.P_L2).mono fun y hy => by
              dsimp only [PLp]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hy])
        refine Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans ?_ h2.symm)
        filter_upwards [hcr.eqD] with y hy; rw [hy]; ring
      have hKP : K PLp = wLp := by
        apply Lp.ext
        have h1 : (K PLp : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] S.opK 1 0 Pv := by
          have hae := hK_coe PLp; rw [hκ1] at hae
          have hP_coe := MemLp.coeFn_toLp hcr.P_L2
          refine hae.trans ?_
          filter_upwards [hP_coe] with y hy
          unfold Shear.opK Shear.God
          rw [hy, intervalIntegral.integral_of_le habS, setIntegral_congr_set Ioc_ae_eq_Icc,
            intervalIntegral.integral_of_le habS, setIntegral_congr_set Ioc_ae_eq_Icc]
          congr 2; refine integral_congr_ae ?_; filter_upwards [hP_coe] with t ht; rw [ht]
        exact Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans hcr.eqK hw_ae.symm)
      have hwP : ⟪wLp, PLp⟫_ℝ = 1 / 2 := by
        have h1 : S.ip q (S.opD 1 0 q) = -μ * S.ip q Pv := by
          rw [WaveKernel.ip_congr_ae_right habS hcr.eqD, WaveKernel.ip_smul_right]
        have hqP : μ * S.ip q Pv = 1 := by linarith [hcr.norm]
        have hip : S.ip wLp PLp = 1 := by
          rw [WaveKernel.ip_congr_ae_left habS hw_ae, WaveKernel.ip_congr_ae_right habS (MemLp.coeFn_toLp hcr.P_L2),
            WaveKernel.ip_smul_left]; exact hqP
        rw [ip_eq_two_inner habS] at hip; linarith
      have hDperp : ∀ u : ModeH S.P, ⟪u, PLp⟫_ℝ = 0 → c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ := fun u huP => by
        have hip0 : S.ip u Pv' = 0 := by
          rw [← WaveKernel.ip_congr_ae_right habS hP_ae, ← WaveKernel.ip_congr_ae_right habS (MemLp.coeFn_toLp hcr.P_L2),
            ip_eq_two_inner habS, huP, mul_zero]
        have h1 := hcomp' u (Lp.memLp u) hip0
        change c * S.ip u u ≤ S.ip u (S.opD 1 0 u) at h1
        rw [ip_self_eq_two_norm_sq habS, ← hκ1, ← WaveKernel.ip_congr_ae_right habS (hD_coe u),
          ip_eq_two_inner habS, real_inner_comm] at h1
        linarith
      have hw_norm_sq : ‖wLp‖ ^ 2 ≤ C_w_sq := by
        have hP_sq : ‖PLp‖ ^ 2 ≤ (2 * c)⁻¹ := by
          have h1 := hK_coerc PLp; rw [hKP, hwP] at h1
          rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; linarith
        have hK_norm : ‖K PLp‖ ^ 2 ≤ C_K ^ 2 * ‖PLp‖ ^ 2 := by
          have h1 : ‖K PLp‖ ≤ C_K * ‖PLp‖ := by
            have := hK_norm_le PLp; change ‖K PLp‖ ≤ (√2 * MU0 + √(4 * (P.hi - P.lo)) * Cφ * MG_op) * ‖PLp‖ at this
            rwa [hlo_eq, hhi_eq] at this
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [mul_pow] at hsq
        rw [← hKP]
        exact hK_norm.trans ((mul_le_mul_of_nonneg_left hP_sq (sq_nonneg _)).trans
          (by dsimp only [C_w_sq]; rw [div_eq_mul_inv]))
      obtain ⟨eLp, fLp, heq1, heq2, he_n, hf_n⟩ := WaveInvert.solve_resonant_pair
        hc hμ_pos hj hD_sym hK_sym hK_coerc hDw hKP hwP hDperp s₁ s₂
      rw [← hγ_eq] at heq1 heq2
      refine ⟨eLp, fLp, heq1, heq2, fun {Mg} hMg hgb => ?_⟩
      obtain ⟨hs1_le, hs2_le⟩ := hs_norm_le hMg hgb
      have hfac_eq : fac = (L ^ 12) ^ 2 := by dsimp only [fac]; simp
      have hμ_inv_sq : μ ^ 2 = fac⁻¹ := by dsimp only [μ]; rw [hfac_eq, inv_pow]
      have hfac1 : 1 ≤ fac := by rw [hfac_eq]; exact one_le_pow₀ (one_le_pow₀ hL1)
      have hjμ_le1 : (j : ℝ) * μ ≤ 1 := by rwa [← hγ_eq]
      have he_le : ‖eLp‖ ≤ C_e_fac * fac * Mg := by
        have h1 : 2 * ‖wLp‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) + c⁻¹ ≤
            (2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c⁻¹) * fac := by
          have hdiv_eq : 2 * ‖wLp‖ ^ 2 / (((j : ℝ) ^ 2 - 1) * μ ^ 2) =
              (2 * ‖wLp‖ ^ 2 / ((j : ℝ) ^ 2 - 1)) * fac := by
            rw [hμ_inv_sq]; field_simp [hj2_pos.ne', (by positivity : fac ≠ 0)]
          rw [hdiv_eq, add_mul]
          have hfirst : 2 * ‖wLp‖ ^ 2 / ((j : ℝ) ^ 2 - 1) ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) := by gcongr
          have hsec : c⁻¹ ≤ c⁻¹ * fac := by nlinarith [inv_pos.mpr hc]
          nlinarith [mul_le_mul_of_nonneg_right hfirst (by positivity : 0 ≤ fac)]
        have h2 : ‖s₂‖ + (j : ℝ) * μ * c⁻¹ * ‖s₁‖ ≤ (1 + c⁻¹) * C_s * Mg := by
          have hjm : (j : ℝ) * μ * c⁻¹ * ‖s₁‖ ≤ 1 * c⁻¹ * (C_s * Mg) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hjμ_le1 (inv_nonneg.mpr hc.le)) hs1_le
              (norm_nonneg _) (by positivity)
          linarith
        exact he_n.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by
          dsimp only [C_e_fac]; ring_nf; exact le_rfl))
      have hf_le : ‖fLp‖ ≤ C_L2 * fac * Mg := by
        have h1 : (j : ℝ) * μ * ‖eLp‖ + ‖s₁‖ ≤ (C_e_fac + C_s) * fac * Mg := by
          have ha1 : (j : ℝ) * μ * ‖eLp‖ ≤ 1 * (C_e_fac * fac * Mg) :=
            mul_le_mul hjμ_le1 he_le (norm_nonneg _) zero_le_one
          have hb1 : ‖s₁‖ ≤ C_s * fac * Mg := hs1_le.trans (by
            rw [show C_s * fac * Mg = fac * (C_s * Mg) by ring]
            exact le_mul_of_one_le_left (mul_nonneg hC_s_nn hMg) hfac1)
          linarith only [ha1, hb1]
        calc ‖fLp‖ ≤ c⁻¹ * ((j : ℝ) * μ * ‖eLp‖ + ‖s₁‖) := hf_n
          _ ≤ c⁻¹ * ((C_e_fac + C_s) * fac * Mg) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
          _ = (c⁻¹ * (C_e_fac + C_s)) * (fac * Mg) := by ring
          _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_right C_e_fac _) (mul_nonneg (by positivity) hMg)
          _ = C_L2 * fac * Mg := by ring
      have hfac_nn : 0 ≤ fac := le_trans zero_le_one hfac1
      exact ⟨calc ‖eLp‖ ≤ C_e_fac * fac * Mg := he_le
        _ = C_e_fac * (fac * Mg) := by ring
        _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_left C_e_fac _) (mul_nonneg hfac_nn hMg)
        _ = C_L2 * fac * Mg := by ring, hf_le⟩
    · have hk2 : 2 ≤ k := by omega
      have hD_coerc : ∀ u : ModeH S.P, c * ‖u‖ ^ 2 ≤ ⟪D u, u⟫_ℝ := fun u => by
        have h1 := hF.high μ hμ_mem k hk2 u (Lp.memLp u)
        change c * S.ip u u ≤ S.ip u (S.opD κ 0 u) at h1
        rw [ip_self_eq_two_norm_sq habS, ← WaveKernel.ip_congr_ae_right habS (hD_coe u),
          ip_eq_two_inner habS, real_inner_comm] at h1
        linarith
      obtain ⟨eLp, fLp, heq1, heq2, he_n, hf_n⟩ := WaveInvert.solve_coercive_pair
        hc hγ_pos.le hD_sym hD_coerc hK_sym hK_coerc s₁ s₂
      refine ⟨eLp, fLp, heq1, heq2, fun {Mg} hMg hgb => ?_⟩
      obtain ⟨hs1_le, hs2_le⟩ := hs_norm_le hMg hgb
      have hfac_eq : fac = 1 := by dsimp only [fac]; simp [hk1]
      have he_le : ‖eLp‖ ≤ C_e_fac * fac * Mg := by
        have h1 : c⁻¹ ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) + c⁻¹ := by
          have : 0 ≤ 2 * C_w_sq / ((j : ℝ) ^ 2 - 1) := by positivity
          linarith
        have h2 : ‖s₂‖ + γ * c⁻¹ * ‖s₁‖ ≤ (1 + c⁻¹) * C_s * Mg := by
          have hga : γ * c⁻¹ * ‖s₁‖ ≤ 1 * c⁻¹ * (C_s * Mg) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hγ_le1 (inv_nonneg.mpr hc.le)) hs1_le
              (norm_nonneg _) (by positivity)
          linarith only [hs2_le, hga]
        rw [hfac_eq, mul_one]
        exact he_n.trans ((mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by
          dsimp only [C_e_fac]; ring_nf; exact le_rfl))
      have hf_le : ‖fLp‖ ≤ C_L2 * fac * Mg := by
        have h1 : γ * ‖eLp‖ + ‖s₁‖ ≤ (C_e_fac + C_s) * fac * Mg := by
          have ha1 : γ * ‖eLp‖ ≤ 1 * (C_e_fac * fac * Mg) := mul_le_mul hγ_le1 he_le (norm_nonneg _) zero_le_one
          have hb1 : ‖s₁‖ ≤ C_s * fac * Mg := by rw [hfac_eq, mul_one]; exact hs1_le
          linarith only [ha1, hb1]
        calc ‖fLp‖ ≤ c⁻¹ * (γ * ‖eLp‖ + ‖s₁‖) := hf_n
          _ ≤ c⁻¹ * ((C_e_fac + C_s) * fac * Mg) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
          _ = (c⁻¹ * (C_e_fac + C_s)) * (fac * Mg) := by ring
          _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_right C_e_fac _) (by rw [hfac_eq, one_mul]; exact hMg)
          _ = C_L2 * fac * Mg := by ring
      have hfacMg : 0 ≤ fac * Mg := by rw [hfac_eq, one_mul]; exact hMg
      exact ⟨calc ‖eLp‖ ≤ C_e_fac * fac * Mg := he_le
        _ = C_e_fac * (fac * Mg) := by ring
        _ ≤ C_L2 * (fac * Mg) := mul_le_mul_of_nonneg_right (le_max_left C_e_fac _) hfacMg
        _ = C_L2 * fac * Mg := by ring, hf_le⟩
  obtain ⟨eLp, fLp, heq1_Lp, heq2_Lp, hLp_norm⟩ := hsol_Lp
  have heq1_ae : ∀ᵐ y ∂(volume.restrict P.Eplus), γ * eLp y - S.opK κ 0 fLp y = P.φ y * g₁ y / κ := by
    have hL' : ((γ • eLp - K fLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] fun y => γ * eLp y - S.opK κ 0 fLp y := by
      filter_upwards [Lp.coeFn_sub (γ • eLp) (K fLp), Lp.coeFn_smul γ eLp, hK_coe fLp] with y hsub hsm hK
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hK]
    exact hL'.symm.trans ((by rw [heq1_Lp] : ((γ • eLp - K fLp : ModeH S.P) : ℝ → ℝ) = (s₁ : ℝ → ℝ)) ▸ MemLp.coeFn_toLp hs1_L2)
  have heq2_ae : ∀ᵐ y ∂(volume.restrict P.Eplus), γ * fLp y + S.opD κ 0 eLp y = P.φ y * g₂ y / κ := by
    have hL' : ((γ • fLp + D eLp : ModeH S.P) : ℝ → ℝ) =ᵐ[volume.restrict P.Eplus] fun y => γ * fLp y + S.opD κ 0 eLp y := by
      filter_upwards [Lp.coeFn_add (γ • fLp) (D eLp), Lp.coeFn_smul γ fLp, hD_coe eLp] with y hadd hsm hD
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hD]
    exact hL'.symm.trans ((by rw [heq2_Lp] : ((γ • fLp + D eLp : ModeH S.P) : ℝ → ℝ) = (s₂ : ℝ → ℝ)) ▸ MemLp.coeFn_toLp hs2_L2)
  have hU_pos : ∀ y ∈ P.Eplus, 0 < S.U y := fun y hy => lt_of_lt_of_le hc (hF.U_lower μ hμ_mem y hy)
  obtain ⟨hφA, hφB, hAB_unw⟩ := modeAB_solves hlo hab hU_pos hγ_pos heq1_ae heq2_ae
  set A : ℝ → ℝ := modeA S κ γ eLp fLp g₁ g₂
  set B : ℝ → ℝ := modeB S κ γ eLp fLp g₁ g₂
  have hAB_par := fun y => modeA_odd_modeB_even (S := S) (hF.U_odd μ hμ_mem) (κ := κ) (γ := γ) (e := eLp) (f := fLp) hg1_odd hg2_even y
  refine ⟨A, B, fun y => (hAB_par y).1, fun y => (hAB_par y).2, ?_, ?_⟩
  · intro y hy
    have hunw := hAB_unw y hy
    have hκγ : κ * γ = (j : ℝ) * μ := by dsimp only [κ, γ]; field_simp [hk_pos.ne']
    have hφA_sq : (fun t => S.P.φ t * (S.P.φ t * A t)) = fun t => P.φ t ^ 2 * A t :=
      funext fun t => by simp only [S, torusShear]; ring
    have hφB_sq : (fun t => S.P.φ t * (S.P.φ t * B t)) = fun t => P.φ t ^ 2 * B t :=
      funext fun t => by simp only [S, torusShear]; ring
    have hSU : S.U y = torusU P y := rfl
    rw [hφA_sq, hφB_sq, hSU] at hunw
    constructor
    · have hmul := congrArg (κ * ·) hunw.1
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hmul
      linear_combination hmul - A y * hκγ
    · have hmul := congrArg (κ * ·) hunw.2
      rw [mul_div_cancel₀ _ hk_pos.ne'] at hmul
      linear_combination hmul - B y * hκγ
  · intro m Mg hMg hg_bdd
    have hLp_nm := hLp_norm hMg (fun y hy => by simpa [iteratedDerivWithin_zero] using hg_bdd 0 (Nat.zero_le (m + 3)) y hy)
    exact hCmode_prop m L eLp fLp g₁ g₂ Mg hL hMg (Lp.memLp eLp) (Lp.memLp fLp) hg1_odd hg2_even
      (hg_cd_all (m + 3)).1 (hg_cd_all (m + 3)).2 hg_bdd hφA hφB
      (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_nm.1 2) (by norm_num))
      (by rw [ip_self_eq_two_norm_sq hab]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLp_nm.2 2) (by norm_num))

end SQG.WaveMode
