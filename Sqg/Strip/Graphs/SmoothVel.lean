import Sqg.Strip.Graphs.NearPot
import Sqg.Strip.Graphs.Legendre
import Sqg.Strip.Graphs.StripExt
import Sqg.Strip.Graphs.FlatCut
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Graph Velocity Estimates (`kernel_smoothV` and `kernel_cut_vs_full` Part 2)

Proves the Legendre multilinear expansion `(e:expansion)` (`sqg.tex` l.1097–1106) for the
cut-off graph velocity `𝒱_d(Z) - 𝒱_d(0)` and its cut-off differences `d₁ ≤ d₂`, together
with:
1. General Banach-space dominated-differentiation lemmas for integrals (`contDiff_integral_of_dominated`)
   and uniformly dominated series (`contDiff_tsum_of_dominated`),
2. Binomial `C^{m+1}` bound on `a ↦ (Z̃ a - Z̃ (a - z))^k`,
3. Uniform-in-`d` `C^{m+1}` bound `‖𝒱_d(Z) - 𝒱_d(0)‖_{C^{m+1}} ≤ C_m δ` (`SQG.kernel_smoothV`),
4. `O(δ / d₁)` `C^{m+1}` bound on `(𝒱_{d₁}(Z) - 𝒱_{d₁}(0)) - (𝒱_{d₂}(Z) - 𝒱_{d₂}(0))` and its
   `d₂ → ∞` limit (`SQG.kernel_cut_vs_full` Part 2, and `SQG.kernel_smoothV` for `k = none`).
-/

open MeasureTheory Set Filter Topology Real Finset
open scoped ContDiff

noncomputable section

namespace SQG.SmoothVel

open SQG.NearPot SQG.Legendre

private lemma _root_.SQG.GevreyBump.zero_of_ge_one (ϱ : GevreyBump) {x : ℝ} (hx : 1 ≤ |x|) :
    ϱ.toFun x = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  exact hsupp x (hr.le.trans hx)

private lemma measurable_rad : Measurable rad :=
  (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable

private lemma measurable_unitDir : Measurable unitDir := by
  unfold unitDir
  exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).measurable.div
    (Complex.continuous_ofReal.measurable.comp measurable_rad)

private lemma measurable_K1 (n : ℕ) : Measurable (K1 n) := by
  unfold K1 Lpoly
  refine (measurable_rad.inv.pow_const (n + 1)).mul ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact Complex.continuous_re.measurable.comp
    ((measurable_unitDir.pow_const j).mul ((Complex.continuous_conj.measurable.comp measurable_unitDir).pow_const (n - j)))

private lemma measurable_K2 (n : ℕ) : Measurable (K2 n) := by
  unfold K2
  have hconj : Measurable (fun z => starRingEnd ℂ (unitDir z)) :=
    Complex.continuous_conj.measurable.comp measurable_unitDir
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  have ht1 : Measurable (fun z => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
      (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) :=
    (((measurable_const.mul measurable_fst).mul (measurable_rad.inv.pow_const (n + 3))).mul
      (Complex.continuous_re.measurable.comp ((measurable_unitDir.pow_const j).mul (hconj.pow_const (n - j)))))
  have ht2 : Measurable (fun z => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact measurable_const
    · simp only [hj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir.pow_const (j - 1))).mul (hconj.pow_const (n - j))))
  have ht3 : Measurable (fun z => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) := by
    by_cases hnj0 : n - j = 0
    · simp only [hnj0, ↓reduceIte]; exact measurable_const
    · simp only [hnj0, ↓reduceIte]
      exact (measurable_const.mul (measurable_rad.inv.pow_const (n + 2))).mul
        (Complex.continuous_re.measurable.comp
          ((measurable_const.mul (measurable_unitDir.pow_const j)).mul (hconj.pow_const (n - j - 1))))
  exact (ht1.add ht2).add ht3

/-! ### 1. General Banach-Space `ContDiff` Under Integrals and Dominated Series -/

/-- General dominated differentiation under the Bochner integral on `ℝ × ℝ` to arbitrary order `k`. -/
lemma contDiff_integral_of_dominated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure (ℝ × ℝ)} {B : ℝ × ℝ → ℝ} (hB : Integrable B μ)
    (_hB_nn : ∀ z, 0 ≤ B z) :
    ∀ (k : ℕ) (F : (ℝ × ℝ) → (ℝ × ℝ) → E),
      (∀ z, ContDiff ℝ k (fun a => F a z)) →
      (∀ i ≤ k, ∀ a : ℝ × ℝ, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) μ) →
      (∀ i ≤ k, ∀ᵐ z ∂μ, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z) →
      ContDiff ℝ k (fun a => ∫ z, F a z ∂μ) ∧
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => ∫ z, F x z ∂μ) a‖ ≤ ∫ z, B z ∂μ := by
  intro k
  induction k generalizing E with
  | zero =>
    intro F hF_cd hF_meas hF_bd
    have hmeas0 : ∀ a, AEStronglyMeasurable (fun z => F a z) μ := fun a => by
      have hm := hF_meas 0 le_rfl a
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a (Fin.elim0) := by
        ext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hbd0 : ∀ᵐ z ∂μ, ∀ a, ‖F a z‖ ≤ B z := by
      filter_upwards [hF_bd 0 le_rfl] with z hz a
      simpa [norm_iteratedFDeriv_zero] using hz a
    have hcont : Continuous (fun a => ∫ z, F a z ∂μ) :=
      continuous_of_dominated hmeas0 (fun a => hbd0.mono fun z hz => hz a) hB
        (Eventually.of_forall fun z => (contDiff_zero.1 (hF_cd z)))
    refine ⟨contDiff_zero.2 hcont, fun i hi a => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero]
    calc ‖∫ z, F a z ∂μ‖ ≤ ∫ z, ‖F a z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, B z ∂μ := integral_mono_ae
          (hB.mono' (hmeas0 a) (hbd0.mono fun z hz => hz a)).norm hB (hbd0.mono fun z hz => hz a)
  | succ k ih =>
    intro F hF_cd hF_meas hF_bd
    have hF_cd' : ∀ z, ContDiff ℝ ((k : WithTop ℕ∞) + 1) (fun a => F a z) := fun z => by
      simpa [Nat.cast_succ] using hF_cd z
    let G : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] E) := fun a z => fderiv ℝ (fun x => F x z) a
    have hG_cd : ∀ z, ContDiff ℝ k (fun a => G a z) := fun z =>
      (contDiff_succ_iff_fderiv.1 (hF_cd' z)).2.2
    -- Identify `iteratedFDeriv ℝ j (G · z) a` norm with `iteratedFDeriv ℝ (j + 1) (F · z) a`!
    have hG_meas : ∀ j ≤ k, ∀ a : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ j (fun x => G x z) a) μ := by
      intro j hj a
      have hm := hF_meas (j + 1) (Nat.succ_le_succ hj) a
      have heq' : (fun z => iteratedFDeriv ℝ j (fun x => G x z) a) =
          fun z => (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E)
            (iteratedFDeriv ℝ (j + 1) (fun x => F x z) a) := by
        funext z
        change iteratedFDeriv ℝ j (fderiv ℝ (fun x => F x z)) a = _
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [heq']
      exact (continuousMultilinearCurryRightEquiv' ℝ j (ℝ × ℝ) E).continuous.comp_aestronglyMeasurable hm
    have hG_bd : ∀ j ≤ k, ∀ᵐ z ∂μ, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ j (fun x => G x z) a‖ ≤ B z := by
      intro j hj
      filter_upwards [hF_bd (j + 1) (Nat.succ_le_succ hj)] with z hz a
      dsimp only [G]
      rw [norm_iteratedFDeriv_fderiv]
      exact hz a
    obtain ⟨hG_int_cd, hG_int_bd⟩ := ih G hG_cd hG_meas hG_bd
    -- Now prove `HasFDerivAt (fun a => ∫ z, F a z ∂μ) (∫ z, G a z ∂μ) a` for all `a`!
    have hmeas0 : ∀ a, AEStronglyMeasurable (fun z => F a z) μ := fun a => by
      have hm := hF_meas 0 (Nat.zero_le _) a
      have heq : (fun z => F a z) = fun z => iteratedFDeriv ℝ 0 (fun x => F x z) a (Fin.elim0) := by
        ext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) E Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hbd0 : ∀ᵐ z ∂μ, ∀ a, ‖F a z‖ ≤ B z := by
      filter_upwards [hF_bd 0 (Nat.zero_le _)] with z hz a
      simpa [norm_iteratedFDeriv_zero] using hz a
    have hG_meas0 : ∀ a, AEStronglyMeasurable (fun z => G a z) μ := fun a => by
      have hm := hG_meas 0 (Nat.zero_le _) a
      have heq : (fun z => G a z) = fun z => iteratedFDeriv ℝ 0 (fun x => G x z) a (Fin.elim0) := by
        funext z; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ →L[ℝ] E) Fin.elim0).continuous.comp_aestronglyMeasurable hm
    have hG_bd0 : ∀ᵐ z ∂μ, ∀ a, ‖G a z‖ ≤ B z := by
      filter_upwards [hG_bd 0 (Nat.zero_le _)] with z hz a
      simpa [norm_iteratedFDeriv_zero] using hz a
    have hhasFDeriv : ∀ a : ℝ × ℝ,
        HasFDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, G a z ∂μ) a := by
      intro a
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) (bound := B)
        (x₀ := a) (s := Metric.ball a 1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
        (Eventually.of_forall hmeas0)
        (hB.mono' (hmeas0 a) (hbd0.mono fun z hz => hz a))
        (hG_meas0 a)
        (hG_bd0.mono fun z hz x _ => hz x)
        hB
        (Eventually.of_forall fun z x _ => ((hF_cd z).differentiable (by simp) x).hasFDerivAt)
    have hcd_succ : ContDiff ℝ (k + 1 : ℕ) (fun a => ∫ z, F a z ∂μ) := by
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun a => (hhasFDeriv a).differentiableAt, fun h => absurd h (by simp), ?_⟩
      have heq_f : fderiv ℝ (fun x => ∫ z, F x z ∂μ) = fun a => ∫ z, G a z ∂μ :=
        funext fun a => (hhasFDeriv a).fderiv
      rw [heq_f]
      exact hG_int_cd
    refine ⟨hcd_succ, fun i hi a => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      calc ‖∫ z, F a z ∂μ‖ ≤ ∫ z, ‖F a z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, B z ∂μ := integral_mono_ae
            (hB.mono' (hmeas0 a) (hbd0.mono fun z hz => hz a)).norm hB (hbd0.mono fun z hz => hz a)
    | succ j =>
      have heq_f : fderiv ℝ (fun x => ∫ z, F x z ∂μ) = fun a => ∫ z, G a z ∂μ :=
        funext fun a => (hhasFDeriv a).fderiv
      rw [← norm_iteratedFDeriv_fderiv, heq_f]
      exact hG_int_bd j (Nat.le_of_succ_le_succ hi) a

/-- General dominated differentiation of a `tsum` on `ℝ × ℝ` to arbitrary order `k`. -/
lemma contDiff_tsum_of_dominated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : ℕ → ℝ} (hu : Summable u) (_hu_nn : ∀ n, 0 ≤ u n) :
    ∀ (k : ℕ) (f : ℕ → (ℝ × ℝ) → E),
      (∀ n, ContDiff ℝ k (f n)) →
      (∀ n, ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (f n) a‖ ≤ u n) →
      ContDiff ℝ k (fun a => ∑' n, f n a) ∧
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => ∑' n, f n x) a‖ ≤ ∑' n, u n := by
  intro k
  induction k generalizing E with
  | zero =>
    intro f hf_cd hf_bd
    have hbd0 : ∀ n a, ‖f n a‖ ≤ u n := fun n a => by
      simpa [norm_iteratedFDeriv_zero] using hf_bd n 0 le_rfl a
    have hcont : Continuous (fun a => ∑' n, f n a) :=
      continuous_tsum (fun n => contDiff_zero.1 (hf_cd n)) hu hbd0
    refine ⟨contDiff_zero.2 hcont, fun i hi a => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero]
    have hnorm : Summable (fun n => ‖f n a‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd0 n a) hu
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => hbd0 n a) hu)
  | succ k ih =>
    intro f hf_cd hf_bd
    have hf_cd' : ∀ n, ContDiff ℝ ((k : WithTop ℕ∞) + 1) (f n) := fun n => by
      simpa [Nat.cast_succ] using hf_cd n
    let g : ℕ → (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] E) := fun n a => fderiv ℝ (f n) a
    have hg_cd : ∀ n, ContDiff ℝ k (g n) := fun n =>
      (contDiff_succ_iff_fderiv.1 (hf_cd' n)).2.2
    have hg_bd : ∀ n, ∀ j ≤ k, ∀ a, ‖iteratedFDeriv ℝ j (g n) a‖ ≤ u n := fun n j hj a => by
      dsimp only [g]; rw [norm_iteratedFDeriv_fderiv]; exact hf_bd n (j + 1) (Nat.succ_le_succ hj) a
    obtain ⟨hg_tsum_cd, hg_tsum_bd⟩ := ih g hg_cd hg_bd
    have hbd0 : ∀ n a, ‖f n a‖ ≤ u n := fun n a => by
      simpa [norm_iteratedFDeriv_zero] using hf_bd n 0 (Nat.zero_le _) a
    have hbd1 : ∀ n a, ‖g n a‖ ≤ u n := fun n a => by
      simpa [norm_iteratedFDeriv_zero] using hg_bd n 0 (Nat.zero_le _) a
    -- Prove `HasFDerivAt (fun x => ∑' n, f n x) (∑' n, g n a) a` directly via `isLittleO` + MVT tail!
    have hhasFDeriv : ∀ a : ℝ × ℝ, HasFDerivAt (fun x => ∑' n, f n x) (∑' n, g n a) a := by
      intro a
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      -- Choose `N` so that `∑' m, u (m + N) < c / 4`
      have htail_tend : Tendsto (fun N : ℕ => ∑' m : ℕ, u (m + N)) atTop (𝓝 0) := by
        have h1 := hu.hasSum.tendsto_sum_nat
        have h2 : (fun N : ℕ => ∑' m : ℕ, u (m + N)) = fun N => (∑' m : ℕ, u m) - ∑ m ∈ range N, u m := by
          ext N
          have := hu.sum_add_tsum_nat_add N
          linarith
        rw [h2]
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, u m)).sub h1
      have hN_ex : ∃ N : ℕ, ∑' m : ℕ, u (m + N) < c / 4 := by
        have hev := (tendsto_order.1 htail_tend).2 (c / 4) (by positivity)
        rcases hev.exists with ⟨N, hN⟩
        exact ⟨N, hN⟩
      obtain ⟨N, hN⟩ := hN_ex
      -- Finite sum `S_N` has `HasFDerivAt`
      have hfin_deriv : HasFDerivAt (fun x => ∑ n ∈ range N, f n x) (∑ n ∈ range N, g n a) a :=
        HasFDerivAt.fun_sum fun n _ => ((hf_cd n).differentiable (by simp) a).hasFDerivAt
      have hfin_o := (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hfin_deriv)) (show 0 < c / 2 by positivity)
      filter_upwards [hfin_o] with h hh
      -- Split `∑' n, ...` into `n < N` and `n ≥ N`!
      have hf_sum : ∀ x, Summable (fun n => f n x) := fun x =>
        Summable.of_norm_bounded hu (fun n => hbd0 n x)
      have hg_sum : Summable (fun n => g n a) :=
        Summable.of_norm_bounded hu (fun n => hbd1 n a)
      have hgh_sum : Summable (fun n => g n a h) :=
        Summable.of_norm_bounded (hu.mul_right ‖h‖) fun n =>
          ((g n a).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hbd1 n a) (norm_nonneg h))
      have happly_tsum : (∑' n, g n a) h = ∑' n, g n a h :=
        (ContinuousLinearMap.apply ℝ E h).map_tsum hg_sum
      have happly_fin : (∑ n ∈ range N, g n a) h = ∑ n ∈ range N, g n a h :=
        map_sum (ContinuousLinearMap.apply ℝ E h) (fun n => g n a) (range N)
      have hsplit : (∑' n, f n (a + h)) - (∑' n, f n a) - (∑' n, g n a) h =
          ((∑ n ∈ range N, f n (a + h)) - (∑ n ∈ range N, f n a) - (∑ n ∈ range N, g n a) h) +
          ∑' m : ℕ, (f (m + N) (a + h) - f (m + N) a - g (m + N) a h) := by
        rw [happly_tsum, happly_fin, ← (hf_sum (a + h)).sum_add_tsum_nat_add N,
          ← (hf_sum a).sum_add_tsum_nat_add N, ← hgh_sum.sum_add_tsum_nat_add N]
        have h1 : Summable (fun m => f (m + N) (a + h)) := (hf_sum (a + h)).comp_injective (add_left_injective N)
        have h2 : Summable (fun m => f (m + N) a) := (hf_sum a).comp_injective (add_left_injective N)
        have h3 : Summable (fun m => g (m + N) a h) := hgh_sum.comp_injective (add_left_injective N)
        rw [((h1.sub h2).tsum_sub h3), h1.tsum_sub h2]
        abel
      -- Bound each tail term `‖f n (a + h) - f n a - g n a h‖ ≤ 2 * u n * ‖h‖` by MVT!
      have htail_pt : ∀ n : ℕ, ‖f n (a + h) - f n a - g n a h‖ ≤ (2 * u n) * ‖h‖ := by
        intro n
        have hmv : ‖f n (a + h) - f n a‖ ≤ u n * ‖h‖ := by
          have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => (hf_cd n).differentiable (by simp) x)
            (fun x _ => hbd1 n x) (mem_univ a) (mem_univ (a + h))
          simpa using h1
        have hlin : ‖g n a h‖ ≤ u n * ‖h‖ :=
          ((g n a).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hbd1 n a) (norm_nonneg h))
        calc ‖f n (a + h) - f n a - g n a h‖
            ≤ ‖f n (a + h) - f n a‖ + ‖g n a h‖ := norm_sub_le _ _
          _ ≤ u n * ‖h‖ + u n * ‖h‖ := add_le_add hmv hlin
          _ = (2 * u n) * ‖h‖ := by ring
      have hu_shift : Summable (fun m : ℕ => u (m + N)) :=
        hu.comp_injective (add_left_injective N)
      have htail_norm_sum : Summable (fun m : ℕ => ‖f (m + N) (a + h) - f (m + N) a - g (m + N) a h‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => htail_pt (m + N))
          ((hu_shift.mul_left 2).mul_right ‖h‖)
      have htail_bd : ‖∑' m : ℕ, (f (m + N) (a + h) - f (m + N) a - g (m + N) a h)‖ ≤ (c / 2) * ‖h‖ := by
        calc _ ≤ ∑' m : ℕ, ‖f (m + N) (a + h) - f (m + N) a - g (m + N) a h‖ :=
              norm_tsum_le_tsum_norm htail_norm_sum
          _ ≤ ∑' m : ℕ, (2 * u (m + N)) * ‖h‖ :=
              htail_norm_sum.tsum_le_tsum (fun m => htail_pt (m + N)) ((hu_shift.mul_left 2).mul_right ‖h‖)
          _ = 2 * (∑' m : ℕ, u (m + N)) * ‖h‖ := by rw [tsum_mul_right, tsum_mul_left]
          _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      rw [hsplit]
      calc ‖_ + _‖ ≤ ‖(∑ n ∈ range N, f n (a + h)) - (∑ n ∈ range N, f n a) - (∑ n ∈ range N, g n a) h‖ +
            ‖∑' m : ℕ, (f (m + N) (a + h) - f (m + N) a - g (m + N) a h)‖ := norm_add_le _ _
        _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hh htail_bd
        _ = c * ‖h‖ := by ring
    have hcd_succ : ContDiff ℝ (k + 1 : ℕ) (fun a => ∑' n, f n a) := by
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun a => (hhasFDeriv a).differentiableAt, fun h => absurd h (by simp), ?_⟩
      have heq_f : fderiv ℝ (fun x => ∑' n, f n x) = fun a => ∑' n, g n a :=
        funext fun a => (hhasFDeriv a).fderiv
      rw [heq_f]
      exact hg_tsum_cd
    refine ⟨hcd_succ, fun i hi a => ?_⟩
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hnorm : Summable (fun n => ‖f n a‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd0 n a) hu
      exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => hbd0 n a) hu)
    | succ j =>
      have heq_f : fderiv ℝ (fun x => ∑' n, f n x) = fun a => ∑' n, g n a :=
        funext fun a => (hhasFDeriv a).fderiv
      rw [← norm_iteratedFDeriv_fderiv, heq_f]
      exact hg_tsum_bd j (Nat.le_of_succ_le_succ hi) a

/-! ### 2. Binomial `C^{m+1}` Bound on `a ↦ p(a.2 - z.2) * (Z a - Z (a - z))^k` -/

/-- For `Z ∈ C^{m+2}(ℝ²)` with `‖D^j Z‖ ≤ δ`, the difference `g_z(a) = Z a - Z (a - z)` satisfies
`‖D^j g_z a‖ ≤ 2 * δ * min 1 (rad z)` for all `j ≤ m + 1` and all `a, z ∈ ℝ²`. -/
lemma norm_iteratedFDeriv_diff_le {m : ℕ} {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ_cd : ContDiff ℝ (m + 2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ)
    (z : ℝ × ℝ) {j : ℕ} (hj : j ≤ m + 1) (a : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (fun x => Z x - Z (x - z)) a‖ ≤ 2 * δ * min 1 (rad z) := by
  have hj_cast : (j : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (hj.trans (Nat.le_succ _))
  have hZ_j : ContDiff ℝ j Z := hZ_cd.of_le hj_cast
  have hZ_sh : ContDiff ℝ j (fun x => Z (x - z)) := hZ_j.comp (contDiff_id.sub contDiff_const)
  have hsub : iteratedFDeriv ℝ j (fun x => Z x - Z (x - z)) a =
      iteratedFDeriv ℝ j Z a - iteratedFDeriv ℝ j Z (a - z) := by
    have h1 := congrFun (iteratedFDeriv_sub hZ_j hZ_sh) a
    have h2 : iteratedFDeriv ℝ j (fun x => Z (x - z)) a = iteratedFDeriv ℝ j Z (a - z) := by
      have heq : (fun x : ℝ × ℝ => Z (x - z)) = fun x => Z (x + (-z)) := by ext x; rw [sub_eq_add_neg]
      rw [heq, iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (f := Z) (-z) a, sub_eq_add_neg]
    exact h1.trans (by rw [Pi.sub_apply, h2])
  rw [hsub, mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · -- `‖D^j Z a - D^j Z (a - z)‖ ≤ 2 * δ * 1`
    calc ‖iteratedFDeriv ℝ j Z a - iteratedFDeriv ℝ j Z (a - z)‖
        ≤ ‖iteratedFDeriv ℝ j Z a‖ + ‖iteratedFDeriv ℝ j Z (a - z)‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add (hZ_bd j (hj.trans (Nat.le_succ _)) a)
            (hZ_bd j (hj.trans (Nat.le_succ _)) (a - z))
      _ = 2 * δ * 1 := by ring
  · -- `‖D^j Z a - D^j Z (a - z)‖ ≤ δ * ‖z‖ ≤ 2 * δ * rad z` by MVT on `iteratedFDeriv ℝ j Z`!
    have hZ_j1 : ContDiff ℝ ((j : WithTop ℕ∞) + 1) Z :=
      hZ_cd.of_le (by
        have h1 : j + 1 ≤ m + 2 := Nat.succ_le_succ hj
        exact_mod_cast h1)
    have hdiff_j : Differentiable ℝ (iteratedFDeriv ℝ j Z) :=
      hZ_j1.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_self j)
    have hfd_bd : ∀ q : ℝ × ℝ, ‖fderiv ℝ (iteratedFDeriv ℝ j Z) q‖ ≤ δ := fun q => by
      rw [norm_fderiv_iteratedFDeriv]
      exact hZ_bd (j + 1) (Nat.succ_le_succ hj) q
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => hdiff_j q) (fun q _ => hfd_bd q) (mem_univ (a - z)) (mem_univ a)
    have hnorm_z : ‖a - (a - z)‖ ≤ rad z := by
      rw [sub_sub_cancel, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
    calc ‖iteratedFDeriv ℝ j Z a - iteratedFDeriv ℝ j Z (a - z)‖
        ≤ δ * ‖a - (a - z)‖ := hmv
      _ ≤ δ * rad z := mul_le_mul_of_nonneg_left hnorm_z hδ
      _ ≤ 2 * δ * rad z := by
          have hr : 0 ≤ rad z := rad_nonneg z
          nlinarith

/-- Exact binomial `C^{m+1}` bound on `a ↦ (Z a - Z (a - z))^k` for `k ≥ 1`:
`‖D^i ((Z · - Z (· - z))^k) a‖ ≤ k ^ i * (2 * δ * min 1 (rad z)) ^ k`. -/
lemma norm_iteratedFDeriv_diff_pow_le {m : ℕ} {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ_cd : ContDiff ℝ (m + 2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ)
    (z : ℝ × ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x => (Z x - Z (x - z)) ^ k) a‖ ≤
        (k : ℝ) ^ i * (2 * δ * min 1 (rad z)) ^ k := by
  let g : ℝ × ℝ → ℝ := fun x => Z x - Z (x - z)
  have hg_cd : ContDiff ℝ (m + 1 : ℕ) g :=
    (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
      ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
  have hg_bd : ∀ j ≤ m + 1, ∀ a, ‖iteratedFDeriv ℝ j g a‖ ≤ 2 * δ * min 1 (rad z) :=
    fun j hj a => norm_iteratedFDeriv_diff_le hδ hZ_cd hZ_bd z hj a
  let R : ℝ := 2 * δ * min 1 (rad z)
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg zero_le_two hδ) (le_min zero_le_one (rad_nonneg z))
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · intro i hi a
      simp only [zero_add, pow_one, Nat.cast_one, one_pow, one_mul]
      exact hg_bd i hi a
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      intro i hi a
      have hpow_eq : (fun x => g x ^ (k + 1)) = fun x => g x * g x ^ k := by
        ext x; rw [pow_succ']
      rw [hpow_eq]
      have hleib := norm_iteratedFDeriv_mul_le (n := i) (f := g) (g := fun x => g x ^ k)
        (hg_cd.of_le (by exact_mod_cast hi)) ((hg_cd.pow k).of_le (by exact_mod_cast hi)) a le_rfl
      calc ‖iteratedFDeriv ℝ i (fun x => g x * g x ^ k) a‖
          ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) * ‖iteratedFDeriv ℝ r g a‖ *
              ‖iteratedFDeriv ℝ (i - r) (fun x => g x ^ k) a‖ := hleib
        _ ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) * R * ((k : ℝ) ^ (i - r) * R ^ k) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hri : r ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
            have h1 := hg_bd r (hri.trans hi) a
            have h2 := ih hk1 (i - r) ((Nat.sub_le i r).trans hi) a
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by positivity)
        _ = (∑ r ∈ range (i + 1), (i.choose r : ℝ) * (1 : ℝ) ^ r * (k : ℝ) ^ (i - r)) * R ^ (k + 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [one_pow, pow_succ']; ring
        _ = ((1 : ℝ) + (k : ℝ)) ^ i * R ^ (k + 1) := by
            rw [add_pow]
            congr 1
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ((k + 1 : ℕ) : ℝ) ^ i * R ^ (k + 1) := by
            push_cast; rw [add_comm]

/-- Combined `C^{m+1}` bound on `a ↦ p(a.2 - z.2) * (Z a - Z (a - z))^k` for `k ≥ 1`. -/
lemma norm_iteratedFDeriv_p_mul_diff_pow_le {m : ℕ} {p : ℝ → ℝ} {Mp : ℝ} (hMp : 0 ≤ Mp)
    (hp_cd : ContDiff ℝ ∞ p)
    (hp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ Mp)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hZ_cd : ContDiff ℝ (m + 2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ)
    (z : ℝ × ℝ) {k : ℕ} (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ m + 1) (a : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ × ℝ => p (x.2 - z.2) * (Z x - Z (x - z)) ^ k) a‖ ≤
      Mp * ((k + 1 : ℕ) : ℝ) ^ i * (2 * δ * min 1 (rad z)) ^ k := by
  let pz : ℝ × ℝ → ℝ := fun x => p (x.2 - z.2)
  have hpz_cd : ContDiff ℝ (m + 1 : ℕ) pz :=
    (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_snd.sub contDiff_const)
  have hpz_bd : ∀ r ≤ m + 1, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ r pz x‖ ≤ Mp := by
    intro r hr x
    let sndL : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hsnd_le : ‖sndL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [sndL, Prod.norm_def, Real.norm_eq_abs]
    have hpz_eq : pz = (fun t => p (t + (-z.2))) ∘ ⇑sndL := by ext q; simp [pz, sndL, sub_eq_add_neg]
    rw [hpz_eq]
    have hp_sh_cd : ContDiff ℝ r (fun t : ℝ => p (t + (-z.2))) :=
      (hp_cd.comp (contDiff_id.add contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
    have hcomp := sndL.iteratedFDeriv_comp_right hp_sh_cd x (i := r) le_rfl
    rw [hcomp, iteratedFDeriv_comp_add_right (𝕜 := ℝ) r (f := p) (-z.2) (sndL x)]
    calc _ ≤ ‖iteratedFDeriv ℝ r p (x.2 + -z.2)‖ * ∏ _l : Fin r, ‖sndL‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ Mp * ∏ _l : Fin r, (1 : ℝ) := by gcongr; exact hp_bd r hr _
      _ = Mp := by simp
  let g : ℝ × ℝ → ℝ := fun x => Z x - Z (x - z)
  have hg_cd : ContDiff ℝ (m + 1 : ℕ) g :=
    (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
      ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
  have hleib := norm_iteratedFDeriv_mul_le (n := i) (f := pz) (g := fun x => g x ^ k)
    (hpz_cd.of_le (by exact_mod_cast hi)) ((hg_cd.pow k).of_le (by exact_mod_cast hi)) a le_rfl
  let R : ℝ := 2 * δ * min 1 (rad z)
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg zero_le_two hδ) (le_min zero_le_one (rad_nonneg z))
  calc ‖iteratedFDeriv ℝ i (fun x => pz x * g x ^ k) a‖
      ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) * ‖iteratedFDeriv ℝ r pz a‖ *
          ‖iteratedFDeriv ℝ (i - r) (fun x => g x ^ k) a‖ := hleib
    _ ≤ ∑ r ∈ range (i + 1), (i.choose r : ℝ) * Mp * ((k : ℝ) ^ (i - r) * R ^ k) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hri : r ≤ i := Nat.le_of_lt_succ (Finset.mem_range.1 hr)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hpz_bd r (hri.trans hi) a) (Nat.cast_nonneg _))
          (norm_iteratedFDeriv_diff_pow_le hδ hZ_cd hZ_bd z k hk (i - r) ((Nat.sub_le i r).trans hi) a)
          (norm_nonneg _) (by positivity)
    _ = Mp * (∑ r ∈ range (i + 1), (i.choose r : ℝ) * (1 : ℝ) ^ r * (k : ℝ) ^ (i - r)) * R ^ k := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [one_pow]; ring
    _ = Mp * ((1 : ℝ) + (k : ℝ)) ^ i * R ^ k := by
        rw [add_pow]
        congr 2
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = Mp * ((k + 1 : ℕ) : ℝ) ^ i * R ^ k := by
        push_cast; rw [add_comm]

/-! ### 3. Integrability of Radial / Tail Envelopes on `ℝ × [-2 hi, 2 hi]` -/

/-- The 2D envelope `E_strip(z) = if rad z ≤ 1 then (rad z)⁻¹ else (|z.1| ^ 2)⁻¹` restricted to
`|z.2| ≤ R` is integrable on `ℝ × [-R, R]` with explicit integral bound `≤ 4 * R * (π + 4)`! -/
lemma integrable_strip_env {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn (fun z : ℝ × ℝ => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)
      ((univ : Set ℝ) ×ˢ Icc (-R) R) volume ∧
    ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R,
      (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) ≤ 8 * R + 16 := by
  -- Upper bound on `ℝ × [-R, R]`: split `|z.1| ≤ 1` vs `|z.1| > 1`!
  -- On `|z.1| ≤ 1, |z.2| ≤ R`: `(rad z)⁻¹ ≤ (2 * √(|z.1| * |z.2|))⁻¹`! No, even simpler:
  -- For `z.1 ≠ 0, z.2 ≠ 0`: `√(z.1² + z.2²) ≥ √(2 |z.1| |z.2|)` (AM-GM!), so
  -- `(rad z)⁻¹ ≤ (|z.1| ^ (-1/2)) * (|z.2| ^ (-1/2))`, which FACTORS AS A PRODUCT OF TWO 1D INTEGRALS!
  -- `∫_{-1}^1 |u|^{-1/2} du = 4`, `∫_{-1}^1 |v|^{-1/2} dv = 4` → product is `16`!!
  let g1 : ℝ × ℝ → ℝ := fun z =>
    if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then (|z.1| ^ (-1 / 2 : ℝ)) * (|z.2| ^ (-1 / 2 : ℝ)) else 0
  let g2 : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ 1 then (1 : ℝ) else (|z.1| ^ 2)⁻¹
  have h1d_half : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Icc (-1 : ℝ) 1) volume ∧
      ∫ t in Icc (-1 : ℝ) 1, |t| ^ (-1 / 2 : ℝ) = 4 := by
    have hint_pos : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num) |>.1
    have hval_pos : ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) = 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
      norm_num
    have hpos_abs : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
      hint_pos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
    have hpos_val : ∫ t in Ioc (0 : ℝ) 1, |t| ^ (-1 / 2 : ℝ) = 2 := by
      calc ∫ t in Ioc (0 : ℝ) 1, |t| ^ (-1 / 2 : ℝ)
          = ∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) :=
            setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [abs_of_pos ht.1]
        _ = 2 := hval_pos
    have hneg_eq : (Ico (-1 : ℝ) 0).indicator (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) =
        fun t => (Ioc (0 : ℝ) 1).indicator (fun s : ℝ => |s| ^ (-1 / 2 : ℝ)) (-t) := by
      ext t
      by_cases ht : t ∈ Ico (-1 : ℝ) 0
      · have hmt : -t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [indicator_of_mem ht, indicator_of_mem hmt, abs_neg]
      · have hmt : -t ∉ Ioc (0 : ℝ) 1 := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [indicator_of_notMem ht, indicator_of_notMem hmt]
    have hneg_abs : IntegrableOn (fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (Ico (-1 : ℝ) 0) volume := by
      rw [← integrable_indicator_iff measurableSet_Ico, hneg_eq]
      exact ((integrable_indicator_iff measurableSet_Ioc).2 hpos_abs).comp_neg
    have hneg_val : ∫ t in Ico (-1 : ℝ) 0, |t| ^ (-1 / 2 : ℝ) = 2 := by
      rw [← integral_indicator measurableSet_Ico, hneg_eq,
        integral_neg_eq_self (fun s => (Ioc (0 : ℝ) 1).indicator (fun u : ℝ => |u| ^ (-1 / 2 : ℝ)) s),
        integral_indicator measurableSet_Ioc, hpos_val]
    have hunion : Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 = Icc (-1 : ℝ) 1 \ {0} := by
      ext t; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith⟩, h2.ne⟩
        · exact ⟨⟨by linarith, h2⟩, h1.ne'⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
    have hae : (Icc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ico (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1) := by
      rw [hunion]
      exact (MeasureTheory.sdiff_ae_eq_self.2 (by simp)).symm
    have hdisj : Disjoint (Ico (-1 : ℝ) 0) (Ioc (0 : ℝ) 1) :=
      Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]
    refine ⟨(hneg_abs.union hpos_abs).congr_set_ae hae, ?_⟩
    rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioc hneg_abs hpos_abs,
      hneg_val, hpos_val]
    norm_num
  -- Integrability and integral of `g1` on `univ ×ˢ Icc (-R) R`
  have hg1_int : IntegrableOn g1 ((univ : Set ℝ) ×ˢ Icc (-R) R) volume ∧
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, g1 z ≤ 16 := by
    have hsub : (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1) ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
      Set.prod_mono (subset_univ _) (Icc_subset_Icc (by linarith) hR)
    have hprod_int : IntegrableOn (fun z : ℝ × ℝ => (|z.1| ^ (-1 / 2 : ℝ)) * (|z.2| ^ (-1 / 2 : ℝ)))
        ((Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1d_half.1.mul_prod h1d_half.1
    have hg1_eq : g1 = ((Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)).indicator
        (fun z : ℝ × ℝ => (|z.1| ^ (-1 / 2 : ℝ)) * (|z.2| ^ (-1 / 2 : ℝ))) := by
      ext z; dsimp only [g1]
      by_cases h : |z.1| ≤ 1 ∧ |z.2| ≤ 1
      · simp only [h, and_self, ↓reduceIte]
        have hmem : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨abs_le.1 h.1, abs_le.1 h.2⟩
        exact (indicator_of_mem hmem (fun z : ℝ × ℝ => |z.1| ^ (-1 / 2 : ℝ) * |z.2| ^ (-1 / 2 : ℝ))).symm
      · simp only [h, ↓reduceIte]
        have hnot : z ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hm => h ⟨abs_le.2 hm.1, abs_le.2 hm.2⟩
        exact (indicator_of_notMem hnot (fun z : ℝ × ℝ => |z.1| ^ (-1 / 2 : ℝ) * |z.2| ^ (-1 / 2 : ℝ))).symm
    have hg1_vol : Integrable g1 volume := by
      rw [hg1_eq]; exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2 hprod_int
    refine ⟨hg1_vol.integrableOn, ?_⟩
    have hval : ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, g1 z = 16 := by
      rw [hg1_eq, setIntegral_indicator (measurableSet_Icc.prod measurableSet_Icc),
        Set.inter_eq_right.2 hsub, Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (f := fun t : ℝ => |t| ^ (-1 / 2 : ℝ)) (g := fun t : ℝ => |t| ^ (-1 / 2 : ℝ)),
        h1d_half.2]
      norm_num
    linarith
  -- Integrability and integral of `g2` on `univ ×ˢ Icc (-R) R`
  have hg2_int : IntegrableOn g2 ((univ : Set ℝ) ×ˢ Icc (-R) R) volume ∧
      ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, g2 z = 8 * R := by
    have h1d_g2 : Integrable (fun u : ℝ => if |u| ≤ 1 then (1 : ℝ) else (|u| ^ 2)⁻¹) volume ∧
        ∫ u : ℝ, (if |u| ≤ 1 then (1 : ℝ) else (|u| ^ 2)⁻¹) = 4 := by
      have htail := FlatCut.tail_inv_sq_integrable_and_eq zero_lt_one
      have hmid : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have heq : (fun u : ℝ => if |u| ≤ 1 then (1 : ℝ) else (|u| ^ 2)⁻¹) =
          fun u => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u +
            (if |u| ≤ 1 then 0 else (|u| ^ 2)⁻¹) := by
        ext u; by_cases h : |u| ≤ 1
        · simp [h, indicator_of_mem (show u ∈ Icc (-1 : ℝ) 1 from abs_le.1 h)]
        · simp [h, indicator_of_notMem (show u ∉ Icc (-1 : ℝ) 1 from fun hm => h (abs_le.2 hm))]
      rw [heq]
      refine ⟨hmid.add htail.1, ?_⟩
      rw [integral_add hmid htail.1, integral_indicator measurableSet_Icc, setIntegral_const,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, htail.2]
      norm_num
    have hconst_R : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-R) R) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hprod : Integrable (fun z : ℝ × ℝ => (if |z.1| ≤ 1 then (1 : ℝ) else (|z.1| ^ 2)⁻¹) * (1 : ℝ))
        (volume.prod (volume.restrict (Icc (-R) R))) := h1d_g2.1.mul_prod hconst_R
    refine ⟨by simpa [g2] using hprod, ?_⟩
    have hrew : (fun z : ℝ × ℝ => g2 z) = fun z => (if |z.1| ≤ 1 then (1 : ℝ) else (|z.1| ^ 2)⁻¹) * (1 : ℝ) := by
      ext z; simp [g2]
    rw [hrew, integral_prod_mul (f := fun u : ℝ => if |u| ≤ 1 then (1 : ℝ) else (|u| ^ 2)⁻¹)
      (g := fun _ : ℝ => (1 : ℝ)), h1d_g2.2, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  -- Dominate our envelope by `g1 + g2` a.e. on `univ ×ˢ Icc (-R) R`!
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_meas : Measurable env := by
    have hrad_m : Measurable rad := measurable_rad
    refine Measurable.ite (measurableSet_le hrad_m measurable_const) hrad_m.inv ?_
    exact Measurable.ite (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const)
      measurable_const ((continuous_abs.comp continuous_fst).measurable.pow_const 2).inv
  have hae_le : ∀ᵐ z ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-R) R)), env z ≤ g1 z + g2 z := by
    have haxes : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      have h1 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.1 ≠ 0 :=
        Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ 0)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.2 ≠ 0 :=
        Measure.quasiMeasurePreserving_snd.ae (by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ 0)
      exact h1.and h2
    filter_upwards [ae_restrict_of_ae haxes] with z ⟨hz1, hz2⟩
    dsimp only [env, g1, g2]
    by_cases hr : rad z ≤ 1
    · simp only [hr, ↓reduceIte]
      have hz1_le : |z.1| ≤ 1 := by
        calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
          _ ≤ rad z := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          _ ≤ 1 := hr
      have hz2_le : |z.2| ≤ 1 := by
        calc |z.2| = √(z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
          _ ≤ rad z := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
          _ ≤ 1 := hr
      simp only [hz1_le, hz2_le, and_self, ↓reduceIte]
      have ha_pos : 0 < |z.1| := abs_pos.2 hz1
      have hb_pos : 0 < |z.2| := abs_pos.2 hz2
      -- AM-GM: `|z.1| * |z.2| ≤ (z.1² + z.2²) / 2 ≤ z.1² + z.2²`, so `√(|z.1| * |z.2|) ≤ rad z`!
      have hamgm : √(|z.1| * |z.2|) ≤ rad z := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
      have hinv : (rad z)⁻¹ ≤ (|z.1| ^ (-1 / 2 : ℝ)) * (|z.2| ^ (-1 / 2 : ℝ)) := by
        have hsqrt_pos : 0 < √(|z.1| * |z.2|) := Real.sqrt_pos.2 (mul_pos ha_pos hb_pos)
        calc (rad z)⁻¹ ≤ (√(|z.1| * |z.2|))⁻¹ := inv_anti₀ hsqrt_pos hamgm
          _ = (√|z.1|)⁻¹ * (√|z.2|)⁻¹ := by rw [Real.sqrt_mul ha_pos.le, mul_inv]
          _ = (|z.1| ^ (-1 / 2 : ℝ)) * (|z.2| ^ (-1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le,
                ← Real.rpow_neg hb_pos.le]
              norm_num
      linarith
    · simp only [hr, ↓reduceIte]
      have hg1_nn : 0 ≤ (if |z.1| ≤ 1 ∧ |z.2| ≤ 1 then |z.1| ^ (-1 / 2 : ℝ) * |z.2| ^ (-1 / 2 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_int : IntegrableOn env ((univ : Set ℝ) ×ˢ Icc (-R) R) volume :=
    (hg1_int.1.add hg2_int.1).mono' henv_meas.aestronglyMeasurable
      (hae_le.mono fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (henv_nn z)]; exact hz)
  refine ⟨henv_int, ?_⟩
  calc ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, env z
      ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, (g1 z + g2 z) :=
        integral_mono_ae henv_int (hg1_int.1.add hg2_int.1) hae_le
    _ = (∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, g1 z) + ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, g2 z :=
        integral_add hg1_int.1 hg2_int.1
    _ ≤ 16 + 8 * R := add_le_add hg1_int.2 hg2_int.2.le
    _ = 8 * R + 16 := by ring

/-- Tail envelope on `|z.1| ≥ a` (`a ≥ 1`), `|z.2| ≤ R`:
`∫_{|z.1| ≥ a, |z.2| ≤ R} (|z.1| ^ 2)⁻¹ = 4 * R / a`. -/
lemma integrable_strip_tail {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ a then (0 : ℝ) else (|z.1| ^ 2)⁻¹)
      ((univ : Set ℝ) ×ˢ Icc (-R) R) volume ∧
    ∫ z in (univ : Set ℝ) ×ˢ Icc (-R) R, (if |z.1| ≤ a then (0 : ℝ) else (|z.1| ^ 2)⁻¹) = 4 * R / a := by
  have htail := FlatCut.tail_inv_sq_integrable_and_eq ha
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-R) R) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hprod : Integrable (fun z : ℝ × ℝ => (if |z.1| ≤ a then (0 : ℝ) else (|z.1| ^ 2)⁻¹) * (1 : ℝ))
      (volume.prod (volume.restrict (Icc (-R) R))) := htail.1.mul_prod hconst
  refine ⟨by simpa using hprod, ?_⟩
  have hrew : (fun z : ℝ × ℝ => if |z.1| ≤ a then (0 : ℝ) else (|z.1| ^ 2)⁻¹) =
      fun z => (if |z.1| ≤ a then (0 : ℝ) else (|z.1| ^ 2)⁻¹) * (1 : ℝ) := by ext z; ring
  rw [hrew, integral_prod_mul (f := fun u : ℝ => if |u| ≤ a then (0 : ℝ) else (|u| ^ 2)⁻¹)
    (g := fun _ : ℝ => (1 : ℝ)), htail.2, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

/-! ### 4. Legendre Multilinear Expansion `(e:expansion)` for `𝒱_d(Z) - 𝒱_d(0)` -/

/-- The `n`-th homogeneous horizontal velocity term (`n ≥ 0`, degree `k = n + 1 ≥ 1`) with cutoff `w : ℝ → ℝ`:
`(2π)⁻¹ * ∫ z in univ ×ˢ [-2 hi, 2 hi], w(z.1) * K1 (n + 1) z * p(a.2 - z.2) * (Z a - Z (a - z))^(n + 1)`. -/
def velTerm1 (hi : ℝ) (w p : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (n : ℕ) (a : ℝ × ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
    w z.1 * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)

/-- The `n`-th homogeneous vertical velocity term (`n ≥ 0`, degree `k = n + 1 ≥ 1`) with cutoff `w, w' : ℝ → ℝ`:
`-(2π)⁻¹ * (n + 1)⁻¹ * ∫ z in univ ×ˢ [-2 hi, 2 hi], (w'(z.1) * K1 n z + w(z.1) * K2 n z) * p(a.2 - z.2) * (Z a - Z (a - z))^(n + 1)`. -/
def velTerm2 (hi : ℝ) (w w' p : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (n : ℕ) (a : ℝ × ℝ) : ℝ :=
  -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
    (w' z.1 * K1 n z + w z.1 * K2 n z) * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)

/-- Pointwise Legendre series identity for the horizontal cut-off velocity difference `T_Z p - T_0 p`
(with `λ = 1`, `d ≥ 4 * (hi + 1)`, `Z` smooth on `ℝ²` with `‖D^0 Z‖, ‖D^1 Z‖ ≤ δ ≤ 1 / 4`):
`(∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * p y') - (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y') * p y') = ∑' n, velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a`. -/
theorem Tcut_p_sub_zero_eq_tsum (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {d : ℝ} (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ)
    {a : ℝ × ℝ} (ha : |a.2| ≤ hi) :
    (∫ x', ∫ y' in (Icc (-hi) (-lo) ∪ Icc lo hi),
        Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * p y') -
    (∫ x', ∫ y' in (Icc (-hi) (-lo) ∪ Icc lo hi),
        Gcut ϱ d (a.1 - x', a.2 - y') * p y') =
      ∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a := by
  have hd_pos : 0 < d := by linarith
  have hhi_pos : 0 < hi := hlo.trans hlt
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  -- Uniform bound `Mp` on `|p y|`
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show -hi ≤ hi by linarith)) hp_cd.continuous.abs.continuousOn
  let Mp : ℝ := max 1 |p y₀|
  have hMp_pos : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp_le : ∀ y : ℝ, |p y| ≤ Mp := fun y => by
    by_cases hy : |y| ∈ Ioo lo hi
    · exact (hy₀ (abs_le.1 hy.2.le)).trans (le_max_right _ _)
    · rw [hp_zero y hy, abs_zero]; exact hMp_pos.le
  -- Lipschitz bound `|Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z)`
  have hdiff_le : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  -- Rewrite each iterated integral as a 2D integral over `z ∈ univ ×ˢ Icc (-2 hi) (2 hi)`!
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hZ_cont : Continuous Z := hZ_cd.continuous
  have hInt_Gcut_Z : Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * p q.2)
      (volume.prod (volume.restrict E)) := by
    -- Bounded by `Mp * Gcut`, where `Gcut` is integrable in `q.1` and `y' ∈ E` has finite measure!
    -- Even better: for `q.2 ∈ E`, `|a.2 - q.2 + Z a - Z q| ≤ 2 hi + 2 δ ≤ d / 2`, so `ϱ_2 = 1`,
    -- and `Gcut(u, v + ΔZ) ≤ (2π)⁻¹ * 1_{|u| ≤ d} * (rad(u, v) / 2)⁻¹`!
    have hrad_cmp : ∀ q : ℝ × ℝ, (a.1 - q.1, a.2 - q.2) ≠ (0, 0) →
        (1 / 2 : ℝ) * rad (a.1 - q.1, a.2 - q.2) ≤ rad (a.1 - q.1, a.2 - q.2 + Z a - Z q) := by
      intro q hne
      let u : ℝ := a.1 - q.1
      let v : ℝ := a.2 - q.2
      have hΔ : |Z a - Z q| ≤ (1 / 2 : ℝ) * rad (u, v) := by
        have h1 := hdiff_le (u, v)
        have hsub : a - (u, v) = q := by ext <;> simp [u, v]
        rw [hsub] at h1
        exact h1.trans (by
          have : min 1 (rad (u, v)) ≤ rad (u, v) := min_le_right _ _
          have hr : 0 ≤ rad (u, v) := rad_nonneg _
          nlinarith)
      -- Triangle inequality in `ℝ²`: `rad(u, v) ≤ rad(u, v + Δ) + |Δ|`!
      have htri : rad (u, v) ≤ rad (u, v + (Z a - Z q)) + |Z a - Z q| := by
        have hsq : rad (u, v) ^ 2 ≤ (rad (u, v + (Z a - Z q)) + |Z a - Z q|) ^ 2 := by
          dsimp only [rad]
          rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
          have h1 : |v + (Z a - Z q)| ≤ √(u ^ 2 + (v + (Z a - Z q)) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
          have h2 : -(2 * (v + (Z a - Z q)) * (Z a - Z q)) ≤ 2 * √(u ^ 2 + (v + (Z a - Z q)) ^ 2) * |Z a - Z q| := by
            calc -(2 * (v + (Z a - Z q)) * (Z a - Z q))
                ≤ |2 * (v + (Z a - Z q)) * (Z a - Z q)| := neg_le_abs _
              _ = 2 * |v + (Z a - Z q)| * |Z a - Z q| := by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
              _ ≤ 2 * √(u ^ 2 + (v + (Z a - Z q)) ^ 2) * |Z a - Z q| := by gcongr
          nlinarith
        have hnn1 : 0 ≤ rad (u, v) := rad_nonneg _
        have hnn2 : 0 ≤ rad (u, v + (Z a - Z q)) + |Z a - Z q| := add_nonneg (rad_nonneg _) (abs_nonneg _)
        nlinarith [sq_nonneg (rad (u, v) - (rad (u, v + (Z a - Z q)) + |Z a - Z q|))]
      have heq : a.2 - q.2 + Z a - Z q = v + (Z a - Z q) := by dsimp only [v]; ring
      rw [heq]; linarith
    -- Dominate by `2 * Mp * (2π)⁻¹ * (if |a.1 - q.1| ≤ d then (rad(a.1 - q.1, a.2 - q.2))⁻¹ else 0)`
    -- Using `integrable_strip_env` on shifted coordinates!
    let B0 : ℝ × ℝ → ℝ := fun z =>
      (2 * Mp * (2 * π)⁻¹) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0)
    have hB0_int : IntegrableOn B0 S volume := by
      have henv := (integrable_strip_env (R := max 1 (2 * hi)) (le_max_left _ _)).1
      have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-(max 1 (2 * hi))) (max 1 (2 * hi)) :=
        Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
      have hmid : IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d then (1 : ℝ) else 0) S volume := by
        have h1d : Integrable (fun u : ℝ => if |u| ≤ d then (1 : ℝ) else 0) volume := by
          have : (fun u : ℝ => if |u| ≤ d then (1 : ℝ) else 0) = (Icc (-d) d).indicator (fun _ => (1 : ℝ)) := by
            ext u; by_cases h : |u| ≤ d
            · simp [h, indicator_of_mem (show u ∈ Icc (-d) d from abs_le.1 h)]
            · simp [h, indicator_of_notMem (show u ∉ Icc (-d) d from fun hm => h (abs_le.2 hm))]
          rw [this]
          exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(2 * hi)) (2 * hi)) volume :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        simpa using h1d.mul_prod hconst
      have hB0_meas : Measurable B0 := by
        have hrad_m : Measurable rad :=
          (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
        refine measurable_const.mul (Measurable.ite (measurableSet_le hrad_m measurable_const) hrad_m.inv ?_)
        exact Measurable.ite (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const)
          measurable_const measurable_const
      refine ((henv.mono_set hS_sub).add hmid).const_mul (2 * Mp * (2 * π)⁻¹) |>.mono' hB0_meas.aestronglyMeasurable ?_
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs]
      dsimp only [B0]
      rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [Pi.add_apply]
      by_cases hr : rad z ≤ 1
      · simp only [hr, ↓reduceIte, abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
        have hnn : 0 ≤ (if |z.1| ≤ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
      · simp only [hr, ↓reduceIte]
        have hnn : 0 ≤ (if |z.1| ≤ 1 then (1 : ℝ) else (|z.1| ^ 2)⁻¹) := by split_ifs <;> positivity
        have habs : |if |z.1| ≤ d then (1 : ℝ) else 0| = if |z.1| ≤ d then 1 else 0 := by
          split_ifs <;> norm_num
        rw [habs]; linarith
    have hB0_shift : Integrable (fun q : ℝ × ℝ => B0 (a - q)) (volume.prod (volume.restrict E)) := by
      have hB0_ind : Integrable (S.indicator B0) volume :=
        (integrable_indicator_iff hS_meas).2 hB0_int
      have hsh : Integrable (fun q : ℝ × ℝ => S.indicator B0 (a - q)) volume :=
        hB0_ind.comp_sub_left a
      rw [show volume.prod (volume.restrict E) = (volume.restrict (univ : Set ℝ)).prod (volume.restrict E) by
        rw [Measure.restrict_univ], Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine hsh.integrableOn.congr_fun (fun q hq => ?_) (MeasurableSet.univ.prod hE_meas)
      have hmem : a - q ∈ S := by
        refine ⟨trivial, abs_le.1 ?_⟩
        have hq2 : |q.2| ≤ hi := by
          rcases hq.2 with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        exact (abs_sub a.2 q.2).trans (by linarith)
      exact indicator_of_mem hmem B0
    refine hB0_shift.mono' ?_ ?_
    · have hmeas : Measurable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * p q.2) := by
        refine ((NearPot.Gcut_measurable ϱ d).comp ?_).mul (hp_cd.continuous.comp continuous_snd).measurable
        exact (measurable_const.sub measurable_fst).prodMk
          (((measurable_const.sub measurable_snd).add measurable_const).sub hZ_cont.measurable)
      exact hmeas.aestronglyMeasurable
    · have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict E)), (a.1 - q.1, a.2 - q.2) ≠ (0, 0) := by
        have h1 : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q.1 ≠ a.1 :=
          Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ a.1)
        exact h1.mono fun q hq h0 => hq (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
      filter_upwards [hae_ne] with q hne
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      dsimp only [B0, Gcut]
      have hϱ1_le : ϱ.toFun ((a.1 - q.1) / d) ≤ if |a.1 - q.1| ≤ d then 1 else 0 := by
        by_cases hu : |a.1 - q.1| ≤ d
        · simp only [hu, ↓reduceIte]; exact (ϱ.range _).2
        · push Not at hu
          simp only [not_le.2 hu, ↓reduceIte]
          have hge1 : 1 ≤ |(a.1 - q.1) / d| := by
            rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu.le
          rw [ϱ.zero_of_ge_one hge1]
      have hϱ2_le : ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) ≤ 1 := (ϱ.range _).2
      have hrad_ge := hrad_cmp q hne
      have hr_pos : 0 < rad (a.1 - q.1, a.2 - q.2) := rad_pos hne
      have hradZ_pos : 0 < rad (a.1 - q.1, a.2 - q.2 + Z a - Z q) := lt_of_lt_of_le (by positivity) hrad_ge
      have hinv_le : 1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2) ≤ 2 * (rad (a.1 - q.1, a.2 - q.2))⁻¹ := by
        rw [one_div]
        calc (rad (a.1 - q.1, a.2 - q.2 + Z a - Z q))⁻¹
            ≤ ((1 / 2 : ℝ) * rad (a.1 - q.1, a.2 - q.2))⁻¹ := inv_anti₀ (by positivity) hrad_ge
          _ = 2 * (rad (a.1 - q.1, a.2 - q.2))⁻¹ := by rw [mul_inv]; norm_num
      have hinv_env : (if |a.1 - q.1| ≤ d then (1 : ℝ) else 0) * (rad (a.1 - q.1, a.2 - q.2))⁻¹ ≤
          (if rad (a - q) ≤ 1 then (rad (a - q))⁻¹ else if |(a - q).1| ≤ d then 1 else 0) := by
        change (if |(a - q).1| ≤ d then (1 : ℝ) else 0) * (rad (a - q))⁻¹ ≤ _
        by_cases hr1 : rad (a - q) ≤ 1
        · simp only [hr1, ↓reduceIte]
          by_cases hu : |(a - q).1| ≤ d
          · simp only [hu, ↓reduceIte, one_mul, le_refl]
          · simp only [hu, ↓reduceIte, zero_mul]; exact inv_nonneg.2 (rad_nonneg _)
        · push Not at hr1
          simp only [not_le.2 hr1, ↓reduceIte]
          by_cases hu : |(a - q).1| ≤ d
          · simp only [hu, ↓reduceIte, one_mul]
            exact inv_le_one_of_one_le₀ hr1.le
          · simp only [hu, ↓reduceIte, zero_mul, le_refl]
      have hG_rew : ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) /
            (2 * π * √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) =
          (2 * π)⁻¹ * ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) *
            (1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) := by ring
      rw [hG_rew]
      calc (2 * π)⁻¹ * ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) *
            (1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) * |p q.2|
          ≤ (2 * π)⁻¹ * (if |a.1 - q.1| ≤ d then 1 else 0) * 1 * (2 * (rad (a.1 - q.1, a.2 - q.2))⁻¹) * Mp := by
            have h1 : 0 ≤ (2 * π)⁻¹ := by positivity
            have h2 : 0 ≤ ϱ.toFun ((a.1 - q.1) / d) := (ϱ.range _).1
            have h3 : 0 ≤ ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) := (ϱ.range _).1
            have h4 : 0 ≤ 1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2) := by positivity
            have hif_nn : 0 ≤ (if |a.1 - q.1| ≤ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            gcongr
            exact hp_le q.2
        _ = (2 * Mp * (2 * π)⁻¹) * ((if |a.1 - q.1| ≤ d then 1 else 0) * (rad (a.1 - q.1, a.2 - q.2))⁻¹) := by ring
        _ ≤ (2 * Mp * (2 * π)⁻¹) * (if rad (a - q) ≤ 1 then (rad (a - q))⁻¹ else if |(a - q).1| ≤ d then 1 else 0) :=
            mul_le_mul_of_nonneg_left hinv_env (by positivity)
  have hInt_Gcut_0 : Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) * p q.2)
      (volume.prod (volume.restrict E)) := by
    have hG := (NearPot.Gcut_integrable ϱ hd_pos).comp_sub_left a
    rw [show volume.prod (volume.restrict E) = (volume.restrict (univ : Set ℝ)).prod (volume.restrict E) by
      rw [Measure.restrict_univ], Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hG.mul_const Mp).integrableOn.mono' ?_ (Eventually.of_forall fun q => ?_)
    · exact (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).mul
        (hp_cd.continuous.comp continuous_snd).measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      exact mul_le_mul_of_nonneg_left (hp_le q.2) (NearPot.Gcut_nonneg ϱ d _)
  -- Combine both integrals into a single integral over `q ∈ ℝ × E`, then change variables `z = a - q`!
  rw [← integral_prod _ hInt_Gcut_Z, ← integral_prod _ hInt_Gcut_0,
    ← integral_sub hInt_Gcut_Z hInt_Gcut_0]
  -- Change from `volume.prod (volume.restrict E)` to `volume` (since `p q.2 = 0` outside `E`!) and shift `z = a - q`
  have hstep1 : ∫ q, (Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * p q.2 -
        Gcut ϱ d (a.1 - q.1, a.2 - q.2) * p q.2) ∂(volume.prod (volume.restrict E)) =
      ∫ z in S, (Gcut ϱ d (z.1, z.2 + Z a - Z (a - z)) - Gcut ϱ d z) * p (a.2 - z.2) := by
    rw [show volume.prod (volume.restrict E) = (volume.restrict (univ : Set ℝ)).prod (volume.restrict E) by
      rw [Measure.restrict_univ], Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← integral_indicator (MeasurableSet.univ.prod hE_meas)]
    have hshift := integral_sub_left_eq_self
      (fun z : ℝ × ℝ => ((univ : Set ℝ) ×ˢ E).indicator
        (fun q => Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * p q.2 -
          Gcut ϱ d (a.1 - q.1, a.2 - q.2) * p q.2) (a - z)) volume a
    -- Actually simpler: `∫ q, f q = ∫ z, f (a - z)` directly via `integral_sub_left_eq_self`!
    rw [← integral_sub_left_eq_self _ volume a, ← integral_indicator hS_meas]
    congr 1; ext z
    by_cases hmem : a - z ∈ (univ : Set ℝ) ×ˢ E
    · have hzS : z ∈ S := by
        refine ⟨trivial, abs_le.1 ?_⟩
        have hq2 : |a.2 - z.2| ≤ hi := by
          have hm2 : a.2 - z.2 ∈ E := hmem.2
          rcases hm2 with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        have htri : |z.2| ≤ |a.2| + |a.2 - z.2| := by
          simpa [sub_sub_cancel] using abs_sub a.2 (a.2 - z.2)
        linarith
      rw [indicator_of_mem hmem, indicator_of_mem hzS]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
      ring
    · rw [indicator_of_notMem hmem]
      have hp0 : p (a.2 - z.2) = 0 := by
        apply hp_zero
        intro hIoo
        apply hmem
        refine ⟨trivial, ?_⟩
        change a.2 - z.2 ∈ E
        rcases le_or_gt 0 (a.2 - z.2) with hp | hn
        · rw [abs_of_nonneg hp] at hIoo; exact Or.inr ⟨hIoo.1.le, hIoo.2.le⟩
        · rw [abs_of_neg hn] at hIoo; exact Or.inl ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS, hp0, mul_zero]
      · rw [indicator_of_notMem hzS]
  rw [hstep1]
  -- Now expand `(Gcut ϱ d (z.1, z.2 + ΔZ) - Gcut ϱ d z) * p (a.2 - z.2)` as `∑' n, (2π)⁻¹ * ϱ(z.1/d) K1 (n+1) z * p(a.2-z.2) * ΔZ^(n+1)`!
  let F : ℕ → ℝ × ℝ → ℝ := fun n z =>
    (2 * π)⁻¹ * (ϱ.toFun (z.1 / d) * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
  let envS : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henvS_int : IntegrableOn envS S volume := by
    have h1 := (integrable_strip_env (R := max 1 (2 * hi)) (le_max_left _ _)).1
    exact h1.mono_set (Set.prod_mono Subset.rfl
      (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _)))
  have hF_bd : ∀ n : ℕ, ∀ z ∈ S, z ≠ (0, 0) →
      |F n z| ≤ (2 * π)⁻¹ * Mp * (1 / 2 : ℝ) ^ (n + 1) * envS z := by
    intro n z hz hne
    dsimp only [F, envS]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_nonneg (ϱ.range _).1, abs_pow]
    have hK1 := abs_K1_le (n + 1) hne
    have hΔ := hdiff_le z
    have h2δ : 2 * δ ≤ 1 / 2 := by linarith
    have hr_pos : 0 < rad z := rad_pos hne
    have hprod_le : (rad z)⁻¹ ^ (n + 2) * |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) *
        (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by
      have hΔ_pow : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hΔ.trans (mul_le_mul_of_nonneg_right h2δ (le_min zero_le_one hr_pos.le))) _
      refine (mul_le_mul_of_nonneg_left hΔ_pow (by positivity)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hr1 : rad z ≤ 1
      · simp only [hr1, ↓reduceIte, min_eq_right hr1]
        rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
      · push Not at hr1
        simp only [not_le.2 hr1, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
        by_cases hz1 : |z.1| ≤ 1
        · simp only [hz1, ↓reduceIte]
          exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
        · push Not at hz1
          simp only [not_le.2 hz1, ↓reduceIte]
          have hge_z1 : |z.1| ≤ rad z := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          have hge1 : 1 ≤ rad z := hr1.le
          calc (rad z)⁻¹ ^ (n + 2)
              ≤ (rad z)⁻¹ ^ 2 := by
                rw [inv_pow, inv_pow]
                exact inv_anti₀ (pow_pos hr_pos 2) (pow_le_pow_right₀ hge1 (by omega))
            _ ≤ (|z.1| ^ 2)⁻¹ := by
                rw [inv_pow]
                exact inv_anti₀ (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hge_z1 2)
    calc (2 * π)⁻¹ * (ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1))
        ≤ (2 * π)⁻¹ * (1 * (rad z)⁻¹ ^ (n + 2) * Mp * |Z a - Z (a - z)| ^ (n + 1)) := by
          have hϱ_nn : 0 ≤ ϱ.toFun (z.1 / d) := (ϱ.range _).1
          have hϱ_le : ϱ.toFun (z.1 / d) ≤ 1 := (ϱ.range _).2
          have h1 : ϱ.toFun (z.1 / d) * |K1 (n + 1) z| * |p (a.2 - z.2)| ≤
              1 * (rad z)⁻¹ ^ (n + 2) * Mp :=
            mul_le_mul (mul_le_mul hϱ_le hK1 (abs_nonneg _) zero_le_one) (hp_le _) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ = (2 * π)⁻¹ * Mp * ((rad z)⁻¹ ^ (n + 2) * |Z a - Z (a - z)| ^ (n + 1)) := by ring
      _ ≤ (2 * π)⁻¹ * Mp * ((1 / 2 : ℝ) ^ (n + 1) *
            (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (2 * π)⁻¹ * Mp * (1 / 2 : ℝ) ^ (n + 1) *
            (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹) := by ring
  -- Pointwise `HasSum` a.e. on `S`!
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp
  have hae_sum : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
      (Gcut ϱ d (z.1, z.2 + Z a - Z (a - z)) - Gcut ϱ d z) * p (a.2 - z.2) = ∑' n : ℕ, F n z := by
    filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
    have hΔ_lt : |Z a - Z (a - z)| < rad z := by
      have h1 := hdiff_le z
      have hr : 0 < rad z := rad_pos hne
      have hmin : min 1 (rad z) ≤ rad z := min_le_right _ _
      nlinarith
    have hhs := hasSum_inv_sqrt_add (u := z.1) (v := z.2) (t := Z a - Z (a - z)) hne hΔ_lt
    -- Subtract the `n = 0` term `K1 0 z * 1 = (rad z)⁻¹ = 1 / √(z.1² + z.2²)`!
    have hhs_sub : HasSum (fun n : ℕ => K1 (n + 1) z * (Z a - Z (a - z)) ^ (n + 1))
        (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) - 1 / √(z.1 ^ 2 + z.2 ^ 2)) := by
      have h0 : K1 0 z * (Z a - Z (a - z)) ^ 0 = 1 / √(z.1 ^ 2 + z.2 ^ 2) := by
        simp [K1, Lpoly_zero_deg, rad, one_div]
      have hshift := (hasSum_nat_add_iff' 1).2 hhs
      simpa only [Finset.sum_range_one, h0] using hshift
    have hz2_le : |z.2| ≤ 2 * hi := abs_le.2 hzS.2
    have hϱ2_1 : ϱ.toFun (z.2 / d) = 1 :=
      ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
    have hϱ2_2 : ϱ.toFun ((z.2 + Z a - Z (a - z)) / d) = 1 := by
      apply ϱ.one
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hΔ1 : |Z a - Z (a - z)| ≤ 1 / 2 := by
        have := (hdiff_le z).trans (mul_le_mul_of_nonneg_left (min_le_left 1 (rad z)) (by positivity))
        linarith
      have htri : |z.2 + Z a - Z (a - z)| ≤ |z.2| + |Z a - Z (a - z)| := by
        have : z.2 + Z a - Z (a - z) = z.2 + (Z a - Z (a - z)) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hG_diff : (Gcut ϱ d (z.1, z.2 + Z a - Z (a - z)) - Gcut ϱ d z) * p (a.2 - z.2) =
        ((2 * π)⁻¹ * ϱ.toFun (z.1 / d) * p (a.2 - z.2)) *
          (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2) - 1 / √(z.1 ^ 2 + z.2 ^ 2)) := by
      dsimp only [Gcut]
      rw [hϱ2_1, hϱ2_2, mul_one]
      have : z.2 + Z a - Z (a - z) = z.2 + (Z a - Z (a - z)) := by ring
      rw [this]; ring
    rw [hG_diff, ← (hhs_sub.mul_left ((2 * π)⁻¹ * ϱ.toFun (z.1 / d) * p (a.2 - z.2))).tsum_eq]
    congr 1; ext n; dsimp only [F]; ring
  rw [integral_congr_ae hae_sum]
  -- Swap `∫` and `∑'` via `integral_tsum`!
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict S) := fun n => by
    have hK1_m : Measurable (K1 (n + 1)) := measurable_K1 (n + 1)
    have hm : Measurable (F n) := by
      dsimp only [F]
      refine measurable_const.mul ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).measurable.mul
        hK1_m).mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (((continuous_const.sub (hZ_cont.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable))
    exact hm.aestronglyMeasurable
  have hF_lint_sum : (∑' n : ℕ, ∫⁻ z, ‖F n z‖ₑ ∂(volume.restrict S)) ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ z, ‖F n z‖ₑ ∂(volume.restrict S) ≤
        ENNReal.ofReal ((2 * π)⁻¹ * Mp * (1 / 2 : ℝ) ^ (n + 1)) * ∫⁻ z, ‖envS z‖ₑ ∂(volume.restrict S) := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
      have hb := hF_bd n z hzS hne
      have henv_nn : 0 ≤ envS z := by
        dsimp only [envS]; split_ifs
        · exact inv_nonneg.2 (rad_nonneg z)
        · exact zero_le_one
        · positivity
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal henv_nn,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    have hfin_env : ∫⁻ z, ‖envS z‖ₑ ∂(volume.restrict S) < ⊤ := henvS_int.2
    have hsum_c : (∑' n : ℕ, ENNReal.ofReal ((2 * π)⁻¹ * Mp * (1 / 2 : ℝ) ^ (n + 1))) < ⊤ := by
      have hs : Summable (fun n : ℕ => (2 * π)⁻¹ * Mp * (1 / 2 : ℝ) ^ (n + 1)) := by
        have hgeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        refine (hgeom.mul_left ((2 * π)⁻¹ * Mp * (1 / 2))).congr fun n => ?_
        rw [pow_succ]; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hsum_c hfin_env
  rw [integral_tsum hF_meas hF_lint_sum]
  congr 1; ext n
  dsimp only [velTerm1, F]
  rw [integral_const_mul]

/-- Pointwise Legendre series identity for the vertical cut-off velocity `T_Z (p Z_x)`
(with `λ = 1`, `d ≥ 4 * (hi + 1)`, `Z` smooth on `ℝ²` with `‖D^0 Z‖, ‖D^1 Z‖ ≤ δ ≤ 1 / 4`):
`∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * (p y' * deriv (fun s => Z (s, y')) x') = ∑' n, velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a`. -/
theorem Tcut_pZx_eq_tsum (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {d : ℝ} (hd : 4 * (hi + 1) ≤ d)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ)
    {a : ℝ × ℝ} (ha : |a.2| ≤ hi) :
    ∫ x', ∫ y' in (Icc (-hi) (-lo) ∪ Icc lo hi),
        Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) *
          (p y' * deriv (fun s => Z (s, y')) x') =
      ∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d)) (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a := by
  have hd_pos : 0 < d := by linarith
  have hhi_pos : 0 < hi := hlo.trans hlt
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  let Zx : ℝ × ℝ → ℝ := fun q => deriv (fun s => Z (s, q.2)) q.1
  have hZx_eq : ∀ q : ℝ × ℝ, Zx q = fderiv ℝ Z q (1, 0) := fun q => by
    have hd1 : HasDerivAt (fun s : ℝ => (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hZ1 : HasFDerivAt Z (fderiv ℝ Z q) q := (hZ_cd.differentiable (by simp) q).hasFDerivAt
    exact (hZ1.comp_hasDerivAt q.1 hd1).deriv
  have hZx_cont : Continuous Zx := by
    have : Zx = fun q => fderiv ℝ Z q (1, 0) := funext hZx_eq
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hZ_cd.continuous_fderiv (by simp))
  have hZx_bd : ∀ q : ℝ × ℝ, |Zx q| ≤ δ := fun q => by
    rw [hZx_eq q]
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc |fderiv ℝ Z q (1, 0)| = ‖fderiv ℝ Z q (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ Z q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := (fderiv ℝ Z q).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 1 Z q‖ := by rw [h10, mul_one, norm_iteratedFDeriv_one]
      _ ≤ δ := hZ_bd 1 (by omega) q
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (show -hi ≤ hi by linarith)) hp_cd.continuous.abs.continuousOn
  let Mp : ℝ := max 1 |p y₀|
  have hMp_pos : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hp_le : ∀ y : ℝ, |p y| ≤ Mp := fun y => by
    by_cases hy : |y| ∈ Ioo lo hi
    · exact (hy₀ (abs_le.1 hy.2.le)).trans (le_max_right _ _)
    · rw [hp_zero y hy, abs_zero]; exact hMp_pos.le
  have hdiff_le : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ 2 * δ * min 1 (rad z) := fun z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  -- First rewrite LHS as `∫ z in S, (2π)⁻¹ * ϱ(z.1/d) * (1/√(z.1² + (z.2 + ΔZ)²)) * p(a.2 - z.2) * Zx (a - z)`
  -- and expand `1/√(...)` as `∑' n, K1 n z * ΔZ^n`, then swap `∫` and `∑'`, then 1D IBP in `z.1` at fixed `z.2 ≠ 0`!
  let F : ℕ → ℝ × ℝ → ℝ := fun n z =>
    (2 * π)⁻¹ * (ϱ.toFun (z.1 / d) * K1 n z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ n * Zx (a - z))
  -- Dominating envelope for `|F n z|`: `(2π)⁻¹ * Mp * δ * (1/2)^n * B_d(z)` where `B_d(z) = if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0`!
  let Bd : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0
  have hBd_int : IntegrableOn Bd S volume := by
    have henv := (integrable_strip_env (R := max 1 (2 * hi)) (le_max_left _ _)).1
    have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-(max 1 (2 * hi))) (max 1 (2 * hi)) :=
      Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
    have hmid : IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d then (1 : ℝ) else 0) S volume := by
      have h1d : Integrable (fun u : ℝ => if |u| ≤ d then (1 : ℝ) else 0) volume := by
        have : (fun u : ℝ => if |u| ≤ d then (1 : ℝ) else 0) = (Icc (-d) d).indicator (fun _ => (1 : ℝ)) := by
          ext u; by_cases h : |u| ≤ d
          · simp [h, indicator_of_mem (show u ∈ Icc (-d) d from abs_le.1 h)]
          · simp [h, indicator_of_notMem (show u ∉ Icc (-d) d from fun hm => h (abs_le.2 hm))]
        rw [this]
        exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-(2 * hi)) (2 * hi)) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      simpa using h1d.mul_prod hconst
    have hBd_m : Measurable Bd := by
      have hrad_m : Measurable rad :=
        (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
      exact Measurable.ite (measurableSet_le hrad_m measurable_const) hrad_m.inv
        (Measurable.ite (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const)
          measurable_const measurable_const)
    refine ((henv.mono_set hS_sub).add hmid).mono' hBd_m.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Bd, Pi.add_apply]
    by_cases hr : rad z ≤ 1
    · simp only [hr, ↓reduceIte, abs_of_nonneg (inv_nonneg.2 (rad_nonneg z))]
      have : 0 ≤ (if |z.1| ≤ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · simp only [hr, ↓reduceIte]
      have h1 : 0 ≤ (if |z.1| ≤ 1 then (1 : ℝ) else (|z.1| ^ 2)⁻¹) := by split_ifs <;> positivity
      have h2 : |if |z.1| ≤ d then (1 : ℝ) else 0| = if |z.1| ≤ d then 1 else 0 := by split_ifs <;> norm_num
      rw [h2]; linarith
  have hF_bd : ∀ n : ℕ, ∀ z ∈ S, z ≠ (0, 0) →
      |F n z| ≤ (2 * π)⁻¹ * Mp * δ * (1 / 2 : ℝ) ^ n * Bd z := by
    intro n z hz hne
    dsimp only [F, Bd]
    by_cases hu : |z.1| ≤ d
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_nonneg (ϱ.range _).1, abs_pow]
      have hK1 := abs_K1_le n hne
      have hΔ := hdiff_le z
      have h2δ : 2 * δ ≤ 1 / 2 := by linarith
      have hr_pos : 0 < rad z := rad_pos hne
      have hprod_le : (rad z)⁻¹ ^ (n + 1) * |Z a - Z (a - z)| ^ n ≤ (1 / 2 : ℝ) ^ n *
          (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
        have hΔ_pow : |Z a - Z (a - z)| ^ n ≤ (1 / 2 : ℝ) ^ n * (min 1 (rad z)) ^ n := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hΔ.trans (mul_le_mul_of_nonneg_right h2δ (le_min zero_le_one hr_pos.le))) n
        refine (mul_le_mul_of_nonneg_left hΔ_pow (by positivity)).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hr1 : rad z ≤ 1
        · simp only [hr1, ↓reduceIte, min_eq_right hr1]
          rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
        · push Not at hr1
          simp only [not_le.2 hr1, hu, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
          exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
      calc (2 * π)⁻¹ * (ϱ.toFun (z.1 / d) * |K1 n z| * |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ n * |Zx (a - z)|)
          ≤ (2 * π)⁻¹ * (1 * (rad z)⁻¹ ^ (n + 1) * Mp * |Z a - Z (a - z)| ^ n * δ) := by
            have h1 : ϱ.toFun (z.1 / d) * |K1 n z| * |p (a.2 - z.2)| ≤ 1 * (rad z)⁻¹ ^ (n + 1) * Mp :=
              mul_le_mul (mul_le_mul (ϱ.range _).2 hK1 (abs_nonneg _) zero_le_one) (hp_le _) (abs_nonneg _) (by positivity)
            have h2 : (ϱ.toFun (z.1 / d) * |K1 n z| * |p (a.2 - z.2)|) * |Z a - Z (a - z)| ^ n * |Zx (a - z)| ≤
                (1 * (rad z)⁻¹ ^ (n + 1) * Mp) * |Z a - Z (a - z)| ^ n * δ :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) (hZx_bd _) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * π)⁻¹ * Mp * δ * ((rad z)⁻¹ ^ (n + 1) * |Z a - Z (a - z)| ^ n) := by ring
        _ ≤ (2 * π)⁻¹ * Mp * δ * ((1 / 2 : ℝ) ^ n * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = _ := by ring
    · push Not at hu
      have hϱ0 : ϱ.toFun (z.1 / d) = 0 :=
        ϱ.zero_of_ge_one (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu.le)
      simp only [hϱ0, zero_mul, mul_zero, abs_zero]
      have hnn : 0 ≤ (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
        split_ifs
        · exact inv_nonneg.2 (rad_nonneg z)
        · exact zero_le_one
        · exact le_rfl
      positivity
  -- Show LHS equals `∫ z in S, ∑' n, F n z`!
  have hLHS_int : Integrable (fun q : ℝ × ℝ =>
      Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * (p q.2 * Zx q)) (volume.prod (volume.restrict E)) := by
    -- Same bound as in `Tcut_p_sub_zero_eq_tsum` with extra factor `|Zx q| ≤ δ`!
    have hBd_sh : Integrable (fun q : ℝ × ℝ => (2 * Mp * δ * (2 * π)⁻¹) * Bd (a - q))
        (volume.prod (volume.restrict E)) := by
      have h1 : Integrable (S.indicator (fun z => (2 * Mp * δ * (2 * π)⁻¹) * Bd z)) volume :=
        (integrable_indicator_iff hS_meas).2 (hBd_int.const_mul _)
      have h2 := h1.comp_sub_left a
      rw [show volume.prod (volume.restrict E) = (volume.restrict (univ : Set ℝ)).prod (volume.restrict E) by
        rw [Measure.restrict_univ], Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine h2.integrableOn.congr_fun (fun q hq => ?_) (MeasurableSet.univ.prod hE_meas)
      have hmem : a - q ∈ S := by
        refine ⟨trivial, abs_le.1 ?_⟩
        have hq2 : |q.2| ≤ hi := by
          rcases hq.2 with h1 | h2
          · exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        exact (abs_sub a.2 q.2).trans (by linarith)
      exact indicator_of_mem hmem (fun z => (2 * Mp * δ * (2 * π)⁻¹) * Bd z)
    refine hBd_sh.mono' ?_ ?_
    · exact (((NearPot.Gcut_measurable ϱ d).comp ((measurable_const.sub measurable_fst).prodMk
        (((measurable_const.sub measurable_snd).add measurable_const).sub hZ_cd.continuous.measurable))).mul
        ((hp_cd.continuous.comp continuous_snd).measurable.mul hZx_cont.measurable)).aestronglyMeasurable
    · have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict E)), (a.1 - q.1, a.2 - q.2) ≠ (0, 0) := by
        have h1 : ∀ᵐ q : ℝ × ℝ ∂(volume.prod (volume.restrict E)), q.1 ≠ a.1 :=
          Measure.quasiMeasurePreserving_fst.ae (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ a.1)
        exact h1.mono fun q hq h0 => hq (sub_eq_zero.1 (congrArg Prod.fst h0)).symm
      filter_upwards [hae_ne] with q hne
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      have hΔ : |Z a - Z q| ≤ (1 / 2 : ℝ) * rad (a - q) := by
        have h1 := hdiff_le (a - q)
        rw [sub_sub_cancel] at h1
        exact h1.trans (by
          have : min 1 (rad (a - q)) ≤ rad (a - q) := min_le_right _ _
          have hr : 0 ≤ rad (a - q) := rad_nonneg _
          nlinarith)
      have hrad_ge : (1 / 2 : ℝ) * rad (a - q) ≤ rad (a.1 - q.1, a.2 - q.2 + Z a - Z q) := by
        let u : ℝ := a.1 - q.1
        let v : ℝ := a.2 - q.2
        have htri : rad (u, v) ≤ rad (u, v + (Z a - Z q)) + |Z a - Z q| := by
          have hsq : rad (u, v) ^ 2 ≤ (rad (u, v + (Z a - Z q)) + |Z a - Z q|) ^ 2 := by
            dsimp only [rad]
            rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
            have h1 : |v + (Z a - Z q)| ≤ √(u ^ 2 + (v + (Z a - Z q)) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
            have h2 : -(2 * (v + (Z a - Z q)) * (Z a - Z q)) ≤ 2 * √(u ^ 2 + (v + (Z a - Z q)) ^ 2) * |Z a - Z q| := by
              calc -(2 * (v + (Z a - Z q)) * (Z a - Z q))
                  ≤ |2 * (v + (Z a - Z q)) * (Z a - Z q)| := neg_le_abs _
                _ = 2 * |v + (Z a - Z q)| * |Z a - Z q| := by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
                _ ≤ 2 * √(u ^ 2 + (v + (Z a - Z q)) ^ 2) * |Z a - Z q| := by gcongr
            nlinarith
          have hnn1 : 0 ≤ rad (u, v) := rad_nonneg _
          have hnn2 : 0 ≤ rad (u, v + (Z a - Z q)) + |Z a - Z q| := add_nonneg (rad_nonneg _) (abs_nonneg _)
          nlinarith [sq_nonneg (rad (u, v) - (rad (u, v + (Z a - Z q)) + |Z a - Z q|))]
        have heq : a.2 - q.2 + Z a - Z q = v + (Z a - Z q) := by dsimp only [v]; ring
        have hΔ' : |Z a - Z q| ≤ (1 / 2 : ℝ) * rad (u, v) := hΔ
        rw [heq]; change (1 / 2 : ℝ) * rad (u, v) ≤ _; linarith
      have hr_pos : 0 < rad (a - q) := rad_pos hne
      have hinv_le : 1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2) ≤ 2 * (rad (a - q))⁻¹ := by
        rw [one_div]
        calc (rad (a.1 - q.1, a.2 - q.2 + Z a - Z q))⁻¹
            ≤ ((1 / 2 : ℝ) * rad (a - q))⁻¹ := inv_anti₀ (by positivity) hrad_ge
          _ = 2 * (rad (a - q))⁻¹ := by rw [mul_inv]; norm_num
      have hϱ1_le : ϱ.toFun ((a.1 - q.1) / d) ≤ if |a.1 - q.1| ≤ d then 1 else 0 := by
        by_cases hu : |a.1 - q.1| ≤ d
        · simp only [hu, ↓reduceIte]; exact (ϱ.range _).2
        · push Not at hu
          simp only [not_le.2 hu, ↓reduceIte]
          rw [ϱ.zero_of_ge_one (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu.le)]
      have hinv_env : (if |(a - q).1| ≤ d then (1 : ℝ) else 0) * (rad (a - q))⁻¹ ≤ Bd (a - q) := by
        dsimp only [Bd]
        by_cases hr1 : rad (a - q) ≤ 1
        · simp only [hr1, ↓reduceIte]
          by_cases hu : |(a - q).1| ≤ d
          · simp only [hu, ↓reduceIte, one_mul, le_refl]
          · simp only [hu, ↓reduceIte, zero_mul]; exact inv_nonneg.2 (rad_nonneg _)
        · push Not at hr1
          simp only [not_le.2 hr1, ↓reduceIte]
          by_cases hu : |(a - q).1| ≤ d
          · simp only [hu, ↓reduceIte, one_mul]; exact inv_le_one_of_one_le₀ hr1.le
          · simp only [hu, ↓reduceIte, zero_mul, le_refl]
      dsimp only [Gcut]
      have hG_rew : ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) /
            (2 * π * √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) =
          (2 * π)⁻¹ * ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) *
            (1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) := by ring
      rw [hG_rew]
      calc (2 * π)⁻¹ * ϱ.toFun ((a.1 - q.1) / d) * ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) *
            (1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2)) * (|p q.2| * |Zx q|)
          ≤ (2 * π)⁻¹ * (if |a.1 - q.1| ≤ d then 1 else 0) * 1 * (2 * (rad (a - q))⁻¹) * (Mp * δ) := by
            have h1 : 0 ≤ (2 * π)⁻¹ := by positivity
            have h2 : 0 ≤ ϱ.toFun ((a.1 - q.1) / d) := (ϱ.range _).1
            have h3 : 0 ≤ ϱ.toFun ((a.2 - q.2 + Z a - Z q) / d) := (ϱ.range _).1
            have h4 : 0 ≤ 1 / √((a.1 - q.1) ^ 2 + (a.2 - q.2 + Z a - Z q) ^ 2) := by positivity
            have hif_nn : 0 ≤ (if |a.1 - q.1| ≤ d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            gcongr
            · exact (ϱ.range _).2
            · exact hp_le q.2
            · exact hZx_bd q
        _ = (2 * Mp * δ * (2 * π)⁻¹) * ((if |(a - q).1| ≤ d then 1 else 0) * (rad (a - q))⁻¹) := by
            change _ = (2 * Mp * δ * (2 * π)⁻¹) * ((if |a.1 - q.1| ≤ d then 1 else 0) * (rad (a - q))⁻¹); ring
        _ ≤ (2 * Mp * δ * (2 * π)⁻¹) * Bd (a - q) := mul_le_mul_of_nonneg_left hinv_env (by positivity)
  rw [← integral_prod _ hLHS_int]
  have hstep1 : ∫ q, Gcut ϱ d (a.1 - q.1, a.2 - q.2 + Z a - Z q) * (p q.2 * Zx q) ∂(volume.prod (volume.restrict E)) =
      ∫ z in S, Gcut ϱ d (z.1, z.2 + Z a - Z (a - z)) * (p (a.2 - z.2) * Zx (a - z)) := by
    rw [show volume.prod (volume.restrict E) = (volume.restrict (univ : Set ℝ)).prod (volume.restrict E) by
      rw [Measure.restrict_univ], Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← integral_indicator (MeasurableSet.univ.prod hE_meas),
      ← integral_sub_left_eq_self _ volume a, ← integral_indicator hS_meas]
    congr 1; ext z
    by_cases hmem : a - z ∈ (univ : Set ℝ) ×ˢ E
    · have hzS : z ∈ S := by
        refine ⟨trivial, abs_le.1 ?_⟩
        have hq2 : |a.2 - z.2| ≤ hi := by
          rcases hmem.2 with h1 | h2
          · simp only [Prod.snd_sub] at h1
            exact abs_le.2 ⟨h1.1, by linarith [h1.2]⟩
          · simp only [Prod.snd_sub] at h2
            exact abs_le.2 ⟨by linarith [h2.1], h2.2⟩
        have htri : |z.2| ≤ |a.2| + |a.2 - z.2| := by
          simpa [sub_sub_cancel] using abs_sub a.2 (a.2 - z.2)
        linarith
      rw [indicator_of_mem hmem, indicator_of_mem hzS]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel]
    · rw [indicator_of_notMem hmem]
      have hp0 : p (a.2 - z.2) = 0 := by
        apply hp_zero
        intro hIoo
        apply hmem
        refine ⟨trivial, ?_⟩
        simp only [Prod.snd_sub]
        rcases le_or_gt 0 (a.2 - z.2) with hp | hn
        · rw [abs_of_nonneg hp] at hIoo; exact Or.inr ⟨hIoo.1.le, hIoo.2.le⟩
        · rw [abs_of_neg hn] at hIoo; exact Or.inl ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS, hp0, zero_mul, mul_zero]
      · rw [indicator_of_notMem hzS]
  rw [hstep1]
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp
  have hae_sum : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S),
      Gcut ϱ d (z.1, z.2 + Z a - Z (a - z)) * (p (a.2 - z.2) * Zx (a - z)) = ∑' n : ℕ, F n z := by
    filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
    have hΔ_lt : |Z a - Z (a - z)| < rad z := by
      have h1 := hdiff_le z
      have hr : 0 < rad z := rad_pos hne
      have hmin : min 1 (rad z) ≤ rad z := min_le_right _ _
      nlinarith
    have hhs := hasSum_inv_sqrt_add (u := z.1) (v := z.2) (t := Z a - Z (a - z)) hne hΔ_lt
    have hz2_le : |z.2| ≤ 2 * hi := abs_le.2 hzS.2
    have hϱ2 : ϱ.toFun ((z.2 + Z a - Z (a - z)) / d) = 1 := by
      apply ϱ.one
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hΔ1 : |Z a - Z (a - z)| ≤ 1 / 2 := by
        have := (hdiff_le z).trans (mul_le_mul_of_nonneg_left (min_le_left 1 (rad z)) (by positivity))
        linarith
      have htri : |z.2 + Z a - Z (a - z)| ≤ |z.2| + |Z a - Z (a - z)| := by
        have : z.2 + Z a - Z (a - z) = z.2 + (Z a - Z (a - z)) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    dsimp only [Gcut]
    rw [hϱ2, mul_one]
    have heq : ϱ.toFun (z.1 / d) / (2 * π * √(z.1 ^ 2 + (z.2 + Z a - Z (a - z)) ^ 2)) *
        (p (a.2 - z.2) * Zx (a - z)) =
        ((2 * π)⁻¹ * ϱ.toFun (z.1 / d) * p (a.2 - z.2) * Zx (a - z)) *
          (1 / √(z.1 ^ 2 + (z.2 + (Z a - Z (a - z))) ^ 2)) := by
      have : z.2 + Z a - Z (a - z) = z.2 + (Z a - Z (a - z)) := by ring
      rw [this]; ring
    rw [heq, ← (hhs.mul_left ((2 * π)⁻¹ * ϱ.toFun (z.1 / d) * p (a.2 - z.2) * Zx (a - z))).tsum_eq]
    congr 1; ext n; dsimp only [F]; ring
  rw [integral_congr_ae hae_sum]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict S) := fun n => by
    have hK1_m : Measurable (K1 n) := measurable_K1 n
    have hm : Measurable (F n) := by
      dsimp only [F]
      refine measurable_const.mul (((((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).measurable.mul
        hK1_m).mul (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
        (((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).measurable)).mul
        (hZx_cont.comp (continuous_const.sub continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hF_lint_sum : (∑' n : ℕ, ∫⁻ z, ‖F n z‖ₑ ∂(volume.restrict S)) ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ z, ‖F n z‖ₑ ∂(volume.restrict S) ≤
        ENNReal.ofReal ((2 * π)⁻¹ * Mp * δ * (1 / 2 : ℝ) ^ n) * ∫⁻ z, ‖Bd z‖ₑ ∂(volume.restrict S) := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
      have hb := hF_bd n z hzS hne
      have hBd_nn : 0 ≤ Bd z := by
        dsimp only [Bd]; split_ifs
        · exact inv_nonneg.2 (rad_nonneg z)
        · exact zero_le_one
        · exact le_rfl
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal hBd_nn,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    have hfin_Bd : ∫⁻ z, ‖Bd z‖ₑ ∂(volume.restrict S) < ⊤ := hBd_int.2
    have hsum_c : (∑' n : ℕ, ENNReal.ofReal ((2 * π)⁻¹ * Mp * δ * (1 / 2 : ℝ) ^ n)) < ⊤ := by
      have hs : Summable (fun n : ℕ => (2 * π)⁻¹ * Mp * δ * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hsum_c hfin_Bd
  rw [integral_tsum hF_meas hF_lint_sum]
  -- Now for EACH `n`, integrate by parts in `z.1` at fixed `z.2 ≠ 0`!
  congr 1; ext n
  have hF_int : Integrable (F n) (volume.restrict S) :=
    (hBd_int.const_mul ((2 * π)⁻¹ * Mp * δ * (1 / 2 : ℝ) ^ n)).mono' (hF_meas n)
      (by
        filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
        rw [Real.norm_eq_abs]; exact hF_bd n z hzS hne)
  -- Check integrability of RHS integrand `G n` on `S`
  let G : ℝ × ℝ → ℝ := fun z =>
    (d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z) *
      p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)
  have hϱ'_bdd : ∃ Mϱ' : ℝ, 0 ≤ Mϱ' ∧ ∀ t : ℝ, |deriv ϱ.toFun t| ≤ Mϱ' := by
    have hcont : Continuous (fun t => |deriv ϱ.toFun t|) :=
      (ϱ.smooth.continuous_deriv (by simp)).abs
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
    refine ⟨max 0 |deriv ϱ.toFun t₀|, le_max_left _ _, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 2
    · exact (ht₀ ht).trans (le_max_right _ _)
    · have hopen : IsOpen ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : t ∈ ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
      have hloc : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        apply ϱ.zero_of_ge_one
        by_contra hlt1; push Not at hlt1; exact hs (abs_le.1 hlt1.le)
      rw [hloc.deriv_eq, deriv_const, abs_zero]; exact le_max_left _ _
  obtain ⟨Mϱ', hMϱ'_nn, hMϱ'⟩ := hϱ'_bdd
  have hG_int : Integrable G (volume.restrict S) := by
    have hG_meas : Measurable G := by
      have hK1_m : Measurable (K1 n) := measurable_K1 n
      have hK2_m : Measurable (K2 n) := measurable_K2 n
      have hϱ'_m : Measurable (fun z : ℝ × ℝ => deriv ϱ.toFun (z.1 / d)) :=
        ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const d)).measurable
      refine (((measurable_const.mul hϱ'_m).mul hK1_m).add
        ((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).measurable.mul hK2_m)).mul
        (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable |>.mul
        (((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable)
    let Cg : ℝ := (d⁻¹ * Mϱ' + (3 * (n : ℝ) + 1)) * Mp * (1 / 2 : ℝ) ^ (n + 1)
    refine (hBd_int.const_mul Cg).mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards [hae_ne0, ae_restrict_mem hS_meas] with z hne hzS
    rw [Real.norm_eq_abs]
    dsimp only [G, Bd]
    by_cases hu : |z.1| ≤ d
    · have hr_pos : 0 < rad z := rad_pos hne
      have hΔ_pow : |Z a - Z (a - z)| ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hdiff_le z).trans (mul_le_mul_of_nonneg_right (by linarith) (le_min zero_le_one hr_pos.le))) _
      have h1 : |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| * |Z a - Z (a - z)| ^ (n + 1) ≤
          d⁻¹ * Mϱ' * (1 / 2 : ℝ) ^ (n + 1) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
        have hK := abs_K1_le n hne
        have hrad_bd : (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
            (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
          by_cases hr1 : rad z ≤ 1
          · simp only [hr1, ↓reduceIte, min_eq_right hr1]
            rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
            exact one_le_inv₀ hr_pos |>.2 hr1
          · push Not at hr1
            simp only [not_le.2 hr1, hu, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
            exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
        calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * |K1 n z| * |Z a - Z (a - z)| ^ (n + 1)
            ≤ d⁻¹ * Mϱ' * (rad z)⁻¹ ^ (n + 1) * ((1 / 2 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              gcongr; exact hMϱ' _
          _ = d⁻¹ * Mϱ' * (1 / 2 : ℝ) ^ (n + 1) * ((rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrad_bd (by positivity)
      have h2 : |ϱ.toFun (z.1 / d) * K2 n z| * |Z a - Z (a - z)| ^ (n + 1) ≤
          (3 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
        rw [abs_mul, abs_of_nonneg (ϱ.range _).1]
        have hK := abs_K2_le n hne
        have hrad_bd : (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
            (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
          by_cases hr1 : rad z ≤ 1
          · simp only [hr1, ↓reduceIte, min_eq_right hr1]
            rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
          · push Not at hr1
            simp only [not_le.2 hr1, hu, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
            exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le)
        calc ϱ.toFun (z.1 / d) * |K2 n z| * |Z a - Z (a - z)| ^ (n + 1)
            ≤ 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
                ((1 / 2 : ℝ) ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by
              gcongr; exact (ϱ.range _).2
          _ = (3 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrad_bd (by positivity)
      rw [abs_mul, abs_mul, abs_pow]
      calc |d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z + ϱ.toFun (z.1 / d) * K2 n z| *
            |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
          ≤ (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| + |ϱ.toFun (z.1 / d) * K2 n z|) *
              Mp * |Z a - Z (a - z)| ^ (n + 1) := by
            gcongr
            · exact abs_add_le _ _
            · exact hp_le _
        _ = Mp * (|d⁻¹ * deriv ϱ.toFun (z.1 / d) * K1 n z| * |Z a - Z (a - z)| ^ (n + 1) +
              |ϱ.toFun (z.1 / d) * K2 n z| * |Z a - Z (a - z)| ^ (n + 1)) := by ring
        _ ≤ Mp * (d⁻¹ * Mϱ' * (1 / 2 : ℝ) ^ (n + 1) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) +
              (3 * (n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hMp_pos.le
        _ = Cg * (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by dsimp only [Cg]; ring
    · push Not at hu
      have hϱ0 : ϱ.toFun (z.1 / d) = 0 :=
        ϱ.zero_of_ge_one (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu.le)
      have hϱ'0 : deriv ϱ.toFun (z.1 / d) = 0 := by
        have hopen : IsOpen ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
        have hmem : z.1 / d ∈ ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := by
          intro h; have := abs_le.2 h; rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos] at this; linarith
        have hloc : ϱ.toFun =ᶠ[𝓝 (z.1 / d)] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with s hs
          apply ϱ.zero_of_ge_one; by_contra hlt1; push Not at hlt1; exact hs (abs_le.1 hlt1.le)
        rw [hloc.deriv_eq, deriv_const]
      simp only [hϱ0, hϱ'0, mul_zero, zero_mul, add_zero, abs_zero]
      have hnn : 0 ≤ (if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ d then 1 else 0) := by
        split_ifs
        · exact inv_nonneg.2 (rad_nonneg z)
        · exact zero_le_one
        · exact le_rfl
      positivity
  -- Apply Fubini (`integral_prod_symm`) on `S = univ ×ˢ Icc (-2 hi) (2 hi)` and 1D FTC in `u` at fixed `v ≠ 0`!
  dsimp only [velTerm2]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hF_int hG_int ⊢
  rw [integral_prod_symm _ hF_int, integral_prod_symm _ hG_int, ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hv_ne : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hv_ne] with v hv _
  -- At fixed `v ≠ 0`, `f(u) := ϱ(u/d) * K1 n (u, v)` and `g(u) := (n + 1)⁻¹ * (Z a - Z (a.1 - u, a.2 - v))^(n + 1)`
  -- are `C¹` on ALL OF `ℝ` and `f(u) = 0` for `|u| ≥ d`!
  let f1 : ℝ → ℝ := fun u => ϱ.toFun (u / d) * K1 n (u, v)
  let f1' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d) * K1 n (u, v) + ϱ.toFun (u / d) * K2 n (u, v)
  let g1 : ℝ → ℝ := fun u => ((n + 1 : ℝ)⁻¹) * (Z a - Z (a.1 - u, a.2 - v)) ^ (n + 1)
  let g1' : ℝ → ℝ := fun u => (Z a - Z (a.1 - u, a.2 - v)) ^ n * Zx (a.1 - u, a.2 - v)
  have hf1_deriv : ∀ u : ℝ, HasDerivAt f1 (f1' u) u := fun u => by
    have h1 : HasDerivAt (fun s : ℝ => ϱ.toFun (s / d)) (d⁻¹ * deriv ϱ.toFun (u / d)) u := by
      have hdiv : HasDerivAt (fun s : ℝ => s / d) d⁻¹ u := by
        simpa using (hasDerivAt_id u).div_const d
      have hϱd : HasDerivAt ϱ.toFun (deriv ϱ.toFun (u / d)) (u / d) :=
        (ϱ.smooth.differentiable (by simp) _).hasDerivAt
      simpa [Function.comp_def, mul_comm] using hϱd.comp u hdiv
    have h2 : HasDerivAt (fun s : ℝ => K1 n (s, v)) (K2 n (u, v)) u :=
      hasDerivAt_K1_fst n (fun h0 => hv (congrArg Prod.snd h0))
    exact h1.mul h2
  have hg1_deriv : ∀ u : ℝ, HasDerivAt g1 (g1' u) u := fun u => by
    have hsub : HasDerivAt (fun s : ℝ => Z a - Z (a.1 - s, a.2 - v)) (Zx (a.1 - u, a.2 - v)) u := by
      have hlin : HasDerivAt (fun s : ℝ => a.1 - s) (-1) u := by
        simpa using (hasDerivAt_const u a.1).fun_sub (hasDerivAt_id u)
      have hZ1 : HasDerivAt (fun s : ℝ => Z (s, a.2 - v)) (Zx (a.1 - u, a.2 - v)) (a.1 - u) := by
        have hd1 : HasDerivAt (fun s : ℝ => (s, a.2 - v)) (1, 0) (a.1 - u) :=
          (hasDerivAt_id (a.1 - u)).prodMk (hasDerivAt_const _ _)
        have hZf := (hZ_cd.differentiable (by simp) (a.1 - u, a.2 - v)).hasFDerivAt
        have hcomp := hZf.comp_hasDerivAt (a.1 - u) hd1
        rwa [← hZx_eq (a.1 - u, a.2 - v)] at hcomp
      have hcomp := hZ1.comp u hlin
      simpa using (hasDerivAt_const u (Z a)).fun_sub hcomp
    have hpow := (hsub.fun_pow (n + 1)).const_mul ((n + 1 : ℝ)⁻¹)
    convert hpow using 1
    dsimp only [g1']
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn1]
  have hf1_zero : ∀ u : ℝ, d ≤ |u| → f1 u = 0 ∧ f1' u = 0 := fun u hu => by
    have hge1 : 1 ≤ |u / d| := by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hu
    have h0 : ϱ.toFun (u / d) = 0 := ϱ.zero_of_ge_one hge1
    refine ⟨by simp [f1, h0], ?_⟩
    by_cases hgt : d < |u|
    · have hopen : IsOpen ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : u / d ∈ ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := by
        intro h; have := abs_le.2 h; rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos] at this; linarith
      have hloc : ϱ.toFun =ᶠ[𝓝 (u / d)] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        apply ϱ.zero_of_ge_one; by_contra hlt1; push Not at hlt1; exact hs (abs_le.1 hlt1.le)
      simp [f1', h0, hloc.deriv_eq, deriv_const]
    · -- At `|u| = d`, `deriv ϱ.toFun (±1) = 0` by continuity of `deriv ϱ` from outside `[-1, 1]`!
      have hcont : Continuous (deriv ϱ.toFun) := ϱ.smooth.continuous_deriv (by simp)
      have hzero_ext : ∀ s : ℝ, 1 < |s| → deriv ϱ.toFun s = 0 := by
        intro s hs
        have hopen : IsOpen ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
        have hmem : s ∈ ((Icc (-1 : ℝ) 1)ᶜ : Set ℝ) := fun h => by linarith [abs_le.2 h]
        have hloc : ϱ.toFun =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with t ht
          apply ϱ.zero_of_ge_one; by_contra hlt1; push Not at hlt1; exact ht (abs_le.1 hlt1.le)
        rw [hloc.deriv_eq, deriv_const]
      have h1 : |u / d| = 1 := by
        have : |u| = d := le_antisymm (not_lt.1 hgt) hu
        rw [abs_div, abs_of_pos hd_pos, this, div_self hd_pos.ne']
      have hderiv0 : deriv ϱ.toFun (u / d) = 0 := by
        rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
        · rw [hpos]
          have htend : Tendsto (fun k : ℕ => (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
            have h0' : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h0'
          exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
            (tendsto_const_nhds.congr fun k => (hzero_ext _ (by
              rw [abs_of_pos (by positivity)]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])).symm)
        · rw [hneg]
          have htend : Tendsto (fun k : ℕ => (-1 : ℝ) - ((k : ℝ) + 1)⁻¹) atTop (𝓝 (-1)) := by
            have h0' : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0'
          exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp htend)
            (tendsto_const_nhds.congr fun k => (hzero_ext _ (by
              rw [abs_of_neg (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])]
              linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])).symm)
      simp [f1', h0, hderiv0]
  have hf1'_cont : Continuous f1' := by
    have hK1_c : Continuous (fun u : ℝ => K1 n (u, v)) :=
      (continuousOn_K1 n).comp_continuous (continuous_id.prodMk continuous_const)
        (fun u h0 => hv (congrArg Prod.snd h0))
    have hK2_c : Continuous (fun u : ℝ => K2 n (u, v)) :=
      (continuousOn_K2 n).comp_continuous (continuous_id.prodMk continuous_const)
        (fun u h0 => hv (congrArg Prod.snd h0))
    exact ((continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).mul hK1_c).add
      ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul hK2_c)
  have hg1'_cont : Continuous g1' :=
    ((continuous_const.sub (hZ_cd.continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const))).pow n).mul
      (hZx_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
  have hf1_cont : Continuous f1 :=
    (ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul
      ((continuousOn_K1 n).comp_continuous (continuous_id.prodMk continuous_const)
        (fun u h0 => hv (congrArg Prod.snd h0)))
  have hg1_cont : Continuous g1 :=
    continuous_const.mul ((continuous_const.sub (hZ_cd.continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const))).pow (n + 1))
  -- 1D FTC on `[-(d + 1), d + 1]`!
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => f1 u * g1 u) (f' := fun u => f1' u * g1 u + f1 u * g1' u)
    (a := -(d + 1)) (b := d + 1)
    (fun u _ => (hf1_deriv u).mul (hg1_deriv u))
    (((hf1'_cont.mul hg1_cont).add (hf1_cont.mul hg1'_cont)).intervalIntegrable (-(d + 1)) (d + 1))
  have hbd_zero : f1 (d + 1) * g1 (d + 1) - f1 (-(d + 1)) * g1 (-(d + 1)) = 0 := by
    have h1 := (hf1_zero (d + 1) (by rw [abs_of_pos (by linarith)]; linarith)).1
    have h2 := (hf1_zero (-(d + 1)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
    rw [h1, h2]; ring
  rw [hbd_zero] at hftc
  have hadd : ∫ u in (-(d + 1))..(d + 1), (f1' u * g1 u + f1 u * g1' u) =
      (∫ u in (-(d + 1))..(d + 1), f1' u * g1 u) + ∫ u in (-(d + 1))..(d + 1), f1 u * g1' u :=
    intervalIntegral.integral_add
      ((hf1'_cont.mul hg1_cont).intervalIntegrable (-(d + 1)) (d + 1))
      ((hf1_cont.mul hg1'_cont).intervalIntegrable (-(d + 1)) (d + 1))
  have hibp_int : ∫ u in (-(d + 1))..(d + 1), f1 u * g1' u = -∫ u in (-(d + 1))..(d + 1), f1' u * g1 u := by
    linarith [hftc, hadd]
  -- Extend from `[-(d + 1), d + 1]` to `ℝ` (both integrands vanish outside `[-d, d]`)!
  have hfull1 : ∫ u : ℝ, f1 u * g1' u = ∫ u in (-(d + 1))..(d + 1), f1 u * g1' u := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Ioc (-(d + 1)) (d + 1)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hge : d ≤ |u| := by
        by_contra hlt; push Not at hlt
        have := abs_lt.1 hlt
        exact hu ⟨by linarith, by linarith⟩
      rw [(hf1_zero u hge).1, zero_mul]
  have hfull2 : ∫ u : ℝ, f1' u * g1 u = ∫ u in (-(d + 1))..(d + 1), f1' u * g1 u := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Ioc (-(d + 1)) (d + 1)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hge : d ≤ |u| := by
        by_contra hlt; push Not at hlt
        have := abs_lt.1 hlt
        exact hu ⟨by linarith, by linarith⟩
      rw [(hf1_zero u hge).2, zero_mul]
  have hibp_R : ∫ u : ℝ, f1 u * g1' u = -∫ u : ℝ, f1' u * g1 u := by
    rw [hfull1, hfull2, hibp_int]
  -- Match LHS `∫ u, F n (u, v)` and RHS `-(2π)⁻¹ * (n + 1)⁻¹ * ∫ u, G (u, v)`!
  have hLHS_v : ∫ u : ℝ, F n (u, v) = ((2 * π)⁻¹ * p (a.2 - v)) * ∫ u : ℝ, f1 u * g1' u := by
    rw [← integral_const_mul]
    congr 1; ext u; dsimp only [F, f1, g1']
    have hpair : a - (u, v) = (a.1 - u, a.2 - v) := rfl
    rw [hpair]; ring
  have hRHS_v : (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹)) * ∫ u : ℝ, G (u, v) =
      -((2 * π)⁻¹ * p (a.2 - v)) * ∫ u : ℝ, f1' u * g1 u := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext u; dsimp only [G, f1', g1]
    have hpair : a - (u, v) = (a.1 - u, a.2 - v) := rfl
    rw [hpair]; ring
  rw [hLHS_v, hRHS_v, hibp_R]
  ring

/-! ### 5. Uniform `C^{m+1}` Smoothness & Bounds on `∑' n, velTerm1` and `∑' n, velTerm2` -/

/-- Master `C^{m+1}` bound for the horizontal/vertical velocity series with arbitrary smooth bounded
cutoff `w, w' : ℝ → ℝ` satisfying `|w(u)| ≤ M_w` and `|w'(u)| ≤ M_w' / (1 + |u|)` (or supported on
`|u| ≥ a` for the `O(1/a)` tail estimate!). -/
theorem velSeries_contDiff_and_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (w w' : ℝ → ℝ) (A1 A2 : ℝ), 0 ≤ A1 → 0 ≤ A2 →
        Measurable w → Measurable w' →
        (∀ n : ℕ, ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
          |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ A1) →
        (∀ n : ℕ, ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi),
          (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
            (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * A2) →
        (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ =>
          |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1))
          ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) →
        (∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ =>
          (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
            (min 1 (rad z)) ^ (n + 1))
          ((univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)) volume) →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
          ContDiff ℝ (m + 2 : ℕ) Z →
          (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) →
          (ContDiff ℝ (m + 1 : ℕ) (fun a => ∑' n : ℕ, velTerm1 hi w p Z n a) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun x => ∑' n : ℕ, velTerm1 hi w p Z n x) a‖ ≤ C * A1 * δ) ∧
          (ContDiff ℝ (m + 1 : ℕ) (fun a => ∑' n : ℕ, velTerm2 hi w w' p Z n a) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun x => ∑' n : ℕ, velTerm2 hi w w' p Z n x) a‖ ≤ C * A2 * δ) := by
  -- Uniform bound `Mp` on `‖iteratedFDeriv ℝ j p y‖` for `j ≤ m + 1`, `y ∈ ℝ`!
  have hMp_ex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ M := fun j => by
    have hcont : Continuous (fun y : ℝ => ‖iteratedFDeriv ℝ j p y‖) :=
      (hp_cd.continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.2 le_top)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (show -(hi + 1) ≤ hi + 1 by linarith)) hcont.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j p y₀‖, le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-(hi + 1)) (hi + 1)
    · exact (hy₀ hy).trans (le_max_right _ _)
    · have hopen : IsOpen ((Icc (-hi) hi)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
      have hmem : y ∈ ((Icc (-hi) hi)ᶜ : Set ℝ) := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have hloc : p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hmem] with s hs
        apply hp_zero; intro hIoo; exact hs (abs_le.1 hIoo.2.le)
      have h0 : iteratedFDeriv ℝ j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
        cases j with
        | zero => ext; simp
        | succ j => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : ℝ)) y
      rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, h0, norm_zero]
      exact le_max_left _ _
  choose Mpj hMpj_nn hMpj using hMp_ex
  let Mp : ℝ := 1 + ∑ j ∈ range (m + 2), Mpj j
  have hMp_pos : 0 < Mp := by
    have : 0 ≤ ∑ j ∈ range (m + 2), Mpj j := Finset.sum_nonneg fun j _ => hMpj_nn j
    dsimp only [Mp]; linarith
  have hp_bd : ∀ j ≤ m + 1, ∀ y : ℝ, ‖iteratedFDeriv ℝ j p y‖ ≤ Mp := fun j hj y =>
    (hMpj j y).trans (by
      have := Finset.single_le_sum (fun k _ => hMpj_nn k) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      dsimp only [Mp]; linarith)
  -- Polynomial-vs-exponential summability: `∑' n, ((n + 2) : ℝ)^(m + 1) * (1/2)^n < ∞`!
  have hpoly_sum : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    -- `(n + 2)^(m + 1) * (2/3)^n` is bounded (ratios `< 1` for `n` large), times `(3/4)^n`!
    -- Even simpler: by `isLittleO` / `summable_pow_mul_geometric_of_norm_lt_one`!
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (m + 1) (r := (1 / 2 : ℝ)) (by norm_num)
    have hshift : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (n + 2)) :=
      h1.comp_injective (add_left_injective 2)
    refine (hshift.mul_left 4).congr fun n => ?_
    rw [pow_add]; ring
  let S_poly : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n
  have hS_poly_pos : 0 < S_poly := by
    have h0 : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ 0 := by positivity
    exact lt_of_lt_of_le h0 (hpoly_sum.le_tsum 0 (fun _ _ => by positivity))
  let C : ℝ := (2 * π)⁻¹ * Mp * 2 * S_poly
  refine ⟨C, 1 / 4, by positivity, by norm_num, le_rfl, ?_⟩
  intro w w' A1 A2 hA1 hA2 hw_m hw'_m hI1 hI2 hInt1 hInt2 Z δ hδ0 hδ hZ_cd hZ_bd
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hae_ne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp
  have h2δ_le : 2 * δ ≤ 1 / 2 := by linarith
  -- Part 1: Horizontal series `∑' n, velTerm1 hi w p Z n a`
  have h1_term : ∀ n : ℕ, ContDiff ℝ (m + 1 : ℕ) (velTerm1 hi w p Z n) ∧
      ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (velTerm1 hi w p Z n) a‖ ≤
          ((2 * π)⁻¹ * Mp * A1 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    intro n
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
      (2 * π)⁻¹ * w z.1 * K1 (n + 1) z * (p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
    let B : ℝ × ℝ → ℝ := fun z =>
      ((2 * π)⁻¹ * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
        (|w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1))
    have hB_int : Integrable B (volume.restrict S) := (hInt1 n).const_mul _
    have hB_nn : ∀ z, 0 ≤ B z := fun z => by
      dsimp only [B]
      have h1 : 0 ≤ (rad z)⁻¹ ^ (n + 2) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
      have h2 : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      positivity
    have hF_cd : ∀ z, ContDiff ℝ (m + 1 : ℕ) (fun a => F a z) := fun z => by
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => p (a.2 - z.2)) :=
        (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_snd.sub contDiff_const)
      have hgz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Z a - Z (a - z)) :=
        (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      exact contDiff_const.mul (hpz.mul (hgz.pow (n + 1)))
    have hF_meas : ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) (volume.restrict S) := by
      intro i hi a
      have hK1_m : Measurable (K1 (n + 1)) := measurable_K1 (n + 1)
      have hcoef_m : Measurable (fun z : ℝ × ℝ => (2 * π)⁻¹ * w z.1 * K1 (n + 1) z) :=
        (measurable_const.mul (hw_m.comp measurable_fst)).mul hK1_m
      -- `z ↦ iteratedFDeriv ℝ i (fun x => p(x.2 - z.2) * (Z x - Z(x - z))^(n+1)) a` is CONTINUOUS in `z`!
      -- Wait: `H(a, z) = p(a.2 - z.2) * (Z a - Z(a - z))^(n+1)` is jointly `ContDiff ℝ (m + 1)` on `ℝ² × ℝ²`,
      -- so its `i`-th partial Fréchet derivative in `a` is continuous in `z`!
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => p (q.1.2 - q.2.2) * (Z q.1 - Z (q.1 - q.2)) ^ (n + 1)
      have hH_cd : ContDiff ℝ (m + 1 : ℕ) H := by
        have h1 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => p (q.1.2 - q.2.2)) :=
          (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))
        have h2 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Z q.1 - Z (q.1 - q.2)) :=
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        exact h1.mul (h2.pow (n + 1))
      -- `iteratedFDeriv ℝ i (fun x => H (x, z)) a` equals `(iteratedFDeriv ℝ i H (a, z)).compContinuousLinearMap (fun _ => inl)`!
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hH_slice : ∀ z : ℝ × ℝ,
          iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a =
          (iteratedFDeriv ℝ i H (a, z)).compContinuousLinearMap (fun _ => inlL) := by
        intro z
        have heq : (fun x : ℝ × ℝ => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) =
            (fun q => H (q + ((0 : ℝ × ℝ), z))) ∘ ⇑inlL := by
          ext x; dsimp only [H, inlL, Function.comp_apply]; simp
        rw [heq]
        have hcomp := inlL.iteratedFDeriv_comp_right
          (f := fun q => H (q + ((0 : ℝ × ℝ), z)))
          ((hH_cd.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ × ℝ), z))))).of_le
            (by exact_mod_cast hi)) a (i := i) le_rfl
        rw [hcomp, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := H) ((0 : ℝ × ℝ), z) (inlL a)]
        have hpair : inlL a + ((0 : ℝ × ℝ), z) = (a, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hH_cont : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a) := by
        simp_rw [hH_slice]
        have h1 : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i H (a, z)) :=
          (hH_cd.continuous_iteratedFDeriv (m := i) (by exact_mod_cast hi)).comp
            (continuous_const.prodMk continuous_id)
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp h1
      have hF_eq : (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) =
          fun z => ((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) •
            iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a := by
        funext z
        change iteratedFDeriv ℝ i (((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) •
          fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a = _
        exact iteratedFDeriv_const_smul_apply (a := (2 * π)⁻¹ * w z.1 * K1 (n + 1) z)
          (((hH_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast hi)).contDiffAt)
      rw [hF_eq]
      exact hcoef_m.aestronglyMeasurable.smul hH_cont.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m + 1, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne a
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - z.2)) :=
        (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_snd.sub contDiff_const)
      have hgz : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => Z x - Z (x - z)) :=
        (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hsmul := iteratedFDeriv_const_smul_apply (a := (2 * π)⁻¹ * w z.1 * K1 (n + 1) z)
        ((hpz.mul (hgz.pow (n + 1))).of_le (by exact_mod_cast hi)).contDiffAt (x := a)
      change ‖iteratedFDeriv ℝ i (((2 * π)⁻¹ * w z.1 * K1 (n + 1) z) •
        fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖ ≤ B z
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have h1 := norm_iteratedFDeriv_p_mul_diff_pow_le hMp_pos.le hp_cd hp_bd hδ0 hZ_cd hZ_bd z
        (k := n + 1) (Nat.succ_pos n) hi a
      have hpow_i : ((n + 2 : ℕ) : ℝ) ^ i ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_cast; omega) hi
      have hK1 := abs_K1_le (n + 1) hne
      calc (2 * π)⁻¹ * |w z.1| * |K1 (n + 1) z| *
            ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖
          ≤ (2 * π)⁻¹ * |w z.1| * (rad z)⁻¹ ^ (n + 2) *
              (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1)) := by
            have h1' : ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖ ≤
                Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1) :=
              h1.trans (by
                have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
                gcongr)
            have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
            have hrad_nn : 0 ≤ (rad z)⁻¹ ^ (n + 2) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
            gcongr
        _ = B z := by dsimp only [B]; rw [mul_pow]; ring
    obtain ⟨hcd_n, hbd_n⟩ := contDiff_integral_of_dominated hB_int hB_nn (m + 1) F hF_cd hF_meas hF_bd
    have hfun_eq : velTerm1 hi w p Z n = fun a => ∫ z in S, F a z := by
      ext a; dsimp only [velTerm1, F, S]; rw [← integral_const_mul]; congr 1; ext z; ring
    rw [hfun_eq]
    refine ⟨hcd_n, fun i hi a => (hbd_n i hi a).trans ?_⟩
    dsimp only [B]
    rw [integral_const_mul]
    have hpow_d : (2 * δ) ^ (n + 1) ≤ (2 * δ) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2δ_le n) (by positivity)
    have hint_nn : 0 ≤ ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) :=
      integral_nonneg fun z => mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _))
        (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)
    calc ((2 * π)⁻¹ * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
          ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        ≤ ((2 * π)⁻¹ * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * ((2 * δ) * (1 / 2 : ℝ) ^ n)) * A1 := by
          gcongr
          exact hI1 n
      _ = ((2 * π)⁻¹ * Mp * A1 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by ring
  -- Part 2: Vertical series `∑' n, velTerm2 hi w w' p Z n a`
  have h2_term : ∀ n : ℕ, ContDiff ℝ (m + 1 : ℕ) (velTerm2 hi w w' p Z n) ∧
      ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (velTerm2 hi w w' p Z n) a‖ ≤
          ((2 * π)⁻¹ * Mp * A2 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
    intro n
    let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a z =>
      (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) *
        (p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
    let B : ℝ × ℝ → ℝ := fun z =>
      ((2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
        ((|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
          (min 1 (rad z)) ^ (n + 1))
    have hB_int : Integrable B (volume.restrict S) := (hInt2 n).const_mul _
    have hB_nn : ∀ z, 0 ≤ B z := fun z => by
      dsimp only [B]
      have h1 : 0 ≤ (rad z)⁻¹ ^ (n + 1) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
      have h2 : 0 ≤ (rad z)⁻¹ ^ (n + 2) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
      have h3 : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
      positivity
    have hF_cd : ∀ z, ContDiff ℝ (m + 1 : ℕ) (fun a => F a z) := fun z => by
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => p (a.2 - z.2)) :=
        (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_snd.sub contDiff_const)
      have hgz : ContDiff ℝ (m + 1 : ℕ) (fun a : ℝ × ℝ => Z a - Z (a - z)) :=
        (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      exact contDiff_const.mul (hpz.mul (hgz.pow (n + 1)))
    have hF_meas : ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
        AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) (volume.restrict S) := by
      intro i hi a
      have hK1_m : Measurable (K1 n) := measurable_K1 n
      have hK2_m : Measurable (K2 n) := measurable_K2 n
      have hcoef_m : Measurable (fun z : ℝ × ℝ =>
          -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) :=
        measurable_const.mul (((hw'_m.comp measurable_fst).mul hK1_m).add ((hw_m.comp measurable_fst).mul hK2_m))
      let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => p (q.1.2 - q.2.2) * (Z q.1 - Z (q.1 - q.2)) ^ (n + 1)
      have hH_cd : ContDiff ℝ (m + 1 : ℕ) H := by
        have h1 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => p (q.1.2 - q.2.2)) :=
          (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp
            ((contDiff_snd.comp contDiff_fst).sub (contDiff_snd.comp contDiff_snd))
        have h2 : ContDiff ℝ (m + 1 : ℕ) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Z q.1 - Z (q.1 - q.2)) :=
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp contDiff_fst).sub
            ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_fst.sub contDiff_snd))
        exact h1.mul (h2.pow (n + 1))
      let inlL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)
      have hH_slice : ∀ z : ℝ × ℝ,
          iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a =
          (iteratedFDeriv ℝ i H (a, z)).compContinuousLinearMap (fun _ => inlL) := by
        intro z
        have heq : (fun x : ℝ × ℝ => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) =
            (fun q => H (q + ((0 : ℝ × ℝ), z))) ∘ ⇑inlL := by
          ext x; dsimp only [H, inlL, Function.comp_apply]; simp
        rw [heq]
        have hcomp := inlL.iteratedFDeriv_comp_right
          (f := fun q => H (q + ((0 : ℝ × ℝ), z)))
          ((hH_cd.comp (contDiff_id.add (contDiff_const (c := ((0 : ℝ × ℝ), z))))).of_le
            (by exact_mod_cast hi)) a (i := i) le_rfl
        rw [hcomp, iteratedFDeriv_comp_add_right (𝕜 := ℝ) i (f := H) ((0 : ℝ × ℝ), z) (inlL a)]
        have hpair : inlL a + ((0 : ℝ × ℝ), z) = (a, z) := by ext <;> simp [inlL]
        rw [hpair]
      have hH_cont : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a) := by
        simp_rw [hH_slice]
        have h1 : Continuous (fun z : ℝ × ℝ => iteratedFDeriv ℝ i H (a, z)) :=
          (hH_cd.continuous_iteratedFDeriv (m := i) (by exact_mod_cast hi)).comp
            (continuous_const.prodMk continuous_id)
        exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => inlL)).continuous.comp h1
      have hF_eq : (fun z => iteratedFDeriv ℝ i (fun x => F x z) a) =
          fun z => (-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) •
            iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a := by
        funext z
        change iteratedFDeriv ℝ i ((-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z)) •
          fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a = _
        exact iteratedFDeriv_const_smul_apply
          (a := -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z))
          (((hH_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast hi)).contDiffAt)
      rw [hF_eq]
      exact hcoef_m.aestronglyMeasurable.smul hH_cont.aestronglyMeasurable
    have hF_bd : ∀ i ≤ m + 1, ∀ᵐ z ∂(volume.restrict S), ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (fun x => F x z) a‖ ≤ B z := by
      intro i hi
      filter_upwards [hae_ne0] with z hne a
      have hpz : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => p (x.2 - z.2)) :=
        (hp_cd.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_snd.sub contDiff_const)
      have hgz : ContDiff ℝ (m + 1 : ℕ) (fun x : ℝ × ℝ => Z x - Z (x - z)) :=
        (hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).sub
          ((hZ_cd.of_le (by exact_mod_cast Nat.le_succ (m + 1))).comp (contDiff_id.sub contDiff_const))
      have hsmul := iteratedFDeriv_const_smul_apply
        (a := -(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * (w' z.1 * K1 n z + w z.1 * K2 n z))
        ((hpz.mul (hgz.pow (n + 1))).of_le (by exact_mod_cast hi)).contDiffAt (x := a)
      change ‖iteratedFDeriv ℝ i ((-(2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) *
        (w' z.1 * K1 n z + w z.1 * K2 n z)) • fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖ ≤ B z
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have h1 := norm_iteratedFDeriv_p_mul_diff_pow_le hMp_pos.le hp_cd hp_bd hδ0 hZ_cd hZ_bd z
        (k := n + 1) (Nat.succ_pos n) hi a
      have hpow_i : ((n + 2 : ℕ) : ℝ) ^ i ≤ ((n + 2 : ℕ) : ℝ) ^ (m + 1) :=
        pow_le_pow_right₀ (by norm_cast; omega) hi
      have hker : |w' z.1 * K1 n z + w z.1 * K2 n z| ≤
          |w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
        calc |w' z.1 * K1 n z + w z.1 * K2 n z|
            ≤ |w' z.1| * |K1 n z| + |w z.1| * |K2 n z| := by
              simpa [abs_mul] using abs_add_le (w' z.1 * K1 n z) (w z.1 * K2 n z)
          _ ≤ |w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left (abs_K1_le n hne) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (abs_K2_le n hne) (abs_nonneg _))
          _ = _ := by ring
      have h1' : ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖ ≤
          Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1) :=
        h1.trans (by
          have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
          gcongr)
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * |w' z.1 * K1 n z + w z.1 * K2 n z| *
            ‖iteratedFDeriv ℝ i (fun x => p (x.2 - z.2) * (Z x - Z (x - z)) ^ (n + 1)) a‖
          ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) *
              (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
              (Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ * min 1 (rad z)) ^ (n + 1)) := by
            have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
            have hr1 : 0 ≤ (rad z)⁻¹ ^ (n + 1) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
            have hr2 : 0 ≤ (rad z)⁻¹ ^ (n + 2) := pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _
            gcongr
        _ = B z := by dsimp only [B]; rw [mul_pow]; ring
    obtain ⟨hcd_n, hbd_n⟩ := contDiff_integral_of_dominated hB_int hB_nn (m + 1) F hF_cd hF_meas hF_bd
    have hfun_eq : velTerm2 hi w w' p Z n = fun a => ∫ z in S, F a z := by
      ext a; dsimp only [velTerm2, F, S]; rw [← integral_const_mul]; congr 1; ext z; ring
    rw [hfun_eq]
    refine ⟨hcd_n, fun i hi a => (hbd_n i hi a).trans ?_⟩
    dsimp only [B]
    rw [integral_const_mul]
    have hpow_d : (2 * δ) ^ (n + 1) ≤ (2 * δ) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2δ_le n) (by positivity)
    have hcancel : ((n + 1 : ℝ)⁻¹) * (((n : ℝ) + 1) * A2) = A2 := by
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
    have hint_nn : 0 ≤ ∫ z in S, (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1) :=
      integral_nonneg fun z => mul_nonneg
        (add_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _))
          (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _)))
        (pow_nonneg (le_min zero_le_one (rad_nonneg z)) _)
    calc ((2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * (2 * δ) ^ (n + 1)) *
          ∫ z in S, (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
            (min 1 (rad z)) ^ (n + 1)
        ≤ ((2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) * Mp * ((n + 2 : ℕ) : ℝ) ^ (m + 1) * ((2 * δ) * (1 / 2 : ℝ) ^ n)) *
            (((n : ℝ) + 1) * A2) := by
          gcongr
          exact hI2 n
      _ = ((2 * π)⁻¹ * Mp * (((n + 1 : ℝ)⁻¹) * (((n : ℝ) + 1) * A2)) * (2 * δ)) *
            (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by ring
      _ = ((2 * π)⁻¹ * Mp * A2 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n) := by
          rw [hcancel]
  -- Sum both series using `contDiff_tsum_of_dominated`!
  have h1_sum := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * Mp * A1 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) (m + 1) (velTerm1 hi w p Z)
    (fun n => (h1_term n).1) (fun n => (h1_term n).2)
  have h2_sum := contDiff_tsum_of_dominated
    (u := fun n => ((2 * π)⁻¹ * Mp * A2 * (2 * δ)) * (((n + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ n))
    (hpoly_sum.mul_left _) (fun _ => by positivity) (m + 1) (velTerm2 hi w w' p Z)
    (fun n => (h2_term n).1) (fun n => (h2_term n).2)
  refine ⟨⟨h1_sum.1, fun i hi a => (h1_sum.2 i hi a).trans_eq ?_⟩,
    ⟨h2_sum.1, fun i hi a => (h2_sum.2 i hi a).trans_eq ?_⟩⟩
  · rw [tsum_mul_left]; dsimp only [C, S_poly]; ring
  · rw [tsum_mul_left]; dsimp only [C, S_poly]; ring

/-! ### 6. Uniform-in-`d` & `O(δ/d)` Tail Corollaries + Dyadic `C^k` Cauchy Limit -/

/-- For a Gevrey bump `ϱ`, `deriv ϱ.toFun s = 0` for `|s| < 1 / 2` and for `|s| ≥ 1`, and
`deriv ϱ.toFun` is globally bounded. -/
lemma gevreyBump_deriv_props (ϱ : GevreyBump) :
    (∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0) ∧
    (∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv ϱ.toFun s| ≤ M) := by
  have hlt : ∀ s : ℝ, |s| < 1 / 2 → deriv ϱ.toFun s = 0 := by
    intro s hs
    have hopen : IsOpen (Ioo (-1 / 2 : ℝ) (1 / 2)) := isOpen_Ioo
    have hmem : s ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      have := abs_lt.1 hs; exact ⟨by linarith, by linarith⟩
    have hloc : ϱ.toFun =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with t ht
      exact ϱ.one t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [hloc.deriv_eq, deriv_const]
  have hge : ∀ s : ℝ, 1 ≤ |s| → deriv ϱ.toFun s = 0 := by
    intro s hs
    obtain ⟨r, hr1, hr0⟩ := ϱ.support
    have hopen : IsOpen ((Icc (-r) r)ᶜ : Set ℝ) := isClosed_Icc.isOpen_compl
    have hmem : s ∈ ((Icc (-r) r)ᶜ : Set ℝ) := fun h => by linarith [abs_le.2 h]
    have hloc : ϱ.toFun =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with t ht
      apply hr0; by_contra hlt; push Not at hlt; exact ht (abs_le.1 hlt.le)
    rw [hloc.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    ((ϱ.smooth.continuous_deriv (by simp)).abs.continuousOn)
  refine ⟨hlt, hge, max 0 |deriv ϱ.toFun M|, le_max_left _ _, fun s => ?_⟩
  by_cases hs : |s| ≤ 1
  · exact (hM.2 (abs_le.1 hs)).trans (le_max_right _ _)
  · push Not at hs
    rw [hge s hs.le, abs_zero]
    exact le_max_left _ _

/-- Pointwise domination of `(rad z)⁻¹^(n + 2) * min 1 (rad z)^(n + 1)` by the strip envelope. -/
private lemma rad_pow_min_le_env {n : ℕ} {z : ℝ × ℝ} (hne : z ≠ (0, 0)) :
    (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
      if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹ := by
  have hr_pos : 0 < rad z := rad_pos hne
  by_cases hr1 : rad z ≤ 1
  · simp only [hr1, ↓reduceIte, min_eq_right hr1]
    have h1 : (rad z)⁻¹ ^ (n + 2) * (rad z) ^ (n + 1) = (rad z)⁻¹ := by
      rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
    exact h1.le
  · push Not at hr1
    simp only [not_le.2 hr1, ↓reduceIte, min_eq_left hr1.le, one_pow, mul_one]
    have hpow2 : (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 := by
      have hinv1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
      calc (rad z)⁻¹ ^ (n + 2) = (rad z)⁻¹ ^ n * (rad z)⁻¹ ^ 2 := by rw [← pow_add]
        _ ≤ 1 * (rad z)⁻¹ ^ 2 := by gcongr; exact pow_le_one₀ (inv_nonneg.2 hr_pos.le) hinv1
        _ = (rad z)⁻¹ ^ 2 := one_mul _
    split_ifs with hz1
    · exact hpow2.trans (pow_le_one₀ (inv_nonneg.2 hr_pos.le) (inv_le_one_of_one_le₀ hr1.le))
    · push Not at hz1
      have hle : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      calc (rad z)⁻¹ ^ (n + 2) ≤ (rad z)⁻¹ ^ 2 := hpow2
        _ ≤ (|z.1|⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hr_pos.le) (inv_anti₀ (by linarith) hle) 2
        _ = (|z.1| ^ 2)⁻¹ := by rw [inv_pow]

/-- Pointwise bound on the differentiated bump term `|d⁻¹ * ϱ'(u/d)| * (rad z)⁻¹^(n+1) * min 1 (rad z)^(n+1)`. -/
private lemma deriv_bump_rad_le (ϱ : GevreyBump) {Mϱ' : ℝ}
    (hMϱ' : ∀ s : ℝ, |deriv ϱ.toFun s| ≤ Mϱ')
    {hi d : ℝ} (hhi : 0 < hi) (hd : 4 * (hi + 1) ≤ d) (n : ℕ) (z : ℝ × ℝ) :
    |d⁻¹ * deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
      if |z.1| < d / 2 then 0 else Mϱ' * (|z.1| ^ 2)⁻¹ := by
  have hprops := gevreyBump_deriv_props ϱ
  have hd_pos : 0 < d := by linarith
  by_cases hlt_half : |z.1| < d / 2
  · simp only [hlt_half, ↓reduceIte]
    have harg : |z.1 / d| < 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith
    rw [hprops.1 _ harg, mul_zero, abs_zero, zero_mul, zero_mul]
  · simp only [hlt_half, ↓reduceIte]
    push Not at hlt_half
    by_cases hge_d : d ≤ |z.1|
    · have harg : 1 ≤ |z.1 / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hge_d
      rw [hprops.2.1 _ harg, mul_zero, abs_zero, zero_mul, zero_mul]
      have hM_nn : 0 ≤ Mϱ' := (abs_nonneg _).trans (hMϱ' 0)
      positivity
    · push Not at hge_d
      have hz1_pos : 0 < |z.1| := by linarith
      have hr_ge : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr_gt1 : 1 < rad z := by linarith
      rw [min_eq_left hr_gt1.le, one_pow, mul_one, abs_mul, abs_of_pos (inv_pos.2 hd_pos)]
      have hinv_d : d⁻¹ ≤ |z.1|⁻¹ := inv_anti₀ hz1_pos hge_d.le
      have hpow_r : (rad z)⁻¹ ^ (n + 1) ≤ |z.1|⁻¹ := by
        have hr1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
        calc (rad z)⁻¹ ^ (n + 1) = (rad z)⁻¹ ^ n * (rad z)⁻¹ := by rw [pow_succ]
          _ ≤ 1 * (rad z)⁻¹ := by gcongr; exact pow_le_one₀ (by positivity) hr1
          _ = (rad z)⁻¹ := one_mul _
          _ ≤ |z.1|⁻¹ := inv_anti₀ hz1_pos hr_ge
      calc d⁻¹ * |deriv ϱ.toFun (z.1 / d)| * (rad z)⁻¹ ^ (n + 1)
          ≤ |z.1|⁻¹ * Mϱ' * |z.1|⁻¹ := by
            have h1 := hMϱ' (z.1 / d)
            have h2 : 0 ≤ |deriv ϱ.toFun (z.1 / d)| := abs_nonneg _
            have h3 : 0 ≤ (rad z)⁻¹ ^ (n + 1) := by positivity
            have hM_nn : 0 ≤ Mϱ' := (abs_nonneg _).trans (hMϱ' 0)
            gcongr
        _ = Mϱ' * (|z.1| ^ 2)⁻¹ := by rw [sq, mul_inv]; ring

/-- Uniform-in-`d` `C^{m+1}` smoothness and `O(δ)` bound for the cut-off Legendre velocity series
`V1 d Z` and `V2 d Z` (`d ≥ 4 * (hi + 1)`). -/
theorem velCut_contDiff_and_bound (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ d : ℝ, 4 * (hi + 1) ≤ d →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
          ContDiff ℝ (m + 2 : ℕ) Z →
          (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) →
          (ContDiff ℝ (m + 1 : ℕ) (fun a => ∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun a => ∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d)) p Z n a) a‖ ≤ C * δ) ∧
          (ContDiff ℝ (m + 1 : ℕ) (fun a => ∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d))
              (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun a => ∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d))
              (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) p Z n a) a‖ ≤ C * δ) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C0, ε0, hC0_pos, hε0_pos, hε0_le, hseries⟩ := velSeries_contDiff_and_bound hlo hlt hp_cd hp_zero m
  obtain ⟨_, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let R : ℝ := max 1 (2 * hi)
  have henv_all := integrable_strip_env (le_max_left 1 (2 * hi))
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_bdS : ∫ z in S, env z ≤ 8 * R + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  let K_unif : ℝ := (Mϱ' + 3) * (8 * R + 16)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_pos : 0 < K_unif := by dsimp only [K_unif]; positivity
  refine ⟨C0 * K_unif, ε0, mul_pos hC0_pos hK_pos, hε0_pos, hε0_le, ?_⟩
  intro d hd Z δ hδ0 hδ hZ_cd hZ_bd
  have hd_pos : 0 < d := by linarith
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d)
  let w' : ℝ → ℝ := fun u => d⁻¹ * deriv ϱ.toFun (u / d)
  have hw_m : Measurable w := (ϱ.smooth.continuous.comp (continuous_id.div_const d)).measurable
  have hw'_m : Measurable w' :=
    (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d))).measurable
  have hInt1 : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) S volume := by
    intro n
    have hmeas : Measurable (fun z : ℝ × ℝ => |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) :=
      (((hw_m.comp measurable_fst).abs).mul (measurable_rad.inv.pow_const _)).mul
        ((measurable_const.min measurable_rad).pow_const _)
    refine henv_intS.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ (0, 0))] with z hne
    have hr := rad_nonneg z
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hw1 : |w z.1| ≤ 1 := by have h := ϱ.range (z.1 / d); rw [abs_of_nonneg h.1]; exact h.2
    calc |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        ≤ 1 * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) := by gcongr
      _ = (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) := by ring
      _ ≤ env z := rad_pow_min_le_env hne
  have hI1 : ∀ n : ℕ, ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 8 * R + 16 := by
    intro n
    calc ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        ≤ ∫ z in S, env z := by
          refine integral_mono_ae (hInt1 n) henv_intS ?_
          filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ (0, 0))] with z hne
          have hr := rad_nonneg z
          have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
          have hw1 : |w z.1| ≤ 1 := by have h := ϱ.range (z.1 / d); rw [abs_of_nonneg h.1]; exact h.2
          calc |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
              ≤ 1 * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) := by gcongr
            _ = (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) := by ring
            _ ≤ env z := rad_pow_min_le_env hne
      _ ≤ 8 * R + 16 := henv_bdS
  have hdom2 : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
    intro n z hne
    have hr := rad_nonneg z
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
    have hw1 : |w z.1| ≤ 1 := by have h := ϱ.range (z.1 / d); rw [abs_of_nonneg h.1]; exact h.2
    have hterm1 : |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
      refine (deriv_bump_rad_le ϱ hMϱ' hhi_pos hd n z).trans ?_
      split_ifs with hlt_half
      · exact mul_nonneg hMϱ'_nn (henv_nn z)
      · push Not at hlt_half
        have hz1_gt1 : 1 < |z.1| := by linarith
        have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
        have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
          dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
        rw [henv_eq]
    have hterm2 : |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
        3 * ((n : ℝ) + 1) * env z := by
      have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
      calc |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
          = (|w z.1| * (3 * (n : ℝ) + 1)) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
        _ ≤ (1 * (3 * ((n : ℝ) + 1))) * env z :=
            mul_le_mul (by gcongr) (rad_pow_min_le_env hne) (by positivity) (by positivity)
        _ = 3 * ((n : ℝ) + 1) * env z := by ring
    rw [add_mul]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
    nlinarith
  have hInt2 : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ =>
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1)) S volume := by
    intro n
    have hmeas : Measurable (fun z : ℝ × ℝ =>
        (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
          (min 1 (rad z)) ^ (n + 1)) :=
      ((((hw'_m.comp measurable_fst).abs.mul (measurable_rad.inv.pow_const _)).add
        (((hw_m.comp measurable_fst).abs.mul measurable_const).mul (measurable_rad.inv.pow_const _))).mul
        ((measurable_const.min measurable_rad).pow_const _))
    refine (henv_intS.const_mul (((n : ℝ) + 1) * (Mϱ' + 3))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ (0, 0))] with z hne
    have hr := rad_nonneg z
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hdom2 n z hne).trans_eq (by ring)
  have hI2 : ∀ n : ℕ, ∫ z in S,
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * K_unif := by
    intro n
    calc ∫ z in S, (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
            (min 1 (rad z)) ^ (n + 1)
        ≤ ∫ z in S, (((n : ℝ) + 1) * (Mϱ' + 3)) * env z := by
          refine integral_mono_ae (hInt2 n) (henv_intS.const_mul _) ?_
          filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simp : ∀ᵐ z : ℝ × ℝ ∂volume, z ≠ (0, 0))] with z hne
          exact (hdom2 n z hne).trans_eq (by ring)
      _ = (((n : ℝ) + 1) * (Mϱ' + 3)) * ∫ z in S, env z := integral_const_mul _ _
      _ ≤ (((n : ℝ) + 1) * (Mϱ' + 3)) * (8 * R + 16) := by gcongr
      _ = ((n : ℝ) + 1) * K_unif := by dsimp only [K_unif]; ring
  obtain ⟨⟨h1_cd, h1_bd⟩, ⟨h2_cd, h2_bd⟩⟩ :=
    hseries w w' (8 * R + 16) K_unif (by positivity) hK_pos.le hw_m hw'_m hI1 hI2 hInt1 hInt2 Z δ hδ0 hδ hZ_cd hZ_bd
  have hK1_le : 8 * R + 16 ≤ K_unif := by dsimp only [K_unif]; nlinarith
  refine ⟨⟨h1_cd, fun i hi a => (h1_bd i hi a).trans ?_⟩, ⟨h2_cd, h2_bd⟩⟩
  gcongr

/-- Pointwise `velTerm1` & `velTerm2` difference linearity: for `d₁, d₂ ≥ 4 * (hi + 1)`,
the difference of the `d₁` and `d₂` velocity series equals the velocity series with cutoff
`w(u) = ϱ(u/d₁) - ϱ(u/d₂)`. -/
private lemma velCut_series_sub_eq (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    {d₁ d₂ : ℝ} (hd₁ : 4 * (hi + 1) ≤ d₁) (hd₂ : 4 * (hi + 1) ≤ d₂)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hZ_cd : ContDiff ℝ (2 : ℕ) Z)
    (hZ_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) (a : ℝ × ℝ) :
    ((∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₁)) p Z n a) -
      (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₂)) p Z n a) =
      ∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)) p Z n a) ∧
    ((∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₁)) (fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁)) p Z n a) -
      (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₂)) (fun u => d₂⁻¹ * deriv ϱ.toFun (u / d₂)) p Z n a) =
      ∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂))
        (fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁) - d₂⁻¹ * deriv ϱ.toFun (u / d₂)) p Z n a) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨_, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let R : ℝ := max 1 (2 * hi)
  have henv_all := integrable_strip_env (le_max_left 1 (2 * hi))
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ Icc (-R) R :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [le_max_right 1 (2 * hi)]) (le_max_right _ _))
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  have henv_intS : IntegrableOn env S volume := henv_all.1.mono_set hS_sub
  have henv_nn : ∀ z, 0 ≤ env z := fun z => by
    dsimp only [env]; split_ifs
    · exact inv_nonneg.2 (rad_nonneg z)
    · exact zero_le_one
    · positivity
  have henv_bdS : ∫ z in S, env z ≤ 8 * R + 16 :=
    (setIntegral_mono_set henv_all.1 (Eventually.of_forall henv_nn) (Eventually.of_forall hS_sub)).trans henv_all.2
  have hMp_ex : ∃ Mp : ℝ, 0 < Mp ∧ ∀ y : ℝ, |p y| ≤ Mp := by
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -hi ≤ hi))
      hp_cd.continuous.abs.continuousOn
    refine ⟨max 1 |p y₀|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y => ?_⟩
    by_cases hy : |y| ∈ Ioo lo hi
    · exact (hy₀ (abs_le.1 hy.2.le)).trans (le_max_right _ _)
    · rw [hp_zero y hy, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  obtain ⟨Mp, hMp_pos, hp_le⟩ := hMp_ex
  have hZ_diff : ∀ z : ℝ × ℝ, |Z a - Z (a - z)| ≤ (1 / 2 : ℝ) * min 1 (rad z) := fun z => by
    have h := norm_iteratedFDeriv_diff_le (m := 0) hδ0 hZ_cd hZ_bd z (j := 0) (Nat.zero_le _) a
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one (rad_nonneg z)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hmin_nn)
  have hae0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict S), z ≠ (0, 0) :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  constructor
  · -- Horizontal series difference
    have hpt1 : ∀ (d' : ℝ) (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
        ‖ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ ≤
        (Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z := by
      intro d' n z hne
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      have hϱ1 : |ϱ.toFun (z.1 / d')| ≤ 1 := by have h := ϱ.range (z.1 / d'); rw [abs_of_nonneg h.1]; exact h.2
      have hK := abs_K1_le (n + 1) hne
      have hr := rad_nonneg z
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
      calc |ϱ.toFun (z.1 / d')| * |K1 (n + 1) z| * |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
          ≤ 1 * (rad z)⁻¹ ^ (n + 2) * Mp * ((1 / 2 : ℝ) * min 1 (rad z)) ^ (n + 1) := by
            have h1 := hZ_diff z; have h2 := hp_le (a.2 - z.2); gcongr
        _ = (Mp * (1 / 2 : ℝ) ^ (n + 1)) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by
            rw [mul_pow]; ring
        _ ≤ (Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z :=
            mul_le_mul_of_nonneg_left (rad_pow_min_le_env hne) (by positivity)
    have hint1 : ∀ (d' : ℝ) (n : ℕ),
        IntegrableOn (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume := by
      intro d' n
      have hmeas : Measurable (fun z : ℝ × ℝ => ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) :=
        ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d')).measurable.mul (measurable_K1 (n + 1))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable)
      exact (henv_intS.const_mul _).mono' hmeas.aestronglyMeasurable (hae0.mono fun z hne => hpt1 d' n z hne)
    have hsum1 : ∀ d' : ℝ, Summable (fun n : ℕ => velTerm1 hi (fun u => ϱ.toFun (u / d')) p Z n a) := by
      intro d'
      refine Summable.of_norm_bounded (g := fun n : ℕ => (2 * π)⁻¹ * Mp * (8 * R + 16) * (1 / 2 : ℝ) ^ (n + 1))
        ((summable_geometric_two.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _) (fun n => ?_)
      dsimp only [velTerm1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
      have hle : |∫ z in S, ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)| ≤
          ∫ z in S, ‖ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun z : ℝ × ℝ => ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1))
          (μ := volume.restrict S)
      have hint_bd : ∫ z in S, ‖ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ ≤
          Mp * (1 / 2 : ℝ) ^ (n + 1) * (8 * R + 16) := by
        calc ∫ z in S, ‖ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖
            ≤ ∫ z in S, (Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z :=
              integral_mono_ae (hint1 d' n).norm (henv_intS.const_mul _) (hae0.mono fun z hne => hpt1 d' n z hne)
          _ = (Mp * (1 / 2 : ℝ) ^ (n + 1)) * ∫ z in S, env z := integral_const_mul _ _
          _ ≤ (Mp * (1 / 2 : ℝ) ^ (n + 1)) * (8 * R + 16) := by gcongr
      calc (2 * π)⁻¹ * |∫ z in S, ϱ.toFun (z.1 / d') * K1 (n + 1) z * p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)|
          ≤ (2 * π)⁻¹ * (Mp * (1 / 2 : ℝ) ^ (n + 1) * (8 * R + 16)) :=
            mul_le_mul_of_nonneg_left (hle.trans hint_bd) (by positivity)
        _ = (2 * π)⁻¹ * Mp * (8 * R + 16) * (1 / 2 : ℝ) ^ (n + 1) := by ring
    rw [← (hsum1 d₁).tsum_sub (hsum1 d₂)]
    congr 1; ext n; dsimp only [velTerm1]
    rw [← mul_sub, ← integral_sub (hint1 d₁ n) (hint1 d₂ n)]
    congr 2; ext z; ring
  · -- Vertical series difference
    have hpt2 : ∀ (d' : ℝ), 4 * (hi + 1) ≤ d' → ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ (0, 0) →
        ‖(d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
          p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ ≤
        (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z := by
      intro d' hd' n z hne
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hϱ1 : |ϱ.toFun (z.1 / d')| ≤ 1 := by have h := ϱ.range (z.1 / d'); rw [abs_of_nonneg h.1]; exact h.2
      have hK1 := abs_K1_le n hne
      have hK2 := abs_K2_le n hne
      have hr := rad_nonneg z
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
      have hfac : |d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z| ≤
          |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
            (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
        calc |d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z|
            ≤ |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * |K1 n z| + |ϱ.toFun (z.1 / d')| * |K2 n z| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_mul])
          _ ≤ |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
                1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) := by gcongr
          _ = _ := by rw [one_mul]
      have hcomb : (|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
          (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1) ≤
          ((n : ℝ) + 1) * (Mϱ' + 3) * env z := by
        rw [add_mul]
        have h1 : |d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ Mϱ' * env z := by
          refine (deriv_bump_rad_le ϱ hMϱ' hhi_pos hd' n z).trans ?_
          split_ifs with hlt_half
          · exact mul_nonneg hMϱ'_nn (henv_nn z)
          · push Not at hlt_half
            have hz1_gt1 : 1 < |z.1| := by linarith
            have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 (by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2]))
            have henv_eq : env z = (|z.1| ^ 2)⁻¹ := by
              dsimp only [env]; simp [not_le.2 hr_gt1, not_le.2 hz1_gt1]
            rw [henv_eq]
        have h2 : (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
            3 * ((n : ℝ) + 1) * env z := by
          have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
          calc (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
              = (3 * (n : ℝ) + 1) * ((rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
            _ ≤ (3 * ((n : ℝ) + 1)) * env z :=
                mul_le_mul h3 (rad_pow_min_le_env hne) (by positivity) (by positivity)
            _ = 3 * ((n : ℝ) + 1) * env z := by ring
        have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hM_nn : 0 ≤ Mϱ' * env z := mul_nonneg hMϱ'_nn (henv_nn z)
        nlinarith
      calc |d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z| *
            |p (a.2 - z.2)| * |Z a - Z (a - z)| ^ (n + 1)
          ≤ (|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
              (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * Mp * ((1 / 2 : ℝ) * min 1 (rad z)) ^ (n + 1) := by
            have h1 := hZ_diff z; have h2 := hp_le (a.2 - z.2); gcongr
        _ = (Mp * (1 / 2 : ℝ) ^ (n + 1)) *
              ((|d'⁻¹ * deriv ϱ.toFun (z.1 / d')| * (rad z)⁻¹ ^ (n + 1) +
                (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) * (min 1 (rad z)) ^ (n + 1)) := by
            rw [mul_pow]; ring
        _ ≤ (Mp * (1 / 2 : ℝ) ^ (n + 1)) * (((n : ℝ) + 1) * (Mϱ' + 3) * env z) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z := by ring
    have hint2 : ∀ (d' : ℝ), 4 * (hi + 1) ≤ d' → ∀ (n : ℕ),
        IntegrableOn (fun z : ℝ × ℝ =>
          (d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) S volume := by
      intro d' hd' n
      have hmeas : Measurable (fun z : ℝ × ℝ =>
          (d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) :=
        (((((continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_fst.div_const d'))).measurable.mul
            (measurable_K1 n)).add
          ((ϱ.smooth.continuous.comp (continuous_fst.div_const d')).measurable.mul (measurable_K2 n))).mul
          (hp_cd.continuous.comp (continuous_const.sub continuous_snd)).measurable).mul
          ((continuous_const.sub (hZ_cd.continuous.comp (continuous_const.sub continuous_id))).pow (n + 1)).measurable)
      exact (henv_intS.const_mul _).mono' hmeas.aestronglyMeasurable (hae0.mono fun z hne => hpt2 d' hd' n z hne)
    have hsum2 : ∀ (d' : ℝ), 4 * (hi + 1) ≤ d' →
        Summable (fun n : ℕ => velTerm2 hi (fun u => ϱ.toFun (u / d')) (fun u => d'⁻¹ * deriv ϱ.toFun (u / d')) p Z n a) := by
      intro d' hd'
      refine Summable.of_norm_bounded
        (g := fun n : ℕ => (2 * π)⁻¹ * (Mϱ' + 3) * Mp * (8 * R + 16) * (1 / 2 : ℝ) ^ (n + 1))
        ((summable_geometric_two.comp_injective (fun _ _ h => Nat.succ.inj h)).mul_left _) (fun n => ?_)
      dsimp only [velTerm2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℝ)⁻¹))]
      have hle : |∫ z in S, (d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)| ≤
          ∫ z in S, ‖(d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun z : ℝ × ℝ => (d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)) (μ := volume.restrict S)
      have hint_bd : ∫ z in S, ‖(d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
            p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖ ≤
          (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * (8 * R + 16) := by
        calc ∫ z in S, ‖(d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
              p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)‖
            ≤ ∫ z in S, (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * env z :=
              integral_mono_ae (hint2 d' hd' n).norm (henv_intS.const_mul _) (hae0.mono fun z hne => hpt2 d' hd' n z hne)
          _ = (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * ∫ z in S, env z := integral_const_mul _ _
          _ ≤ (((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * (8 * R + 16) := by gcongr
      have hcancel : ((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
      calc (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) *
            |∫ z in S, (d'⁻¹ * deriv ϱ.toFun (z.1 / d') * K1 n z + ϱ.toFun (z.1 / d') * K2 n z) *
              p (a.2 - z.2) * (Z a - Z (a - z)) ^ (n + 1)|
          ≤ (2 * π)⁻¹ * ((n + 1 : ℝ)⁻¹) *
              ((((n : ℝ) + 1) * (Mϱ' + 3) * Mp * (1 / 2 : ℝ) ^ (n + 1)) * (8 * R + 16)) :=
            mul_le_mul_of_nonneg_left (hle.trans hint_bd) (by positivity)
        _ = (2 * π)⁻¹ * (((n + 1 : ℝ)⁻¹) * ((n : ℝ) + 1)) * (Mϱ' + 3) * Mp * (8 * R + 16) * (1 / 2 : ℝ) ^ (n + 1) := by ring
        _ = (2 * π)⁻¹ * (Mϱ' + 3) * Mp * (8 * R + 16) * (1 / 2 : ℝ) ^ (n + 1) := by rw [hcancel, mul_one]
    rw [← (hsum2 d₁ hd₁).tsum_sub (hsum2 d₂ hd₂)]
    congr 1; ext n; dsimp only [velTerm2]
    rw [← mul_sub, ← integral_sub (hint2 d₁ hd₁ n) (hint2 d₂ hd₂ n)]
    congr 2; ext z; ring

/-- `O(δ / d₁)` `C^{m+1}` tail difference bound for the cut-off Legendre velocity series
between `d₁` and `d₂` (`4 * (hi + 1) ≤ d₁ ≤ d₂`). -/
theorem velCut_tail_bound (ϱ : GevreyBump) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {p : ℝ → ℝ} (hp_cd : ContDiff ℝ ∞ p) (hp_zero : ∀ y, |y| ∉ Ioo lo hi → p y = 0)
    (m : ℕ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ d₁ d₂ : ℝ, 4 * (hi + 1) ≤ d₁ → d₁ ≤ d₂ →
        ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
          ContDiff ℝ (m + 2 : ℕ) Z →
          (∀ i ≤ m + 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ) →
          (ContDiff ℝ (m + 1 : ℕ) (fun a =>
              (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₁)) p Z n a) -
              (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₂)) p Z n a)) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun a =>
              (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₁)) p Z n a) -
              (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₂)) p Z n a)) a‖ ≤ C * δ / d₁) ∧
          (ContDiff ℝ (m + 1 : ℕ) (fun a =>
              (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₁)) (fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁)) p Z n a) -
              (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₂)) (fun u => d₂⁻¹ * deriv ϱ.toFun (u / d₂)) p Z n a)) ∧
           ∀ i ≤ m + 1, ∀ a : ℝ × ℝ,
             ‖iteratedFDeriv ℝ i (fun a =>
              (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₁)) (fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁)) p Z n a) -
              (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₂)) (fun u => d₂⁻¹ * deriv ϱ.toFun (u / d₂)) p Z n a)) a‖ ≤
              C * δ / d₁) := by
  have hhi_pos : 0 < hi := hlo.trans hlt
  obtain ⟨C0, ε0, hC0_pos, hε0_pos, hε0_le, hseries⟩ := velSeries_contDiff_and_bound hlo hlt hp_cd hp_zero m
  obtain ⟨hϱ'_lt, _, Mϱ', hMϱ'_nn, hMϱ'⟩ := gevreyBump_deriv_props ϱ
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-(2 * hi)) (2 * hi)
  let K_tail : ℝ := (2 * Mϱ' + 6) * (24 * hi)
  have hKt_pos : 0 < K_tail := by dsimp only [K_tail]; positivity
  refine ⟨C0 * K_tail, ε0, mul_pos hC0_pos hKt_pos, hε0_pos, hε0_le, ?_⟩
  intro d₁ d₂ hd₁ hd12 Z δ hδ0 hδ hZ_cd hZ_bd
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂ : 4 * (hi + 1) ≤ d₂ := hd₁.trans hd12
  have hd₂_pos : 0 < d₂ := by linarith
  let w : ℝ → ℝ := fun u => ϱ.toFun (u / d₁) - ϱ.toFun (u / d₂)
  let w' : ℝ → ℝ := fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁) - d₂⁻¹ * deriv ϱ.toFun (u / d₂)
  have hw_m : Measurable w :=
    ((ϱ.smooth.continuous.comp (continuous_id.div_const d₁)).sub
      (ϱ.smooth.continuous.comp (continuous_id.div_const d₂))).measurable
  have hw'_m : Measurable w' :=
    ((continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d₁))).sub
      (continuous_const.mul ((ϱ.smooth.continuous_deriv (by simp)).comp (continuous_id.div_const d₂)))).measurable
  let tail : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d₁ / 3 then 0 else (|z.1| ^ 2)⁻¹
  have htail_all := integrable_strip_tail (R := 2 * hi) (a := d₁ / 3) (by positivity) (by positivity)
  have htail_eq : ∫ z in S, tail z = 24 * hi / d₁ := by rw [htail_all.2]; field_simp; ring
  have htail_nn : ∀ z, 0 ≤ tail z := fun z => by dsimp only [tail]; split_ifs <;> positivity
  have hw_zero_half : ∀ u : ℝ, |u| < d₁ / 2 → w u = 0 ∧ w' u = 0 := fun u hu => by
    have h1 : |u / d₁| < 1 / 2 := by rw [abs_div, abs_of_pos hd₁_pos, div_lt_iff₀ hd₁_pos]; linarith
    have h2 : |u / d₂| < 1 / 2 := by rw [abs_div, abs_of_pos hd₂_pos, div_lt_iff₀ hd₂_pos]; linarith
    refine ⟨by dsimp only [w]; rw [ϱ.one _ h1.le, ϱ.one _ h2.le, sub_self],
            by dsimp only [w']; rw [hϱ'_lt _ h1, hϱ'_lt _ h2]; ring⟩
  have hw_abs_le : ∀ u : ℝ, |w u| ≤ 2 := fun u => by
    dsimp only [w]
    have h1 := ϱ.range (u / d₁); have h2 := ϱ.range (u / d₂)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]; linarith)
  have hdom1_tail : ∀ (n : ℕ) (z : ℝ × ℝ),
      |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 2 * tail z := by
    intro n z
    by_cases hlt_half : |z.1| < d₁ / 2
    · rw [(hw_zero_half z.1 hlt_half).1, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (by norm_num) (htail_nn z)
    · push Not at hlt_half
      have hz1_gt : d₁ / 3 < |z.1| := by linarith
      have hz1_gt1 : 1 < |z.1| := by linarith
      have hr_ge : |z.1| ≤ rad z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
      have hr_gt1 : 1 < rad z := lt_of_lt_of_le hz1_gt1 hr_ge
      have htail_val : tail z = (|z.1| ^ 2)⁻¹ := by dsimp only [tail]; simp [not_le.2 hz1_gt]
      rw [htail_val, min_eq_left hr_gt1.le, one_pow, mul_one]
      have hpow2 : (rad z)⁻¹ ^ (n + 2) ≤ (|z.1| ^ 2)⁻¹ := by
        have hinv1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_gt1.le
        calc (rad z)⁻¹ ^ (n + 2) = (rad z)⁻¹ ^ n * (rad z)⁻¹ ^ 2 := by rw [← pow_add]
          _ ≤ 1 * (rad z)⁻¹ ^ 2 := by gcongr; exact pow_le_one₀ (by positivity) hinv1
          _ = (rad z)⁻¹ ^ 2 := one_mul _
          _ ≤ (|z.1|⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hr_ge) 2
          _ = (|z.1| ^ 2)⁻¹ := by rw [inv_pow]
      exact mul_le_mul (hw_abs_le z.1) hpow2 (pow_nonneg (inv_nonneg.2 (rad_nonneg z)) _) (by norm_num)
  have hdom2_tail : ∀ (n : ℕ) (z : ℝ × ℝ),
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * (2 * Mϱ' + 6) * tail z := by
    intro n z
    by_cases hlt_half : |z.1| < d₁ / 2
    · have hz0 := hw_zero_half z.1 hlt_half
      rw [hz0.1, hz0.2, abs_zero]; simp only [zero_mul, add_zero]
      exact mul_nonneg (by positivity) (htail_nn z)
    · push Not at hlt_half
      have hz1_gt : d₁ / 3 < |z.1| := by linarith
      have htail_val : tail z = (|z.1| ^ 2)⁻¹ := by dsimp only [tail]; simp [not_le.2 hz1_gt]
      have hr := rad_nonneg z
      have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
      have hw'_bd : |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤ 2 * Mϱ' * tail z := by
        have htri : |w' z.1| ≤ |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)| + |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)| :=
          abs_sub _ _
        have h1 : |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
            Mϱ' * tail z := by
          refine (deriv_bump_rad_le ϱ hMϱ' hhi_pos hd₁ n z).trans ?_
          rw [htail_val]; split_ifs
          · positivity
          · exact le_rfl
        have h2 : |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) ≤
            Mϱ' * tail z := by
          refine (deriv_bump_rad_le ϱ hMϱ' hhi_pos hd₂ n z).trans ?_
          rw [htail_val]; split_ifs
          · positivity
          · exact le_rfl
        have hfac_nn : 0 ≤ (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by positivity
        calc |w' z.1| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)
            = |w' z.1| * ((rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (|d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)| + |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)|) *
                ((rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_right htri hfac_nn
          _ = |d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) +
                |d₂⁻¹ * deriv ϱ.toFun (z.1 / d₂)| * (rad z)⁻¹ ^ (n + 1) * (min 1 (rad z)) ^ (n + 1) := by ring
          _ ≤ Mϱ' * tail z + Mϱ' * tail z := add_le_add h1 h2
          _ = 2 * Mϱ' * tail z := by ring
      have hw_bd : |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤
          6 * ((n : ℝ) + 1) * tail z := by
        have h3 : 3 * (n : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by linarith
        calc |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
            = (3 * (n : ℝ) + 1) * (|w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) := by ring
          _ ≤ (3 * ((n : ℝ) + 1)) * (2 * tail z) :=
              mul_le_mul h3 (hdom1_tail n z) (by positivity) (by positivity)
          _ = 6 * ((n : ℝ) + 1) * tail z := by ring
      rw [add_mul]
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hM_nn : 0 ≤ 2 * Mϱ' * tail z := mul_nonneg (by positivity) (htail_nn z)
      nlinarith
  have hInt1 : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ => |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) S volume := by
    intro n
    have hmeas : Measurable (fun z : ℝ × ℝ => |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)) :=
      (((hw_m.comp measurable_fst).abs).mul (measurable_rad.inv.pow_const _)).mul
        ((measurable_const.min measurable_rad).pow_const _)
    refine (htail_all.1.const_mul 2).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hr := rad_nonneg z
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hdom1_tail n z
  have hI1 : ∀ n : ℕ, ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1) ≤ 48 * hi / d₁ := by
    intro n
    calc ∫ z in S, |w z.1| * (rad z)⁻¹ ^ (n + 2) * (min 1 (rad z)) ^ (n + 1)
        ≤ ∫ z in S, 2 * tail z := integral_mono (hInt1 n) (htail_all.1.const_mul 2) (hdom1_tail n)
      _ = 2 * ∫ z in S, tail z := integral_const_mul _ _
      _ = 48 * hi / d₁ := by rw [htail_eq]; ring
  have hInt2 : ∀ n : ℕ, IntegrableOn (fun z : ℝ × ℝ =>
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1)) S volume := by
    intro n
    have hmeas : Measurable (fun z : ℝ × ℝ =>
        (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
          (min 1 (rad z)) ^ (n + 1)) :=
      ((((hw'_m.comp measurable_fst).abs.mul (measurable_rad.inv.pow_const _)).add
        (((hw_m.comp measurable_fst).abs.mul measurable_const).mul (measurable_rad.inv.pow_const _))).mul
        ((measurable_const.min measurable_rad).pow_const _))
    refine (htail_all.1.const_mul (((n : ℝ) + 1) * (2 * Mϱ' + 6))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hr := rad_nonneg z
    have hmin_nn : 0 ≤ min 1 (rad z) := le_min zero_le_one hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hdom2_tail n z).trans_eq (by ring)
  have hI2 : ∀ n : ℕ, ∫ z in S,
      (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
        (min 1 (rad z)) ^ (n + 1) ≤ ((n : ℝ) + 1) * (K_tail / d₁) := by
    intro n
    calc ∫ z in S, (|w' z.1| * (rad z)⁻¹ ^ (n + 1) + |w z.1| * (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) *
            (min 1 (rad z)) ^ (n + 1)
        ≤ ∫ z in S, (((n : ℝ) + 1) * (2 * Mϱ' + 6)) * tail z :=
          integral_mono (hInt2 n) (htail_all.1.const_mul _) (fun z => (hdom2_tail n z).trans_eq (by ring))
      _ = (((n : ℝ) + 1) * (2 * Mϱ' + 6)) * ∫ z in S, tail z := integral_const_mul _ _
      _ = ((n : ℝ) + 1) * (K_tail / d₁) := by rw [htail_eq]; dsimp only [K_tail]; ring
  obtain ⟨⟨h1_cd, h1_bd⟩, ⟨h2_cd, h2_bd⟩⟩ :=
    hseries w w' (48 * hi / d₁) (K_tail / d₁) (by positivity) (by positivity)
      hw_m hw'_m hI1 hI2 hInt1 hInt2 Z δ hδ0 hδ hZ_cd hZ_bd
  have hZ_cd2 : ContDiff ℝ (2 : ℕ) Z := hZ_cd.of_le (by exact_mod_cast Nat.le_add_left 2 m)
  have hZ_bd2 : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Z q‖ ≤ δ :=
    fun i hi q => hZ_bd i (hi.trans (Nat.le_add_left 2 m)) q
  have hdiff_v1 : (fun a => (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₁)) p Z n a) -
      (∑' n : ℕ, velTerm1 hi (fun u => ϱ.toFun (u / d₂)) p Z n a)) =
      fun a => ∑' n : ℕ, velTerm1 hi w p Z n a :=
    funext fun a => (velCut_series_sub_eq ϱ hlo hlt hp_cd hp_zero hd₁ hd₂ hδ0 (hδ.trans hε0_le) hZ_cd2 hZ_bd2 a).1
  have hdiff_v2 : (fun a => (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₁)) (fun u => d₁⁻¹ * deriv ϱ.toFun (u / d₁)) p Z n a) -
      (∑' n : ℕ, velTerm2 hi (fun u => ϱ.toFun (u / d₂)) (fun u => d₂⁻¹ * deriv ϱ.toFun (u / d₂)) p Z n a)) =
      fun a => ∑' n : ℕ, velTerm2 hi w w' p Z n a :=
    funext fun a => (velCut_series_sub_eq ϱ hlo hlt hp_cd hp_zero hd₁ hd₂ hδ0 (hδ.trans hε0_le) hZ_cd2 hZ_bd2 a).2
  rw [hdiff_v1, hdiff_v2]
  have h48_le : 48 * hi ≤ K_tail := by dsimp only [K_tail]; nlinarith
  have hle1 : C0 * (48 * hi / d₁) * δ ≤ (C0 * K_tail) * δ / d₁ := by
    calc C0 * (48 * hi / d₁) * δ = (C0 * (48 * hi)) * δ / d₁ := by ring
      _ ≤ (C0 * K_tail) * δ / d₁ := by gcongr
  have hle2 : C0 * (K_tail / d₁) * δ = (C0 * K_tail) * δ / d₁ := by ring
  exact ⟨⟨h1_cd, fun i hi a => (h1_bd i hi a).trans hle1⟩,
    ⟨h2_cd, fun i hi a => (h2_bd i hi a).trans_eq hle2⟩⟩

/-- Dyadic-telescope `C^k` Cauchy limit theorem: if `f d` is `C^k` for all `d ≥ d₀ > 0` with
uniform `C^k` difference `‖f d₁ - f d₂‖_{C^k} ≤ M / d₁` (`d₀ ≤ d₁ ≤ d₂`), then the pointwise limit
`F a := limUnder atTop (fun d => f d a)` exists, is `C^k`, satisfies `‖f d - F‖_{C^k} ≤ 2 * M / d`,
and inherits any uniform-in-`d` `C^k` bound `‖f d‖_{C^k} ≤ B`! -/
theorem contDiff_limUnder_of_cauchy_inv {k : ℕ} {d₀ M B : ℝ} (hd₀ : 0 < d₀) (hM : 0 ≤ M)
    (f : ℝ → ℝ × ℝ → ℝ)
    (hcd : ∀ d ≥ d₀, ContDiff ℝ (k : ℕ) (f d))
    (hbd : ∀ d ≥ d₀, ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (f d) a‖ ≤ B)
    (hcauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ →
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => f d₁ x - f d₂ x) a‖ ≤ M / d₁) :
    let F : ℝ × ℝ → ℝ := fun a => limUnder atTop (fun d => f d a)
    (∀ a : ℝ × ℝ, Tendsto (fun d => f d a) atTop (𝓝 (F a))) ∧
    ContDiff ℝ (k : ℕ) F ∧
    (∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i F a‖ ≤ B) ∧
    (∀ d ≥ d₀, ContDiff ℝ (k : ℕ) (fun x => f d x - F x) ∧
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => f d x - F x) a‖ ≤ 2 * M / d) := by
  intro F
  -- Step 1: Pointwise Cauchy convergence `Tendsto (fun d => f d a) atTop (𝓝 (F a))`
  have htend : ∀ a : ℝ × ℝ, Tendsto (fun d => f d a) atTop (𝓝 (F a)) := by
    intro a
    have hC : Cauchy (Filter.map (fun d => f d a) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨atTop_neBot.map _, fun ε hε => ?_⟩
      let D : ℝ := max d₀ (M / ε + 1)
      refine ⟨(fun d => f d a) '' Ici D, Filter.image_mem_map (Filter.mem_atTop D), ?_⟩
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      have hd₁_ge : d₀ ≤ d₁ := (le_max_left _ _).trans hd₁
      have hd₂_ge : d₀ ≤ d₂ := (le_max_left _ _).trans hd₂
      have hdist_le : ∀ u v : ℝ, D ≤ u → u ≤ v → dist (f u a) (f v a) < ε := by
        intro u v hu huv
        have hu0 : d₀ ≤ u := (le_max_left _ _).trans hu
        have hu_pos : 0 < u := lt_of_lt_of_le hd₀ hu0
        have h0 := hcauchy u v hu0 huv 0 (Nat.zero_le k) a
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        rw [Real.dist_eq]
        have hMu : M / u < ε := by
          rw [div_lt_iff₀ hu_pos]
          have : M / ε + 1 ≤ u := (le_max_right _ _).trans hu
          have : M < ε * u := by
            have := (div_lt_iff₀ hε).1 (by linarith : M / ε < u)
            linarith
          linarith
        exact h0.trans_lt hMu
      rcases le_total d₁ d₂ with h12 | h21
      · exact hdist_le d₁ d₂ hd₁ h12
      · rw [dist_comm]; exact hdist_le d₂ d₁ hd₂ h21
    obtain ⟨L, hL⟩ := CompleteSpace.complete hC
    have hEq : F a = L := Filter.Tendsto.limUnder_eq hL
    rwa [hEq]
  -- Step 2: For any `d ≥ d₀`, telescope `f d x - F x = ∑' n, (f (d * 2^n) x - f (d * 2^(n+1)) x)`!
  have hdiff : ∀ d ≥ d₀, ContDiff ℝ (k : ℕ) (fun x => f d x - F x) ∧
      ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun x => f d x - F x) a‖ ≤ 2 * M / d := by
    intro d hd
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd
    let g : ℕ → ℝ × ℝ → ℝ := fun n x => f (d * (2 : ℝ) ^ n) x - f (d * (2 : ℝ) ^ (n + 1)) x
    have hg_cd : ∀ n : ℕ, ContDiff ℝ (k : ℕ) (g n) := fun n => by
      have h1 : d₀ ≤ d * (2 : ℝ) ^ n := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : d₀ ≤ d * (2 : ℝ) ^ (n + 1) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      exact (hcd _ h1).sub (hcd _ h2)
    have hg_bd : ∀ n : ℕ, ∀ i ≤ k, ∀ a : ℝ × ℝ,
        ‖iteratedFDeriv ℝ i (g n) a‖ ≤ (M / d) * (1 / 2 : ℝ) ^ n := by
      intro n i hi a
      have h1 : d₀ ≤ d * (2 : ℝ) ^ n := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have h12 : d * (2 : ℝ) ^ n ≤ d * (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      refine (hcauchy _ _ h1 h12 i hi a).trans_eq ?_
      rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
    have hsum_u : Summable (fun n : ℕ => (M / d) * (1 / 2 : ℝ) ^ n) :=
      summable_geometric_two.mul_left (M / d)
    have htsum_cd := contDiff_tsum_of_dominated hsum_u (fun _ => by positivity) k g hg_cd hg_bd
    -- Identify `∑' n, g n x = f d x - F x` via telescoping partial sums!
    have heq_sub : (fun x => f d x - F x) = fun x => ∑' n : ℕ, g n x := by
      ext x
      have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, g n x = f d x - f (d * (2 : ℝ) ^ N) x := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [g]; ring
      have htend_2n : Tendsto (fun N : ℕ => d * (2 : ℝ) ^ N) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hd_pos
      have htend_part : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, g n x) atTop (𝓝 (f d x - F x)) := by
        simp_rw [hpart]
        exact tendsto_const_nhds.sub ((htend x).comp htend_2n)
      have hsumm : Summable (fun n : ℕ => g n x) :=
        Summable.of_norm_bounded hsum_u (fun n => by
          simpa [norm_iteratedFDeriv_zero] using hg_bd n 0 (Nat.zero_le k) x)
      exact (tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htend_part).symm
    rw [heq_sub]
    refine ⟨htsum_cd.1, fun i hi a => (htsum_cd.2 i hi a).trans_eq ?_⟩
    rw [tsum_mul_left, tsum_geometric_two]; ring
  -- Step 3: `F = f d₀ - (f d₀ - F)` is `C^k` and `‖iteratedFDeriv ℝ i F a‖ ≤ B`!
  have hF_cd : ContDiff ℝ (k : ℕ) F := by
    have heq : F = fun x => f d₀ x - (f d₀ x - F x) := by ext x; ring
    rw [heq]
    exact (hcd d₀ le_rfl).sub (hdiff d₀ le_rfl).1
  have hF_bd : ∀ i ≤ k, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i F a‖ ≤ B := by
    intro i hi a
    have hle : ∀ d ≥ d₀, ‖iteratedFDeriv ℝ i F a‖ ≤ B + 2 * M / d := by
      intro d hd
      have hsub := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := a)
        ((hcd d hd).of_le (by exact_mod_cast hi)).contDiffAt
        (hF_cd.of_le (by exact_mod_cast hi)).contDiffAt
      have heq_f : iteratedFDeriv ℝ i F a =
          iteratedFDeriv ℝ i (f d) a - iteratedFDeriv ℝ i (fun x => f d x - F x) a := by
        exact eq_sub_of_add_eq (by
          change iteratedFDeriv ℝ i F a + iteratedFDeriv ℝ i (f d - F) a = iteratedFDeriv ℝ i (f d) a
          rw [hsub]; abel)
      calc ‖iteratedFDeriv ℝ i F a‖
          = ‖iteratedFDeriv ℝ i (f d) a - iteratedFDeriv ℝ i (fun x => f d x - F x) a‖ := by rw [heq_f]
        _ ≤ ‖iteratedFDeriv ℝ i (f d) a‖ + ‖iteratedFDeriv ℝ i (fun x => f d x - F x) a‖ := norm_sub_le _ _
        _ ≤ B + 2 * M / d := add_le_add (hbd d hd i hi a) ((hdiff d hd).2 i hi a)
    by_contra hgt; push Not at hgt
    let d : ℝ := max d₀ (4 * M / (‖iteratedFDeriv ℝ i F a‖ - B) + 1)
    have hd_ge : d₀ ≤ d := le_max_left _ _
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd_ge
    have hε : 0 < ‖iteratedFDeriv ℝ i F a‖ - B := sub_pos.2 hgt
    have hd_gt : 4 * M / (‖iteratedFDeriv ℝ i F a‖ - B) < d := by
      have : 4 * M / (‖iteratedFDeriv ℝ i F a‖ - B) + 1 ≤ d := le_max_right _ _
      linarith
    have h2Md : 2 * M / d < ‖iteratedFDeriv ℝ i F a‖ - B := by
      rw [div_lt_iff₀ hd_pos]
      have := (div_lt_iff₀ hε).1 hd_gt
      linarith
    linarith [hle d hd_ge]
  exact ⟨htend, hF_cd, hF_bd, hdiff⟩

end SQG.SmoothVel
