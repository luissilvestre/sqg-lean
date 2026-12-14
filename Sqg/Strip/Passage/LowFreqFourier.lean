import Sqg.Strip.Wave.Cosine
import Sqg.Strip.Passage.TrigOrtho
import Sqg.Strip.Passage.CylSobolev

/-!
# Low-Frequency Finite Fourier Decomposition, `flatL` Mode Action, and Bessel Bounds (`sqg.tex` §9)

Self-contained bridge between functions on the cylinder `ℂ_N × E` with `LowFreq N P`
(supported on finitely many horizontal frequencies `0 ≤ n ≤ ⌊3N/2⌋`) and their per-mode
vertical profiles `(a₀, (a_n, b_n)_{1 ≤ n ≤ M})`:

1. **`lowFreq_fourier_eq`**: exact pointwise reconstruction of any continuous `2πN`-periodic
   function whose cosine/sine coefficients vanish for `n > M` via Mathlib's
   `AddCircle.hasSum_fourier_series_of_summable`.
2. **`Tcut_scale_x`, `dxT_scale_x`, `dxT_flat_const_x`, `tendsto_deriv_Tcut_flat_trig_real`**:
   exact scaling of the flat potential operator `Tcut`/`dxT` to arbitrary real frequencies
   `k > 0`, vanishing on mode `0`, and `d → ∞` convergence on each mode.
3. **`graphAZ_flat_B`, `flatL_finset_trigSum`**: exact evaluation of the flat linearized
   graph operator `flatL ϱ S.P lam B` on any finite trigonometric sum
   `a₀(y) + ∑_{n=1}^M (a_n(y) cos(nx/N) + b_n(y) sin(nx/N))`, showing exact modewise decoupling
   into `(e:unweighted)`.
4. **`mildSol_finset_trigSum`**: exact synthesis of per-mode integrated mild ODEs `(a₀, a_n, b_n)`
   into the pointwise cylinder mild equation for `flatL ϱ S.P (lam s) (B s) Z + F`.
5. **`mode_weakL2_sum_le_HmLe`**: exact Parseval/Bessel vertical weak-`H^m(E)` bound on the
   Fourier modes `(a₀, a_n, b_n)` from `HmLe N P m f A` with exact `2πN` / `πN` weights.
-/

open Real Set MeasureTheory Filter Topology
open scoped ContDiff BigOperators ENNReal

noncomputable section

namespace SQG.PassageAux

/-! ### Elementary finite-sum & smoothness helpers -/

private lemma contDiff_infty_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => by
      rw [iteratedDeriv_succ']
      have hdg : ContDiff ℝ ∞ (deriv g) :=
        contDiff_infty.2 fun n =>
          (contDiff_succ_iff_deriv.1 (hg.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2
      exact contDiff_infty_iteratedDeriv hdg k

private lemma continuous_fun_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_fun_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_fun_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_fun_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_fun_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert m s hm ih =>
    have hfn : (fun x => ∑ i ∈ insert m s, f i x) = fun x => f m x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hm
    rw [hfn]
    exact (hf m (Finset.mem_insert_self m s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_fun_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    have hfn : (fun x => ∑ i ∈ insert m s, f i x) = fun x => f m x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hm
    rw [hfn, Finset.sum_insert hm,
      intervalIntegral.integral_add (hf m (Finset.mem_insert_self m s))
        (intervalIntegrable_fun_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ### Part 1: Exact finite Fourier reconstruction for `LowFreq` functions -/

/-- Exact finite Fourier reconstruction: if `f : ℝ → ℝ` is continuous and `2πN`-periodic (`N ≥ 1`),
and all cosine/sine Fourier coefficients for `n > M` vanish, then `f` equals its finite
trigonometric polynomial of degree `≤ M` at every `x : ℝ`. -/
theorem lowFreq_fourier_eq {N M : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hper : ∀ x : ℝ, f (x + 2 * π * N) = f x) (hcont : Continuous f)
    (hvan : ∀ n : ℕ, M < n →
      (∫ x in (0 : ℝ)..(2 * π * N), f x * cos (n * x / N)) = 0 ∧
      (∫ x in (0 : ℝ)..(2 * π * N), f x * sin (n * x / N)) = 0)
    (x : ℝ) :
    f x = (2 * π * N)⁻¹ * (∫ t in (0 : ℝ)..(2 * π * N), f t) +
      ∑ n ∈ Finset.Icc 1 M,
        (((π * N)⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), f t * cos (n * t / N)) * cos (n * x / N) +
         ((π * N)⁻¹ * ∫ t in (0 : ℝ)..(2 * π * N), f t * sin (n * t / N)) * sin (n * x / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set T : ℝ := 2 * π * N
  have hTpos : 0 < T := by positivity
  have : Fact (0 < T) := ⟨hTpos⟩
  have hperC : Function.Periodic (fun t : ℝ => (f t : ℂ)) T := fun t =>
    congrArg Complex.ofReal (hper t)
  have hcontC : Continuous (fun t : ℝ => (f t : ℂ)) := Complex.continuous_ofReal.comp hcont
  let g : C(AddCircle T, ℂ) := ⟨hperC.lift, continuous_coinduced_dom.2 hcontC⟩
  have hg_coe : ∀ t : ℝ, g (t : AddCircle T) = (f t : ℂ) := fun _ => rfl
  have hf_val : ∀ (k : ℤ) (t : ℝ),
      (AddCircle.fourier (T := T) k (t : AddCircle T) : ℂ) =
        ((cos ((k : ℝ) * t / N) : ℝ) : ℂ) + ((sin ((k : ℝ) * t / N) : ℝ) : ℂ) * Complex.I := by
    intro k t
    rw [AddCircle.fourier_coe_apply]
    have harg : 2 * π * (k : ℝ) * t / T = (k : ℝ) * t / N := by
      dsimp only [T]; field_simp [pi_ne_zero, hNpos.ne']
    have hargC : (2 * (π : ℂ) * Complex.I * (k : ℂ) * (t : ℂ)) / (T : ℂ) =
        (((k : ℝ) * t / N : ℝ) : ℂ) * Complex.I := by
      rw [← harg]; push_cast; ring
    rw [hargC, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hfc_eq : ∀ k : ℤ, AddCircle.fourierCoeff g k =
      ((1 / T : ℝ) : ℂ) *
        (((∫ t in (0 : ℝ)..T, f t * cos ((k : ℝ) * t / N) : ℝ) : ℂ) -
          ((∫ t in (0 : ℝ)..T, f t * sin ((k : ℝ) * t / N) : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (f := g) k 0, zero_add]
    have hc_cont : Continuous (fun t => f t * cos ((k : ℝ) * t / (N : ℝ))) :=
      hcont.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))
    have hs_cont : Continuous (fun t => f t * sin ((k : ℝ) * t / (N : ℝ))) :=
      hcont.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))
    have hfun : (fun t : ℝ => (AddCircle.fourier (T := T) (-k) (t : AddCircle T) : ℂ) • g (t : AddCircle T)) =
        fun t : ℝ => (((f t * cos ((k : ℝ) * t / N) : ℝ) : ℂ) -
          ((f t * sin ((k : ℝ) * t / N) : ℝ) : ℂ) * Complex.I) := by
      ext t
      rw [smul_eq_mul, hg_coe, hf_val (-k) t]
      have hneg : (((-k : ℤ) : ℝ) * t / N) = -((k : ℝ) * t / N) := by push_cast; ring
      rw [hneg, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hfun]
    have h1 : IntervalIntegrable (fun t : ℝ => ((f t * cos ((k : ℝ) * t / N) : ℝ) : ℂ)) volume 0 T :=
      (Complex.continuous_ofReal.comp hc_cont).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ => ((f t * sin ((k : ℝ) * t / N) : ℝ) : ℂ) * Complex.I) volume 0 T :=
      ((Complex.continuous_ofReal.comp hs_cont).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, Complex.real_smul]
  have hsupp : ∀ k : ℤ, k ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) → AddCircle.fourierCoeff g k = 0 := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rw [hfc_eq k]
    rcases hk with hlt | hgt
    · set n : ℕ := (-k).toNat
      have hn_eq : (n : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hMn : M < n := by omega
      have hk_eq : (k : ℝ) = -(n : ℝ) := by
        have : (k : ℤ) = -(n : ℤ) := by omega
        exact_mod_cast this
      have hc0 : (∫ t in (0 : ℝ)..T, f t * cos ((k : ℝ) * t / N)) = 0 := by
        have : (fun t => f t * cos ((k : ℝ) * t / N)) = fun t => f t * cos ((n : ℝ) * t / N) := by
          ext t; rw [hk_eq, show -(n : ℝ) * t / N = -((n : ℝ) * t / N) by ring, Real.cos_neg]
        rw [this]; exact (hvan n hMn).1
      have hs0 : (∫ t in (0 : ℝ)..T, f t * sin ((k : ℝ) * t / N)) = 0 := by
        have : (fun t => f t * sin ((k : ℝ) * t / N)) = fun t => -(f t * sin ((n : ℝ) * t / N)) := by
          ext t; rw [hk_eq, show -(n : ℝ) * t / N = -((n : ℝ) * t / N) by ring, Real.sin_neg]; ring
        rw [this, intervalIntegral.integral_neg, (hvan n hMn).2, neg_zero]
      rw [hc0, hs0]; simp
    · set n : ℕ := k.toNat
      have hn_eq : (n : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hMn : M < n := by omega
      have hk_eq : (k : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      rw [hk_eq, (hvan n hMn).1, (hvan n hMn).2]; simp
  have hsumm : Summable (AddCircle.fourierCoeff g) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) hsupp
  have hsum := AddCircle.hasSum_fourier_series_of_summable hsumm
  let evalHom : C(AddCircle T, ℂ) →+ ℂ :=
    AddMonoidHom.mk' (fun h : C(AddCircle T, ℂ) => h (x : AddCircle T)) fun _ _ => rfl
  have heval_cont : Continuous evalHom := continuous_eval_const (x : AddCircle T)
  have heval_hasSum : HasSum (fun k : ℤ => AddCircle.fourierCoeff g k • AddCircle.fourier k (x : AddCircle T))
      (g (x : AddCircle T)) := hsum.map evalHom heval_cont
  have htsum_eq : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      AddCircle.fourierCoeff g k • AddCircle.fourier k (x : AddCircle T) = (f x : ℂ) := by
    have hts : (∑' k : ℤ, AddCircle.fourierCoeff g k • AddCircle.fourier k (x : AddCircle T)) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          AddCircle.fourierCoeff g k • AddCircle.fourier k (x : AddCircle T) :=
      tsum_eq_sum fun k hk => by rw [hsupp k hk, zero_smul]
    rw [← hts]
    exact heval_hasSum.tsum_eq
  have hre := congrArg Complex.re htsum_eq.symm
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  have hterm_re : ∀ k : ℤ,
      (AddCircle.fourierCoeff g k • AddCircle.fourier k (x : AddCircle T)).re =
        (1 / T) * ((∫ t in (0 : ℝ)..T, f t * cos ((k : ℝ) * t / N)) * cos ((k : ℝ) * x / N) +
          (∫ t in (0 : ℝ)..T, f t * sin ((k : ℝ) * t / N)) * sin ((k : ℝ) * x / N)) := by
    intro k
    rw [smul_eq_mul, hfc_eq k, hf_val k x]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  simp_rw [hterm_re]
  have hsplit : ∀ (K : ℕ) (F : ℤ → ℝ),
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), F k =
        F 0 + ∑ n ∈ Finset.Icc 1 K, (F (n : ℤ) + F (-(n : ℤ))) := by
    intro K F
    induction K with
    | zero => simp
    | succ m ih =>
      have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        h2, Finset.sum_insert (by simp)]
      ring
  rw [hsplit M]
  have h0_term : (1 / T) * ((∫ t in (0 : ℝ)..T, f t * cos (((0 : ℤ) : ℝ) * t / N)) * cos (((0 : ℤ) : ℝ) * x / N) +
        (∫ t in (0 : ℝ)..T, f t * sin (((0 : ℤ) : ℝ) * t / N)) * sin (((0 : ℤ) : ℝ) * x / N)) =
      (2 * π * N)⁻¹ * (∫ t in (0 : ℝ)..T, f t) := by
    simp [T, one_div]
  rw [h0_term]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hneg_cos : ∀ t : ℝ, cos (-(n : ℝ) * t / N) = cos ((n : ℝ) * t / N) := fun t => by
    rw [show -(n : ℝ) * t / N = -((n : ℝ) * t / N) by ring, Real.cos_neg]
  have hneg_sin : ∀ t : ℝ, sin (-(n : ℝ) * t / N) = -sin ((n : ℝ) * t / N) := fun t => by
    rw [show -(n : ℝ) * t / N = -((n : ℝ) * t / N) by ring, Real.sin_neg]
  have hc_int : (∫ t in (0 : ℝ)..T, f t * cos (-(n : ℝ) * t / N)) =
      ∫ t in (0 : ℝ)..T, f t * cos ((n : ℝ) * t / N) :=
    intervalIntegral.integral_congr fun t _ => by rw [hneg_cos t]
  have hs_int : (∫ t in (0 : ℝ)..T, f t * sin (-(n : ℝ) * t / N)) =
      -(∫ t in (0 : ℝ)..T, f t * sin ((n : ℝ) * t / N)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by rw [hneg_sin t]; ring
  have hinv : 2 * (1 / T) = (π * N)⁻¹ := by dsimp only [T]; field_simp [pi_ne_zero, hNpos.ne']
  simp_rw [Int.cast_neg, Int.cast_natCast]
  rw [hc_int, hs_int, hneg_cos x, hneg_sin x]
  linear_combination ((∫ t in (0 : ℝ)..T, f t * cos ((n : ℝ) * t / N)) * cos ((n : ℝ) * x / N) +
    (∫ t in (0 : ℝ)..T, f t * sin ((n : ℝ) * t / N)) * sin ((n : ℝ) * x / N)) * hinv

/-! ### Part 2: Scaling, linearity, and modewise evaluation of `Tcut`, `dxT`, and `flatL` -/

/-- Exact horizontal scaling of `Tcut` at `Z = 0`: rescaling `x` by `k > 0` scales `λ ↦ k λ`. -/
lemma Tcut_scale_x (ϱ : GevreyBump) {d lam k : ℝ} (hk : 0 < k) (P : Profile)
    (Q : ℝ × ℝ → ℝ) (x y : ℝ) :
    Tcut ϱ d lam P (fun _ => 0) (fun q => Q (k * q.1, q.2)) (x, y) =
      Tcut ϱ d (k * lam) P (fun _ => 0) Q (k * x, y) := by
  unfold Tcut
  simp only [add_zero, sub_zero]
  have hsub := Measure.integral_comp_mul_left
    (g := fun u : ℝ => ∫ y' in P.E, Gcut ϱ d ((k * x - u) / (k * lam), y - y') * Q (u, y') / (k * lam)) k
  rw [abs_of_pos (inv_pos.2 hk), smul_eq_mul] at hsub
  have heq : (fun x' : ℝ => ∫ y' in P.E, Gcut ϱ d ((x - x') / lam, y - y') * Q (k * x', y') / lam) =
      fun x' : ℝ => k * ∫ y' in P.E,
        Gcut ϱ d ((k * x - k * x') / (k * lam), y - y') * Q (k * x', y') / (k * lam) := by
    ext x'
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y'
    have hdiv : (k * x - k * x') / (k * lam) = (x - x') / lam := by
      rw [← mul_sub, mul_div_mul_left _ _ hk.ne']
    rw [hdiv]
    field_simp [hk.ne']
  rw [heq, MeasureTheory.integral_const_mul, hsub, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

/-- Joint integrability of the `Tcut` integrand on `ℝ × P.E` for any `q` dominated by `g ∈ L²(P.E)`. -/
private lemma Tcut_flat_joint_integrable (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) {q : ℝ × ℝ → ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.prod (volume.restrict P.E)))
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict P.E))
    (hq_bd : ∀ x y, |q (x, y)| ≤ g y) (x : ℝ) {y : ℝ} (hy : y ∈ P.E) :
    Integrable (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam)
      (volume.prod (volume.restrict P.E)) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  set μE : Measure ℝ := volume.restrict P.E
  have hE_fin : volume P.E < ⊤ :=
    (measure_mono (fun t (ht : t ∈ P.E) => abs_le.1 ht.2)).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure μE := ⟨by simpa [μE] using hE_fin⟩
  have hG_meas : Measurable (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2)) := by
    unfold Gcut
    have hm1 : Measurable (fun p : ℝ × ℝ => (x - p.1) / lam) :=
      (measurable_const.sub measurable_fst).div_const lam
    have hm2 : Measurable (fun p : ℝ × ℝ => y - p.2) := measurable_const.sub measurable_snd
    exact ((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
      (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
      (measurable_const.mul (Real.continuous_sqrt.measurable.comp
        ((hm1.pow_const 2).add (hm2.pow_const 2))))
  have hF_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam) (volume.prod μE) := by
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p * lam⁻¹) (volume.prod μE) :=
      (hG_meas.aestronglyMeasurable.mul hq_meas).mul aestronglyMeasurable_const
    exact h1.congr (Eventually.of_forall fun p => by simp only [div_eq_mul_inv])
  let h1 : ℝ → ℝ := fun x' =>
    (Icc (x - lam * d) (x + lam * d)).indicator (fun t => |(x - t) / lam| ^ (-(2 / 3 : ℝ))) x' /
      (2 * π * lam)
  let h2 : ℝ → ℝ := fun y' => |y - y'| ^ (-(1 / 3 : ℝ)) * |g y'|
  have hh1_int : Integrable h1 := by
    have hbase : IntegrableOn (fun t : ℝ => |x - t| ^ (-(2 / 3 : ℝ)))
        (Icc (x - lam * d) (x + lam * d)) :=
      (WaveKernel.integral_abs_sub_rpow_le (by nlinarith) ⟨by nlinarith, by nlinarith⟩).1
    have hbase' : IntegrableOn (fun t : ℝ => |(x - t) / lam| ^ (-(2 / 3 : ℝ)))
        (Icc (x - lam * d) (x + lam * d)) := by
      refine IntegrableOn.congr_fun (hbase.const_mul (lam ^ (2 / 3 : ℝ))) (fun t _ => ?_) measurableSet_Icc
      rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le,
        rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
    exact (hbase'.integrable_indicator measurableSet_Icc).div_const (2 * π * lam)
  have hh2_int : Integrable h2 μE :=
    (WaveCosine.memLp_abs_sub_neg_third_E hlo hab hy).integrable_mul
      (by simpa [Real.norm_eq_abs] using hg.norm)
  refine (hh1_int.mul_prod hh2_int).mono' hF_meas ?_
  have hne_x : ∀ᵐ x' : ℝ, x' ≠ x := by simp [ae_iff]
  have hne_y : ∀ᵐ y' ∂μE, y' ≠ y := ae_restrict_of_ae (by simp [ae_iff])
  have hne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 ≠ x ∧ p.2 ≠ y := by
    rw [Measure.ae_prod_iff_ae_ae (by
      exact ((isClosed_singleton.preimage continuous_fst).isOpen_compl.measurableSet).inter
        ((isClosed_singleton.preimage continuous_snd).isOpen_compl.measurableSet))]
    filter_upwards [hne_x] with x' hx'
    filter_upwards [hne_y] with y' hy'
    exact ⟨hx', hy'⟩
  filter_upwards [hne_prod] with ⟨x', y'⟩ ⟨hx', hy'⟩
  dsimp only [h1, h2]
  have hG_nn : 0 ≤ Gcut ϱ d ((x - x') / lam, y - y') := by
    unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam, abs_of_nonneg hG_nn]
  by_cases hmem : x' ∈ Icc (x - lam * d) (x + lam * d)
  · rw [Set.indicator_of_mem hmem]
    have hu_pos : 0 < |(x - x') / lam| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hx')) hlam.ne')
    have hv_pos : 0 < |y - y'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy'))
    have hsq_low := WaveCosine.rpow_mul_rpow_le_sqrt_add_sq ((x - x') / lam) (y - y')
    have hG_le : Gcut ϱ d ((x - x') / lam, y - y') ≤
        |(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
      unfold Gcut
      have hnum : ϱ.toFun ((x - x') / lam / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
          _ = 1 := one_mul 1
      have hden_pos : 0 < 2 * π * (|(x - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by positivity
      calc ϱ.toFun ((x - x') / lam / d) * ϱ.toFun ((y - y') / d) /
            (2 * π * √(((x - x') / lam) ^ 2 + (y - y') ^ 2))
          ≤ 1 / (2 * π * (|(x - x') / lam| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
            div_le_div₀ zero_le_one hnum hden_pos (mul_le_mul_of_nonneg_left hsq_low (by positivity))
        _ = |(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
            rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
    have hq_le : |q (x', y')| ≤ |g y'| := (hq_bd x' y').trans (le_abs_self _)
    calc Gcut ϱ d ((x - x') / lam, y - y') * |q (x', y')| / lam
        ≤ (|(x - x') / lam| ^ (-(2 / 3 : ℝ)) * |y - y'| ^ (-(1 / 3 : ℝ)) / (2 * π)) * |g y'| / lam := by
          gcongr
      _ = |(x - x') / lam| ^ (-(2 / 3 : ℝ)) / (2 * π * lam) * (|y - y'| ^ (-(1 / 3 : ℝ)) * |g y'|) := by ring
  · rw [Set.indicator_of_notMem hmem, zero_div, zero_mul]
    obtain ⟨r, hr1, hsupp⟩ := ϱ.support
    have hgt : d < |(x - x') / lam| := by
      rw [abs_div, abs_of_pos hlam, lt_div_iff₀ hlam]
      simp only [mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_pos (by nlinarith)]; linarith
      · rw [abs_of_neg (by nlinarith)]; linarith
    have h0 : ϱ.toFun ((x - x') / lam / d) = 0 := by
      apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
    unfold Gcut; rw [h0]; simp

/-- Additivity of `Tcut ϱ d lam P 0` on two horizontally bounded `L²(P.E)` inputs. -/
private lemma Tcut_flat_add (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) {q₁ q₂ : ℝ × ℝ → ℝ}
    (hq₁_m : AEStronglyMeasurable q₁ (volume.prod (volume.restrict P.E)))
    (hq₂_m : AEStronglyMeasurable q₂ (volume.prod (volume.restrict P.E)))
    {g₁ g₂ : ℝ → ℝ} (hg₁ : MemLp g₁ 2 (volume.restrict P.E)) (hg₂ : MemLp g₂ 2 (volume.restrict P.E))
    (hq₁_bd : ∀ x y, |q₁ (x, y)| ≤ g₁ y) (hq₂_bd : ∀ x y, |q₂ (x, y)| ≤ g₂ y)
    (x : ℝ) {y : ℝ} (hy : y ∈ P.E) :
    Tcut ϱ d lam P (fun _ => 0) (fun p => q₁ p + q₂ p) (x, y) =
      Tcut ϱ d lam P (fun _ => 0) q₁ (x, y) + Tcut ϱ d lam P (fun _ => 0) q₂ (x, y) := by
  have h1 := Tcut_flat_joint_integrable ϱ hP hd hlam hq₁_m hg₁ hq₁_bd x hy
  have h2 := Tcut_flat_joint_integrable ϱ hP hd hlam hq₂_m hg₂ hq₂_bd x hy
  unfold Tcut
  simp only [add_zero, sub_zero]
  have hsplit : (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2) * (q₁ p + q₂ p) / lam) =
      fun p => Gcut ϱ d ((x - p.1) / lam, y - p.2) * q₁ p / lam +
        Gcut ϱ d ((x - p.1) / lam, y - p.2) * q₂ p / lam := by
    ext p; ring
  have hprod := MeasureTheory.integral_prod (f := fun p : ℝ × ℝ =>
      Gcut ϱ d ((x - p.1) / lam, y - p.2) * (q₁ p + q₂ p) / lam) (by rw [hsplit]; exact h1.add h2)
  have hprod1 := MeasureTheory.integral_prod (f := fun p : ℝ × ℝ =>
      Gcut ϱ d ((x - p.1) / lam, y - p.2) * q₁ p / lam) h1
  have hprod2 := MeasureTheory.integral_prod (f := fun p : ℝ × ℝ =>
      Gcut ϱ d ((x - p.1) / lam, y - p.2) * q₂ p / lam) h2
  rw [← hprod, ← hprod1, ← hprod2, hsplit, integral_add h1 h2]

/-- Explicit `d > 0` formula and `d → ∞` derivative convergence of `Tcut` on a single real-frequency
mode `cos(k x) g_re(y) + sin(k x) g_im(y)` (`k > 0`, `lam > 0`). -/
private lemma Tcut_flat_trig_real_deriv_tendsto (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {g_re g_im : ℝ → ℝ}
    (hg_re : MemLp g_re 2 (volume.restrict P.E))
    (hg_im : MemLp g_im 2 (volume.restrict P.E))
    (x : ℝ) {y : ℝ} (hy : y ∈ P.E) :
    (∀ d > 0, DifferentiableAt ℝ (fun t =>
      Tcut ϱ d lam P (fun _ => 0) (fun q => cos (k * q.1) * g_re q.2 + sin (k * q.1) * g_im q.2) (t, y)) x) ∧
    Tendsto (fun d : ℝ => deriv (fun t =>
      Tcut ϱ d lam P (fun _ => 0) (fun q => cos (k * q.1) * g_re q.2 + sin (k * q.1) * g_im q.2) (t, y)) x)
      atTop (𝓝 (-(k * sin (k * x) * (∫ y' in P.E, gker (k * lam) (y - y') * g_re y')) +
        k * cos (k * x) * (∫ y' in P.E, gker (k * lam) (y - y') * g_im y'))) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  set κ : ℝ := k * lam
  have hκ : 0 < κ := mul_pos hk hlam
  set μE : Measure ℝ := volume.restrict P.E
  have hmeasE : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo
  have hE_fin : volume P.E < ⊤ :=
    (measure_mono (fun t (ht : t ∈ P.E) => abs_le.1 ht.2)).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure μE := ⟨by simpa [μE] using hE_fin⟩
  set Q : ℝ × ℝ → ℝ := fun q => cos (k * q.1) * g_re q.2 + sin (k * q.1) * g_im q.2
  let Kd : ℝ → ℝ → ℝ := fun d v => ∫ u : ℝ, Gcut ϱ d (u, v) * cos (κ * u)
  -- For every `d > 0`, compute `Tcut ϱ d lam P 0 Q (t, y)` as `cos(k t) A_d + sin(k t) B_d`
  have hTcut_eq : ∀ d > 0, ∀ t : ℝ,
      Tcut ϱ d lam P (fun _ => 0) Q (t, y) =
        cos (k * t) * (∫ y' in P.E, Kd d (y - y') * g_re y') +
        sin (k * t) * (∫ y' in P.E, Kd d (y - y') * g_im y') := by
    intro d hd t
    have hQ_m : AEStronglyMeasurable Q (volume.prod μE) :=
      ((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable.mul
        hg_re.aestronglyMeasurable.comp_snd).add
      ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable.mul
        hg_im.aestronglyMeasurable.comp_snd)
    have hQ_bd : ∀ a b, |Q (a, b)| ≤ |g_re b| + |g_im b| := fun a b => by
      dsimp only [Q]
      calc |cos (k * a) * g_re b + sin (k * a) * g_im b|
          ≤ |cos (k * a) * g_re b| + |sin (k * a) * g_im b| := abs_add_le _ _
        _ = |cos (k * a)| * |g_re b| + |sin (k * a)| * |g_im b| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |g_re b| + 1 * |g_im b| :=
            add_le_add (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _))
        _ = |g_re b| + |g_im b| := by ring
    have hg_sum : MemLp (fun y' => |g_re y'| + |g_im y'|) 2 μE := by
      have h1 : MemLp (fun y' => |g_re y'|) 2 μE := by simpa [Real.norm_eq_abs] using hg_re.norm
      have h2 : MemLp (fun y' => |g_im y'|) 2 μE := by simpa [Real.norm_eq_abs] using hg_im.norm
      exact h1.add h2
    have hF_int := Tcut_flat_joint_integrable ϱ hP hd hlam hQ_m hg_sum hQ_bd t hy
    unfold Tcut
    simp only [add_zero, sub_zero]
    rw [integral_integral_swap hF_int]
    -- Inner `x'` integral for `y' ≠ y`
    have hinner : ∀ᵐ y' ∂μE,
        (∫ x' : ℝ, Gcut ϱ d ((t - x') / lam, y - y') * Q (x', y') / lam) =
          cos (k * t) * (Kd d (y - y') * g_re y') + sin (k * t) * (Kd d (y - y') * g_im y') := by
      filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy'
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
      have hcov : (∫ x' : ℝ, Gcut ϱ d ((t - x') / lam, y - y') * Q (x', y') / lam) =
          ∫ u : ℝ, Gcut ϱ d (u, y - y') * Q (t - lam * u, y') := by
        have hsub1 := integral_sub_left_eq_self
          (fun s => Gcut ϱ d (s / lam, y - y') * Q (t - s, y') / lam) volume t
        have hsub2 := Measure.integral_comp_mul_left
          (g := fun s => Gcut ϱ d (s / lam, y - y') * Q (t - s, y') / lam) lam
        simp only [sub_sub_cancel] at hsub1
        rw [abs_of_pos (inv_pos.mpr hlam), smul_eq_mul] at hsub2
        have h2 : ∫ u : ℝ, Gcut ϱ d (u, y - y') * Q (t - lam * u, y') =
            lam * ∫ u : ℝ, Gcut ϱ d (lam * u / lam, y - y') * Q (t - lam * u, y') / lam := by
          rw [← integral_const_mul]
          congr 1; funext u
          rw [mul_div_cancel_left₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne']
        rw [h2, hsub2, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← hsub1]
      rw [hcov]
      have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        simp only [Gcut]
        have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
        exact ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
          (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
          (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
            (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))
      have hG_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y')) := by
        obtain ⟨r, hr1, hsupp⟩ := ϱ.support
        refine (hG_cont.integrableOn_Icc (a := -d) (b := d)).integrable_of_forall_notMem_eq_zero ?_
        intro u hu
        have hgt : d < |u| := by
          simp only [mem_Icc, not_and_or, not_le] at hu
          rcases hu with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        have h0 : ϱ.toFun (u / d) = 0 := by
          apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
        unfold Gcut; rw [h0]; simp
      have hG_cos_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn).trans_eq (mul_one _))
      have hG_sin_int : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) :=
        hG_int.mono' (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
              unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
            exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) hnn).trans_eq (mul_one _))
      have hsin_zero : ∫ u : ℝ, Gcut ϱ d (u, y - y') * sin (κ * u) = 0 := by
        have hodd := integral_neg_eq_self (fun u : ℝ => Gcut ϱ d (u, y - y') * sin (κ * u)) volume
        have hneg_eq : (fun u : ℝ => Gcut ϱ d (-u, y - y') * sin (κ * -u)) =
            fun u => -(Gcut ϱ d (u, y - y') * sin (κ * u)) := by
          funext u
          have hGe : Gcut ϱ d (-u, y - y') = Gcut ϱ d (u, y - y') := by
            unfold Gcut; rw [neg_div, ϱ.even, neg_sq]
          rw [hGe, mul_neg, sin_neg]; ring
        rw [hneg_eq, integral_neg] at hodd; linarith
      have hexp : (fun u : ℝ => Gcut ϱ d (u, y - y') * Q (t - lam * u, y')) =
          fun u => (cos (k * t) * g_re y' + sin (k * t) * g_im y') *
              (Gcut ϱ d (u, y - y') * cos (κ * u)) +
            (sin (k * t) * g_re y' - cos (k * t) * g_im y') *
              (Gcut ϱ d (u, y - y') * sin (κ * u)) := by
        funext u
        have harg : k * (t - lam * u) = k * t - κ * u := by simp only [κ]; ring
        simp only [Q, harg, Real.cos_sub, Real.sin_sub]; ring
      rw [hexp, integral_add (hG_cos_int.const_mul _) (hG_sin_int.const_mul _),
        integral_const_mul, integral_const_mul, hsin_zero, mul_zero, add_zero]
      simp only [Kd]; ring
    rw [integral_congr_ae hinner]
    -- `Kd d (y - y') * g y'` is integrable on `P.E`
    have hKd_int : ∀ (g : ℝ → ℝ), MemLp g 2 μE → Integrable (fun y' => Kd d (y - y') * g y') μE := by
      intro g hg
      have hbound_u : IntegrableOn (fun u : ℝ => |u| ^ (-(2 / 3 : ℝ))) (Icc (-d) d) := by
        have h0 := (WaveKernel.integral_abs_sub_rpow_le (y := 0)
          (by linarith : -d ≤ d) ⟨by linarith, by linarith⟩).1
        refine h0.congr_fun (fun u _ => ?_) measurableSet_Icc; simp
      set Id := (2 * π)⁻¹ * ∫ u in Icc (-d) d, |u| ^ (-(2 / 3 : ℝ))
      have hKd_le : ∀ᵐ y' ∂μE, |Kd d (y - y')| ≤ Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
        filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy'
        have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
        have hv_pos : 0 < |y - y'| := abs_pos.mpr hv_ne
        have hv2 : 0 < (y - y') ^ 2 := sq_pos_of_ne_zero hv_ne
        let gdom : ℝ → ℝ := (Icc (-d) d).indicator
          (fun u => (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)))
        have hgdom_int : Integrable gdom :=
          IntegrableOn.integrable_indicator (hbound_u.const_mul _) measurableSet_Icc
        have hG_cont : Continuous (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) := by
          simp only [Gcut]
          exact (((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
            (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
            (fun u => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 2 * π)
              (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) hv2))))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        have hpw : ∀ᵐ u : ℝ, |Gcut ϱ d (u, y - y') * cos (κ * u)| ≤ gdom u := by
          filter_upwards [(by simp [ae_iff] : ∀ᵐ u : ℝ, u ≠ 0)] with u hu
          have hu_pos : 0 < |u| := abs_pos.mpr hu
          have hnn : 0 ≤ Gcut ϱ d (u, y - y') := by
            unfold Gcut; exact div_nonneg (mul_nonneg (ϱ.range _).1 (ϱ.range _).1) (by positivity)
          rw [abs_mul, abs_of_nonneg hnn]
          by_cases hmem : u ∈ Icc (-d) d
          · simp only [gdom, Set.indicator_of_mem hmem]
            have hsq := WaveCosine.rpow_mul_rpow_le_sqrt_add_sq u (y - y')
            have hnum : ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) ≤ 1 := by
              calc _ ≤ 1 * 1 := mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one
                _ = 1 := one_mul 1
            have hG_le : Gcut ϱ d (u, y - y') ≤
                (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
              unfold Gcut
              have hden : 0 < 2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ)) := by positivity
              calc ϱ.toFun (u / d) * ϱ.toFun ((y - y') / d) / (2 * π * √(u ^ 2 + (y - y') ^ 2))
                  ≤ 1 / (2 * π * (|u| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ))) :=
                    div_le_div₀ zero_le_one hnum hden (mul_le_mul_of_nonneg_left hsq (by positivity))
                _ = (2 * π)⁻¹ * |y - y'| ^ (-(1 / 3 : ℝ)) * |u| ^ (-(2 / 3 : ℝ)) := by
                    rw [rpow_neg hu_pos.le, rpow_neg hv_pos.le]; field_simp
            exact ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) hnn).trans_eq (mul_one _)).trans hG_le
          · simp only [gdom, Set.indicator_of_notMem hmem]
            obtain ⟨r, hr1, hsupp⟩ := ϱ.support
            have hgt : d < |u| := by
              simp only [mem_Icc, not_and_or, not_le] at hmem
              rcases hmem with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; exact h
            have h0 : ϱ.toFun (u / d) = 0 := by
              apply hsupp; rw [abs_div, abs_of_pos hd, le_div_iff₀ hd]; nlinarith
            unfold Gcut; rw [h0]; simp
        have hint_u : Integrable (fun u : ℝ => Gcut ϱ d (u, y - y') * cos (κ * u)) :=
          hgdom_int.mono' hG_cont.aestronglyMeasurable (by
            filter_upwards [hpw] with u hu; rw [Real.norm_eq_abs]; exact hu)
        calc |Kd d (y - y')| ≤ ∫ u : ℝ, |Gcut ϱ d (u, y - y') * cos (κ * u)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ u : ℝ, gdom u := integral_mono_ae hint_u.abs hgdom_int hpw
          _ = Id * |y - y'| ^ (-(1 / 3 : ℝ)) := by
              simp only [gdom, integral_indicator measurableSet_Icc, integral_const_mul, Id]; ring
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (y - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      have hdom_g : Integrable (fun y' : ℝ => (Id * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
        ((WaveCosine.memLp_abs_sub_neg_third_E hlo hab hy).const_mul Id).integrable_mul
          (by simpa [Real.norm_eq_abs] using hg.norm)
      refine hdom_g.mono' (hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards [hKd_le] with y' hy'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hy' (abs_nonneg _)
    rw [integral_add ((hKd_int g_re hg_re).const_mul _) ((hKd_int g_im hg_im).const_mul _),
      integral_const_mul, integral_const_mul]
  -- Differentiate in `t` at `x` for every `d > 0`
  have hhasDeriv : ∀ d > 0,
      HasDerivAt (fun t => Tcut ϱ d lam P (fun _ => 0) Q (t, y))
        (-(k * sin (k * x) * (∫ y' in P.E, Kd d (y - y') * g_re y')) +
          k * cos (k * x) * (∫ y' in P.E, Kd d (y - y') * g_im y')) x := by
    intro d hd
    have hfn : (fun t => Tcut ϱ d lam P (fun _ => 0) Q (t, y)) =
        fun t => cos (k * t) * (∫ y' in P.E, Kd d (y - y') * g_re y') +
          sin (k * t) * (∫ y' in P.E, Kd d (y - y') * g_im y') := funext (hTcut_eq d hd)
    rw [hfn]
    have h1 : HasDerivAt (fun t => cos (k * t)) (-(sin (k * x) * k)) x := by
      simpa [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).cos
    have h2 : HasDerivAt (fun t => sin (k * t)) (cos (k * x) * k) x := by
      simpa [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).sin
    convert (h1.mul_const (∫ y' in P.E, Kd d (y - y') * g_re y')).add
      (h2.mul_const (∫ y' in P.E, Kd d (y - y') * g_im y')) using 1
    ring
  refine ⟨fun d hd => (hhasDeriv d hd).differentiableAt, ?_⟩
  -- Pass to `d → ∞` via Dominated Convergence using `WaveCosine.Gcut_cosine_bound` & `Gcut_cosine_tendsto`
  obtain ⟨C0, C1, hC0, hC1, hKbdd⟩ := WaveCosine.Gcut_cosine_bound ϱ hκ
  have htend_comp : ∀ (g : ℝ → ℝ), MemLp g 2 μE →
      Tendsto (fun d : ℝ => ∫ y' in P.E, Kd d (y - y') * g y') atTop
        (𝓝 (∫ y' in P.E, gker κ (y - y') * g y')) := by
    intro g hg
    have hdom_g : Integrable (fun y' : ℝ => (C0 + C1 * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
      ((memLp_const C0).add ((WaveCosine.memLp_abs_sub_neg_third_E hlo hab hy).const_mul C1)).integrable_mul
        (by simpa [Real.norm_eq_abs] using hg.norm)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y' => (C0 + C1 * |y - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) ?_ ?_ hdom_g ?_
    · refine Eventually.of_forall fun d => ?_
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (y - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, y - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      exact hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (max 1 (4 * P.hi))] with d hd
      have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
      have hd4 : 4 * P.hi ≤ d := (le_max_right _ _).trans hd
      filter_upwards [ae_restrict_mem hmeasE,
        ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hy' hne
      have hv_ne : y - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hvd : |y - y'| ≤ d / 2 := by
        have h1 : |y - y'| ≤ |y| + |y'| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-y')
        linarith [hy.2, hy'.2]
      have hle := hKbdd d (y - y') hd1 hv_ne hvd
      have hC0d : C0 / d ≤ C0 := div_le_self hC0.le hd1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ y)] with y' hne
      exact (WaveCosine.Gcut_cosine_tendsto ϱ hκ (sub_ne_zero.mpr (Ne.symm hne))).mul_const (g y')
  have hcomb := (((htend_comp g_re hg_re).const_mul (k * sin (k * x))).neg).add
    ((htend_comp g_im hg_im).const_mul (k * cos (k * x)))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
  rw [(hhasDeriv d hd).deriv]

/-- `graphAZ` at `Z = 0, Φ = 0` and any shear `B` equals `S.UB B y = S.U y + B * y`. -/
lemma graphAZ_flat_B (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lam : ℝ} (B : ℝ) (a : ℝ × ℝ) :
    graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) a = S.UB B a.2 := by
  have hphys : physScalar S.P lam (fun _ => 0) = fun w => S.P.b w.2 := by
    funext w
    exact graphScalar_flat S.P hS.strip (lam * w.1, w.2)
  simp only [graphAZ, graphA, selfVel, fullVel, hphys, add_zero, Prod.fst_zero, Shear.UB]
  rw [(fullVel_flat ϱ S.P hS.strip (a.1 / lam, a.2)).limUnder_eq, hS.hU]

/-- Exact action of `flatL ϱ S.P lam B` on any finite trigonometric sum
`Z (x, y) = a₀ y + ∑ n ∈ Finset.Icc 1 M, (a n y * cos(nx/N) + b n y * sin(nx/N))`
(`N ≥ 1`, `lam > 0`, `a₀, a n, b n ∈ L²(S.P.E)`). -/
theorem flatL_finset_trigSum (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lam : ℝ} (hlam : 0 < lam) (B : ℝ) {N : ℕ} (hN : 1 ≤ N) (M : ℕ)
    (a₀ : ℝ → ℝ) (a b : ℕ → ℝ → ℝ)
    (ha₀ : MemLp a₀ 2 (volume.restrict S.P.E))
    (ha : ∀ n ∈ Finset.Icc 1 M, MemLp (a n) 2 (volume.restrict S.P.E))
    (hb : ∀ n ∈ Finset.Icc 1 M, MemLp (b n) 2 (volume.restrict S.P.E))
    (q : ℝ × ℝ) (hq : q.2 ∈ S.P.E) :
    flatL ϱ S.P lam B
      (fun r => a₀ r.2 + ∑ n ∈ Finset.Icc 1 M,
        (a n r.2 * cos ((n : ℝ) * r.1 / N) + b n r.2 * sin ((n : ℝ) * r.1 / N))) q =
      ∑ n ∈ Finset.Icc 1 M,
        (((lam * (n : ℝ) / N) * (-S.UB B q.2 * b n q.2 +
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * b n y'))) *
            cos ((n : ℝ) * q.1 / N) +
         ((lam * (n : ℝ) / N) * (S.UB B q.2 * a n q.2 -
            ∫ y' in S.P.E, gker (lam * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * a n y'))) *
            sin ((n : ℝ) * q.1 / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set μE : Measure ℝ := volume.restrict S.P.E
  set Z : ℝ × ℝ → ℝ := fun r =>
    a₀ r.2 + ∑ n ∈ Finset.Icc 1 M,
      (a n r.2 * cos ((n : ℝ) * r.1 / N) + b n r.2 * sin ((n : ℝ) * r.1 / N))
  -- Step 1: First term `-(lam * deriv (x ↦ graphAZ * Z (x, q.2)) q.1)`
  have hterm1 : deriv (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * Z (x, q.2)) q.1 =
      S.UB B q.2 * ∑ n ∈ Finset.Icc 1 M,
        (((n : ℝ) / N) * b n q.2 * cos ((n : ℝ) * q.1 / N) -
         ((n : ℝ) / N) * a n q.2 * sin ((n : ℝ) * q.1 / N)) := by
    have hfn : (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * Z (x, q.2)) =
        fun x => S.UB B q.2 * Z (x, q.2) := by
      ext x; rw [graphAZ_flat_B ϱ hS B (x, q.2)]
    rw [hfn]
    have hmode_hd : ∀ n ∈ Finset.Icc 1 M,
        HasDerivAt (fun x => a n q.2 * cos ((n : ℝ) * x / N) + b n q.2 * sin ((n : ℝ) * x / N))
          (((n : ℝ) / N) * b n q.2 * cos ((n : ℝ) * q.1 / N) -
           ((n : ℝ) / N) * a n q.2 * sin ((n : ℝ) * q.1 / N)) q.1 := by
      intro n _
      have harg : HasDerivAt (fun x => (n : ℝ) * x / N) ((n : ℝ) / N) q.1 := by
        simpa [id_eq, mul_one] using ((hasDerivAt_id q.1).const_mul (n : ℝ)).div_const (N : ℝ)
      have hc := (harg.cos).const_mul (a n q.2)
      have hs := (harg.sin).const_mul (b n q.2)
      convert hc.add hs using 1; ring
    have hZ_hd : HasDerivAt (fun x => Z (x, q.2))
        (∑ n ∈ Finset.Icc 1 M,
          (((n : ℝ) / N) * b n q.2 * cos ((n : ℝ) * q.1 / N) -
           ((n : ℝ) / N) * a n q.2 * sin ((n : ℝ) * q.1 / N))) q.1 :=
      (HasDerivAt.fun_sum hmode_hd).const_add (a₀ q.2)
    exact (hZ_hd.const_mul (S.UB B q.2)).deriv
  -- Step 2: `p * f` stays in `L²(S.P.E)` for any `f ∈ L²(S.P.E)`
  obtain ⟨Mp, hMp_pos, hMp⟩ : ∃ Mp : ℝ, 0 < Mp ∧ ∀ y ∈ S.P.E, |S.P.p y| ≤ Mp := by
    obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-S.P.hi) S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine ⟨max 1 (max Cφ 0 ^ 2), by positivity, fun y hy => ?_⟩
    have hyIcc : y ∈ Icc (-S.P.hi) S.P.hi := abs_le.1 hy.2
    unfold Profile.p
    rw [abs_mul]
    have hsg : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [Real.sign_of_neg h]
      · simp
      · simp [Real.sign_of_pos h]
    have hφy_raw : |S.P.φ y| ≤ Cφ := by simpa [Real.norm_eq_abs] using hCφ y hyIcc
    have hφy : |S.P.φ y| ≤ max Cφ 0 := hφy_raw.trans (le_max_left _ _)
    have hφ2 : |S.P.φ y ^ 2| ≤ max Cφ 0 ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hφy 2
    calc |Real.sign y| * |S.P.φ y ^ 2| ≤ 1 * max Cφ 0 ^ 2 :=
          mul_le_mul hsg hφ2 (abs_nonneg _) zero_le_one
      _ = max Cφ 0 ^ 2 := one_mul _
      _ ≤ max 1 (max Cφ 0 ^ 2) := le_max_right _ _
  have hp_meas : Measurable S.P.p := by
    have hp_eq : S.P.p = fun y => -deriv S.P.b y := funext fun y => by rw [hS.strip.b_deriv]; ring
    rw [hp_eq]
    exact (hS.strip.b_smooth.continuous_deriv (by simp)).neg.measurable
  have hmul_p : ∀ {f : ℝ → ℝ}, MemLp f 2 μE → MemLp (fun y => S.P.p y * f y) 2 μE := fun {f} hf => by
    refine (hf.norm.const_mul Mp).mono' (hp_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (WaveCosine.measurableSet_profile_E hS.strip.lo_pos)] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hMp y hy) (abs_nonneg _)
  -- Step 3: Split `Tcut ϱ d lam S.P 0 (p * Z)` into mode `0` + finite sum over `n ∈ Icc 1 M`
  let Q0 : ℝ × ℝ → ℝ := fun r => S.P.p r.2 * a₀ r.2
  let Qn : ℕ → ℝ × ℝ → ℝ := fun n r =>
    cos (((n : ℝ) / N) * r.1) * (S.P.p r.2 * a n r.2) +
    sin (((n : ℝ) / N) * r.1) * (S.P.p r.2 * b n r.2)
  have hpZ_eq : (fun r : ℝ × ℝ => S.P.p r.2 * Z r) =
      fun r => Q0 r + ∑ n ∈ Finset.Icc 1 M, Qn n r := by
    ext r
    simp only [Z, Q0, Qn, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) / N * r.1 = (n : ℝ) * r.1 / N by ring]; ring
  have hQ0_m : AEStronglyMeasurable Q0 (volume.prod μE) := (hmul_p ha₀).aestronglyMeasurable.comp_snd
  have hQn_m : ∀ n ∈ Finset.Icc 1 M, AEStronglyMeasurable (Qn n) (volume.prod μE) := fun n hn =>
    ((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable.mul
      (hmul_p (ha n hn)).aestronglyMeasurable.comp_snd).add
    ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_fst)).aestronglyMeasurable.mul
      (hmul_p (hb n hn)).aestronglyMeasurable.comp_snd)
  have hQn_bd : ∀ n ∈ Finset.Icc 1 M, ∀ x y, |Qn n (x, y)| ≤ |S.P.p y * a n y| + |S.P.p y * b n y| := by
    intro n _ x y; dsimp only [Qn]
    calc |cos ((n : ℝ) / N * x) * (S.P.p y * a n y) + sin ((n : ℝ) / N * x) * (S.P.p y * b n y)|
        ≤ |cos ((n : ℝ) / N * x) * (S.P.p y * a n y)| + |sin ((n : ℝ) / N * x) * (S.P.p y * b n y)| :=
          abs_add_le _ _
      _ = |cos ((n : ℝ) / N * x)| * |S.P.p y * a n y| + |sin ((n : ℝ) / N * x)| * |S.P.p y * b n y| := by
          rw [abs_mul (cos _), abs_mul (sin _)]
      _ ≤ 1 * |S.P.p y * a n y| + 1 * |S.P.p y * b n y| :=
          add_le_add (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _))
      _ = |S.P.p y * a n y| + |S.P.p y * b n y| := by ring
  -- Helper: finite sum of `MemLp 2` functions is `MemLp 2`
  have hmemLp_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ n ∈ s, MemLp (f n) 2 μE) → MemLp (fun y => ∑ n ∈ s, f n y) 2 μE := by
    intro s f hf
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
    | cons m s' hm ih =>
      have hfn : (fun y => ∑ n ∈ Finset.cons m s' hm, f n y) = fun y => f m y + ∑ n ∈ s', f n y := by
        ext y; exact Finset.sum_cons hm
      rw [hfn]
      exact (hf m (Finset.mem_cons_self m s')).add (ih fun n hn => hf n (Finset.mem_cons_of_mem hn))
  have hmode_dom : ∀ n ∈ Finset.Icc 1 M, MemLp (fun y => |S.P.p y * a n y| + |S.P.p y * b n y|) 2 μE := by
    intro n hn
    have h1 : MemLp (fun y => |S.P.p y * a n y|) 2 μE := by simpa [Real.norm_eq_abs] using (hmul_p (ha n hn)).norm
    have h2 : MemLp (fun y => |S.P.p y * b n y|) 2 μE := by simpa [Real.norm_eq_abs] using (hmul_p (hb n hn)).norm
    exact h1.add h2
  -- Finite-sum linearity of `Tcut ϱ d lam S.P 0` over any `s ⊆ Icc 1 M`
  have hTcut_sum : ∀ (s : Finset ℕ), s ⊆ Finset.Icc 1 M → ∀ d > 0, ∀ x : ℝ,
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => ∑ n ∈ s, Qn n r) (x, q.2) =
        ∑ n ∈ s, Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (x, q.2) := by
    intro s hs d hd x
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      unfold Tcut; simp
    | cons m s' hm ih =>
      have hm_mem : m ∈ Finset.Icc 1 M := hs (Finset.mem_cons_self m s')
      have hs'_sub : s' ⊆ Finset.Icc 1 M := fun k hk => hs (Finset.mem_cons_of_mem hk)
      have hfn : (fun r => ∑ n ∈ Finset.cons m s' hm, Qn n r) =
          fun r => Qn m r + ∑ n ∈ s', Qn n r := by ext r; exact Finset.sum_cons hm
      rw [hfn, Finset.sum_cons hm]
      have hs'_m : AEStronglyMeasurable (fun r => ∑ n ∈ s', Qn n r) (volume.prod μE) :=
        Finset.aestronglyMeasurable_fun_sum s' fun n hn => hQn_m n (hs'_sub hn)
      have hs'_dom : MemLp (fun y => ∑ n ∈ s', (|S.P.p y * a n y| + |S.P.p y * b n y|)) 2 μE :=
        hmemLp_sum s' _ fun n hn => hmode_dom n (hs'_sub hn)
      have hs'_bd : ∀ x' y', |∑ n ∈ s', Qn n (x', y')| ≤
          ∑ n ∈ s', (|S.P.p y' * a n y'| + |S.P.p y' * b n y'|) := fun x' y' =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => hQn_bd n (hs'_sub hn) x' y')
      rw [Tcut_flat_add ϱ hS.strip hd hlam (hQn_m m hm_mem) hs'_m (hmode_dom m hm_mem) hs'_dom
        (hQn_bd m hm_mem) hs'_bd x hq, ih hs'_sub]
  -- Add mode `0`
  have hTcut_all : ∀ d > 0, ∀ x : ℝ,
      Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) (x, q.2) =
        Tcut ϱ d lam S.P (fun _ => 0) Q0 (x, q.2) +
          ∑ n ∈ Finset.Icc 1 M, Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (x, q.2) := by
    intro d hd x
    rw [hpZ_eq]
    have hsum_m : AEStronglyMeasurable (fun r => ∑ n ∈ Finset.Icc 1 M, Qn n r) (volume.prod μE) :=
      Finset.aestronglyMeasurable_fun_sum _ fun n hn => hQn_m n hn
    have hsum_dom : MemLp (fun y => ∑ n ∈ Finset.Icc 1 M, (|S.P.p y * a n y| + |S.P.p y * b n y|)) 2 μE :=
      hmemLp_sum _ _ hmode_dom
    have hsum_bd : ∀ x' y', |∑ n ∈ Finset.Icc 1 M, Qn n (x', y')| ≤
        ∑ n ∈ Finset.Icc 1 M, (|S.P.p y' * a n y'| + |S.P.p y' * b n y'|) := fun x' y' =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => hQn_bd n hn x' y')
    have hQ0_dom : MemLp (fun y => |S.P.p y * a₀ y|) 2 μE := by
      simpa [Real.norm_eq_abs] using (hmul_p ha₀).norm
    rw [Tcut_flat_add ϱ hS.strip hd hlam hQ0_m hsum_m hQ0_dom hsum_dom
      (fun _ _ => le_rfl) hsum_bd x hq, hTcut_sum (Finset.Icc 1 M) Subset.rfl d hd x]
  -- Step 4: Differentiate in `x` at `q.1` and take `d → ∞`
  have hQ0_const : ∀ d : ℝ, ∀ x : ℝ,
      Tcut ϱ d lam S.P (fun _ => 0) Q0 (x, q.2) = Tcut ϱ d lam S.P (fun _ => 0) Q0 (0, q.2) := by
    intro d x; unfold Tcut; simp only [add_zero, sub_zero]
    have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x' : ℝ => ∫ y' in S.P.E, Gcut ϱ d ((x - x') / lam, q.2 - y') * Q0 (x', y') / lam) x
    rw [← hsh]; congr 1; ext x'; congr 1; ext y'
    simp only [Q0]; rw [show x - (x' + x) = 0 - x' by ring]
  have hmode_tend : ∀ n ∈ Finset.Icc 1 M,
      (∀ d > 0, DifferentiableAt ℝ (fun t => Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2)) q.1) ∧
      Tendsto (fun d : ℝ => deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2)) q.1)
        atTop (𝓝 (-(((n : ℝ) / N) * sin (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * a n y'))) +
          ((n : ℝ) / N) * cos (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * b n y')))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hkn : 0 < (n : ℝ) / N := div_pos (Nat.cast_pos.2 (by omega)) hNpos
    exact Tcut_flat_trig_real_deriv_tendsto ϱ hS.strip hlam hkn (hmul_p (ha n hn)) (hmul_p (hb n hn)) q.1 hq
  have hderiv_all : ∀ d > 0,
      deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) (t, q.2)) q.1 =
        ∑ n ∈ Finset.Icc 1 M, deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2)) q.1 := by
    intro d hd
    have hfn : (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) (t, q.2)) =
        fun t => Tcut ϱ d lam S.P (fun _ => 0) Q0 (0, q.2) +
          ∑ n ∈ Finset.Icc 1 M, Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2) := by
      ext t; rw [hTcut_all d hd t, hQ0_const d t]
    rw [hfn]
    have hsum_hd : HasDerivAt (fun t => ∑ n ∈ Finset.Icc 1 M, Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2))
        (∑ n ∈ Finset.Icc 1 M, deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2)) q.1) q.1 :=
      HasDerivAt.fun_sum fun n hn => ((hmode_tend n hn).1 d hd).hasDerivAt
    exact (hsum_hd.const_add _).deriv
  have hdxT_lim : Tendsto (fun d : ℝ =>
        deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) (t, q.2)) q.1)
      atTop (𝓝 (∑ n ∈ Finset.Icc 1 M,
        (-(((n : ℝ) / N) * sin (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * a n y'))) +
          ((n : ℝ) / N) * cos (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * b n y'))))) := by
    have htend_sum : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (L : ℕ → ℝ),
        (∀ n ∈ s, Tendsto (F n) atTop (𝓝 (L n))) →
        Tendsto (fun d => ∑ n ∈ s, F n d) atTop (𝓝 (∑ n ∈ s, L n)) := by
      intro s F L hFL
      induction s using Finset.cons_induction with
      | empty => simp
      | cons m s' hm ih =>
        have hfn : (fun d => ∑ n ∈ Finset.cons m s' hm, F n d) = fun d => F m d + ∑ n ∈ s', F n d := by
          ext d; exact Finset.sum_cons hm
        rw [hfn, Finset.sum_cons hm]
        exact (hFL m (Finset.mem_cons_self m s')).add (ih fun n hn => hFL n (Finset.mem_cons_of_mem hn))
    have hsum_lim := htend_sum (Finset.Icc 1 M)
      (fun n d => deriv (fun t => Tcut ϱ d lam S.P (fun _ => 0) (Qn n) (t, q.2)) q.1) _
      fun n hn => (hmode_tend n hn).2
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (hderiv_all d hd).symm
  have hdxT_eq : dxT ϱ none lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) q =
      ∑ n ∈ Finset.Icc 1 M,
        (-(((n : ℝ) / N) * sin (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * a n y'))) +
          ((n : ℝ) / N) * cos (((n : ℝ) / N) * q.1) *
            (∫ y' in S.P.E, gker (((n : ℝ) / N) * lam) (q.2 - y') * (S.P.p y' * b n y'))) :=
    hdxT_lim.limUnder_eq
  -- Step 5: Assemble `flatL`
  unfold flatL linF
  have hdiv0 : divΦ lam (fun _ => 0) (q.1, q.2 + (0 : ℝ)) = 0 := by
    unfold divΦ; rw [fderiv_const_apply]; simp
  change -(lam * deriv (fun x => graphAZ ϱ none S.P lam B (fun _ => 0) (fun _ => 0) (x, q.2) * Z (x, q.2)) q.1) +
    lam * dxT ϱ none lam S.P (fun _ => 0) (fun r => S.P.p r.2 * Z r) q +
    divΦ lam (fun _ => 0) (q.1, q.2 + (0 : ℝ)) * Z q = _
  rw [hdiv0, zero_mul, add_zero, hterm1, hdxT_eq]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have harg1 : (n : ℝ) / N * q.1 = (n : ℝ) * q.1 / N := by ring
  have harg2 : (n : ℝ) / N * lam = lam * (n : ℝ) / N := by ring
  rw [harg1, harg2]
  ring

/-! ### Part 3: Parseval/Bessel vertical weak-`H^m(E)` bound on Fourier modes from `HmLe` -/

/-- Exact Parseval/Bessel duality bound: if `HmLe N P m f A` (`N ≥ 1`, `A ≥ 0`, `f` continuous on
`ℝ × P.E` and `2πN`-periodic), then for ANY derivative order `j ≤ m` and ANY finite family of
smooth compactly-supported vertical test functions `φ₀, φ_n, ψ_n` on `P.E`,
`|2πN ∫_E a₀ ∂_y^j φ₀ + πN ∑_{n=1}^M (∫_E a_n ∂_y^j φ_n + ∫_E b_n ∂_y^j ψ_n)| ≤
  A * √(2πN ∫_E φ₀² + πN ∑_{n=1}^M (∫_E φ_n² + ∫_E ψ_n²))`. -/
theorem mode_bessel_duality_bound {N M m j : ℕ} (hN : 1 ≤ N) (hjm : j ≤ m)
    {P : Profile} (hP : P.IsStrip) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_cont : ContinuousOn f (univ ×ˢ P.E))
    (hf_hm : HmLe (N : ℝ) P m f A)
    (φ₀ : ℝ → ℝ) (φ ψ : ℕ → ℝ → ℝ)
    (hφ₀_cd : ContDiff ℝ ∞ φ₀) (hφ_cd : ∀ n ∈ Finset.Icc 1 M, ContDiff ℝ ∞ (φ n))
    (hψ_cd : ∀ n ∈ Finset.Icc 1 M, ContDiff ℝ ∞ (ψ n))
    {δ : ℝ} (hδ : 0 < δ)
    (hφ₀_supp : ∀ y : ℝ, (|y| ≤ P.lo + δ ∨ P.hi - δ ≤ |y|) → φ₀ y = 0)
    (hφ_supp : ∀ n ∈ Finset.Icc 1 M, ∀ y : ℝ, (|y| ≤ P.lo + δ ∨ P.hi - δ ≤ |y|) → φ n y = 0)
    (hψ_supp : ∀ n ∈ Finset.Icc 1 M, ∀ y : ℝ, (|y| ≤ P.lo + δ ∨ P.hi - δ ≤ |y|) → ψ n y = 0) :
    |(2 * π * N) * (∫ y in P.E, ((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) *
        iteratedDeriv j φ₀ y) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M,
        ((∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
            iteratedDeriv j (φ n) y) +
         (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (ψ n) y))| ≤
      A * √((2 * π * N) * (∫ y in P.E, φ₀ y ^ 2) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φ n y ^ 2) + (∫ y in P.E, ψ n y ^ 2))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = symE P.lo P.hi := rfl
  have hE_fin : volume P.E < ⊤ :=
    (measure_mono (fun t (ht : t ∈ P.E) => abs_le.1 ht.2)).trans_lt measure_Icc_lt_top
  have : IsFiniteMeasure (volume.restrict P.E) := ⟨by simpa using hE_fin⟩
  -- Build the composite test function `Ψ(x, y) = φ₀(y) + ∑_{n=1}^M (φ_n(y) cos(nx/N) + ψ_n(y) sin(nx/N))`
  let Ψ : ℝ × ℝ → ℝ := fun q =>
    φ₀ q.2 + ∑ n ∈ Finset.Icc 1 M,
      (φ n q.2 * cos ((n : ℝ) * q.1 / N) + ψ n q.2 * sin ((n : ℝ) * q.1 / N))
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    have h0 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => φ₀ q.2) := hφ₀_cd.comp contDiff_snd
    have hterm : ∀ n ∈ Finset.Icc 1 M, ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
        φ n q.2 * cos ((n : ℝ) * q.1 / N) + ψ n q.2 * sin ((n : ℝ) * q.1 / N)) := fun n hn => by
      have harg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) :=
        (contDiff_const.mul contDiff_fst).div_const (N : ℝ)
      exact (((hφ_cd n hn).comp contDiff_snd).mul (Real.contDiff_cos.comp harg)).add
        (((hψ_cd n hn).comp contDiff_snd).mul (Real.contDiff_sin.comp harg))
    have hsum : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∑ n ∈ Finset.Icc 1 M,
        (φ n q.2 * cos ((n : ℝ) * q.1 / N) + ψ n q.2 * sin ((n : ℝ) * q.1 / N))) :=
      ContDiff.sum hterm
    exact h0.add hsum
  have hΨ_per : PerX (N : ℝ) Ψ := fun q => by
    dsimp only [Ψ]
    apply congrArg (φ₀ q.2 + ·)
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : (n : ℝ) * (q.1 + 2 * π * N) / N = (n : ℝ) * q.1 / N + (n : ℝ) * (2 * π) := by
      field_simp [hNpos.ne']
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hΨ_supp : ∀ q : ℝ × ℝ, (|q.2| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2|) → Ψ q = 0 := fun q hq => by
    dsimp only [Ψ]
    rw [hφ₀_supp q.2 hq, zero_add]
    exact Finset.sum_eq_zero fun n hn => by
      rw [hφ_supp n hn q.2 hq, hψ_supp n hn q.2 hq, zero_mul, zero_mul, add_zero]
  have hΨ_test : IsTest (N : ℝ) P Ψ := ⟨hΨ_cd, hΨ_per, δ, hδ, hΨ_supp⟩
  -- Compute `dxy 0 j Ψ (x, y) = iteratedDeriv j φ₀ y + ∑_{n=1}^M (iteratedDeriv j (φ n) y cos + iteratedDeriv j (ψ n) y sin)`
  have hdxy_Ψ : ∀ q : ℝ × ℝ, dxy 0 j Ψ q =
      iteratedDeriv j φ₀ q.2 + ∑ n ∈ Finset.Icc 1 M,
        (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
         iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)) := by
    intro q
    have hdxy_eq : ∀ k : ℕ, ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
        ∀ p : ℝ × ℝ, dxy 0 k f p = iteratedDeriv k (fun y => f (p.1, y)) p.2 := by
      intro k
      induction k with
      | zero =>
        intro f _ p
        change dxyRaw 0 0 f p = iteratedDeriv 0 (fun y => f (p.1, y)) p.2
        rw [dxyRaw_zero_zero, iteratedDeriv_zero]
      | succ k ih =>
        intro f hf p
        have h1 : dxyRaw 0 (k + 1) f p = dxyRaw 0 k (fun r => deriv (fun y => f (r.1, y)) r.2) p :=
          dxyRaw_succ_y 0 k hf p
        have hdy_cd : ContDiff ℝ ∞ (fun r : ℝ × ℝ => deriv (fun y => f (r.1, y)) r.2) := by
          have heq : (fun r : ℝ × ℝ => deriv (fun y => f (r.1, y)) r.2) =
              fun r => fderiv ℝ f r (0, 1) := by
            ext r
            have hd : HasDerivAt (fun y => f (r.1, y)) (fderiv ℝ f r (0, 1)) r.2 := by
              have hfd := (hf.differentiable (by simp) r).hasFDerivAt
              have hcurve : HasDerivAt (fun y : ℝ => (r.1, y)) (0, 1) r.2 :=
                (hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id r.2)
              exact hfd.comp_hasDerivAt r.2 hcurve
            exact hd.deriv
          rw [heq]
          have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ f) :=
            contDiff_infty.2 fun n =>
              (contDiff_succ_iff_fderiv.1 (hf.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))).2.2
          exact hfd_cd.clm_apply contDiff_const
        change dxyRaw 0 (k + 1) f p = _
        rw [h1, iteratedDeriv_succ']
        exact ih _ hdy_cd p
    rw [hdxy_eq j Ψ hΨ_cd q]
    have hcd_y : ∀ k y,
        iteratedDeriv k (fun y' => Ψ (q.1, y')) y =
          iteratedDeriv k φ₀ y + ∑ n ∈ Finset.Icc 1 M,
            (iteratedDeriv k (φ n) y * cos ((n : ℝ) * q.1 / N) +
             iteratedDeriv k (ψ n) y * sin ((n : ℝ) * q.1 / N)) := by
      intro k
      induction k with
      | zero => intro y; simp [Ψ, iteratedDeriv_zero]
      | succ k ihk =>
        intro y
        rw [iteratedDeriv_succ]
        have hfun : iteratedDeriv k (fun y' => Ψ (q.1, y')) =
            fun y' => iteratedDeriv k φ₀ y' + ∑ n ∈ Finset.Icc 1 M,
              (iteratedDeriv k (φ n) y' * cos ((n : ℝ) * q.1 / N) +
               iteratedDeriv k (ψ n) y' * sin ((n : ℝ) * q.1 / N)) := funext ihk
        rw [hfun]
        have hd0 : HasDerivAt (iteratedDeriv k φ₀) (iteratedDeriv (k + 1) φ₀ y) y := by
          rw [iteratedDeriv_succ]
          exact ((contDiff_infty_iteratedDeriv hφ₀_cd k).differentiable (by simp) y).hasDerivAt
        have hdn : ∀ n ∈ Finset.Icc 1 M,
            HasDerivAt (fun y' => iteratedDeriv k (φ n) y' * cos ((n : ℝ) * q.1 / N) +
              iteratedDeriv k (ψ n) y' * sin ((n : ℝ) * q.1 / N))
              (iteratedDeriv (k + 1) (φ n) y * cos ((n : ℝ) * q.1 / N) +
               iteratedDeriv (k + 1) (ψ n) y * sin ((n : ℝ) * q.1 / N)) y := by
          intro n hn
          have h1 : HasDerivAt (iteratedDeriv k (φ n)) (iteratedDeriv (k + 1) (φ n) y) y := by
            rw [iteratedDeriv_succ]
            exact ((contDiff_infty_iteratedDeriv (hφ_cd n hn) k).differentiable (by simp) y).hasDerivAt
          have h2 : HasDerivAt (iteratedDeriv k (ψ n)) (iteratedDeriv (k + 1) (ψ n) y) y := by
            rw [iteratedDeriv_succ]
            exact ((contDiff_infty_iteratedDeriv (hψ_cd n hn) k).differentiable (by simp) y).hasDerivAt
          exact (h1.mul_const _).add (h2.mul_const _)
        exact (hd0.add (HasDerivAt.fun_sum hdn)).deriv
    exact hcd_y j q.2
  -- Helper: any continuous function on `ℝ × P.E` is integrable on `cylMeasure N P`
  have hfin_cyl : cylMeasure (N : ℝ) P univ < ⊤ := by
    unfold cylMeasure
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top hE_fin
  have : IsFiniteMeasure (cylMeasure (N : ℝ) P) := ⟨hfin_cyl⟩
  have hint_cont_cyl : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g (univ ×ˢ P.E) →
      Integrable g (cylMeasure (N : ℝ) P) := by
    intro g hg
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := by
      have hE_comp : IsCompact P.E := by
        rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
      exact isCompact_Icc.prod hE_comp
    obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn
      (hg.mono fun p hp => ⟨trivial, hp.2⟩)
    have hmeas_cyl : AEStronglyMeasurable g (cylMeasure (N : ℝ) P) := by
      have hset : MeasurableSet ((univ : Set ℝ) ×ˢ P.E) := MeasurableSet.univ.prod (WaveCosine.measurableSet_profile_E hlo)
      have hsm := hg.aestronglyMeasurable (μ := volume) hset
      refine hsm.mono_measure ?_
      unfold cylMeasure
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
      exact Measure.restrict_mono (Set.prod_mono (subset_univ _) Subset.rfl) le_rfl
    refine (integrable_const Cg).mono' hmeas_cyl ?_
    have hmem : ∀ᵐ q ∂(cylMeasure (N : ℝ) P), q ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := by
      unfold cylMeasure
      change ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * N))).prod (volume.restrict P.E)),
        q.1 ∈ Icc (0 : ℝ) (2 * π * N) ∧ q.2 ∈ P.E
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (WaveCosine.measurableSet_profile_E hlo))]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      filter_upwards [ae_restrict_mem (WaveCosine.measurableSet_profile_E hlo)] with y hy
      exact ⟨⟨hx.1.le, hx.2⟩, hy⟩
    filter_upwards [hmem] with q hq
    exact hCg q hq
  have hint_cont_E : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g P.E volume := fun g hg => by
    have hE_comp : IsCompact P.E := by
      rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
    exact hg.continuousOn.integrableOn_compact hE_comp
  -- Compute `∫ Ψ² ∂(cylMeasure N P)` by Fubini + horizontal orthogonality (`TrigOrtho`)
  set S_norm : ℝ := (2 * π * N) * (∫ y in P.E, φ₀ y ^ 2) +
    (π * N) * ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φ n y ^ 2) + (∫ y in P.E, ψ n y ^ 2))
  have hS_norm_eq : ∫ q, Ψ q ^ 2 ∂(cylMeasure (N : ℝ) P) = S_norm := by
    have hint_sq : Integrable (fun q => Ψ q ^ 2) (cylMeasure (N : ℝ) P) :=
      hint_cont_cyl _ (hΨ_cd.continuous.pow 2).continuousOn
    unfold cylMeasure
    rw [MeasureTheory.integral_prod_symm _ hint_sq]
    have hinner_x : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), Ψ (x, y) ^ 2) =
        (2 * π * N) * φ₀ y ^ 2 + (π * N) * ∑ n ∈ Finset.Icc 1 M, (φ n y ^ 2 + ψ n y ^ 2) := by
      intro y
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      let Sx : ℝ → ℝ := fun x => ∑ n ∈ Finset.Icc 1 M,
        (φ n y * cos ((n : ℝ) * x / N) + ψ n y * sin ((n : ℝ) * x / N))
      have hexp : (fun x => Ψ (x, y) ^ 2) =
          fun x => (φ₀ y ^ 2 + 2 * φ₀ y * Sx x) + Sx x ^ 2 := by
        ext x; dsimp only [Ψ, Sx]; ring
      have hSx_cont : Continuous Sx := continuous_fun_sum _ _ fun n _ =>
        (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).add
          (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))))
      have hi1 : IntervalIntegrable (fun x => φ₀ y ^ 2 + 2 * φ₀ y * Sx x) volume 0 (2 * π * N) :=
        (continuous_const.add (continuous_const.mul hSx_cont)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => Sx x ^ 2) volume 0 (2 * π * N) :=
        (hSx_cont.pow 2).intervalIntegrable _ _
      have hi1a : IntervalIntegrable (fun _ : ℝ => φ₀ y ^ 2) volume 0 (2 * π * N) :=
        continuous_const.intervalIntegrable _ _
      have hi1b : IntervalIntegrable (fun x => 2 * φ₀ y * Sx x) volume 0 (2 * π * N) :=
        (continuous_const.mul hSx_cont).intervalIntegrable _ _
      rw [hexp, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi1a hi1b,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      have hSx_zero : ∫ x in (0 : ℝ)..(2 * π * N), Sx x = 0 := by
        dsimp only [Sx]
        rw [intervalIntegral_fun_sum (Finset.Icc 1 M)
          (fun n x => φ n y * cos ((n : ℝ) * x / N) + ψ n y * sin ((n : ℝ) * x / N)) fun n _ =>
          ((continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).add
            (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))))).intervalIntegrable _ _]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hc_int : IntervalIntegrable (fun x => φ n y * cos ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
          (continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).intervalIntegrable _ _
        have hs_int : IntervalIntegrable (fun x => ψ n y * sin ((n : ℝ) * x / N)) volume 0 (2 * π * N) :=
          (continuous_const.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hc_int hs_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hc0 : ∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N) = 0 := by
          simpa using integral_cos_int_div N hN (n : ℤ) (by omega)
        have hs0 : ∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N) = 0 := by
          simpa using integral_sin_int_div N hN (n : ℤ)
        rw [hc0, hs0]; ring
      have hSx_sq : ∫ x in (0 : ℝ)..(2 * π * N), Sx x ^ 2 =
          π * N * ∑ n ∈ Finset.Icc 1 M, (φ n y ^ 2 + ψ n y ^ 2) :=
        integral_sq_trigSum N hN (Finset.Icc 1 M) (fun n hn => (Finset.mem_Icc.1 hn).1) (fun n => φ n y) (fun n => ψ n y)
      rw [hSx_zero, hSx_sq]; ring
    simp_rw [hinner_x]
    have h0_int : IntegrableOn (fun y => (2 * π * N) * φ₀ y ^ 2) P.E volume :=
      (hint_cont_E _ (hφ₀_cd.continuous.pow 2)).const_mul _
    have hn_int : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y => φ n y ^ 2 + ψ n y ^ 2) P.E volume := fun n hn =>
      (hint_cont_E _ ((hφ_cd n hn).continuous.pow 2)).add (hint_cont_E _ ((hψ_cd n hn).continuous.pow 2))
    rw [integral_add h0_int ((integrable_fun_sum _ _ hn_int).const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_sum _ _ hn_int]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun n hn =>
      integral_add (hint_cont_E _ ((hφ_cd n hn).continuous.pow 2))
        (hint_cont_E _ ((hψ_cd n hn).continuous.pow 2))
  have hS_nn : 0 ≤ S_norm := by
    rw [← hS_norm_eq]; exact integral_nonneg fun _ => sq_nonneg _
  -- Compute `∫ f * dxy 0 j Ψ ∂(cylMeasure N P)` by Fubini
  have hdxy_cont : Continuous (dxy 0 j Ψ) := by
    have hfun : dxy 0 j Ψ = fun q =>
        iteratedDeriv j φ₀ q.2 + ∑ n ∈ Finset.Icc 1 M,
          (iteratedDeriv j (φ n) q.2 * cos ((n : ℝ) * q.1 / N) +
           iteratedDeriv j (ψ n) q.2 * sin ((n : ℝ) * q.1 / N)) := funext hdxy_Ψ
    rw [hfun]
    exact ((contDiff_infty_iteratedDeriv hφ₀_cd j).continuous.comp continuous_snd).add
      (continuous_fun_sum _ _ fun n hn =>
        (((contDiff_infty_iteratedDeriv (hφ_cd n hn) j).continuous.comp continuous_snd).mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ)))).add
        (((contDiff_infty_iteratedDeriv (hψ_cd n hn) j).continuous.comp continuous_snd).mul
          (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ)))))
  have hpair_eq : ∫ q, f q * dxy 0 j Ψ q ∂(cylMeasure (N : ℝ) P) =
      (2 * π * N) * (∫ y in P.E, ((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) *
        iteratedDeriv j φ₀ y) +
      (π * N) * ∑ n ∈ Finset.Icc 1 M,
        ((∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
            iteratedDeriv j (φ n) y) +
         (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (ψ n) y)) := by
    have hint_fd : Integrable (fun q => f q * dxy 0 j Ψ q) (cylMeasure (N : ℝ) P) :=
      hint_cont_cyl _ (hf_cont.mul hdxy_cont.continuousOn)
    unfold cylMeasure
    rw [MeasureTheory.integral_prod_symm _ hint_fd]
    have hinner_f : ∀ y ∈ P.E, (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * dxy 0 j Ψ (x, y)) =
        (2 * π * N) * (((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) * iteratedDeriv j φ₀ y) +
        (π * N) * ∑ n ∈ Finset.Icc 1 M,
          ((((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
              iteratedDeriv j (φ n) y) +
           (((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
              iteratedDeriv j (ψ n) y)) := by
      intro y hy
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      have hfy_cont : Continuous (fun x => f (x, y)) :=
        hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩
      have hexp : (fun x => f (x, y) * dxy 0 j Ψ (x, y)) =
          fun x => f (x, y) * iteratedDeriv j φ₀ y +
            ∑ n ∈ Finset.Icc 1 M,
              (f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
               f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y) := by
        ext x; rw [hdxy_Ψ (x, y), mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun n _ => by ring
      have hsum_cont : Continuous (fun x => ∑ n ∈ Finset.Icc 1 M,
          (f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
           f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y)) :=
        continuous_fun_sum _ _ fun n _ =>
          ((hfy_cont.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
            continuous_const).add
          ((hfy_cont.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
            continuous_const)
      have hhi0 : IntervalIntegrable (fun x => f (x, y) * iteratedDeriv j φ₀ y) volume 0 (2 * π * N) :=
        (hfy_cont.mul continuous_const).intervalIntegrable _ _
      have hhis : IntervalIntegrable (fun x => ∑ n ∈ Finset.Icc 1 M,
          (f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
           f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y)) volume 0 (2 * π * N) :=
        hsum_cont.intervalIntegrable _ _
      rw [hexp, intervalIntegral.integral_add hhi0 hhis,
        intervalIntegral.integral_mul_const,
        intervalIntegral_fun_sum (Finset.Icc 1 M)
          (fun n x => f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y +
            f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y) fun n _ =>
          (((hfy_cont.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
              continuous_const).add
            ((hfy_cont.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
              continuous_const)).intervalIntegrable _ _]
      have h2pi_ne : (2 * π * N : ℝ) ≠ 0 := by positivity
      have hpi_ne : (π * N : ℝ) ≠ 0 := by positivity
      have h0 : (∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) * iteratedDeriv j φ₀ y =
          (2 * π * N) * (((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) * iteratedDeriv j φ₀ y) := by
        field_simp [h2pi_ne]
      rw [h0, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => ?_
      have hnic : IntervalIntegrable (fun x => f (x, y) * cos ((n : ℝ) * x / N) * iteratedDeriv j (φ n) y)
          volume 0 (2 * π * N) :=
        ((hfy_cont.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
          continuous_const).intervalIntegrable _ _
      have hnis : IntervalIntegrable (fun x => f (x, y) * sin ((n : ℝ) * x / N) * iteratedDeriv j (ψ n) y)
          volume 0 (2 * π * N) :=
        ((hfy_cont.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))).mul
          continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hnic hnis,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
      field_simp [hpi_ne]
    rw [MeasureTheory.setIntegral_congr_fun (WaveCosine.measurableSet_profile_E hlo) hinner_f]
    -- Helper: `y ↦ (∫ x in 0..(2πN), f (x, y) * w x) * v y` is integrable on `P.E`
    have hint_mode_E : ∀ (w : ℝ → ℝ) (v : ℝ → ℝ), Continuous w → Continuous v →
        IntegrableOn (fun y => (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * w x) * v y) P.E volume := by
      intro w v hw hv
      have hE_comp : IsCompact P.E := by
        rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
      have hcomp_prod : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) := isCompact_Icc.prod hE_comp
      have hsub_prod : Icc (0 : ℝ) (2 * π * N) ×ˢ P.E ⊆ univ ×ˢ P.E := fun p hp => ⟨trivial, hp.2⟩
      have hfw_cont : ContinuousOn (fun p : ℝ × ℝ => f p * w p.1) (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
        (hf_cont.mono hsub_prod).mul (hw.comp continuous_fst).continuousOn
      obtain ⟨Mf, hMf⟩ := hcomp_prod.exists_bound_of_continuousOn hfw_cont
      obtain ⟨Mv, hMv⟩ := hE_comp.exists_bound_of_continuousOn hv.continuousOn
      have hmeas_int : AEStronglyMeasurable
          (fun y => ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * w x) (volume.restrict P.E) := by
        have hfw : Integrable (fun q => f q * w q.1) (cylMeasure (N : ℝ) P) :=
          hint_cont_cyl _ (hf_cont.mul (hw.comp continuous_fst).continuousOn)
        have hswap : AEStronglyMeasurable (fun q : ℝ × ℝ => f (q.2, q.1) * w q.2)
            ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * N)))) := by
          have h1 := hfw.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_swap (μ := volume.restrict P.E)
              (ν := volume.restrict (Ioc (0 : ℝ) (2 * π * N)))).quasiMeasurePreserving
          exact h1
        exact hswap.integral_prod_right'
      have heq_int : (fun y => (∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * w x) * v y) =
          fun y => (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * w x) * v y := by
        ext y; rw [intervalIntegral.integral_of_le (by positivity)]
      rw [heq_int]
      refine (integrable_const ((max Mf 0 * (2 * π * N)) * max Mv 0)).mono'
        (hmeas_int.mul hv.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (WaveCosine.measurableSet_profile_E hlo)] with y hy
      rw [norm_mul]
      have h1 : ‖∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * w x‖ ≤ max Mf 0 * (2 * π * N) := by
        calc ‖∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * w x‖
            ≤ ∫ x in Ioc (0 : ℝ) (2 * π * N), ‖f (x, y) * w x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioc (0 : ℝ) (2 * π * N), max Mf 0 := by
              have hfy : ContinuousOn (fun x => f (x, y) * w x) (Icc 0 (2 * π * N)) :=
                ((hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul hw).continuousOn
              refine integral_mono_ae (hfy.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self).norm
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              exact (hMf (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩).trans (le_max_left _ _)
          _ = max Mf 0 * (2 * π * N) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero, mul_comm]
      have h2 : ‖v y‖ ≤ max Mv 0 := (hMv y hy).trans (le_max_left _ _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have h0_int : IntegrableOn (fun y =>
        (2 * π * N) * (((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) * iteratedDeriv j φ₀ y)) P.E volume := by
      have h := (hint_mode_E (fun _ => 1) (iteratedDeriv j φ₀) continuous_const
        (contDiff_infty_iteratedDeriv hφ₀_cd j).continuous).const_mul ((2 * π * N) * (2 * π * N)⁻¹)
      refine h.congr (Eventually.of_forall fun y => by simp only [mul_one]; ring)
    have hn_c_int : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
        ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
          iteratedDeriv j (φ n) y) P.E volume := fun n hn => by
      have h := (hint_mode_E (fun x => cos ((n : ℝ) * x / N)) (iteratedDeriv j (φ n))
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))
        (contDiff_infty_iteratedDeriv (hφ_cd n hn) j).continuous).const_mul (π * N)⁻¹
      refine h.congr (Eventually.of_forall fun y => by ring)
    have hn_s_int : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
        ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
          iteratedDeriv j (ψ n) y) P.E volume := fun n hn => by
      have h := (hint_mode_E (fun x => sin ((n : ℝ) * x / N)) (iteratedDeriv j (ψ n))
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ)))
        (contDiff_infty_iteratedDeriv (hψ_cd n hn) j).continuous).const_mul (π * N)⁻¹
      refine h.congr (Eventually.of_forall fun y => by ring)
    have hn_sum_int : ∀ n ∈ Finset.Icc 1 M, IntegrableOn (fun y =>
        ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
          iteratedDeriv j (φ n) y +
        ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
          iteratedDeriv j (ψ n) y) P.E volume := fun n hn =>
      (hn_c_int n hn).add (hn_s_int n hn)
    rw [integral_add h0_int ((integrable_fun_sum _ _ hn_sum_int).const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_sum _ _ hn_sum_int]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun n hn => integral_add (hn_c_int n hn) (hn_s_int n hn)
  -- Extract `weakL2 N P 0 j f ≤ ENNReal.ofReal A` from `hf_hm`
  have hweak_le : weakL2 (N : ℝ) P 0 j f ≤ ENNReal.ofReal A := by
    have hsq : weakL2 (N : ℝ) P 0 j f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
      have hj_mem : j ∈ Finset.range (min m (m - 0) + 1) := by
        rw [Finset.mem_range]; simp only [Nat.sub_zero, min_self]; omega
      have h1 : weakL2 (N : ℝ) P 0 j f ^ 2 ≤
          ∑ l ∈ Finset.range (min m (m - 0) + 1), weakL2 (N : ℝ) P 0 l f ^ 2 :=
        Finset.single_le_sum (f := fun l => weakL2 (N : ℝ) P 0 l f ^ 2) (fun _ _ => bot_le) hj_mem
      have h2 : ∑ l ∈ Finset.range (min m (m - 0) + 1), weakL2 (N : ℝ) P 0 l f ^ 2 ≤
          hmSq (N : ℝ) P m m f :=
        Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (min m (m - i) + 1), weakL2 (N : ℝ) P i l f ^ 2)
          (fun _ _ => bot_le) (Finset.mem_range.2 (Nat.zero_lt_succ m))
      exact (h1.trans h2).trans hf_hm.2
    rw [ENNReal.ofReal_pow hA] at hsq
    have hrp : weakL2 (N : ℝ) P 0 j f ^ (2 : ℝ) ≤ ENNReal.ofReal A ^ (2 : ℝ) := by
      simpa [ENNReal.rpow_two] using hsq
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hrp
  -- Normalize `Ψ` by `(√S_norm)⁻¹` (or `S_norm = 0` gives `0 ≤ 0`)
  by_cases hS0 : S_norm = 0
  · -- If `S_norm = 0`, then `φ₀, φ n, ψ n` vanish on `E°`, hence every `iteratedDeriv j` term vanishes a.e. on `P.E`
    have hvan_open : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → (∫ y in P.E, g y ^ 2) = 0 →
        ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi, iteratedDeriv j g y = 0 := by
      intro g hg h0
      have hzero_ae : (fun y => g y ^ 2) =ᵐ[volume.restrict P.E] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hint_cont_E _ (hg.continuous.pow 2))).1 h0
      have hopen : IsOpen (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := isOpen_Ioo.union isOpen_Ioo
      have hsubE : Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi ⊆ P.E := by
        rw [WaveCosine.profile_E_eq_union hlo]
        exact Set.union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self
      have hzero_on : ∀ y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi, g y = 0 := by
        intro y hy
        by_contra hne
        have hpos : 0 < g y ^ 2 := sq_pos_of_ne_zero hne
        have hU_open : IsOpen ((Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) ∩ {t | 0 < g t ^ 2}) :=
          hopen.inter (isOpen_lt continuous_const (hg.continuous.pow 2))
        have hU_ne : ((Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) ∩ {t | 0 < g t ^ 2}).Nonempty :=
          ⟨y, hy, hpos⟩
        have hU_pos : 0 < volume ((Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) ∩ {t | 0 < g t ^ 2}) :=
          hU_open.measure_pos volume hU_ne
        have hU_zero : volume ((Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) ∩ {t | 0 < g t ^ 2}) = 0 := by
          have hsub1 : (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) ∩ {t | 0 < g t ^ 2} ⊆
              P.E ∩ {t | g t ^ 2 ≠ 0} := fun t ht => ⟨hsubE ht.1, ht.2.ne'⟩
          have hzero1 : volume (P.E ∩ {t | g t ^ 2 ≠ 0}) = 0 := by
            have h1 := ae_iff.1 hzero_ae
            rw [Measure.restrict_apply' (WaveCosine.measurableSet_profile_E hlo)] at h1
            simpa [Set.inter_comm] using h1
          exact measure_mono_null hsub1 hzero1
        exact hU_pos.ne' hU_zero
      intro y hy
      have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hy) hzero_on
      have hder_eq : iteratedDeriv j g y = iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) y :=
        (hev.iteratedDeriv j).self_of_nhds
      rw [hder_eq]
      change iteratedDeriv j (0 : ℝ → ℝ) y = 0
      rw [iteratedDeriv_const_zero]
    have hE_ae : ∀ᵐ y ∂(volume.restrict P.E), y ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi := by
      rw [WaveCosine.profile_E_eq_union hlo]
      have hdiff : ((Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi) \ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)) ⊆
          {-P.hi, -P.lo, P.lo, P.hi} := by
        intro y hy
        rcases hy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_contra hnot
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          exact hy.2 (Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), lt_of_le_of_ne h2 hnot.2.1⟩)
        · by_contra hnot
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          exact hy.2 (Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hnot.2.2.1), lt_of_le_of_ne h2 hnot.2.2.2⟩)
      have hnull : volume ((Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi) \ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)) = 0 :=
        measure_mono_null hdiff (Set.Finite.measure_zero (by simp) volume)
      rw [ae_iff, Measure.restrict_apply' (measurableSet_Icc.union measurableSet_Icc)]
      have hset : {a | a ∉ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi} ∩ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi) =
          (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi) \ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := by
        ext a; simp [and_comm]
      rw [hset]; exact hnull
    have h2pi_pos : (0 : ℝ) < 2 * π * N := by positivity
    have hpi_pos : (0 : ℝ) < π * N := by positivity
    have h0_nn : 0 ≤ (2 * π * N) * ∫ y in P.E, φ₀ y ^ 2 :=
      mul_nonneg h2pi_pos.le (integral_nonneg fun _ => sq_nonneg _)
    have hsum_nn : 0 ≤ (π * N) * ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φ n y ^ 2) + (∫ y in P.E, ψ n y ^ 2)) :=
      mul_nonneg hpi_pos.le (Finset.sum_nonneg fun _ _ =>
        add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    have hφ₀_int0 : ∫ y in P.E, φ₀ y ^ 2 = 0 := by
      have : (2 * π * N) * ∫ y in P.E, φ₀ y ^ 2 = 0 := by dsimp only [S_norm] at hS0; linarith
      exact (mul_eq_zero.1 this).resolve_left h2pi_pos.ne'
    have hsum_int0 : ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φ n y ^ 2) + (∫ y in P.E, ψ n y ^ 2)) = 0 := by
      have : (π * N) * ∑ n ∈ Finset.Icc 1 M, ((∫ y in P.E, φ n y ^ 2) + (∫ y in P.E, ψ n y ^ 2)) = 0 := by
        dsimp only [S_norm] at hS0; linarith
      exact (mul_eq_zero.1 this).resolve_left hpi_pos.ne'
    have hterm_int0 : ∀ n ∈ Finset.Icc 1 M, (∫ y in P.E, φ n y ^ 2) = 0 ∧ (∫ y in P.E, ψ n y ^ 2) = 0 := by
      intro n hn
      have hpair0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))).1 hsum_int0 n hn
      exact ⟨by linarith [integral_nonneg (μ := volume.restrict P.E) fun y => sq_nonneg (φ n y),
                          integral_nonneg (μ := volume.restrict P.E) fun y => sq_nonneg (ψ n y)],
             by linarith [integral_nonneg (μ := volume.restrict P.E) fun y => sq_nonneg (φ n y),
                          integral_nonneg (μ := volume.restrict P.E) fun y => sq_nonneg (ψ n y)]⟩
    have hI0 : (∫ y in P.E, ((2 * π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) *
        iteratedDeriv j φ₀ y) = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [hE_ae] with y hy
        rw [hvan_open φ₀ hφ₀_cd hφ₀_int0 y hy, mul_zero]; rfl)
    have hIn : ∀ n ∈ Finset.Icc 1 M,
        (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
            iteratedDeriv j (φ n) y) +
        (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (ψ n) y) = 0 := by
      intro n hn
      have h1 : (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos ((n : ℝ) * x / N)) *
          iteratedDeriv j (φ n) y) = 0 :=
        integral_eq_zero_of_ae (by
          filter_upwards [hE_ae] with y hy
          rw [hvan_open (φ n) (hφ_cd n hn) (hterm_int0 n hn).1 y hy, mul_zero]; rfl)
      have h2 : (∫ y in P.E, ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin ((n : ℝ) * x / N)) *
          iteratedDeriv j (ψ n) y) = 0 :=
        integral_eq_zero_of_ae (by
          filter_upwards [hE_ae] with y hy
          rw [hvan_open (ψ n) (hψ_cd n hn) (hterm_int0 n hn).2 y hy, mul_zero]; rfl)
      rw [h1, h2, add_zero]
    rw [hI0, Finset.sum_eq_zero hIn, mul_zero, mul_zero, add_zero, abs_zero]
    exact mul_nonneg hA (sqrt_nonneg _)
  · rw [← hpair_eq]
    have hSpos : 0 < S_norm := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set c : ℝ := (√S_norm)⁻¹
    have hc_pos : 0 < c := inv_pos.2 (sqrt_pos.2 hSpos)
    let Ψ₁ : ℝ × ℝ → ℝ := fun q => c * Ψ q
    have hΨ₁_test : IsTest (N : ℝ) P Ψ₁ :=
      ⟨contDiff_const.mul hΨ_cd, fun q => by dsimp only [Ψ₁]; rw [hΨ_per q],
       δ, hδ, fun q hq => by dsimp only [Ψ₁]; rw [hΨ_supp q hq, mul_zero]⟩
    have hΨ₁_norm : ∫ q, Ψ₁ q ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ 1 := by
      have h1 : (fun q => Ψ₁ q ^ 2) = fun q => c ^ 2 * Ψ q ^ 2 := by ext q; dsimp only [Ψ₁]; ring
      rw [h1, integral_const_mul, hS_norm_eq]
      have hcsq : c ^ 2 * S_norm = 1 := by
        dsimp only [c]; rw [inv_pow, sq_sqrt hS_nn, inv_mul_cancel₀ hSpos.ne']
      exact hcsq.le
    have hle : ENNReal.ofReal |∫ q, f q * dxy 0 j Ψ₁ q ∂(cylMeasure (N : ℝ) P)| ≤ weakL2 (N : ℝ) P 0 j f :=
      le_iSup_of_le (⟨Ψ₁, hΨ₁_test, hΨ₁_norm⟩ :
        {ψ : ℝ × ℝ → ℝ // IsTest (N : ℝ) P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure (N : ℝ) P) ≤ 1}) le_rfl
    have hleA : ENNReal.ofReal |∫ q, f q * dxy 0 j Ψ₁ q ∂(cylMeasure (N : ℝ) P)| ≤ ENNReal.ofReal A :=
      hle.trans hweak_le
    rw [ENNReal.ofReal_le_ofReal_iff hA] at hleA
    have hdxy_c : ∀ q, dxy 0 j Ψ₁ q = c * dxy 0 j Ψ q := fun q => by
      have h1 : Ψ₁ = c • Ψ := rfl
      unfold dxy
      rw [h1, iteratedFDeriv_const_smul_apply (hΨ_cd.contDiffAt.of_le (by simp))]
      simp [smul_eq_mul]
    have hint_c : (∫ q, f q * dxy 0 j Ψ₁ q ∂(cylMeasure (N : ℝ) P)) =
        c * ∫ q, f q * dxy 0 j Ψ q ∂(cylMeasure (N : ℝ) P) := by
      simp_rw [hdxy_c, ← mul_assoc, mul_comm (f _) c, mul_assoc, integral_const_mul]
    rw [hint_c, abs_mul, abs_of_pos hc_pos] at hleA
    have hmul := mul_le_mul_of_nonneg_left hleA (sqrt_nonneg S_norm)
    have hcan : √S_norm * (c * |∫ q, f q * dxy 0 j Ψ q ∂(cylMeasure (N : ℝ) P)|) =
        |∫ q, f q * dxy 0 j Ψ q ∂(cylMeasure (N : ℝ) P)| := by
      dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ (sqrt_pos.2 hSpos).ne', one_mul]
    linarith

/-! ### Part 4: Pointwise synthesis of per-mode mild ODEs into cylinder `MildSol` -/

/-- Exact synthesis of per-mode integrated ODEs into the pointwise cylinder mild equation
for `Z_s = flatL ϱ S.P (lam s) (B s) Z + F` on an interval `I`. -/
theorem mildSol_finset_trigSum (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {I : Set ℝ}
    (lam B : ℝ → ℝ) (hlam : ∀ s ∈ I, 0 < lam s)
    (a₀ f₀ : ℝ → ℝ → ℝ) (a b fa fb : ℕ → ℝ → ℝ → ℝ)
    (ha₀_L2 : ∀ s ∈ I, MemLp (a₀ s) 2 (volume.restrict S.P.E))
    (ha_L2 : ∀ s ∈ I, ∀ n ∈ Finset.Icc 1 M, MemLp (a n s) 2 (volume.restrict S.P.E))
    (hb_L2 : ∀ s ∈ I, ∀ n ∈ Finset.Icc 1 M, MemLp (b n s) 2 (volume.restrict S.P.E))
    (hmild0 : ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ y ∈ S.P.E,
      IntervalIntegrable (fun σ => f₀ σ y) volume s₁ s₂ ∧
      a₀ s₂ y - a₀ s₁ y = ∫ σ in s₁..s₂, f₀ σ y)
    (hmilda : ∀ n ∈ Finset.Icc 1 M, ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ y ∈ S.P.E,
      let rhs := fun σ =>
        (lam σ * (n : ℝ) / N) * (-S.UB (B σ) y * b n σ y +
          ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * b n σ y')) + fa n σ y
      IntervalIntegrable rhs volume s₁ s₂ ∧ a n s₂ y - a n s₁ y = ∫ σ in s₁..s₂, rhs σ)
    (hmildb : ∀ n ∈ Finset.Icc 1 M, ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ y ∈ S.P.E,
      let rhs := fun σ =>
        (lam σ * (n : ℝ) / N) * (S.UB (B σ) y * a n σ y -
          ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (y - y') * (S.P.p y' * a n σ y')) + fb n σ y
      IntervalIntegrable rhs volume s₁ s₂ ∧ b n s₂ y - b n s₁ y = ∫ σ in s₁..s₂, rhs σ) :
    let Z : ℝ → ℝ × ℝ → ℝ := fun s q =>
      a₀ s q.2 + ∑ n ∈ Finset.Icc 1 M,
        (a n s q.2 * cos ((n : ℝ) * q.1 / N) + b n s q.2 * sin ((n : ℝ) * q.1 / N))
    let F : ℝ → ℝ × ℝ → ℝ := fun s q =>
      f₀ s q.2 + ∑ n ∈ Finset.Icc 1 M,
        (fa n s q.2 * cos ((n : ℝ) * q.1 / N) + fb n s q.2 * sin ((n : ℝ) * q.1 / N))
    ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      (∀ σ ∈ uIcc s₁ s₂, σ ∈ I) →
      IntervalIntegrable (fun σ => flatL ϱ S.P (lam σ) (B σ) (Z σ) q + F σ q) volume s₁ s₂ ∧
      Z s₂ q - Z s₁ q = ∫ σ in s₁..s₂, (flatL ϱ S.P (lam σ) (B σ) (Z σ) q + F σ q) := by
  intro Z F s₁ hs₁ s₂ hs₂ q hq huIcc
  let rhsA : ℕ → ℝ → ℝ := fun n σ =>
    (lam σ * (n : ℝ) / N) * (-S.UB (B σ) q.2 * b n σ q.2 +
      ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * b n σ y')) + fa n σ q.2
  let rhsB : ℕ → ℝ → ℝ := fun n σ =>
    (lam σ * (n : ℝ) / N) * (S.UB (B σ) q.2 * a n σ q.2 -
      ∫ y' in S.P.E, gker (lam σ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * a n σ y')) + fb n σ q.2
  let totRHS : ℝ → ℝ := fun σ =>
    f₀ σ q.2 + ∑ n ∈ Finset.Icc 1 M,
      (rhsA n σ * cos ((n : ℝ) * q.1 / N) + rhsB n σ * sin ((n : ℝ) * q.1 / N))
  have hcongr : ∀ σ ∈ uIcc s₁ s₂, flatL ϱ S.P (lam σ) (B σ) (Z σ) q + F σ q = totRHS σ := by
    intro σ hσ
    have hσI : σ ∈ I := huIcc σ hσ
    rw [flatL_finset_trigSum ϱ hS (hlam σ hσI) (B σ) hN M (a₀ σ) (fun n => a n σ) (fun n => b n σ)
      (ha₀_L2 σ hσI) (ha_L2 σ hσI) (hb_L2 σ hσI) q hq]
    dsimp only [F, totRHS, rhsA, rhsB]
    rw [add_comm (∑ _ ∈ _, _), add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun n _ => by ring
  have hint_sum : IntervalIntegrable (fun σ => ∑ n ∈ Finset.Icc 1 M,
      (rhsA n σ * cos ((n : ℝ) * q.1 / N) + rhsB n σ * sin ((n : ℝ) * q.1 / N))) volume s₁ s₂ := by
    have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ n ∈ s, IntervalIntegrable (f n) volume s₁ s₂) →
        IntervalIntegrable (fun σ => ∑ n ∈ s, f n σ) volume s₁ s₂ := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp [intervalIntegrable_const]
      | cons m s' hm ih =>
        have hfn : (fun σ => ∑ n ∈ Finset.cons m s' hm, f n σ) = fun σ => f m σ + ∑ n ∈ s', f n σ := by
          ext σ; exact Finset.sum_cons hm
        rw [hfn]
        exact (hf m (Finset.mem_cons_self m s')).add (ih fun n hn => hf n (Finset.mem_cons_of_mem hn))
    exact hgen (Finset.Icc 1 M) _ fun n hn =>
      ((hmilda n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _).add
        ((hmildb n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _)
  have hint_tot : IntervalIntegrable totRHS volume s₁ s₂ :=
    (hmild0 s₁ hs₁ s₂ hs₂ q.2 hq).1.add hint_sum
  have hint_eq : IntervalIntegrable (fun σ => flatL ϱ S.P (lam σ) (B σ) (Z σ) q + F σ q) volume s₁ s₂ :=
    hint_tot.congr (fun σ hσ => (hcongr σ (uIoc_subset_uIcc hσ)).symm)
  refine ⟨hint_eq, ?_⟩
  rw [intervalIntegral.integral_congr hcongr]
  dsimp only [totRHS]
  rw [intervalIntegral.integral_add (hmild0 s₁ hs₁ s₂ hs₂ q.2 hq).1 hint_sum,
    intervalIntegral_fun_sum _ _ fun n hn =>
      ((hmilda n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _).add
      ((hmildb n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _),
    ← (hmild0 s₁ hs₁ s₂ hs₂ q.2 hq).2]
  have hterm : ∀ n ∈ Finset.Icc 1 M,
      (∫ σ in s₁..s₂, (rhsA n σ * cos ((n : ℝ) * q.1 / N) + rhsB n σ * sin ((n : ℝ) * q.1 / N))) =
        (a n s₂ q.2 - a n s₁ q.2) * cos ((n : ℝ) * q.1 / N) +
        (b n s₂ q.2 - b n s₁ q.2) * sin ((n : ℝ) * q.1 / N) := by
    intro n hn
    rw [intervalIntegral.integral_add ((hmilda n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _)
        ((hmildb n hn s₁ hs₁ s₂ hs₂ q.2 hq).1.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      ← (hmilda n hn s₁ hs₁ s₂ hs₂ q.2 hq).2, ← (hmildb n hn s₁ hs₁ s₂ hs₂ q.2 hq).2]
  rw [Finset.sum_congr rfl hterm]
  dsimp only [Z]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun n _ => by ring

end SQG.PassageAux

