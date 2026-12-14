/-
Helper file for `Sqg/Strip/Wave.lean`:
- 1D `C^m` product/reciprocal/quotient derivative bounds uniform in `μ ∈ (0, 1]`;
- `CmLe` bounds for separated trigonometric functions `a(y) cos(k x) + b(y) sin(k x)`;
- Uniform `C^m` smoothness of `torusU` (on `SquareFam`) and `stripU` (on `IsStrip`);
- Proofs of `Z1_bounds` and `Z1_bounds_torus` via `Wave.Fourier1D.bootstrap_gkerT_system`.
-/
import Sqg.Strip.Wave.Cosine
import Sqg.Strip.Wave.Fourier1D

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.WaveZ1

/-! ### Part 1: 1D `C^m` product, reciprocal, and quotient bounds -/

private lemma iteratedDeriv_zero_fun (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 from funext ih]
    simp

lemma iteratedDeriv_mul_le {f g : ℝ → ℝ} {m : ℕ} {Mf Mg : ℝ} {y : ℝ}
    (hf : ContDiffAt ℝ m f y) (hg : ContDiffAt ℝ m g y)
    (hMf : 0 ≤ Mf) (_hMg : 0 ≤ Mg)
    (hfb : ∀ j ≤ m, |iteratedDeriv j f y| ≤ Mf)
    (hgb : ∀ j ≤ m, |iteratedDeriv j g y| ≤ Mg) :
    ∀ j ≤ m, |iteratedDeriv j (fun t => f t * g t) y| ≤ (2 : ℝ) ^ j * Mf * Mg := by
  intro j hj
  have hf' : ContDiffAt ℝ j f y := hf.of_le (by exact_mod_cast hj)
  have hg' : ContDiffAt ℝ j g y := hg.of_le (by exact_mod_cast hj)
  change |iteratedDeriv j (f * g) y| ≤ _
  rw [iteratedDeriv_mul hf' hg']
  calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y|
      ≤ ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i f y * iteratedDeriv (j - i) g y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Mf * Mg) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 := hfb i (hij.trans hj)
        have h2 := hgb (j - i) ((Nat.sub_le j i).trans hj)
        calc (j.choose i : ℝ) * |iteratedDeriv i f y| * |iteratedDeriv (j - i) g y|
            ≤ (j.choose i : ℝ) * Mf * Mg := by gcongr
          _ = (j.choose i : ℝ) * (Mf * Mg) := by ring
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Mf * Mg) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * Mf * Mg := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring

lemma iteratedDeriv_inv_pos :
    ∀ (j : ℕ) {u : ℝ}, 0 < u →
      iteratedDeriv j (Inv.inv : ℝ → ℝ) u = (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * u ^ (-(j + 1 : ℤ))
  | 0, u, _hu => by simp
  | j + 1, u, hu => by
    have hev : iteratedDeriv j (Inv.inv : ℝ → ℝ) =ᶠ[𝓝 u]
        fun t => (-1 : ℝ) ^ j * (Nat.factorial j : ℝ) * t ^ (-(j + 1 : ℤ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hu)] with t ht
      exact iteratedDeriv_inv_pos j (mem_Ioi.mp ht)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ => t ^ (-(j + 1 : ℤ)))
        (((-(j + 1 : ℤ) : ℤ) : ℝ) * u ^ (-(j + 1 : ℤ) - 1)) u :=
      hasDerivAt_zpow (-(j + 1 : ℤ)) u (Or.inl hu.ne')
    have hd' := hd.const_mul ((-1 : ℝ) ^ j * (Nat.factorial j : ℝ))
    rw [hd'.deriv]
    have hexp : -(j + 1 : ℤ) - 1 = -((j + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast; ring

lemma norm_iteratedFDeriv_inv_le {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (Inv.inv : ℝ → ℝ) u‖ ≤ (Nat.factorial j : ℝ) / c ^ (j + 1) := by
  have hu : 0 < u := lt_of_lt_of_le hc hcu
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_inv_pos j hu,
    abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), zpow_neg, abs_inv,
    show (j + 1 : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    abs_pow, abs_of_pos hu, ← div_eq_mul_inv]
  have hpow : c ^ (j + 1) ≤ u ^ (j + 1) := pow_le_pow_left₀ hc.le hcu (j + 1)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow

/-- Constant for `|iteratedDeriv j (fun t => (f t)⁻¹) y|` when `0 < δ ≤ f y` and
`|iteratedDeriv i f y| ≤ M` (`1 ≤ M`). -/
def Cinv (m : ℕ) (δ M : ℝ) : ℝ :=
  (Nat.factorial m : ℝ) * ((Nat.factorial m : ℝ) / min 1 δ ^ (m + 1)) * M ^ m

lemma Cinv_nonneg (m : ℕ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) : 0 ≤ Cinv m δ M := by
  unfold Cinv
  have : 0 < min 1 δ := lt_min zero_lt_one hδ
  positivity

lemma abs_iteratedDeriv_inv_comp_le {f : ℝ → ℝ} {m : ℕ} {δ M : ℝ}
    (hδ : 0 < δ) (hM1 : 1 ≤ M) (hf : ContDiff ℝ m f)
    (hfb : ∀ i ≤ m, ∀ y : ℝ, |iteratedDeriv i f y| ≤ M)
    {y : ℝ} (hfy : δ ≤ f y) :
    ∀ j ≤ m, |iteratedDeriv j (fun t => (f t)⁻¹) y| ≤ Cinv m δ M := by
  intro j hj
  have hnorm : |iteratedDeriv j (fun t => (f t)⁻¹) y| = ‖iteratedFDeriv ℝ j (Inv.inv ∘ f) y‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]; rfl
  rw [hnorm]
  -- `g = Inv.inv` is `C^m` on `Ioi (δ / 2)`
  have hg_cd : ContDiffOn ℝ m (Inv.inv : ℝ → ℝ) (Ioi (δ / 2)) :=
    contDiffOn_id.inv fun u hu => ne_of_gt (lt_trans (by positivity) (mem_Ioi.mp hu))
  have hmem : f y ∈ Ioi (δ / 2) := mem_Ioi.mpr (by linarith)
  have hopen : IsOpen (Ioi (δ / 2)) := isOpen_Ioi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hf.continuous) y hmem
  have hmaps : MapsTo f (Metric.ball y ε) (Ioi (δ / 2)) := fun t ht => hball ht
  have h1 := norm_iteratedFDerivWithin_comp_le (n := j) (N := (m : WithTop ℕ∞))
    hg_cd hf.contDiffOn (by exact_mod_cast hj) hopen.uniqueDiffOn
    Metric.isOpen_ball.uniqueDiffOn hmaps (Metric.mem_ball_self hε)
    (C := (Nat.factorial m : ℝ) / min 1 δ ^ (m + 1)) (D := M)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hopen hmem]
      have hmin : 0 < min 1 δ := lt_min zero_lt_one hδ
      have hle_min : min 1 δ ≤ f y := (min_le_right 1 δ).trans hfy
      have h1 := norm_iteratedFDeriv_inv_le hmin hle_min i
      refine h1.trans ?_
      have hfac : (Nat.factorial i : ℝ) ≤ (Nat.factorial m : ℝ) := by
        exact_mod_cast Nat.factorial_le (hi.trans hj)
      have hpow : min 1 δ ^ (m + 1) ≤ min 1 δ ^ (i + 1) :=
        pow_le_pow_of_le_one hmin.le (min_le_left 1 δ) (Nat.succ_le_succ (hi.trans hj))
      exact div_le_div₀ (Nat.cast_nonneg _) hfac (by positivity) hpow)
    (fun i hi1 hij => by
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (Metric.mem_ball_self hε),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have h1 := hfb i (hij.trans hj) y
      have hMp : M ≤ M ^ i := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ i := pow_le_pow_right₀ hM1 hi1
      exact h1.trans hMp)
  rw [iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball (Metric.mem_ball_self hε)] at h1
  refine h1.trans ?_
  unfold Cinv
  have hmin : 0 < min 1 δ := lt_min zero_lt_one hδ
  have hfac : (Nat.factorial j : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_le hj
  have hpow : M ^ j ≤ M ^ m := pow_le_pow_right₀ hM1 hj
  gcongr

/-- Uniform `C^m(ℝ)` bounds for the coefficients `a₁ = p * U / (U² + μ²)` and
`a₂ = μ * p / (U² + μ²)` when `U, p ∈ C^m(ℝ)`, `0 < μ ≤ 1`, and `|U y| < c → p y = 0`. -/
lemma contDiff_and_bounds_coeff_a12 {U p : ℝ → ℝ} {m : ℕ} {c MU Mp μ : ℝ}
    (hc : 0 < c) (hMU1 : 1 ≤ MU) (hMp : 0 ≤ Mp) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hU_cd : ContDiff ℝ m U) (hU_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j U y| ≤ MU)
    (hp_cd : ContDiff ℝ m p) (hp_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j p y| ≤ Mp)
    (hsupp : ∀ y : ℝ, |U y| < c → p y = 0) :
    let a1 : ℝ → ℝ := fun y => p y * U y / (U y ^ 2 + μ ^ 2)
    let a2 : ℝ → ℝ := fun y => μ * p y / (U y ^ 2 + μ ^ 2)
    let Mden : ℝ := 2 ^ m * MU * MU + 1
    let Ma : ℝ := 2 ^ m * (2 ^ m * Mp * MU) * Cinv m (c ^ 2) Mden
    ContDiff ℝ m a1 ∧ ContDiff ℝ m a2 ∧
    (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j a1 y| ≤ Ma) ∧
    (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j a2 y| ≤ Ma) := by
  intro a1 a2 Mden Ma
  have hden_pos : ∀ y : ℝ, U y ^ 2 + μ ^ 2 ≠ 0 := fun y => by positivity
  have hden_cd : ContDiff ℝ m (fun y => U y ^ 2 + μ ^ 2) :=
    (hU_cd.pow 2).add contDiff_const
  have hinv_cd : ContDiff ℝ m (fun y => (U y ^ 2 + μ ^ 2)⁻¹) := hden_cd.inv hden_pos
  have ha1_cd : ContDiff ℝ m a1 := (hp_cd.mul hU_cd).div hden_cd hden_pos
  have ha2_cd : ContDiff ℝ m a2 := (contDiff_const.mul hp_cd).div hden_cd hden_pos
  have hMden1 : 1 ≤ Mden := by
    have hnn : 0 ≤ 2 ^ m * MU * MU := by positivity
    show 1 ≤ 2 ^ m * MU * MU + 1; linarith
  have hden_bdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (fun t => U t ^ 2 + μ ^ 2) y| ≤ Mden := by
    intro j hj y
    have hsq_eq : (fun t : ℝ => U t ^ 2 + μ ^ 2) = (fun t => U t * U t) + fun _ => μ ^ 2 := by
      funext t; simp [sq]
    rw [hsq_eq, iteratedDeriv_add ((hU_cd.mul hU_cd).of_le (by exact_mod_cast hj)).contDiffAt
      contDiffAt_const]
    have hsq_le := iteratedDeriv_mul_le hU_cd.contDiffAt hU_cd.contDiffAt
      (by linarith) (by linarith) (fun i hi => hU_bdd i hi y) (fun i hi => hU_bdd i hi y) j hj
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at hsq_le ⊢
      have hμsq : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
      calc |U y * U y + μ ^ 2| ≤ |U y * U y| + |μ ^ 2| := abs_add_le _ _
        _ ≤ MU * MU + 1 := by rw [abs_of_nonneg (sq_nonneg μ)]; linarith
        _ ≤ Mden := by
          dsimp only [Mden]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
    | succ j' =>
      have hc0 : iteratedDeriv (j' + 1) (fun _ : ℝ => μ ^ 2) y = 0 := by
        rw [iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => μ ^ 2) = fun _ => 0 := by funext t; exact deriv_const t _
        rw [hd0, iteratedDeriv_zero_fun]
      rw [hc0, add_zero]
      have h1 : (2 : ℝ) ^ (j' + 1) * MU * MU ≤ 2 ^ m * MU * MU := by gcongr
      dsimp only [Mden]; linarith
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]
    have := Cinv_nonneg m (by positivity : 0 < c ^ 2) (by linarith : 0 ≤ Mden)
    positivity
  refine ⟨ha1_cd, ha2_cd, fun j hj y => ?_, fun j hj y => ?_⟩
  · by_cases hy : c ≤ |U y|
    · have hfy : c ^ 2 ≤ U y ^ 2 + μ ^ 2 := by
        have hsq : c ^ 2 ≤ U y ^ 2 := by rw [← sq_abs (U y)]; exact pow_le_pow_left₀ hc.le hy 2
        nlinarith [sq_nonneg μ]
      have hinv_le := abs_iteratedDeriv_inv_comp_le (by positivity : 0 < c ^ 2) hMden1 hden_cd
        hden_bdd hfy
      have hpU_le : ∀ i ≤ m, |iteratedDeriv i (fun t => p t * U t) y| ≤ 2 ^ m * Mp * MU :=
        fun i hi => (iteratedDeriv_mul_le hp_cd.contDiffAt hU_cd.contDiffAt hMp (by linarith)
          (fun k hk => hp_bdd k hk y) (fun k hk => hU_bdd k hk y) i hi).trans (by
            have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
            gcongr)
      have ha1_eq : a1 = fun t => (p t * U t) * (U t ^ 2 + μ ^ 2)⁻¹ := by
        funext t; simp [a1, div_eq_mul_inv]
      rw [ha1_eq]
      have hmul := iteratedDeriv_mul_le (hp_cd.mul hU_cd).contDiffAt hinv_cd.contDiffAt
        (by positivity) (Cinv_nonneg m (by positivity) (by linarith)) hpU_le hinv_le j hj
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
      have hC_nn := Cinv_nonneg m (by positivity : 0 < c ^ 2) (by linarith : 0 ≤ Mden)
      exact hmul.trans (by dsimp only [Ma]; gcongr)
    · have hlt : |U y| < c := not_le.mp hy
      have hopen : IsOpen {t : ℝ | |U t| < c} := isOpen_lt hU_cd.continuous.abs continuous_const
      have hev : a1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hlt] with t ht
        simp [a1, hsupp t ht]
      rw [hev.iteratedDeriv j |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]
      exact hMa_nn
  · by_cases hy : c ≤ |U y|
    · have hfy : c ^ 2 ≤ U y ^ 2 + μ ^ 2 := by
        have hsq : c ^ 2 ≤ U y ^ 2 := by rw [← sq_abs (U y)]; exact pow_le_pow_left₀ hc.le hy 2
        nlinarith [sq_nonneg μ]
      have hinv_le := abs_iteratedDeriv_inv_comp_le (by positivity : 0 < c ^ 2) hMden1 hden_cd
        hden_bdd hfy
      have hμp_le : ∀ i ≤ m, |iteratedDeriv i (fun t => μ * p t) y| ≤ 2 ^ m * Mp * MU := fun i hi => by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hμ0]
        have h1 := hp_bdd i hi y
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m * MU := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
        calc μ * |iteratedDeriv i p y| ≤ 1 * Mp := mul_le_mul hμ1 h1 (abs_nonneg _) zero_le_one
          _ = Mp := one_mul Mp
          _ ≤ 2 ^ m * Mp * MU := by nlinarith
      have ha2_eq : a2 = fun t => (μ * p t) * (U t ^ 2 + μ ^ 2)⁻¹ := by
        funext t; simp [a2, div_eq_mul_inv]
      rw [ha2_eq]
      have hmul := iteratedDeriv_mul_le (contDiff_const.mul hp_cd).contDiffAt hinv_cd.contDiffAt
        (by positivity) (Cinv_nonneg m (by positivity) (by linarith)) hμp_le hinv_le j hj
      have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
      have hC_nn := Cinv_nonneg m (by positivity : 0 < c ^ 2) (by linarith : 0 ≤ Mden)
      exact hmul.trans (by dsimp only [Ma]; gcongr)
    · have hlt : |U y| < c := not_le.mp hy
      have hopen : IsOpen {t : ℝ | |U t| < c} := isOpen_lt hU_cd.continuous.abs continuous_const
      have hev : a2 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hlt] with t ht
        simp [a2, hsupp t ht]
      rw [hev.iteratedDeriv j |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]
      exact hMa_nn

/-! ### Part 2: `CmLe` from 1D `C^m` functions (separated products and `Z1`) -/

lemma uniqueDiffOn_profile_E {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) :
    UniqueDiffOn ℝ P.E := by
  have heq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    WaveCosine.profile_E_eq_union hlo
  rw [heq]
  intro y hy
  rcases hy with h | h
  · exact (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h).mono subset_union_left
  · exact (uniqueDiffOn_Icc hlt y h).mono subset_union_right

lemma uniqueDiffOn_univ_prod_E {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_profile_E hlo hlt)

lemma CmLe_add {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {Cf Cg : ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    (hf : CmLe P m f Cf) (hg : CmLe P m g Cg) :
    CmLe P m (fun q => f q + g q) (Cf + Cg) := by
  have hu := uniqueDiffOn_univ_prod_E hlo hlt
  refine ⟨hf.1.add hg.1, fun i hi q hq => ?_⟩
  have h1 : ContDiffWithinAt ℝ i f (univ ×ˢ P.E) q := (hf.1.of_le (by exact_mod_cast hi)) q hq
  have h2 : ContDiffWithinAt ℝ i g (univ ×ˢ P.E) q := (hg.1.of_le (by exact_mod_cast hi)) q hq
  change ‖iteratedFDerivWithin ℝ i (f + g) (univ ×ˢ P.E) q‖ ≤ Cf + Cg
  rw [iteratedFDerivWithin_add_apply h1 h2 hu hq]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi q hq) (hg.2 i hi q hq))

lemma CmLe_neg {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {Cf : ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi) (hf : CmLe P m f Cf) :
    CmLe P m (fun q => -f q) Cf := by
  have hu := uniqueDiffOn_univ_prod_E hlo hlt
  refine ⟨hf.1.neg, fun i hi q hq => ?_⟩
  change ‖iteratedFDerivWithin ℝ i (-f) (univ ×ˢ P.E) q‖ ≤ Cf
  rw [iteratedFDerivWithin_neg_apply hu hq, norm_neg]
  exact hf.2 i hi q hq

lemma CmLe_congr {P : Profile} {m : ℕ} {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    (heq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hg : CmLe P m g C) :
    CmLe P m f C := by
  have heqOn : EqOn f g (univ ×ˢ P.E) := fun q hq => heq q hq.2
  have hu := uniqueDiffOn_univ_prod_E hlo hlt
  refine ⟨hg.1.congr heqOn, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_congr heqOn hq]
  exact hg.2 i hi q hq

/-- `CmLe` bound for a separated product `q ↦ ϕ q.1 * ψ q.2` from global 1D `C^m` bounds on `ϕ`
and `ψ` (evaluating `ψ` only on `P.E`). -/
theorem CmLe_of_mul_fst_snd {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {ϕ ψ : ℝ → ℝ} {M1 M2 : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hϕ : ContDiff ℝ m ϕ) (hψ : ContDiff ℝ m ψ)
    (hϕb : ∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j ϕ x| ≤ M1)
    (hψb : ∀ j ≤ m, ∀ y ∈ P.E, |iteratedDeriv j ψ y| ≤ M2) :
    CmLe P m (fun q : ℝ × ℝ => ϕ q.1 * ψ q.2) ((2 : ℝ) ^ m * M1 * M2) := by
  have hu := uniqueDiffOn_univ_prod_E hlo hlt
  have hϕ2 : ContDiff ℝ m (fun q : ℝ × ℝ => ϕ q.1) :=
    hϕ.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
  have hψ2 : ContDiff ℝ m (fun q : ℝ × ℝ => ψ q.2) :=
    hψ.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
  have hcd : ContDiff ℝ m (fun q : ℝ × ℝ => ϕ q.1 * ψ q.2) := hϕ2.mul hψ2
  refine ⟨hcd.contDiffOn, fun i hi q hq => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hcd.of_le (by exact_mod_cast hi)).contDiffAt hq]
  have hmul := norm_iteratedFDeriv_mul_le hϕ2 hψ2 q (by exact_mod_cast hi)
  refine hmul.trans ?_
  have hfst_le : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => ϕ p.1) q‖ ≤ M1 := fun j hj => by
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
  have hsnd_le : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => ψ p.2) q‖ ≤ M2 := fun j hj => by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right
      (hψ.of_le (by exact_mod_cast (hj.trans hi))) q (i := j) (le_refl _)
    change ‖iteratedFDeriv ℝ j (ψ ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) q‖ ≤ M2
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _k : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    calc |iteratedDeriv j ψ q.2| * ∏ _k : Fin j, ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ M2 * 1 := mul_le_mul (hψb j (hj.trans hi) q.2 hq.2) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM2
      _ = M2 := mul_one M2
  calc ∑ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => ϕ p.1) q‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun p : ℝ × ℝ => ψ p.2) q‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (M1 * M2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hfst_le j hji
        have h2 := hsnd_le (i - j) (Nat.sub_le i j)
        calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => ϕ p.1) q‖ *
              ‖iteratedFDeriv ℝ (i - j) (fun p : ℝ × ℝ => ψ p.2) q‖
            ≤ (i.choose j : ℝ) * M1 * M2 := by gcongr
          _ = (i.choose j : ℝ) * (M1 * M2) := by ring
    _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) * (M1 * M2) := by rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ i * M1 * M2 := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ (2 : ℝ) ^ m * M1 * M2 := by
        have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
        gcongr

lemma abs_iteratedDeriv_cos_and_sin_le (n : ℕ) (t : ℝ) :
    |iteratedDeriv n Real.cos t| ≤ 1 ∧ |iteratedDeriv n Real.sin t| ≤ 1 := by
  induction n generalizing t with
  | zero => exact ⟨abs_cos_le_one t, abs_sin_le_one t⟩
  | succ n ih =>
    have hdc : deriv Real.cos = -Real.sin := funext fun _ => Real.deriv_cos
    have hds : deriv Real.sin = Real.cos := Real.deriv_sin
    rw [iteratedDeriv_succ', hdc, iteratedDeriv_succ', hds, iteratedDeriv_neg, abs_neg]
    exact ⟨(ih t).2, (ih t).1⟩

lemma abs_iteratedDeriv_cos_le (j : ℕ) (x : ℝ) : |iteratedDeriv j Real.cos x| ≤ 1 :=
  (abs_iteratedDeriv_cos_and_sin_le j x).1

lemma abs_iteratedDeriv_sin_le (j : ℕ) (x : ℝ) : |iteratedDeriv j Real.sin x| ≤ 1 :=
  (abs_iteratedDeriv_cos_and_sin_le j x).2

/-! ### Part 3: Uniform `C^m` smoothness of `torusU` and `stripU` -/

/-- The `2π`-periodic smooth slope `p_per(y) = sign(sin y) φ(y)²` of a torus profile. -/
def torusP (P : Profile) (y : ℝ) : ℝ := Real.sign (Real.sin y) * P.φ y ^ 2

lemma torusP_eq_neg_deriv_b {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    torusP P y = -deriv P.b y := by
  rw [hP.b_deriv y, neg_neg]; rfl

lemma torusP_periodic {P : Profile} (hP : P.IsTorus) : Function.Periodic (torusP P) (2 * π) := by
  intro y
  unfold torusP
  rw [Real.sin_add_two_pi, hP.φ_periodic y]

lemma torusP_eq_p_on_Icc {P : Profile} (hP : P.IsTorus) {z : ℝ} (hz : z ∈ Icc (-π) π) :
    torusP P z = P.p z := by
  unfold torusP Profile.p
  rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
  · by_cases hpi : z = -π
    · subst hpi
      have hφ0 : P.φ (-π) = 0 := by
        rw [hP.φ_even]
        exact hP.φ_zero π ⟨pi_pos.le, le_rfl⟩ (fun h => not_lt.mpr hP.hi_lt_pi.le h.2)
      simp [hφ0]
    · have hgt : -π < z := lt_of_le_of_ne hz.1 (Ne.symm hpi)
      have hsin : Real.sin z < 0 := by
        have h1 := Real.sin_pos_of_pos_of_lt_pi (x := -z) (by linarith) (by linarith)
        rw [Real.sin_neg] at h1; linarith
      rw [Real.sign_of_neg hsin, Real.sign_of_neg hzneg]
  · simp
  · by_cases hpi : z = π
    · subst hpi
      have hφ0 : P.φ π = 0 :=
        hP.φ_zero π ⟨pi_pos.le, le_rfl⟩ (fun h => not_lt.mpr hP.hi_lt_pi.le h.2)
      simp [hφ0]
    · have hlt : z < π := lt_of_le_of_ne hz.2 hpi
      have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hzpos hlt
      rw [Real.sign_of_pos hsin, Real.sign_of_pos hzpos]

/-- On `[-R, R]`, `log |u|` is integrable. -/
lemma integrableOn_log_abs (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun u : ℝ => Real.log |u|) (Icc (-R) R) := by
  -- Bound `|log u| ≤ u^{-1/2} + u` on `(0, R]`
  have hpos : IntegrableOn (fun u : ℝ => Real.log |u|) (Ioc 0 R) := by
    have hdom_ii : IntervalIntegrable (fun u : ℝ => 2 * u ^ (-(1 / 2 : ℝ)) + u) volume 0 R :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2).add
        (continuous_id.intervalIntegrable 0 R)
    have hdom := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hdom_ii
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_pos hu0]
    rcases le_or_gt 1 u with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have hlog : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
      have hrp : 0 ≤ u ^ (-(1 / 2 : ℝ)) := by positivity
      linarith
    · rw [abs_of_nonpos (Real.log_nonpos hu0.le h1.le)]
      have hsq : -Real.log u = 2 * Real.log (u ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow hu0]; ring
      have hle : Real.log (u ^ (-(1 / 2 : ℝ))) ≤ u ^ (-(1 / 2 : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (rpow_pos_of_pos hu0 _)
      linarith
  have h1 : IntervalIntegrable (fun u : ℝ => Real.log |u|) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hpos
  have h2 : IntervalIntegrable (fun u : ℝ => Real.log |u|) volume (-R) 0 := by
    have hpos' : IntegrableOn (fun u : ℝ => Real.log |-u|) (Ico (-R) 0) := by
      have := hpos.comp_neg
      rwa [Set.neg_Ioc, neg_zero] at this
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (hpos'.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun
      (fun u _ => by dsimp only; rw [abs_neg]) measurableSet_Ioc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h2.trans h1)

/-- `u ↦ log (2 * |sin (u / 2)|)` is integrable on `[-π, π]`. -/
lemma integrableOn_log_two_abs_sin :
    IntegrableOn (fun u : ℝ => Real.log (2 * |Real.sin (u / 2)|)) (Icc (-π) π) := by
  have hlog := integrableOn_log_abs π pi_pos
  have hdom : IntegrableOn (fun u : ℝ => abs (Real.log |u|) + |Real.log (2 / π)| + Real.log 2)
      (Icc (-π) π) :=
    ((hlog.norm).add (integrableOn_const (by simp))).add (integrableOn_const (by simp))
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  have hne0 : ∀ᵐ u ∂(volume.restrict (Icc (-π) π)), u ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with u hu hu0
  rw [Real.norm_eq_abs]
  have hsin_le : 2 * |Real.sin (u / 2)| ≤ 2 := by
    have := Real.abs_sin_le_one (u / 2); linarith
  have hsin_ge : (2 / π) * |u| ≤ 2 * |Real.sin (u / 2)| := by
    have hhalf : |u| / 2 ≤ π / 2 := by
      have : |u| ≤ π := abs_le.mpr hu
      linarith
    have hjor := Real.mul_le_sin (x := |u| / 2) (by positivity) hhalf
    have hsin_abs : Real.sin (|u| / 2) = |Real.sin (u / 2)| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu.2]))]
      · rw [abs_of_neg h, neg_div, Real.sin_neg]
        have hsn : 0 ≤ Real.sin (-(u / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu.1])
        rw [Real.sin_neg] at hsn
        rw [abs_of_nonpos (by linarith)]
    rw [← hsin_abs]
    linarith
  have hpos_lhs : 0 < (2 / π) * |u| := by
    have : 0 < |u| := abs_pos.mpr hu0
    positivity
  have hpos_mid : 0 < 2 * |Real.sin (u / 2)| := lt_of_lt_of_le hpos_lhs hsin_ge
  have hlow : Real.log ((2 / π) * |u|) ≤ Real.log (2 * |Real.sin (u / 2)|) :=
    Real.log_le_log hpos_lhs hsin_ge
  have hupp : Real.log (2 * |Real.sin (u / 2)|) ≤ Real.log 2 :=
    Real.log_le_log hpos_mid hsin_le
  rw [Real.log_mul (by positivity) (abs_pos.mpr hu0).ne'] at hlow
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log |u|), neg_abs_le (Real.log (2 / π))]
  · linarith [abs_nonneg (Real.log |u|), abs_nonneg (Real.log (2 / π))]

/-- Rewrite `torusU P y` as a convolution over `[-π, π]` with `torusP P`. -/
lemma torusU_eq_conv {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    torusU P y = -(1 / π) * ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * torusP P (y - u) := by
  unfold torusU
  apply congrArg (-(1 / π) * ·)
  have hcongr : ∫ z in (-π)..π, Real.log (2 * |Real.sin ((y - z) / 2)|) * P.p z =
      ∫ z in (-π)..π, Real.log (2 * |Real.sin ((y - z) / 2)|) * torusP P z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)] at hz
    rw [torusP_eq_p_on_Icc hP hz]
  rw [hcongr]
  let g : ℝ → ℝ := fun u => Real.log (2 * |Real.sin (u / 2)|) * torusP P (y - u)
  have hg_per : Function.Periodic g (2 * π) := fun u => by
    dsimp only [g]
    have hsin : |Real.sin ((u + 2 * π) / 2)| = |Real.sin (u / 2)| := by
      rw [show (u + 2 * π) / 2 = u / 2 + π by ring, Real.sin_add_pi, abs_neg]
    have hp : torusP P (y - (u + 2 * π)) = torusP P (y - u) := by
      rw [show y - (u + 2 * π) = (y - u) - 2 * π by ring]
      exact ((torusP_periodic hP).sub_eq (y - u))
    rw [hsin, hp]
  have hsub : ∫ z in (-π)..π, Real.log (2 * |Real.sin ((y - z) / 2)|) * torusP P z =
      ∫ z in (-π)..π, g (y - z) := by
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp [g]
  rw [hsub]
  have hcomp : ∫ z in (-π)..π, g (y - z) = ∫ u in (y - π)..(y + π), g u := by
    have h := intervalIntegral.integral_comp_sub_left g y (a := -π) (b := π)
    rwa [sub_neg_eq_add] at h
  have hshift := hg_per.intervalIntegral_add_eq (y - π) (-π)
  rw [show y - π + 2 * π = y + π by ring, show -π + 2 * π = π by ring] at hshift
  exact hcomp.trans hshift

lemma torusU_periodic {P : Profile} (hP : P.IsTorus) :
    Function.Periodic (torusU P) (2 * π) := fun y => by
  rw [torusU_eq_conv hP, torusU_eq_conv hP]
  apply congrArg (-(1 / π) * ·)
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show y + 2 * π - u = (y - u) + 2 * π by ring, torusP_periodic hP (y - u)]

/-- Uniform `C^m` smoothness and derivative bounds for `torusP (fam μ)` and `torusU (fam μ)`
across a `SquareFam`. -/
theorem squareFam_torusP_and_U_smooth {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ (Mp MU : ℝ), 0 ≤ Mp ∧ 1 ≤ MU ∧ ∀ μ ∈ Ioc 0 μ₀,
      ContDiff ℝ m (torusP (fam μ)) ∧
      (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (torusP (fam μ)) y| ≤ Mp) ∧
      ContDiff ℝ m (torusU (fam μ)) ∧
      (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (torusU (fam μ)) y| ≤ MU) := by
  -- Extract uniform bound `Mφ` on `iteratedDeriv j (fam μ).φ` for `j ≤ m`
  choose Cf hCf using hF.smooth
  let Mφ : ℝ := ∑ j ∈ Finset.range (m + 1), max (Cf j) 0
  have hMφ_nn : 0 ≤ Mφ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hφ_bdd : ∀ μ ∈ Ioc 0 μ₀, ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (fam μ).φ y| ≤ Mφ := by
    intro μ hμ j hj y
    exact (hCf j μ hμ y).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun i _ => le_max_right (Cf i) 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
  let Mp : ℝ := 2 ^ m * Mφ * Mφ
  have hMp_nn : 0 ≤ Mp := by positivity
  let IK : ℝ := ∫ u in (-π)..π, |Real.log (2 * |Real.sin (u / 2)|)|
  have hIK_nn : 0 ≤ IK := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => abs_nonneg _
  let MU : ℝ := max ((1 / π) * (IK * Mp)) 1
  refine ⟨Mp, MU, hMp_nn, le_max_right _ _, fun μ hμ => ?_⟩
  have hP := hF.torus μ hμ
  have hlo : (fam μ).lo = a := hF.lo_eq μ hμ
  have hhi : (fam μ).hi = π - a := hF.hi_eq μ hμ
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hP_cd : ContDiff ℝ m (torusP (fam μ)) := by
    have heq : torusP (fam μ) = fun y => -deriv (fam μ).b y := funext (torusP_eq_neg_deriv_b hP)
    rw [heq]
    have h1 : ContDiff ℝ (m + 1) (fam μ).b := hP.b_smooth.of_le (by simp)
    exact (contDiff_succ_iff_deriv.mp h1).2.2.neg
  have hP_bdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (torusP (fam μ)) y| ≤ Mp := by
    intro j hj y
    -- Locally around `y`, `torusP (fam μ)` is `+(φ^2)`, `-(φ^2)`, or `0`
    have hloc : torusP (fam μ) =ᶠ[𝓝 y] (fun t => (fam μ).φ t * (fam μ).φ t) ∨
        torusP (fam μ) =ᶠ[𝓝 y] (fun t => -((fam μ).φ t * (fam μ).φ t)) ∨
        torusP (fam μ) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      rcases lt_trichotomy (Real.sin y) 0 with hneg | hzero | hpos
      · right; left
        filter_upwards [(isOpen_lt Real.continuous_sin continuous_const).mem_nhds hneg] with t ht
        simp [torusP, Real.sign_of_neg ht, sq]
      · right; right
        -- `sin y = 0` means `y = k * π`, so `toIocMod (2π) (-π) y ∈ {0, π}`, distance `≥ a` from `E`
        have hδ : 0 < a / 2 := by positivity
        filter_upwards [Metric.ball_mem_nhds y hδ] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hzero
        -- Reduce `t` modulo `2π` into `(-π, π]`: its abs is either `< a/2` or `> π - a/2`
        have hφ0 : (fam μ).φ t = 0 := by
          set t₀ := toIocMod Real.two_pi_pos (-π) t
          have ht₀_mem : t₀ ∈ Ioc (-π) π := by
            have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) t
            rwa [show -π + 2 * π = π by ring] at h
          have hφ_eq : (fam μ).φ t = (fam μ).φ t₀ := by
            have hm := toIocMod_sub_self Real.two_pi_pos (-π) t
            set m_t : ℤ := toIocDiv Real.two_pi_pos (-π) t
            have h1 : t = t₀ + (m_t : ℝ) * (2 * π) := by
              have h' : t₀ - t = -(m_t : ℝ) * (2 * π) := by simp [t₀, m_t, zsmul_eq_mul]
              linarith
            rw [h1]
            simpa [zsmul_eq_mul] using
              ((show Function.Periodic (fam μ).φ (2 * π) from hP.φ_periodic).int_mul m_t t₀)
          rw [hφ_eq]
          -- Show `|t₀| ∉ Ioo a (π - a)`
          have hnot : |t₀| ∉ Ioo a (π - a) := by
            intro hmem
            -- `|sin t₀| = |sin t| = |sin t - sin y| ≤ |t - y| < a / 2`
            have hsin_le : |Real.sin t₀| < a / 2 := by
              have hsin_eq : Real.sin t₀ = Real.sin t := by
                set m_t : ℤ := toIocDiv Real.two_pi_pos (-π) t
                have h1 : t = t₀ + (m_t : ℝ) * (2 * π) := by
                  have h' : t₀ - t = -(m_t : ℝ) * (2 * π) := by simp [t₀, m_t, zsmul_eq_mul]
                  linarith
                rw [h1]
                have hper := (Real.sin_periodic.int_mul m_t t₀).symm
                simpa only [zsmul_eq_mul] using hper
              rw [hsin_eq, show Real.sin t = Real.sin t - Real.sin y by rw [hzero, sub_zero]]
              exact (Real.abs_sin_sub_sin_le t y).trans_lt ht
            have hsin_abs : Real.sin |t₀| = |Real.sin t₀| := by
              rcases le_or_gt 0 t₀ with h | h
              · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h ht₀_mem.2)]
              · rw [abs_of_neg h, Real.sin_neg]
                have hsn : 0 ≤ Real.sin (-t₀) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht₀_mem.1])
                rw [Real.sin_neg] at hsn
                rw [abs_of_nonpos (by linarith)]
            -- On `[a, π - a]`, `sin x ≥ (2/π) a > a / 2`
            have hsin_ge : (2 / π) * a ≤ Real.sin |t₀| := by
              have h2pi : (0 : ℝ) < 2 / π := by positivity
              rcases le_total |t₀| (π / 2) with hle | hge
              · have h1 := Real.mul_le_sin (abs_nonneg t₀) hle
                have h2 : (2 / π) * a ≤ (2 / π) * |t₀| := mul_le_mul_of_nonneg_left hmem.1.le h2pi.le
                linarith
              · have h1 := Real.mul_le_sin (x := π - |t₀|) (by linarith [hmem.2]) (by linarith)
                rw [Real.sin_pi_sub] at h1
                have h2 : (2 / π) * a ≤ (2 / π) * (π - |t₀|) :=
                  mul_le_mul_of_nonneg_left (by linarith [hmem.2]) h2pi.le
                linarith
            rw [hsin_abs] at hsin_ge
            have hpi4 : π < 4 := Real.pi_lt_four
            have : a / 2 < (2 / π) * a := by
              rw [div_mul_eq_mul_div, div_lt_div_iff₀ two_pos pi_pos]; nlinarith
            linarith
          rcases le_or_gt 0 t₀ with h | h
          · rw [abs_of_nonneg h] at hnot
            exact hP.φ_zero t₀ ⟨h, ht₀_mem.2⟩ (by rwa [hlo, hhi])
          · rw [abs_of_neg h] at hnot
            rw [← hP.φ_even]
            exact hP.φ_zero (-t₀) ⟨by linarith, by linarith [ht₀_mem.1]⟩ (by rwa [hlo, hhi])
        simp [torusP, hφ0]
      · left
        have hopen_pos : IsOpen {t : ℝ | (0 : ℝ) < Real.sin t} :=
          isOpen_lt continuous_const Real.continuous_sin
        filter_upwards [hopen_pos.mem_nhds hpos] with t ht
        simp [torusP, Real.sign_of_pos ht, sq]
    have hmul_le := iteratedDeriv_mul_le (hP.φ_smooth.of_le (by simp)).contDiffAt
      (hP.φ_smooth.of_le (by simp)).contDiffAt hMφ_nn hMφ_nn
      (fun i hi => hφ_bdd μ hμ i hi y) (fun i hi => hφ_bdd μ hμ i hi y) j hj
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    have hbound : (2 : ℝ) ^ j * Mφ * Mφ ≤ Mp := by dsimp only [Mp]; gcongr
    rcases hloc with h | h | h
    · rw [h.iteratedDeriv j |>.self_of_nhds]; exact hmul_le.trans hbound
    · rw [h.iteratedDeriv j |>.self_of_nhds]
      change |iteratedDeriv j (-(fun t => (fam μ).φ t * (fam μ).φ t)) y| ≤ Mp
      rw [iteratedDeriv_neg, abs_neg]; exact hmul_le.trans hbound
    · rw [h.iteratedDeriv j |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]; exact hMp_nn
  obtain ⟨hconv_cd, _, hconv_bdd⟩ := WaveFourier.contDiff_conv_integrable pi_pos
    integrableOn_log_two_abs_sin hP_cd hMp_nn hP_bdd
  have hU_eq : torusU (fam μ) = fun y =>
      -(1 / π) * ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * torusP (fam μ) (y - u) :=
    funext (torusU_eq_conv hP)
  refine ⟨hP_cd, hP_bdd, ?_, ?_⟩
  · rw [hU_eq]; exact contDiff_const.mul hconv_cd
  · intro j hj y
    rw [hU_eq, iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / π)]
    calc (1 / π) * |iteratedDeriv j
            (fun y' => ∫ u in (-π)..π, Real.log (2 * |Real.sin (u / 2)|) * torusP (fam μ) (y' - u)) y|
        ≤ (1 / π) * (IK * Mp) := mul_le_mul_of_nonneg_left (hconv_bdd j hj y) (by positivity)
      _ ≤ MU := le_max_left _ _

/-- Global `C^m` extension of `stripU P` agreeing with `stripU P` on `[-P.hi - 1, P.hi + 1]`. -/
theorem stripP_and_U_smooth {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ (U_ext : ℝ → ℝ) (Mp MU : ℝ), 0 ≤ Mp ∧ 1 ≤ MU ∧
      ContDiff ℝ m P.p ∧ (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j P.p y| ≤ Mp) ∧
      ContDiff ℝ m U_ext ∧ (∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j U_ext y| ≤ MU) ∧
      (∀ y ∈ Icc (-(P.hi + 1)) (P.hi + 1), U_ext y = stripU P y) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hhi : 0 < P.hi := lt_trans hlo hP.lo_lt_hi
  have hp_eq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv y, neg_neg]
  have hp_cd : ContDiff ℝ m P.p := by
    rw [hp_eq]
    exact (contDiff_succ_iff_deriv.mp (hP.b_smooth.of_le (by simp))).2.2.neg
  have hp_supp : ∀ y : ℝ, P.hi < |y| → P.p y = 0 := fun y hy => by
    unfold Profile.p
    have hφ : P.φ y = 0 := by
      have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) (fun h => not_lt.mpr h.2.le hy)
      rcases le_or_gt 0 y with h | h
      · rwa [abs_of_nonneg h] at h1
      · rwa [abs_of_neg h, hP.φ_even] at h1
    simp [hφ]
  have hp_bdd_all : ∃ Mp : ℝ, 0 ≤ Mp ∧ ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j P.p y| ≤ Mp := by
    have heach : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ y : ℝ, |iteratedDeriv j P.p y| ≤ Mj := fun j => by
      have hp_j : ContDiff ℝ j P.p := by
        rw [hp_eq]
        exact (contDiff_succ_iff_deriv.mp (hP.b_smooth.of_le (by simp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2.neg
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hp_j.continuous_iteratedDeriv j le_rfl).continuousOn (s := Icc (-(P.hi + 1)) (P.hi + 1)))
      refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
      by_cases hy : y ∈ Icc (-(P.hi + 1)) (P.hi + 1)
      · exact (hM0 y hy).trans (le_max_left _ _)
      · have hout : P.hi < |y| := by
          by_contra hle; have := not_lt.mp hle; rw [abs_le] at this
          exact hy ⟨by linarith, by linarith⟩
        have hopen : IsOpen {t : ℝ | P.hi < |t|} := isOpen_lt continuous_const continuous_abs
        have hev : P.p =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hout] with t ht
          exact hp_supp t ht
        rw [hev.iteratedDeriv j |>.self_of_nhds, iteratedDeriv_zero_fun, abs_zero]
        exact le_max_right _ _
    choose Mf hMf_nn hMf_le using heach
    refine ⟨∑ j ∈ Finset.range (m + 1), Mf j, Finset.sum_nonneg fun j _ => hMf_nn j, fun j hj y => ?_⟩
    exact (hMf_le j y).trans (Finset.single_le_sum (fun i _ => hMf_nn i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨Mp, hMp_nn, hp_bdd⟩ := hp_bdd_all
  let R : ℝ := 2 * P.hi + 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let U_ext : ℝ → ℝ := fun y => -(1 / π) * ∫ u in (-R)..R, Real.log |u| * P.p (y - u)
  obtain ⟨hconv_cd, _, hconv_bdd⟩ := WaveFourier.contDiff_conv_integrable hR
    (integrableOn_log_abs R hR) hp_cd hMp_nn hp_bdd
  let IK : ℝ := ∫ u in (-R)..R, abs (Real.log |u|)
  let MU : ℝ := max ((1 / π) * (IK * Mp)) 1
  refine ⟨U_ext, Mp, MU, hMp_nn, le_max_right _ _, hp_cd, hp_bdd,
    contDiff_const.mul hconv_cd, fun j hj y => ?_, fun y hy => ?_⟩
  · dsimp only [U_ext]
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / π)]
    calc (1 / π) * |iteratedDeriv j (fun y' => ∫ u in (-R)..R, Real.log |u| * P.p (y' - u)) y|
        ≤ (1 / π) * (IK * Mp) := mul_le_mul_of_nonneg_left (hconv_bdd j hj y) (by positivity)
      _ ≤ MU := le_max_left _ _
  · unfold stripU
    dsimp only [U_ext]
    congr 1
    have hshift : ∫ z : ℝ, Real.log |y - z| * P.p z = ∫ u : ℝ, Real.log |u| * P.p (y - u) := by
      have h1 := integral_sub_left_eq_self (fun z : ℝ => Real.log |y - z| * P.p z) volume y
      simpa [sub_sub_cancel] using h1.symm
    rw [hshift, intervalIntegral.integral_of_le (by linarith)]
    symm
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ioc (-R) R
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hout : P.hi < |y - u| := by
        by_contra hle
        have h1 := not_lt.mp hle
        rw [abs_le] at h1
        exact hu ⟨by dsimp only [R]; linarith [hy.1, hy.2], by dsimp only [R]; linarith [hy.1, hy.2]⟩
      dsimp only
      rw [hp_supp (y - u) hout, mul_zero]

/-! ### Part 4: Shared endgame helpers & proofs of `Z1_bounds_torus` and `Z1_bounds` -/

/-- From uniform 1D `C^m(ℝ)` bounds on `u1, u2` and `U`, deduce a `CmLe` bound on any function
agreeing on `ℝ × E` with `-(cos x * ((U y * u1 y - μ * u2 y)/(U y² + μ²))) +
sin x * ((U y * u2 y + μ * u1 y)/(U y² + μ²))`. -/
lemma CmLe_of_u1_u2 {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {m : ℕ} {c MU Mu μ : ℝ} (hc : 0 < c) (hMU1 : 1 ≤ MU) (hMu : 0 ≤ Mu)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {U u1 u2 : ℝ → ℝ} (hU_cd : ContDiff ℝ m U) (hU_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j U y| ≤ MU)
    (hU_low : ∀ y ∈ P.E, c ≤ |U y|)
    (hu1_cd : ContDiff ℝ m u1) (hu1_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j u1 y| ≤ Mu)
    (hu2_cd : ContDiff ℝ m u2) (hu2_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j u2 y| ≤ Mu)
    {Z : ℝ × ℝ → ℝ}
    (hZ_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Z q = -(Real.cos q.1 * ((U q.2 * u1 q.2 - μ * u2 q.2) / (U q.2 ^ 2 + μ ^ 2))) +
        Real.sin q.1 * ((U q.2 * u2 q.2 + μ * u1 q.2) / (U q.2 ^ 2 + μ ^ 2))) :
    CmLe P m Z
      (2 * (2 ^ m * (2 ^ m * (2 ^ m * MU * Mu + Mu) * Cinv m (c ^ 2) (2 ^ m * MU * MU + 1)))) := by
  let Mden : ℝ := 2 ^ m * MU * MU + 1
  let Mnum : ℝ := 2 ^ m * MU * Mu + Mu
  let MF : ℝ := 2 ^ m * Mnum * Cinv m (c ^ 2) Mden
  have hMden1 : 1 ≤ Mden := by
    have : 0 ≤ 2 ^ m * MU * MU := by positivity
    show 1 ≤ 2 ^ m * MU * MU + 1; linarith
  have hMnum_nn : 0 ≤ Mnum := by positivity
  have hCinv_nn : 0 ≤ Cinv m (c ^ 2) Mden := Cinv_nonneg m (by positivity) (by linarith)
  have hMF_nn : 0 ≤ MF := by positivity
  have hden_pos : ∀ y : ℝ, U y ^ 2 + μ ^ 2 ≠ 0 := fun y => by positivity
  have hden_cd : ContDiff ℝ m (fun y => U y ^ 2 + μ ^ 2) := (hU_cd.pow 2).add contDiff_const
  have hinv_cd : ContDiff ℝ m (fun y => (U y ^ 2 + μ ^ 2)⁻¹) := hden_cd.inv hden_pos
  have hden_bdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j (fun t => U t ^ 2 + μ ^ 2) y| ≤ Mden := by
    intro j hj y
    have hsq_eq : (fun t : ℝ => U t ^ 2 + μ ^ 2) = (fun t => U t * U t) + fun _ => μ ^ 2 := by
      funext t; simp [sq]
    rw [hsq_eq, iteratedDeriv_add ((hU_cd.mul hU_cd).of_le (by exact_mod_cast hj)).contDiffAt
      contDiffAt_const]
    have hsq_le := iteratedDeriv_mul_le hU_cd.contDiffAt hU_cd.contDiffAt
      (by linarith) (by linarith) (fun i hi => hU_bdd i hi y) (fun i hi => hU_bdd i hi y) j hj
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at hsq_le ⊢
      have hμsq : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
      calc |U y * U y + μ ^ 2| ≤ |U y * U y| + |μ ^ 2| := abs_add_le _ _
        _ ≤ MU * MU + 1 := by rw [abs_of_nonneg (sq_nonneg μ)]; linarith
        _ ≤ Mden := by
          dsimp only [Mden]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
    | succ j' =>
      have hc0 : iteratedDeriv (j' + 1) (fun _ : ℝ => μ ^ 2) y = 0 := by
        rw [iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => μ ^ 2) = fun _ => 0 := by funext t; exact deriv_const t _
        rw [hd0, iteratedDeriv_zero_fun]
      rw [hc0, add_zero]
      have h1 : (2 : ℝ) ^ (j' + 1) * MU * MU ≤ 2 ^ m * MU * MU := by gcongr
      dsimp only [Mden]; linarith
  let Fre : ℝ → ℝ := fun y => (U y * u1 y - μ * u2 y) / (U y ^ 2 + μ ^ 2)
  let Fim : ℝ → ℝ := fun y => (U y * u2 y + μ * u1 y) / (U y ^ 2 + μ ^ 2)
  have hFre_cd : ContDiff ℝ m Fre :=
    ((hU_cd.mul hu1_cd).sub (contDiff_const.mul hu2_cd)).div hden_cd hden_pos
  have hFim_cd : ContDiff ℝ m Fim :=
    ((hU_cd.mul hu2_cd).add (contDiff_const.mul hu1_cd)).div hden_cd hden_pos
  have hFre_bdd : ∀ j ≤ m, ∀ y ∈ P.E, |iteratedDeriv j Fre y| ≤ MF := by
    intro j hj y hy
    have hfy : c ^ 2 ≤ U y ^ 2 + μ ^ 2 := by
      have hsq : c ^ 2 ≤ U y ^ 2 := by rw [← sq_abs (U y)]; exact pow_le_pow_left₀ hc.le (hU_low y hy) 2
      nlinarith [sq_nonneg μ]
    have hinv_le := abs_iteratedDeriv_inv_comp_le (by positivity : 0 < c ^ 2) hMden1 hden_cd hden_bdd hfy
    have hnum_le : ∀ i ≤ m, |iteratedDeriv i (fun t => U t * u1 t - μ * u2 t) y| ≤ Mnum := fun i hi => by
      have hsub := iteratedDeriv_sub
        (((hU_cd.mul hu1_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := y))
        ((((contDiff_const (c := μ)).mul hu2_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      change |iteratedDeriv i ((fun t => U t * u1 t) - fun t => μ * u2 t) y| ≤ Mnum
      rw [hsub]
      have h1 := iteratedDeriv_mul_le hU_cd.contDiffAt hu1_cd.contDiffAt (by linarith) hMu
        (fun k hk => hU_bdd k hk y) (fun k hk => hu1_bdd k hk y) i hi
      have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
      have h1' : |iteratedDeriv i (fun t => U t * u1 t) y| ≤ 2 ^ m * MU * Mu :=
        h1.trans (by gcongr)
      have h2 : |iteratedDeriv i (fun t => μ * u2 t) y| ≤ Mu := by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hμ0]
        calc μ * |iteratedDeriv i u2 y| ≤ 1 * Mu := mul_le_mul hμ1 (hu2_bdd i hi y) (abs_nonneg _) zero_le_one
          _ = Mu := one_mul Mu
      calc |iteratedDeriv i (fun t => U t * u1 t) y - iteratedDeriv i (fun t => μ * u2 t) y|
          ≤ |iteratedDeriv i (fun t => U t * u1 t) y| + |iteratedDeriv i (fun t => μ * u2 t) y| :=
            abs_sub _ _
        _ ≤ Mnum := by dsimp only [Mnum]; linarith
    have hFre_eq : Fre = fun t => (U t * u1 t - μ * u2 t) * (U t ^ 2 + μ ^ 2)⁻¹ := by
      funext t; simp [Fre, div_eq_mul_inv]
    rw [hFre_eq]
    have hmul := iteratedDeriv_mul_le ((hU_cd.mul hu1_cd).sub (contDiff_const.mul hu2_cd)).contDiffAt
      hinv_cd.contDiffAt hMnum_nn hCinv_nn hnum_le hinv_le j hj
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    exact hmul.trans (by dsimp only [MF]; gcongr)
  have hFim_bdd : ∀ j ≤ m, ∀ y ∈ P.E, |iteratedDeriv j Fim y| ≤ MF := by
    intro j hj y hy
    have hfy : c ^ 2 ≤ U y ^ 2 + μ ^ 2 := by
      have hsq : c ^ 2 ≤ U y ^ 2 := by rw [← sq_abs (U y)]; exact pow_le_pow_left₀ hc.le (hU_low y hy) 2
      nlinarith [sq_nonneg μ]
    have hinv_le := abs_iteratedDeriv_inv_comp_le (by positivity : 0 < c ^ 2) hMden1 hden_cd hden_bdd hfy
    have hnum_le : ∀ i ≤ m, |iteratedDeriv i (fun t => U t * u2 t + μ * u1 t) y| ≤ Mnum := fun i hi => by
      have hadd := iteratedDeriv_add
        (((hU_cd.mul hu2_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := y))
        ((((contDiff_const (c := μ)).mul hu1_cd).of_le (by exact_mod_cast hi)).contDiffAt (x := y))
      change |iteratedDeriv i ((fun t => U t * u2 t) + fun t => μ * u1 t) y| ≤ Mnum
      rw [hadd]
      have h1 := iteratedDeriv_mul_le hU_cd.contDiffAt hu2_cd.contDiffAt (by linarith) hMu
        (fun k hk => hU_bdd k hk y) (fun k hk => hu2_bdd k hk y) i hi
      have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
      have h1' : |iteratedDeriv i (fun t => U t * u2 t) y| ≤ 2 ^ m * MU * Mu :=
        h1.trans (by gcongr)
      have h2 : |iteratedDeriv i (fun t => μ * u1 t) y| ≤ Mu := by
        rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hμ0]
        calc μ * |iteratedDeriv i u1 y| ≤ 1 * Mu := mul_le_mul hμ1 (hu1_bdd i hi y) (abs_nonneg _) zero_le_one
          _ = Mu := one_mul Mu
      calc |iteratedDeriv i (fun t => U t * u2 t) y + iteratedDeriv i (fun t => μ * u1 t) y|
          ≤ |iteratedDeriv i (fun t => U t * u2 t) y| + |iteratedDeriv i (fun t => μ * u1 t) y| :=
            abs_add_le _ _
        _ ≤ Mnum := by dsimp only [Mnum]; linarith
    have hFim_eq : Fim = fun t => (U t * u2 t + μ * u1 t) * (U t ^ 2 + μ ^ 2)⁻¹ := by
      funext t; simp [Fim, div_eq_mul_inv]
    rw [hFim_eq]
    have hmul := iteratedDeriv_mul_le ((hU_cd.mul hu2_cd).add (contDiff_const.mul hu1_cd)).contDiffAt
      hinv_cd.contDiffAt hMnum_nn hCinv_nn hnum_le hinv_le j hj
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    exact hmul.trans (by dsimp only [MF]; gcongr)
  have hcm1 := CmLe_neg hlo hlt (CmLe_of_mul_fst_snd hlo hlt zero_le_one hMF_nn
    (Real.contDiff_cos.of_le le_top) hFre_cd (fun j _ x => abs_iteratedDeriv_cos_le j x) hFre_bdd)
  have hcm2 := CmLe_of_mul_fst_snd hlo hlt zero_le_one hMF_nn
    (Real.contDiff_sin.of_le le_top) hFim_cd (fun j _ x => abs_iteratedDeriv_sin_le j x) hFim_bdd
  have hsum := CmLe_add hlo hlt hcm1 hcm2
  have hCeq : (2 : ℝ) ^ m * 1 * MF + (2 : ℝ) ^ m * 1 * MF =
      2 * (2 ^ m * (2 ^ m * (2 ^ m * MU * Mu + Mu) * Cinv m (c ^ 2) (2 ^ m * MU * MU + 1))) := by
    dsimp only [MF, Mnum, Mden]; ring
  rw [hCeq] at hsum
  exact CmLe_congr hlo hlt hZ_eq hsum

/-- Folding an even-kernel integral over `[-π, π]` for an even function supported in `[lo, hi] ∪ [-hi, -lo]`. -/
lemma integral_even_kernel_even_fun {K f : ℝ → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hlt : lo ≤ hi) (hhi : hi ≤ π)
    (hK_even : ∀ v, K (-v) = K v) (hf_even : ∀ y, f (-y) = f y)
    (hf_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-hi) (-lo) → y ∉ Icc lo hi → f y = 0)
    (hK_int : ∀ y : ℝ, IntervalIntegrable (fun y' => K (y - y') * f y') volume (-π) π) (y : ℝ) :
    ∫ y' in (-π)..π, K (y - y') * f y' =
      ∫ y' in lo..hi, (K (|y| - y') + K (|y| + y')) * f y' := by
  have hint := hK_int y
  have hmono : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
      IntervalIntegrable (fun y' => K (y - y') * f y') volume a b := fun a b h1 h2 h3 =>
    hint.mono_set (by
      rw [uIcc_of_le h2, uIcc_of_le (by linarith [pi_pos])]
      exact Icc_subset_Icc h1 h3)
  have hsub1 := hmono (-π) (-hi) le_rfl (by linarith) (by linarith)
  have hsub2 := hmono (-hi) (-lo) (by linarith) (by linarith) (by linarith)
  have hsub3 := hmono (-lo) lo (by linarith) (by linarith) (by linarith)
  have hsub4 := hmono lo hi (by linarith) hlt hhi
  have hsub5 := hmono hi π (by linarith) hhi le_rfl
  have hsplit : ∫ y' in (-π)..π, K (y - y') * f y' =
      (∫ y' in (-π)..(-hi), K (y - y') * f y') +
      (∫ y' in (-hi)..(-lo), K (y - y') * f y') +
      (∫ y' in (-lo)..lo, K (y - y') * f y') +
      (∫ y' in lo..hi, K (y - y') * f y') +
      (∫ y' in hi..π, K (y - y') * f y') := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
      intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3,
      intervalIntegral.integral_add_adjacent_intervals ((hsub1.trans hsub2).trans hsub3) hsub4,
      intervalIntegral.integral_add_adjacent_intervals (((hsub1.trans hsub2).trans hsub3).trans hsub4) hsub5]
  have hzero1 : ∫ y' in (-π)..(-hi), K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ y' ∂(volume.restrict (Ioc (-π) (-hi))), K (y - y') * f y' = 0 := by
      have hne : ∀ᵐ y' : ℝ, y' ≠ -hi := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y' hy' hne'
      rw [hf_supp y' ⟨hy'.1.le, by linarith [hy'.2]⟩
        (fun h => hne' (le_antisymm hy'.2 h.1)) (fun h => by linarith [h.1, hy'.2]), mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hzero3 : ∫ y' in (-lo)..lo, K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ y' ∂(volume.restrict (Ioc (-lo) lo)), K (y - y') * f y' = 0 := by
      have hne : ∀ᵐ y' : ℝ, y' ≠ lo := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y' hy' hne'
      rw [hf_supp y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
        (fun h => by linarith [h.2, hy'.1]) (fun h => hne' (le_antisymm hy'.2 h.1)), mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hzero5 : ∫ y' in hi..π, K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y' hy' => ?_
    rw [hf_supp y' ⟨by linarith [hy'.1], hy'.2⟩ (fun h => by linarith [h.2, hy'.1])
      (fun h => by linarith [h.2, hy'.1]), mul_zero]
  have hneg : ∫ y' in (-hi)..(-lo), K (y - y') * f y' = ∫ y' in lo..hi, K (y + y') * f y' := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun y' => K (y - y') * f y') (a := lo) (b := hi)
    simp only [sub_neg_eq_add, hf_even] at hcomp
    exact hcomp.symm
  have hsub2' : IntervalIntegrable (fun y' => K (y + y') * f y') volume lo hi := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hsub2
    have h2 : IntegrableOn (fun y' => K (y - (-y')) * f (-y')) (Ico lo hi) := by
      have := h1.comp_neg
      rwa [Set.neg_Ioc, neg_neg, neg_neg] at this
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt]
    exact (h2.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun
      (fun y' _ => by dsimp only; rw [sub_neg_eq_add, hf_even]) measurableSet_Ioc
  rw [hsplit, hzero1, zero_add, hzero3, add_zero, hzero5, add_zero, hneg, add_comm,
    ← intervalIntegral.integral_add hsub4 hsub2']
  refine intervalIntegral.integral_congr fun y' _ => ?_
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]; ring
  · rw [abs_of_neg hy, show -y - y' = -(y + y') by ring, show -y + y' = -(y - y') by ring,
      hK_even (y + y'), hK_even (y - y')]; ring

/-- Folding an even-kernel integral over `[-π, π]` for an odd function supported in `[lo, hi] ∪ [-hi, -lo]`. -/
lemma integral_even_kernel_odd_fun {K f : ℝ → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hlt : lo ≤ hi) (hhi : hi ≤ π)
    (hK_even : ∀ v, K (-v) = K v) (hf_odd : ∀ y, f (-y) = -f y)
    (hf_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-hi) (-lo) → y ∉ Icc lo hi → f y = 0)
    (hK_int : ∀ y : ℝ, IntervalIntegrable (fun y' => K (y - y') * f y') volume (-π) π) (y : ℝ) :
    ∫ y' in (-π)..π, K (y - y') * f y' =
      Real.sign y * ∫ y' in lo..hi, (K (|y| - y') - K (|y| + y')) * f y' := by
  have hint := hK_int y
  have hmono : ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
      IntervalIntegrable (fun y' => K (y - y') * f y') volume a b := fun a b h1 h2 h3 =>
    hint.mono_set (by
      rw [uIcc_of_le h2, uIcc_of_le (by linarith [pi_pos])]
      exact Icc_subset_Icc h1 h3)
  have hsub1 := hmono (-π) (-hi) le_rfl (by linarith) (by linarith)
  have hsub2 := hmono (-hi) (-lo) (by linarith) (by linarith) (by linarith)
  have hsub3 := hmono (-lo) lo (by linarith) (by linarith) (by linarith)
  have hsub4 := hmono lo hi (by linarith) hlt hhi
  have hsub5 := hmono hi π (by linarith) hhi le_rfl
  have hsplit : ∫ y' in (-π)..π, K (y - y') * f y' =
      (∫ y' in (-π)..(-hi), K (y - y') * f y') +
      (∫ y' in (-hi)..(-lo), K (y - y') * f y') +
      (∫ y' in (-lo)..lo, K (y - y') * f y') +
      (∫ y' in lo..hi, K (y - y') * f y') +
      (∫ y' in hi..π, K (y - y') * f y') := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2,
      intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3,
      intervalIntegral.integral_add_adjacent_intervals ((hsub1.trans hsub2).trans hsub3) hsub4,
      intervalIntegral.integral_add_adjacent_intervals (((hsub1.trans hsub2).trans hsub3).trans hsub4) hsub5]
  have hzero1 : ∫ y' in (-π)..(-hi), K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ y' ∂(volume.restrict (Ioc (-π) (-hi))), K (y - y') * f y' = 0 := by
      have hne : ∀ᵐ y' : ℝ, y' ≠ -hi := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y' hy' hne'
      rw [hf_supp y' ⟨hy'.1.le, by linarith [hy'.2]⟩
        (fun h => hne' (le_antisymm hy'.2 h.1)) (fun h => by linarith [h.1, hy'.2]), mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hzero3 : ∫ y' in (-lo)..lo, K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ y' ∂(volume.restrict (Ioc (-lo) lo)), K (y - y') * f y' = 0 := by
      have hne : ∀ᵐ y' : ℝ, y' ≠ lo := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with y' hy' hne'
      rw [hf_supp y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
        (fun h => by linarith [h.2, hy'.1]) (fun h => hne' (le_antisymm hy'.2 h.1)), mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hzero5 : ∫ y' in hi..π, K (y - y') * f y' = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y' hy' => ?_
    rw [hf_supp y' ⟨by linarith [hy'.1], hy'.2⟩ (fun h => by linarith [h.2, hy'.1])
      (fun h => by linarith [h.2, hy'.1]), mul_zero]
  have hneg : ∫ y' in (-hi)..(-lo), K (y - y') * f y' = ∫ y' in lo..hi, -(K (y + y') * f y') := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun y' => K (y - y') * f y') (a := lo) (b := hi)
    simp only [sub_neg_eq_add, hf_odd, mul_neg] at hcomp
    exact hcomp.symm
  have hsub2' : IntervalIntegrable (fun y' => -(K (y + y') * f y')) volume lo hi := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hsub2
    have h2 : IntegrableOn (fun y' => K (y - (-y')) * f (-y')) (Ico lo hi) := by
      have := h1.comp_neg
      rwa [Set.neg_Ioc, neg_neg, neg_neg] at this
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt]
    exact (h2.congr_set_ae Ico_ae_eq_Ioc.symm).congr_fun
      (fun y' _ => by dsimp only; rw [sub_neg_eq_add, hf_odd, mul_neg]) measurableSet_Ioc
  rw [hsplit, hzero1, zero_add, hzero3, add_zero, hzero5, add_zero, hneg, add_comm,
    ← intervalIntegral.integral_add hsub4 hsub2', ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y' _ => ?_
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy, abs_of_neg hy, show -y - y' = -(y + y') by ring,
      show -y + y' = -(y - y') by ring, hK_even (y + y'), hK_even (y - y')]; ring
  · rw [Real.sign_zero, zero_mul, zero_sub, zero_add, hK_even y']; ring
  · rw [Real.sign_of_pos hy, abs_of_pos hy]; ring

private lemma CbootStep_nonneg {κ₀ M : ℝ} (_hκ₀ : 0 < κ₀) (hM : 0 ≤ M) (s : ℕ) :
    0 ≤ WaveFourier.CbootStep κ₀ M s := by
  induction s with
  | zero => simp [WaveFourier.CbootStep]
  | succ k ih =>
    simp only [WaveFourier.CbootStep]
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have h1 : 0 ≤ WaveFourier.Cw1 (k + 1) := (WaveFourier.Cw1_pos (k + 1)).le
    have hmax : (0 : ℝ) ≤ max (1 / κ₀) 1 := le_trans zero_le_one (le_max_right _ _)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h2p h1) hM))
        (mul_nonneg hmax ih))
      (mul_nonneg (Real.sqrt_nonneg _) h1)

/-- Uniform-`L₀` version of `Z1_bounds_torus_core`: the threshold `max 1 μ₀⁻¹` is independent of `m`. -/
theorem Z1_bounds_torus_unif {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ Cm : ℝ, ∀ (L : ℝ) (q Pv : ℝ → ℝ), max 1 μ₀⁻¹ ≤ L →
      (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv →
      CmLe (fam (L ^ 12)⁻¹) m
        (fun p : ℝ × ℝ =>
          -(Real.cos p.1 * ((L ^ 12)⁻¹ * ((torusShear (fam (L ^ 12)⁻¹)).Gev 1
            (fun t => (fam (L ^ 12)⁻¹).φ t * q t) |p.2| * torusU (fam (L ^ 12)⁻¹) p.2 -
            (L ^ 12)⁻¹ * (Real.sign p.2 * (torusShear (fam (L ^ 12)⁻¹)).God 1
              (fun t => (fam (L ^ 12)⁻¹).φ t * Pv t) |p.2|)) /
            (torusU (fam (L ^ 12)⁻¹) p.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
          Real.sin p.1 * ((L ^ 12)⁻¹ * (Real.sign p.2 * (torusShear (fam (L ^ 12)⁻¹)).God 1
            (fun t => (fam (L ^ 12)⁻¹).φ t * Pv t) |p.2| * torusU (fam (L ^ 12)⁻¹) p.2 +
            (L ^ 12)⁻¹ * (torusShear (fam (L ^ 12)⁻¹)).Gev 1
              (fun t => (fam (L ^ 12)⁻¹).φ t * q t) |p.2|) /
            (torusU (fam (L ^ 12)⁻¹) p.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) Cm := by
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hc : 0 < c := hF.c_pos
  obtain ⟨Mp, MU, hMp_nn, hMU1, hPU⟩ := squareFam_torusP_and_U_smooth hF (m + 3)
  obtain ⟨Cφ0, hCφ0⟩ := hF.smooth 0
  set Cφ : ℝ := max Cφ0 1
  have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set B0 : ℝ := Cφ * √(max (2 * C') (1 / c))
  have hB0_nn : 0 ≤ B0 := by positivity
  set Mden3 : ℝ := 2 ^ (m + 3) * MU * MU + 1
  set Ma : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mp * MU) * Cinv (m + 3) (c ^ 2) Mden3
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]
    have := Cinv_nonneg (m + 3) (by positivity : 0 < c ^ 2) (by positivity : 0 ≤ Mden3)
    positivity
  set Mu : ℝ := WaveFourier.Cemb * (max (1 / (1 : ℝ)) 1 * WaveFourier.CbootStep 1 Ma m) *
    (B0 / √(2 * π) + 0)
  have hMu_nn : 0 ≤ Mu := by
    dsimp only [Mu]
    have h1 := WaveFourier.Cemb_pos.le
    have h2 : 0 ≤ WaveFourier.CbootStep 1 Ma m := CbootStep_nonneg one_pos hMa_nn m
    have h3 : (0 : ℝ) ≤ max (1 / (1 : ℝ)) 1 := by norm_num
    have h4 : 0 ≤ B0 / √(2 * π) + 0 := by positivity
    exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) h4
  set Cm : ℝ := 2 * (2 ^ m * (2 ^ m * (2 ^ m * MU * Mu + Mu) * Cinv m (c ^ 2) (2 ^ m * MU * MU + 1)))
  refine ⟨Cm, fun L q Pv hL hcrit => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ0 : 0 < μ := by positivity
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  have hμ1 : μ ≤ 1 := (inv_anti₀ hL0 hpow).trans (inv_le_one_of_one_le₀ hL1)
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨hμ0, (inv_anti₀ hL0 hpow).trans ?_⟩
    rw [inv_le_comm₀ hL0 hF.μ₀_pos]
    exact (le_max_right _ _).trans hL
  set P : Profile := fam μ
  set S : Shear := torusShear P
  have hP : P.IsTorus := hF.torus μ hμ_mem
  have hlo : P.lo = a := hF.lo_eq μ hμ_mem
  have hhi : P.hi = π - a := hF.hi_eq μ hμ_mem
  have hlo_pos : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hhi_le : P.hi ≤ π := hP.hi_lt_pi.le
  obtain ⟨hP_cd3, hP_bdd3, hU_cd3, hU_bdd3⟩ := hPU μ hμ_mem
  -- Uniform `L²` bounds on `μ q` and `μ Pv` from `hF.first`, `hF.first_unique`, `hF.forms`
  obtain ⟨q', Pv', hcr', _, hproj', _⟩ := hF.first μ hμ_mem
  obtain ⟨_, hq_ae, _⟩ := hF.first_unique μ hμ_mem μ μ q q' Pv Pv' hcrit hcr'
  have hforms := hF.forms μ hμ_mem 1 le_rfl
  have hw_ip_P : S.ip (fun y => μ * q y) Pv = 1 := by
    have h1 : S.ip q (S.opD 1 0 q) = -μ * S.ip q Pv := by
      rw [WaveKernel.ip_congr_ae_right hlt.le hcrit.eqD, WaveKernel.ip_smul_right]
    have h2 : -μ * S.ip q Pv = -1 := h1.symm.trans hcrit.norm
    rw [WaveKernel.ip_smul_left]; linarith
  have hP_ip : S.ip Pv Pv ≤ 1 / c := by
    have hK_low : c * S.ip Pv Pv ≤ S.ip Pv (S.opK 1 0 Pv) := by
      simpa [S, P, Nat.cast_one] using (hforms Pv hcrit.P_L2).2.2.2.1
    have hKP : S.ip Pv (S.opK 1 0 Pv) = 1 := by
      rw [WaveKernel.ip_congr_ae_right hlt.le hcrit.eqK, WaveKernel.ip_smul_right,
        WaveKernel.ip_symm Pv q, ← WaveKernel.ip_smul_left]
      exact hw_ip_P
    rw [hKP] at hK_low
    rwa [le_div_iff₀ hc, mul_comm]
  have hq_ip : S.ip (fun y => μ * q y) (fun y => μ * q y) ≤ 2 * C' := by
    have hqq : S.ip q q = S.ip q' q' := by
      rw [WaveKernel.ip_congr_ae_left hlt.le hq_ae, WaveKernel.ip_congr_ae_right hlt.le hq_ae]
    have hPP_nn : 0 ≤ S.ip Pv' Pv' := WaveKernel.ip_nonneg hlt.le Pv'
    have h1 : μ / 2 * (S.ip q' q' + S.ip Pv' Pv') ≤ C' / μ :=
      hproj'.trans (div_le_div_of_nonneg_right (le_max_left _ _) hμ0.le)
    have h2 : μ ^ 2 * S.ip q' q' ≤ 2 * C' := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * μ)
      have hL_eq : 2 * μ * (μ / 2 * (S.ip q' q' + S.ip Pv' Pv')) =
          μ ^ 2 * S.ip q' q' + μ ^ 2 * S.ip Pv' Pv' := by ring
      have hR_eq : 2 * μ * (C' / μ) = 2 * C' := by field_simp
      rw [hL_eq, hR_eq] at hmul
      nlinarith [sq_nonneg μ]
    rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right, ← mul_assoc, ← sq, hqq]
    exact h2
  have hμP_ip : S.ip (fun y => μ * Pv y) (fun y => μ * Pv y) ≤ 1 / c := by
    rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right, ← mul_assoc, ← sq]
    have hμsq : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
    have hnn := WaveKernel.ip_nonneg (S := S) hlt.le Pv
    calc μ ^ 2 * S.ip Pv Pv ≤ 1 * (1 / c) := mul_le_mul hμsq hP_ip hnn zero_le_one
      _ = 1 / c := one_mul _
  -- Build even/odd functions `g1, g2` supported in `P.E ⊆ [-π, π]`
  open Classical in
  let g1 : ℝ → ℝ := fun y => if y ∈ P.E then μ * P.φ y * q |y| else 0
  open Classical in
  let g2 : ℝ → ℝ := fun y => if y ∈ P.E then μ * Real.sign y * P.φ y * Pv |y| else 0
  have hE_neg : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hg1_even : ∀ y, g1 (-y) = g1 y := fun y => by
    dsimp only [g1]; simp only [hE_neg, hP.φ_even, abs_neg]
  have hg2_odd : ∀ y, g2 (-y) = -g2 y := fun y => by
    dsimp only [g2]; simp only [hE_neg, hP.φ_even, abs_neg, Real.sign_neg]
    split_ifs <;> ring
  have hg1_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi → g1 y = 0 :=
    fun y _ h1 h2 => by
      have hnot : y ∉ P.E := by
        rw [WaveCosine.profile_E_eq_union hlo_pos]; exact not_or.mpr ⟨h1, h2⟩
      simp [g1, hnot]
  have hg2_supp : ∀ y ∈ Icc (-π) π, y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi → g2 y = 0 :=
    fun y _ h1 h2 => by
      have hnot : y ∉ P.E := by
        rw [WaveCosine.profile_E_eq_union hlo_pos]; exact not_or.mpr ⟨h1, h2⟩
      simp [g2, hnot]
  have hφ_abs_le : ∀ y : ℝ, |P.φ y| ≤ Cφ := fun y =>
    (hCφ0 μ hμ_mem y).trans (le_max_left _ _)
  -- Helper: `MemLp` on `Icc (-π) π` and `L²` norm bound via `memLp_two_iff_integrable_sq`
  have hg_memLp : ∀ (f : ℝ → ℝ) (s : ℝ → ℝ),
      (∀ y, |s y| ≤ 1) → Measurable s →
      S.L2 f →
      MemLp (fun y => open Classical in if y ∈ P.E then μ * s y * P.φ y * f |y| else 0) 2
        (volume.restrict (Icc (-π) π)) ∧
      ∫ y in (-π)..π, (open Classical in if y ∈ P.E then μ * s y * P.φ y * f |y| else 0) ^ 2 ≤
        Cφ ^ 2 * S.ip (fun y => μ * f y) (fun y => μ * f y) := by
    intro f s hs_le hs_meas hf_L2
    let h : ℝ → ℝ := fun y => open Classical in if y ∈ P.E then μ * s y * P.φ y * f |y| else 0
    have hE_meas : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo_pos
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo_pos
    have hmp_neg : MeasurePreserving Neg.neg (volume.restrict (Icc (-P.hi) (-P.lo)))
        (volume.restrict P.Eplus) := by
      refine ⟨measurable_neg, ?_⟩
      have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := P.Eplus)
      have hpre : Neg.neg ⁻¹' P.Eplus = Icc (-P.hi) (-P.lo) := by
        ext x; simp only [mem_preimage, Profile.Eplus, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
      rw [hpre] at h1
      exact h1.map_eq
    have hf_abs_meas_pos : AEStronglyMeasurable (fun y => f |y|) (volume.restrict (Icc P.lo P.hi)) := by
      refine hf_L2.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)]
    have hf_abs_meas_neg : AEStronglyMeasurable (fun y => f |y|) (volume.restrict (Icc (-P.hi) (-P.lo))) := by
      have h1 := hf_L2.aestronglyMeasurable.comp_measurePreserving hmp_neg
      refine h1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      dsimp only [Function.comp_def]
      rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hlo_pos))]
    have hmeas_pos : AEStronglyMeasurable h (volume.restrict (Icc P.lo P.hi)) := by
      have hprod : AEStronglyMeasurable (fun y => μ * s y * P.φ y * f |y|) (volume.restrict (Icc P.lo P.hi)) :=
        ((measurable_const.mul hs_meas).mul hP.φ_smooth.continuous.measurable).aestronglyMeasurable.mul hf_abs_meas_pos
      refine hprod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inr hy
      simp [h, hyE]
    have hmeas_neg : AEStronglyMeasurable h (volume.restrict (Icc (-P.hi) (-P.lo))) := by
      have hprod : AEStronglyMeasurable (fun y => μ * s y * P.φ y * f |y|) (volume.restrict (Icc (-P.hi) (-P.lo))) :=
        ((measurable_const.mul hs_meas).mul hP.φ_smooth.continuous.measurable).aestronglyMeasurable.mul hf_abs_meas_neg
      refine hprod.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inl hy
      simp [h, hyE]
    have hmeas_E : AEStronglyMeasurable h (volume.restrict P.E) := by
      rw [hE_eq, aestronglyMeasurable_union_iff]; exact ⟨hmeas_neg, hmeas_pos⟩
    have hmeas_Icc : AEStronglyMeasurable h (volume.restrict (Icc (-π) π)) := by
      have hmeas_c : AEStronglyMeasurable h (volume.restrict P.Eᶜ) := by
        refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
        filter_upwards [ae_restrict_mem hE_meas.compl] with y hy
        have hnot : y ∉ P.E := hy
        simp [h, hnot]
      have hsub : Icc (-π) π ⊆ P.E ∪ P.Eᶜ := fun _ _ => Classical.em _
      exact (aestronglyMeasurable_union_iff.mpr ⟨hmeas_E, hmeas_c⟩).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hsq_pos : IntegrableOn (fun y => h y ^ 2) (Icc P.lo P.hi) := by
      have hdom : IntegrableOn (fun y => Cφ ^ 2 * (μ * f y) ^ 2) (Icc P.lo P.hi) :=
        (hf_L2.const_mul μ).integrable_sq.const_mul (Cφ ^ 2)
      refine hdom.mono' (hmeas_pos.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
      have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inr hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [h, hyE, ↓reduceIte, abs_of_pos hy_pos]
      have hsp : (s y * P.φ y) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s y * P.φ y), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le y) (hφ_abs_le y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s y * P.φ y * f y) ^ 2 = (s y * P.φ y) ^ 2 * (μ * f y) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    have hsq_neg : IntegrableOn (fun y => h y ^ 2) (Icc (-P.hi) (-P.lo)) := by
      have hdom0 : IntegrableOn (fun y => Cφ ^ 2 * (μ * f (-y)) ^ 2) (Icc (-P.hi) (-P.lo)) :=
        (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
          ((hf_L2.const_mul μ).integrable_sq.const_mul (Cφ ^ 2))
      refine hdom0.mono' (hmeas_neg.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_neg : y < 0 := lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hlo_pos)
      have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inl hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [h, hyE, ↓reduceIte, abs_of_neg hy_neg]
      have hsp : (s y * P.φ y) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s y * P.φ y), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le y) (hφ_abs_le y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s y * P.φ y * f (-y)) ^ 2 = (s y * P.φ y) ^ 2 * (μ * f (-y)) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    have hsq_E : IntegrableOn (fun y => h y ^ 2) P.E := by
      rw [hE_eq]; exact hsq_neg.union hsq_pos
    have hsq_Icc : IntegrableOn (fun y => h y ^ 2) (Icc (-π) π) := by
      have hsq_c : IntegrableOn (fun y => h y ^ 2) P.Eᶜ := by
        refine (integrable_zero _ _ _).congr ?_
        filter_upwards [ae_restrict_mem hE_meas.compl] with y hy
        have hnot : y ∉ P.E := hy
        simp [h, hnot]
      have hsub : Icc (-π) π ⊆ P.E ∪ P.Eᶜ := fun _ _ => Classical.em _
      exact (hsq_E.union hsq_c).mono_set hsub
    have hIcc_L2 : MemLp h 2 (volume.restrict (Icc (-π) π)) :=
      (memLp_two_iff_integrable_sq hmeas_Icc).mpr hsq_Icc
    refine ⟨hIcc_L2, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), setIntegral_congr_set Ioc_ae_eq_Icc]
    have hE_sub : P.E ⊆ Icc (-π) π := by
      intro y hy; rw [hE_eq] at hy
      rcases hy with hy | hy <;> exact ⟨by linarith [hy.1, hhi_le], by linarith [hy.2, hhi_le]⟩
    have hset_eq : ∫ y in Icc (-π) π, h y ^ 2 = ∫ y in P.E, h y ^ 2 := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hE_sub ?_
      exact ae_of_all _ fun y hy => by simp [h, hy.2]
    have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
    rw [hset_eq, hE_eq, setIntegral_union hdisj measurableSet_Icc hsq_neg hsq_pos]
    have hpos_le : ∫ y in Icc P.lo P.hi, h y ^ 2 ≤ Cφ ^ 2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2 := by
      rw [intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
      refine setIntegral_mono_on hsq_pos ((hf_L2.const_mul μ).integrable_sq.const_mul _)
        measurableSet_Icc fun y hy => ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
      have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inr hy
      simp only [h, hyE, ↓reduceIte, abs_of_pos hy_pos]
      have hsp : (s y * P.φ y) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s y * P.φ y), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le y) (hφ_abs_le y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s y * P.φ y * f y) ^ 2 = (s y * P.φ y) ^ 2 * (μ * f y) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    have hneg_le : ∫ y in Icc (-P.hi) (-P.lo), h y ^ 2 ≤ Cφ ^ 2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2 := by
      have hrefl : ∫ y in Icc (-P.hi) (-P.lo), h y ^ 2 = ∫ y in Icc P.lo P.hi, h (-y) ^ 2 := by
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
        have hcomp := intervalIntegral.integral_comp_neg (f := fun y => h y ^ 2) (a := P.lo) (b := P.hi)
        exact hcomp.symm
      rw [hrefl, intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul]
      have hmp_pos : MeasurePreserving Neg.neg (volume.restrict (Icc P.lo P.hi))
          (volume.restrict (Icc (-P.hi) (-P.lo))) := by
        refine ⟨measurable_neg, ?_⟩
        have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Icc (-P.hi) (-P.lo))
        have hpre : Neg.neg ⁻¹' Icc (-P.hi) (-P.lo) = Icc P.lo P.hi := by
          ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
        rw [hpre] at h1
        exact h1.map_eq
      have hneg_sq_int : IntegrableOn (fun y => h (-y) ^ 2) (Icc P.lo P.hi) :=
        (hmp_pos.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hsq_neg
      refine setIntegral_mono_on hneg_sq_int ((hf_L2.const_mul μ).integrable_sq.const_mul _)
        measurableSet_Icc fun y hy => ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
      have hyE : -y ∈ P.E := by rw [hE_neg, hE_eq]; exact Or.inr hy
      simp only [h, hyE, ↓reduceIte, abs_neg, abs_of_pos hy_pos, hP.φ_even]
      have hsp : (s (-y) * P.φ y) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s (-y) * P.φ y), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le (-y)) (hφ_abs_le y) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s (-y) * P.φ y * f y) ^ 2 = (s (-y) * P.φ y) ^ 2 * (μ * f y) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    have hip_eq : S.ip (fun y => μ * f y) (fun y => μ * f y) =
        2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2 := by
      unfold Shear.ip; simp only [sq]; rfl
    rw [hip_eq, show Cφ ^ 2 * (2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2) =
      (Cφ ^ 2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2) + (Cφ ^ 2 * ∫ y in P.lo..P.hi, (μ * f y) ^ 2) by ring]
    exact add_le_add hneg_le hpos_le
  have hsign_meas : Measurable Real.sign := by
    have : Real.sign = fun y : ℝ => if 0 < y then (1 : ℝ) else if y < 0 then -1 else 0 := by
      funext y; rcases lt_trichotomy y 0 with hy | rfl | hy
      · rw [Real.sign_of_neg hy, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hy.le)),
          ite_eq_left_iff.mpr (fun h => absurd hy h)]
      · simp
      · rw [Real.sign_of_pos hy, ite_eq_left_iff.mpr (fun h => absurd hy h)]
    rw [this]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hg1_pair := hg_memLp q (fun _ => 1) (fun _ => by norm_num) measurable_const hcrit.q_L2
  have hg2_pair := hg_memLp Pv Real.sign (fun y => by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]; norm_num
    · simp
    · rw [Real.sign_of_pos hy]; norm_num) hsign_meas hcrit.P_L2
  have hg1_L2 : MemLp g1 2 (volume.restrict (Icc (-π) π)) := by
    simpa only [g1, mul_one] using hg1_pair.1
  have hg2_L2 : MemLp g2 2 (volume.restrict (Icc (-π) π)) := hg2_pair.1
  have hg1_n : ∫ y in (-π)..π, g1 y ^ 2 ≤ B0 ^ 2 := by
    have h1 : ∫ y in (-π)..π, g1 y ^ 2 ≤ Cφ ^ 2 * S.ip (fun y => μ * q y) (fun y => μ * q y) := by
      simpa only [g1, mul_one] using hg1_pair.2
    refine h1.trans ?_
    rw [show B0 ^ 2 = Cφ ^ 2 * max (2 * C') (1 / c) by
      dsimp only [B0]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact mul_le_mul_of_nonneg_left (hq_ip.trans (le_max_left _ _)) (sq_nonneg _)
  have hg2_n : ∫ y in (-π)..π, g2 y ^ 2 ≤ B0 ^ 2 := by
    refine hg2_pair.2.trans ?_
    rw [show B0 ^ 2 = Cφ ^ 2 * max (2 * C') (1 / c) by
      dsimp only [B0]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact mul_le_mul_of_nonneg_left (hμP_ip.trans (le_max_right _ _)) (sq_nonneg _)
  -- Convolution identities `gkerTRawConv 1 g1 y = μ * S.Gev 1 (φ * q) |y|` and similarly for `g2`
  have hK_memLp : ∀ y : ℝ, MemLp (fun y' => WaveFourier.gkerTRaw 1 (y - y')) 2
      (volume.restrict (Icc (-π) π)) := fun y => by
    have hC := WaveFourier.gkerTRaw_sub_memLp one_pos y
    exact hC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hC.aestronglyMeasurable)
      (Eventually.of_forall fun y' => by simp)
  have hu1_eq : ∀ y : ℝ, WaveFourier.gkerTRawConv 1 g1 y =
      μ * S.Gev 1 (fun t => P.φ t * q t) |y| := fun y => by
    unfold WaveFourier.gkerTRawConv
    rw [integral_even_kernel_even_fun hlo_pos hlt.le hhi_le (WaveFourier.gkerTRaw_even 1) hg1_even
      hg1_supp (fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hK_memLp z).integrable_mul hg1_L2)) y]
    unfold Shear.Gev
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo_pos hy'.1
    have hy'E : y' ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo_pos]; exact Or.inr hy'
    simp only [g1, hy'E, ↓reduceIte, abs_of_pos hy'pos]
    change (gkerT 1 (|y| - y') + gkerT 1 (|y| + y')) * (μ * P.φ y' * q y') =
      μ * ((gkerT 1 (|y| - y') + gkerT 1 (|y| + y')) * (P.φ y' * q y'))
    ring
  have hu2_eq : ∀ y : ℝ, WaveFourier.gkerTRawConv 1 g2 y =
      μ * Real.sign y * S.God 1 (fun t => P.φ t * Pv t) |y| := fun y => by
    unfold WaveFourier.gkerTRawConv
    rw [integral_even_kernel_odd_fun hlo_pos hlt.le hhi_le (WaveFourier.gkerTRaw_even 1) hg2_odd
      hg2_supp (fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hK_memLp z).integrable_mul hg2_L2)) y]
    unfold Shear.God
    rw [mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo_pos hy'.1
    have hy'E : y' ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo_pos]; exact Or.inr hy'
    simp only [g2, hy'E, ↓reduceIte, abs_of_pos hy'pos, Real.sign_of_pos hy'pos]
    change Real.sign y * ((gkerT 1 (|y| - y') - gkerT 1 (|y| + y')) * (μ * 1 * P.φ y' * Pv y')) =
      μ * (Real.sign y * ((gkerT 1 (|y| - y') - gkerT 1 (|y| + y')) * (P.φ y' * Pv y')))
    ring
  -- Smooth `2π`-periodic multipliers `a1, a2`
  have hU_low_E : ∀ y ∈ P.E, c ≤ |torusU P y| := fun y hy => by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo_pos
    rw [hE_eq] at hy
    rcases hy with hy | hy
    · have h1 := hF.U_lower μ hμ_mem (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [hF.U_odd μ hμ_mem y] at h1
      have : -torusU P y ≤ |torusU P y| := neg_le_abs _
      linarith
    · exact (hF.U_lower μ hμ_mem y hy).trans (le_abs_self _)
  have hsupp_U : ∀ y : ℝ, |torusU P y| < c → torusP P y = 0 := by
    intro y hy
    set y₀ := toIocMod Real.two_pi_pos (-π) y
    have hy₀_mem : y₀ ∈ Ioc (-π) π := by
      have h := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      rwa [show -π + 2 * π = π by ring] at h
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) y
    have hy_eq : y = y₀ + (k : ℝ) * (2 * π) := by
      have h' : y₀ - y = -(k : ℝ) * (2 * π) := by simp [y₀, k, zsmul_eq_mul]
      linarith
    have hU_eq : torusU P y = torusU P y₀ := by
      rw [hy_eq]; simpa [zsmul_eq_mul] using (torusU_periodic hP).int_mul k y₀
    have hp_eq : torusP P y = torusP P y₀ := by
      rw [hy_eq]; simpa [zsmul_eq_mul] using (torusP_periodic hP).int_mul k y₀
    rw [hU_eq] at hy
    rw [hp_eq]
    have hnotE : y₀ ∉ P.E := fun hmem => not_le.mpr hy (hU_low_E y₀ hmem)
    have hnotIoo : |y₀| ∉ Ioo P.lo P.hi := fun hmem => hnotE ⟨hmem.1.le, hmem.2.le⟩
    have hφ0 : P.φ y₀ = 0 := by
      rcases le_or_gt 0 y₀ with h | h
      · rw [abs_of_nonneg h] at hnotIoo
        exact hP.φ_zero y₀ ⟨h, hy₀_mem.2⟩ hnotIoo
      · rw [abs_of_neg h] at hnotIoo
        rw [← hP.φ_even]
        exact hP.φ_zero (-y₀) ⟨by linarith, by linarith [hy₀_mem.1]⟩ hnotIoo
    simp [torusP, hφ0]
  obtain ⟨ha1_cd, ha2_cd, ha1_bdd, ha2_bdd⟩ :=
    contDiff_and_bounds_coeff_a12 hc hMU1 hMp_nn hμ0 hμ1 hU_cd3 hU_bdd3 hP_cd3 hP_bdd3 hsupp_U
  let a1 : ℝ → ℝ := fun y => torusP P y * torusU P y / (torusU P y ^ 2 + μ ^ 2)
  let a2 : ℝ → ℝ := fun y => μ * torusP P y / (torusU P y ^ 2 + μ ^ 2)
  have ha1_per : Function.Periodic a1 (2 * π) := fun y => by
    dsimp only [a1]; rw [torusP_periodic hP y, torusU_periodic hP y]
  have ha2_per : Function.Periodic a2 (2 * π) := fun y => by
    dsimp only [a2]; rw [torusP_periodic hP y, torusU_periodic hP y]
  -- A.e. coupled equations on `Icc (-π) π`
  have heq_pos : ∀ᵐ y ∂(volume.restrict P.Eplus),
      g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
      g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcrit.eqD, hcrit.eqK] with y hy hD hK
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
    have hyE : y ∈ P.E := by rw [WaveCosine.profile_E_eq_union hlo_pos]; exact Or.inr hy
    have hU_pos : 0 < torusU P y := lt_of_lt_of_le hc (hF.U_lower μ hμ_mem y hy)
    have hUB : |S.UB 0 y| = torusU P y := by
      simp only [S, torusShear, Shear.UB, zero_mul, add_zero, abs_of_pos hU_pos]
    have hSP : S.P = P := rfl
    simp only [Shear.opD, Shear.opK, hUB, hSP] at hD hK
    have hp_y : torusP P y = P.φ y ^ 2 := by
      rw [torusP_eq_p_on_Icc hP ⟨by linarith [hy.1, pi_pos], by linarith [hy.2, hhi_le]⟩]
      simp [Profile.p, Real.sign_of_pos hy_pos]
    have hg1_y : g1 y = μ * P.φ y * q y := by simp [g1, hyE, abs_of_pos hy_pos]
    have hg2_y : g2 y = μ * P.φ y * Pv y := by simp [g2, hyE, abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
    have hu1_y : WaveFourier.gkerTRawConv 1 g1 y = μ * S.Gev 1 (fun t => P.φ t * q t) y := by
      rw [hu1_eq y, abs_of_pos hy_pos]
    have hu2_y : WaveFourier.gkerTRawConv 1 g2 y = μ * S.God 1 (fun t => P.φ t * Pv t) y := by
      rw [hu2_eq y, abs_of_pos hy_pos, Real.sign_of_pos hy_pos, mul_one]
    have hden : torusU P y ^ 2 + μ ^ 2 ≠ 0 := by positivity
    rw [hg1_y, hg2_y, hu1_y, hu2_y]
    simp only [a1, a2, hp_y, add_zero]
    constructor
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hden]
      linear_combination (μ * P.φ y * torusU P y) * hD - (μ ^ 2 * P.φ y) * hK
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden]
      linear_combination (μ * P.φ y * torusU P y) * hK + (μ ^ 2 * P.φ y) * hD
  have heq_neg : ∀ᵐ y ∂(volume.restrict (Icc (-P.hi) (-P.lo))),
      g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
      g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-P.hi) (-P.lo)))
        (volume.restrict P.Eplus) := by
      refine ⟨measurable_neg, ?_⟩
      have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := P.Eplus)
      have hpre : Neg.neg ⁻¹' P.Eplus = Icc (-P.hi) (-P.lo) := by
        ext x; simp only [mem_preimage, Profile.Eplus, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
      rw [hpre] at h1
      exact h1.map_eq
    have hpull := hmp.quasiMeasurePreserving.ae heq_pos
    filter_upwards [hpull] with y hy
    have hU_neg : torusU P (-y) = -torusU P y := hF.U_odd μ hμ_mem y
    have hp_neg : torusP P (-y) = -torusP P y := by
      unfold torusP; rw [Real.sin_neg, Real.sign_neg, hP.φ_even]; ring
    have ha1_neg : a1 (-y) = a1 y := by
      dsimp only [a1]; rw [hp_neg, hU_neg]; ring
    have ha2_neg : a2 (-y) = -a2 y := by
      dsimp only [a2]; rw [hp_neg, hU_neg]; ring
    have hu1_neg : WaveFourier.gkerTRawConv 1 g1 (-y) = WaveFourier.gkerTRawConv 1 g1 y := by
      rw [hu1_eq, hu1_eq, abs_neg]
    have hu2_neg : WaveFourier.gkerTRawConv 1 g2 (-y) = -WaveFourier.gkerTRawConv 1 g2 y := by
      rw [hu2_eq, hu2_eq, abs_neg, Real.sign_neg]; ring
    rw [hg1_even, hg2_odd, ha1_neg, ha2_neg, hu1_neg, hu2_neg] at hy
    constructor <;> linarith [hy.1, hy.2]
  have heq_all : ∀ᵐ y ∂(volume.restrict (Icc (-π) π)),
      g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
      g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo_pos
    have hE_meas : MeasurableSet P.E := WaveCosine.measurableSet_profile_E hlo_pos
    have heq_E : ∀ᵐ y ∂(volume.restrict P.E),
        g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
        g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
      rw [hE_eq, ae_restrict_union_iff]
      exact ⟨heq_neg, heq_pos⟩
    have heq_compl : ∀ᵐ y ∂(volume.restrict (Icc (-π) π \ P.E)),
        g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
        g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hE_meas)] with y hy
      have hnotE : y ∉ P.E := hy.2
      have hnotIoo : |y| ∉ Ioo P.lo P.hi := fun hm => hnotE ⟨hm.1.le, hm.2.le⟩
      have hφ0 : P.φ y = 0 := by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h] at hnotIoo
          exact hP.φ_zero y ⟨h, hy.1.2⟩ hnotIoo
        · rw [abs_of_neg h] at hnotIoo
          rw [← hP.φ_even]
          exact hP.φ_zero (-y) ⟨by linarith, by linarith [hy.1.1]⟩ hnotIoo
      have hp0 : torusP P y = 0 := by simp [torusP, hφ0]
      simp [g1, g2, a1, a2, hnotE, hp0]
    have hsub : Icc (-π) π ⊆ P.E ∪ (Icc (-π) π \ P.E) := fun y hy => by
      by_cases h : y ∈ P.E
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
    have hunion : ∀ᵐ y ∂(volume.restrict (P.E ∪ (Icc (-π) π \ P.E))),
        g1 y = a1 y * WaveFourier.gkerTRawConv 1 g1 y - a2 y * WaveFourier.gkerTRawConv 1 g2 y + 0 ∧
        g2 y = a1 y * WaveFourier.gkerTRawConv 1 g2 y + a2 y * WaveFourier.gkerTRawConv 1 g1 y + 0 := by
      rw [ae_restrict_union_iff]; exact ⟨heq_E, heq_compl⟩
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hunion
  -- Apply `bootstrap_gkerT_system`!
  have hzero_cd : ContDiff ℝ (m + 3) (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hzero_per : Function.Periodic (fun _ : ℝ => (0 : ℝ)) (2 * π) := fun _ => rfl
  have hzero_bdd : ∀ j ≤ m + 3, ∀ y : ℝ, |iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) y| ≤ 0 :=
    fun j _ y => by rw [iteratedDeriv_zero_fun, abs_zero]
  obtain ⟨hu1_cd, hu2_cd, hu_bdd⟩ := WaveFourier.bootstrap_gkerT_system
    (κ₀ := 1) (κ := 1) one_pos le_rfl hB0_nn hMa_nn le_rfl
    hg1_L2 hg2_L2 hg1_n hg2_n
    ha1_cd ha1_per ha1_bdd ha2_cd ha2_per ha2_bdd
    hzero_cd hzero_per hzero_bdd hzero_cd hzero_per hzero_bdd
    (heq_all.mono fun _ h => h.1) (heq_all.mono fun _ h => h.2)
  -- Conclude `CmLe` via `CmLe_of_u1_u2`!
  refine CmLe_of_u1_u2 hlo_pos hlt hc hMU1 hMu_nn hμ0 hμ1
    (hU_cd3.of_le (by exact_mod_cast Nat.le_add_right m 3))
    (fun j hj y => hU_bdd3 j (hj.trans (Nat.le_add_right m 3)) y)
    hU_low_E
    hu1_cd (fun j hj y => (hu_bdd j hj y).1)
    hu2_cd (fun j hj y => (hu_bdd j hj y).2) ?_
  intro p _
  rw [hu1_eq p.2, hu2_eq p.2]
  have hring : ∀ (A B U : ℝ),
      -(Real.cos p.1 * (μ * (A * U - μ * B) / (U ^ 2 + μ ^ 2))) +
        Real.sin p.1 * (μ * (B * U + μ * A) / (U ^ 2 + μ ^ 2)) =
      -(Real.cos p.1 * ((U * (μ * A) - μ * (μ * B)) / (U ^ 2 + μ ^ 2))) +
        Real.sin p.1 * ((U * (μ * B) + μ * (μ * A)) / (U ^ 2 + μ ^ 2)) := fun _ _ _ => by ring
  simpa only [mul_assoc] using hring
    (S.Gev 1 (fun t => P.φ t * q t) |p.2|)
    (Real.sign p.2 * S.God 1 (fun t => P.φ t * Pv t) |p.2|)
    (torusU P p.2)

/-- Core proof of **`Z1_bounds_torus`** (`sqg.tex` line 1517 on the square torus). -/
theorem Z1_bounds_torus_core {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv →
      CmLe (fam (L ^ 12)⁻¹) m
        (fun p : ℝ × ℝ =>
          -(Real.cos p.1 * ((L ^ 12)⁻¹ * ((torusShear (fam (L ^ 12)⁻¹)).Gev 1
            (fun t => (fam (L ^ 12)⁻¹).φ t * q t) |p.2| * torusU (fam (L ^ 12)⁻¹) p.2 -
            (L ^ 12)⁻¹ * (Real.sign p.2 * (torusShear (fam (L ^ 12)⁻¹)).God 1
              (fun t => (fam (L ^ 12)⁻¹).φ t * Pv t) |p.2|)) /
            (torusU (fam (L ^ 12)⁻¹) p.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
          Real.sin p.1 * ((L ^ 12)⁻¹ * (Real.sign p.2 * (torusShear (fam (L ^ 12)⁻¹)).God 1
            (fun t => (fam (L ^ 12)⁻¹).φ t * Pv t) |p.2| * torusU (fam (L ^ 12)⁻¹) p.2 +
            (L ^ 12)⁻¹ * (torusShear (fam (L ^ 12)⁻¹)).Gev 1
              (fun t => (fam (L ^ 12)⁻¹).φ t * q t) |p.2|) /
            (torusU (fam (L ^ 12)⁻¹) p.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) Cm := by
  obtain ⟨Cm, h⟩ := Z1_bounds_torus_unif hF m
  exact ⟨Cm, max 1 μ₀⁻¹, h⟩

private lemma stripU_odd {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    stripU P (-y) = -stripU P y := by
  unfold stripU
  have hp_odd : ∀ z : ℝ, P.p (-z) = -P.p z := fun z => by
    simp [Profile.p, Real.sign_neg, hP.φ_even]
  have h1 : ∫ z : ℝ, Real.log |-y - z| * P.p z = ∫ z : ℝ, -(Real.log |y - z| * P.p z) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun z => Real.log |-y - z| * P.p z)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [show -y - -z = -(y - z) by ring, abs_neg, hp_odd z]; ring
  rw [h1, integral_neg]; ring

private lemma iteratedDeriv_comp_const_mul_le {f : ℝ → ℝ} {m : ℕ} {c M : ℝ}
    (hf : ContDiff ℝ m f) (hc : 0 < c) (_hM : 0 ≤ M)
    (hbdd : ∀ j ≤ m, ∀ y : ℝ, |iteratedDeriv j f y| ≤ M) :
    ContDiff ℝ m (fun x : ℝ => f (c * x)) ∧
    ∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j (fun t : ℝ => f (c * t)) x| ≤ (max c 1) ^ m * M := by
  have hcd : ContDiff ℝ m (fun x : ℝ => f (c * x)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have hiter : ∀ j ≤ m, ∀ x : ℝ,
      iteratedDeriv j (fun t : ℝ => f (c * t)) x = c ^ j * iteratedDeriv j f (c * x) := by
    intro j
    induction j with
    | zero => intro _ x; simp
    | succ j ih =>
      intro hj x
      have hfn : iteratedDeriv j (fun t : ℝ => f (c * t)) =
          fun t => c ^ j * iteratedDeriv j f (c * t) :=
        funext (ih (Nat.le_of_succ_le hj))
      rw [iteratedDeriv_succ, hfn]
      have hd1 : HasDerivAt (fun t : ℝ => c * t) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hcd_j : ContDiff ℝ 1 (iteratedDeriv j f) := by
        have h1 : ContDiff ℝ (j + 1) f := hf.of_le (by exact_mod_cast hj)
        clear * - h1
        induction j generalizing f with
        | zero => simpa using h1
        | succ k ihk =>
          have h2 : ContDiff ℝ (k + 1) (deriv f) := (contDiff_succ_iff_deriv.mp h1).2.2
          have := ihk (by exact_mod_cast h2)
          simpa [iteratedDeriv_succ'] using this
      have hd2 : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f (c * x)) (c * x) := by
        rw [iteratedDeriv_succ]
        exact (hcd_j.differentiable (by simp) (c * x)).hasDerivAt
      have hd : HasDerivAt (fun t : ℝ => c ^ j * iteratedDeriv j f (c * t))
          (c ^ j * (iteratedDeriv (j + 1) f (c * x) * c)) x :=
        (hd2.comp x hd1).const_mul (c ^ j)
      rw [hd.deriv, pow_succ]; ring
  refine ⟨hcd, fun j hj x => ?_⟩
  rw [hiter j hj x, abs_mul, abs_pow, abs_of_pos hc]
  have h1 : c ^ j ≤ (max c 1) ^ m :=
    (pow_le_pow_left₀ hc.le (le_max_left c 1) j).trans
      (pow_le_pow_right₀ (le_max_right c 1) hj)
  exact mul_le_mul h1 (hbdd j hj (c * x)) (abs_nonneg _) (by positivity)

/-- Pointwise splitting `gkerRaw κ v = gkerTRaw κ v - KtailCut κ v` on `[-3π/4, 3π/4]`. -/
private lemma gkerRaw_eq_gkerTRaw_sub_tail {κ : ℝ} (hκ : 0 < κ) {v : ℝ}
    (hv : v ∈ Icc (-(3 * π / 4)) (3 * π / 4)) :
    WaveFourier.gkerRaw κ v =
      WaveFourier.gkerTRaw κ v - ∑' n : ℤ, if n = 0 then 0 else WaveFourier.gkerRaw κ (v + 2 * π * n) := by
  have h_inv_sq : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) := by
    have h2 : Summable (fun n : ℤ => 2 / (1 + (n : ℝ) ^ 2)) :=
      (WaveFourier.summable_inv_one_add_sq.mul_left 2).congr fun n => by ring
    refine h2.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    by_cases hn : n = 0
    · subst hn; norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        nlinarith [sq_abs (n : ℝ)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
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
      have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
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
private lemma strip_scaled_memLp {S : Shear} {R Cφ μ : ℝ}
    (hlo : 0 < S.P.lo) (hlt : S.P.lo < S.P.hi) (hR : 0 < R) (hhi_div_pi : S.P.hi / R ≤ π)
    (hφ_meas : Measurable S.P.φ) (hφ_even : ∀ y, S.P.φ (-y) = S.P.φ y)
    (hφ_abs_le : ∀ y, |S.P.φ y| ≤ Cφ)
    {f s : ℝ → ℝ} (hs_le : ∀ θ, |s θ| ≤ 1) (hs_meas : Measurable s) (hf_L2 : S.L2 f) :
    MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then μ * s θ * S.P.φ (R * θ) * f (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π)) ∧
    ∫ θ in (-π)..π, (open Classical in if R * θ ∈ S.P.E then μ * s θ * S.P.φ (R * θ) * f (R * |θ|) else 0) ^ 2 ≤
      R⁻¹ * Cφ ^ 2 * S.ip (fun y => μ * f y) (fun y => μ * f y) := by
  have hlo_div : 0 < S.P.lo / R := by positivity
  have hlt_div : S.P.lo / R < S.P.hi / R := div_lt_div_of_pos_right hlt hR
  let h : ℝ → ℝ := fun θ => open Classical in
    if R * θ ∈ S.P.E then μ * s θ * S.P.φ (R * θ) * f (R * |θ|) else 0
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
  have hf_pos_meas : AEStronglyMeasurable (fun θ => μ * f (R * θ)) (volume.restrict Apos) :=
    (hf_L2.const_mul μ).aestronglyMeasurable.comp_quasiMeasurePreserving hqmp_pos
  have hf_pos_sq_int : IntegrableOn (fun θ => (μ * f (R * θ)) ^ 2) Apos := by
    have hii : IntervalIntegrable (fun y => (μ * f y) ^ 2) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr (hf_L2.const_mul μ).integrable_sq
    have h1 : IntervalIntegrable (fun θ => (μ * f (R * θ)) ^ 2) volume (S.P.lo / R) (S.P.hi / R) :=
      hii.comp_mul_left (c := R)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hlt_div.le).mp h1
  have hmp_neg : MeasurePreserving Neg.neg (volume.restrict Aneg) (volume.restrict Apos) := by
    refine ⟨measurable_neg, ?_⟩
    have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Apos)
    have hpre : Neg.neg ⁻¹' Apos = Aneg := by
      ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
    rw [hpre] at h1
    exact h1.map_eq
  have hmp_pos : MeasurePreserving Neg.neg (volume.restrict Apos) (volume.restrict Aneg) := by
    refine ⟨measurable_neg, ?_⟩
    have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Aneg)
    have hpre : Neg.neg ⁻¹' Aneg = Apos := by
      ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
    rw [hpre] at h1
    exact h1.map_eq
  have hmeas_pos : AEStronglyMeasurable h (volume.restrict Apos) := by
    have h1 : AEStronglyMeasurable (fun θ => s θ * S.P.φ (R * θ) * (μ * f (R * θ)))
        (volume.restrict Apos) :=
      ((hs_meas.mul (hφ_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hf_pos_meas
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
    simp only [h, hθE, ↓reduceIte, abs_of_pos hθ_pos]; ring
  have hmeas_neg : AEStronglyMeasurable h (volume.restrict Aneg) := by
    have hf_neg_m := hf_pos_meas.comp_measurePreserving hmp_neg
    have h1 : AEStronglyMeasurable (fun θ => s θ * S.P.φ (R * θ) * (μ * f (R * (-θ))))
        (volume.restrict Aneg) :=
      ((hs_meas.mul (hφ_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable).mul hf_neg_m
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθ_neg : θ < 0 := lt_of_le_of_lt hθ.2 (neg_lt_zero.mpr hlo_div)
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
    simp only [h, hθE, ↓reduceIte, abs_of_neg hθ_neg]; ring
  have hmeas_As : AEStronglyMeasurable h (volume.restrict As) := by
    rw [hAs_eq, aestronglyMeasurable_union_iff]; exact ⟨hmeas_neg, hmeas_pos⟩
  have hmeas_Icc : AEStronglyMeasurable h (volume.restrict (Icc (-π) π)) := by
    have hmeas_c : AEStronglyMeasurable h (volume.restrict Asᶜ) := by
      refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr ?_
      filter_upwards [ae_restrict_mem hAs_meas.compl] with θ hθ
      have hnot : R * θ ∉ S.P.E := hθ
      simp [h, hnot]
    have hsub : Icc (-π) π ⊆ As ∪ Asᶜ := fun _ _ => Classical.em _
    exact (aestronglyMeasurable_union_iff.mpr ⟨hmeas_As, hmeas_c⟩).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hsq_pos : IntegrableOn (fun θ => h θ ^ 2) Apos := by
    refine (hf_pos_sq_int.const_mul (Cφ ^ 2)).mono' (hmeas_pos.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [h, hθE, ↓reduceIte, abs_of_pos hθ_pos]
    have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
      rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
    have heq : (μ * s θ * S.P.φ (R * θ) * f (R * θ)) ^ 2 = (s θ * S.P.φ (R * θ)) ^ 2 * (μ * f (R * θ)) ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
  have hsq_neg : IntegrableOn (fun θ => h θ ^ 2) Aneg := by
    have hdom0 : IntegrableOn (fun θ => Cφ ^ 2 * (μ * f (R * (-θ))) ^ 2) Aneg :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr
        (hf_pos_sq_int.const_mul (Cφ ^ 2))
    refine hdom0.mono' (hmeas_neg.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have hθ_neg : θ < 0 := lt_of_le_of_lt hθ.2 (neg_lt_zero.mpr hlo_div)
    have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [h, hθE, ↓reduceIte, abs_of_neg hθ_neg]
    have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
      rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
    have heq : (μ * s θ * S.P.φ (R * θ) * f (R * (-θ))) ^ 2 =
        (s θ * S.P.φ (R * θ)) ^ 2 * (μ * f (R * (-θ))) ^ 2 := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
  have hsq_As : IntegrableOn (fun θ => h θ ^ 2) As := by
    rw [hAs_eq]; exact hsq_neg.union hsq_pos
  have hsq_Icc : IntegrableOn (fun θ => h θ ^ 2) (Icc (-π) π) := by
    have hsq_c : IntegrableOn (fun θ => h θ ^ 2) Asᶜ := by
      refine (integrable_zero _ _ _).congr ?_
      filter_upwards [ae_restrict_mem hAs_meas.compl] with θ hθ
      have hnot : R * θ ∉ S.P.E := hθ
      simp [h, hnot]
    have hsub : Icc (-π) π ⊆ As ∪ Asᶜ := fun _ _ => Classical.em _
    exact (hsq_As.union hsq_c).mono_set hsub
  refine ⟨(memLp_two_iff_integrable_sq hmeas_Icc).mpr hsq_Icc, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), setIntegral_congr_set Ioc_ae_eq_Icc]
  have hAs_sub : As ⊆ Icc (-π) π := by
    intro θ hθ; rw [hAs_eq] at hθ
    rcases hθ with hθ | hθ <;> exact ⟨by linarith [hθ.1, hhi_div_pi], by linarith [hθ.2, hhi_div_pi]⟩
  have hset_eq : ∫ θ in Icc (-π) π, h θ ^ 2 = ∫ θ in As, h θ ^ 2 := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hAs_sub ?_
    exact ae_of_all _ fun θ hθ => by
      have hnot : R * θ ∉ S.P.E := hθ.2
      simp [h, hnot]
  have hdisj : Disjoint Aneg Apos := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  rw [hset_eq, hAs_eq, setIntegral_union hdisj measurableSet_Icc hsq_neg hsq_pos]
  have hscale_int : ∫ θ in Apos, (μ * f (R * θ)) ^ 2 = R⁻¹ * ∫ y in S.P.lo..S.P.hi, (μ * f y) ^ 2 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt_div.le,
      intervalIntegral.integral_comp_mul_left (fun y => (μ * f y) ^ 2) hR.ne',
      mul_div_cancel₀ _ hR.ne', mul_div_cancel₀ _ hR.ne', smul_eq_mul]
  have hpos_le : ∫ θ in Apos, h θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * ∫ y in S.P.lo..S.P.hi, (μ * f y) ^ 2 := by
    have h1 : ∫ θ in Apos, h θ ^ 2 ≤ Cφ ^ 2 * ∫ θ in Apos, (μ * f (R * θ)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsq_pos (hf_pos_sq_int.const_mul _)
        measurableSet_Icc fun θ hθ => ?_
      have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
      have hθE : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inr hθ
      simp only [h, hθE, ↓reduceIte, abs_of_pos hθ_pos]
      have hsp : (s θ * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s θ * S.P.φ (R * θ)), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le θ) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s θ * S.P.φ (R * θ) * f (R * θ)) ^ 2 =
          (s θ * S.P.φ (R * θ)) ^ 2 * (μ * f (R * θ)) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    rw [hscale_int] at h1; linarith
  have hneg_le : ∫ θ in Aneg, h θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * ∫ y in S.P.lo..S.P.hi, (μ * f y) ^ 2 := by
    have hrefl : ∫ θ in Aneg, h θ ^ 2 = ∫ θ in Apos, h (-θ) ^ 2 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt_div.le]
      exact (intervalIntegral.integral_comp_neg (f := fun θ => h θ ^ 2)
        (a := S.P.lo / R) (b := S.P.hi / R)).symm
    have h1 : ∫ θ in Apos, h (-θ) ^ 2 ≤ Cφ ^ 2 * ∫ θ in Apos, (μ * f (R * θ)) ^ 2 := by
      rw [← integral_const_mul]
      have hneg_sq_int : IntegrableOn (fun θ => h (-θ) ^ 2) Apos :=
        (hmp_pos.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hsq_neg
      refine setIntegral_mono_on hneg_sq_int (hf_pos_sq_int.const_mul _)
        measurableSet_Icc fun θ hθ => ?_
      have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
      have hθE : R * (-θ) ∈ S.P.E := by
        rw [hE_scaled]; left; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      dsimp only [h]
      simp only [hθE, ↓reduceIte]
      simp only [abs_neg, abs_of_pos hθ_pos, mul_neg, hφ_even]
      have hsp : (s (-θ) * S.P.φ (R * θ)) ^ 2 ≤ Cφ ^ 2 := by
        rw [← sq_abs (s (-θ) * S.P.φ (R * θ)), abs_mul]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul (hs_le (-θ)) (hφ_abs_le (R * θ)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
      have heq : (μ * s (-θ) * S.P.φ (R * θ) * f (R * θ)) ^ 2 =
          (s (-θ) * S.P.φ (R * θ)) ^ 2 * (μ * f (R * θ)) ^ 2 := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hsp (sq_nonneg _)
    rw [hrefl]; rw [hscale_int] at h1; linarith
  have hip_eq : S.ip (fun y => μ * f y) (fun y => μ * f y) =
      2 * ∫ y in S.P.lo..S.P.hi, (μ * f y) ^ 2 := by
    unfold Shear.ip; simp only [sq]
  rw [hip_eq]; linarith

private lemma gkerRaw_scale (lamf R v : ℝ) :
    WaveFourier.gkerRaw (lamf * R) v = gker lamf (R * v) := by
  unfold WaveFourier.gkerRaw gker
  refine congrArg (fun f => (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), f t) (funext fun t => ?_)
  rw [show (lamf * R) ^ 2 * v ^ 2 = lamf ^ 2 * (R * v) ^ 2 by ring]

/-- Identification of `R * (gkerTRawConv (lamf*R) g - tailConv)` with `μ * S.Gev` / `μ * sign * S.God`
on `[-π/4, π/4]`. -/
private lemma strip_conv_eq_Gev_God {S : Shear} {c C R κ₀ lamf μ Ctail : ℝ}
    (hS : GoodShear S c C) (hR : 0 < R) (hκ₀ : 0 < κ₀) (hκ_ge : κ₀ ≤ lamf * R)
    (hhi_div : S.P.hi / R < π / 4) (_hCtail_nn : 0 ≤ Ctail)
    {Ktail : ℝ → ℝ} (hKtail_cd : ContDiff ℝ 0 Ktail)
    (hKtail_bdd0 : ∀ v : ℝ, |Ktail v| ≤ Ctail)
    (hKtail_eq : ∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4),
      Ktail v = ∑' n : ℤ, if n = 0 then 0 else WaveFourier.gkerRaw (lamf * R) (v + 2 * π * n))
    {q Pv : ℝ → ℝ}
    (hg1_L2 : MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then μ * S.P.φ (R * θ) * q (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π)))
    (hg2_L2 : MemLp (fun θ => open Classical in if R * θ ∈ S.P.E then μ * Real.sign θ * S.P.φ (R * θ) * Pv (R * |θ|) else 0) 2
      (volume.restrict (Icc (-π) π))) :
    let g1 : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then μ * S.P.φ (R * θ) * q (R * |θ|) else 0
    let g2 : ℝ → ℝ := fun θ => open Classical in if R * θ ∈ S.P.E then μ * Real.sign θ * S.P.φ (R * θ) * Pv (R * |θ|) else 0
    (∀ θ ∈ Icc (-(π / 4)) (π / 4),
      R * (WaveFourier.gkerTRawConv (lamf * R) g1 θ - ∫ u in (-π)..π, g1 u * Ktail (θ - u)) =
        μ * S.Gev lamf (fun t => S.P.φ t * q t) (R * |θ|)) ∧
    (∀ θ ∈ Icc (-(π / 4)) (π / 4),
      R * (WaveFourier.gkerTRawConv (lamf * R) g2 θ - ∫ u in (-π)..π, g2 u * Ktail (θ - u)) =
        μ * Real.sign θ * S.God lamf (fun t => S.P.φ t * Pv t) (R * |θ|)) := by
  intro g1 g2
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hlo_div : 0 < S.P.lo / R := by positivity
  have hlt_div : S.P.lo / R < S.P.hi / R := div_lt_div_of_pos_right hlt hR
  have hhi_div_pi : S.P.hi / R ≤ π := by linarith [pi_pos]
  set κ : ℝ := lamf * R
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀ hκ_ge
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
      θ ∉ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) → θ ∉ Icc (S.P.lo / R) (S.P.hi / R) → g1 θ = 0 :=
    fun θ _ h1 h2 => by
      have hnot : R * θ ∉ S.P.E := by rw [hE_scaled]; exact not_or.mpr ⟨h1, h2⟩
      simp [g1, hnot]
  have hg2_supp : ∀ θ ∈ Icc (-π) π,
      θ ∉ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) → θ ∉ Icc (S.P.lo / R) (S.P.hi / R) → g2 θ = 0 :=
    fun θ _ h1 h2 => by
      have hnot : R * θ ∉ S.P.E := by rw [hE_scaled]; exact not_or.mpr ⟨h1, h2⟩
      simp [g2, hnot]
  have hgker_split : ∀ v ∈ Icc (-(3 * π / 4)) (3 * π / 4),
      WaveFourier.gkerRaw κ v = WaveFourier.gkerTRaw κ v - Ktail v := fun v hv => by
    rw [hKtail_eq v hv]; exact gkerRaw_eq_gkerTRaw_sub_tail hκ0 hv
  have hK_memLp : ∀ θ : ℝ, MemLp (fun θ' => WaveFourier.gkerTRaw κ (θ - θ')) 2
      (volume.restrict (Icc (-π) π)) := fun θ => by
    have hC := WaveFourier.gkerTRaw_sub_memLp hκ0 θ
    exact hC.mono (Complex.reCLM.continuous.comp_aestronglyMeasurable hC.aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hKc_memLp : ∀ θ : ℝ, MemLp (fun θ' => Ktail (θ - θ')) 2 (volume.restrict (Icc (-π) π)) := fun θ =>
    MemLp.of_bound (hKtail_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      Ctail (Eventually.of_forall fun θ' => by rw [Real.norm_eq_abs]; exact hKtail_bdd0 (θ - θ'))
  have hraw_memLp : ∀ z : ℝ, MemLp (fun θ' => WaveFourier.gkerRaw κ (z - θ')) 2
      (volume.restrict (Icc (-π) π)) := fun z => by
    set M : ℝ := max π |z|
    have hM_ge : π ≤ M := le_max_left π |z|
    have hz_mem : z ∈ Icc (-M) M :=
      ⟨by linarith [le_max_right π |z|, neg_abs_le z], by linarith [le_max_right π |z|, le_abs_self z]⟩
    exact (WaveKernel.gker_sub_memLp hκ₀ hκ_ge (by linarith [pi_pos]) hz_mem).1.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc (by linarith) hM_ge) le_rfl)
  constructor
  · intro θ hθ
    have hsub_int : WaveFourier.gkerTRawConv κ g1 θ - ∫ u in (-π)..π, g1 u * Ktail (θ - u) =
        ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κ (θ - θ') - Ktail (θ - θ')) * g1 θ' := by
      unfold WaveFourier.gkerTRawConv
      have hi1 : IntervalIntegrable (fun θ' => WaveFourier.gkerTRaw κ (θ - θ') * g1 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
          ((hK_memLp θ).integrable_mul hg1_L2)
      have hi2 : IntervalIntegrable (fun θ' => Ktail (θ - θ') * g1 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
          ((hKc_memLp θ).integrable_mul hg1_L2)
      have ht1_comm : ∫ θ' in (-π)..π, g1 θ' * Ktail (θ - θ') =
          ∫ θ' in (-π)..π, Ktail (θ - θ') * g1 θ' :=
        intervalIntegral.integral_congr fun _ _ => mul_comm _ _
      rw [ht1_comm, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun _ _ => by ring
    have hcongr_raw : ∫ θ' in (-π)..π,
          (WaveFourier.gkerTRaw κ (θ - θ') - Ktail (θ - θ')) * g1 θ' =
        ∫ θ' in (-π)..π, WaveFourier.gkerRaw κ (θ - θ') * g1 θ' := by
      refine intervalIntegral.integral_congr fun θ' _ => ?_
      by_cases hmem : R * θ' ∈ S.P.E
      · have hθ' : θ' ∈ Icc (-(π / 4)) (π / 4) := by
          rw [hE_scaled] at hmem
          rcases hmem with h | h <;> exact ⟨by linarith [h.1, hhi_div], by linarith [h.2, hhi_div]⟩
        have hdiff : θ - θ' ∈ Icc (-(3 * π / 4)) (3 * π / 4) :=
          ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩
        rw [hgker_split (θ - θ') hdiff]
      · simp [g1, hmem]
    have hraw_int : ∀ z : ℝ, IntervalIntegrable (fun θ' => WaveFourier.gkerRaw κ (z - θ') * g1 θ') volume (-π) π :=
      fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hraw_memLp z).integrable_mul hg1_L2)
    rw [hsub_int, hcongr_raw,
      integral_even_kernel_even_fun hlo_div hlt_div.le hhi_div_pi (WaveFourier.gkerRaw_even κ)
        hg1_even hg1_supp hraw_int θ]
    unfold Shear.Gev
    rw [hS.hg]
    have hscale : R * ∫ θ' in (S.P.lo / R)..(S.P.hi / R),
          (WaveFourier.gkerRaw κ (|θ| - θ') + WaveFourier.gkerRaw κ (|θ| + θ')) * g1 θ' =
        ∫ y' in S.P.lo..S.P.hi,
          (WaveFourier.gkerRaw κ (|θ| - y' / R) + WaveFourier.gkerRaw κ (|θ| + y' / R)) * g1 (y' / R) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y' => (WaveFourier.gkerRaw κ (|θ| - y' / R) + WaveFourier.gkerRaw κ (|θ| + y' / R)) * g1 (y' / R))
        hR.ne' (a := S.P.lo / R) (b := S.P.hi / R)
      simp only [mul_div_cancel₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne', smul_eq_mul] at hcomp
      have hmul := congrArg (R * ·) hcomp
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
    rw [hscale, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    rw [gkerRaw_scale lamf R (|θ| - y' / R), gkerRaw_scale lamf R (|θ| + y' / R),
      show R * (|θ| - y' / R) = R * |θ| - y' by field_simp,
      show R * (|θ| + y' / R) = R * |θ| + y' by field_simp]
    simp only [g1, mul_div_cancel₀ _ hR.ne', hy'E, ↓reduceIte, abs_div, abs_of_pos hR, abs_of_pos hy'pos]
    ring
  · intro θ hθ
    have hsub_int : WaveFourier.gkerTRawConv κ g2 θ - ∫ u in (-π)..π, g2 u * Ktail (θ - u) =
        ∫ θ' in (-π)..π, (WaveFourier.gkerTRaw κ (θ - θ') - Ktail (θ - θ')) * g2 θ' := by
      unfold WaveFourier.gkerTRawConv
      have hi1 : IntervalIntegrable (fun θ' => WaveFourier.gkerTRaw κ (θ - θ') * g2 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
          ((hK_memLp θ).integrable_mul hg2_L2)
      have hi2 : IntervalIntegrable (fun θ' => Ktail (θ - θ') * g2 θ') volume (-π) π :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
          ((hKc_memLp θ).integrable_mul hg2_L2)
      have ht2_comm : ∫ θ' in (-π)..π, g2 θ' * Ktail (θ - θ') =
          ∫ θ' in (-π)..π, Ktail (θ - θ') * g2 θ' :=
        intervalIntegral.integral_congr fun _ _ => mul_comm _ _
      rw [ht2_comm, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun _ _ => by ring
    have hcongr_raw : ∫ θ' in (-π)..π,
          (WaveFourier.gkerTRaw κ (θ - θ') - Ktail (θ - θ')) * g2 θ' =
        ∫ θ' in (-π)..π, WaveFourier.gkerRaw κ (θ - θ') * g2 θ' := by
      refine intervalIntegral.integral_congr fun θ' _ => ?_
      by_cases hmem : R * θ' ∈ S.P.E
      · have hθ' : θ' ∈ Icc (-(π / 4)) (π / 4) := by
          rw [hE_scaled] at hmem
          rcases hmem with h | h <;> exact ⟨by linarith [h.1, hhi_div], by linarith [h.2, hhi_div]⟩
        have hdiff : θ - θ' ∈ Icc (-(3 * π / 4)) (3 * π / 4) :=
          ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩
        rw [hgker_split (θ - θ') hdiff]
      · simp [g2, hmem]
    have hraw_int : ∀ z : ℝ, IntervalIntegrable (fun θ' => WaveFourier.gkerRaw κ (z - θ') * g2 θ') volume (-π) π :=
      fun z => (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr
        ((hraw_memLp z).integrable_mul hg2_L2)
    rw [hsub_int, hcongr_raw,
      integral_even_kernel_odd_fun hlo_div hlt_div.le hhi_div_pi (WaveFourier.gkerRaw_even κ)
        hg2_odd hg2_supp hraw_int θ]
    unfold Shear.God
    rw [hS.hg, ← mul_assoc, mul_comm R (Real.sign θ), mul_assoc]
    have hscale : R * ∫ θ' in (S.P.lo / R)..(S.P.hi / R),
          (WaveFourier.gkerRaw κ (|θ| - θ') - WaveFourier.gkerRaw κ (|θ| + θ')) * g2 θ' =
        ∫ y' in S.P.lo..S.P.hi,
          (WaveFourier.gkerRaw κ (|θ| - y' / R) - WaveFourier.gkerRaw κ (|θ| + y' / R)) * g2 (y' / R) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun y' => (WaveFourier.gkerRaw κ (|θ| - y' / R) - WaveFourier.gkerRaw κ (|θ| + y' / R)) * g2 (y' / R))
        hR.ne' (a := S.P.lo / R) (b := S.P.hi / R)
      simp only [mul_div_cancel₀ _ hR.ne', mul_div_cancel_left₀ _ hR.ne', smul_eq_mul] at hcomp
      have hmul := congrArg (R * ·) hcomp
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul
    rw [hscale, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y' hy' => ?_
    rw [uIcc_of_le hlt.le] at hy'
    have hy'pos : 0 < y' := lt_of_lt_of_le hlo hy'.1
    have hy'E : y' ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy'
    rw [gkerRaw_scale lamf R (|θ| - y' / R), gkerRaw_scale lamf R (|θ| + y' / R),
      show R * (|θ| - y' / R) = R * |θ| - y' by field_simp,
      show R * (|θ| + y' / R) = R * |θ| + y' by field_simp]
    simp only [g2, mul_div_cancel₀ _ hR.ne', hy'E, ↓reduceIte, abs_div, abs_of_pos hR,
      abs_of_pos hy'pos, Real.sign_of_pos (div_pos hy'pos hR)]
    ring

private lemma iteratedDeriv_signed_sum_mul_le {f1 g1 f2 g2 : ℝ → ℝ} {m : ℕ} {M1 M2 : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hf1 : ContDiff ℝ m f1) (hg1 : ContDiff ℝ m g1)
    (hf2 : ContDiff ℝ m f2) (hg2 : ContDiff ℝ m g2)
    (bf1 : ∀ j ≤ m, ∀ θ, |iteratedDeriv j f1 θ| ≤ M1)
    (bg1 : ∀ j ≤ m, ∀ θ, |iteratedDeriv j g1 θ| ≤ M2)
    (bf2 : ∀ j ≤ m, ∀ θ, |iteratedDeriv j f2 θ| ≤ M1)
    (bg2 : ∀ j ≤ m, ∀ θ, |iteratedDeriv j g2 θ| ≤ M2)
    (s : ℝ) (hs : |s| = 1) :
    ∀ j ≤ m, ∀ θ, |iteratedDeriv j (fun t => -(f1 t * g1 t) + s * (f2 t * g2 t)) θ| ≤
      2 * (2 ^ m * M1 * M2) := by
  intro j hj θ
  have hadd := iteratedDeriv_add (f := fun t => -(f1 t * g1 t)) (g := fun t => s * (f2 t * g2 t))
    (((hf1.mul hg1).neg.of_le (by exact_mod_cast hj)).contDiffAt (x := θ))
    (((contDiff_const.mul (hf2.mul hg2)).of_le (by exact_mod_cast hj)).contDiffAt (x := θ))
  have hneg : iteratedDeriv j (fun t => -(f1 t * g1 t)) θ = -iteratedDeriv j (fun t => f1 t * g1 t) θ :=
    iteratedDeriv_neg j (fun t => f1 t * g1 t) θ
  have hcm : iteratedDeriv j (fun t => s * (f2 t * g2 t)) θ = s * iteratedDeriv j (fun t => f2 t * g2 t) θ :=
    iteratedDeriv_const_mul_field s (f := fun t => f2 t * g2 t) (x := θ)
  have heq_f : (fun t => -(f1 t * g1 t) + s * (f2 t * g2 t)) =
      (fun t => -(f1 t * g1 t)) + fun t => s * (f2 t * g2 t) := rfl
  rw [heq_f, hadd, hneg, hcm]
  have h1 := iteratedDeriv_mul_le hf1.contDiffAt hg1.contDiffAt hM1 hM2
    (fun i hi => bf1 i hi θ) (fun i hi => bg1 i hi θ) j hj
  have h2 := iteratedDeriv_mul_le hf2.contDiffAt hg2.contDiffAt hM1 hM2
    (fun i hi => bf2 i hi θ) (fun i hi => bg2 i hi θ) j hj
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
  have h1' : |iteratedDeriv j (fun t => f1 t * g1 t) θ| ≤ 2 ^ m * M1 * M2 := h1.trans (by gcongr)
  have h2' : |iteratedDeriv j (fun t => f2 t * g2 t) θ| ≤ 2 ^ m * M1 * M2 := h2.trans (by gcongr)
  calc |-iteratedDeriv j (fun t => f1 t * g1 t) θ + s * iteratedDeriv j (fun t => f2 t * g2 t) θ|
      ≤ |-iteratedDeriv j (fun t => f1 t * g1 t) θ| + |s * iteratedDeriv j (fun t => f2 t * g2 t) θ| :=
        abs_add_le _ _
    _ = |iteratedDeriv j (fun t => f1 t * g1 t) θ| + |iteratedDeriv j (fun t => f2 t * g2 t) θ| := by
        rw [abs_neg, abs_mul, hs, one_mul]
    _ ≤ 2 * (2 ^ m * M1 * M2) := by linarith

/-- Uniform-`L₀` version of `Z1_bounds_strip_core`: the threshold `1` is independent of `m`. -/
theorem Z1_bounds_strip_unif {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (m : ℕ) :
    ∃ Cm : ℝ, ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), 1 ≤ L →
      S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
      CmLe S.P m
        (fun a : ℝ × ℝ =>
          -(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
            (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
            (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
          Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
            (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
            (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) Cm := by
  by_cases hlc : 0 < S.lamC
  · have hlo : 0 < S.P.lo := hS.strip.lo_pos
    have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
    have hhi : 0 < S.P.hi := lt_trans hlo hlt
    have hc : 0 < c := hS.c_pos
    set R : ℝ := 4 * S.P.hi / π + 1
    have hR : 0 < R := by dsimp only [R]; positivity
    have hhi_div : S.P.hi / R < π / 4 := by
      rw [div_lt_iff₀ hR]
      dsimp only [R]
      have : π / 4 * (4 * S.P.hi / π + 1) = S.P.hi + π / 4 := by field_simp
      linarith [pi_pos]
    have hlo_div : 0 < S.P.lo / R := by positivity
    have hlt_div : S.P.lo / R < S.P.hi / R := div_lt_div_of_pos_right hlt hR
    have hhi_div_pi : S.P.hi / R ≤ π := by linarith [pi_pos]
    set κ₀ : ℝ := (S.lamC / 2) * R
    have hκ₀ : 0 < κ₀ := by positivity
    -- Uniform `C^{m+3}` smoothness of `S.P.p` and `U_ext`
    obtain ⟨U_ext, Mp, MU, hMp_nn, hMU1, hp_cd3, hp_bdd3, hU_cd3, hU_bdd3, hU_eq_ext⟩ :=
      stripP_and_U_smooth hS.strip (m + 3)
    -- Uniform `C^{m+3}` tail `KtailCut`
    obtain ⟨Ctail, KtailCut, hCtail_nn, hKtail⟩ := WaveFourier.KtailCut_smooth hκ₀ (m + 3)
    -- Uniform `L²` bounds on `μ q` and `μ Pv` from `nearcrit`
    have hnorm_nn : 0 ≤ S.P.normSqφ := by
      unfold Profile.normSqφ
      have h : 0 ≤ ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
        intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
      linarith
    set Mm : ℝ := S.P.normSqφ / π * max (Real.log (1 / (S.lamC / 2))) 0
    obtain ⟨c1, C1, hc1, hnear⟩ := nearcrit hS Mm
    set C1' : ℝ := max C1 1
    have hC1' : 0 < C1' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set Cw : ℝ := C1' ^ 3
    set CP : ℝ := C1'
    obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hS.strip.φ_smooth.continuous.continuousOn (s := S.P.Eplus))
    set Cφ : ℝ := max Cφ0 1
    have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set B0 : ℝ := √(R⁻¹) * Cφ * √(max Cw CP)
    have hB0_nn : 0 ≤ B0 := by positivity
    -- Multiplier & remainder `C^{m+3}` bounds
    set Mden3 : ℝ := 2 ^ (m + 3) * MU * MU + 1
    set Ma0 : ℝ := 2 ^ (m + 3) * (2 ^ (m + 3) * Mp * MU) * Cinv (m + 3) (c ^ 2) Mden3
    have hMa0_nn : 0 ≤ Ma0 := by
      dsimp only [Ma0]
      have := Cinv_nonneg (m + 3) (by positivity : 0 < c ^ 2) (by positivity : 0 ≤ Mden3)
      positivity
    set Ma : ℝ := R * ((max R 1) ^ (m + 3) * Ma0)
    have hMa_nn : 0 ≤ Ma := by positivity
    set Mt : ℝ := √(2 * π) * B0 * Ctail
    have hMt_nn : 0 ≤ Mt := by positivity
    set Mr : ℝ := 2 * (2 ^ (m + 3) * Ma * Mt)
    have hMr_nn : 0 ≤ Mr := by positivity
    set Mu0 : ℝ := WaveFourier.Cemb * (max (1 / κ₀) 1 * WaveFourier.CbootStep κ₀ Ma m) *
      (B0 / √(2 * π) + Mr)
    have hMu0_nn : 0 ≤ Mu0 := by
      dsimp only [Mu0]
      have h1 := WaveFourier.Cemb_pos.le
      have h2 : 0 ≤ WaveFourier.CbootStep κ₀ Ma m := CbootStep_nonneg hκ₀ hMa_nn m
      have h3 : 0 ≤ max (1 / κ₀) 1 := by positivity
      have h4 : 0 ≤ B0 / √(2 * π) + Mr := by positivity
      exact mul_nonneg (mul_nonneg h1 (mul_nonneg h3 h2)) h4
    set Mu : ℝ := R * ((max R⁻¹ 1) ^ m * (Mu0 + Mt))
    have hMu_nn : 0 ≤ Mu := by positivity
    set Cm : ℝ := 2 * (2 ^ m * (2 ^ m * (2 ^ m * MU * Mu + Mu) * Cinv m (c ^ 2) (2 ^ m * MU * MU + 1)))
    refine ⟨Cm, fun L lamf q Pv hL1 hcrit hnear_lam hlt_lam => ?_⟩
    have hL0 : 0 < L := by linarith
    set μ : ℝ := (L ^ 12)⁻¹
    have hμ0 : 0 < μ := hcrit.z_pos
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have hμ1 : μ ≤ 1 := (inv_anti₀ hL0 hpow).trans (inv_le_one_of_one_le₀ hL1)
    have hlam0 : 0 < lamf := by linarith
    set κ : ℝ := lamf * R
    have hκ_ge : κ₀ ≤ κ := mul_le_mul_of_nonneg_right hnear_lam hR.le
    have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀ hκ_ge
    -- `L²` bounds from `nearcrit`
    have hmstar : S.mstar lamf 0 ≤ Mm := by
      unfold Shear.mstar
      rw [add_zero, mul_one]
      have h1 : 1 / lamf ≤ 1 / (S.lamC / 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hnear_lam
      have h2 : Real.log (1 / lamf) ≤ Real.log (1 / (S.lamC / 2)) :=
        Real.log_le_log (by positivity) h1
      have h3 : max (Real.log (1 / lamf)) 0 ≤ max (Real.log (1 / (S.lamC / 2))) 0 :=
        max_le_max_right 0 h2
      exact mul_le_mul_of_nonneg_left h3 (div_nonneg hnorm_nn pi_pos.le)
    obtain ⟨⟨_, hz_upp⟩, ⟨_, hq_upp⟩, ⟨_, hP_upp⟩⟩ :=
      hnear lamf 0 μ q Pv hlam0 le_rfl hcrit hmstar
    simp only [add_zero, mul_one, one_mul, div_one] at hz_upp hq_upp hP_upp
    have hΔ_pos : 0 < |S.Delta lamf 0| := by
      by_contra hle
      have h0 : |S.Delta lamf 0| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, Real.sqrt_zero, mul_zero] at hz_upp
      linarith
    have hμ2_upp : μ ^ 2 ≤ C1' ^ 2 * |S.Delta lamf 0| := by
      have hz' : μ ≤ C1' * √|S.Delta lamf 0| :=
        hz_upp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
      have h1 := pow_le_pow_left₀ hμ0.le hz' 2
      rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
    have hq_ip : S.ip (fun y => μ * q y) (fun y => μ * q y) ≤ Cw := by
      rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right, ← mul_assoc, ← sq]
      have hq' : S.ip q q ≤ C1' / |S.Delta lamf 0| :=
        hq_upp.trans (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      calc μ ^ 2 * S.ip q q
          ≤ (C1' ^ 2 * |S.Delta lamf 0|) * (C1' / |S.Delta lamf 0|) :=
            mul_le_mul hμ2_upp hq' (WaveKernel.ip_nonneg hlt.le q) (by positivity)
        _ = Cw := by dsimp only [Cw]; field_simp
    have hμP_ip : S.ip (fun y => μ * Pv y) (fun y => μ * Pv y) ≤ CP := by
      rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right, ← mul_assoc, ← sq]
      have hP' : S.ip Pv Pv ≤ CP := hP_upp.trans (le_max_left _ _)
      have hμsq : μ ^ 2 ≤ 1 := pow_le_one₀ hμ0.le hμ1
      calc μ ^ 2 * S.ip Pv Pv ≤ 1 * CP := mul_le_mul hμsq hP' (WaveKernel.ip_nonneg hlt.le Pv) zero_le_one
        _ = CP := one_mul CP
    -- Scaled functions `g1, g2` supported in `[lo/R, hi/R] ∪ [-hi/R, -lo/R] ⊆ [-π/4, π/4]`
    open Classical in
    let g1 : ℝ → ℝ := fun θ => if R * θ ∈ S.P.E then μ * S.P.φ (R * θ) * q (R * |θ|) else 0
    open Classical in
    let g2 : ℝ → ℝ := fun θ => if R * θ ∈ S.P.E then μ * Real.sign θ * S.P.φ (R * θ) * Pv (R * |θ|) else 0
    have hE_scaled : ∀ θ : ℝ, R * θ ∈ S.P.E ↔ θ ∈ Icc (-(S.P.hi / R)) (-(S.P.lo / R)) ∪
        Icc (S.P.lo / R) (S.P.hi / R) := fun θ => by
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
    have hg1_even : ∀ θ, g1 (-θ) = g1 θ := fun θ => by
      dsimp only [g1]
      have hneg : R * (-θ) ∈ S.P.E ↔ R * θ ∈ S.P.E := by
        simp [Profile.E, mul_neg, abs_neg]
      rw [hneg, mul_neg, hS.strip.φ_even, abs_neg]
    have hg2_odd : ∀ θ, g2 (-θ) = -g2 θ := fun θ => by
      dsimp only [g2]
      have hneg : R * (-θ) ∈ S.P.E ↔ R * θ ∈ S.P.E := by
        simp [Profile.E, mul_neg, abs_neg]
      rw [hneg, mul_neg, hS.strip.φ_even, abs_neg, Real.sign_neg]
      split_ifs <;> ring
    have hφ_abs_le : ∀ y : ℝ, |S.P.φ y| ≤ Cφ := fun y => by
      by_cases hy : |y| ∈ Ioo S.P.lo S.P.hi
      · have hmem : |y| ∈ S.P.Eplus := ⟨hy.1.le, hy.2.le⟩
        have h1 := hCφ0 |y| hmem
        rw [Real.norm_eq_abs] at h1
        have hfeq : S.P.φ y = S.P.φ |y| := by
          rcases le_or_gt 0 y with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hS.strip.φ_even]
        rw [hfeq]; exact h1.trans (le_max_left _ _)
      · have h0 : S.P.φ y = 0 := by
          have h1 := hS.strip.φ_zero |y| (abs_nonneg y) hy
          rcases le_or_gt 0 y with h | h
          · rwa [abs_of_nonneg h] at h1
          · rwa [abs_of_neg h, hS.strip.φ_even] at h1
        rw [h0, abs_zero]; exact hCφ.le
    have hsign_meas : Measurable Real.sign := by
      have : Real.sign = fun y : ℝ => if 0 < y then (1 : ℝ) else if y < 0 then -1 else 0 := by
        funext y; rcases lt_trichotomy y 0 with hy | rfl | hy
        · rw [Real.sign_of_neg hy, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hy.le)),
            ite_eq_left_iff.mpr (fun h => absurd hy h)]
        · simp
        · rw [Real.sign_of_pos hy, ite_eq_left_iff.mpr (fun h => absurd hy h)]
      rw [this]
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hg1_pair := strip_scaled_memLp (μ := μ) hlo hlt hR hhi_div_pi hS.strip.φ_smooth.continuous.measurable
      hS.strip.φ_even hφ_abs_le (s := fun _ => 1) (fun _ => by norm_num) measurable_const hcrit.q_L2
    have hg2_pair := strip_scaled_memLp (μ := μ) hlo hlt hR hhi_div_pi hS.strip.φ_smooth.continuous.measurable
      hS.strip.φ_even hφ_abs_le (s := Real.sign) (fun y => by
        rcases lt_trichotomy y 0 with hy | rfl | hy
        · rw [Real.sign_of_neg hy]; norm_num
        · simp
        · rw [Real.sign_of_pos hy]; norm_num) hsign_meas hcrit.P_L2
    have hg1_L2 : MemLp g1 2 (volume.restrict (Icc (-π) π)) := by
      simpa only [g1, mul_one] using hg1_pair.1
    have hg2_L2 : MemLp g2 2 (volume.restrict (Icc (-π) π)) := hg2_pair.1
    have hg1_n : ∫ θ in (-π)..π, g1 θ ^ 2 ≤ B0 ^ 2 := by
      have h1 : ∫ θ in (-π)..π, g1 θ ^ 2 ≤ R⁻¹ * Cφ ^ 2 * S.ip (fun y => μ * q y) (fun y => μ * q y) := by
        simpa only [g1, mul_one] using hg1_pair.2
      refine h1.trans ?_
      rw [show B0 ^ 2 = R⁻¹ * Cφ ^ 2 * max Cw CP by
        dsimp only [B0]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]]
      exact mul_le_mul_of_nonneg_left (hq_ip.trans (le_max_left _ _)) (by positivity)
    have hg2_n : ∫ θ in (-π)..π, g2 θ ^ 2 ≤ B0 ^ 2 := by
      refine hg2_pair.2.trans ?_
      rw [show B0 ^ 2 = R⁻¹ * Cφ ^ 2 * max Cw CP by
        dsimp only [B0]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]]
      exact mul_le_mul_of_nonneg_left (hμP_ip.trans (le_max_right _ _)) (by positivity)
    -- Smooth tail convolutions `t1, t2`
    obtain ⟨hKtail_cd, hKtail_bdd, hKtail_eq⟩ := hKtail hκ_ge
    let t1 : ℝ → ℝ := fun θ => ∫ θ' in (-π)..π, g1 θ' * KtailCut κ (θ - θ')
    let t2 : ℝ → ℝ := fun θ => ∫ θ' in (-π)..π, g2 θ' * KtailCut κ (θ - θ')
    have : IsFiniteMeasure (volume.restrict (Icc (-π) π)) := inferInstance
    have hg1_L1_le : ∫ θ' in (-π)..π, |g1 θ'| ≤ √(2 * π) * B0 := by
      have hcs := WaveKernel.abs_intervalIntegral_mul_le (by linarith [pi_pos])
        (memLp_const (1 : ℝ)) hg1_L2.norm
      simp only [Real.norm_eq_abs] at hcs
      have h1 : ∫ θ' in (-π)..π, (1 : ℝ) * |g1 θ'| = ∫ θ' in (-π)..π, |g1 θ'| := by
        refine intervalIntegral.integral_congr fun _ _ => one_mul _
      have h2 : ∫ θ' in (-π)..π, (1 : ℝ) ^ 2 = 2 * π := by
        simp [show π - (-π) = 2 * π by ring]
      have h3 : ∫ θ' in (-π)..π, |g1 θ'| ^ 2 = ∫ θ' in (-π)..π, g1 θ' ^ 2 := by
        refine intervalIntegral.integral_congr fun _ _ => sq_abs _
      have hnn : 0 ≤ ∫ θ' in (-π)..π, |g1 θ'| :=
        intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => abs_nonneg _
      rw [h1, abs_of_nonneg hnn, h2, h3] at hcs
      calc ∫ θ' in (-π)..π, |g1 θ'| ≤ √(2 * π) * √(∫ θ' in (-π)..π, g1 θ' ^ 2) := hcs
        _ ≤ √(2 * π) * √(B0 ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg1_n) (Real.sqrt_nonneg _)
        _ = √(2 * π) * B0 := by rw [Real.sqrt_sq hB0_nn]
    have hg2_L1_le : ∫ θ' in (-π)..π, |g2 θ'| ≤ √(2 * π) * B0 := by
      have hcs := WaveKernel.abs_intervalIntegral_mul_le (by linarith [pi_pos])
        (memLp_const (1 : ℝ)) hg2_L2.norm
      simp only [Real.norm_eq_abs] at hcs
      have h1 : ∫ θ' in (-π)..π, (1 : ℝ) * |g2 θ'| = ∫ θ' in (-π)..π, |g2 θ'| := by
        refine intervalIntegral.integral_congr fun _ _ => one_mul _
      have h2 : ∫ θ' in (-π)..π, (1 : ℝ) ^ 2 = 2 * π := by
        simp [show π - (-π) = 2 * π by ring]
      have h3 : ∫ θ' in (-π)..π, |g2 θ'| ^ 2 = ∫ θ' in (-π)..π, g2 θ' ^ 2 := by
        refine intervalIntegral.integral_congr fun _ _ => sq_abs _
      have hnn : 0 ≤ ∫ θ' in (-π)..π, |g2 θ'| :=
        intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ => abs_nonneg _
      rw [h1, abs_of_nonneg hnn, h2, h3] at hcs
      calc ∫ θ' in (-π)..π, |g2 θ'| ≤ √(2 * π) * √(∫ θ' in (-π)..π, g2 θ' ^ 2) := hcs
        _ ≤ √(2 * π) * √(B0 ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg2_n) (Real.sqrt_nonneg _)
        _ = √(2 * π) * B0 := by rw [Real.sqrt_sq hB0_nn]
    obtain ⟨ht1_cd, _, ht1_bdd0⟩ := WaveFourier.contDiff_conv_integrable pi_pos
      (hg1_L2.integrable one_le_two) hKtail_cd hCtail_nn hKtail_bdd
    obtain ⟨ht2_cd, _, ht2_bdd0⟩ := WaveFourier.contDiff_conv_integrable pi_pos
      (hg2_L2.integrable one_le_two) hKtail_cd hCtail_nn hKtail_bdd
    have ht1_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j t1 θ| ≤ Mt := fun j hj θ =>
      (ht1_bdd0 j hj θ).trans (mul_le_mul_of_nonneg_right hg1_L1_le hCtail_nn)
    have ht2_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j t2 θ| ≤ Mt := fun j hj θ =>
      (ht2_bdd0 j hj θ).trans (mul_le_mul_of_nonneg_right hg2_L1_le hCtail_nn)
    obtain ⟨hA_eq, hB_eq⟩ := strip_conv_eq_Gev_God hS hR hκ₀ hκ_ge hhi_div hCtail_nn
      (hKtail_cd.of_le (by simp)) (fun v => by simpa using hKtail_bdd 0 (Nat.zero_le _) v)
      hKtail_eq hg1_L2 hg2_L2
    -- Smooth `2π`-periodic multipliers `a1, a2` and remainders `r1, r2`
    have hU_low_E : ∀ y ∈ S.P.E, c ≤ |U_ext y| := fun y hy => by
      have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi :=
        WaveCosine.profile_E_eq_union hlo
      rw [hE_eq] at hy
      have hy_in : y ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
        rcases hy with hy | hy <;> exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hU_eq_ext y hy_in, ← hS.hU]
      rcases hy with hy | hy
      · have h1 := hS.U_lower (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [hS.hU, stripU_odd hS.strip y, ← hS.hU] at h1
        linarith [neg_le_abs (S.U y)]
      · exact (hS.U_lower y hy).trans (le_abs_self _)
    have hsupp_U : ∀ y : ℝ, |U_ext y| < c → S.P.p y = 0 := fun y hy => by
      have hnotE : y ∉ S.P.E := fun hmem => not_le.mpr hy (hU_low_E y hmem)
      have hnotIoo : |y| ∉ Ioo S.P.lo S.P.hi := fun hmem => hnotE ⟨hmem.1.le, hmem.2.le⟩
      have hφ0 : S.P.φ y = 0 := by
        have h1 := hS.strip.φ_zero |y| (abs_nonneg y) hnotIoo
        rcases le_or_gt 0 y with h | h
        · rwa [abs_of_nonneg h] at h1
        · rwa [abs_of_neg h, hS.strip.φ_even] at h1
      simp [Profile.p, hφ0]
    obtain ⟨ha10_cd, ha20_cd, ha10_bdd, ha20_bdd⟩ :=
      contDiff_and_bounds_coeff_a12 hc hMU1 hMp_nn hμ0 hμ1 hU_cd3 hU_bdd3 hp_cd3 hp_bdd3 hsupp_U
    obtain ⟨ha1s_cd, ha1s_bdd⟩ := iteratedDeriv_comp_const_mul_le ha10_cd hR hMa0_nn ha10_bdd
    obtain ⟨ha2s_cd, ha2s_bdd⟩ := iteratedDeriv_comp_const_mul_le ha20_cd hR hMa0_nn ha20_bdd
    let a1_raw : ℝ → ℝ := fun θ => R * (S.P.p (R * θ) * U_ext (R * θ) / (U_ext (R * θ) ^ 2 + μ ^ 2))
    let a2_raw : ℝ → ℝ := fun θ => R * (μ * S.P.p (R * θ) / (U_ext (R * θ) ^ 2 + μ ^ 2))
    have ha1_raw_cd : ContDiff ℝ (m + 3) a1_raw := contDiff_const.mul ha1s_cd
    have ha2_raw_cd : ContDiff ℝ (m + 3) a2_raw := contDiff_const.mul ha2s_cd
    have ha1_raw_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j a1_raw θ| ≤ Ma := fun j hj θ => by
      dsimp only [a1_raw]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (ha1s_bdd j hj θ) hR.le
    have ha2_raw_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j a2_raw θ| ≤ Ma := fun j hj θ => by
      dsimp only [a2_raw]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (ha2s_bdd j hj θ) hR.le
    have hp_zero_far : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → S.P.p (R * θ) = 0 := fun θ hθ => by
      have hgt : S.P.hi < |R * θ| := by
        rw [abs_mul, abs_of_pos hR]
        have h1 : S.P.hi < R * (π / 4) := by rw [← div_lt_iff₀' hR]; exact hhi_div
        have h2 : R * (π / 4) < R * (3 * π / 4) := mul_lt_mul_of_pos_left (by linarith [pi_pos]) hR
        have h3 : R * (3 * π / 4) ≤ R * |θ| := mul_le_mul_of_nonneg_left hθ hR.le
        exact lt_of_lt_of_le (h1.trans h2) h3
      have hnotIoo : |R * θ| ∉ Ioo S.P.lo S.P.hi := fun h => not_lt.mpr h.2.le hgt
      have hφ0 : S.P.φ (R * θ) = 0 := by
        have h1 := hS.strip.φ_zero |R * θ| (abs_nonneg _) hnotIoo
        rcases le_or_gt 0 (R * θ) with h | h
        · rwa [abs_of_nonneg h] at h1
        · rwa [abs_of_neg h, hS.strip.φ_even] at h1
      simp [Profile.p, hφ0]
    have ha1_raw_supp : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → a1_raw θ = 0 := fun θ hθ => by
      simp [a1_raw, hp_zero_far θ hθ]
    have ha2_raw_supp : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → a2_raw θ = 0 := fun θ hθ => by
      simp [a2_raw, hp_zero_far θ hθ]
    let r1_raw : ℝ → ℝ := fun θ => -(a1_raw θ * t1 θ) + a2_raw θ * t2 θ
    let r2_raw : ℝ → ℝ := fun θ => -(a1_raw θ * t2 θ) - a2_raw θ * t1 θ
    have hr1_raw_cd : ContDiff ℝ (m + 3) r1_raw :=
      (ha1_raw_cd.mul ht1_cd).neg.add (ha2_raw_cd.mul ht2_cd)
    have hr2_raw_cd : ContDiff ℝ (m + 3) r2_raw :=
      (ha1_raw_cd.mul ht2_cd).neg.sub (ha2_raw_cd.mul ht1_cd)
    have hr1_raw_supp : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → r1_raw θ = 0 := fun θ hθ => by
      simp [r1_raw, ha1_raw_supp θ hθ, ha2_raw_supp θ hθ]
    have hr2_raw_supp : ∀ θ : ℝ, 3 * π / 4 ≤ |θ| → r2_raw θ = 0 := fun θ hθ => by
      simp [r2_raw, ha1_raw_supp θ hθ, ha2_raw_supp θ hθ]
    have hr1_raw_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j r1_raw θ| ≤ Mr := by
      have h := iteratedDeriv_signed_sum_mul_le hMa_nn hMt_nn ha1_raw_cd ht1_cd ha2_raw_cd ht2_cd
        ha1_raw_bdd ht1_bdd ha2_raw_bdd ht2_bdd 1 (by norm_num)
      simpa only [r1_raw, one_mul] using h
    have hr2_raw_bdd : ∀ j ≤ m + 3, ∀ θ, |iteratedDeriv j r2_raw θ| ≤ Mr := by
      have h := iteratedDeriv_signed_sum_mul_le hMa_nn hMt_nn ha1_raw_cd ht2_cd ha2_raw_cd ht1_cd
        ha1_raw_bdd ht2_bdd ha2_raw_bdd ht1_bdd (-1) (by norm_num)
      simpa only [r2_raw, neg_one_mul, ← sub_eq_add_neg] using h
    let a1 : ℝ → ℝ := WaveFourier.periodicExt a1_raw
    let a2 : ℝ → ℝ := WaveFourier.periodicExt a2_raw
    let r1 : ℝ → ℝ := WaveFourier.periodicExt r1_raw
    let r2 : ℝ → ℝ := WaveFourier.periodicExt r2_raw
    obtain ⟨ha1_cd, ha1_bdd⟩ := WaveFourier.contDiff_periodicExt ha1_raw_cd ha1_raw_supp hMa_nn ha1_raw_bdd
    obtain ⟨ha2_cd, ha2_bdd⟩ := WaveFourier.contDiff_periodicExt ha2_raw_cd ha2_raw_supp hMa_nn ha2_raw_bdd
    obtain ⟨hr1_cd, hr1_bdd⟩ := WaveFourier.contDiff_periodicExt hr1_raw_cd hr1_raw_supp hMr_nn hr1_raw_bdd
    obtain ⟨hr2_cd, hr2_bdd⟩ := WaveFourier.contDiff_periodicExt hr2_raw_cd hr2_raw_supp hMr_nn hr2_raw_bdd
    -- A.e. coupled equations on `Icc (-π) π`
    set Apos : Set ℝ := Icc (S.P.lo / R) (S.P.hi / R)
    set Aneg : Set ℝ := Icc (-(S.P.hi / R)) (-(S.P.lo / R))
    set As : Set ℝ := {θ : ℝ | R * θ ∈ S.P.E}
    have hAs_eq : As = Aneg ∪ Apos := by ext θ; exact hE_scaled θ
    have hAs_meas : MeasurableSet As := by rw [hAs_eq]; exact measurableSet_Icc.union measurableSet_Icc
    have hqmp_pos : QuasiMeasurePreserving (fun θ : ℝ => R * θ)
        (volume.restrict Apos) (volume.restrict S.P.Eplus) := by
      refine ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
      have h1 : (fun θ : ℝ => R * θ) ⁻¹' S.P.Eplus = Apos := by
        ext θ; simp only [mem_preimage, Profile.Eplus, Apos, mem_Icc]
        constructor <;> intro ⟨a1, a2⟩
        · exact ⟨(div_le_iff₀ hR).mpr (by linarith), (le_div_iff₀ hR).mpr (by linarith)⟩
        · exact ⟨by rwa [div_le_iff₀ hR, mul_comm] at a1, by rwa [le_div_iff₀ hR, mul_comm] at a2⟩
      have hmap : Measure.map (fun θ : ℝ => R * θ) (volume.restrict Apos) =
          ENNReal.ofReal R⁻¹ • volume.restrict S.P.Eplus := by
        have hEplus_meas : MeasurableSet S.P.Eplus := measurableSet_Icc
        rw [← h1, ← Measure.restrict_map (measurable_const_mul R) hEplus_meas,
          Real.map_volume_mul_left hR.ne', abs_of_pos (inv_pos.mpr hR), Measure.restrict_smul]
      rw [hmap]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    have heq_pos : ∀ᵐ θ ∂(volume.restrict Apos),
        g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
        g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hqmp_pos.ae hcrit.eqD, hqmp_pos.ae hcrit.eqK]
        with θ hθ hD hK
      have hθ_pos : 0 < θ := lt_of_lt_of_le hlo_div hθ.1
      have hθ_pi4 : θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, hhi_div]⟩
      have hθ_pi : θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi4.1, pi_pos], by linarith [hθ_pi4.2, pi_pos]⟩
      have hy_mem : R * θ ∈ S.P.Eplus :=
        ⟨(div_le_iff₀ hR).mp hθ.1 |> fun h => by linarith, (le_div_iff₀ hR).mp hθ.2 |> fun h => by linarith⟩
      have hy_pos : 0 < R * θ := mul_pos hR hθ_pos
      have hyE : R * θ ∈ S.P.E := by rw [WaveCosine.profile_E_eq_union hlo]; exact Or.inr hy_mem
      have hy_ext : R * θ ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) :=
        ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
      have hU_eq_y : U_ext (R * θ) = S.U (R * θ) := by rw [hU_eq_ext _ hy_ext, hS.hU]
      have hU_pos : 0 < S.U (R * θ) := lt_of_lt_of_le hc (hS.U_lower (R * θ) hy_mem)
      have hUB : |S.UB 0 (R * θ)| = S.U (R * θ) := by
        simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hU_pos]
      simp only [Shear.opD, Shear.opK, hUB] at hD hK
      have hp_y : S.P.p (R * θ) = S.P.φ (R * θ) ^ 2 := by
        simp [Profile.p, Real.sign_of_pos hy_pos]
      have ha1_eq : a1 θ = a1_raw θ := WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi
      have ha2_eq : a2 θ = a2_raw θ := WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi
      have hr1_eq : r1 θ = r1_raw θ := WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ_pi
      have hr2_eq : r2 θ = r2_raw θ := WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ_pi
      rw [ha1_eq, ha2_eq, hr1_eq, hr2_eq]
      have hcomb1 : a1_raw θ * WaveFourier.gkerTRawConv κ g1 θ - a2_raw θ * WaveFourier.gkerTRawConv κ g2 θ + r1_raw θ =
          (S.P.p (R * θ) * S.U (R * θ) * (R * (WaveFourier.gkerTRawConv κ g1 θ - t1 θ)) -
            μ * S.P.p (R * θ) * (R * (WaveFourier.gkerTRawConv κ g2 θ - t2 θ))) /
            (S.U (R * θ) ^ 2 + μ ^ 2) := by
        dsimp only [a1_raw, a2_raw, r1_raw]; rw [hU_eq_y]; ring
      have hcomb2 : a1_raw θ * WaveFourier.gkerTRawConv κ g2 θ + a2_raw θ * WaveFourier.gkerTRawConv κ g1 θ + r2_raw θ =
          (S.P.p (R * θ) * S.U (R * θ) * (R * (WaveFourier.gkerTRawConv κ g2 θ - t2 θ)) +
            μ * S.P.p (R * θ) * (R * (WaveFourier.gkerTRawConv κ g1 θ - t1 θ))) /
            (S.U (R * θ) ^ 2 + μ ^ 2) := by
        dsimp only [a1_raw, a2_raw, r2_raw]; rw [hU_eq_y]; ring
      rw [hcomb1, hcomb2, hA_eq θ hθ_pi4, hB_eq θ hθ_pi4, abs_of_pos hθ_pos, Real.sign_of_pos hθ_pos,
        mul_one, hp_y]
      have hg1_y : g1 θ = μ * S.P.φ (R * θ) * q (R * θ) := by simp [g1, hyE, abs_of_pos hθ_pos]
      have hg2_y : g2 θ = μ * S.P.φ (R * θ) * Pv (R * θ) := by
        simp [g2, hyE, abs_of_pos hθ_pos, Real.sign_of_pos hθ_pos]
      have hden : S.U (R * θ) ^ 2 + μ ^ 2 ≠ 0 := by positivity
      rw [hg1_y, hg2_y]
      constructor
      · rw [eq_div_iff hden]
        linear_combination (μ * S.P.φ (R * θ) * S.U (R * θ)) * hD - (μ ^ 2 * S.P.φ (R * θ)) * hK
      · rw [eq_div_iff hden]
        linear_combination (μ * S.P.φ (R * θ) * S.U (R * θ)) * hK + (μ ^ 2 * S.P.φ (R * θ)) * hD
    have heq_neg : ∀ᵐ θ ∂(volume.restrict Aneg),
        g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
        g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
      have hmp : MeasurePreserving Neg.neg (volume.restrict Aneg) (volume.restrict Apos) := by
        refine ⟨measurable_neg, ?_⟩
        have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Apos)
        have hpre : Neg.neg ⁻¹' Apos = Aneg := by
          ext x; simp only [mem_preimage, Apos, Aneg, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
        rw [hpre] at h1
        exact h1.map_eq
      filter_upwards [ae_restrict_mem measurableSet_Icc, hmp.quasiMeasurePreserving.ae heq_pos] with θ hθ hpos
      have hθ_pi4 : θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ.1, hhi_div], by linarith [hθ.2, pi_pos]⟩
      have hθ_pi : θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi4.1, pi_pos], by linarith [hθ_pi4.2, pi_pos]⟩
      have hneg_pi4 : -θ ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [hθ_pi4.2], by linarith [hθ_pi4.1]⟩
      have hneg_pi : -θ ∈ Icc (-π) π := ⟨by linarith [hθ_pi.2], by linarith [hθ_pi.1]⟩
      have hy_ext : R * θ ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
        have h1 : R * θ ∈ S.P.E := by rw [hE_scaled]; exact Or.inl hθ
        rw [WaveCosine.profile_E_eq_union hlo] at h1
        rcases h1 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hnegy_ext : R * (-θ) ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
        rw [mul_neg]; exact ⟨by linarith [hy_ext.2], by linarith [hy_ext.1]⟩
      have hU_neg : U_ext (R * (-θ)) = -U_ext (R * θ) := by
        rw [hU_eq_ext _ hnegy_ext, hU_eq_ext _ hy_ext, mul_neg, stripU_odd hS.strip]
      have hp_neg : S.P.p (R * (-θ)) = -S.P.p (R * θ) := by
        simp [Profile.p, mul_neg, Real.sign_neg, hS.strip.φ_even]
      have ha1_neg : a1 (-θ) = a1 θ := by
        dsimp only [a1]
        rw [WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi]
        dsimp only [a1_raw]; rw [hp_neg, hU_neg]; ring
      have ha2_neg : a2 (-θ) = -a2 θ := by
        dsimp only [a2]
        rw [WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi]
        dsimp only [a2_raw]; rw [hp_neg, hU_neg]; ring
      -- Also `A(-θ) = A(θ)` and `B(-θ) = -B(θ)`, so `a1(-θ) * (u1(-θ) - t1(-θ)) = a1(θ) * (u1(θ) - t1(θ))`!
      have hA_neg : WaveFourier.gkerTRawConv κ g1 (-θ) - t1 (-θ) =
          WaveFourier.gkerTRawConv κ g1 θ - t1 θ := by
        have h1 := hA_eq (-θ) hneg_pi4
        have h2 := hA_eq θ hθ_pi4
        rw [abs_neg] at h1
        exact mul_left_cancel₀ hR.ne' (h1.trans h2.symm)
      have hB_neg : WaveFourier.gkerTRawConv κ g2 (-θ) - t2 (-θ) =
          -(WaveFourier.gkerTRawConv κ g2 θ - t2 θ) := by
        have h1 := hB_eq (-θ) hneg_pi4
        have h2 := hB_eq θ hθ_pi4
        rw [abs_neg, Real.sign_neg] at h1
        have h3 : R * (WaveFourier.gkerTRawConv κ g2 (-θ) - t2 (-θ)) =
            R * (-(WaveFourier.gkerTRawConv κ g2 θ - t2 θ)) := by linarith
        exact mul_left_cancel₀ hR.ne' h3
      have hr1_neg : a1 (-θ) * WaveFourier.gkerTRawConv κ g1 (-θ) -
            a2 (-θ) * WaveFourier.gkerTRawConv κ g2 (-θ) + r1 (-θ) =
          a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ := by
        dsimp only [a1, a2, r1]
        rw [WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ_pi,
          WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi]
        have ha1r : a1_raw (-θ) = a1_raw θ := by dsimp only [a1_raw]; rw [hp_neg, hU_neg]; ring
        have ha2r : a2_raw (-θ) = -a2_raw θ := by dsimp only [a2_raw]; rw [hp_neg, hU_neg]; ring
        dsimp only [r1_raw]
        rw [ha1r, ha2r]
        linear_combination a1_raw θ * hA_neg + a2_raw θ * hB_neg
      have hr2_neg : a1 (-θ) * WaveFourier.gkerTRawConv κ g2 (-θ) +
            a2 (-θ) * WaveFourier.gkerTRawConv κ g1 (-θ) + r2 (-θ) =
          -(a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ) := by
        dsimp only [a1, a2, r2]
        rw [WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ_pi,
          WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hneg_pi,
          WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ_pi,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ_pi]
        have ha1r : a1_raw (-θ) = a1_raw θ := by dsimp only [a1_raw]; rw [hp_neg, hU_neg]; ring
        have ha2r : a2_raw (-θ) = -a2_raw θ := by dsimp only [a2_raw]; rw [hp_neg, hU_neg]; ring
        dsimp only [r2_raw]
        rw [ha1r, ha2r]
        linear_combination a1_raw θ * hB_neg - a2_raw θ * hA_neg
      rw [hg1_even, hg2_odd, hr1_neg, hr2_neg] at hpos
      exact ⟨hpos.1, by linarith [hpos.2]⟩
    have heq_all : ∀ᵐ θ ∂(volume.restrict (Icc (-π) π)),
        g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
        g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
      have heq_As : ∀ᵐ θ ∂(volume.restrict As),
          g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
          g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
        rw [hAs_eq, ae_restrict_union_iff]; exact ⟨heq_neg, heq_pos⟩
      have heq_compl : ∀ᵐ θ ∂(volume.restrict (Icc (-π) π \ As)),
          g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
          g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
        filter_upwards [ae_restrict_mem (measurableSet_Icc.diff hAs_meas)] with θ hθ
        have hnotE : R * θ ∉ S.P.E := hθ.2
        have hnotIoo : |R * θ| ∉ Ioo S.P.lo S.P.hi := fun hm => hnotE ⟨hm.1.le, hm.2.le⟩
        have hφ0 : S.P.φ (R * θ) = 0 := by
          have h1 := hS.strip.φ_zero |R * θ| (abs_nonneg _) hnotIoo
          rcases le_or_gt 0 (R * θ) with h | h
          · rwa [abs_of_nonneg h] at h1
          · rwa [abs_of_neg h, hS.strip.φ_even] at h1
        have hp0 : S.P.p (R * θ) = 0 := by simp [Profile.p, hφ0]
        dsimp only [a1, a2, r1, r2]
        rw [WaveFourier.periodicExt_eq_of_mem ha1_raw_supp hθ.1,
          WaveFourier.periodicExt_eq_of_mem ha2_raw_supp hθ.1,
          WaveFourier.periodicExt_eq_of_mem hr1_raw_supp hθ.1,
          WaveFourier.periodicExt_eq_of_mem hr2_raw_supp hθ.1]
        simp [g1, g2, a1_raw, a2_raw, r1_raw, r2_raw, hnotE, hp0]
      have hsub : Icc (-π) π ⊆ As ∪ (Icc (-π) π \ As) := fun θ hθ => by
        by_cases h : θ ∈ As
        · exact Or.inl h
        · exact Or.inr ⟨hθ, h⟩
      have hunion : ∀ᵐ θ ∂(volume.restrict (As ∪ (Icc (-π) π \ As))),
          g1 θ = a1 θ * WaveFourier.gkerTRawConv κ g1 θ - a2 θ * WaveFourier.gkerTRawConv κ g2 θ + r1 θ ∧
          g2 θ = a1 θ * WaveFourier.gkerTRawConv κ g2 θ + a2 θ * WaveFourier.gkerTRawConv κ g1 θ + r2 θ := by
        rw [ae_restrict_union_iff]; exact ⟨heq_As, heq_compl⟩
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hunion
    -- Apply `bootstrap_gkerT_system`!
    obtain ⟨hu1_cd, hu2_cd, hu_bdd⟩ := WaveFourier.bootstrap_gkerT_system
      hκ₀ hκ_ge hB0_nn hMa_nn hMr_nn
      hg1_L2 hg2_L2 hg1_n hg2_n
      ha1_cd (WaveFourier.periodicExt_periodic _) ha1_bdd
      ha2_cd (WaveFourier.periodicExt_periodic _) ha2_bdd
      hr1_cd (WaveFourier.periodicExt_periodic _) hr1_bdd
      hr2_cd (WaveFourier.periodicExt_periodic _) hr2_bdd
      (heq_all.mono fun _ h => h.1) (heq_all.mono fun _ h => h.2)
    -- Build `u1_y(y) := R * (gkerTRawConv κ g1 (y / R) - t1 (y / R))` and `u2_y`
    have hdiff1_cd : ContDiff ℝ m (fun θ => WaveFourier.gkerTRawConv κ g1 θ - t1 θ) :=
      hu1_cd.sub (ht1_cd.of_le (by exact_mod_cast Nat.le_add_right m 3))
    have hdiff2_cd : ContDiff ℝ m (fun θ => WaveFourier.gkerTRawConv κ g2 θ - t2 θ) :=
      hu2_cd.sub (ht2_cd.of_le (by exact_mod_cast Nat.le_add_right m 3))
    have hdiff1_bdd : ∀ j ≤ m, ∀ θ, |iteratedDeriv j (fun t => WaveFourier.gkerTRawConv κ g1 t - t1 t) θ| ≤ Mu0 + Mt := by
      intro j hj θ
      have hsub := iteratedDeriv_sub
        ((hu1_cd.of_le (by exact_mod_cast hj)).contDiffAt (x := θ))
        ((ht1_cd.of_le (by exact_mod_cast (hj.trans (Nat.le_add_right m 3)))).contDiffAt (x := θ))
      change |iteratedDeriv j (WaveFourier.gkerTRawConv κ g1 - t1) θ| ≤ Mu0 + Mt
      rw [hsub]
      calc |iteratedDeriv j (WaveFourier.gkerTRawConv κ g1) θ - iteratedDeriv j t1 θ|
          ≤ |iteratedDeriv j (WaveFourier.gkerTRawConv κ g1) θ| + |iteratedDeriv j t1 θ| := abs_sub _ _
        _ ≤ Mu0 + Mt := add_le_add (hu_bdd j hj θ).1 (ht1_bdd j (hj.trans (Nat.le_add_right m 3)) θ)
    have hdiff2_bdd : ∀ j ≤ m, ∀ θ, |iteratedDeriv j (fun t => WaveFourier.gkerTRawConv κ g2 t - t2 t) θ| ≤ Mu0 + Mt := by
      intro j hj θ
      have hsub := iteratedDeriv_sub
        ((hu2_cd.of_le (by exact_mod_cast hj)).contDiffAt (x := θ))
        ((ht2_cd.of_le (by exact_mod_cast (hj.trans (Nat.le_add_right m 3)))).contDiffAt (x := θ))
      change |iteratedDeriv j (WaveFourier.gkerTRawConv κ g2 - t2) θ| ≤ Mu0 + Mt
      rw [hsub]
      calc |iteratedDeriv j (WaveFourier.gkerTRawConv κ g2) θ - iteratedDeriv j t2 θ|
          ≤ |iteratedDeriv j (WaveFourier.gkerTRawConv κ g2) θ| + |iteratedDeriv j t2 θ| := abs_sub _ _
        _ ≤ Mu0 + Mt := add_le_add (hu_bdd j hj θ).2 (ht2_bdd j (hj.trans (Nat.le_add_right m 3)) θ)
    obtain ⟨hs1_cd, hs1_bdd⟩ := iteratedDeriv_comp_const_mul_le hdiff1_cd (inv_pos.mpr hR)
      (by positivity : 0 ≤ Mu0 + Mt) hdiff1_bdd
    obtain ⟨hs2_cd, hs2_bdd⟩ := iteratedDeriv_comp_const_mul_le hdiff2_cd (inv_pos.mpr hR)
      (by positivity : 0 ≤ Mu0 + Mt) hdiff2_bdd
    let u1y : ℝ → ℝ := fun y => R * (WaveFourier.gkerTRawConv κ g1 (R⁻¹ * y) - t1 (R⁻¹ * y))
    let u2y : ℝ → ℝ := fun y => R * (WaveFourier.gkerTRawConv κ g2 (R⁻¹ * y) - t2 (R⁻¹ * y))
    have hu1y_cd : ContDiff ℝ m u1y := contDiff_const.mul hs1_cd
    have hu2y_cd : ContDiff ℝ m u2y := contDiff_const.mul hs2_cd
    have hu1y_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j u1y y| ≤ Mu := fun j hj y => by
      dsimp only [u1y]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (hs1_bdd j hj y) hR.le
    have hu2y_bdd : ∀ j ≤ m, ∀ y, |iteratedDeriv j u2y y| ≤ Mu := fun j hj y => by
      dsimp only [u2y]
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (hs2_bdd j hj y) hR.le
    -- Conclude `CmLe` via `CmLe_of_u1_u2`!
    refine CmLe_of_u1_u2 hlo hlt hc hMU1 hMu_nn hμ0 hμ1
      (hU_cd3.of_le (by exact_mod_cast Nat.le_add_right m 3))
      (fun j hj y => hU_bdd3 j (hj.trans (Nat.le_add_right m 3)) y)
      hU_low_E hu1y_cd hu1y_bdd hu2y_cd hu2y_bdd ?_
    intro a ha
    have ha_ext : a.2 ∈ Icc (-(S.P.hi + 1)) (S.P.hi + 1) := by
      rw [WaveCosine.profile_E_eq_union hlo] at ha
      rcases ha with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hU_y : U_ext a.2 = S.U a.2 := by rw [hU_eq_ext _ ha_ext, hS.hU]
    have hθ_mem : R⁻¹ * a.2 ∈ Icc (-(π / 4)) (π / 4) := by
      have ha_abs : |a.2| ≤ S.P.hi := ha.2
      rw [abs_le] at ha_abs
      have h1 : S.P.hi / R < π / 4 := hhi_div
      constructor
      · have : -(S.P.hi / R) ≤ R⁻¹ * a.2 := by
          rw [inv_mul_eq_div, ← neg_div]; exact div_le_div_of_nonneg_right ha_abs.1 hR.le
        linarith
      · have : R⁻¹ * a.2 ≤ S.P.hi / R := by
          rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right ha_abs.2 hR.le
        linarith
    have hu1_val : u1y a.2 = μ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2| := by
      dsimp only [u1y]
      rw [hA_eq (R⁻¹ * a.2) hθ_mem, abs_mul, abs_of_pos (inv_pos.mpr hR), ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul]
    have hu2_val : u2y a.2 = μ * Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| := by
      dsimp only [u2y]
      have hsign_sc : Real.sign (R⁻¹ * a.2) = Real.sign a.2 := by
        rcases lt_trichotomy a.2 0 with h | h | h
        · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg (inv_pos.mpr hR) h)]
        · simp [h]
        · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos (inv_pos.mpr hR) h)]
      rw [hB_eq (R⁻¹ * a.2) hθ_mem, abs_mul, abs_of_pos (inv_pos.mpr hR), ← mul_assoc,
        mul_inv_cancel₀ hR.ne', one_mul, hsign_sc]
    rw [hU_y, hu1_val, hu2_val]
    have hring : ∀ (A B U : ℝ),
        -(Real.cos a.1 * (μ * (A * U - μ * B) / (U ^ 2 + μ ^ 2))) +
          Real.sin a.1 * (μ * (B * U + μ * A) / (U ^ 2 + μ ^ 2)) =
        -(Real.cos a.1 * ((U * (μ * A) - μ * (μ * B)) / (U ^ 2 + μ ^ 2))) +
          Real.sin a.1 * ((U * (μ * B) + μ * (μ * A)) / (U ^ 2 + μ ^ 2)) := fun _ _ _ => by ring
    simpa only [mul_assoc] using hring
      (S.Gev lamf (fun t => S.P.φ t * q t) |a.2|)
      (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)
      (S.U a.2)
  · exact ⟨0, fun _ _ _ _ _ _ hnear hlt => absurd (by linarith : S.lamC < S.lamC / 2) (by linarith)⟩

/-- Core proof of **`Z1_bounds`** (`sqg.tex` line 1517 in the strip). -/
theorem Z1_bounds_strip_core {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
      CmLe S.P m
        (fun a : ℝ × ℝ =>
          -(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
            (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
            (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
          Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
            (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
            (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) Cm := by
  obtain ⟨Cm, h⟩ := Z1_bounds_strip_unif hS m
  exact ⟨Cm, 1, h⟩

end SQG.WaveZ1

