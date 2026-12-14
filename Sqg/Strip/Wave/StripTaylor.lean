/-
`sqg.tex`, Section 8 (`l:series`, strip case): exact decomposition of `graphF ϱ none` via `deltaT`,
finite `r`-Taylor expansion via `phiKer_eq_sum_add_rem`, zero horizontal mean of `graphF`,
`C^m` smoothness and bounds for the multilinear kernel operators `multiOpStrip` and the `(n+1)`-th
Taylor remainder `remOpStrip`.
-/
import Sqg.Strip.Wave.TaylorCore

open Real Set MeasureTheory Filter Topology
open scoped ContDiff BigOperators

noncomputable section

namespace SQG.WaveStripTaylor

open SQG SQG.WaveKernel SQG.WaveCosine SQG.WaveZ1 SQG.WaveMode SQG.WaveTaylor

/-! ### Section 1: Kernel building blocks `deltaKer`, `kpKer`, `remKer` -/

/-- Exact kernel difference `(2π)⁻¹ ((u² + (v + Δ)²)^{-1/2} - (u² + v²)^{-1/2})`. -/
def deltaKer (u v Δ : ℝ) : ℝ :=
  (2 * π)⁻¹ * ((u ^ 2 + (v + Δ) ^ 2) ^ (-(1 / 2 : ℝ)) - (u ^ 2 + v ^ 2) ^ (-(1 / 2 : ℝ)))

/-- `p`-th Taylor kernel `K_p(u, v) = (2π)⁻¹ a_p(v / r) / r^{p+1}` where `r = √(u² + v²)`. -/
def kpKer (p : ℕ) (u v : ℝ) : ℝ :=
  if u = 0 ∧ v = 0 then 0
  else (2 * π)⁻¹ * phiCoeff p (v / √(u ^ 2 + v ^ 2)) / √(u ^ 2 + v ^ 2) ^ (p + 1)

/-- `n`-th Taylor remainder kernel `R_n(u, v, Δ)`. -/
def remKer (n : ℕ) (u v Δ : ℝ) : ℝ :=
  if u = 0 ∧ v = 0 then 0
  else (2 * π)⁻¹ * (Δ / √(u ^ 2 + v ^ 2)) ^ (n + 1) *
    phiRem n (v / √(u ^ 2 + v ^ 2)) (Δ / √(u ^ 2 + v ^ 2)) / √(u ^ 2 + v ^ 2)

lemma sqrt_sq_add_sq_pos {u v : ℝ} (h : ¬(u = 0 ∧ v = 0)) : 0 < √(u ^ 2 + v ^ 2) := by
  refine Real.sqrt_pos.mpr ?_
  rcases not_and_or.mp h with hu | hv
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)

lemma abs_div_sqrt_le_one (u v : ℝ) : |v / √(u ^ 2 + v ^ 2)| ≤ 1 := by
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hr : 0 < √(u ^ 2 + v ^ 2) := sqrt_sq_add_sq_pos h
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    calc |v| = √(v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
      _ ≤ √(u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])

lemma abs_fst_le_sqrt (u v : ℝ) : |u| ≤ √(u ^ 2 + v ^ 2) := by
  calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
    _ ≤ √(u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg v])

lemma abs_snd_le_sqrt (u v : ℝ) : |v| ≤ √(u ^ 2 + v ^ 2) := by
  calc |v| = √(v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
    _ ≤ √(u ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])

/-- Factorization `deltaKer u v Δ = (2π r)⁻¹ * phiKer (v / r) (Δ / r)` for `(u, v) ≠ (0, 0)`. -/
lemma deltaKer_eq_phiKer {u v Δ : ℝ} (h : ¬(u = 0 ∧ v = 0)) :
    deltaKer u v Δ =
      (2 * π * √(u ^ 2 + v ^ 2))⁻¹ * phiKer (v / √(u ^ 2 + v ^ 2)) (Δ / √(u ^ 2 + v ^ 2)) := by
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := sqrt_sq_add_sq_pos h
  have hr2 : u ^ 2 + v ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hquad : u ^ 2 + (v + Δ) ^ 2 = r ^ 2 * (1 + 2 * (v / r) * (Δ / r) + (Δ / r) ^ 2) := by
    have h1 : (v / r) * (Δ / r) * r ^ 2 = v * Δ := by field_simp [hr.ne']
    have h2 : (Δ / r) ^ 2 * r ^ 2 = Δ ^ 2 := by field_simp [hr.ne']
    nlinarith [hr2, h1, h2]
  have hr_rpow : (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num
    exact Real.rpow_neg_one r
  unfold deltaKer phiKer
  rw [hquad, Real.mul_rpow (sq_nonneg r) (by
    have h3 : 0 ≤ u ^ 2 + (v + Δ) ^ 2 := by positivity
    rw [hquad] at h3
    exact nonneg_of_mul_nonneg_right h3 (sq_pos_of_pos hr)), hr2, hr_rpow]
  field_simp [hr.ne']

/-- Exact finite Taylor expansion of `deltaKer` with integral remainder. -/
lemma deltaKer_eq_sum_add_rem (n : ℕ) {u v Δ : ℝ} (h : ¬(u = 0 ∧ v = 0))
    (hΔ : |Δ| ≤ √(u ^ 2 + v ^ 2) / 4) :
    deltaKer u v Δ = (∑ p ∈ Finset.Icc 1 n, kpKer p u v * Δ ^ p) + remKer n u v Δ := by
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := sqrt_sq_add_sq_pos h
  have hc : |v / r| ≤ 1 := abs_div_sqrt_le_one u v
  have hs : |Δ / r| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  rw [deltaKer_eq_phiKer h, phiKer_eq_sum_add_rem n hc hs, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [kpKer, h, ↓reduceIte]
    dsimp only [r] at hr ⊢
    rw [div_pow, pow_succ]
    field_simp [hr.ne']; ring
  · simp only [remKer, h, ↓reduceIte]
    dsimp only [r] at hr ⊢
    field_simp [hr.ne']

lemma kpKer_neg (p : ℕ) (u v : ℝ) : kpKer p (-u) (-v) = (-1 : ℝ) ^ p * kpKer p u v := by
  unfold kpKer
  have heq : (-u = 0 ∧ -v = 0) ↔ (u = 0 ∧ v = 0) := by simp
  simp only [heq, neg_sq]
  split_ifs with h
  · ring
  · rw [neg_div, phiCoeff_neg]; ring

lemma kpKer_even_u (p : ℕ) (u v : ℝ) : kpKer p (-u) v = kpKer p u v := by
  unfold kpKer
  have heq : (-u = 0 ∧ v = 0) ↔ (u = 0 ∧ v = 0) := by simp
  simp only [heq, neg_sq]

lemma deltaKer_neg (u v Δ : ℝ) : deltaKer (-u) (-v) (-Δ) = deltaKer u v Δ := by
  unfold deltaKer
  have h1 : (-v + -Δ) ^ 2 = (v + Δ) ^ 2 := by ring
  rw [neg_sq, neg_sq, h1]

lemma kpKer_one (u v : ℝ) :
    kpKer 1 u v = if u = 0 ∧ v = 0 then 0 else -((2 * π)⁻¹ * v / √(u ^ 2 + v ^ 2) ^ 3) := by
  unfold kpKer
  split_ifs with h
  · rfl
  · rw [phiCoeff_one]
    have hr : 0 < √(u ^ 2 + v ^ 2) := sqrt_sq_add_sq_pos h
    field_simp [hr.ne']

lemma kpKer_bound (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, ¬(u = 0 ∧ v = 0) →
      |kpKer p u v| ≤ C / √(u ^ 2 + v ^ 2) ^ (p + 1) := by
  obtain ⟨B, hB, hBd⟩ := phiKer_deriv_bound p
  refine ⟨(2 * π)⁻¹ * (B / (p.factorial : ℝ)), by positivity, fun u v h => ?_⟩
  have hr : 0 < √(u ^ 2 + v ^ 2) := sqrt_sq_add_sq_pos h
  simp only [kpKer, h, ↓reduceIte]
  rw [abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)),
    abs_of_pos (pow_pos hr (p + 1))]
  have hcoeff : |phiCoeff p (v / √(u ^ 2 + v ^ 2))| ≤ B / (p.factorial : ℝ) := by
    unfold phiCoeff
    have hfac_abs : |(p.factorial : ℝ)| = (p.factorial : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p))
    rw [abs_div, hfac_abs]
    exact div_le_div_of_nonneg_right
      (hBd _ 0 (abs_div_sqrt_le_one u v) (by norm_num)) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff (by positivity)) (pow_nonneg hr.le _)

/-- Pointwise bound on `deltaKer` for `|Δ| ≤ r / 4`: combines `O(1/r)` near `0` and
`O(|v| |Δ| / r³ + Δ² / r³)` at infinity. -/
lemma deltaKer_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v Δ : ℝ, ¬(u = 0 ∧ v = 0) → |Δ| ≤ √(u ^ 2 + v ^ 2) / 4 →
      |deltaKer u v Δ| ≤ C * (|v| * |Δ| + Δ ^ 2) / √(u ^ 2 + v ^ 2) ^ 3 := by
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := phiRem_contDiff_and_bound 1 0
  refine ⟨(2 * π)⁻¹ * (1 + Crem), by positivity, fun u v Δ h hΔ => ?_⟩
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := sqrt_sq_add_sq_pos h
  have hc : |v / r| ≤ 1 := abs_div_sqrt_le_one u v
  have hs : |Δ / r| ≤ 1 / 4 := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  rw [deltaKer_eq_sum_add_rem 1 h hΔ]
  have hsum1 : ∑ p ∈ Finset.Icc 1 1, kpKer p u v * Δ ^ p = kpKer 1 u v * Δ := by simp
  rw [hsum1, kpKer_one]
  simp only [remKer, h, ↓reduceIte]
  have hrem_bd : |phiRem 1 (v / r) (Δ / r)| ≤ Crem := by
    simpa using (hCrem (v / r) hc).2 0 le_rfl (Δ / r) (abs_le.mp hs)
  have h1 : |-((2 * π)⁻¹ * v / r ^ 3) * Δ| = (2 * π)⁻¹ * (|v| * |Δ|) / r ^ 3 := by
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)),
      abs_of_pos (pow_pos hr 3)]
    ring
  have h2 : |(2 * π)⁻¹ * (Δ / r) ^ 2 * phiRem 1 (v / r) (Δ / r) / r| ≤
      (2 * π)⁻¹ * Crem * Δ ^ 2 / r ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π)),
      abs_of_nonneg (sq_nonneg _), abs_of_pos hr, div_pow]
    have hrew : (2 * π)⁻¹ * (Δ ^ 2 / r ^ 2) * |phiRem 1 (v / r) (Δ / r)| / r =
        (2 * π)⁻¹ * |phiRem 1 (v / r) (Δ / r)| * Δ ^ 2 / r ^ 3 := by field_simp [hr.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_bd (by positivity)) (sq_nonneg Δ))
      (pow_nonneg hr.le 3)
  calc |-((2 * π)⁻¹ * v / r ^ 3) * Δ + (2 * π)⁻¹ * (Δ / r) ^ 2 * phiRem 1 (v / r) (Δ / r) / r|
      ≤ |-((2 * π)⁻¹ * v / r ^ 3) * Δ| + |(2 * π)⁻¹ * (Δ / r) ^ 2 * phiRem 1 (v / r) (Δ / r) / r| :=
        abs_add_le _ _
    _ ≤ (2 * π)⁻¹ * (|v| * |Δ|) / r ^ 3 + (2 * π)⁻¹ * Crem * Δ ^ 2 / r ^ 3 := add_le_add (le_of_eq h1) h2
    _ ≤ (2 * π)⁻¹ * (1 + Crem) * (|v| * |Δ| + Δ ^ 2) / r ^ 3 := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr.le 3)
        have hpi : 0 < (2 * π)⁻¹ := by positivity
        have hinner : |v| * |Δ| + Crem * Δ ^ 2 ≤ (1 + Crem) * (|v| * |Δ| + Δ ^ 2) := by
          nlinarith [mul_nonneg (abs_nonneg v) (abs_nonneg Δ), sq_nonneg Δ, hCrem_nn]
        have heq : (2 * π)⁻¹ * (|v| * |Δ|) + (2 * π)⁻¹ * Crem * Δ ^ 2 =
            (2 * π)⁻¹ * (|v| * |Δ| + Crem * Δ ^ 2) := by ring
        rw [heq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hinner hpi.le

private lemma iteratedDeriv_comp_affine {f : ℝ → ℝ} (a b : ℝ) :
    ∀ (n : ℕ) (x : ℝ), ContDiffAt ℝ (n + 1 : ℕ) f (a + b * x) →
      iteratedDeriv n (fun s => f (a + b * s)) x = b ^ n * iteratedDeriv n f (a + b * x) := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hf
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hcont : Continuous (fun s : ℝ => a + b * s) := continuous_const.add (continuous_const.mul continuous_id)
    have hopen : ∀ᶠ s in 𝓝 x, ContDiffAt ℝ (n + 2 : ℕ) f (a + b * s) :=
      hcont.continuousAt.tendsto (hf.eventually (by simp))
    have hev : iteratedDeriv n (fun s => f (a + b * s)) =ᶠ[𝓝 x]
        fun s => b ^ n * iteratedDeriv n f (a + b * s) := by
      filter_upwards [hopen] with s hs
      exact ih s (hs.of_le (by norm_cast; omega))
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) (a + b * x)) (a + b * x) := by
      have hcd1 : ContDiffAt ℝ 1 (iteratedDeriv n f) (a + b * x) := by
        have h1 : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n f) (a + b * x) :=
          hf.iteratedFDeriv_right (by norm_cast; omega)
        have heq : iteratedDeriv n f = fun t => iteratedFDeriv ℝ n f t (fun _ => 1) :=
          funext fun t => iteratedDeriv_eq_iteratedFDeriv
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ (fun _ => 1)).contDiff.contDiffAt.comp _ h1
      exact (hcd1.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => a + b * s) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    have h3 : HasDerivAt (fun s => b ^ n * iteratedDeriv n f (a + b * s))
        (b ^ n * (b * deriv (iteratedDeriv n f) (a + b * x))) x :=
      (hd1.scomp x hd2).const_mul (b ^ n)
    rw [h3.deriv, pow_succ]; ring

private lemma iteratedDeriv_iteratedDeriv (k p : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv p f) = iteratedDeriv (k + p) f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, ih, show k + 1 + p = (k + p) + 1 by omega, iteratedDeriv_succ]

/-- Exact derivative identity: `kpKer p u v = (p!)⁻¹ * ∂_v^p [(2π)⁻¹ (u² + v²)^{-1/2}]` for `1 ≤ p`. -/
lemma kpKer_eq_iteratedDeriv {p : ℕ} (hp : 1 ≤ p) {u v : ℝ} (h : ¬(u = 0 ∧ v = 0)) :
    kpKer p u v = (p.factorial : ℝ)⁻¹ *
      iteratedDeriv p (fun t : ℝ => (2 * π)⁻¹ * (u ^ 2 + t ^ 2) ^ (-(1 / 2 : ℝ))) v := by
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := sqrt_sq_add_sq_pos h
  have hr2 : u ^ 2 + v ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  let f : ℝ → ℝ := fun t => (2 * π)⁻¹ * (u ^ 2 + t ^ 2) ^ (-(1 / 2 : ℝ))
  have hscale : ∀ s : ℝ, |s| < 1 / 4 →
      f (v + r * s) = (2 * π * r)⁻¹ * (phiKer (v / r) s + 1) := fun s hs => by
    have hq : u ^ 2 + (v + r * s) ^ 2 = r ^ 2 * (1 + 2 * (v / r) * s + s ^ 2) := by
      have h1 : (v / r) * s * r ^ 2 = v * (r * s) := by field_simp [hr.ne']
      nlinarith [hr2, h1]
    have hpos : 0 < 1 + 2 * (v / r) * s + s ^ 2 :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (phiKer_quad_pos (abs_div_sqrt_le_one u v) hs.le)
    have hr_rpow : (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num; exact Real.rpow_neg_one r
    simp only [f, phiKer, sub_add_cancel]
    rw [hq, Real.mul_rpow (sq_nonneg r) hpos.le, hr_rpow]
    field_simp [hr.ne']
  have hev : (fun s => f (v + r * s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => (2 * π * r)⁻¹ * (phiKer (v / r) s + 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    exact hscale s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
  have h1 : iteratedDeriv p (fun s => f (v + r * s)) 0 =
      iteratedDeriv p (fun s => (2 * π * r)⁻¹ * (phiKer (v / r) s + 1)) 0 :=
    hev.iteratedDeriv_eq p
  have hf_at : ContDiffAt ℝ ∞ f (v + r * 0) := by
    rw [mul_zero, add_zero]
    have hpos : 0 < u ^ 2 + v ^ 2 := by rw [hr2]; exact sq_pos_of_pos hr
    have hq : ContDiffAt ℝ ∞ (fun s : ℝ => u ^ 2 + s ^ 2) v := by fun_prop
    have hrp : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (u ^ 2 + v ^ 2) :=
      contDiffAt_infty.mpr fun _ => contDiffAt_rpow_const (Or.inl hpos.ne')
    exact contDiffAt_const.mul (by simpa only [Function.comp_def] using hrp.comp v hq)
  have hlhs : iteratedDeriv p (fun s => f (v + r * s)) 0 = r ^ p * iteratedDeriv p f v := by
    simpa only [mul_zero, add_zero] using
      iteratedDeriv_comp_affine (f := f) v r p 0 (hf_at.of_le (by simp))
  have hrhs : iteratedDeriv p (fun s => (2 * π * r)⁻¹ * (phiKer (v / r) s + 1)) 0 =
      (2 * π * r)⁻¹ * (iteratedDeriv p (phiKer (v / r)) 0 + if p = 0 then 1 else 0) := by
    rw [iteratedDeriv_const_mul_field]
    congr 1
    cases p with
    | zero => simp
    | succ k =>
      have hrew : (fun s => phiKer (v / r) s + 1) = phiKer (v / r) + fun _ => (1 : ℝ) := rfl
      have hc0 : iteratedDeriv (k + 1) (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
        rw [iteratedDeriv_succ']; simp
      rw [hrew, iteratedDeriv_add ((contDiffAt_phiKer (s := 0) (abs_div_sqrt_le_one u v) (by norm_num)).of_le (by simp))
        contDiffAt_const, hc0]
      simp [r]
  rw [hlhs, hrhs] at h1
  cases p with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero] at h1
    simp only [kpKer, h, ↓reduceIte, phiCoeff]
    have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrp : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    have h2 : iteratedDeriv (k + 1) f v =
        (2 * π * r)⁻¹ * iteratedDeriv (k + 1) (phiKer (v / r)) 0 / r ^ (k + 1) := by
      rw [eq_div_iff hrp, mul_comm]; exact h1
    rw [h2, pow_succ]
    dsimp only [r] at hr hrp ⊢
    field_simp [hr.ne', hfac]; ring

/-- `v`-derivatives of `kpKer p u v` (`p ≥ 1`) satisfy the exact factorial shift identity. -/
lemma iteratedDeriv_kpKer {p : ℕ} (hp : 1 ≤ p) (k : ℕ) {u v : ℝ} (h : ¬(u = 0 ∧ v = 0)) :
    ContDiffAt ℝ ∞ (fun t => kpKer p u t) v ∧
    iteratedDeriv k (fun t => kpKer p u t) v =
      (((p + k).factorial : ℝ) / (p.factorial : ℝ)) * kpKer (p + k) u v := by
  let f : ℝ → ℝ := fun t => (2 * π)⁻¹ * (u ^ 2 + t ^ 2) ^ (-(1 / 2 : ℝ))
  have hf_cd : ∀ t : ℝ, ¬(u = 0 ∧ t = 0) → ContDiffAt ℝ ∞ f t := fun t ht => by
    have hpos : 0 < u ^ 2 + t ^ 2 := by
      have := sqrt_sq_add_sq_pos ht; exact Real.sqrt_pos.mp this
    have hq : ContDiffAt ℝ ∞ (fun s : ℝ => u ^ 2 + s ^ 2) t := by fun_prop
    have hr : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (u ^ 2 + t ^ 2) :=
      contDiffAt_infty.mpr fun _ => contDiffAt_rpow_const (Or.inl hpos.ne')
    exact contDiffAt_const.mul (by simpa only [Function.comp_def] using hr.comp t hq)
  have hopen : IsOpen {t : ℝ | ¬(u = 0 ∧ t = 0)} := by
    by_cases hu : u = 0
    · subst hu
      have : {t : ℝ | ¬((0 : ℝ) = 0 ∧ t = 0)} = {(0 : ℝ)}ᶜ := by ext t; simp
      rw [this]; exact isOpen_compl_singleton
    · have : {t : ℝ | ¬(u = 0 ∧ t = 0)} = univ := by ext t; simp [hu]
      rw [this]; exact isOpen_univ
  have hev : (fun t => kpKer p u t) =ᶠ[𝓝 v] fun t => (p.factorial : ℝ)⁻¹ * iteratedDeriv p f t := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact kpKer_eq_iteratedDeriv (p := p) (hp := hp) ht
  have hcd_rhs : ContDiffAt ℝ ∞ (fun t => (p.factorial : ℝ)⁻¹ * iteratedDeriv p f t) v := by
    have h1 : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ p f) v := (hf_cd v h).iteratedFDeriv_right (by simp)
    have h2 : ContDiffAt ℝ ∞ (iteratedDeriv p f) v := by
      have heq : iteratedDeriv p f = fun t => iteratedFDeriv ℝ p f t (fun _ => 1) :=
        funext fun t => iteratedDeriv_eq_iteratedFDeriv
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ) ℝ (fun _ => 1)).contDiff.contDiffAt.comp v h1
    exact contDiffAt_const.mul h2
  refine ⟨hcd_rhs.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    show iteratedDeriv k (iteratedDeriv p f) v = iteratedDeriv (k + p) f v from
      congrFun (iteratedDeriv_iteratedDeriv k p f) v, add_comm k p]
  have hpk := kpKer_eq_iteratedDeriv (p := p + k) (hp := by omega) h
  have hfac : ((p + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  change (p.factorial : ℝ)⁻¹ * iteratedDeriv (p + k) f v =
    (((p + k).factorial : ℝ) / (p.factorial : ℝ)) * kpKer (p + k) u v
  rw [hpk]
  change (p.factorial : ℝ)⁻¹ * iteratedDeriv (p + k) f v =
    (((p + k).factorial : ℝ) / (p.factorial : ℝ)) * (((p + k).factorial : ℝ)⁻¹ * iteratedDeriv (p + k) f v)
  field_simp [hfac]

/-- Integral representation of `remKer n u v Δ` via `kpKer (n + 1)` — ideal for the opposite
component where `|v + θ Δ| ≥ (3/2) P.lo > 0`. -/
lemma remKer_eq_integral_kpKer (n : ℕ) {u v Δ : ℝ} (h : ¬(u = 0 ∧ v = 0))
    (hΔ : |Δ| ≤ √(u ^ 2 + v ^ 2) / 4) :
    remKer n u v Δ =
      ((n + 1 : ℕ) : ℝ) * Δ ^ (n + 1) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * kpKer (n + 1) u (v + θ * Δ) := by
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr : 0 < r := sqrt_sq_add_sq_pos h
  have hr2 : u ^ 2 + v ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  let f : ℝ → ℝ := fun t => (2 * π)⁻¹ * (u ^ 2 + t ^ 2) ^ (-(1 / 2 : ℝ))
  have hs : |Δ / r| ≤ 1 / 4 := by rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  have hpt : ∀ θ ∈ uIcc (0 : ℝ) 1,
      kpKer (n + 1) u (v + θ * Δ) =
        (((n + 1).factorial : ℝ)⁻¹ * (2 * π * r)⁻¹ / r ^ (n + 1)) *
          iteratedDeriv (n + 1) (phiKer (v / r)) (θ * (Δ / r)) := fun θ hθ => by
    rw [uIcc_of_le zero_le_one] at hθ
    have hθs : |θ * (Δ / r)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_mul_of_nonneg_right hθ.2 (abs_nonneg _)).trans (by rw [one_mul]; exact hs)
    have hquad_pos : 0 < 1 + 2 * (v / r) * (θ * (Δ / r)) + (θ * (Δ / r)) ^ 2 :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        (phiKer_quad_pos (abs_div_sqrt_le_one u v) hθs)
    have hne : ¬(u = 0 ∧ v + θ * Δ = 0) := by
      intro ⟨hu, hv⟩
      have hq : u ^ 2 + (v + θ * Δ) ^ 2 = r ^ 2 * (1 + 2 * (v / r) * (θ * (Δ / r)) + (θ * (Δ / r)) ^ 2) := by
        have h1 : (v / r) * (θ * (Δ / r)) * r ^ 2 = v * (θ * Δ) := by field_simp [hr.ne']
        have h2 : (θ * (Δ / r)) ^ 2 * r ^ 2 = (θ * Δ) ^ 2 := by field_simp [hr.ne']
        nlinarith [hr2, h1, h2]
      rw [hu, hv] at hq
      nlinarith [sq_pos_of_pos hr, hquad_pos]
    rw [kpKer_eq_iteratedDeriv (p := n + 1) (hp := Nat.succ_pos n) hne]
    -- Relate `iteratedDeriv (n + 1) f (v + θ * Δ)` to `iteratedDeriv (n + 1) (phiKer (v / r)) (θ * (Δ / r))`
    have hopen : IsOpen {s : ℝ | 0 < 1 + 2 * (v / r) * s + s ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun s => f (v + r * s)) =ᶠ[𝓝 (θ * (Δ / r))]
        fun s => (2 * π * r)⁻¹ * (phiKer (v / r) s + 1) := by
      filter_upwards [hopen.mem_nhds hquad_pos] with s hs_pos
      have hq : u ^ 2 + (v + r * s) ^ 2 = r ^ 2 * (1 + 2 * (v / r) * s + s ^ 2) := by
        have h1 : (v / r) * s * r ^ 2 = v * (r * s) := by field_simp [hr.ne']
        nlinarith [hr2, h1]
      have hr_rpow : (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num; exact Real.rpow_neg_one r
      simp only [f, phiKer, sub_add_cancel]
      rw [hq, Real.mul_rpow (sq_nonneg r) hs_pos.le, hr_rpow]
      field_simp [hr.ne']
    have h1 := hev.iteratedDeriv_eq (n + 1)
    have hf_at : ContDiffAt ℝ ∞ f (v + r * (θ * (Δ / r))) := by
      have harg : v + r * (θ * (Δ / r)) = v + θ * Δ := by field_simp [hr.ne']
      rw [harg]
      have hpos : 0 < u ^ 2 + (v + θ * Δ) ^ 2 := Real.sqrt_pos.mp (sqrt_sq_add_sq_pos hne)
      have hq : ContDiffAt ℝ ∞ (fun s : ℝ => u ^ 2 + s ^ 2) (v + θ * Δ) := by fun_prop
      have hrp : ContDiffAt ℝ ∞ (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (u ^ 2 + (v + θ * Δ) ^ 2) :=
        contDiffAt_infty.mpr fun _ => contDiffAt_rpow_const (Or.inl hpos.ne')
      exact contDiffAt_const.mul (by simpa only [Function.comp_def] using hrp.comp (v + θ * Δ) hq)
    have hlhs : iteratedDeriv (n + 1) (fun s => f (v + r * s)) (θ * (Δ / r)) =
        r ^ (n + 1) * iteratedDeriv (n + 1) f (v + θ * Δ) := by
      have h1' := iteratedDeriv_comp_affine (f := f) v r (n + 1) (θ * (Δ / r)) (hf_at.of_le (by simp))
      have harg : v + r * (θ * (Δ / r)) = v + θ * Δ := by field_simp [hr.ne']
      rwa [harg] at h1'
    have hrhs : iteratedDeriv (n + 1) (fun s => (2 * π * r)⁻¹ * (phiKer (v / r) s + 1)) (θ * (Δ / r)) =
        (2 * π * r)⁻¹ * iteratedDeriv (n + 1) (phiKer (v / r)) (θ * (Δ / r)) := by
      rw [iteratedDeriv_const_mul_field]
      congr 1
      have hrew : (fun s => phiKer (v / r) s + 1) = phiKer (v / r) + fun _ => (1 : ℝ) := rfl
      have hc0 : iteratedDeriv (n + 1) (fun _ : ℝ => (1 : ℝ)) (θ * (Δ / r)) = 0 := by
        rw [iteratedDeriv_succ']; simp
      rw [hrew, iteratedDeriv_add ((contDiffAt_phiKer (abs_div_sqrt_le_one u v) hθs).of_le (by simp)) contDiffAt_const,
        hc0, add_zero]
    rw [hlhs, hrhs] at h1
    have hrp : r ^ (n + 1) ≠ 0 := pow_ne_zero _ hr.ne'
    have h2 : iteratedDeriv (n + 1) f (v + θ * Δ) =
        (2 * π * r)⁻¹ * iteratedDeriv (n + 1) (phiKer (v / r)) (θ * (Δ / r)) / r ^ (n + 1) := by
      rw [eq_div_iff hrp, mul_comm]; exact h1
    rw [h2]; ring
  simp only [remKer, h, ↓reduceIte, phiRem]
  have hint_congr : ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * kpKer (n + 1) u (v + θ * Δ) =
      (((n + 1).factorial : ℝ)⁻¹ * (2 * π * r)⁻¹ / r ^ (n + 1)) *
        ∫ θ in (0 : ℝ)..1, (1 - θ) ^ n * iteratedDeriv (n + 1) (phiKer (v / r)) (θ * (Δ / r)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [hpt θ hθ]; ring
  rw [hint_congr]
  have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hfac, div_pow]
  dsimp only [r] at hr ⊢
  field_simp [hr.ne', hn1, hnf]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have harg : θ * Δ / √(u ^ 2 + v ^ 2) = Δ * θ / √(u ^ 2 + v ^ 2) := by ring
  rw [harg]

/-! ### Section 2: Strip exact decomposition `deltaT`, `graphF_strip_eq`, and zero horizontal mean -/

/-- The nonlinear potential difference operator `δT_Z q = T_Z q - T_0 q` (cutoff-free!). -/
def deltaT (P : Profile) (lam : ℝ) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x', ∫ y' in P.E, deltaKer ((a.1 - x') / lam) (a.2 - y') (Z a - Z (x', y')) * q (x', y') / lam

/-- Smallness condition ensuring `GraphOK P Z` AND `|Δ| ≤ r / 4` uniformly on `ℝ × P.E`. -/
structure SmallZ (P : Profile) (lam M0 M1 : ℝ) (Z : ℝ × ℝ → ℝ) : Prop where
  M0_nonneg : 0 ≤ M0
  M1_nonneg : 0 ≤ M1
  bound0 : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |Z q| ≤ M0
  bound1 : CmLe P 1 Z M1
  small0 : M0 ≤ P.lo / 4
  small1 : M1 * (lam + 1) ≤ 1 / 4

private lemma norm_fderivWithin_le_of_iterated {a b M1 : ℝ} (hab : a < b) {Z : ℝ × ℝ → ℝ}
    (h1 : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ 1 Z ((univ : Set ℝ) ×ˢ Icc a b) p‖ ≤ M1)
    {p : ℝ × ℝ} (hp : p ∈ (univ : Set ℝ) ×ˢ Icc a b) :
    ‖fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc a b) p‖ ≤ M1 := by
  have hU := uniqueDiffOn_strip hab
  have hEq : fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc a b) p =
      (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) (iteratedFDerivWithin ℝ 1 Z ((univ : Set ℝ) ×ˢ Icc a b) p) :=
    ContinuousLinearMap.ext fun v => by
      simp [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hU p hp)]
  rw [hEq, LinearIsometryEquiv.norm_map]
  exact h1 p hp

lemma SmallZ.toGraphOK {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ : SmallZ P lam M0 M1 Z) : GraphOK P Z where
  small x y hy := (hZ.bound0 (x, y) ⟨trivial, hy⟩).trans (by linarith [hZ.small0, hP.lo_pos])
  lip x y hy y' hy' hsame := by
    have hcm := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hZ.bound1
    have hM1_le : M1 ≤ 1 / 4 := by nlinarith [hZ.small1, hZ.M1_nonneg, hlam]
    rcases lt_or_gt_of_ne (show y ≠ 0 from fun h => by subst h; simp at hsame) with hy_neg | hy_pos
    · have hy'_neg : y' < 0 := by nlinarith
      have hmem1 : (x, y) ∈ (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) :=
        ⟨trivial, by have h1 := hy.1; have h2 := hy.2; rw [abs_of_neg hy_neg] at h1 h2; exact ⟨by linarith, by linarith⟩⟩
      have hmem2 : (x, y') ∈ (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) :=
        ⟨trivial, by have h1 := hy'.1; have h2 := hy'.2; rw [abs_of_neg hy'_neg] at h1 h2; exact ⟨by linarith, by linarith⟩⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := Z) (f' := fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo)))
        (C := M1) (s := (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo))
        (fun p hp => ((hcm.2.1.differentiableOn (by simp)) p hp).hasFDerivWithinAt)
        (fun p hp => norm_fderivWithin_le_of_iterated (by linarith [hP.lo_lt_hi]) (hcm.2.2 1 le_rfl) hp)
        (convex_strip (-P.hi) (-P.lo)) hmem2 hmem1
      have hnorm : ‖(x, y) - (x, y')‖ = |y - y'| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, hnorm] at hmvt
      calc |Z (x, y) - Z (x, y')| ≤ M1 * |y - y'| := hmvt
        _ ≤ (1 / 4) * |y - y'| := mul_le_mul_of_nonneg_right hM1_le (abs_nonneg _)
        _ ≤ |y - y'| / 2 := by linarith [abs_nonneg (y - y')]
    · have hy'_pos : 0 < y' := by nlinarith
      have hmem1 : (x, y) ∈ (univ : Set ℝ) ×ˢ Icc P.lo P.hi :=
        ⟨trivial, by have h1 := hy.1; have h2 := hy.2; rw [abs_of_pos hy_pos] at h1 h2; exact ⟨h1, h2⟩⟩
      have hmem2 : (x, y') ∈ (univ : Set ℝ) ×ˢ Icc P.lo P.hi :=
        ⟨trivial, by have h1 := hy'.1; have h2 := hy'.2; rw [abs_of_pos hy'_pos] at h1 h2; exact ⟨h1, h2⟩⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := Z) (f' := fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc P.lo P.hi))
        (C := M1) (s := (univ : Set ℝ) ×ˢ Icc P.lo P.hi)
        (fun p hp => ((hcm.1.1.differentiableOn (by simp)) p hp).hasFDerivWithinAt)
        (fun p hp => norm_fderivWithin_le_of_iterated hP.lo_lt_hi (hcm.1.2 1 le_rfl) hp)
        (convex_strip P.lo P.hi) hmem2 hmem1
      have hnorm : ‖(x, y) - (x, y')‖ = |y - y'| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, hnorm] at hmvt
      calc |Z (x, y) - Z (x, y')| ≤ M1 * |y - y'| := hmvt
        _ ≤ (1 / 4) * |y - y'| := mul_le_mul_of_nonneg_right hM1_le (abs_nonneg _)
        _ ≤ |y - y'| / 2 := by linarith [abs_nonneg (y - y')]

/-- From `SmallZ P lam M0 M1 Z`, `|Z a - Z a'| ≤ √(((a.1 - a'.1)/lam)² + (a.2 - a'.2)²) / 4` everywhere
on `ℝ × P.E`. -/
lemma SmallZ.abs_sub_le_quarter {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ : SmallZ P lam M0 M1 Z) {a a' : ℝ × ℝ} (ha : a.2 ∈ P.E) (ha' : a'.2 ∈ P.E) :
    |Z a - Z a'| ≤ √(((a.1 - a'.1) / lam) ^ 2 + (a.2 - a'.2) ^ 2) / 4 := by
  set r : ℝ := √(((a.1 - a'.1) / lam) ^ 2 + (a.2 - a'.2) ^ 2)
  have ha_ne : a.2 ≠ 0 := fun h => by have := ha.1; rw [h, abs_zero] at this; linarith [hP.lo_pos]
  have ha'_ne : a'.2 ≠ 0 := fun h => by have := ha'.1; rw [h, abs_zero] at this; linarith [hP.lo_pos]
  by_cases hsame : 0 < a.2 * a'.2
  · have hcm := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hZ.bound1
    have hlip : |Z a - Z a'| ≤ M1 * ‖a - a'‖ := by
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · have hneg' : a'.2 < 0 := by nlinarith
        have hmem1 : a ∈ (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) :=
          ⟨trivial, by have h1 := ha.1; have h2 := ha.2; rw [abs_of_neg hneg] at h1 h2; exact ⟨by linarith, by linarith⟩⟩
        have hmem2 : a' ∈ (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) :=
          ⟨trivial, by have h1 := ha'.1; have h2 := ha'.2; rw [abs_of_neg hneg'] at h1 h2; exact ⟨by linarith, by linarith⟩⟩
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := Z) (f' := fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo)))
          (C := M1) (s := (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo))
          (fun p hp => ((hcm.2.1.differentiableOn (by simp)) p hp).hasFDerivWithinAt)
          (fun p hp => norm_fderivWithin_le_of_iterated (by linarith [hP.lo_lt_hi]) (hcm.2.2 1 le_rfl) hp)
          (convex_strip (-P.hi) (-P.lo)) hmem2 hmem1
      · have hpos' : 0 < a'.2 := by nlinarith
        have hmem1 : a ∈ (univ : Set ℝ) ×ˢ Icc P.lo P.hi :=
          ⟨trivial, by have h1 := ha.1; have h2 := ha.2; rw [abs_of_pos hpos] at h1 h2; exact ⟨h1, h2⟩⟩
        have hmem2 : a' ∈ (univ : Set ℝ) ×ˢ Icc P.lo P.hi :=
          ⟨trivial, by have h1 := ha'.1; have h2 := ha'.2; rw [abs_of_pos hpos'] at h1 h2; exact ⟨h1, h2⟩⟩
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := Z) (f' := fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ Icc P.lo P.hi))
          (C := M1) (s := (univ : Set ℝ) ×ˢ Icc P.lo P.hi)
          (fun p hp => ((hcm.1.1.differentiableOn (by simp)) p hp).hasFDerivWithinAt)
          (fun p hp => norm_fderivWithin_le_of_iterated hP.lo_lt_hi (hcm.1.2 1 le_rfl) hp)
          (convex_strip P.lo P.hi) hmem2 hmem1
    have hnorm_le : ‖a - a'‖ ≤ (lam + 1) * r := by
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have h1 : |a.1 - a'.1| ≤ lam * r := by
        have h := abs_fst_le_sqrt ((a.1 - a'.1) / lam) (a.2 - a'.2)
        rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at h
        linarith
      have h2 : |a.2 - a'.2| ≤ r := abs_snd_le_sqrt ((a.1 - a'.1) / lam) (a.2 - a'.2)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
      exact max_le (by nlinarith) (by nlinarith)
    calc |Z a - Z a'| ≤ M1 * ‖a - a'‖ := hlip
      _ ≤ M1 * ((lam + 1) * r) := mul_le_mul_of_nonneg_left hnorm_le hZ.M1_nonneg
      _ = (M1 * (lam + 1)) * r := by ring
      _ ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hZ.small1 (Real.sqrt_nonneg _)
      _ = r / 4 := by ring
  · have hopp : a.2 * a'.2 < 0 := lt_of_le_of_ne (not_lt.mp hsame) (mul_ne_zero ha_ne ha'_ne)
    have hv_ge : 2 * P.lo ≤ |a.2 - a'.2| := by
      rcases lt_or_gt_of_ne ha_ne with hneg | hpos
      · have hpos' : 0 < a'.2 := by nlinarith
        have ha1 : P.lo ≤ -a.2 := by have := ha.1; rwa [abs_of_neg hneg] at this
        have ha1' : P.lo ≤ a'.2 := by have := ha'.1; rwa [abs_of_pos hpos'] at this
        rw [abs_of_neg (by linarith)]; linarith
      · have hneg' : a'.2 < 0 := by nlinarith
        have ha1 : P.lo ≤ a.2 := by have := ha.1; rwa [abs_of_pos hpos] at this
        have ha1' : P.lo ≤ -a'.2 := by have := ha'.1; rwa [abs_of_neg hneg'] at this
        rw [abs_of_pos (by linarith)]; linarith
    have hdiff : |Z a - Z a'| ≤ 2 * M0 := by
      calc |Z a - Z a'| ≤ |Z a| + |Z a'| := abs_sub _ _
        _ ≤ M0 + M0 := add_le_add (hZ.bound0 a ⟨trivial, ha⟩) (hZ.bound0 a' ⟨trivial, ha'⟩)
        _ = 2 * M0 := by ring
    have hr_ge : 2 * P.lo ≤ r := hv_ge.trans (abs_snd_le_sqrt _ _)
    linarith [hZ.small0]

/-- Elementary 2D integrability of `(u, v) ↦ (u² + v²)^{-1/2}` on `Icc (-R) R ×ˢ Icc (-R) R`
and of `(1 + |u|)⁻³` on `ℝ`, packaged as a single dominating function on `ℝ × P.E`. -/
lemma integrable_strip_dom {P : Profile} (hP : P.IsStrip) {lam : ℝ} (hlam : 0 < lam) (a : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
      else |(a.1 - p.1) / lam| ^ (-(3 : ℝ))) (volume.prod (volume.restrict P.E)) := by
  set μE : Measure ℝ := volume.restrict P.E
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => abs_le.mp hy.2
  have hmeasE : MeasurableSet P.E := measurableSet_profile_E hlo
  have : IsFiniteMeasure μE := ⟨by
    have hlt : volume P.E < ⊤ := (measure_mono hE_sub).trans_lt measure_Icc_lt_top
    simpa [μE] using hlt⟩
  -- Split into near (`|(a.1 - x')/lam| ≤ 1`) and far (`> 1`)
  let fNear : ℝ × ℝ → ℝ := fun p =>
    if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹ else 0
  let fFar : ℝ × ℝ → ℝ := fun p =>
    if |(a.1 - p.1) / lam| ≤ 1 then 0 else |(a.1 - p.1) / lam| ^ (-(3 : ℝ))
  have hsum : (fun p : ℝ × ℝ =>
      if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
      else |(a.1 - p.1) / lam| ^ (-(3 : ℝ))) = fun p => fNear p + fFar p := by
    funext p; dsimp only [fNear, fFar]; split_ifs <;> ring
  rw [hsum]
  -- Near part: `1 / √(u² + v²) ≤ |u|^{-2/3} * |v|^{-1/3}` (via `rpow_mul_rpow_le_sqrt_add_sq`!)
  have hNear : Integrable fNear (volume.prod μE) := by
    let h1 : ℝ → ℝ := fun x' =>
      (Icc (a.1 - lam) (a.1 + lam)).indicator (fun t => |(a.1 - t) / lam| ^ (-(2 / 3 : ℝ))) x'
    let h2 : ℝ → ℝ := fun y' => |a.2 - y'| ^ (-(1 / 3 : ℝ))
    have hh1 : Integrable h1 := by
      have hbase : IntegrableOn (fun t : ℝ => |a.1 - t| ^ (-(2 / 3 : ℝ))) (Icc (a.1 - lam) (a.1 + lam)) :=
        (WaveKernel.integral_abs_sub_rpow_le (by linarith) ⟨by linarith, by linarith⟩).1
      have hbase' : IntegrableOn (fun t : ℝ => |(a.1 - t) / lam| ^ (-(2 / 3 : ℝ))) (Icc (a.1 - lam) (a.1 + lam)) := by
        refine IntegrableOn.congr_fun (hbase.const_mul (lam ^ (2 / 3 : ℝ))) (fun t _ => ?_) measurableSet_Icc
        rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le,
          rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
      exact hbase'.integrable_indicator measurableSet_Icc
    have hh2 : Integrable h2 μE := by
      have hsub : Icc (-P.hi) P.hi ⊆ Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1)) := fun y hy =>
        ⟨by linarith [hy.1, le_abs_self a.2, neg_le_abs a.2],
         by linarith [hy.2, le_abs_self a.2, neg_le_abs a.2]⟩
      have hR : 0 < |a.2| + P.hi + 1 := by linarith [abs_nonneg a.2, hlo, hab]
      have hint_big : IntegrableOn (fun y' : ℝ => |a.2 - y'| ^ (-(1 / 3 : ℝ)))
          (Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1))) := by
        have h1' : IntegrableOn (fun y' : ℝ => |a.2 - y'| ^ (-(2 / 3 : ℝ)))
            (Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1))) :=
          (WaveKernel.integral_abs_sub_rpow_le (by linarith) ⟨by linarith, by linarith⟩).1
        have h1c : IntegrableOn (fun _ : ℝ => (1 : ℝ))
            (Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1))) := integrableOn_const
        refine (h1'.add h1c).mono'
          (((continuous_const.sub continuous_id).abs.measurable.pow_const _).aestronglyMeasurable) ?_
        filter_upwards with y'
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
        dsimp only [Pi.add_apply]
        by_cases hlt : |a.2 - y'| ≤ 1
        · by_cases h0 : |a.2 - y'| = 0
          · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
          · have hpos : 0 < |a.2 - y'| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
            have hle := Real.rpow_le_rpow_of_exponent_ge hpos hlt (by norm_num : -(2 / 3 : ℝ) ≤ -(1 / 3 : ℝ))
            linarith
        · push Not at hlt
          have hle : |a.2 - y'| ^ (-(1 / 3 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hlt.le (by norm_num)
          linarith [rpow_nonneg (abs_nonneg (a.2 - y')) (-(2 / 3 : ℝ))]
      exact hint_big.mono_set (hE_sub.trans hsub)
    have hmeas : AEStronglyMeasurable fNear (volume.prod μE) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => |(a.1 - p.1) / lam|) :=
        (((measurable_const.sub measurable_fst).div_const lam).abs)
      have hm2 : Measurable (fun p : ℝ × ℝ => (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹) :=
        (Real.continuous_sqrt.measurable.comp
          ((((measurable_const.sub measurable_fst).div_const lam).pow_const 2).add
            ((measurable_const.sub measurable_snd).pow_const 2))).inv
      exact (Measurable.ite (measurableSet_Iic.preimage hm1) hm2 measurable_const).aestronglyMeasurable
    refine (hh1.mul_prod hh2).mono' hmeas ?_
    have hne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 ≠ a.1 ∧ p.2 ≠ a.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ a.1 by simp [ae_iff])).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])))
    filter_upwards [hne_prod] with p ⟨hp1, hp2⟩
    dsimp only [fNear, h1, h2]
    split_ifs with hle
    · have hmem : p.1 ∈ Icc (a.1 - lam) (a.1 + lam) := by
        rw [abs_div, abs_of_pos hlam, div_le_one hlam] at hle
        exact ⟨by linarith [(abs_le.mp hle).2], by linarith [(abs_le.mp hle).1]⟩
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hu_pos : 0 < |(a.1 - p.1) / lam| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) hlam.ne')
      have hv_pos : 0 < |a.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp2))
      have hprod_le := rpow_mul_rpow_le_sqrt_add_sq ((a.1 - p.1) / lam) (a.2 - p.2)
      have hprod_pos : 0 < |(a.1 - p.1) / lam| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ) := by positivity
      calc (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
          ≤ (|(a.1 - p.1) / lam| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ))⁻¹ :=
            inv_anti₀ hprod_pos hprod_le
        _ = |(a.1 - p.1) / lam| ^ (-(2 / 3 : ℝ)) * |a.2 - p.2| ^ (-(1 / 3 : ℝ)) := by
            rw [mul_inv, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    · rw [norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _)
        (rpow_nonneg (abs_nonneg _) _)
  -- Far part: `|u|^{-3}` on `|u| > 1` times constant `1` on `P.E`
  have hFar : Integrable fFar (volume.prod μE) := by
    let g1 : ℝ → ℝ := fun x' =>
      if |(a.1 - x') / lam| ≤ 1 then 0 else |(a.1 - x') / lam| ^ (-(3 : ℝ))
    have hg1 : Integrable g1 := by
      have hshift : Integrable (fun u : ℝ => if |u| ≤ 1 then (0 : ℝ) else |u| ^ (-(3 : ℝ))) := by
        have hpos : IntegrableOn (fun u : ℝ => u ^ (-(3 : ℝ))) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        have hneg : IntegrableOn (fun u : ℝ => (-u) ^ (-(3 : ℝ))) (Iio (-1 : ℝ)) := by
          have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (1 : ℝ))
            (f := fun u : ℝ => u ^ (-(3 : ℝ))) |>.mpr hpos
          have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
            ext u; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
          rwa [hpre] at h1
        have htot := (hpos.integrable_indicator measurableSet_Ioi).add
          (hneg.integrable_indicator measurableSet_Iio)
        refine htot.congr (Eventually.of_forall fun u => ?_)
        by_cases h1 : |u| ≤ 1
        · have hu1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [(abs_le.mp h1).2, show (1 : ℝ) < u from h]
          have hu2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [(abs_le.mp h1).1, show u < -1 from h]
          dsimp only [Pi.add_apply]
          rw [Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu2, add_zero]
          simp only [h1, ↓reduceIte]
        · push Not at h1
          dsimp only [Pi.add_apply]
          rw [ite_eq_right_iff.mpr fun hc => absurd hc (not_le.mpr h1)]
          rcases lt_or_gt_of_ne (show u ≠ 0 from fun h => by subst h; norm_num at h1) with hlt | hgt
          · have hu2 : u ∈ Iio (-1 : ℝ) := by rw [abs_of_neg hlt] at h1; show u < -1; linarith
            have hu1 : u ∉ Ioi (1 : ℝ) := fun h => by linarith [show (1 : ℝ) < u from h]
            rw [Set.indicator_of_notMem hu1, Set.indicator_of_mem hu2, zero_add, abs_of_neg hlt]
          · have hu1 : u ∈ Ioi (1 : ℝ) := by rw [abs_of_pos hgt] at h1; exact h1
            have hu2 : u ∉ Iio (-1 : ℝ) := fun h => by linarith [show u < -1 from h]
            rw [Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2, add_zero, abs_of_pos hgt]
      have hscale := hshift.comp_div hlam.ne'
      have htrans := hscale.comp_sub_left a.1
      exact htrans
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μE := integrable_const 1
    simpa [fFar, g1] using hg1.mul_prod hconst
  exact hNear.add hFar

/-- `Tcut ϱ d lam P Z q a - Tcut ϱ d lam P 0 q a → deltaT P lam Z q a` as `d → ∞`. -/
lemma tendsto_Tcut_sub_zero (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ} (hlam : 0 < lam)
    {Z q : ℝ × ℝ → ℝ} (hZ : SmallZ P lam M0 M1 Z) {Mq : ℝ} (_hMq : 0 ≤ Mq)
    (hq_meas : AEStronglyMeasurable q (volume.prod (volume.restrict P.E)))
    (hq_bdd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Tendsto (fun d : ℝ => Tcut ϱ d lam P Z q a - Tcut ϱ d lam P 0 q a) atTop
      (𝓝 (deltaT P lam Z q a)) := by
  set μE : Measure ℝ := volume.restrict P.E
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  have hmeasE : MeasurableSet P.E := measurableSet_profile_E hlo
  have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => abs_le.mp hy.2
  have hϱ_le1 : ∀ t : ℝ, |ϱ.toFun t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (ϱ.range t).1]; exact (ϱ.range t).2
  have hϱ_supp : ∀ t : ℝ, 1 ≤ |t| → ϱ.toFun t = 0 := fun t ht => by
    obtain ⟨rϱ, hrϱ, hzero⟩ := ϱ.support
    exact hzero t (le_trans hrϱ.le ht)
  obtain ⟨Cdk, hCdk_nn, hCdk⟩ := deltaKer_bound
  have hdk_le : ∀ p : ℝ × ℝ, p.2 ∈ P.E → ¬((a.1 - p.1) / lam = 0 ∧ a.2 - p.2 = 0) →
      |deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p)| ≤
        (Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) + Cdk * (1 / 4 + 1 / 16)) *
          (if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
           else |(a.1 - p.1) / lam| ^ (-(3 : ℝ))) := fun p hp hne => by
    set u : ℝ := (a.1 - p.1) / lam
    set v : ℝ := a.2 - p.2
    set Δ : ℝ := Z a - Z p
    set r : ℝ := √(u ^ 2 + v ^ 2)
    have hr : 0 < r := sqrt_sq_add_sq_pos hne
    have hΔ_r : |Δ| ≤ r / 4 := hZ.abs_sub_le_quarter hP hlam ha hp
    have h1 := hCdk u v Δ hne hΔ_r
    have hv_bd : |v| ≤ 2 * P.hi := by
      calc |a.2 - p.2| ≤ |a.2| + |p.2| := abs_sub _ _
        _ ≤ P.hi + P.hi := add_le_add ha.2 hp.2
        _ = 2 * P.hi := by ring
    have hΔ_bd : |Δ| ≤ 2 * M0 := by
      calc |Z a - Z p| ≤ |Z a| + |Z p| := abs_sub _ _
        _ ≤ M0 + M0 := add_le_add (hZ.bound0 a ⟨trivial, ha⟩) (hZ.bound0 p ⟨trivial, hp⟩)
        _ = 2 * M0 := by ring
    split_ifs with hu
    · have hv_r : |v| ≤ r := abs_snd_le_sqrt u v
      have hnum : |v| * |Δ| + Δ ^ 2 ≤ (1 / 4 + 1 / 16) * r ^ 2 := by
        have hsq : Δ ^ 2 ≤ (r / 4) ^ 2 := by rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_r 2
        have hmul : |v| * |Δ| ≤ r * (r / 4) := mul_le_mul hv_r hΔ_r (abs_nonneg _) hr.le
        nlinarith
      calc |deltaKer u v Δ| ≤ Cdk * (|v| * |Δ| + Δ ^ 2) / r ^ 3 := h1
        _ ≤ Cdk * ((1 / 4 + 1 / 16) * r ^ 2) / r ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCdk_nn) (pow_nonneg hr.le 3)
        _ = Cdk * (1 / 4 + 1 / 16) * r⁻¹ := by field_simp [hr.ne']
        _ ≤ (Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) + Cdk * (1 / 4 + 1 / 16)) * r⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hr.le)
            have h0 : 0 ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) :=
              mul_nonneg hCdk_nn (add_nonneg (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _))
            linarith
    · push Not at hu
      have hu_pos : 0 < |u| := by linarith
      have hr_ge : |u| ≤ r := abs_fst_le_sqrt u v
      have hr3 : |u| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hu_pos.le hr_ge 3
      have hnum : |v| * |Δ| + Δ ^ 2 ≤ (2 * P.hi) * (2 * M0) + (2 * M0) ^ 2 := by
        have hsq : Δ ^ 2 ≤ (2 * M0) ^ 2 := by rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_bd 2
        have hmul : |v| * |Δ| ≤ (2 * P.hi) * (2 * M0) :=
          mul_le_mul hv_bd hΔ_bd (abs_nonneg _) (by linarith [hlo, hab])
        linarith
      have hinv3 : (r ^ 3)⁻¹ ≤ |u| ^ (-(3 : ℝ)) := by
        rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos hu_pos 3) hr3
      calc |deltaKer u v Δ| ≤ Cdk * (|v| * |Δ| + Δ ^ 2) / r ^ 3 := h1
        _ ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) / r ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCdk_nn) (pow_nonneg hr.le 3)
        _ = Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) * (r ^ 3)⁻¹ := by ring
        _ ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) * |u| ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv3 (mul_nonneg hCdk_nn (add_nonneg
              (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _)))
        _ ≤ (Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) + Cdk * (1 / 4 + 1 / 16)) * |u| ^ (-(3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hu_pos.le _)
            linarith [hCdk_nn]
  -- Product integrability of `deltaKer * q / lam` and `Gcut ϱ d * q / lam`
  set Ctot : ℝ := Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) + Cdk * (1 / 4 + 1 / 16)
  have hCtot_nn : 0 ≤ Ctot := by
    have h1 : 0 ≤ (2 * P.hi) * (2 * M0) + (2 * M0) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _)
    positivity
  have hZ_meas : AEStronglyMeasurable Z (volume.prod μE) := by
    have hcont : ContinuousOn Z ((univ : Set ℝ) ×ˢ P.E) := hZ.bound1.1.continuousOn
    exact (hcont.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hdk_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p)) (volume.prod μE) := by
    unfold deltaKer
    have hu : AEStronglyMeasurable (fun p : ℝ × ℝ => (a.1 - p.1) / lam) (volume.prod μE) :=
      ((continuous_const.sub continuous_fst).div_const lam).aestronglyMeasurable
    have hv : AEStronglyMeasurable (fun p : ℝ × ℝ => a.2 - p.2) (volume.prod μE) :=
      (continuous_const.sub continuous_snd).aestronglyMeasurable
    have hΔ : AEStronglyMeasurable (fun p : ℝ × ℝ => Z a - Z p) (volume.prod μE) :=
      aestronglyMeasurable_const.sub hZ_meas
    have hrp_m : Measurable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) := measurable_id.pow_const _
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2 + (Z a - Z p)) ^ 2)
        (volume.prod μE) := (hu.pow 2).add ((hv.add hΔ).pow 2)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2)
        (volume.prod μE) := (hu.pow 2).add (hv.pow 2)
    exact aestronglyMeasurable_const.mul
      ((hrp_m.comp_aemeasurable h1.aemeasurable).aestronglyMeasurable.sub
       (hrp_m.comp_aemeasurable h2.aemeasurable).aestronglyMeasurable)
  have hne_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), ¬((a.1 - p.1) / lam = 0 ∧ a.2 - p.2 = 0) :=
    (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ a.1 by simp [ae_iff])).mono fun p hp ⟨h1, _⟩ => by
      rcases div_eq_zero_iff.mp h1 with h2 | h2
      · exact hp (by linarith)
      · exact hlam.ne' h2
  have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hmeasE)
  have hdkq_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam) (volume.prod μE) := by
    have hmul : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p) (volume.prod μE) := hdk_meas.mul hq_meas
    have hmul2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        (deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p) * lam⁻¹) (volume.prod μE) := hmul.mul_const lam⁻¹
    simpa only [div_eq_mul_inv] using hmul2
  have hdelta_prod_int : Integrable (fun p : ℝ × ℝ =>
      deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam) (volume.prod μE) := by
    refine ((integrable_strip_dom hP hlam a).const_mul (Ctot * Mq / lam)).mono' hdkq_meas ?_
    filter_upwards [hmem_ae, hne_ae] with p hp hne
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam]
    have h1 := hdk_le p hp hne
    have h2 := hq_bdd p hp
    have h3 : |deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p)| * |q p| / lam ≤
        (Ctot * (if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
          else |(a.1 - p.1) / lam| ^ (-(3 : ℝ)))) * Mq / lam :=
      div_le_div_of_nonneg_right
        (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCtot_nn (by split_ifs <;> positivity))) hlam.le
    linarith [show (Ctot * (if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
        else |(a.1 - p.1) / lam| ^ (-(3 : ℝ)))) * Mq / lam =
      Ctot * Mq / lam * (if |(a.1 - p.1) / lam| ≤ 1 then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
        else |(a.1 - p.1) / lam| ^ (-(3 : ℝ))) by ring]
  have hdeltaT_eq : deltaT P lam Z q a =
      ∫ p : ℝ × ℝ, deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam ∂(volume.prod μE) :=
    (MeasureTheory.integral_prod _ hdelta_prod_int).symm
  have hdiff_eq : ∀ d : ℝ, 6 * P.hi < d →
      Tcut ϱ d lam P Z q a - Tcut ϱ d lam P 0 q a =
        ∫ p : ℝ × ℝ, ϱ.toFun (((a.1 - p.1) / lam) / d) *
          (deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam) ∂(volume.prod μE) := by
    intro d hd
    have hd_pos : 0 < d := by linarith [hlo, hab]
    have hT_int : ∀ (M0' M1' : ℝ) (Z' : ℝ × ℝ → ℝ), SmallZ P lam M0' M1' Z' →
        Integrable (fun p : ℝ × ℝ =>
          Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z' a - Z' p) * q p / lam) (volume.prod μE) := by
      intro M0' M1' Z' hZ'
      have hZ'_meas : AEStronglyMeasurable Z' (volume.prod μE) :=
        (hZ'.bound1.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have hG_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z' a - Z' p)) (volume.prod μE) := by
        unfold Gcut; dsimp only
        have hu : AEStronglyMeasurable (fun p : ℝ × ℝ => (a.1 - p.1) / lam) (volume.prod μE) :=
          ((continuous_const.sub continuous_fst).div_const lam).aestronglyMeasurable
        have hv : AEStronglyMeasurable (fun p : ℝ × ℝ => a.2 - p.2 + Z' a - Z' p) (volume.prod μE) :=
          (((continuous_const.sub continuous_snd).aestronglyMeasurable).add aestronglyMeasurable_const).sub hZ'_meas
        have hu_d : AEStronglyMeasurable (fun p : ℝ × ℝ => ((a.1 - p.1) / lam) / d) (volume.prod μE) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ((a.1 - p.1) / lam) * d⁻¹) (volume.prod μE) := hu.mul_const d⁻¹
          simpa only [div_eq_mul_inv] using h1
        have hv_d : AEStronglyMeasurable (fun p : ℝ × ℝ => (a.2 - p.2 + Z' a - Z' p) / d) (volume.prod μE) := by
          have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (a.2 - p.2 + Z' a - Z' p) * d⁻¹) (volume.prod μE) := hv.mul_const d⁻¹
          simpa only [div_eq_mul_inv] using h1
        have hnum : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            ϱ.toFun (((a.1 - p.1) / lam) / d) * ϱ.toFun ((a.2 - p.2 + Z' a - Z' p) / d)) (volume.prod μE) :=
          (ϱ.smooth.continuous.comp_aestronglyMeasurable hu_d).mul (ϱ.smooth.continuous.comp_aestronglyMeasurable hv_d)
        have hden : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            2 * π * √(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2 + Z' a - Z' p) ^ 2)) (volume.prod μE) :=
          aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable ((hu.pow 2).add (hv.pow 2)))
        have hdiv : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (ϱ.toFun (((a.1 - p.1) / lam) / d) * ϱ.toFun ((a.2 - p.2 + Z' a - Z' p) / d)) *
            (2 * π * √(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2 + Z' a - Z' p) ^ 2))⁻¹) (volume.prod μE) :=
          hnum.mul hden.aemeasurable.inv.aestronglyMeasurable
        simpa only [div_eq_mul_inv] using hdiv
      have hdom_d : Integrable (fun p : ℝ × ℝ =>
          if |(a.1 - p.1) / lam| ≤ d then (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹ else 0)
          (volume.prod μE) := by
        let h1 : ℝ → ℝ := fun x' =>
          (Icc (a.1 - lam * d) (a.1 + lam * d)).indicator (fun t => |(a.1 - t) / lam| ^ (-(2 / 3 : ℝ))) x'
        let h2 : ℝ → ℝ := fun y' => |a.2 - y'| ^ (-(1 / 3 : ℝ))
        have hh1 : Integrable h1 := by
          have hbase : IntegrableOn (fun t : ℝ => |a.1 - t| ^ (-(2 / 3 : ℝ)))
              (Icc (a.1 - lam * d) (a.1 + lam * d)) :=
            (WaveKernel.integral_abs_sub_rpow_le (by nlinarith) ⟨by nlinarith, by nlinarith⟩).1
          have hbase' : IntegrableOn (fun t : ℝ => |(a.1 - t) / lam| ^ (-(2 / 3 : ℝ)))
              (Icc (a.1 - lam * d) (a.1 + lam * d)) := by
            refine IntegrableOn.congr_fun (hbase.const_mul (lam ^ (2 / 3 : ℝ))) (fun t _ => ?_) measurableSet_Icc
            rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le,
              rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
          exact hbase'.integrable_indicator measurableSet_Icc
        have hh2 : Integrable h2 μE := by
          have hsub : Icc (-P.hi) P.hi ⊆ Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1)) := fun y hy =>
            ⟨by linarith [hy.1, le_abs_self a.2, neg_le_abs a.2],
             by linarith [hy.2, le_abs_self a.2, neg_le_abs a.2]⟩
          have hR : 0 < |a.2| + P.hi + 1 := by linarith [abs_nonneg a.2, hlo, hab]
          have h1' : IntegrableOn (fun y' : ℝ => |a.2 - y'| ^ (-(2 / 3 : ℝ)))
              (Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1))) :=
            (WaveKernel.integral_abs_sub_rpow_le (by linarith) ⟨by linarith, by linarith⟩).1
          have h1c : IntegrableOn (fun _ : ℝ => (1 : ℝ))
              (Icc (a.2 - (|a.2| + P.hi + 1)) (a.2 + (|a.2| + P.hi + 1))) := integrableOn_const
          refine ((h1'.add h1c).mono_set (hE_sub.trans hsub)).mono'
            (((continuous_const.sub continuous_id).abs.measurable.pow_const _).aestronglyMeasurable) ?_
          filter_upwards with y'
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
          dsimp only [Pi.add_apply]
          by_cases hlt : |a.2 - y'| ≤ 1
          · by_cases h0 : |a.2 - y'| = 0
            · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; norm_num
            · have hpos : 0 < |a.2 - y'| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
              have hle := Real.rpow_le_rpow_of_exponent_ge hpos hlt (by norm_num : -(2 / 3 : ℝ) ≤ -(1 / 3 : ℝ))
              linarith
          · push Not at hlt
            have hle : |a.2 - y'| ^ (-(1 / 3 : ℝ)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hlt.le (by norm_num)
            linarith [rpow_nonneg (abs_nonneg (a.2 - y')) (-(2 / 3 : ℝ))]
        have hm1 : Measurable (fun p : ℝ × ℝ => |(a.1 - p.1) / lam|) :=
          ((measurable_const.sub measurable_fst).div_const lam).abs
        have hm2 : Measurable (fun p : ℝ × ℝ => (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹) :=
          (Real.continuous_sqrt.measurable.comp
            ((((measurable_const.sub measurable_fst).div_const lam).pow_const 2).add
              ((measurable_const.sub measurable_snd).pow_const 2))).inv
        refine (hh1.mul_prod hh2).mono' (Measurable.ite (measurableSet_Iic.preimage hm1) hm2 measurable_const).aestronglyMeasurable ?_
        have hne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 ≠ a.1 ∧ p.2 ≠ a.2 :=
          (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ a.1 by simp [ae_iff])).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])))
        filter_upwards [hne_prod] with p ⟨hp1, hp2⟩
        dsimp only [h1, h2]
        split_ifs with hle
        · have hmem : p.1 ∈ Icc (a.1 - lam * d) (a.1 + lam * d) := by
            rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hle
            exact ⟨by linarith [(abs_le.mp hle).2], by linarith [(abs_le.mp hle).1]⟩
          rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have hu_pos : 0 < |(a.1 - p.1) / lam| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) hlam.ne')
          have hv_pos : 0 < |a.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp2))
          have hprod_le := rpow_mul_rpow_le_sqrt_add_sq ((a.1 - p.1) / lam) (a.2 - p.2)
          have hprod_pos : 0 < |(a.1 - p.1) / lam| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ) := by positivity
          calc (√(((a.1 - p.1) / lam) ^ 2 + (a.2 - p.2) ^ 2))⁻¹
              ≤ (|(a.1 - p.1) / lam| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ))⁻¹ :=
                inv_anti₀ hprod_pos hprod_le
            _ = |(a.1 - p.1) / lam| ^ (-(2 / 3 : ℝ)) * |a.2 - p.2| ^ (-(1 / 3 : ℝ)) := by
                rw [mul_inv, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
        · rw [norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _)
            (rpow_nonneg (abs_nonneg _) _)
      have hGq_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z' a - Z' p) * q p / lam) (volume.prod μE) := by
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z' a - Z' p) * q p) (volume.prod μE) := hG_meas.mul hq_meas
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z' a - Z' p) * q p) * lam⁻¹) (volume.prod μE) := hm1.mul_const lam⁻¹
        simpa only [div_eq_mul_inv] using hm2
      refine (hdom_d.const_mul (2 * Mq / (2 * π * lam))).mono' hGq_meas ?_
      filter_upwards [hmem_ae, hne_ae] with p hp hne
      set u : ℝ := (a.1 - p.1) / lam
      set v : ℝ := a.2 - p.2
      set Δ : ℝ := Z' a - Z' p
      set r : ℝ := √(u ^ 2 + v ^ 2)
      have hr : 0 < r := sqrt_sq_add_sq_pos hne
      have hΔ : |Δ| ≤ r / 4 := hZ'.abs_sub_le_quarter hP hlam ha hp
      have hr'_ge : r / 2 ≤ √(u ^ 2 + (v + Δ) ^ 2) := by
        have h1 : r ^ 2 / 4 ≤ u ^ 2 + (v + Δ) ^ 2 := by
          have hr2 : u ^ 2 + v ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
          have hv_r : |v| ≤ r := abs_snd_le_sqrt u v
          have hmul : |v * Δ| ≤ r ^ 2 / 4 := by
            rw [abs_mul]; calc |v| * |Δ| ≤ r * (r / 4) := mul_le_mul hv_r hΔ (abs_nonneg _) hr.le
              _ = r ^ 2 / 4 := by ring
          nlinarith [(abs_le.mp hmul).1, sq_nonneg Δ]
        calc r / 2 = √(r ^ 2 / 4) := by rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]; norm_num
          _ ≤ √(u ^ 2 + (v + Δ) ^ 2) := Real.sqrt_le_sqrt h1
      have hr'_pos : 0 < √(u ^ 2 + (v + Δ) ^ 2) := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam]
      by_cases hud : |u| ≤ d
      · simp only [hud, ↓reduceIte]
        have hG_le : |Gcut ϱ d (u, v + Δ)| ≤ 2 / (2 * π * r) := by
          unfold Gcut
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * √(u ^ 2 + (v + Δ) ^ 2))]
          have hnum : |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| ≤ 1 := by
            calc |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| ≤ 1 * 1 :=
                  mul_le_mul (hϱ_le1 _) (hϱ_le1 _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hden : 2 * π * (r / 2) ≤ 2 * π * √(u ^ 2 + (v + Δ) ^ 2) := by nlinarith [pi_pos, hr'_ge]
          calc |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| / (2 * π * √(u ^ 2 + (v + Δ) ^ 2))
              ≤ 1 / (2 * π * (r / 2)) :=
                div_le_div₀ zero_le_one hnum (by positivity) hden
            _ = 2 / (2 * π * r) := by field_simp [hr.ne', pi_pos.ne']
        have hrew_v : a.2 - p.2 + Z' a - Z' p = v + Δ := by dsimp only [v, Δ]; ring
        rw [hrew_v]
        calc |Gcut ϱ d (u, v + Δ)| * |q p| / lam
            ≤ (2 / (2 * π * r)) * Mq / lam :=
              div_le_div_of_nonneg_right (mul_le_mul hG_le (hq_bdd p hp) (abs_nonneg _) (by positivity)) hlam.le
          _ = 2 * Mq / (2 * π * lam) * r⁻¹ := by field_simp [hr.ne', pi_pos.ne', hlam.ne']
      · simp only [hud, ↓reduceIte, mul_zero]
        push Not at hud
        have hsupp : ϱ.toFun (u / d) = 0 := hϱ_supp _ (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hud.le)
        simp [Gcut, hsupp]
    have hZ0 : SmallZ P lam 0 0 (fun _ => 0) :=
      ⟨le_rfl, le_rfl, fun _ _ => by simp, CmLe_zero 1 le_rfl, by linarith [hlo], by norm_num⟩
    have hint1 := hT_int M0 M1 Z hZ
    have hint0 : Integrable (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2) * q p / lam) (volume.prod μE) := by
      simpa using hT_int 0 0 (fun _ => 0) hZ0
    have hT1 : Tcut ϱ d lam P Z q a =
        ∫ p : ℝ × ℝ, Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2 + Z a - Z p) * q p / lam ∂(volume.prod μE) :=
      (MeasureTheory.integral_prod _ hint1).symm
    have hT0 : Tcut ϱ d lam P 0 q a =
        ∫ p : ℝ × ℝ, Gcut ϱ d ((a.1 - p.1) / lam, a.2 - p.2) * q p / lam ∂(volume.prod μE) := by
      have h0' := (MeasureTheory.integral_prod _ hint0).symm
      simpa [Tcut] using h0'
    rw [hT1, hT0, ← integral_sub hint1 hint0]
    refine integral_congr_ae ?_
    filter_upwards [hmem_ae, hne_ae] with p hp hne
    set u : ℝ := (a.1 - p.1) / lam
    set v : ℝ := a.2 - p.2
    set Δ : ℝ := Z a - Z p
    have hv1 : |v / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have : |v| ≤ 2 * P.hi := (abs_sub a.2 p.2).trans (by linarith [ha.2, hp.2])
      linarith
    have hv2 : |(v + Δ) / d| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hv : |v| ≤ 2 * P.hi := (abs_sub a.2 p.2).trans (by linarith [ha.2, hp.2])
      have hΔ : |Δ| ≤ P.hi := by
        calc |Z a - Z p| ≤ |Z a| + |Z p| := abs_sub _ _
          _ ≤ M0 + M0 := add_le_add (hZ.bound0 a ⟨trivial, ha⟩) (hZ.bound0 p ⟨trivial, hp⟩)
          _ ≤ P.hi := by linarith [hZ.small0, hab]
      have hadd := (abs_add_le v Δ).trans (add_le_add hv hΔ)
      linarith
    have hG1 : Gcut ϱ d (u, v + Δ) = ϱ.toFun (u / d) * ((2 * π)⁻¹ * (u ^ 2 + (v + Δ) ^ 2) ^ (-(1 / 2 : ℝ))) := by
      unfold Gcut
      rw [ϱ.one _ hv2, mul_one, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      field_simp
    have hG0 : Gcut ϱ d (u, v) = ϱ.toFun (u / d) * ((2 * π)⁻¹ * (u ^ 2 + v ^ 2) ^ (-(1 / 2 : ℝ))) := by
      unfold Gcut
      rw [ϱ.one _ hv1, mul_one, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      field_simp
    have hrew : a.2 - p.2 + Z a - Z p = v + Δ := by dsimp only [v, Δ]; ring
    rw [hrew, hG1, hG0]
    unfold deltaKer; ring
  rw [hdeltaT_eq]
  have htend : Tendsto (fun d : ℝ => ∫ p : ℝ × ℝ, ϱ.toFun (((a.1 - p.1) / lam) / d) *
      (deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam) ∂(volume.prod μE))
      atTop (𝓝 (∫ p : ℝ × ℝ, deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam ∂(volume.prod μE))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun p => |deltaKer ((a.1 - p.1) / lam) (a.2 - p.2) (Z a - Z p) * q p / lam|)
      ?_ ?_ hdelta_prod_int.norm ?_
    · refine Eventually.of_forall fun d => ?_
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ϱ.toFun (((a.1 - p.1) / lam) / d)) (volume.prod μE) :=
        (ϱ.smooth.continuous.comp (((continuous_const.sub continuous_fst).div_const lam).div_const d)).aestronglyMeasurable
      exact hm.mul hdkq_meas
    · refine Eventually.of_forall fun d => Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hϱ_le1 _)
    · refine Eventually.of_forall fun p => ?_
      have h1 : Tendsto (fun d : ℝ => ϱ.toFun (((a.1 - p.1) / lam) / d)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun d : ℝ => ((a.1 - p.1) / lam) / d) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1' := ϱ.smooth.continuous.continuousAt.tendsto.comp h0
        simpa only [Function.comp_def, ϱ.one 0 (by norm_num)] using h1'
      simpa [one_mul] using h1.mul_const _
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (6 * P.hi)] with d hd
  exact (hdiff_eq d hd).symm

private lemma aesm_div_const {f : ℝ × ℝ → ℝ} {μ : Measure (ℝ × ℝ)} (c : ℝ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun p => f p / c) μ := by
  have h1 : AEStronglyMeasurable (fun p => f p * c⁻¹) μ := hf.mul_const c⁻¹
  simpa only [div_eq_mul_inv] using h1

/-- Uniform bound on `|Tcut ϱ d lam P Z q a - Tcut ϱ d lam P 0 q a|` for `d > 6 * P.hi`
independent of `d` AND independent of `a.1`! -/
lemma abs_Tcut_sub_zero_le_uniform (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {lam M0 M1 : ℝ}
    (hlam : 0 < lam) {Z q : ℝ × ℝ → ℝ} (hZ : SmallZ P lam M0 M1 Z) {Mq : ℝ} (hMq : 0 ≤ Mq)
    (hq_meas : AEStronglyMeasurable q (volume.prod (volume.restrict P.E)))
    (hq_bdd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    {y : ℝ} (hy : y ∈ P.E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d : ℝ, 6 * P.hi < d → ∀ x : ℝ,
      |Tcut ϱ d lam P Z q (x, y) - Tcut ϱ d lam P 0 q (x, y)| ≤ B := by
  set μE : Measure ℝ := volume.restrict P.E
  have hlo : 0 < P.lo := hP.lo_pos
  have hab : P.lo ≤ P.hi := hP.lo_lt_hi.le
  have hmeasE : MeasurableSet P.E := measurableSet_profile_E hlo
  have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := fun t ht => abs_le.mp ht.2
  have hϱ_le1 : ∀ t : ℝ, |ϱ.toFun t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (ϱ.range t).1]; exact (ϱ.range t).2
  have hϱ_supp : ∀ t : ℝ, 1 ≤ |t| → ϱ.toFun t = 0 := fun t ht => by
    obtain ⟨rϱ, hrϱ, hzero⟩ := ϱ.support; exact hzero t (le_trans hrϱ.le ht)
  obtain ⟨Cdk, hCdk_nn, hCdk⟩ := deltaKer_bound
  set Ctot : ℝ := Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) + Cdk * (1 / 4 + 1 / 16)
  have hCtot_nn : 0 ≤ Ctot := by
    have h1 : 0 ≤ (2 * P.hi) * (2 * M0) + (2 * M0) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _)
    positivity
  set dom0 : ℝ × ℝ → ℝ := fun p =>
    if |(0 - p.1) / lam| ≤ 1 then (√(((0 - p.1) / lam) ^ 2 + (y - p.2) ^ 2))⁻¹
    else |(0 - p.1) / lam| ^ (-(3 : ℝ))
  have hdom0_int : Integrable dom0 (volume.prod μE) := integrable_strip_dom hP hlam (0, y)
  have hdom0_nn : ∀ p, 0 ≤ dom0 p := fun p => by dsimp only [dom0]; split_ifs <;> positivity
  refine ⟨(Ctot * Mq / lam) * ∫ p, dom0 p ∂(volume.prod μE),
    mul_nonneg (by positivity) (integral_nonneg hdom0_nn), fun d hd x => ?_⟩
  have hd_pos : 0 < d := by linarith [hlo, hab]
  have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.2 ∈ P.E :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hmeasE)
  have hne_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), ¬((x - p.1) / lam = 0 ∧ y - p.2 = 0) :=
    (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ x by simp [ae_iff])).mono fun p hp ⟨h1, _⟩ => by
      rcases div_eq_zero_iff.mp h1 with h2 | h2
      · exact hp (by linarith)
      · exact hlam.ne' h2
  -- Use `Tcut Z - Tcut 0` integrability & translation invariance of `dom`
  have hdom_x_eq : (∫ p : ℝ × ℝ,
      (if |(x - p.1) / lam| ≤ 1 then (√(((x - p.1) / lam) ^ 2 + (y - p.2) ^ 2))⁻¹
       else |(x - p.1) / lam| ^ (-(3 : ℝ))) ∂(volume.prod μE)) =
      ∫ p : ℝ × ℝ, dom0 p ∂(volume.prod μE) := by
    rw [MeasureTheory.integral_prod _ (integrable_strip_dom hP hlam (x, y)),
      MeasureTheory.integral_prod _ hdom0_int]
    have hshift := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun x' : ℝ => ∫ y' in P.E,
        if |(0 - x') / lam| ≤ 1 then (√(((0 - x') / lam) ^ 2 + (y - y') ^ 2))⁻¹
        else |(0 - x') / lam| ^ (-(3 : ℝ))) (-x)
    rw [← hshift]
    congr 1; funext x'
    congr 1; funext y'
    have h1 : x - x' = 0 - (-x + x') := by ring
    rw [h1]
  have hZ_meas : AEStronglyMeasurable Z (volume.prod μE) :=
    (hZ.bound1.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  -- Reuse `Tcut Z - Tcut 0 = ∫ ϱ(u/d) * deltaKer * q / lam` via `hT_int`
  have hT_int : ∀ (M0' M1' : ℝ) (Z' : ℝ × ℝ → ℝ), SmallZ P lam M0' M1' Z' →
      Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z' (x, y) - Z' p) * q p / lam) (volume.prod μE) := by
    intro M0' M1' Z' hZ'
    have hZ'_meas : AEStronglyMeasurable Z' (volume.prod μE) :=
      (hZ'.bound1.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    have hG_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z' (x, y) - Z' p)) (volume.prod μE) := by
      unfold Gcut; dsimp only
      have hu : AEStronglyMeasurable (fun p : ℝ × ℝ => (x - p.1) / lam) (volume.prod μE) :=
        ((continuous_const.sub continuous_fst).div_const lam).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun p : ℝ × ℝ => y - p.2 + Z' (x, y) - Z' p) (volume.prod μE) :=
        (((continuous_const.sub continuous_snd).aestronglyMeasurable).add aestronglyMeasurable_const).sub hZ'_meas
      have hu_d : AEStronglyMeasurable (fun p : ℝ × ℝ => ((x - p.1) / lam) / d) (volume.prod μE) :=
        aesm_div_const d hu
      have hv_d : AEStronglyMeasurable (fun p : ℝ × ℝ => (y - p.2 + Z' (x, y) - Z' p) / d) (volume.prod μE) :=
        aesm_div_const d hv
      have hnum : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          ϱ.toFun (((x - p.1) / lam) / d) * ϱ.toFun ((y - p.2 + Z' (x, y) - Z' p) / d)) (volume.prod μE) :=
        (ϱ.smooth.continuous.comp_aestronglyMeasurable hu_d).mul (ϱ.smooth.continuous.comp_aestronglyMeasurable hv_d)
      have hden : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          2 * π * √(((x - p.1) / lam) ^ 2 + (y - p.2 + Z' (x, y) - Z' p) ^ 2)) (volume.prod μE) :=
        aestronglyMeasurable_const.mul (Real.continuous_sqrt.comp_aestronglyMeasurable ((hu.pow 2).add (hv.pow 2)))
      have hdiv : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          (ϱ.toFun (((x - p.1) / lam) / d) * ϱ.toFun ((y - p.2 + Z' (x, y) - Z' p) / d)) *
          (2 * π * √(((x - p.1) / lam) ^ 2 + (y - p.2 + Z' (x, y) - Z' p) ^ 2))⁻¹) (volume.prod μE) :=
        hnum.mul hden.aemeasurable.inv.aestronglyMeasurable
      simpa only [div_eq_mul_inv] using hdiv
    have hGq_meas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z' (x, y) - Z' p) * q p / lam) (volume.prod μE) :=
      aesm_div_const lam (hG_meas.mul hq_meas)
    -- Dominate by `(2 * Mq / (2 * π * lam)) * (if |u| ≤ 1 then r⁻¹ else |u|⁻³) * d^3`!
    -- Even simpler: if `1 < |u| ≤ d`, `r⁻¹ ≤ |u|⁻¹ ≤ d^2 * |u|⁻³`!
    refine ((integrable_strip_dom hP hlam (x, y)).const_mul (2 * Mq * (1 + d ^ 2) / (2 * π * lam))).mono' hGq_meas ?_
    filter_upwards [hmem_ae, hne_ae] with p hp hne
    set u : ℝ := (x - p.1) / lam
    set v : ℝ := y - p.2
    set Δ : ℝ := Z' (x, y) - Z' p
    set r : ℝ := √(u ^ 2 + v ^ 2)
    have hr : 0 < r := sqrt_sq_add_sq_pos hne
    have hΔ : |Δ| ≤ r / 4 := hZ'.abs_sub_le_quarter hP hlam hy hp
    have hr'_ge : r / 2 ≤ √(u ^ 2 + (v + Δ) ^ 2) := by
      have h1 : r ^ 2 / 4 ≤ u ^ 2 + (v + Δ) ^ 2 := by
        have hr2 : u ^ 2 + v ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
        have hv_r : |v| ≤ r := abs_snd_le_sqrt u v
        have hmul : |v * Δ| ≤ r ^ 2 / 4 := by
          rw [abs_mul]; calc |v| * |Δ| ≤ r * (r / 4) := mul_le_mul hv_r hΔ (abs_nonneg _) hr.le
            _ = r ^ 2 / 4 := by ring
        nlinarith [(abs_le.mp hmul).1, sq_nonneg Δ]
      calc r / 2 = √(r ^ 2 / 4) := by rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]; norm_num
        _ ≤ √(u ^ 2 + (v + Δ) ^ 2) := Real.sqrt_le_sqrt h1
    have hr'_pos : 0 < √(u ^ 2 + (v + Δ) ^ 2) := by linarith
    have hrew_v : y - p.2 + Z' (x, y) - Z' p = v + Δ := by dsimp only [v, Δ]; ring
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam, hrew_v]
    have hG_le : |Gcut ϱ d (u, v + Δ)| ≤ 2 / (2 * π * r) := by
      unfold Gcut
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * √(u ^ 2 + (v + Δ) ^ 2))]
      have hnum : |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| ≤ 1 := by
        calc |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| ≤ 1 * 1 :=
              mul_le_mul (hϱ_le1 _) (hϱ_le1 _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hden : 2 * π * (r / 2) ≤ 2 * π * √(u ^ 2 + (v + Δ) ^ 2) := by nlinarith [pi_pos, hr'_ge]
      calc |ϱ.toFun (u / d)| * |ϱ.toFun ((v + Δ) / d)| / (2 * π * √(u ^ 2 + (v + Δ) ^ 2))
          ≤ 1 / (2 * π * (r / 2)) := div_le_div₀ zero_le_one hnum (by positivity) hden
        _ = 2 / (2 * π * r) := by field_simp [hr.ne', pi_pos.ne']
    by_cases hu1 : |u| ≤ 1
    · simp only [hu1, ↓reduceIte]
      calc |Gcut ϱ d (u, v + Δ)| * |q p| / lam
          ≤ (2 / (2 * π * r)) * Mq / lam :=
            div_le_div_of_nonneg_right (mul_le_mul hG_le (hq_bdd p hp) (abs_nonneg _) (by positivity)) hlam.le
        _ = 2 * Mq * 1 / (2 * π * lam) * r⁻¹ := by field_simp [hr.ne', pi_pos.ne', hlam.ne']
        _ ≤ 2 * Mq * (1 + d ^ 2) / (2 * π * lam) * r⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hr.le)
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [hMq, sq_nonneg d]
    · simp only [hu1, ↓reduceIte]
      push Not at hu1
      by_cases hud : |u| ≤ d
      · have hu_pos : 0 < |u| := by linarith
        have hr_ge : |u| ≤ r := abs_fst_le_sqrt u v
        have hr_inv : r⁻¹ ≤ d ^ 2 * |u| ^ (-(3 : ℝ)) := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
          have h1 : r⁻¹ ≤ |u|⁻¹ := inv_anti₀ hu_pos hr_ge
          have h2 : |u|⁻¹ ≤ d ^ 2 * (|u| ^ 3)⁻¹ := by
            have hsq : |u| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hu_pos.le hud 2
            have h3 : |u|⁻¹ = |u| ^ 2 * (|u| ^ 3)⁻¹ := by field_simp [hu_pos.ne']
            rw [h3]; exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (pow_nonneg hu_pos.le 3))
          exact h1.trans h2
        calc |Gcut ϱ d (u, v + Δ)| * |q p| / lam
            ≤ (2 / (2 * π * r)) * Mq / lam :=
              div_le_div_of_nonneg_right (mul_le_mul hG_le (hq_bdd p hp) (abs_nonneg _) (by positivity)) hlam.le
          _ = (2 * Mq / (2 * π * lam)) * r⁻¹ := by field_simp [hr.ne', pi_pos.ne', hlam.ne']
          _ ≤ (2 * Mq / (2 * π * lam)) * (d ^ 2 * |u| ^ (-(3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_inv (by positivity)
          _ ≤ 2 * Mq * (1 + d ^ 2) / (2 * π * lam) * |u| ^ (-(3 : ℝ)) := by
              have hrew : 2 * Mq / (2 * π * lam) * (d ^ 2 * |u| ^ (-(3 : ℝ))) =
                  2 * Mq * d ^ 2 / (2 * π * lam) * |u| ^ (-(3 : ℝ)) := by ring
              rw [hrew]
              refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hu_pos.le _)
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [hMq]
      · push Not at hud
        have hsupp : ϱ.toFun (u / d) = 0 := hϱ_supp _ (by rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]; exact hud.le)
        simp only [Gcut, hsupp, zero_mul, zero_div, abs_zero, zero_mul, zero_div]
        positivity
  have hZ0 : SmallZ P lam 0 0 (fun _ => 0) :=
    ⟨le_rfl, le_rfl, fun _ _ => by simp, CmLe_zero 1 le_rfl, by linarith [hlo], by norm_num⟩
  have hint1 := hT_int M0 M1 Z hZ
  have hint0 : Integrable (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam) (volume.prod μE) := by
    simpa using hT_int 0 0 (fun _ => 0) hZ0
  have hT1 : Tcut ϱ d lam P Z q (x, y) =
      ∫ p : ℝ × ℝ, Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z (x, y) - Z p) * q p / lam ∂(volume.prod μE) :=
    (MeasureTheory.integral_prod _ hint1).symm
  have hT0 : Tcut ϱ d lam P 0 q (x, y) =
      ∫ p : ℝ × ℝ, Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam ∂(volume.prod μE) := by
    simpa [Tcut] using (MeasureTheory.integral_prod _ hint0).symm
  rw [hT1, hT0, ← integral_sub hint1 hint0]
  calc |∫ p : ℝ × ℝ, (Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z (x, y) - Z p) * q p / lam -
          Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam) ∂(volume.prod μE)|
      ≤ ∫ p : ℝ × ℝ, |Gcut ϱ d ((x - p.1) / lam, y - p.2 + Z (x, y) - Z p) * q p / lam -
          Gcut ϱ d ((x - p.1) / lam, y - p.2) * q p / lam| ∂(volume.prod μE) := abs_integral_le_integral_abs
    _ ≤ ∫ p : ℝ × ℝ, (Ctot * Mq / lam) *
          (if |(x - p.1) / lam| ≤ 1 then (√(((x - p.1) / lam) ^ 2 + (y - p.2) ^ 2))⁻¹
           else |(x - p.1) / lam| ^ (-(3 : ℝ))) ∂(volume.prod μE) := by
        refine integral_mono_ae (hint1.sub hint0).abs ((integrable_strip_dom hP hlam (x, y)).const_mul _) ?_
        filter_upwards [hmem_ae, hne_ae] with p hp hne
        set u : ℝ := (x - p.1) / lam
        set v : ℝ := y - p.2
        set Δ : ℝ := Z (x, y) - Z p
        set r : ℝ := √(u ^ 2 + v ^ 2)
        have hr : 0 < r := sqrt_sq_add_sq_pos hne
        have hv1 : |v / d| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
          have : |v| ≤ 2 * P.hi := (abs_sub y p.2).trans (by linarith [hy.2, hp.2])
          linarith
        have hv2 : |(v + Δ) / d| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
          have hv : |v| ≤ 2 * P.hi := (abs_sub y p.2).trans (by linarith [hy.2, hp.2])
          have hΔ : |Δ| ≤ P.hi := ((abs_sub _ _).trans
            (add_le_add (hZ.bound0 (x, y) ⟨trivial, hy⟩) (hZ.bound0 p ⟨trivial, hp⟩))).trans
            (by linarith [hZ.small0, hab])
          linarith [(abs_add_le v Δ).trans (add_le_add hv hΔ)]
        have hrew : Gcut ϱ d (u, y - p.2 + Z (x, y) - Z p) * q p / lam - Gcut ϱ d (u, v) * q p / lam =
            ϱ.toFun (u / d) * deltaKer u v Δ * q p / lam := by
          have hv_eq : y - p.2 + Z (x, y) - Z p = v + Δ := by dsimp only [v, Δ]; ring
          rw [hv_eq]
          have hG1 : Gcut ϱ d (u, v + Δ) = ϱ.toFun (u / d) * ((2 * π)⁻¹ * (u ^ 2 + (v + Δ) ^ 2) ^ (-(1 / 2 : ℝ))) := by
            unfold Gcut; rw [ϱ.one _ hv2, mul_one, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; field_simp
          have hG0 : Gcut ϱ d (u, v) = ϱ.toFun (u / d) * ((2 * π)⁻¹ * (u ^ 2 + v ^ 2) ^ (-(1 / 2 : ℝ))) := by
            unfold Gcut; rw [ϱ.one _ hv1, mul_one, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; field_simp
          rw [hG1, hG0]; unfold deltaKer; ring
        rw [hrew, abs_div, abs_mul, abs_mul, abs_of_pos hlam]
        have hΔ_r : |Δ| ≤ r / 4 := hZ.abs_sub_le_quarter hP hlam hy hp
        have h1 := hCdk u v Δ hne hΔ_r
        have hdk_b : |deltaKer u v Δ| ≤ Ctot * (if |u| ≤ 1 then r⁻¹ else |u| ^ (-(3 : ℝ))) := by
          split_ifs with hu
          · have hv_r : |v| ≤ r := abs_snd_le_sqrt u v
            have hnum : |v| * |Δ| + Δ ^ 2 ≤ (1 / 4 + 1 / 16) * r ^ 2 := by
              have hsq : Δ ^ 2 ≤ (r / 4) ^ 2 := by rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_r 2
              have hmul : |v| * |Δ| ≤ r * (r / 4) := mul_le_mul hv_r hΔ_r (abs_nonneg _) hr.le
              nlinarith
            calc |deltaKer u v Δ| ≤ Cdk * (|v| * |Δ| + Δ ^ 2) / r ^ 3 := h1
              _ ≤ Cdk * ((1 / 4 + 1 / 16) * r ^ 2) / r ^ 3 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCdk_nn) (pow_nonneg hr.le 3)
              _ = Cdk * (1 / 4 + 1 / 16) * r⁻¹ := by field_simp [hr.ne']
              _ ≤ Ctot * r⁻¹ := mul_le_mul_of_nonneg_right (by
                  dsimp only [Ctot]
                  have : 0 ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) :=
                    mul_nonneg hCdk_nn (add_nonneg (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _))
                  linarith) (inv_nonneg.mpr hr.le)
          · push Not at hu
            have hu_pos : 0 < |u| := by linarith
            have hr3 : |u| ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hu_pos.le (abs_fst_le_sqrt u v) 3
            have hv_bd : |v| ≤ 2 * P.hi := (abs_sub y p.2).trans (by linarith [hy.2, hp.2])
            have hΔ_bd : |Δ| ≤ 2 * M0 :=
              ((abs_sub _ _).trans (add_le_add (hZ.bound0 (x, y) ⟨trivial, hy⟩) (hZ.bound0 p ⟨trivial, hp⟩))).trans
                (by linarith)
            have hnum : |v| * |Δ| + Δ ^ 2 ≤ (2 * P.hi) * (2 * M0) + (2 * M0) ^ 2 := by
              have hsq : Δ ^ 2 ≤ (2 * M0) ^ 2 := by rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ_bd 2
              have hmul : |v| * |Δ| ≤ (2 * P.hi) * (2 * M0) :=
                mul_le_mul hv_bd hΔ_bd (abs_nonneg _) (by linarith [hlo, hab])
              linarith
            have hinv3 : (r ^ 3)⁻¹ ≤ |u| ^ (-(3 : ℝ)) := by
              rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
              exact inv_anti₀ (pow_pos hu_pos 3) hr3
            calc |deltaKer u v Δ| ≤ Cdk * (|v| * |Δ| + Δ ^ 2) / r ^ 3 := h1
              _ ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) / r ^ 3 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCdk_nn) (pow_nonneg hr.le 3)
              _ = Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) * (r ^ 3)⁻¹ := by ring
              _ ≤ Cdk * ((2 * P.hi) * (2 * M0) + (2 * M0) ^ 2) * |u| ^ (-(3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hinv3 (mul_nonneg hCdk_nn (add_nonneg
                    (mul_nonneg (by linarith [hlo, hab]) (by linarith [hZ.M0_nonneg])) (sq_nonneg _)))
              _ ≤ Ctot * |u| ^ (-(3 : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp only [Ctot]; linarith [hCdk_nn]) (rpow_nonneg hu_pos.le _)
        have h3 : |ϱ.toFun (u / d)| * |deltaKer u v Δ| * |q p| / lam ≤
            (1 * (Ctot * (if |u| ≤ 1 then r⁻¹ else |u| ^ (-(3 : ℝ))))) * Mq / lam :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (hϱ_le1 _) hdk_b (abs_nonneg _) zero_le_one)
            (hq_bdd p hp) (abs_nonneg _) (by split_ifs <;> positivity)) hlam.le
        linarith [show (1 * (Ctot * (if |u| ≤ 1 then r⁻¹ else |u| ^ (-(3 : ℝ))))) * Mq / lam =
          Ctot * Mq / lam * (if |u| ≤ 1 then r⁻¹ else |u| ^ (-(3 : ℝ))) by ring]
    _ = (Ctot * Mq / lam) * ∫ p, dom0 p ∂(volume.prod μE) := by
        rw [MeasureTheory.integral_const_mul, hdom_x_eq]

/-- `Tcut ϱ d lam P 0` on a single trigonometric mode `k ≥ 1` converges as `d → ∞` to the
`gker (k * lam)` convolution (same integral identity as `WaveCosine.dxT_flat_trig`). -/
lemma tendsto_Tcut_zero_modeFun_deriv (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} (hlam : 0 < lamf) {k : ℕ} (hk : 1 ≤ k)
    {A B : ℝ → ℝ} (hA_odd : ∀ y, A (-y) = -A y) (hB_even : ∀ y, B (-y) = B y)
    (hA_L2 : MemLp A 2 (volume.restrict S.P.E)) (hB_L2 : MemLp B 2 (volume.restrict S.P.E))
    {a : ℝ × ℝ} (ha : a.2 ∈ S.P.E) :
    Tendsto (fun d : ℝ => lamf * Tcut ϱ d lamf S.P 0
        (fun q => S.P.p q.2 * deriv (fun x => modeFun k A B (x, q.2)) q.1) a)
      atTop
      (𝓝 (flatL ϱ S.P lamf 0 (modeFun k A B) a +
          lamf * S.U a.2 * deriv (fun x => modeFun k A B (x, a.2)) a.1)) ∧
    ∃ Bnd d₀ : ℝ, 0 ≤ Bnd ∧ 0 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d → ∀ x : ℝ,
      |lamf * Tcut ϱ d lamf S.P 0
        (fun q => S.P.p q.2 * deriv (fun t => modeFun k A B (t, q.2)) q.1) (x, a.2)| ≤ Bnd := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hab : S.P.lo ≤ S.P.hi := hP.lo_lt_hi.le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set κ : ℝ := (k : ℝ) * lamf
  have hκ : 0 < κ := mul_pos hk_pos hlam
  -- Derivative of `modeFun k A B` in `x`
  have hderiv_mode : ∀ q : ℝ × ℝ, deriv (fun x => modeFun k A B (x, q.2)) q.1 =
      (k : ℝ) * sin ((k : ℝ) * q.1) * A q.2 + (k : ℝ) * cos ((k : ℝ) * q.1) * B q.2 := fun q => by
    have hcos : HasDerivAt (fun x : ℝ => cos ((k : ℝ) * x)) (-sin ((k : ℝ) * q.1) * (k : ℝ)) q.1 := by
      have h1 := (Real.hasDerivAt_cos ((k : ℝ) * q.1)).scomp q.1 ((hasDerivAt_id q.1).const_mul (k : ℝ))
      refine h1.congr_deriv ?_; ring
    have hsin : HasDerivAt (fun x : ℝ => sin ((k : ℝ) * x)) (cos ((k : ℝ) * q.1) * (k : ℝ)) q.1 := by
      have h1 := (Real.hasDerivAt_sin ((k : ℝ) * q.1)).scomp q.1 ((hasDerivAt_id q.1).const_mul (k : ℝ))
      refine h1.congr_deriv ?_; ring
    have htot : HasDerivAt (fun x : ℝ => -(cos ((k : ℝ) * x) * A q.2) + sin ((k : ℝ) * x) * B q.2)
        (-(-sin ((k : ℝ) * q.1) * (k : ℝ) * A q.2) + cos ((k : ℝ) * q.1) * (k : ℝ) * B q.2) q.1 :=
      ((hcos.mul_const (A q.2)).neg).add (hsin.mul_const (B q.2))
    rw [show (fun x => modeFun k A B (x, q.2)) = fun x => -(cos ((k : ℝ) * x) * A q.2) + sin ((k : ℝ) * x) * B q.2 from rfl,
      htot.deriv]; ring
  obtain ⟨Mp, hMp1, hMp⟩ := WaveSaddle.strip_p_bounded hP
  have hp_cont : Continuous S.P.p := WaveSaddle.strip_p_continuous hP
  set μE : Measure ℝ := volume.restrict S.P.E
  have hmeasE : MeasurableSet S.P.E := measurableSet_profile_E hlo
  have hE_sub : S.P.E ⊆ Icc (-S.P.hi) S.P.hi := fun y hy => abs_le.mp hy.2
  have : IsFiniteMeasure μE := ⟨by
    have hlt : volume S.P.E < ⊤ := (measure_mono hE_sub).trans_lt measure_Icc_lt_top
    simpa [μE] using hlt⟩
  have hMp_abs : |Mp| = Mp := abs_of_nonneg (by linarith)
  have hpA_L2 : MemLp (fun y => S.P.p y * A y) 2 μE :=
    (hA_L2.const_mul Mp).mono (hp_cont.aestronglyMeasurable.mul hA_L2.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hMp_abs]
        exact mul_le_mul_of_nonneg_right (hMp y) (abs_nonneg _))
  have hpB_L2 : MemLp (fun y => S.P.p y * B y) 2 μE :=
    (hB_L2.const_mul Mp).mono (hp_cont.aestronglyMeasurable.mul hB_L2.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hMp_abs]
        exact mul_le_mul_of_nonneg_right (hMp y) (abs_nonneg _))
  have hϱ_supp : ∀ t : ℝ, 1 ≤ |t| → ϱ.toFun t = 0 := fun t ht => by
    obtain ⟨rϱ, hrϱ, hzero⟩ := ϱ.support; exact hzero t (le_trans hrϱ.le ht)
  let Kd : ℝ → ℝ → ℝ := fun d v => ∫ u : ℝ, Gcut ϱ d (u, v) * cos (κ * u)
  -- For `d > 0`, compute `Tcut ϱ d lamf S.P 0 (p * ∂_x modeFun) a` directly via Fubini + evenness of `Gcut`
  have hTcut_eq_all : ∀ (x : ℝ) (d : ℝ), 0 < d →
      Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => modeFun k A B (t, q.2)) q.1) (x, a.2) =
        (k : ℝ) * sin ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y')) +
        (k : ℝ) * cos ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y')) := by
    intro x d hd
    set Q' : ℝ × ℝ → ℝ := fun q => S.P.p q.2 * deriv (fun t => modeFun k A B (t, q.2)) q.1
    have hQ'_eq : ∀ q : ℝ × ℝ, Q' q =
        (k : ℝ) * sin ((k : ℝ) * q.1) * (S.P.p q.2 * A q.2) +
        (k : ℝ) * cos ((k : ℝ) * q.1) * (S.P.p q.2 * B q.2) := fun q => by
      simp only [Q', hderiv_mode]; ring
    have hF_int : Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2) * Q' p / lamf) (volume.prod μE) := by
      let h1 : ℝ → ℝ := fun x' =>
        (Icc (x - lamf * d) (x + lamf * d)).indicator (fun t => |(x - t) / lamf| ^ (-(2 / 3 : ℝ))) x' /
          (2 * π * lamf)
      let h2 : ℝ → ℝ := fun y' => |a.2 - y'| ^ (-(1 / 3 : ℝ)) * ((k : ℝ) * (|S.P.p y' * A y'| + |S.P.p y' * B y'|))
      have hh1 : Integrable h1 := by
        have hbase : IntegrableOn (fun t : ℝ => |x - t| ^ (-(2 / 3 : ℝ)))
            (Icc (x - lamf * d) (x + lamf * d)) :=
          (WaveKernel.integral_abs_sub_rpow_le (by nlinarith) ⟨by nlinarith, by nlinarith⟩).1
        have hbase' : IntegrableOn (fun t : ℝ => |(x - t) / lamf| ^ (-(2 / 3 : ℝ)))
            (Icc (x - lamf * d) (x + lamf * d)) := by
          refine IntegrableOn.congr_fun (hbase.const_mul (lamf ^ (2 / 3 : ℝ))) (fun t _ => ?_) measurableSet_Icc
          rw [abs_div, abs_of_pos hlam, div_rpow (abs_nonneg _) hlam.le,
            rpow_neg hlam.le, div_inv_eq_mul, mul_comm]
        exact (hbase'.integrable_indicator measurableSet_Icc).div_const (2 * π * lamf)
      have hh2 : Integrable h2 μE := by
        have hpow : MemLp (fun y' : ℝ => |a.2 - y'| ^ (-(1 / 3 : ℝ))) 2 μE :=
          memLp_abs_sub_neg_third_E hlo hab ha
        have hA' : MemLp (fun y' => |S.P.p y' * A y'|) 2 μE := by simpa [Real.norm_eq_abs] using hpA_L2.norm
        have hB' : MemLp (fun y' => |S.P.p y' * B y'|) 2 μE := by simpa [Real.norm_eq_abs] using hpB_L2.norm
        exact hpow.integrable_mul ((hA'.add hB').const_mul (k : ℝ))
      have hG_meas : Measurable (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2)) := by
        unfold Gcut
        have hm1 : Measurable (fun p : ℝ × ℝ => (x - p.1) / lamf) :=
          (measurable_const.sub measurable_fst).div_const lamf
        have hm2 : Measurable (fun p : ℝ × ℝ => a.2 - p.2) := measurable_const.sub measurable_snd
        exact ((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            ((hm1.pow_const 2).add (hm2.pow_const 2))))
      have hQ'_meas : AEStronglyMeasurable Q' (volume.prod μE) := by
        have h1' : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (k : ℝ) * sin ((k : ℝ) * p.1) * (S.P.p p.2 * A p.2) +
            (k : ℝ) * cos ((k : ℝ) * p.1) * (S.P.p p.2 * B p.2)) (volume.prod μE) :=
          ((aestronglyMeasurable_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable).mul
              hpA_L2.aestronglyMeasurable.comp_snd).add
          ((aestronglyMeasurable_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable).mul
              hpB_L2.aestronglyMeasurable.comp_snd)
        exact h1'.congr (Eventually.of_forall fun p => (hQ'_eq p).symm)
      have hGQ_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2) * Q' p / lamf) (volume.prod μE) := by
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2) * Q' p) (volume.prod μE) := hG_meas.aestronglyMeasurable.mul hQ'_meas
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            (Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2) * Q' p) * lamf⁻¹) (volume.prod μE) := hm1.mul_const lamf⁻¹
        simpa only [div_eq_mul_inv] using hm2
      refine (hh1.mul_prod hh2).mono' hGQ_meas ?_
      have hne_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.1 ≠ x ∧ p.2 ≠ a.2 :=
        (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ x by simp [ae_iff])).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])))
      filter_upwards [hne_prod] with p ⟨hp1, hp2⟩
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam]
      have hQ'_bd : |Q' p| ≤ (k : ℝ) * (|S.P.p p.2 * A p.2| + |S.P.p p.2 * B p.2|) := by
        rw [hQ'_eq]
        calc |(k : ℝ) * sin ((k : ℝ) * p.1) * (S.P.p p.2 * A p.2) +
              (k : ℝ) * cos ((k : ℝ) * p.1) * (S.P.p p.2 * B p.2)|
            ≤ |(k : ℝ) * sin ((k : ℝ) * p.1) * (S.P.p p.2 * A p.2)| +
              |(k : ℝ) * cos ((k : ℝ) * p.1) * (S.P.p p.2 * B p.2)| := abs_add_le _ _
          _ ≤ (k : ℝ) * |S.P.p p.2 * A p.2| + (k : ℝ) * |S.P.p p.2 * B p.2| := by
              refine add_le_add ?_ ?_
              · rw [abs_mul, abs_mul, abs_of_pos hk_pos]
                exact mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hk_pos.le).trans (by rw [mul_one]))
                  (abs_nonneg _)
              · rw [abs_mul, abs_mul, abs_of_pos hk_pos]
                exact mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hk_pos.le).trans (by rw [mul_one]))
                  (abs_nonneg _)
          _ = (k : ℝ) * (|S.P.p p.2 * A p.2| + |S.P.p p.2 * B p.2|) := by ring
      by_cases hud : |(x - p.1) / lamf| ≤ d
      · have hmem : p.1 ∈ Icc (x - lamf * d) (x + lamf * d) := by
          rw [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hud
          exact ⟨by linarith [(abs_le.mp hud).2], by linarith [(abs_le.mp hud).1]⟩
        have hG_bd : |Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2)| ≤
            |(x - p.1) / lamf| ^ (-(2 / 3 : ℝ)) * |a.2 - p.2| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
          unfold Gcut
          have hu_pos : 0 < |(x - p.1) / lamf| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) hlam.ne')
          have hv_pos : 0 < |a.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp2))
          have hprod_le := rpow_mul_rpow_le_sqrt_add_sq ((x - p.1) / lamf) (a.2 - p.2)
          have hprod_pos : 0 < |(x - p.1) / lamf| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ) := by positivity
          have hnum : |ϱ.toFun (((x - p.1) / lamf) / d) * ϱ.toFun ((a.2 - p.2) / d)| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
            exact (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * √(((x - p.1) / lamf) ^ 2 + (a.2 - p.2) ^ 2))]
          calc |ϱ.toFun (((x - p.1) / lamf) / d) * ϱ.toFun ((a.2 - p.2) / d)| /
                (2 * π * √(((x - p.1) / lamf) ^ 2 + (a.2 - p.2) ^ 2))
              ≤ 1 / (2 * π * (|(x - p.1) / lamf| ^ (2 / 3 : ℝ) * |a.2 - p.2| ^ (1 / 3 : ℝ))) :=
                div_le_div₀ zero_le_one hnum (by positivity) (by nlinarith [pi_pos, hprod_le])
            _ = |(x - p.1) / lamf| ^ (-(2 / 3 : ℝ)) * |a.2 - p.2| ^ (-(1 / 3 : ℝ)) / (2 * π) := by
                rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]; field_simp
        dsimp only [h1, h2]
        rw [Set.indicator_of_mem hmem]
        calc |Gcut ϱ d ((x - p.1) / lamf, a.2 - p.2)| * |Q' p| / lamf
            ≤ (|(x - p.1) / lamf| ^ (-(2 / 3 : ℝ)) * |a.2 - p.2| ^ (-(1 / 3 : ℝ)) / (2 * π)) *
                ((k : ℝ) * (|S.P.p p.2 * A p.2| + |S.P.p p.2 * B p.2|)) / lamf :=
              div_le_div_of_nonneg_right
                (mul_le_mul hG_bd hQ'_bd (abs_nonneg _) (by positivity)) hlam.le
          _ = |(x - p.1) / lamf| ^ (-(2 / 3 : ℝ)) / (2 * π * lamf) *
                (|a.2 - p.2| ^ (-(1 / 3 : ℝ)) * ((k : ℝ) * (|S.P.p p.2 * A p.2| + |S.P.p p.2 * B p.2|))) := by ring
      · push Not at hud
        have hsupp : ϱ.toFun (((x - p.1) / lamf) / d) = 0 :=
          hϱ_supp _ (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact hud.le)
        simp only [Gcut, hsupp, zero_mul, zero_div, abs_zero, zero_mul, zero_div]
        exact mul_nonneg (div_nonneg (Set.indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _)
          (by positivity)) (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity))
    have hswap : Tcut ϱ d lamf S.P 0 Q' (x, a.2) =
        ∫ y' in S.P.E, ∫ x' : ℝ, Gcut ϱ d ((x - x') / lamf, a.2 - y') * Q' (x', y') / lamf := by
      unfold Tcut; simp only [Pi.zero_apply, add_zero, sub_zero]
      rw [← MeasureTheory.integral_prod _ hF_int, MeasureTheory.integral_prod_symm _ hF_int]
    rw [hswap]
    have hinner : ∀ y' : ℝ, y' ≠ a.2 →
        (∫ x' : ℝ, Gcut ϱ d ((x - x') / lamf, a.2 - y') * Q' (x', y') / lamf) =
          (k : ℝ) * sin ((k : ℝ) * x) * (Kd d (a.2 - y') * (S.P.p y' * A y')) +
          (k : ℝ) * cos ((k : ℝ) * x) * (Kd d (a.2 - y') * (S.P.p y' * B y')) := by
      intro y' hy'
      have hv_ne : a.2 - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
      have hchg : (∫ x' : ℝ, Gcut ϱ d ((x - x') / lamf, a.2 - y') * Q' (x', y') / lamf) =
          ∫ u : ℝ, Gcut ϱ d (u, a.2 - y') * Q' (x - lamf * u, y') := by
        have h1 := MeasureTheory.integral_sub_left_eq_self
          (fun t : ℝ => Gcut ϱ d (t / lamf, a.2 - y') * Q' (x - t, y') / lamf) volume x
        have h1' : (∫ x' : ℝ, Gcut ϱ d ((x - x') / lamf, a.2 - y') * Q' (x', y') / lamf) =
            ∫ t : ℝ, Gcut ϱ d (t / lamf, a.2 - y') * Q' (x - t, y') / lamf := by
          simpa [sub_sub_cancel] using h1
        rw [h1']
        have h2 := Measure.integral_comp_mul_left
          (fun t : ℝ => Gcut ϱ d (t / lamf, a.2 - y') * Q' (x - t, y') / lamf) lamf
        simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)] at h2
        have h3 : (fun u : ℝ => Gcut ϱ d (lamf * u / lamf, a.2 - y') * Q' (x - lamf * u, y') / lamf) =
            fun u => lamf⁻¹ * (Gcut ϱ d (u, a.2 - y') * Q' (x - lamf * u, y')) := by
          funext u; rw [mul_div_cancel_left₀ u hlam.ne']; ring
        rw [h3, MeasureTheory.integral_const_mul] at h2
        exact (mul_left_cancel₀ (inv_ne_zero hlam.ne') h2).symm
      rw [hchg]
      have hG_int : Integrable (fun u : ℝ => Gcut ϱ d (u, a.2 - y')) := by
        have hcont : Continuous (fun u : ℝ => Gcut ϱ d (u, a.2 - y')) := by
          unfold Gcut; dsimp only
          have hden : ∀ u : ℝ, 2 * π * √(u ^ 2 + (a.2 - y') ^ 2) ≠ 0 := fun u => by
            have : 0 < √(u ^ 2 + (a.2 - y') ^ 2) := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv_ne))
            positivity
          exact ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).mul continuous_const).div
            (continuous_const.mul (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))) hden
        have hsupp : HasCompactSupport (fun u : ℝ => Gcut ϱ d (u, a.2 - y')) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -d) (b := d)) fun u hu => by
            by_contra hnot
            apply hu
            have habs : d ≤ |u| := by
              simp only [mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with h1 | h1
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            simp [Gcut, hϱ_supp (u / d) (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact habs)]
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hG_even : ∀ u : ℝ, Gcut ϱ d (-u, a.2 - y') = Gcut ϱ d (u, a.2 - y') := fun u => by
        unfold Gcut; rw [neg_div, ϱ.even, neg_sq]
      have hsin_zero : ∫ u : ℝ, Gcut ϱ d (u, a.2 - y') * sin (κ * u) = 0 := by
        have hneg := MeasureTheory.integral_neg_eq_self (fun u : ℝ => Gcut ϱ d (u, a.2 - y') * sin (κ * u)) volume
        have hodd : (fun u : ℝ => Gcut ϱ d (-u, a.2 - y') * sin (κ * -u)) =
            fun u => -(Gcut ϱ d (u, a.2 - y') * sin (κ * u)) := by
          funext u; rw [hG_even u, mul_neg, Real.sin_neg]; ring
        rw [hodd, MeasureTheory.integral_neg] at hneg
        linarith
      have htrig : ∀ u : ℝ, Gcut ϱ d (u, a.2 - y') * Q' (x - lamf * u, y') =
          ((k : ℝ) * sin ((k : ℝ) * x) * (S.P.p y' * A y') +
           (k : ℝ) * cos ((k : ℝ) * x) * (S.P.p y' * B y')) * (Gcut ϱ d (u, a.2 - y') * cos (κ * u)) +
          (-(k : ℝ) * cos ((k : ℝ) * x) * (S.P.p y' * A y') +
           (k : ℝ) * sin ((k : ℝ) * x) * (S.P.p y' * B y')) * (Gcut ϱ d (u, a.2 - y') * sin (κ * u)) := fun u => by
        rw [hQ'_eq]
        have harg : (k : ℝ) * (x - lamf * u) = (k : ℝ) * x - κ * u := by dsimp only [κ]; ring
        rw [harg, Real.sin_sub, Real.cos_sub]; ring
      have hint_cos : Integrable (fun u : ℝ => Gcut ϱ d (u, a.2 - y') * cos (κ * u)) :=
        hG_int.norm.mono' (hG_int.aestronglyMeasurable.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      have hint_sin : Integrable (fun u : ℝ => Gcut ϱ d (u, a.2 - y') * sin (κ * u)) :=
        hG_int.norm.mono' (hG_int.aestronglyMeasurable.mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      simp_rw [htrig]
      rw [MeasureTheory.integral_add (hint_cos.const_mul _) (hint_sin.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsin_zero, mul_zero, add_zero]
      dsimp only [Kd]; ring
    have hcongr : ∫ y' in S.P.E, (∫ x' : ℝ, Gcut ϱ d ((x - x') / lamf, a.2 - y') * Q' (x', y') / lamf) =
        ∫ y' in S.P.E, ((k : ℝ) * sin ((k : ℝ) * x) * (Kd d (a.2 - y') * (S.P.p y' * A y')) +
          (k : ℝ) * cos ((k : ℝ) * x) * (Kd d (a.2 - y') * (S.P.p y' * B y'))) := by
      refine MeasureTheory.setIntegral_congr_ae hmeasE ?_
      filter_upwards [show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff]] with y' hy' _
      exact hinner y' hy'
    rw [hcongr]
    have hKd_int : ∀ g : ℝ → ℝ, MemLp g 2 μE → Integrable (fun y' => Kd d (a.2 - y') * g y') μE := by
      intro g hg
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (a.2 - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, a.2 - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      have hdom_d : Integrable (fun y' : ℝ =>
          ((∫ u in Icc (-d) d, |u| ^ (-(2 / 3 : ℝ))) / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
        ((memLp_abs_sub_neg_third_E hlo hab ha).const_mul _).integrable_mul
          (by simpa [Real.norm_eq_abs] using hg.norm)
      refine hdom_d.mono' (hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])] with y' hy'
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hle_u : ∀ u : ℝ, u ≠ 0 →
          |Gcut ϱ d (u, a.2 - y') * cos (κ * u)| ≤
            (Icc (-d) d).indicator (fun t => |t| ^ (-(2 / 3 : ℝ))) u / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
        intro u hu
        rw [abs_mul]
        calc |Gcut ϱ d (u, a.2 - y')| * |cos (κ * u)| ≤ |Gcut ϱ d (u, a.2 - y')| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |Gcut ϱ d (u, a.2 - y')| := mul_one _
          _ ≤ (Icc (-d) d).indicator (fun t => |t| ^ (-(2 / 3 : ℝ))) u / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
              by_cases hud : |u| ≤ d
              · rw [Set.indicator_of_mem (abs_le.mp hud)]
                unfold Gcut
                have hnum : |ϱ.toFun (u / d) * ϱ.toFun ((a.2 - y') / d)| ≤ 1 := by
                  rw [abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
                  exact (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)
                have hu_pos : 0 < |u| := abs_pos.mpr hu
                have hv_pos : 0 < |a.2 - y'| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy'))
                have hprod_le := rpow_mul_rpow_le_sqrt_add_sq u (a.2 - y')
                have hprod_pos : 0 < |u| ^ (2 / 3 : ℝ) * |a.2 - y'| ^ (1 / 3 : ℝ) := by positivity
                rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * √(u ^ 2 + (a.2 - y') ^ 2))]
                calc |ϱ.toFun (u / d) * ϱ.toFun ((a.2 - y') / d)| / (2 * π * √(u ^ 2 + (a.2 - y') ^ 2))
                    ≤ 1 / (2 * π * (|u| ^ (2 / 3 : ℝ) * |a.2 - y'| ^ (1 / 3 : ℝ))) :=
                      div_le_div₀ zero_le_one hnum (by positivity) (by nlinarith [pi_pos, hprod_le])
                  _ = |u| ^ (-(2 / 3 : ℝ)) / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
                      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]; field_simp
              · push Not at hud
                have hsupp : ϱ.toFun (u / d) = 0 := hϱ_supp _ (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact hud.le)
                simp only [Gcut, hsupp, zero_mul, zero_div, abs_zero]
                exact mul_nonneg (div_nonneg (Set.indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _)
                  (by positivity)) (rpow_nonneg (abs_nonneg _) _)
      have hint_ind : Integrable (fun u : ℝ =>
          (Icc (-d) d).indicator (fun t => |t| ^ (-(2 / 3 : ℝ))) u / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ))) := by
        have hbase : IntegrableOn (fun t : ℝ => |0 - t| ^ (-(2 / 3 : ℝ))) (Icc (-d) d) :=
          (WaveKernel.integral_abs_sub_rpow_le (by linarith) ⟨by linarith, by linarith⟩).1
        have hbase' : IntegrableOn (fun t : ℝ => |t| ^ (-(2 / 3 : ℝ))) (Icc (-d) d) := by
          simpa using hbase
        exact ((hbase'.integrable_indicator measurableSet_Icc).div_const (2 * π)).mul_const _
      calc |Kd d (a.2 - y')| ≤ ∫ u : ℝ, |Gcut ϱ d (u, a.2 - y') * cos (κ * u)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : ℝ, (Icc (-d) d).indicator (fun t => |t| ^ (-(2 / 3 : ℝ))) u / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
            have hGi_meas : AEStronglyMeasurable (fun u : ℝ => Gcut ϱ d (u, a.2 - y') * cos (κ * u)) volume := by
              unfold Gcut; dsimp only
              exact (((ϱ.smooth.continuous.measurable.comp (measurable_id.div_const d)).mul measurable_const).div
                (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).add measurable_const)))).mul
                (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)) |>.aestronglyMeasurable
            have hGi_int : Integrable (fun u : ℝ => |Gcut ϱ d (u, a.2 - y') * cos (κ * u)|) :=
              (hint_ind.mono' hGi_meas (by filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff]] with u hu; simpa [Real.norm_eq_abs] using hle_u u hu)).abs
            refine integral_mono_ae hGi_int hint_ind ?_
            filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff]] with u hu
            exact hle_u u hu
        _ = (∫ u in Icc (-d) d, |u| ^ (-(2 / 3 : ℝ))) / (2 * π) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
            rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_div,
              MeasureTheory.integral_indicator measurableSet_Icc]
    rw [MeasureTheory.integral_add ((hKd_int _ hpA_L2).const_mul _) ((hKd_int _ hpB_L2).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  -- Pass to the limit `d → ∞` via `Gcut_cosine_tendsto` + `Gcut_cosine_bound`!
  obtain ⟨C0, C1, hC0, hC1, hKbdd⟩ := Gcut_cosine_bound ϱ hκ
  have htend_comp : ∀ (g : ℝ → ℝ), MemLp g 2 μE →
      Tendsto (fun d : ℝ => ∫ y' in S.P.E, Kd d (a.2 - y') * g y') atTop
        (𝓝 (∫ y' in S.P.E, gker κ (a.2 - y') * g y')) := by
    intro g hg
    have hdom_g : Integrable (fun y' : ℝ => (C0 + C1 * |a.2 - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) μE :=
      ((memLp_const C0).add ((memLp_abs_sub_neg_third_E hlo hab ha).const_mul C1)).integrable_mul
        (by simpa [Real.norm_eq_abs] using hg.norm)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun y' => (C0 + C1 * |a.2 - y'| ^ (-(1 / 3 : ℝ))) * |g y'|) ?_ ?_ hdom_g ?_
    · refine Eventually.of_forall fun d => ?_
      have hKd_meas : Measurable (fun y' : ℝ => Kd d (a.2 - y')) := by
        have hm : StronglyMeasurable (fun p : ℝ × ℝ => Gcut ϱ d (p.2, a.2 - p.1) * cos (κ * p.2)) := by
          refine Measurable.stronglyMeasurable ?_
          unfold Gcut
          exact (((ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d)).mul
            (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d))).div
            (measurable_const.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_snd.pow_const 2).add ((measurable_const.sub measurable_fst).pow_const 2))))).mul
            (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd))
        exact (hm.integral_prod_right' (ν := volume)).measurable
      exact hKd_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (max 1 (4 * S.P.hi))] with d hd
      have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
      have hd4 : 4 * S.P.hi ≤ d := (le_max_right _ _).trans hd
      filter_upwards [ae_restrict_mem hmeasE,
        ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])] with y' hy' hne
      have hv_ne : a.2 - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hvd : |a.2 - y'| ≤ d / 2 := by
        have h1 : |a.2 - y'| ≤ |a.2| + |y'| := abs_sub _ _
        linarith [ha.2, hy'.2]
      have hle := hKbdd d (a.2 - y') hd1 hv_ne hvd
      have hC0d : C0 / d ≤ C0 := div_le_self hC0.le hd1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · filter_upwards [ae_restrict_of_ae (show ∀ᵐ y' : ℝ, y' ≠ a.2 by simp [ae_iff])] with y' hne
      exact (Gcut_cosine_tendsto ϱ hκ (sub_ne_zero.mpr (Ne.symm hne))).mul_const (g y')
  have hlim0 := (((htend_comp _ hpA_L2).const_mul ((k : ℝ) * sin ((k : ℝ) * a.1))).add
    ((htend_comp _ hpB_L2).const_mul ((k : ℝ) * cos ((k : ℝ) * a.1)))).const_mul lamf
  -- Identify the limit with `flatL ϱ S.P lamf 0 (modeFun k A B) a + lamf * S.U a.2 * ∂_x (modeFun k A B) a`!
  have hflat := flatL_modeFun_strip ϱ hS hlam hk hA_odd hB_even hA_L2 hB_L2 ha
  have hdxT : dxT ϱ none lamf S.P (fun _ => 0) (fun q => S.P.p q.2 * modeFun k A B q) a =
      (k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y')) +
      (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y')) := by
    have hrew : (fun q : ℝ × ℝ => S.P.p q.2 * modeFun k A B q) =
        fun q => -(cos ((k : ℝ) * q.1) * (S.P.p q.2 * A q.2)) +
          sin ((k : ℝ) * q.1) * (S.P.p q.2 * B q.2) := funext fun q => by dsimp only [modeFun]; ring
    rw [hrew]; exact dxT_flat_trig ϱ hP hlam hk hpA_L2 hpB_L2 a ha
  have hAZ : ∀ x : ℝ, graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) = S.U a.2 := fun x => by
    unfold graphAZ graphA selfVel
    have hfl : physScalar S.P lamf (fun _ => 0) = fun w => S.P.b w.2 :=
      funext fun w => graphScalar_flat S.P hP (lamf * w.1, w.2)
    have hfl2 : fullVel ϱ (fun w => S.P.b w.2) (x / lamf, a.2) = (stripU S.P a.2, 0) :=
      (fullVel_flat ϱ S.P hP (x / lamf, a.2)).limUnder_eq
    simp only [hfl, add_zero, zero_mul, Prod.fst_zero, hfl2, hS.hU]
  have hlim_eq : lamf * ((k : ℝ) * sin ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y')) +
      (k : ℝ) * cos ((k : ℝ) * a.1) * (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y'))) =
      flatL ϱ S.P lamf 0 (modeFun k A B) a + lamf * S.U a.2 * deriv (fun x => modeFun k A B (x, a.2)) a.1 := by
    unfold flatL linF
    have hdiv : divΦ lamf (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (a.1, a.2 + 0) = 0 := by
      unfold divΦ; simp
    have hder_AZ : deriv (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
        modeFun k A B (x, a.2)) a.1 = S.U a.2 * deriv (fun x => modeFun k A B (x, a.2)) a.1 := by
      have hrew : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
          modeFun k A B (x, a.2)) = fun x => S.U a.2 * modeFun k A B (x, a.2) :=
        funext fun x => by rw [hAZ x]
      rw [hrew, deriv_const_mul_field]
    rw [hdxT, hdiv, zero_mul, add_zero, hder_AZ]; ring
  rw [hlim_eq] at hlim0
  refine ⟨hlim0.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact congrArg (lamf * ·) (hTcut_eq_all a.1 d hd).symm), ?_⟩
  -- Uniform bound in `(d, x)` for `d ≥ d₀`
  obtain ⟨dA, hdA⟩ := eventually_atTop.mp ((htend_comp _ hpA_L2).eventually
    (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨dB, hdB⟩ := eventually_atTop.mp ((htend_comp _ hpB_L2).eventually
    (Metric.ball_mem_nhds _ zero_lt_one))
  set LA : ℝ := |∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y')| + 1
  set LB : ℝ := |∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y')| + 1
  set d₀ : ℝ := max 1 (max dA dB)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨lamf * ((k : ℝ) * LA + (k : ℝ) * LB), d₀, by positivity, hd₀_pos, fun d hd x => ?_⟩
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  rw [hTcut_eq_all x d hd_pos, abs_mul, abs_of_pos hlam]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  have hIA : |∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y')| ≤ LA := by
    have h1 := hdA d (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd)
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y'))
      (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * A y'))
    dsimp only [LA]; linarith
  have hIB : |∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y')| ≤ LB := by
    have h1 := hdB d (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y'))
      (∫ y' in S.P.E, gker κ (a.2 - y') * (S.P.p y' * B y'))
    dsimp only [LB]; linarith
  calc |(k : ℝ) * sin ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y')) +
        (k : ℝ) * cos ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y'))|
      ≤ |(k : ℝ) * sin ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y'))| +
        |(k : ℝ) * cos ((k : ℝ) * x) * (∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y'))| :=
        abs_add_le _ _
    _ ≤ (k : ℝ) * LA + (k : ℝ) * LB := by
        refine add_le_add ?_ ?_
        · rw [abs_mul, abs_mul, abs_of_pos hk_pos]
          calc (k : ℝ) * |sin ((k : ℝ) * x)| * |∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * A y')|
              ≤ ((k : ℝ) * 1) * LA := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hk_pos.le)
                hIA (abs_nonneg _) (by positivity)
            _ = (k : ℝ) * LA := by ring
        · rw [abs_mul, abs_mul, abs_of_pos hk_pos]
          calc (k : ℝ) * |cos ((k : ℝ) * x)| * |∫ y' in S.P.E, Kd d (a.2 - y') * (S.P.p y' * B y')|
              ≤ ((k : ℝ) * 1) * LB := mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hk_pos.le)
                hIB (abs_nonneg _) (by positivity)
            _ = (k : ℝ) * LB := by ring

/-- Exact strip decomposition + zero horizontal mean for any finite linear combination of modes
`Z = ∑ i ∈ s, modeFun (k i) (A i) (B i)` (`k i ≥ 1`):
1. `graphF ϱ none S.P lamf 0 0 Z a = (∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
     lamf * (deltaT S.P lamf Z (p * Z_x) a - deltaT S.P lamf Z p a * Z_x a)`.
2. `∫ x in (0 : ℝ)..(2 * π), graphF ϱ none S.P lamf 0 0 Z (x, y) = 0`. -/
theorem graphF_strip_eq_and_zero_mean {ι : Type*} (ϱ : GevreyBump) {S : Shear} {c C : ℝ}
    (hS : GoodShear S c C) {lamf M0 M1 : ℝ} (hlam : 0 < lamf)
    (s : Finset ι) (k : ι → ℕ) (A B : ι → ℝ → ℝ)
    (hk : ∀ i ∈ s, 1 ≤ k i)
    (hA_odd : ∀ i ∈ s, ∀ y, A i (-y) = -A i y) (hB_even : ∀ i ∈ s, ∀ y, B i (-y) = B i y)
    (hA_cd : ∀ i ∈ s, SmoothBdd S.P (modeFun (k i) (A i) (B i)))
    (hA_L2 : ∀ i ∈ s, MemLp (A i) 2 (volume.restrict S.P.E))
    (hB_L2 : ∀ i ∈ s, MemLp (B i) 2 (volume.restrict S.P.E))
    (hSmall : SmallZ S.P lamf M0 M1 (fun q => ∑ i ∈ s, modeFun (k i) (A i) (B i) q)) :
    let Z : ℝ × ℝ → ℝ := fun q => ∑ i ∈ s, modeFun (k i) (A i) (B i) q
    (∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
      graphF ϱ none S.P lamf 0 (fun _ => 0) Z a =
        (∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
          lamf * (deltaT S.P lamf Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a -
            deltaT S.P lamf Z (fun q => S.P.p q.2) a * deriv (fun x => Z (x, a.2)) a.1)) ∧
    (∀ y ∈ S.P.E, ∫ x in (0 : ℝ)..(2 * π), graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y) = 0) := by
  intro Z
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet S.P.E := measurableSet_profile_E hlo
  have hE_sub : S.P.E ⊆ Icc (-S.P.hi) S.P.hi := fun y hy => abs_le.mp hy.2
  set μE : Measure ℝ := volume.restrict S.P.E
  have hZ_smooth : SmoothBdd S.P Z := fun m => by
    have h1 : ∀ i ∈ s, ∃ Ci, CmLe S.P m (modeFun (k i) (A i) (B i)) Ci := fun i hi => hA_cd i hi m
    choose Ci hCi using fun i : {i // i ∈ s} => h1 i.1 i.2
    classical
    refine ⟨∑ i ∈ s, (if hi : i ∈ s then Ci ⟨i, hi⟩ else 0),
      CmLe_sum hlo hlt s (fun i => modeFun (k i) (A i) (B i))
        (fun i => if hi : i ∈ s then Ci ⟨i, hi⟩ else 0)
        fun i hi => by simp only [hi, ↓reduceDIte]; exact hCi ⟨i, hi⟩⟩
  have hZ_ok : GraphOK S.P Z := hSmall.toGraphOK hP hlam
  have hZ_per : PerX 1 Z := fun q => by
    simp only [Z]
    refine Finset.sum_congr rfl fun i _ => perX_one_modeFun (k i) (A i) (B i) q
  have hderiv_Z : ∀ q : ℝ × ℝ, deriv (fun x => Z (x, q.2)) q.1 =
      ∑ i ∈ s, deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1 := fun q => by
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1 := fun i _ => by
      unfold modeFun; simp only; fun_prop
    have hsum : HasDerivAt (fun x => ∑ i ∈ s, modeFun (k i) (A i) (B i) (x, q.2))
        (∑ i ∈ s, deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) q.1 :=
      HasDerivAt.fun_sum fun i hi => (hdiff i hi).hasDerivAt
    exact hsum.deriv
  obtain ⟨Mp, hMp1, hMp⟩ := WaveSaddle.strip_p_bounded hP
  have hp_cont : Continuous S.P.p := WaveSaddle.strip_p_continuous hP
  have hZx_cm : CmLe S.P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hlo hlt hSmall.bound1
  have hp_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => S.P.p q.2) (volume.prod μE) :=
    (hp_cont.comp continuous_snd).aestronglyMeasurable
  have hpZx_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1)
      (volume.prod μE) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => deriv (fun x => Z (x, q.2)) q.1) (volume.prod μE) :=
      (hZx_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    exact hp_meas.mul h1
  have hpZx_bdd : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → |S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1| ≤ Mp * M1 := fun q hq => by
    rw [abs_mul]
    have h2 : |deriv (fun x => Z (x, q.2)) q.1| ≤ M1 := by
      have := hZx_cm.2 0 le_rfl q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    exact mul_le_mul (hMp q.2) h2 (abs_nonneg _) (by linarith)
  -- Linearity of `Tcut ϱ d lamf S.P 0` over finite sums
  have hTcut_sum : ∀ (d : ℝ), 0 < d → ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
      Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a =
        ∑ i ∈ s, Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) a := by
    intro d hd a ha
    have hterm_int : ∀ i ∈ s, Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
          (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) (volume.prod μE) := by
      intro i hi
      obtain ⟨Ci, hCi1⟩ := hA_cd i hi 1
      have hCi_nn : 0 ≤ Ci := (norm_nonneg _).trans (hCi1.2 0 (Nat.zero_le 1) a ⟨trivial, ha⟩)
      have hdi : CmLe S.P 0 (fun q => deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) Ci :=
        CmLe_deriv_x hlo hlt hCi1
      have hdi_meas : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          S.P.p q.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) (volume.prod μE) :=
        hp_meas.mul ((hdi.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]))
      have hdi_bdd : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
          |S.P.p q.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1| ≤ Mp * Ci := fun q hq => by
        rw [abs_mul]
        have h2 : |deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1| ≤ Ci := by
          have := hdi.2 0 le_rfl q ⟨trivial, hq⟩
          rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
        exact mul_le_mul (hMp q.2) h2 (abs_nonneg _) (by linarith)
      have hG_meas : Measurable (fun p : ℝ × ℝ => Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2)) := by
        unfold Gcut
        have hm1 : Measurable (fun p : ℝ × ℝ => (a.1 - p.1) / lamf) := (measurable_const.sub measurable_fst).div_const lamf
        have hm2 : Measurable (fun p : ℝ × ℝ => a.2 - p.2) := measurable_const.sub measurable_snd
        exact ((ϱ.smooth.continuous.measurable.comp (hm1.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp (hm2.div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp ((hm1.pow_const 2).add (hm2.pow_const 2))))
      have hGQ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
          Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
            (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) (volume.prod μE) :=
        aesm_div_const lamf (hG_meas.aestronglyMeasurable.mul hdi_meas)
      have hϱ_supp : ∀ t : ℝ, 1 ≤ |t| → ϱ.toFun t = 0 := fun t ht => by
        obtain ⟨rϱ, hrϱ, hzero⟩ := ϱ.support; exact hzero t (le_trans hrϱ.le ht)
      have hne_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), ¬((a.1 - p.1) / lamf = 0 ∧ a.2 - p.2 = 0) :=
        (Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x' : ℝ, x' ≠ a.1 by simp [ae_iff])).mono fun p hp ⟨h1, _⟩ => by
          rcases div_eq_zero_iff.mp h1 with h2 | h2
          · exact hp (by linarith)
          · exact hlam.ne' h2
      have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μE), p.2 ∈ S.P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hmeasE)
      refine ((integrable_strip_dom hP hlam a).const_mul (Mp * Ci * (1 + d ^ 2) / (2 * π * lamf))).mono' hGQ_meas ?_
      filter_upwards [hmem_ae, hne_ae] with p hp hne
      set u : ℝ := (a.1 - p.1) / lamf
      set v : ℝ := a.2 - p.2
      set r : ℝ := √(u ^ 2 + v ^ 2)
      have hr : 0 < r := sqrt_sq_add_sq_pos hne
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam]
      have hG_le : |Gcut ϱ d (u, v)| ≤ 1 / (2 * π * r) := by
        unfold Gcut
        have hnum : |ϱ.toFun (u / d) * ϱ.toFun (v / d)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (ϱ.range _).1, abs_of_nonneg (ϱ.range _).1]
          exact (mul_le_mul (ϱ.range _).2 (ϱ.range _).2 (ϱ.range _).1 zero_le_one).trans (by norm_num)
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * r)]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      by_cases hu1 : |u| ≤ 1
      · simp only [hu1, ↓reduceIte]
        calc |Gcut ϱ d (u, v)| * |S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1| / lamf
            ≤ (1 / (2 * π * r)) * (Mp * Ci) / lamf :=
              div_le_div_of_nonneg_right (mul_le_mul hG_le (hdi_bdd p hp) (abs_nonneg _) (by positivity)) hlam.le
          _ = Mp * Ci * 1 / (2 * π * lamf) * r⁻¹ := by field_simp [hr.ne', pi_pos.ne', hlam.ne']
          _ ≤ Mp * Ci * (1 + d ^ 2) / (2 * π * lamf) * r⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hr.le)
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [mul_nonneg (by linarith : 0 ≤ Mp) hCi_nn, sq_nonneg d]
      · simp only [hu1, ↓reduceIte]
        push Not at hu1
        by_cases hud : |u| ≤ d
        · have hu_pos : 0 < |u| := by linarith
          have hr_inv : r⁻¹ ≤ d ^ 2 * |u| ^ (-(3 : ℝ)) := by
            rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
            have h1 : r⁻¹ ≤ |u|⁻¹ := inv_anti₀ hu_pos (abs_fst_le_sqrt u v)
            have h2 : |u|⁻¹ ≤ d ^ 2 * (|u| ^ 3)⁻¹ := by
              have hsq : |u| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hu_pos.le hud 2
              rw [show |u|⁻¹ = |u| ^ 2 * (|u| ^ 3)⁻¹ by field_simp [hu_pos.ne']]
              exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (pow_nonneg hu_pos.le 3))
            exact h1.trans h2
          calc |Gcut ϱ d (u, v)| * |S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1| / lamf
              ≤ (1 / (2 * π * r)) * (Mp * Ci) / lamf :=
                div_le_div_of_nonneg_right (mul_le_mul hG_le (hdi_bdd p hp) (abs_nonneg _) (by positivity)) hlam.le
            _ = (Mp * Ci / (2 * π * lamf)) * r⁻¹ := by field_simp [hr.ne', pi_pos.ne', hlam.ne']
            _ ≤ (Mp * Ci / (2 * π * lamf)) * (d ^ 2 * |u| ^ (-(3 : ℝ))) :=
                mul_le_mul_of_nonneg_left hr_inv (by positivity)
            _ ≤ Mp * Ci * (1 + d ^ 2) / (2 * π * lamf) * |u| ^ (-(3 : ℝ)) := by
                have hrew : Mp * Ci / (2 * π * lamf) * (d ^ 2 * |u| ^ (-(3 : ℝ))) =
                    Mp * Ci * d ^ 2 / (2 * π * lamf) * |u| ^ (-(3 : ℝ)) := by ring
                rw [hrew]
                refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hu_pos.le _)
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                nlinarith [mul_nonneg (by linarith : 0 ≤ Mp) hCi_nn]
        · push Not at hud
          have hsupp : ϱ.toFun (u / d) = 0 := hϱ_supp _ (by rw [abs_div, abs_of_pos hd, one_le_div hd]; exact hud.le)
          simp only [Gcut, hsupp, zero_mul, zero_div, abs_zero, zero_mul, zero_div]
          positivity
    have hsum_int : Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) * (S.P.p p.2 * deriv (fun x => Z (x, p.2)) p.1) / lamf)
        (volume.prod μE) := by
      have heq : (fun p : ℝ × ℝ =>
          Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) * (S.P.p p.2 * deriv (fun x => Z (x, p.2)) p.1) / lamf) =
          fun p => ∑ i ∈ s, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
            (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf := by
        funext p; rw [hderiv_Z p, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      rw [heq]
      classical
      have hfin : ∀ t : Finset ι, (∀ i ∈ t, Integrable (fun p : ℝ × ℝ =>
            Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
              (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf)
            (volume.prod μE)) →
          Integrable (fun p : ℝ × ℝ => ∑ i ∈ t, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
            (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf)
            (volume.prod μE) := by
        intro t
        refine Finset.induction_on t ?_ ?_
        · intro _; simp
        · intro b t hbt ih ht
          have hb := ht b (Finset.mem_insert_self b t)
          have ht' := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
          have heq' : (fun p : ℝ × ℝ => ∑ i ∈ insert b t, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
              (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) =
              (fun p => Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
                (S.P.p p.2 * deriv (fun x => modeFun (k b) (A b) (B b) (x, p.2)) p.1) / lamf) +
              (fun p => ∑ i ∈ t, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
                (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) := by
            funext p; rw [Finset.sum_insert hbt]; rfl
          rw [heq']; exact hb.add ht'
      exact hfin s hterm_int
    unfold Tcut
    simp only [Pi.zero_apply, add_zero, sub_zero]
    rw [← MeasureTheory.integral_prod _ hsum_int]
    have heq : (fun p : ℝ × ℝ =>
        Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) * (S.P.p p.2 * deriv (fun x => Z (x, p.2)) p.1) / lamf) =
        fun p => ∑ i ∈ s, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
          (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf := by
      funext p; rw [hderiv_Z p, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    rw [heq]
    have hsum_int_eq : (∫ p : ℝ × ℝ, ∑ i ∈ s, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
          (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf ∂(volume.prod μE)) =
        ∑ i ∈ s, ∫ p : ℝ × ℝ, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
          (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf ∂(volume.prod μE) := by
      classical
      revert hterm_int
      refine Finset.induction_on s ?_ ?_
      · intro _; simp
      · intro b t hbt ih ht
        have hb := ht b (Finset.mem_insert_self b t)
        have hti : ∀ i ∈ t, Integrable (fun p : ℝ × ℝ =>
            Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
              (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf)
            (volume.prod μE) := fun i hi => ht i (Finset.mem_insert_of_mem hi)
        have htsum : Integrable (fun p : ℝ × ℝ => ∑ i ∈ t, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
            (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf)
            (volume.prod μE) := by
          clear ih hb ht
          revert hti
          refine Finset.induction_on t ?_ ?_
          · intro _; simp
          · intro c u hcu ihu hu
            have heq' : (fun p : ℝ × ℝ => ∑ i ∈ insert c u, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
                (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) =
                (fun p => Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
                  (S.P.p p.2 * deriv (fun x => modeFun (k c) (A c) (B c) (x, p.2)) p.1) / lamf) +
                (fun p => ∑ i ∈ u, Gcut ϱ d ((a.1 - p.1) / lamf, a.2 - p.2) *
                  (S.P.p p.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, p.2)) p.1) / lamf) := by
              funext p; rw [Finset.sum_insert hcu]; rfl
            rw [heq']
            exact (hu c (Finset.mem_insert_self c u)).add (ihu fun i hi => hu i (Finset.mem_insert_of_mem hi))
        simp only [Finset.sum_insert hbt]
        rw [MeasureTheory.integral_add hb htsum, ih hti]
    rw [hsum_int_eq]
    refine Finset.sum_congr rfl fun i hi => MeasureTheory.integral_prod _ (hterm_int i hi)
  -- Pointwise convergence of `graphVel ϱ (some d) S.P lamf Z a` as `d → ∞`
  have hvel_tend : ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
      Tendsto (fun d : ℝ => graphVel ϱ (some d) S.P lamf Z a) atTop
        (𝓝 (S.U a.2 + deltaT S.P lamf Z (fun q => S.P.p q.2) a,
            (∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
              lamf * S.U a.2 * deriv (fun x => Z (x, a.2)) a.1 +
              lamf * deltaT S.P lamf Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a)) := by
    intro a ha
    have hcomp1 : Tendsto (fun d : ℝ => Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) a) atTop
        (𝓝 (S.U a.2 + deltaT S.P lamf Z (fun q => S.P.p q.2) a)) := by
      have h0 : Tendsto (fun d : ℝ => Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) a) atTop (𝓝 (S.U a.2)) := by
        have hfl : Tendsto (fun d : ℝ => (Kd ϱ d (fun w => S.P.b w.2) (a.1 / lamf, a.2)).1) atTop (𝓝 (stripU S.P a.2)) :=
          continuous_fst.continuousAt.tendsto.comp (fullVel_flat ϱ S.P hP (a.1 / lamf, a.2))
        rw [← hS.hU] at hfl
        refine hfl.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
        have hv0 := Vgraph_cut ϱ S.P hP d lamf hd hlam (fun _ => 0)
          (fun m => ⟨0, CmLe_zero m le_rfl⟩)
          ⟨fun _ _ _ => by simp; linarith, fun _ _ _ _ _ _ => by simp; positivity⟩ a ha
        have hphys0 : physScalar S.P lamf (fun _ => 0) = fun w => S.P.b w.2 :=
          funext fun w => graphScalar_flat S.P hP (lamf * w.1, w.2)
        have h1 : (graphVel ϱ (some d) S.P lamf (fun _ => 0) a).1 = Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) a := by
          rw [hv0]; rfl
        simpa [graphVel, selfVel, hphys0] using h1
      have hdiff := tendsto_Tcut_sub_zero ϱ hP hlam hSmall (by linarith : 0 ≤ Mp) hp_meas
        (fun p _ => hMp p.2) ha
      refine (h0.add hdiff).congr fun d => by ring
    have hcomp2 : Tendsto (fun d : ℝ =>
        lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) atTop
        (𝓝 ((∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
            lamf * S.U a.2 * deriv (fun x => Z (x, a.2)) a.1 +
            lamf * deltaT S.P lamf Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a)) := by
      have h0 : Tendsto (fun d : ℝ =>
          lamf * Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) atTop
          (𝓝 ((∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
              lamf * S.U a.2 * deriv (fun x => Z (x, a.2)) a.1)) := by
        have hsum_t : Tendsto (fun d : ℝ => ∑ i ∈ s, lamf * Tcut ϱ d lamf S.P 0
            (fun q => S.P.p q.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) a) atTop
            (𝓝 (∑ i ∈ s, (flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a +
              lamf * S.U a.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, a.2)) a.1))) := by
          classical
          have hterm : ∀ i ∈ s, Tendsto (fun d : ℝ => lamf * Tcut ϱ d lamf S.P 0
              (fun q => S.P.p q.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, q.2)) q.1) a) atTop
              (𝓝 (flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a +
                lamf * S.U a.2 * deriv (fun x => modeFun (k i) (A i) (B i) (x, a.2)) a.1)) :=
            fun i hi => (tendsto_Tcut_zero_modeFun_deriv ϱ hS hlam (hk i hi) (hA_odd i hi)
              (hB_even i hi) (hA_L2 i hi) (hB_L2 i hi) ha).1
          revert hterm
          refine Finset.induction_on s ?_ ?_
          · intro _; simp
          · intro b t hbt ih hterm
            have hb := hterm b (Finset.mem_insert_self b t)
            have ht := ih fun i hi => hterm i (Finset.mem_insert_of_mem hi)
            simpa [Finset.sum_insert hbt] using hb.add ht
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hderiv_Z a] at hsum_t
        refine hsum_t.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
        rw [hTcut_sum d hd a ha, Finset.mul_sum]
      have hdiff := (tendsto_Tcut_sub_zero ϱ hP hlam hSmall (mul_nonneg (by linarith) hSmall.M1_nonneg)
        hpZx_meas hpZx_bdd ha).const_mul lamf
      refine (h0.add hdiff).congr fun d => by ring
    refine (hcomp1.prodMk_nhds hcomp2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    exact (Vgraph_cut ϱ S.P hP d lamf hd hlam Z hZ_smooth hZ_ok a ha).symm
  -- Part 1: exact formula for `graphF ϱ none`
  have hpart1 : ∀ a : ℝ × ℝ, a.2 ∈ S.P.E →
      graphF ϱ none S.P lamf 0 (fun _ => 0) Z a =
        (∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
          lamf * (deltaT S.P lamf Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a -
            deltaT S.P lamf Z (fun q => S.P.p q.2) a * deriv (fun x => Z (x, a.2)) a.1) := by
    intro a ha
    have hlim : graphVel ϱ none S.P lamf Z a =
        (S.U a.2 + deltaT S.P lamf Z (fun q => S.P.p q.2) a,
         (∑ i ∈ s, flatL ϱ S.P lamf 0 (modeFun (k i) (A i) (B i)) a) +
           lamf * S.U a.2 * deriv (fun x => Z (x, a.2)) a.1 +
           lamf * deltaT S.P lamf Z (fun q => S.P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) :=
      (hvel_tend a ha).limUnder_eq
    unfold graphF graphRHS graphC graphA
    change (graphVel ϱ none S.P lamf Z a).2 + 0 -
      lamf * ((graphVel ϱ none S.P lamf Z a).1 + 0 * (a.2 + Z a) + 0) * deriv (fun x => Z (x, a.2)) a.1 = _
    rw [hlim]; ring
  refine ⟨hpart1, fun y hy => ?_⟩
  -- Part 2: `∫_0^{2π} graphF ϱ none = 0` via FTC on `nearPotential ϱ d` + DCT as `d → ∞`!
  -- First show `physScalar S.P lamf Z` is `C¹`, `(2π/lamf)`-periodic in `X`, and constant for `|Y| > 2*hi`
  have hθ_c1 : ContDiff ℝ 1 (graphScalar S.P Z) := by
    have hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.2) (Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ S.P.E)) := by
      have hZ1 : ContDiffOn ℝ 1 Z ((univ : Set ℝ) ×ˢ S.P.E) := by simpa [Z] using hSmall.bound1.1
      simpa only [Function.comp_def] using
        hZ1.comp contDiffOn_snd
          (fun a (ha : a ∈ Icc (0 : ℝ) 1 ×ˢ ((univ : Set ℝ) ×ˢ S.P.E)) => ha.2)
    have hsg := (scalar_of_graph S.P hP 0 1 zero_lt_one (fun _ _ => 0) (fun _ => Z) hreg
      (fun _ _ => hZ_ok) (fun s _ q _ => by simpa using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (Z q))).1
    have hcomp : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => graphScalar S.P Z z) univ := by
      simpa only [Function.comp_def, id_eq] using
        hsg.comp ((contDiffOn_const (c := (0 : ℝ))).prodMk contDiffOn_id)
          fun z _ => ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    exact contDiffOn_univ.mp hcomp
  have hphys_c1 : ContDiff ℝ 1 (physScalar S.P lamf Z) := by
    have hlin : ContDiff ℝ 1 (fun z : ℝ × ℝ => (lamf * z.1, z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => graphScalar S.P Z (lamf * z.1, z.2))
    simpa only [Function.comp_def] using hθ_c1.comp hlin
  have hphys_per : ∀ z : ℝ × ℝ, physScalar S.P lamf Z (z.1 + 2 * π / lamf, z.2) = physScalar S.P lamf Z z := fun z => by
    unfold physScalar graphScalar
    dsimp only
    have hx : lamf * (z.1 + 2 * π / lamf) = lamf * z.1 + 2 * π * 1 := by field_simp [hlam.ne']
    have hZ_eq : ∀ y : ℝ, Z (lamf * (z.1 + 2 * π / lamf), y) = Z (lamf * z.1, y) := fun y => by
      rw [hx]; exact hZ_per (lamf * z.1, y)
    have hcond : (∃ y ∈ S.P.E, y + Z (lamf * (z.1 + 2 * π / lamf), y) ≤ z.2) ↔
        (∃ y ∈ S.P.E, y + Z (lamf * z.1, y) ≤ z.2) := by
      constructor <;> rintro ⟨y, hy, hle⟩ <;> refine ⟨y, hy, ?_⟩
      · rwa [← hZ_eq y]
      · rwa [hZ_eq y]
    have hset : {y | y ∈ S.P.E ∧ y + Z (lamf * (z.1 + 2 * π / lamf), y) ≤ z.2} =
        {y | y ∈ S.P.E ∧ y + Z (lamf * z.1, y) ≤ z.2} := by
      ext y; simp only [mem_ofPred_eq, hZ_eq]
    by_cases h1 : (∃ y ∈ S.P.E, y + Z (lamf * z.1, y) ≤ z.2)
    · simp only [h1, hcond.mpr h1, ↓reduceIte, hset]
    · simp only [h1, mt hcond.mp h1, ↓reduceIte]
  have hphys_supp : ∀ z : ℝ × ℝ, 2 * S.P.hi < |z.2| → physScalar S.P lamf Z z = 0 := fun z hz => by
    unfold physScalar graphScalar
    dsimp only
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := WaveCosine.profile_E_eq_union hlo
    have hZ_bnd : ∀ y ∈ S.P.E, |Z (lamf * z.1, y)| ≤ S.P.lo / 4 := fun y hy =>
      (hSmall.bound0 (lamf * z.1, y) ⟨trivial, hy⟩).trans hSmall.small0
    rcases le_or_gt 0 z.2 with hz0 | hz0
    · rw [abs_of_nonneg hz0] at hz
      have hS_eq : {y | y ∈ S.P.E ∧ y + Z (lamf * z.1, y) ≤ z.2} = S.P.E := by
        ext y; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
        intro hy
        have h1 := (abs_le.mp (hZ_bnd y hy)).2
        have h2 := (hE_sub hy).2
        linarith
      have hne : ∃ y ∈ S.P.E, y + Z (lamf * z.1, y) ≤ z.2 := by
        refine ⟨S.P.hi, by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩, ?_⟩
        have h1 := (abs_le.mp (hZ_bnd S.P.hi (by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩))).2
        linarith
      have hsup : sSup S.P.E = S.P.hi := by
        apply le_antisymm
        · exact csSup_le ⟨S.P.hi, by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩⟩ fun y hy => (hE_sub hy).2
        · exact le_csSup ⟨S.P.hi, fun y hy => (hE_sub hy).2⟩ (by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩)
      simp only [hne, ↓reduceIte, hS_eq, hsup]
      exact WaveSaddle.strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (by linarith)])
    · rw [abs_of_neg hz0] at hz
      have hnot : ¬ ∃ y ∈ S.P.E, y + Z (lamf * z.1, y) ≤ z.2 := by
        rintro ⟨y, hy, hle⟩
        have h1 := (abs_le.mp (hZ_bnd y hy)).1
        have h2 := (hE_sub hy).1
        linarith
      simp only [hnot, ↓reduceIte]
      exact WaveSaddle.strip_b_eq_zero_of_abs_ge hP (by rw [abs_of_pos (by linarith)])
  have hphys_bdd : ∃ M : ℝ, (∀ z, |physScalar S.P lamf Z z| ≤ M) ∧
      (∀ z, ‖fderiv ℝ (physScalar S.P lamf Z) z‖ ≤ M) := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π / lamf) ×ˢ Icc (-(3 * S.P.hi)) (3 * S.P.hi)) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hphys_c1.continuous.continuousOn
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hphys_c1.continuous_fderiv one_ne_zero).continuousOn
    set M : ℝ := max (max M0 M1) 0
    have hshift : ∀ (n : ℤ) (z : ℝ × ℝ),
        physScalar S.P lamf Z (z.1 + (n : ℝ) * (2 * π / lamf), z.2) = physScalar S.P lamf Z z := by
      intro n
      induction n using Int.induction_on with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        have hrew : z.1 + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * π / lamf) =
            (z.1 + (k : ℝ) * (2 * π / lamf)) + 2 * π / lamf := by push_cast; ring
        rw [hrew, hphys_per (z.1 + (k : ℝ) * (2 * π / lamf), z.2)]
        simpa using ih z
      | pred k ih =>
        intro z
        have hrew : z.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π / lamf) + 2 * π / lamf =
            z.1 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π / lamf) := by push_cast; ring
        rw [← hphys_per (z.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π / lamf), z.2), hrew, ih]
    refine ⟨M, fun z => ?_, fun z => ?_⟩
    · by_cases hy3 : |z.2| ≤ 3 * S.P.hi
      · set T : ℝ := 2 * π / lamf
        have hT : 0 < T := by positivity
        set k : ℤ := ⌊z.1 / T⌋
        set x0 : ℝ := z.1 - (k : ℝ) * T
        have hx0 : x0 ∈ Icc 0 T := by
          have h1 := Int.floor_le (z.1 / T)
          have h2 := Int.lt_floor_add_one (z.1 / T)
          exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith, by have := (div_lt_iff₀ hT).mp h2; linarith⟩
        have hz_eq : physScalar S.P lamf Z z = physScalar S.P lamf Z (x0, z.2) := by
          have h1 := hshift k (x0, z.2)
          have hx1 : x0 + (k : ℝ) * T = z.1 := by dsimp only [x0]; ring
          rw [show (x0 + (k : ℝ) * (2 * π / lamf), z.2) = z from Prod.ext hx1 rfl] at h1
          exact h1
        rw [hz_eq]
        have h1 := hM0 (x0, z.2) ⟨hx0, abs_le.mp hy3⟩
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at hy3
        rw [hphys_supp z (by linarith [hlo, hlt]), abs_zero]
        exact le_max_right _ _
    · by_cases hy3 : |z.2| ≤ 3 * S.P.hi
      · set T : ℝ := 2 * π / lamf
        have hT : 0 < T := by positivity
        set k : ℤ := ⌊z.1 / T⌋
        set x0 : ℝ := z.1 - (k : ℝ) * T
        have hx0 : x0 ∈ Icc 0 T := by
          have h1 := Int.floor_le (z.1 / T)
          have h2 := Int.lt_floor_add_one (z.1 / T)
          exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith, by have := (div_lt_iff₀ hT).mp h2; linarith⟩
        have hfd_eq : fderiv ℝ (physScalar S.P lamf Z) z = fderiv ℝ (physScalar S.P lamf Z) (x0, z.2) := by
          have hfun : (fun w : ℝ × ℝ => physScalar S.P lamf Z (w + ((k : ℝ) * T, 0))) = physScalar S.P lamf Z :=
            funext fun w => by simpa [Prod.add_def, add_zero] using hshift k w
          have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := physScalar S.P lamf Z) (x := (x0, z.2)) ((k : ℝ) * T, 0)
          rw [hfun] at h1
          have hx1 : (x0, z.2) + ((k : ℝ) * T, 0) = z := by ext <;> simp [x0]
          rw [hx1] at h1; exact h1.symm
        rw [hfd_eq]
        exact (hM1 (x0, z.2) ⟨hx0, abs_le.mp hy3⟩).trans (le_trans (le_max_right _ _) (le_max_left _ _))
      · push Not at hy3
        have hopen : IsOpen {w : ℝ × ℝ | 2 * S.P.hi < |w.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
        have hev : physScalar S.P lamf Z =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds (by linarith [hlo, hlt] : 2 * S.P.hi < |z.2|)] with w hw
          exact hphys_supp w hw
        rw [hev.fderiv_eq, show (fun _ : ℝ × ℝ => (0 : ℝ)) = Function.const (ℝ × ℝ) (0 : ℝ) from rfl,
          fderiv_const, Pi.zero_apply, norm_zero]
        exact le_max_right _ _
  obtain ⟨Mphys, hMphys0, hMphys1⟩ := hphys_bdd
  -- Continuity of `x ↦ graphF ϱ (some d) ... (x, y)` for any `d > 0`
  have hcont_d : ∀ d : ℝ, 0 < d →
      Continuous (fun x => graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y)) := fun d hd => by
    have hKd_cont : Continuous (Kd ϱ d (physScalar S.P lamf Z)) := by
      have hf_eq : ∀ z, Kd ϱ d (physScalar S.P lamf Z) z =
          (-(∫ w : ℝ × ℝ, Gcut ϱ d w * (fderiv ℝ (physScalar S.P lamf Z) (z - w) (0, 1))),
           ∫ w : ℝ × ℝ, Gcut ϱ d w * (fderiv ℝ (physScalar S.P lamf Z) (z - w) (1, 0))) := fun z => by
        have h1 := NearPot.Kd_eq_integral_fderiv ϱ hd Mphys hphys_c1.continuous
          (hphys_c1.continuous_fderiv one_ne_zero) hMphys0 hMphys1
          (fun w => (hphys_c1.differentiable one_ne_zero w).hasFDerivAt) z
        rw [h1]
        refine Prod.ext ?_ ?_
        · have hchg := MeasureTheory.integral_sub_left_eq_self
            (fun w : ℝ × ℝ => Gcut ϱ d w * (fderiv ℝ (physScalar S.P lamf Z) (z - w) (0, 1))) volume z
          simpa [sub_sub_cancel] using congrArg Neg.neg hchg
        · have hchg := MeasureTheory.integral_sub_left_eq_self
            (fun w : ℝ × ℝ => Gcut ϱ d w * (fderiv ℝ (physScalar S.P lamf Z) (z - w) (1, 0))) volume z
          simpa [sub_sub_cancel] using hchg
      rw [show Kd ϱ d (physScalar S.P lamf Z) = _ from funext hf_eq]
      have hcomp_cont : ∀ v : ℝ × ℝ, Continuous (fun z : ℝ × ℝ =>
          ∫ w : ℝ × ℝ, Gcut ϱ d w * (fderiv ℝ (physScalar S.P lamf Z) (z - w) v)) := fun v => by
        refine MeasureTheory.continuous_of_dominated
          (bound := fun w => Gcut ϱ d w * (Mphys * ‖v‖)) ?_ ?_
          ((NearPot.Gcut_integrable ϱ hd).mul_const (Mphys * ‖v‖)) ?_
        · intro z
          exact (NearPot.Gcut_measurable ϱ d).aestronglyMeasurable.mul
            (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
              ((hphys_c1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        · intro z; refine Eventually.of_forall fun w => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d w)]
          refine mul_le_mul_of_nonneg_left ?_ (NearPot.Gcut_nonneg ϱ d w)
          calc |fderiv ℝ (physScalar S.P lamf Z) (z - w) v|
              = ‖fderiv ℝ (physScalar S.P lamf Z) (z - w) v‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (physScalar S.P lamf Z) (z - w)‖ * ‖v‖ := (fderiv ℝ _ _).le_opNorm v
            _ ≤ Mphys * ‖v‖ := mul_le_mul_of_nonneg_right (hMphys1 _) (norm_nonneg v)
        · refine Eventually.of_forall fun w => ?_
          exact continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            ((hphys_c1.continuous_fderiv one_ne_zero).comp (continuous_id.sub continuous_const)))
      exact (hcomp_cont (0, 1)).neg.prodMk (hcomp_cont (1, 0))
    have hZx_cont : Continuous (fun x : ℝ => deriv (fun t => Z (t, y)) x) := by
      have heq : (fun x : ℝ => deriv (fun t => Z (t, y)) x) =
          fun x => ∑ i ∈ s, ((k i : ℝ) * sin ((k i : ℝ) * x) * A i y + (k i : ℝ) * cos ((k i : ℝ) * x) * B i y) := by
        funext x; rw [hderiv_Z (x, y)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcos : HasDerivAt (fun t : ℝ => cos ((k i : ℝ) * t)) (-sin ((k i : ℝ) * x) * (k i : ℝ)) x := by
          have h1 := (Real.hasDerivAt_cos ((k i : ℝ) * x)).scomp x ((hasDerivAt_id x).const_mul (k i : ℝ))
          refine h1.congr_deriv ?_; ring
        have hsin : HasDerivAt (fun t : ℝ => sin ((k i : ℝ) * t)) (cos ((k i : ℝ) * x) * (k i : ℝ)) x := by
          have h1 := (Real.hasDerivAt_sin ((k i : ℝ) * x)).scomp x ((hasDerivAt_id x).const_mul (k i : ℝ))
          refine h1.congr_deriv ?_; ring
        have htot : HasDerivAt (fun t : ℝ => -(cos ((k i : ℝ) * t) * A i y) + sin ((k i : ℝ) * t) * B i y)
            (-(-sin ((k i : ℝ) * x) * (k i : ℝ) * A i y) + cos ((k i : ℝ) * x) * (k i : ℝ) * B i y) x :=
          ((hcos.mul_const (A i y)).neg).add (hsin.mul_const (B i y))
        rw [show (fun t => modeFun (k i) (A i) (B i) (t, y)) =
          fun t => -(cos ((k i : ℝ) * t) * A i y) + sin ((k i : ℝ) * t) * B i y from rfl, htot.deriv]; ring
      rw [heq]; fun_prop
    have hZ_cont_x : Continuous (fun x : ℝ => Z (x, y)) := by
      unfold Z modeFun; simp only; fun_prop
    have heq_f : (fun x : ℝ => graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y)) =
        fun x => (Kd ϱ d (physScalar S.P lamf Z) (x / lamf, y + Z (x, y))).2 -
          lamf * (Kd ϱ d (physScalar S.P lamf Z) (x / lamf, y + Z (x, y))).1 * deriv (fun t => Z (t, y)) x := by
      funext x
      unfold graphF graphRHS graphC graphA selfVel
      simp only [Prod.fst_zero, Prod.snd_zero]; ring
    rw [heq_f]
    have hpair : Continuous (fun x : ℝ => Kd ϱ d (physScalar S.P lamf Z) (x / lamf, y + Z (x, y))) :=
      hKd_cont.comp ((continuous_id.div_const lamf).prodMk (continuous_const.add hZ_cont_x))
    exact (continuous_snd.comp hpair).sub ((continuous_const.mul (continuous_fst.comp hpair)).mul hZx_cont)
  -- For every `d > 0`, `∫_0^{2π} graphF ϱ (some d) S.P lamf 0 0 Z (x, y) = 0` by FTC on `nearPotential`!
  have hint_d_zero : ∀ d : ℝ, 0 < d →
      ∫ x in (0 : ℝ)..(2 * π), graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y) = 0 := by
    intro d hd
    set Ψ : ℝ × ℝ → ℝ := nearPotential ϱ d (physScalar S.P lamf Z)
    have hΨ_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ Ψ z := fun z =>
      (NearPot.hasFDerivAt_nearPotential ϱ hd Mphys hphys_c1.continuous
        (hphys_c1.continuous_fderiv one_ne_zero) hMphys0 hMphys1
        (fun w => (hphys_c1.differentiable one_ne_zero w).hasFDerivAt) z).differentiableAt
    have hΨ_per : ∀ z : ℝ × ℝ, Ψ (z.1 + 2 * π / lamf, z.2) = Ψ z := fun z => by
      rw [show Ψ (z.1 + 2 * π / lamf, z.2) = ∫ w : ℝ × ℝ, Gcut ϱ d w * physScalar S.P lamf Z ((z.1 + 2 * π / lamf, z.2) - w)
            from NearPot.nearPotential_eq_sub ϱ d (physScalar S.P lamf Z) (z.1 + 2 * π / lamf, z.2),
          show Ψ z = ∫ w : ℝ × ℝ, Gcut ϱ d w * physScalar S.P lamf Z (z - w)
            from NearPot.nearPotential_eq_sub ϱ d (physScalar S.P lamf Z) z]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have h1 : (z.1 + 2 * π / lamf, z.2) - w = ((z - w).1 + 2 * π / lamf, (z - w).2) := by
        ext <;> simp; ring
      rw [h1, hphys_per]
    let g : ℝ → ℝ := fun x => lamf * Ψ (x / lamf, y + Z (x, y))
    have hg_der : ∀ x : ℝ, HasDerivAt g (graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y)) x := by
      intro x
      have hZx_der : HasDerivAt (fun t : ℝ => Z (t, y)) (deriv (fun t => Z (t, y)) x) x := by
        have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun t => modeFun (k i) (A i) (B i) (t, y)) x := fun i _ => by
          have heq : (fun t : ℝ => modeFun (k i) (A i) (B i) (t, y)) =
              fun t => -(cos ((k i : ℝ) * t) * A i y) + sin ((k i : ℝ) * t) * B i y := rfl
          rw [heq]; fun_prop
        have h1 : DifferentiableAt ℝ (fun t => Z (t, y)) x := by
          simpa [Z] using DifferentiableAt.fun_sum fun i hi => hdiff i hi
        exact h1.hasDerivAt
      have hcurve : HasDerivAt (fun t : ℝ => (t / lamf, y + Z (t, y)))
          (1 / lamf, deriv (fun t => Z (t, y)) x) x :=
        ((hasDerivAt_id x).div_const lamf).prodMk (hZx_der.const_add y)
      have hcomp := (hΨ_diff (x / lamf, y + Z (x, y))).hasFDerivAt.comp_hasDerivAt x hcurve
      have hmul := hcomp.const_mul lamf
      refine hmul.congr_deriv ?_
      have hvec : (1 / lamf, deriv (fun t => Z (t, y)) x) =
          (1 / lamf) • ((1 : ℝ), (0 : ℝ)) + (deriv (fun t => Z (t, y)) x) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul]
      unfold graphF graphRHS graphC graphA selfVel Kd
      simp only [smul_eq_mul, zero_mul, add_zero, Prod.fst_zero, Prod.snd_zero]
      field_simp [hlam.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg_der x)
      ((hcont_d d hd).intervalIntegrable 0 (2 * π))]
    dsimp only [g]
    have hZ2pi : Z (2 * π, y) = Z (0, y) := by simpa using hZ_per (0, y)
    rw [hZ2pi, zero_div, show 2 * π / lamf = 0 + 2 * π / lamf by ring,
      hΨ_per (0, y + Z (0, y))]
    ring
  -- Pass `∫_0^{2π} graphF ϱ (some d) = 0` to `d → ∞` via Dominated Convergence!
  -- Obtain uniform bound on `|graphF ϱ (some d) ... (x, y)|` for `d ≥ d₀`, `x ∈ [0, 2π]`
  obtain ⟨B1, hB1_nn, hB1⟩ := abs_Tcut_sub_zero_le_uniform ϱ hP hlam hSmall (by linarith : 0 ≤ Mp)
    hp_meas (fun p _ => hMp p.2) hy
  obtain ⟨B2, hB2_nn, hB2⟩ := abs_Tcut_sub_zero_le_uniform ϱ hP hlam hSmall
    (mul_nonneg (by linarith) hSmall.M1_nonneg) hpZx_meas hpZx_bdd hy
  have hmode_bdd : ∀ i ∈ s, ∃ Bi di : ℝ, 0 ≤ Bi ∧ 0 < di ∧ ∀ d : ℝ, di ≤ d → ∀ x : ℝ,
      |lamf * Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => modeFun (k i) (A i) (B i) (t, q.2)) q.1) (x, y)| ≤ Bi :=
    fun i hi => (tendsto_Tcut_zero_modeFun_deriv ϱ hS hlam (hk i hi) (hA_odd i hi) (hB_even i hi)
      (hA_L2 i hi) (hB_L2 i hi) (a := (0, y)) hy).2
  classical
  choose Bi di hBi_nn hdi_pos hBi using fun i : {i // i ∈ s} => hmode_bdd i.1 i.2
  have hflat0_tend : Tendsto (fun d : ℝ => (Kd ϱ d (fun w => S.P.b w.2) (0, y)).1) atTop (𝓝 (S.U y)) := by
    have h1 : Tendsto (fun d : ℝ => (Kd ϱ d (fun w => S.P.b w.2) (0, y)).1) atTop (𝓝 (stripU S.P y)) :=
      continuous_fst.continuousAt.tendsto.comp (fullVel_flat ϱ S.P hP (0, y))
    rwa [← hS.hU] at h1
  obtain ⟨dU, hdU⟩ := eventually_atTop.mp
    (hflat0_tend.eventually (Metric.ball_mem_nhds (S.U y) (show (0 : ℝ) < 1 by norm_num)))
  set d₀ : ℝ := max (max (6 * S.P.hi + 1) (max dU 1))
    (∑ i ∈ s, (if hi : i ∈ s then di ⟨i, hi⟩ else 0))
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by linarith [hlo, hlt] : 0 < 6 * S.P.hi + 1)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  set Bsum : ℝ := ∑ i ∈ s, (if hi : i ∈ s then Bi ⟨i, hi⟩ else 0)
  set Btot : ℝ := Bsum + lamf * B2 + lamf * ((|S.U y| + 1) + B1) * M1
  have hdom_d : ∀ d : ℝ, d₀ ≤ d → ∀ x : ℝ,
      |graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y)| ≤ Btot := fun d hd x => by
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
    have hd6 : 6 * S.P.hi < d := by
      have h1 : 6 * S.P.hi + 1 ≤ d₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hdU_le : dU ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hd)
    have hv := Vgraph_cut ϱ S.P hP d lamf hd_pos hlam Z hZ_smooth hZ_ok (x, y) hy
    unfold graphF graphRHS graphC graphA
    change |(graphVel ϱ (some d) S.P lamf Z (x, y)).2 + 0 -
      lamf * ((graphVel ϱ (some d) S.P lamf Z (x, y)).1 + 0 * (y + Z (x, y)) + 0) *
        deriv (fun t => Z (t, y)) x| ≤ Btot
    rw [hv]
    simp only [zero_mul, add_zero]
    -- Bound term 1: `lamf * Tcut Z (p * Z_x)`
    have hT2_le : |lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y)| ≤
        Bsum + lamf * B2 := by
      have hsplit : lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y) =
          (∑ i ∈ s, lamf * Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => modeFun (k i) (A i) (B i) (t, q.2)) q.1) (x, y)) +
          lamf * (Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y) -
                  Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y)) := by
        rw [← Finset.mul_sum, ← hTcut_sum d hd_pos (x, y) hy]; ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ i ∈ s, lamf * Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => modeFun (k i) (A i) (B i) (t, q.2)) q.1) (x, y)|
            ≤ ∑ i ∈ s, |lamf * Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2 * deriv (fun t => modeFun (k i) (A i) (B i) (t, q.2)) q.1) (x, y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ Bsum := Finset.sum_le_sum fun i hi => by
              simp only [hi, ↓reduceDIte]
              have hdi_le : di ⟨i, hi⟩ ≤ d := by
                have h1 : di ⟨i, hi⟩ ≤ ∑ j ∈ s, (if hj : j ∈ s then di ⟨j, hj⟩ else 0) := by
                  have := Finset.single_le_sum
                    (f := fun j => if hj : j ∈ s then di ⟨j, hj⟩ else 0)
                    (fun j hj => by simp only [hj, ↓reduceDIte]; exact (hdi_pos ⟨j, hj⟩).le) hi
                  simpa only [hi, ↓reduceDIte] using this
                exact h1.trans ((le_max_right _ _).trans hd)
              exact hBi ⟨i, hi⟩ d hdi_le x
      · rw [abs_mul, abs_of_pos hlam]
        exact mul_le_mul_of_nonneg_left (hB2 d hd6 x) hlam.le
    -- Bound term 2: `Tcut Z p`
    have hT1_le : |Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) (x, y)| ≤ (|S.U y| + 1) + B1 := by
      have hT0_eq : Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) (x, y) =
          (Kd ϱ d (fun w => S.P.b w.2) (0, y)).1 := by
        have hv0 := Vgraph_cut ϱ S.P hP d lamf hd_pos hlam (fun _ => 0)
          (fun m => ⟨0, CmLe_zero m le_rfl⟩)
          ⟨fun _ _ _ => by simp; linarith, fun _ _ _ _ _ _ => by simp; positivity⟩ (x, y) hy
        have hphys0 : physScalar S.P lamf 0 = fun w => S.P.b w.2 :=
          funext fun w => graphScalar_flat S.P hP (lamf * w.1, w.2)
        have h1 : Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) (x, y) =
            (Kd ϱ d (fun w => S.P.b w.2) (x / lamf, y)).1 := by
          have := congrArg Prod.fst hv0
          simpa [graphVel, selfVel, show (fun _ : ℝ × ℝ => (0 : ℝ)) = (0 : ℝ × ℝ → ℝ) from rfl, hphys0] using this.symm
        rw [h1]
        -- `Kd ϱ d (fun w => S.P.b w.2)` is translation-invariant in `x`!
        have hpot_shift : ∀ z : ℝ × ℝ, nearPotential ϱ d (fun w => S.P.b w.2) (z.1 + x / lamf, z.2) =
            nearPotential ϱ d (fun w => S.P.b w.2) z := fun z => by
          rw [show nearPotential ϱ d (fun w => S.P.b w.2) (z.1 + x / lamf, z.2) =
                ∫ w : ℝ × ℝ, Gcut ϱ d w * S.P.b (((z.1 + x / lamf, z.2) - w).2)
                from NearPot.nearPotential_eq_sub ϱ d (fun w => S.P.b w.2) (z.1 + x / lamf, z.2),
              show nearPotential ϱ d (fun w => S.P.b w.2) z =
                ∫ w : ℝ × ℝ, Gcut ϱ d w * S.P.b ((z - w).2)
                from NearPot.nearPotential_eq_sub ϱ d (fun w => S.P.b w.2) z]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          simp only [Prod.snd_sub]
        unfold Kd
        have hfd_shift := fderiv_comp_add_right (𝕜 := ℝ)
          (f := nearPotential ϱ d (fun w => S.P.b w.2)) (x := (0, y)) (x / lamf, 0)
        have hfun_eq : (fun z : ℝ × ℝ => nearPotential ϱ d (fun w => S.P.b w.2) (z + (x / lamf, 0))) =
            nearPotential ϱ d (fun w => S.P.b w.2) :=
          funext fun z => by simpa [Prod.add_def, add_zero] using hpot_shift z
        rw [hfun_eq] at hfd_shift
        have hpt : ((0 : ℝ), y) + (x / lamf, 0) = (x / lamf, y) := by ext <;> simp
        rw [hpt] at hfd_shift
        simp only [hfd_shift]
      have hU_le : |(Kd ϱ d (fun w => S.P.b w.2) (0, y)).1| ≤ |S.U y| + 1 := by
        have h1 := hdU d hdU_le
        rw [Real.dist_eq] at h1
        have h2 := abs_sub_abs_le_abs_sub (Kd ϱ d (fun w => S.P.b w.2) (0, y)).1 (S.U y)
        linarith
      have hsplit : Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) (x, y) =
          Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) (x, y) +
          (Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) (x, y) - Tcut ϱ d lamf S.P 0 (fun q => S.P.p q.2) (x, y)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hT0_eq]; exact hU_le
      · exact hB1 d hd6 x
    have hZx_le : |deriv (fun t => Z (t, y)) x| ≤ M1 := by
      have := hZx_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    calc |lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y) -
          lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) (x, y) * deriv (fun t => Z (t, y)) x|
        ≤ |lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2 * deriv (fun t => Z (t, q.2)) q.1) (x, y)| +
          |lamf * Tcut ϱ d lamf S.P Z (fun q => S.P.p q.2) (x, y) * deriv (fun t => Z (t, y)) x| := abs_sub _ _
      _ ≤ (Bsum + lamf * B2) + lamf * ((|S.U y| + 1) + B1) * M1 := by
          refine add_le_add hT2_le ?_
          rw [abs_mul, abs_mul, abs_of_pos hlam]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT1_le hlam.le) hZx_le (abs_nonneg _) (by positivity)
      _ = Btot := by ring
  -- Pointwise convergence `graphF ϱ (some d) (x, y) → graphF ϱ none (x, y)` for every `x`
  have hpt_tend : ∀ x : ℝ,
      Tendsto (fun d : ℝ => graphF ϱ (some d) S.P lamf 0 (fun _ => 0) Z (x, y)) atTop
        (𝓝 (graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y))) := fun x => by
    have hvt := hvel_tend (x, y) hy
    have hlim_eq : graphVel ϱ none S.P lamf Z (x, y) = _ := hvt.limUnder_eq
    have h1 := (continuous_snd.continuousAt.tendsto.comp hvt).sub
      (((continuous_fst.continuousAt.tendsto.comp hvt).const_mul lamf).mul_const (deriv (fun t => Z (t, y)) x))
    unfold graphF graphRHS graphC graphA
    change Tendsto (fun d : ℝ => (graphVel ϱ (some d) S.P lamf Z (x, y)).2 + 0 -
      lamf * ((graphVel ϱ (some d) S.P lamf Z (x, y)).1 + 0 * (y + Z (x, y)) + 0) * deriv (fun t => Z (t, y)) x)
      atTop (𝓝 ((graphVel ϱ none S.P lamf Z (x, y)).2 + 0 -
        lamf * ((graphVel ϱ none S.P lamf Z (x, y)).1 + 0 * (y + Z (x, y)) + 0) * deriv (fun t => Z (t, y)) x))
    simp only [zero_mul, add_zero]
    rwa [hlim_eq]
  -- Dominated convergence on `[0, 2π]`!
  have hseq_tend : Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..(2 * π),
      graphF ϱ (some (d₀ + (n : ℝ))) S.P lamf 0 (fun _ => 0) Z (x, y)) atTop
      (𝓝 (∫ x in (0 : ℝ)..(2 * π), graphF ϱ none S.P lamf 0 (fun _ => 0) Z (x, y))) := by
    have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
    simp_rw [intervalIntegral.integral_of_le h02pi]
    refine tendsto_integral_of_dominated_convergence (fun _ => Btot) ?_ integrableOn_const ?_ ?_
    · intro n
      exact (hcont_d (d₀ + (n : ℝ)) (by positivity)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs]
      exact hdom_d (d₀ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) x
    · refine Eventually.of_forall fun x => ?_
      exact (hpt_tend x).comp (tendsto_atTop_add_const_left atTop d₀ tendsto_natCast_atTop_atTop)
  have hzero_seq : (fun n : ℕ => ∫ x in (0 : ℝ)..(2 * π),
      graphF ϱ (some (d₀ + (n : ℝ))) S.P lamf 0 (fun _ => 0) Z (x, y)) = fun _ => (0 : ℝ) :=
    funext fun n => hint_d_zero (d₀ + (n : ℝ)) (by positivity)
  rw [hzero_seq] at hseq_tend
  exact tendsto_nhds_unique hseq_tend tendsto_const_nhds

/-! ### Section 2b: Trigonometric polynomial algebra (`IsTrigPolyX`) -/

/-- Definitionally identical to `SQG.TrigPolyX` in `Wave.lean`. -/
def IsTrigPolyX (n : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ → ℝ, ∀ q : ℝ × ℝ,
    f q = ∑ k ∈ Finset.range (n + 1), (a k q.2 * cos (k * q.1) + b k q.2 * sin (k * q.1))

lemma IsTrigPolyX.mono {n m : ℕ} (hnm : n ≤ m) {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) :
    IsTrigPolyX m f := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k y => if k ≤ n then a k y else 0, fun k y => if k ≤ n then b k y else 0, fun q => ?_⟩
  rw [hab q]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hkn]
  · intro k hk hnot
    have hkn : ¬k ≤ n := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [hkn]

lemma IsTrigPolyX.const_mul (c : ℝ) {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) :
    IsTrigPolyX n (fun q => c * f q) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k y => c * a k y, fun k y => c * b k y, fun q => ?_⟩
  dsimp only; rw [hab q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma IsTrigPolyX.add {n : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (hg : IsTrigPolyX n g) :
    IsTrigPolyX n (fun q => f q + g q) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  refine ⟨fun k y => a1 k y + a2 k y, fun k y => b1 k y + b2 k y, fun q => ?_⟩
  dsimp only; rw [h1 q, h2 q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma IsTrigPolyX.sub {n : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (hg : IsTrigPolyX n g) :
    IsTrigPolyX n (fun q => f q - g q) := by
  have hneg : IsTrigPolyX n (fun q => (-1 : ℝ) * g q) := hg.const_mul (-1)
  have h := hf.add hneg
  simpa [sub_eq_add_neg] using h

lemma IsTrigPolyX.zero (n : ℕ) : IsTrigPolyX n (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ => by simp⟩

lemma IsTrigPolyX.const_y (g : ℝ → ℝ) : IsTrigPolyX 0 (fun q => g q.2) :=
  ⟨fun _ y => g y, fun _ _ => 0, fun q => by simp⟩

lemma IsTrigPolyX.modeFun (k : ℕ) (A B : ℝ → ℝ) : IsTrigPolyX k (WaveMode.modeFun k A B) := by
  refine ⟨fun j y => if j = k then -A y else 0, fun j y => if j = k then B y else 0, fun q => ?_⟩
  rw [Finset.sum_eq_single k]
  · simp [WaveMode.modeFun]; ring
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

lemma IsTrigPolyX.sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, IsTrigPolyX n (f i)) :
    IsTrigPolyX n (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTrigPolyX.zero n
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsTrigPolyX.deriv_x {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) :
    IsTrigPolyX n (fun q => deriv (fun x => f (x, q.2)) q.1) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨fun k y => (k : ℝ) * b k y, fun k y => -((k : ℝ) * a k y), fun q => ?_⟩
  dsimp only
  have hrew : (fun x => f (x, q.2)) = fun x =>
      ∑ k ∈ Finset.range (n + 1), (a k q.2 * cos (k * x) + b k q.2 * sin (k * x)) :=
    funext fun x => hab (x, q.2)
  rw [hrew]
  have hder : HasDerivAt (fun x => ∑ k ∈ Finset.range (n + 1), (a k q.2 * cos (k * x) + b k q.2 * sin (k * x)))
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) * b k q.2 * cos (k * q.1) + -((k : ℝ) * a k q.2) * sin (k * q.1))) q.1 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hc : HasDerivAt (fun x : ℝ => cos ((k : ℝ) * x)) (-sin ((k : ℝ) * q.1) * (k : ℝ)) q.1 := by
      have h1 := (Real.hasDerivAt_cos ((k : ℝ) * q.1)).scomp q.1 ((hasDerivAt_id q.1).const_mul (k : ℝ))
      refine h1.congr_deriv ?_; ring
    have hs : HasDerivAt (fun x : ℝ => sin ((k : ℝ) * x)) (cos ((k : ℝ) * q.1) * (k : ℝ)) q.1 := by
      have h1 := (Real.hasDerivAt_sin ((k : ℝ) * q.1)).scomp q.1 ((hasDerivAt_id q.1).const_mul (k : ℝ))
      refine h1.congr_deriv ?_; ring
    refine ((hc.const_mul (a k q.2)).add (hs.const_mul (b k q.2))).congr_deriv ?_; ring
  exact hder.deriv

lemma IsTrigPolyX.mul {n m : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IsTrigPolyX n f) (hg : IsTrigPolyX m g) :
    IsTrigPolyX (n + m) (fun q => f q * g q) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  have hsingle : ∀ (j k : ℕ) (c1 d1 c2 d2 : ℝ → ℝ), j ≤ n → k ≤ m →
      IsTrigPolyX (n + m) (fun q =>
        (c1 q.2 * cos ((j : ℝ) * q.1) + d1 q.2 * sin ((j : ℝ) * q.1)) *
        (c2 q.2 * cos ((k : ℝ) * q.1) + d2 q.2 * sin ((k : ℝ) * q.1))) := by
    intro j k c1 d1 c2 d2 hjn hkm
    -- Product-to-sum identities: frequencies are `j + k` and `|j - k|` (both `≤ n + m`)!
    have hcos_mode : ∀ (r : ℕ) (w : ℝ → ℝ), r ≤ n + m → IsTrigPolyX (n + m) (fun q => w q.2 * cos ((r : ℝ) * q.1)) := by
      intro r w hr
      exact (IsTrigPolyX.mono hr (⟨fun i y => if i = r then w y else 0, fun _ _ => 0, fun q => by
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hir; simp [hir]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h⟩ : IsTrigPolyX r _))
    have hsin_mode : ∀ (r : ℕ) (w : ℝ → ℝ), r ≤ n + m → IsTrigPolyX (n + m) (fun q => w q.2 * sin ((r : ℝ) * q.1)) := by
      intro r w hr
      exact (IsTrigPolyX.mono hr (⟨fun _ _ => 0, fun i y => if i = r then w y else 0, fun q => by
        rw [Finset.sum_eq_single r]
        · simp
        · intro i _ hir; simp [hir]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h⟩ : IsTrigPolyX r _))
    set d : ℕ := if j ≤ k then k - j else j - k
    have hd_le : d ≤ n + m := by dsimp only [d]; split_ifs <;> omega
    have hjk_le : j + k ≤ n + m := by omega
    have hcc : ∀ x : ℝ, cos ((j : ℝ) * x) * cos ((k : ℝ) * x) =
        (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x) + (1 / 2 : ℝ) * cos ((d : ℝ) * x) := fun x => by
      have h1' : cos ((j : ℝ) * x + (k : ℝ) * x) + cos ((j : ℝ) * x - (k : ℝ) * x) =
          2 * (cos ((j : ℝ) * x) * cos ((k : ℝ) * x)) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hsum_arg : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
      have hdiff_cos : cos ((d : ℝ) * x) = cos ((j : ℝ) * x - (k : ℝ) * x) := by
        dsimp only [d]; split_ifs with hle
        · rw [Nat.cast_sub hle, sub_mul, ← Real.cos_neg]; congr 1; ring
        · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul]
      rw [hsum_arg, hdiff_cos]; linarith
    have hss : ∀ x : ℝ, sin ((j : ℝ) * x) * sin ((k : ℝ) * x) =
        (1 / 2 : ℝ) * cos ((d : ℝ) * x) - (1 / 2 : ℝ) * cos (((j + k : ℕ) : ℝ) * x) := fun x => by
      have h1' : cos ((j : ℝ) * x - (k : ℝ) * x) - cos ((j : ℝ) * x + (k : ℝ) * x) =
          2 * (sin ((j : ℝ) * x) * sin ((k : ℝ) * x)) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hsum_arg : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
      have hdiff_cos : cos ((d : ℝ) * x) = cos ((j : ℝ) * x - (k : ℝ) * x) := by
        dsimp only [d]; split_ifs with hle
        · rw [Nat.cast_sub hle, sub_mul, ← Real.cos_neg]; congr 1; ring
        · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul]
      rw [hsum_arg, hdiff_cos]; linarith
    set sgn : ℝ := if j ≤ k then -1 else 1
    have hsc : ∀ x : ℝ, sin ((j : ℝ) * x) * cos ((k : ℝ) * x) =
        (1 / 2 : ℝ) * sin (((j + k : ℕ) : ℝ) * x) + (1 / 2 : ℝ) * sgn * sin ((d : ℝ) * x) := fun x => by
      have h1' : sin ((j : ℝ) * x + (k : ℝ) * x) + sin ((j : ℝ) * x - (k : ℝ) * x) =
          2 * (sin ((j : ℝ) * x) * cos ((k : ℝ) * x)) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hsum_arg : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
      have hdiff_sin : sgn * sin ((d : ℝ) * x) = sin ((j : ℝ) * x - (k : ℝ) * x) := by
        dsimp only [d, sgn]; split_ifs with hle
        · rw [Nat.cast_sub hle, sub_mul, neg_one_mul, ← Real.sin_neg]; congr 1; ring
        · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul, one_mul]
      rw [hsum_arg, mul_assoc, hdiff_sin]; linarith
    have hcs : ∀ x : ℝ, cos ((j : ℝ) * x) * sin ((k : ℝ) * x) =
        (1 / 2 : ℝ) * sin (((j + k : ℕ) : ℝ) * x) - (1 / 2 : ℝ) * sgn * sin ((d : ℝ) * x) := fun x => by
      have h1' : sin ((j : ℝ) * x + (k : ℝ) * x) - sin ((j : ℝ) * x - (k : ℝ) * x) =
          2 * (cos ((j : ℝ) * x) * sin ((k : ℝ) * x)) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hsum_arg : ((j + k : ℕ) : ℝ) * x = (j : ℝ) * x + (k : ℝ) * x := by push_cast; ring
      have hdiff_sin : sgn * sin ((d : ℝ) * x) = sin ((j : ℝ) * x - (k : ℝ) * x) := by
        dsimp only [d, sgn]; split_ifs with hle
        · rw [Nat.cast_sub hle, sub_mul, neg_one_mul, ← Real.sin_neg]; congr 1; ring
        · push Not at hle; rw [Nat.cast_sub hle.le, sub_mul, one_mul]
      rw [hsum_arg, mul_assoc, hdiff_sin]; linarith
    have hexpand : (fun q : ℝ × ℝ =>
        (c1 q.2 * cos ((j : ℝ) * q.1) + d1 q.2 * sin ((j : ℝ) * q.1)) *
        (c2 q.2 * cos ((k : ℝ) * q.1) + d2 q.2 * sin ((k : ℝ) * q.1))) =
        fun q =>
          ((1 / 2 : ℝ) * (c1 q.2 * c2 q.2 - d1 q.2 * d2 q.2)) * cos (((j + k : ℕ) : ℝ) * q.1) +
          ((1 / 2 : ℝ) * (c1 q.2 * c2 q.2 + d1 q.2 * d2 q.2)) * cos ((d : ℝ) * q.1) +
          ((1 / 2 : ℝ) * (d1 q.2 * c2 q.2 + c1 q.2 * d2 q.2)) * sin (((j + k : ℕ) : ℝ) * q.1) +
          ((1 / 2 : ℝ) * sgn * (d1 q.2 * c2 q.2 - c1 q.2 * d2 q.2)) * sin ((d : ℝ) * q.1) := by
      funext q
      have h1' := hcc q.1; have h2' := hss q.1; have h3' := hsc q.1; have h4' := hcs q.1
      linear_combination (c1 q.2 * c2 q.2) * h1' + (d1 q.2 * d2 q.2) * h2' +
        (d1 q.2 * c2 q.2) * h3' + (c1 q.2 * d2 q.2) * h4'
    rw [hexpand]
    exact (((hcos_mode (j + k) (fun y => (1 / 2 : ℝ) * (c1 y * c2 y - d1 y * d2 y)) hjk_le).add
      (hcos_mode d (fun y => (1 / 2 : ℝ) * (c1 y * c2 y + d1 y * d2 y)) hd_le)).add
      (hsin_mode (j + k) (fun y => (1 / 2 : ℝ) * (d1 y * c2 y + c1 y * d2 y)) hjk_le)).add
      (hsin_mode d (fun y => (1 / 2 : ℝ) * sgn * (d1 y * c2 y - c1 y * d2 y)) hd_le)
  have heq : (fun q => f q * g q) = fun q =>
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (a1 j q.2 * cos ((j : ℝ) * q.1) + b1 j q.2 * sin ((j : ℝ) * q.1)) *
        (a2 k q.2 * cos ((k : ℝ) * q.1) + b2 k q.2 * sin ((k : ℝ) * q.1)) := by
    funext q; rw [h1 q, h2 q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [heq]
  exact IsTrigPolyX.sum _ (n + m) _ fun j hj =>
    IsTrigPolyX.sum _ (n + m) _ fun k hk =>
      hsingle j k (a1 j) (b1 j) (a2 k) (b2 k)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end SQG.WaveStripTaylor
