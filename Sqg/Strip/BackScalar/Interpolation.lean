/-
Elementary 1D and 2D Landau–Kolmogorov `C^m` interpolation, and joint-continuity bootstrapping
from `C⁰_{t,p}` + uniform spatial `C^{m+1}` bounds.

Imports only `Mathlib` (keeps `.trace` tiny and independent of all project files).
Zero `sorry`, strictly standard Lean axioms.
-/
import Mathlib

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: 1D local Taylor / Landau–Kolmogorov interpolation -/

/-- Elementary 1D local bound: if `g : ℝ → ℝ` is `C²`, `|g x| ≤ M₀`, `|g (x + h)| ≤ M₀`,
and `|g'' s| ≤ M₂` on `[x, x + h]` (`h > 0`), then `|g' x| ≤ 2 M₀ / h + h M₂`. -/
lemma abs_deriv_le_of_local_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {x h M₀ M₂ : ℝ}
    (hh : 0 < h) (hM₂ : 0 ≤ M₂)
    (h0x : |g x| ≤ M₀) (h0xh : |g (x + h)| ≤ M₀)
    (h2 : ∀ s ∈ Icc x (x + h), |deriv (deriv g) s| ≤ M₂) :
    |deriv g x| ≤ 2 * M₀ / h + h * M₂ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hg'_diff : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by simp)
  have hg'_cont : Continuous (deriv g) := hg'_diff.continuous
  have hftc : ∫ s in x..(x + h), deriv g s = g (x + h) - g x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (hg1.differentiable (by simp) s).hasDerivAt)
      (hg'_cont.intervalIntegrable x (x + h))
  have hrem : g (x + h) - g x - h * deriv g x =
      ∫ s in x..(x + h), (deriv g s - deriv g x) := by
    rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable x (x + h))
      (intervalIntegrable_const), hftc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hlip : ∀ s ∈ Icc x (x + h), |deriv g s - deriv g x| ≤ M₂ * h := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Icc x (x + h))
      (C := M₂) (fun z _ => hg'_diff z)
      (fun z hz => by simpa [Real.norm_eq_abs] using h2 z hz) (convex_Icc x (x + h))
      ⟨le_rfl, by linarith⟩ hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM₂)
  have hrem_bd : |g (x + h) - g x - h * deriv g x| ≤ h * (M₂ * h) := by
    rw [hrem, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
      (C := M₂ * h) (f := fun s => deriv g s - deriv g x) fun s hs => by
        rw [uIoc_of_le (by linarith : x ≤ x + h)] at hs
        simpa [Real.norm_eq_abs] using hlip s ⟨hs.1.le, hs.2⟩
    simpa [abs_of_pos hh, mul_comm] using hle
  have hhd : h * |deriv g x| ≤ 2 * M₀ + h * (M₂ * h) := by
    have htri : |h * deriv g x| ≤ |g (x + h) - g x| + |g (x + h) - g x - h * deriv g x| := by
      have h1 := abs_sub (g (x + h) - g x) (g (x + h) - g x - h * deriv g x)
      have heq : (g (x + h) - g x) - (g (x + h) - g x - h * deriv g x) = h * deriv g x := by ring
      rwa [heq] at h1
    have hdiff : |g (x + h) - g x| ≤ 2 * M₀ := by
      calc |g (x + h) - g x| ≤ |g (x + h)| + |g x| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add h0xh h0x
        _ = 2 * M₀ := by ring
    rw [abs_mul, abs_of_pos hh] at htri
    linarith
  rw [← mul_le_mul_iff_right₀ hh]
  calc h * |deriv g x| ≤ 2 * M₀ + h * (M₂ * h) := hhd
    _ = h * (2 * M₀ / h + h * M₂) := by field_simp [hh.ne']

/-- Global 1D multiplicative Landau–Kolmogorov inequality:
`|g'(x)| ≤ 3 * √(M₀ * M₂)` when `|g| ≤ M₀` and `|g''| ≤ M₂`. -/
lemma abs_deriv_le_three_sqrt {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {M₀ M₂ : ℝ}
    (hM₀ : 0 < M₀) (hM₂ : 0 < M₂)
    (h0 : ∀ y, |g y| ≤ M₀) (h2 : ∀ y, |deriv (deriv g) y| ≤ M₂) (x : ℝ) :
    |deriv g x| ≤ 3 * √(M₀ * M₂) := by
  let h : ℝ := √(2 * M₀ / M₂)
  have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hle := abs_deriv_le_of_local_bound hg hh hM₂.le (h0 x) (h0 (x + h)) (fun s _ => h2 s)
  have hsq : h ^ 2 = 2 * M₀ / M₂ := Real.sq_sqrt (by positivity)
  have hval : 2 * M₀ / h + h * M₂ = 2 * √(2 * M₀ * M₂) := by
    have h1 : 2 * M₀ / h = h * M₂ := by
      rw [div_eq_iff hh.ne']
      have : h * M₂ * h = h ^ 2 * M₂ := by ring
      rw [this, hsq]
      field_simp [hM₂.ne']
    have h2' : h * M₂ = √(2 * M₀ * M₂) := by
      have : h * M₂ = √(2 * M₀ / M₂) * √(M₂ ^ 2) := by
        rw [Real.sqrt_sq hM₂.le]
      rw [this, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hM₂.ne']
    linarith
  have hsqrt2 : 2 * √(2 * M₀ * M₂) ≤ 3 * √(M₀ * M₂) := by
    have h1 : √(2 * M₀ * M₂) = √2 * √(M₀ * M₂) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [h1]
    have h2 : 2 * √2 ≤ 3 := by
      have : (2 * √2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg (M₀ * M₂)]
  linarith

/-- Discrete convexity lemma: if `y : ℕ → ℝ` satisfies `2 * y k ≤ y (k - 1) + y (k + 1)`
for all `1 ≤ k < N`, then `y r ≤ (1 - r / N) * y 0 + (r / N) * y N` for all `r ≤ N`. -/
lemma discrete_convex_le {N : ℕ} (hN : 1 ≤ N) {y : ℕ → ℝ}
    (hconv : ∀ k, 1 ≤ k → k < N → 2 * y k ≤ y (k - 1) + y (k + 1)) :
    ∀ r ≤ N, y r ≤ (1 - (r : ℝ) / N) * y 0 + ((r : ℝ) / N) * y N := by
  let z : ℕ → ℝ := fun k => y k - ((1 - (k : ℝ) / N) * y 0 + ((k : ℝ) / N) * y N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hz0 : z 0 = 0 := by simp [z]
  have hzN : z N = 0 := by
    dsimp only [z]; rw [div_self hNpos.ne']; ring
  have hz_conv : ∀ k, 1 ≤ k → k < N → 2 * z k ≤ z (k - 1) + z (k + 1) := by
    intro k hk1 hkN
    have hc := hconv k hk1 hkN
    have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
    have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add k 1
    dsimp only [z]
    rw [hcast1, hcast2]
    have hlin : 2 * ((1 - (k : ℝ) / N) * y 0 + ((k : ℝ) / N) * y N) =
        ((1 - ((k : ℝ) - 1) / N) * y 0 + (((k : ℝ) - 1) / N) * y N) +
        ((1 - ((k : ℝ) + 1) / N) * y 0 + (((k : ℝ) + 1) / N) * y N) := by
      field_simp [hNpos.ne']; ring
    linarith
  have hz_le : ∀ r ≤ N, z r ≤ 0 := by
    intro r hr
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    obtain ⟨m, hm_mem, hm_max⟩ := (Finset.range (N + 1)).exists_max_image z hne
    set M := z m
    classical
    have hex : ∃ k, k ≤ N ∧ z k = M := ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem), rfl⟩
    let k₀ := Nat.find hex
    have hk₀_le : k₀ ≤ N := (Nat.find_spec hex).1
    have hk₀_eq : z k₀ = M := (Nat.find_spec hex).2
    have hM_le0 : M ≤ 0 := by
      by_cases h0 : k₀ = 0
      · rw [← hk₀_eq, h0, hz0]
      · by_cases hN' : k₀ = N
        · rw [← hk₀_eq, hN', hzN]
        · have hk1 : 1 ≤ k₀ := by omega
          have hkN : k₀ < N := by omega
          have hprev_lt : z (k₀ - 1) < M := by
            have hle : z (k₀ - 1) ≤ M := hm_max (k₀ - 1) (Finset.mem_range.mpr (by omega))
            have hne' : z (k₀ - 1) ≠ M := fun heq =>
              Nat.find_min hex (show k₀ - 1 < k₀ by omega) ⟨by omega, heq⟩
            exact lt_of_le_of_ne hle hne'
          have hnext_le : z (k₀ + 1) ≤ M := hm_max (k₀ + 1) (Finset.mem_range.mpr (by omega))
          have hcontra := hz_conv k₀ hk1 hkN
          linarith
    exact (hm_max r (Finset.mem_range.mpr (by omega))).trans hM_le0
  intro r hr
  have := hz_le r hr
  dsimp only [z] at this
  linarith

/-- 1D higher-order Landau–Kolmogorov interpolation:
for `N ≥ 1`, `r ≤ N`, `ContDiff ℝ N g`, `0 < M₀ ≤ M_N`, `|g| ≤ M₀`, `∀ k ≤ N, |g^{(k)}| ≤ M_N`,
we have `|g^{(r)}(x)| ≤ 3 ^ (r * (N - r)) * M₀ ^ (1 - r / N) * M_N ^ (r / N)`. -/
theorem abs_iteratedDeriv_interp {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} (hg : ContDiff ℝ N g)
    {M₀ M_N : ℝ} (hM₀ : 0 < M₀) (hMN : M₀ ≤ M_N)
    (h0 : ∀ y, |g y| ≤ M₀) (hAll : ∀ k ≤ N, ∀ y, |iteratedDeriv k g y| ≤ M_N)
    {r : ℕ} (hr : r ≤ N) (x : ℝ) :
    |iteratedDeriv r g x| ≤
      (3 : ℝ) ^ (r * (N - r)) * M₀ ^ (1 - (r : ℝ) / N) * M_N ^ ((r : ℝ) / N) := by
  have hMN_pos : 0 < M_N := lt_of_lt_of_le hM₀ hMN
  let S : ℕ → ℝ := fun k => max M₀ (sSup (range fun y => |iteratedDeriv k g y|))
  have hbdd : ∀ k ≤ N, BddAbove (range fun y => |iteratedDeriv k g y|) := fun k hk =>
    ⟨M_N, by rintro _ ⟨y, rfl⟩; exact hAll k hk y⟩
  have hS_pos : ∀ k, 0 < S k := fun k => lt_of_lt_of_le hM₀ (le_max_left _ _)
  have hS_ge : ∀ k ≤ N, ∀ y, |iteratedDeriv k g y| ≤ S k := fun k hk y =>
    (le_csSup (hbdd k hk) ⟨y, rfl⟩).trans (le_max_right _ _)
  have hS0 : S 0 = M₀ := by
    dsimp only [S]
    refine max_eq_left ?_
    exact csSup_le ⟨|g 0|, 0, rfl⟩ (by rintro _ ⟨y, rfl⟩; simpa using h0 y)
  have hSN : S N ≤ M_N := by
    dsimp only [S]
    exact max_le hMN (csSup_le ⟨|iteratedDeriv N g 0|, 0, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact hAll N le_rfl y))
  have hS_mul : ∀ k, 1 ≤ k → k < N → S k ≤ 3 * √(S (k - 1) * S (k + 1)) := by
    intro k hk1 hkN
    have hM0_le : M₀ ≤ 3 * √(S (k - 1) * S (k + 1)) := by
      have h1 : M₀ ≤ √(S (k - 1) * S (k + 1)) := by
        rw [← Real.sqrt_sq hM₀.le]
        exact Real.sqrt_le_sqrt (by
          have ha : M₀ ≤ S (k - 1) := le_max_left _ _
          have hb : M₀ ≤ S (k + 1) := le_max_left _ _
          nlinarith)
      linarith
    have hsup_le : sSup (range fun y => |iteratedDeriv k g y|) ≤ 3 * √(S (k - 1) * S (k + 1)) := by
      refine csSup_le ⟨|iteratedDeriv k g 0|, 0, rfl⟩ ?_
      rintro _ ⟨y, rfl⟩
      have hcd : ContDiff ℝ 2 (iteratedDeriv (k - 1) g) := by
        have hiter : ContDiff ℝ 2 (iteratedFDeriv ℝ (k - 1) g) := by
          have hcast : ((N : ℕ) : WithTop ℕ∞) ≥ ((k - 1 : ℕ) : WithTop ℕ∞) + (2 : ℕ) := by
            exact_mod_cast (show (k - 1) + 2 ≤ N by omega)
          exact (hg.of_le hcast).iteratedFDeriv_right (by norm_cast; omega)
        have heq : iteratedDeriv (k - 1) g =
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k - 1) => ℝ) ℝ fun _ => 1) ∘
              iteratedFDeriv ℝ (k - 1) g := by
          funext t; simp [iteratedDeriv_eq_iteratedFDeriv]
        rw [heq]
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k - 1) => ℝ) ℝ fun _ => 1).contDiff.comp hiter
      have hderiv1 : deriv (iteratedDeriv (k - 1) g) = iteratedDeriv k g := by
        rw [← iteratedDeriv_succ, Nat.sub_add_cancel hk1]
      have hderiv2 : deriv (deriv (iteratedDeriv (k - 1) g)) = iteratedDeriv (k + 1) g := by
        rw [hderiv1, ← iteratedDeriv_succ]
      have h3 := abs_deriv_le_three_sqrt hcd (hS_pos (k - 1)) (hS_pos (k + 1))
        (hS_ge (k - 1) (by omega)) (fun z => by rw [hderiv2]; exact hS_ge (k + 1) (by omega) z) y
      rwa [hderiv1] at h3
    exact max_le hM0_le hsup_le
  let y : ℕ → ℝ := fun k => log (S k) + log 3 * (k : ℝ) ^ 2
  have hy_conv : ∀ k, 1 ≤ k → k < N → 2 * y k ≤ y (k - 1) + y (k + 1) := by
    intro k hk1 hkN
    have h1 := hS_mul k hk1 hkN
    have hlog := Real.log_le_log (hS_pos k) h1
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (mul_pos (hS_pos _) (hS_pos _))).ne',
      Real.log_sqrt (mul_pos (hS_pos _) (hS_pos _)).le,
      Real.log_mul (hS_pos _).ne' (hS_pos _).ne'] at hlog
    have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk1
    have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add k 1
    dsimp only [y]
    rw [hcast1, hcast2]
    linarith
  have hconv := discrete_convex_le hN hy_conv r hr
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_bound : log (S r) ≤
      ((r * (N - r) : ℕ) : ℝ) * log 3 + (1 - (r : ℝ) / N) * log M₀ + ((r : ℝ) / N) * log M_N := by
    have hSN_log : log (S N) ≤ log M_N := Real.log_le_log (hS_pos N) hSN
    have hcoeff_nn : 0 ≤ (r : ℝ) / N := div_nonneg (Nat.cast_nonneg r) hNpos.le
    have hmul_SN : ((r : ℝ) / N) * log (S N) ≤ ((r : ℝ) / N) * log M_N :=
      mul_le_mul_of_nonneg_left hSN_log hcoeff_nn
    have hsub : ((r * (N - r) : ℕ) : ℝ) = (r : ℝ) * (N : ℝ) - (r : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub hr]; ring
    dsimp only [y] at hconv
    rw [hS0, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hconv
    have hquad : ((r : ℝ) / N) * (log 3 * (N : ℝ) ^ 2) - log 3 * (r : ℝ) ^ 2 =
        ((r * (N - r) : ℕ) : ℝ) * log 3 := by
      rw [hsub]; field_simp [hNpos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_bound
  have hrpow0 : exp ((1 - (r : ℝ) / N) * log M₀) = M₀ ^ (1 - (r : ℝ) / N) := by
    rw [Real.rpow_def_of_pos hM₀, mul_comm]
  have hrpowN : exp (((r : ℝ) / N) * log M_N) = M_N ^ ((r : ℝ) / N) := by
    rw [Real.rpow_def_of_pos hMN_pos, mul_comm]
  rw [Real.exp_log (hS_pos r), Real.exp_add, Real.exp_add,
    Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3), hrpow0, hrpowN] at hexp
  exact (hS_ge r hr x).trans hexp

/-! ### Part 2: Partial-derivative reduction on `ℝ × ℝ` -/

/-- Directional partial derivatives on `ℝ × ℝ`. -/
def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)
def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

lemma partialX_eq_deriv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialX f p = deriv (fun x => f (x, p.2)) p.1 := by
  have hline : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv.symm

lemma partialY_eq_deriv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialY f p = deriv (fun y => f (p.1, y)) p.2 := by
  have hline : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv.symm

lemma contDiff_partialX {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (partialX f) :=
  (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hf.fderiv_right (by norm_cast))

lemma contDiff_partialY {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (partialY f) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right (by norm_cast))

lemma partialX_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    partialX (fun z => f z - g z) p = partialX f p - partialX g p := by
  unfold partialX
  change fderiv ℝ (f - g) p (1, 0) = _
  rw [fderiv_sub hf hg]
  rfl

lemma partialY_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    partialY (fun z => f z - g z) p = partialY f p - partialY g p := by
  unfold partialY
  change fderiv ℝ (f - g) p (0, 1) = _
  rw [fderiv_sub hf hg]
  rfl

lemma norm_iteratedFDeriv_partialX_le {n k : ℕ} (hk : k ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (partialX f) p‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f p‖ := by
  let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul]
    calc ‖T (1, 0)‖ ≤ ‖T‖ * ‖((1 : ℝ), (0 : ℝ))‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [Prod.norm_def]
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  have hcomp := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f) (hfd.contDiffAt (x := p))
    (show (k : WithTop ℕ∞) ≤ n by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) p‖ ≤ _
  calc ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) p‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) p‖ := hcomp
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ f) p‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (k + 1) f p‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

lemma norm_iteratedFDeriv_partialY_le {n k : ℕ} (hk : k ≤ n) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (partialY f) p‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f p‖ := by
  let L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    rw [one_mul]
    calc ‖T (0, 1)‖ ≤ ‖T‖ * ‖((0 : ℝ), (1 : ℝ))‖ := T.le_opNorm _
      _ = ‖T‖ := by simp [Prod.norm_def]
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  have hcomp := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f) (hfd.contDiffAt (x := p))
    (show (k : WithTop ℕ∞) ≤ n by exact_mod_cast hk)
  change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) p‖ ≤ _
  calc ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) p‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) p‖ := hcomp
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ f) p‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (k + 1) f p‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

/-- `iteratedFDeriv ℝ (n + 1) f p v` decomposes linearly in terms of `partialX f` and `partialY f`. -/
lemma iteratedFDeriv_succ_apply_eq_partials {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (p : ℝ × ℝ) (v : Fin (n + 1) → ℝ × ℝ) :
    iteratedFDeriv ℝ (n + 1) f p v =
      (v (Fin.last n)).1 * iteratedFDeriv ℝ n (partialX f) p (Fin.init v) +
      (v (Fin.last n)).2 * iteratedFDeriv ℝ n (partialY f) p (Fin.init v) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  have hright : iteratedFDeriv ℝ (n + 1) f p v =
      iteratedFDeriv ℝ n (fderiv ℝ f) p (Fin.init v) (v (Fin.last n)) :=
    iteratedFDeriv_succ_apply_right v
  rw [hright]
  have hv : v (Fin.last n) = (v (Fin.last n)).1 • ((1 : ℝ), (0 : ℝ)) +
      (v (Fin.last n)).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let LX : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let LY : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have hX := LX.iteratedFDeriv_comp_left (f := fderiv ℝ f) (hfd.contDiffAt (x := p))
    (i := n) (show (n : WithTop ℕ∞) ≤ n from le_rfl)
  have hY := LY.iteratedFDeriv_comp_left (f := fderiv ℝ f) (hfd.contDiffAt (x := p))
    (i := n) (show (n : WithTop ℕ∞) ≤ n from le_rfl)
  have heqX : iteratedFDeriv ℝ n (partialX f) p (Fin.init v) =
      iteratedFDeriv ℝ n (fderiv ℝ f) p (Fin.init v) (1, 0) :=
    congrFun (congrArg DFunLike.coe hX) (Fin.init v)
  have heqY : iteratedFDeriv ℝ n (partialY f) p (Fin.init v) =
      iteratedFDeriv ℝ n (fderiv ℝ f) p (Fin.init v) (0, 1) :=
    congrFun (congrArg DFunLike.coe hY) (Fin.init v)
  rw [heqX, heqY]

/-- `‖iteratedFDeriv ℝ (n + 1) f p‖ ≤ ‖iteratedFDeriv ℝ n (partialX f) p‖ + ‖iteratedFDeriv ℝ n (partialY f) p‖`. -/
lemma norm_iteratedFDeriv_succ_le_partials {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ (n + 1) f p‖ ≤
      ‖iteratedFDeriv ℝ n (partialX f) p‖ + ‖iteratedFDeriv ℝ n (partialY f) p‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_succ_apply_eq_partials hf p v]
  have hv1 : |(v (Fin.last n)).1| ≤ ‖v (Fin.last n)‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (v (Fin.last n))
  have hv2 : |(v (Fin.last n)).2| ≤ ‖v (Fin.last n)‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (v (Fin.last n))
  have hprod : (∏ i : Fin n, ‖Fin.init v i‖) * ‖v (Fin.last n)‖ = ∏ i : Fin (n + 1), ‖v i‖ := by
    rw [Fin.prod_univ_castSucc]; rfl
  have h1 : ‖(v (Fin.last n)).1 * iteratedFDeriv ℝ n (partialX f) p (Fin.init v)‖ ≤
      ‖iteratedFDeriv ℝ n (partialX f) p‖ * ∏ i : Fin (n + 1), ‖v i‖ := by
    rw [norm_mul, Real.norm_eq_abs, ← hprod]
    calc |(v (Fin.last n)).1| * ‖iteratedFDeriv ℝ n (partialX f) p (Fin.init v)‖
        ≤ ‖v (Fin.last n)‖ * (‖iteratedFDeriv ℝ n (partialX f) p‖ * ∏ i : Fin n, ‖Fin.init v i‖) :=
          mul_le_mul hv1 ((iteratedFDeriv ℝ n (partialX f) p).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ n (partialX f) p‖ * ((∏ i : Fin n, ‖Fin.init v i‖) * ‖v (Fin.last n)‖) := by ring
  have h2 : ‖(v (Fin.last n)).2 * iteratedFDeriv ℝ n (partialY f) p (Fin.init v)‖ ≤
      ‖iteratedFDeriv ℝ n (partialY f) p‖ * ∏ i : Fin (n + 1), ‖v i‖ := by
    rw [norm_mul, Real.norm_eq_abs, ← hprod]
    calc |(v (Fin.last n)).2| * ‖iteratedFDeriv ℝ n (partialY f) p (Fin.init v)‖
        ≤ ‖v (Fin.last n)‖ * (‖iteratedFDeriv ℝ n (partialY f) p‖ * ∏ i : Fin n, ‖Fin.init v i‖) :=
          mul_le_mul hv2 ((iteratedFDeriv ℝ n (partialY f) p).le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ n (partialY f) p‖ * ((∏ i : Fin n, ‖Fin.init v i‖) * ‖v (Fin.last n)‖) := by ring
  calc ‖(v (Fin.last n)).1 * iteratedFDeriv ℝ n (partialX f) p (Fin.init v) +
        (v (Fin.last n)).2 * iteratedFDeriv ℝ n (partialY f) p (Fin.init v)‖
      ≤ ‖(v (Fin.last n)).1 * iteratedFDeriv ℝ n (partialX f) p (Fin.init v)‖ +
        ‖(v (Fin.last n)).2 * iteratedFDeriv ℝ n (partialY f) p (Fin.init v)‖ := norm_add_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n (partialX f) p‖ * ∏ i : Fin (n + 1), ‖v i‖ +
        ‖iteratedFDeriv ℝ n (partialY f) p‖ * ∏ i : Fin (n + 1), ‖v i‖ := add_le_add h1 h2
    _ = (‖iteratedFDeriv ℝ n (partialX f) p‖ + ‖iteratedFDeriv ℝ n (partialY f) p‖) *
        ∏ i : Fin (n + 1), ‖v i‖ := by ring

/-- 1D slice derivative bound from 2D `iteratedFDeriv`. -/
lemma abs_iteratedDeriv_slice_x_le {N k : ℕ} (hk : k ≤ N) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ N f) (y x : ℝ) :
    |iteratedDeriv k (fun t => f (t, y)) x| ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ := by
  let L : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inl ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    simp [L, Prod.norm_def]
  have hslice : (fun t : ℝ => f (t, y)) = (fun z : ℝ × ℝ => f (z + (0, y))) ∘ L := by
    funext t; simp [L]
  have hf_shift : ContDiff ℝ N (fun z : ℝ × ℝ => f (z + (0, y))) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hslice,
    L.iteratedFDeriv_comp_right (hf_shift.of_le (by exact_mod_cast hk)) x le_rfl]
  have hshift_eq : iteratedFDeriv ℝ k (fun z : ℝ × ℝ => f (z + (0, y))) (L x) =
      iteratedFDeriv ℝ k f (x, y) := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) (n := k) ((0 : ℝ), y) (L x)
    simpa [L] using h
  rw [hshift_eq]
  calc ‖(iteratedFDeriv ℝ k f (x, y)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (x, y)‖ * ‖L‖ ^ k := by simp
    _ ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k f (x, y)‖ := mul_one _

lemma abs_iteratedDeriv_slice_y_le {N k : ℕ} (hk : k ≤ N) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ N f) (x y : ℝ) :
    |iteratedDeriv k (fun t => f (x, t)) y| ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ := by
  let L : ℝ →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => by
    simp [L, Prod.norm_def]
  have hslice : (fun t : ℝ => f (x, t)) = (fun z : ℝ × ℝ => f (z + (x, 0))) ∘ L := by
    funext t; simp [L]
  have hf_shift : ContDiff ℝ N (fun z : ℝ × ℝ => f (z + (x, 0))) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hslice,
    L.iteratedFDeriv_comp_right (hf_shift.of_le (by exact_mod_cast hk)) y le_rfl]
  have hshift_eq : iteratedFDeriv ℝ k (fun z : ℝ × ℝ => f (z + (x, 0))) (L y) =
      iteratedFDeriv ℝ k f (x, y) := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) (n := k) (x, (0 : ℝ)) (L y)
    simpa [L] using h
  rw [hshift_eq]
  calc ‖(iteratedFDeriv ℝ k f (x, y)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (x, y)‖ * ‖L‖ ^ k := by simp
    _ ≤ ‖iteratedFDeriv ℝ k f (x, y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg L) hL) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k f (x, y)‖ := mul_one _

/-! ### Part 3: 2D Landau–Kolmogorov interpolation -/

/-- **2D Landau–Kolmogorov interpolation:** for `1 ≤ N`, `n ≤ N`, `ContDiff ℝ N f`,
`0 < M₀ ≤ M_N`, `|f| ≤ M₀`, `∀ k ≤ N, ‖iteratedFDeriv ℝ k f‖ ≤ M_N`, we have
`‖iteratedFDeriv ℝ n f p‖ ≤ C(n, N) * M₀ ^ (1 - n / N) * M_N ^ (n / N)`. -/
theorem norm_iteratedFDeriv_interp_2d : ∀ (n N : ℕ), 1 ≤ N → n ≤ N →
    ∀ {f : ℝ × ℝ → ℝ} (_hf : ContDiff ℝ N f) {M₀ M_N : ℝ},
      0 < M₀ → M₀ ≤ M_N →
      (∀ z, |f z| ≤ M₀) →
      (∀ k ≤ N, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ M_N) →
      ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ n f p‖ ≤
          (6 : ℝ) ^ (n * N) * M₀ ^ (1 - (n : ℝ) / N) * M_N ^ ((n : ℝ) / N) := by
  intro n
  induction n with
  | zero =>
    intro N hN _ f _ M₀ M_N hM₀ _ h0 _ p
    have hMN_pos : 0 < M_N := lt_of_lt_of_le hM₀ ‹_›
    simp only [Nat.zero_mul, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero,
      Real.rpow_one, Real.rpow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact h0 p
  | succ n ih =>
    intro N hN hn f hf M₀ M_N hM₀ hMN h0 hAll p
    have hMN_pos : 0 < M_N := lt_of_lt_of_le hM₀ hMN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rcases eq_or_lt_of_le hn with rfl | hlt
    · -- Top order `n + 1 = N`: direct bound `M_N ≤ 6^{N^2} * M_N`
      have h1 : (1 : ℝ) ≤ (6 : ℝ) ^ ((n + 1) * (n + 1)) := one_le_pow₀ (by norm_num)
      rw [div_self hNpos.ne', sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      calc ‖iteratedFDeriv ℝ (n + 1) f p‖ ≤ M_N := hAll (n + 1) le_rfl p
        _ = 1 * M_N := (one_mul _).symm
        _ ≤ (6 : ℝ) ^ ((n + 1) * (n + 1)) * M_N := mul_le_mul_of_nonneg_right h1 hMN_pos.le
    · -- `n + 1 < N`, so `N = N' + 1` with `1 ≤ N'` and `n ≤ N'`!
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hN'1 : 1 ≤ N' := by omega
      have hnN' : n ≤ N' := by omega
      -- Step 1: bound `|partialX f|` and `|partialY f|` by 1D order-1 interpolation at order `N' + 1`
      let A : ℝ := (3 : ℝ) ^ N' * M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) *
        M_N ^ (1 / ((N' + 1 : ℕ) : ℝ))
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hA_le : A ≤ (3 : ℝ) ^ N' * M_N := by
        dsimp only [A]
        have hexp : M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * M_N ^ (1 / ((N' + 1 : ℕ) : ℝ)) ≤ M_N := by
          have h1 : M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) ≤ M_N ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow hM₀.le hMN
            have hle1 : 1 / ((N' + 1 : ℕ) : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ N' + 1 by omega)
            linarith
          calc M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * M_N ^ (1 / ((N' + 1 : ℕ) : ℝ))
              ≤ M_N ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * M_N ^ (1 / ((N' + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hMN_pos _).le
            _ = M_N ^ ((1 - 1 / ((N' + 1 : ℕ) : ℝ)) + 1 / ((N' + 1 : ℕ) : ℝ)) :=
                (Real.rpow_add hMN_pos _ _).symm
            _ = M_N := by ring_nf; exact Real.rpow_one M_N
        calc (3 : ℝ) ^ N' * M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * M_N ^ (1 / ((N' + 1 : ℕ) : ℝ))
            = (3 : ℝ) ^ N' * (M₀ ^ (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * M_N ^ (1 / ((N' + 1 : ℕ) : ℝ))) := by ring
          _ ≤ (3 : ℝ) ^ N' * M_N := mul_le_mul_of_nonneg_left hexp (by positivity)
      have hM_big_ge : A ≤ (3 : ℝ) ^ N' * M_N := hA_le
      have hM_big_ge_M : M_N ≤ (3 : ℝ) ^ N' * M_N := by
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ N' := one_le_pow₀ (by norm_num)
        nlinarith
      have hpX0 : ∀ z : ℝ × ℝ, |partialX f z| ≤ A := fun z => by
        have hcd_x : ContDiff ℝ (N' + 1 : ℕ) (fun t => f (t, z.2)) :=
          hf.comp (contDiff_id.prodMk contDiff_const)
        rw [partialX_eq_deriv (hf.differentiable (by simp) z), ← iteratedDeriv_one]
        have h1 := abs_iteratedDeriv_interp (N := N' + 1) (by omega) hcd_x hM₀ hMN
          (fun t => h0 (t, z.2))
          (fun k hk t => (abs_iteratedDeriv_slice_x_le hk hf z.2 t).trans (hAll k hk (t, z.2)))
          (r := 1) (by omega) z.1
        simpa [A, Nat.add_sub_cancel] using h1
      have hpY0 : ∀ z : ℝ × ℝ, |partialY f z| ≤ A := fun z => by
        have hcd_y : ContDiff ℝ (N' + 1 : ℕ) (fun t => f (z.1, t)) :=
          hf.comp (contDiff_const.prodMk contDiff_id)
        rw [partialY_eq_deriv (hf.differentiable (by simp) z), ← iteratedDeriv_one]
        have h1 := abs_iteratedDeriv_interp (N := N' + 1) (by omega) hcd_y hM₀ hMN
          (fun t => h0 (z.1, t))
          (fun k hk t => (abs_iteratedDeriv_slice_y_le hk hf z.1 t).trans (hAll k hk (z.1, t)))
          (r := 1) (by omega) z.2
        simpa [A, Nat.add_sub_cancel] using h1
      -- Apply IH to `partialX f` and `partialY f` with `M₀' = A` and `M_N' = 3^N' * M_N`!
      have hihX := ih N' hN'1 hnN' (contDiff_partialX hf) hA_pos hM_big_ge hpX0
        (fun k hk z => (norm_iteratedFDeriv_partialX_le hk hf z).trans
          ((hAll (k + 1) (by omega) z).trans hM_big_ge_M)) p
      have hihY := ih N' hN'1 hnN' (contDiff_partialY hf) hA_pos hM_big_ge hpY0
        (fun k hk z => (norm_iteratedFDeriv_partialY_le hk hf z).trans
          ((hAll (k + 1) (by omega) z).trans hM_big_ge_M)) p
      -- Combine via `norm_iteratedFDeriv_succ_le_partials` and exact exponent algebra!
      have hN'pos : (0 : ℝ) < N' := Nat.cast_pos.mpr (by omega)
      have hN1pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
      have hcomb : 2 * ((6 : ℝ) ^ (n * N') * A ^ (1 - (n : ℝ) / N') *
            ((3 : ℝ) ^ N' * M_N) ^ ((n : ℝ) / N')) ≤
          (6 : ℝ) ^ ((n + 1) * (N' + 1)) * M₀ ^ (1 - ((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) *
            M_N ^ (((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ N' := by positivity
        have hA_pow : A ^ (1 - (n : ℝ) / N') =
            ((3 : ℝ) ^ N') ^ (1 - (n : ℝ) / N') *
              M₀ ^ ((1 - 1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) *
              M_N ^ ((1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) := by
          dsimp only [A]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hMN_pos.le]
        have hM_pow : ((3 : ℝ) ^ N' * M_N) ^ ((n : ℝ) / N') =
            ((3 : ℝ) ^ N') ^ ((n : ℝ) / N') * M_N ^ ((n : ℝ) / N') :=
          Real.mul_rpow h3_pos.le hMN_pos.le
        rw [hA_pow, hM_pow]
        have hexp0 : (1 - 1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N') =
            1 - ((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hN'pos.ne', hN1pos.ne']; ring
        have hexpN : (1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N') + (n : ℝ) / N' =
            ((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hN'pos.ne', hN1pos.ne']; ring
        have h3comb : ((3 : ℝ) ^ N') ^ (1 - (n : ℝ) / N') * ((3 : ℝ) ^ N') ^ ((n : ℝ) / N') =
            (3 : ℝ) ^ N' := by
          rw [← Real.rpow_add h3_pos, sub_add_cancel, Real.rpow_one]
        have hMcomb : M_N ^ ((1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) *
            M_N ^ ((n : ℝ) / N') = M_N ^ (((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hMN_pos, hexpN]
        have hconst : 2 * (6 : ℝ) ^ (n * N') * (3 : ℝ) ^ N' ≤ (6 : ℝ) ^ ((n + 1) * (N' + 1)) := by
          have h36 : (3 : ℝ) ^ N' ≤ (6 : ℝ) ^ N' := pow_le_pow_left₀ (by norm_num) (by norm_num) N'
          have h26 : (2 : ℝ) ≤ (6 : ℝ) ^ (n + 1) := by
            calc (2 : ℝ) ≤ 6 := by norm_num
              _ = (6 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (6 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hexp_eq : (n + 1) * (N' + 1) = (n + 1) + (n * N' + N') := by ring
          calc 2 * (6 : ℝ) ^ (n * N') * (3 : ℝ) ^ N'
              ≤ (6 : ℝ) ^ (n + 1) * (6 : ℝ) ^ (n * N') * (6 : ℝ) ^ N' := by
                have h1 := mul_le_mul_of_nonneg_right h26 (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ (n * N'))
                exact mul_le_mul h1 h36 (by positivity) (by positivity)
            _ = (6 : ℝ) ^ ((n + 1) + (n * N' + N')) := by rw [pow_add, pow_add]; ring
            _ = (6 : ℝ) ^ ((n + 1) * (N' + 1)) := by rw [hexp_eq]
        have hrew : 2 * ((6 : ℝ) ^ (n * N') *
              (((3 : ℝ) ^ N') ^ (1 - (n : ℝ) / N') *
                M₀ ^ ((1 - 1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) *
                M_N ^ ((1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N'))) *
              (((3 : ℝ) ^ N') ^ ((n : ℝ) / N') * M_N ^ ((n : ℝ) / N'))) =
            (2 * (6 : ℝ) ^ (n * N') *
              (((3 : ℝ) ^ N') ^ (1 - (n : ℝ) / N') * ((3 : ℝ) ^ N') ^ ((n : ℝ) / N'))) *
              M₀ ^ ((1 - 1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) *
              (M_N ^ ((1 / ((N' + 1 : ℕ) : ℝ)) * (1 - (n : ℝ) / N')) * M_N ^ ((n : ℝ) / N')) := by ring
        rw [hrew, h3comb, hexp0, hMcomb]
        have hpos_m : 0 ≤ M₀ ^ (1 - ((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) *
            M_N ^ (((n + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by positivity
        nlinarith
      have hstep := norm_iteratedFDeriv_succ_le_partials (hf.of_le (by exact_mod_cast (show n + 1 ≤ N' + 1 by omega))) p
      linarith

/-! ### Part 4: Joint continuity bootstrap from `C⁰_{t,p}` + uniform spatial `C^{m+1}` bounds -/

/-- Joint continuity of `partialX (f t) p` and `partialY (f t) p` on `[0, T] × ℝ²` from
joint `C⁰` continuity of `f` and a uniform spatial `C²` bound. -/
lemma continuousOn_partials_of_unif_C2 {T B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc 0 T ×ˢ univ))
    (hf_sm : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (f t))
    (hf_bd : ∀ t ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 (f t) p‖ ≤ B) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => partialX (f a.1) a.2) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => partialY (f a.1) a.2) (Icc 0 T ×ˢ univ) := by
  have hpart : ∀ (isY : Bool),
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        if isY then partialY (f a.1) a.2 else partialX (f a.1) a.2) (Icc 0 T ×ˢ univ) := by
    intro isY
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, p₀⟩ ⟨ht₀, -⟩ ε hε
    -- Spatial continuity at `p₀` for fixed `t₀`
    have hsp : ContinuousAt (fun p => if isY then partialY (f t₀) p else partialX (f t₀) p) p₀ := by
      cases isY
      · exact ((contDiff_partialX (n := 1) (hf_sm t₀ ht₀)).continuous).continuousAt
      · exact ((contDiff_partialY (n := 1) (hf_sm t₀ ht₀)).continuous).continuousAt
    obtain ⟨δ₁, hδ₁, hsp_close⟩ := Metric.continuousAt_iff.mp hsp (ε / 2) (half_pos hε)
    -- Pick step `h > 0` so `h * (2 * B) ≤ ε / 4`
    let h : ℝ := (ε / 4) / (2 * B + 1)
    have hh : 0 < h := by positivity
    -- By continuity of `f` on compact `{t₀} × closedBall p₀ (1 + h)`, get uniform smallness in `t`!
    -- Even simpler: pick `δ₂ > 0` at `(t₀, p₀)` and `(t₀, p₀ + h e)`? Wait: `p` ALSO moves near `p₀`!
    -- Just apply `ContinuousOn` of `f` at the TWO points `(t₀, p₀)` and `(t₀, p₀ + h e)`!!
    let e : ℝ × ℝ := if isY then (0, 1) else (1, 0)
    have hcont1 := Metric.continuousWithinAt_iff.mp (hf_cont (t₀, p₀) ⟨ht₀, mem_univ _⟩)
      (h * ε / 16) (by positivity)
    have hcont2 := Metric.continuousWithinAt_iff.mp (hf_cont (t₀, p₀ + h • e) ⟨ht₀, mem_univ _⟩)
      (h * ε / 16) (by positivity)
    obtain ⟨δ₂, hδ₂, hcl1⟩ := hcont1
    obtain ⟨δ₃, hδ₃, hcl2⟩ := hcont2
    -- Also for `(t₀, p)` and `(t₀, p + h e)` near `(t₀, p₀)` and `(t₀, p₀ + h e)`, triangle inequality
    -- gives `|f t p - f t₀ p| ≤ |f t p - f t₀ p₀| + |f t₀ p₀ - f t₀ p| < h * ε / 8`!
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
    rintro ⟨t, p⟩ ⟨ht, -⟩ hdist
    have hd1 : dist p p₀ < δ₁ :=
      ((le_max_right (dist t t₀) (dist p p₀)).trans_lt hdist).trans_le (min_le_left _ _)
    have hd2 : dist (t, p) (t₀, p₀) < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : dist (t, p + h • e) (t₀, p₀ + h • e) < δ₃ := by
      have h1 : dist (t, p + h • e) (t₀, p₀ + h • e) = dist (t, p) (t₀, p₀) := by
        simp [Prod.dist_eq]
      rw [h1]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hd2_0 : dist (t₀, p) (t₀, p₀) < δ₂ := by
      have : dist (t₀, p) (t₀, p₀) ≤ dist (t, p) (t₀, p₀) := by simp [Prod.dist_eq]
      exact this.trans_lt hd2
    have hd3_0 : dist (t₀, p + h • e) (t₀, p₀ + h • e) < δ₃ := by
      have : dist (t₀, p + h • e) (t₀, p₀ + h • e) ≤ dist (t, p + h • e) (t₀, p₀ + h • e) := by
        simp [Prod.dist_eq]
      exact this.trans_lt hd3
    have h0a : |f t p - f t₀ p| ≤ h * ε / 8 := by
      have h1 := hcl1 (x := (t, p)) ⟨ht, mem_univ _⟩ hd2
      have h2 := hcl1 (x := (t₀, p)) ⟨ht₀, mem_univ _⟩ hd2_0
      rw [Real.dist_eq] at h1 h2
      have htri : |f t p - f t₀ p| ≤ |f t p - f t₀ p₀| + |f t₀ p - f t₀ p₀| := by
        calc |f t p - f t₀ p| = |(f t p - f t₀ p₀) - (f t₀ p - f t₀ p₀)| := by ring_nf
          _ ≤ |f t p - f t₀ p₀| + |f t₀ p - f t₀ p₀| := abs_sub _ _
      linarith
    have h0b : |f t (p + h • e) - f t₀ (p + h • e)| ≤ h * ε / 8 := by
      have h1 := hcl2 (x := (t, p + h • e)) ⟨ht, mem_univ _⟩ hd3
      have h2 := hcl2 (x := (t₀, p + h • e)) ⟨ht₀, mem_univ _⟩ hd3_0
      rw [Real.dist_eq] at h1 h2
      have htri : |f t (p + h • e) - f t₀ (p + h • e)| ≤
          |f t (p + h • e) - f t₀ (p₀ + h • e)| + |f t₀ (p + h • e) - f t₀ (p₀ + h • e)| := by
        calc |f t (p + h • e) - f t₀ (p + h • e)|
            = |(f t (p + h • e) - f t₀ (p₀ + h • e)) - (f t₀ (p + h • e) - f t₀ (p₀ + h • e))| := by ring_nf
          _ ≤ |f t (p + h • e) - f t₀ (p₀ + h • e)| + |f t₀ (p + h • e) - f t₀ (p₀ + h • e)| := abs_sub _ _
      linarith
    -- Apply 1D `abs_deriv_le_of_local_bound` to `s ↦ f t (p + s • e) - f t₀ (p + s • e)`!
    have hdiff_sm : ContDiff ℝ 2 (fun z => f t z - f t₀ z) := (hf_sm t ht).sub (hf_sm t₀ ht₀)
    have hdiff_2bd : ∀ z, ‖iteratedFDeriv ℝ 2 (fun q => f t q - f t₀ q) z‖ ≤ 2 * B := fun z => by
      have hsub := iteratedFDeriv_sub_apply (x := z) (i := 2)
        ((hf_sm t ht).contDiffAt (x := z)) ((hf_sm t₀ ht₀).contDiffAt (x := z))
      change ‖iteratedFDeriv ℝ 2 (f t - f t₀) z‖ ≤ 2 * B
      rw [hsub]
      calc ‖iteratedFDeriv ℝ 2 (f t) z - iteratedFDeriv ℝ 2 (f t₀) z‖
          ≤ ‖iteratedFDeriv ℝ 2 (f t) z‖ + ‖iteratedFDeriv ℝ 2 (f t₀) z‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hf_bd t ht z) (hf_bd t₀ ht₀ z)
        _ = 2 * B := by ring
    have htime_close : |(if isY then partialY (f t) p else partialX (f t) p) -
        (if isY then partialY (f t₀) p else partialX (f t₀) p)| < ε / 2 := by
      have h1d : |(if isY then partialY (f t) p else partialX (f t) p) -
          (if isY then partialY (f t₀) p else partialX (f t₀) p)| ≤
          2 * (h * ε / 8) / h + h * (2 * B) := by
        cases isY
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← partialX_sub ((hf_sm t ht).differentiable (by norm_num) p)
            ((hf_sm t₀ ht₀).differentiable (by norm_num) p),
            partialX_eq_deriv (hdiff_sm.differentiable (by norm_num) p)]
          have hg : ContDiff ℝ 2 (fun x => f t (x, p.2) - f t₀ (x, p.2)) :=
            hdiff_sm.comp (contDiff_id.prodMk contDiff_const)
          refine abs_deriv_le_of_local_bound hg hh (by positivity) (by simpa using h0a)
            (by have hp_eq : (p.1 + h, p.2) = p + h • e := by ext <;> simp [e]
                rw [hp_eq]; exact h0b) fun s _ => ?_
          have h2eq : deriv (deriv (fun x => f t (x, p.2) - f t₀ (x, p.2))) s =
              iteratedDeriv 2 (fun x => f t (x, p.2) - f t₀ (x, p.2)) s := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2eq]
          exact (abs_iteratedDeriv_slice_x_le le_rfl hdiff_sm p.2 s).trans (hdiff_2bd (s, p.2))
        · simp only [↓reduceIte]
          rw [← partialY_sub ((hf_sm t ht).differentiable (by norm_num) p)
            ((hf_sm t₀ ht₀).differentiable (by norm_num) p),
            partialY_eq_deriv (hdiff_sm.differentiable (by norm_num) p)]
          have hg : ContDiff ℝ 2 (fun y => f t (p.1, y) - f t₀ (p.1, y)) :=
            hdiff_sm.comp (contDiff_const.prodMk contDiff_id)
          refine abs_deriv_le_of_local_bound hg hh (by positivity) (by simpa using h0a)
            (by have hp_eq : (p.1, p.2 + h) = p + h • e := by ext <;> simp [e]
                rw [hp_eq]; exact h0b) fun s _ => ?_
          have h2eq : deriv (deriv (fun y => f t (p.1, y) - f t₀ (p.1, y))) s =
              iteratedDeriv 2 (fun y => f t (p.1, y) - f t₀ (p.1, y)) s := by
            rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [h2eq]
          exact (abs_iteratedDeriv_slice_y_le le_rfl hdiff_sm p.1 s).trans (hdiff_2bd (p.1, s))
      have hterm1 : 2 * (h * ε / 8) / h = ε / 4 := by field_simp [hh.ne']; ring
      have hterm2 : h * (2 * B) < ε / 4 := by
        dsimp only [h]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [hε]
      linarith
    have hsp_c := hsp_close hd1
    rw [Real.dist_eq] at hsp_c ⊢
    have htri : |(if isY then partialY (f t) p else partialX (f t) p) -
        (if isY then partialY (f t₀) p₀ else partialX (f t₀) p₀)| ≤
        |(if isY then partialY (f t) p else partialX (f t) p) -
         (if isY then partialY (f t₀) p else partialX (f t₀) p)| +
        |(if isY then partialY (f t₀) p else partialX (f t₀) p) -
         (if isY then partialY (f t₀) p₀ else partialX (f t₀) p₀)| := by
      have heq : (if isY then partialY (f t) p else partialX (f t) p) -
          (if isY then partialY (f t₀) p₀ else partialX (f t₀) p₀) =
          ((if isY then partialY (f t) p else partialX (f t) p) -
           (if isY then partialY (f t₀) p else partialX (f t₀) p)) +
          ((if isY then partialY (f t₀) p else partialX (f t₀) p) -
           (if isY then partialY (f t₀) p₀ else partialX (f t₀) p₀)) := by ring
      rw [heq]; exact abs_add_le _ _
    linarith
  exact ⟨by simpa using hpart false, by simpa using hpart true⟩

/-- **Joint continuity bootstrap for all spatial derivatives:**
if `f : ℝ → ℝ² → ℝ` is jointly continuous on `[0, T] × ℝ²`, `f t` is `C^{n+1}` for every `t`,
and `‖iteratedFDeriv ℝ k (f t) p‖ ≤ B` for `k ≤ n + 1`, then
`ContinuousOn (fun a => iteratedFDeriv ℝ n (f a.1) a.2) (Icc 0 T ×ˢ univ)`! -/
theorem continuousOn_iteratedFDeriv_of_unif_bound : ∀ (n : ℕ) {T B : ℝ} (_hB : 0 ≤ B)
    {f : ℝ → ℝ × ℝ → ℝ},
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc 0 T ×ˢ univ) →
    (∀ t ∈ Icc 0 T, ContDiff ℝ (n + 1 : ℕ) (f t)) →
    (∀ t ∈ Icc 0 T, ∀ k ≤ n + 1, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (f t) p‖ ≤ B) →
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ n (f a.1) a.2) (Icc 0 T ×ˢ univ) := by
  intro n
  induction n with
  | zero =>
    intro T B _ f hf_cont _ _
    have heq : (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 0 (f a.1) a.2) =
        (fun y : ℝ => (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm y) ∘
          (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) := by
      funext a; ext v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.continuous.comp_continuousOn hf_cont
  | succ n ih =>
    intro T B hB f hf_cont hf_sm hf_bd
    have hC2 : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (f t) := fun t ht =>
      (hf_sm t ht).of_le (by exact_mod_cast (show 2 ≤ n + 1 + 1 by omega))
    obtain ⟨hX_cont, hY_cont⟩ := continuousOn_partials_of_unif_C2 hB hf_cont hC2
      (fun t ht p => hf_bd t ht 2 (by omega) p)
    have hX_ih := ih hB hX_cont (fun t ht => contDiff_partialX (hf_sm t ht))
      (fun t ht k hk p => (norm_iteratedFDeriv_partialX_le hk (hf_sm t ht) p).trans
        (hf_bd t ht (k + 1) (by omega) p))
    have hY_ih := ih hB hY_cont (fun t ht => contDiff_partialY (hf_sm t ht))
      (fun t ht k hk p => (norm_iteratedFDeriv_partialY_le hk (hf_sm t ht) p).trans
        (hf_bd t ht (k + 1) (by omega) p))
    rw [Metric.continuousOn_iff]
    rintro ⟨t₀, p₀⟩ ⟨ht₀, -⟩ ε hε
    have hsp : ContinuousAt (iteratedFDeriv ℝ (n + 1) (f t₀)) p₀ :=
      ((hf_sm t₀ ht₀).continuous_iteratedFDeriv (by exact_mod_cast (show n + 1 ≤ n + 1 + 1 by omega))).continuousAt
    obtain ⟨δ₁, hδ₁, hsp_close⟩ := Metric.continuousAt_iff.mp hsp (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hX_close⟩ := Metric.continuousWithinAt_iff.mp
      (hX_ih (t₀, p₀) ⟨ht₀, mem_univ _⟩) (ε / 8) (by positivity)
    obtain ⟨δ₃, hδ₃, hY_close⟩ := Metric.continuousWithinAt_iff.mp
      (hY_ih (t₀, p₀) ⟨ht₀, mem_univ _⟩) (ε / 8) (by positivity)
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
    rintro ⟨t, p⟩ ⟨ht, -⟩ hdist
    have hd1 : dist p p₀ < δ₁ :=
      ((le_max_right (dist t t₀) (dist p p₀)).trans_lt hdist).trans_le (min_le_left _ _)
    have hd2 : dist (t, p) (t₀, p₀) < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : dist (t, p) (t₀, p₀) < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hd2_0 : dist (t₀, p) (t₀, p₀) < δ₂ :=
      (show dist (t₀, p) (t₀, p₀) ≤ dist (t, p) (t₀, p₀) by simp [Prod.dist_eq]).trans_lt hd2
    have hd3_0 : dist (t₀, p) (t₀, p₀) < δ₃ :=
      (show dist (t₀, p) (t₀, p₀) ≤ dist (t, p) (t₀, p₀) by simp [Prod.dist_eq]).trans_lt hd3
    have hterm1 : dist (iteratedFDeriv ℝ (n + 1) (f t) p) (iteratedFDeriv ℝ (n + 1) (f t₀) p) < ε / 2 := by
      rw [dist_eq_norm]
      have hsm_t : ContDiff ℝ (n + 1 : ℕ) (f t) :=
        (hf_sm t ht).of_le (by exact_mod_cast (show n + 1 ≤ n + 1 + 1 by omega))
      have hsm_t0 : ContDiff ℝ (n + 1 : ℕ) (f t₀) :=
        (hf_sm t₀ ht₀).of_le (by exact_mod_cast (show n + 1 ≤ n + 1 + 1 by omega))
      have hsub := iteratedFDeriv_sub_apply (x := p) (i := n + 1)
        (hsm_t.contDiffAt (x := p)) (hsm_t0.contDiffAt (x := p))
      have hle := norm_iteratedFDeriv_succ_le_partials (hsm_t.sub hsm_t0) p
      have hXeq : partialX (fun z => f t z - f t₀ z) = fun z => partialX (f t) z - partialX (f t₀) z :=
        funext fun z => partialX_sub (hsm_t.differentiable (by simp) z)
          (hsm_t0.differentiable (by simp) z)
      have hYeq : partialY (fun z => f t z - f t₀ z) = fun z => partialY (f t) z - partialY (f t₀) z :=
        funext fun z => partialY_sub (hsm_t.differentiable (by simp) z)
          (hsm_t0.differentiable (by simp) z)
      have hXsub := iteratedFDeriv_sub_apply (x := p) (i := n)
        ((contDiff_partialX hsm_t).contDiffAt (x := p)) ((contDiff_partialX hsm_t0).contDiffAt (x := p))
      have hYsub := iteratedFDeriv_sub_apply (x := p) (i := n)
        ((contDiff_partialY hsm_t).contDiffAt (x := p)) ((contDiff_partialY hsm_t0).contDiffAt (x := p))
      have hXbd : ‖iteratedFDeriv ℝ n (partialX (f t)) p - iteratedFDeriv ℝ n (partialX (f t₀)) p‖ < ε / 4 := by
        rw [← dist_eq_norm]
        exact (dist_triangle_right _ _ (iteratedFDeriv ℝ n (partialX (f t₀)) p₀)).trans_lt
          (by linarith [hX_close (x := (t, p)) ⟨ht, mem_univ _⟩ hd2, hX_close (x := (t₀, p)) ⟨ht₀, mem_univ _⟩ hd2_0])
      have hYbd : ‖iteratedFDeriv ℝ n (partialY (f t)) p - iteratedFDeriv ℝ n (partialY (f t₀)) p‖ < ε / 4 := by
        rw [← dist_eq_norm]
        exact (dist_triangle_right _ _ (iteratedFDeriv ℝ n (partialY (f t₀)) p₀)).trans_lt
          (by linarith [hY_close (x := (t, p)) ⟨ht, mem_univ _⟩ hd3, hY_close (x := (t₀, p)) ⟨ht₀, mem_univ _⟩ hd3_0])
      change ‖iteratedFDeriv ℝ (n + 1) (f t) p - iteratedFDeriv ℝ (n + 1) (f t₀) p‖ < ε / 2
      rw [← hsub]
      change ‖iteratedFDeriv ℝ (n + 1) (fun z => f t z - f t₀ z) p‖ < ε / 2
      rw [hXeq, hYeq] at hle
      change ‖iteratedFDeriv ℝ n (partialX (f t) - partialX (f t₀)) p‖ +
          ‖iteratedFDeriv ℝ n (partialY (f t) - partialY (f t₀)) p‖ ≥ _ at hle
      rw [hXsub, hYsub] at hle
      linarith
    exact (dist_triangle _ (iteratedFDeriv ℝ (n + 1) (f t₀) p) _).trans_lt
      (by linarith [hsp_close hd1])

end SQG.BackScalar
