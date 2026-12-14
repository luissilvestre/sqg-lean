import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Legendre / Binomial Radial Expansion for `(u² + (v + t)²)⁻¹/²`

Pure Mathlib helper module (zero `Sqg` imports) providing the exact convergent Taylor expansion
in `t` of `(u² + (v + t)²)⁻¹/²` around `t = 0` for `(u, v) ≠ (0, 0)` and `|t| < √(u² + v²)`:

```
  1 / √(u² + (v + t)²) = ∑' n : ℕ, K1 n (u, v) * t ^ n
```

where `K1 n (u, v) = r⁻¹ ^ (n + 1) * Lpoly n (u, v)` (`r = √(u² + v²)`) satisfies:
* sharp Legendre bound `|Lpoly n (u, v)| ≤ 1` (hence `|K1 n z| ≤ r⁻¹ ^ (n + 1)`),
* exact parity `K1 n (-z) = (-1) ^ n * K1 n z`,
* exact homogeneity `K1 n (s • z) = s⁻¹ ^ (n + 1) * K1 n z` for `s > 0`,
* explicit horizontal derivative `K2 n (u, v) = ∂_u (K1 n) (u, v)` with sharp bound
  `|K2 n z| ≤ (3 * n + 1) * r⁻¹ ^ (n + 2)` and opposite parity `K2 n (-z) = (-1) ^ (n + 1) * K2 n z`.

This is the algebraic engine for Lemma `l:kernel` (`sqg.tex` l.1097–1125): `(e:expansion)`,
`kernel_smoothV`, `kernel_cut_vs_full`, `kernel_vbound`, `kernel_tbound`, and
`kernel_tbound_horizontal`.
-/

open Complex Real Filter Topology Finset

noncomputable section

namespace SQG.Legendre

/-- Central binomial coefficients `c_k = (2k choose k) / 4^k`, defined recursively by
`c_0 = 1`, `c_{k+1} = ((2k + 1) / (2k + 2)) * c_k`. -/
def cCoeff : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * cCoeff k

lemma cCoeff_zero : cCoeff 0 = 1 := rfl

lemma cCoeff_succ (k : ℕ) :
    cCoeff (k + 1) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * cCoeff k := rfl

lemma cCoeff_pos (k : ℕ) : 0 < cCoeff k := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => rw [cCoeff_succ]; positivity

lemma cCoeff_nonneg (k : ℕ) : 0 ≤ cCoeff k := (cCoeff_pos k).le

lemma cCoeff_le_one (k : ℕ) : cCoeff k ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [cCoeff_succ]
    have hfrac : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * cCoeff k
        ≤ 1 * 1 := mul_le_mul hfrac ih (cCoeff_nonneg k) zero_le_one
      _ = 1 := one_mul 1

/-- Key recurrence `2 * (k + 1) * c_{k+1} = (2k + 1) * c_k`. -/
lemma two_mul_succ_cCoeff (k : ℕ) :
    2 * ((k : ℝ) + 1) * cCoeff (k + 1) = (2 * (k : ℝ) + 1) * cCoeff k := by
  rw [cCoeff_succ]
  have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]

/-- Cauchy product identity `∑_{j=0}^n c_j c_{n-j} = 1` for every `n : ℕ`.
Proved cleanly by showing that `g(x) = (1 - x) * (∑' k, c_k x^k)^2` has derivative `0`
on `(-1/2, 1/2)` and value `1` at `0`, so `(∑' k, c_k x^k)^2 = ∑' n, x^n`, and matching
the coefficients of `x^n` inductively. -/
lemma sum_cCoeff_mul_cCoeff (n : ℕ) :
    ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) = 1 := by
  -- Define the real power series `f(x) = ∑' k, c_k x^k` and its derivative `f'(x) = ∑' k, (k+1) c_{k+1} x^k`
  let f : ℝ → ℝ := fun x => ∑' k : ℕ, cCoeff k * x ^ k
  let f' : ℝ → ℝ := fun x => ∑' k : ℕ, ((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k
  have hsum_f : ∀ x : ℝ, |x| < 1 → Summable (fun k : ℕ => cCoeff k * x ^ k) := by
    intro x hx
    refine Summable.of_norm_bounded (g := fun k : ℕ => |x| ^ k)
      (summable_geometric_of_lt_one (abs_nonneg x) hx) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cCoeff_pos k), abs_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) k) (cCoeff_le_one k)
  have hsum_f' : ∀ x : ℝ, |x| < 1 / 2 →
      Summable (fun k : ℕ => ((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k) := by
    intro x hx
    have hgeom : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * (3 / 4 : ℝ) ^ k) (hgeom.mul_left 2) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_pos (cCoeff_pos (k + 1)), abs_pow]
    have h1 : ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
      have hpow : ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k ≤ 2 := by
        -- By induction on `k`, `(k + 1) * (2/3)^k ≤ 2`
        clear hx hgeom f f' hsum_f x n
        induction k with
        | zero => norm_num
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · norm_num
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
            have hstep : (((k + 1 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ (k + 1) ≤
                ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k := by
              rw [pow_succ, Nat.cast_succ]
              have hpos : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
              nlinarith
            exact hstep.trans ih
      calc ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k
          = (((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k) * (3 / 4 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 2 * (3 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_right hpow (by positivity)
    calc ((k : ℝ) + 1) * cCoeff (k + 1) * |x| ^ k
        ≤ ((k : ℝ) + 1) * 1 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left (cCoeff_le_one _) (by positivity))
            (pow_le_pow_left₀ (abs_nonneg x) hx.le k) (by positivity) (by positivity)
      _ = ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by ring
      _ ≤ 2 * (3 / 4 : ℝ) ^ k := h1
  -- Term-by-term derivative `HasDerivAt f (f' x) x` for `|x| < 1/2` (direct MVT bound!)
  have hf_deriv : ∀ x : ℝ, |x| < 1 / 2 → HasDerivAt f (f' x) x := by
    intro x hx
    -- For `|y - x| < 1/4` (so `|y| < 3/4`), `|y^k - x^k - k x^{k-1} (y - x)| ≤ k² (3/4)^k (y - x)²`!
    have hquad_pow : ∀ k : ℕ, ∀ y : ℝ, |y| ≤ 3 / 4 →
        |y ^ k - x ^ k - (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * (y - x)| ≤
          ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2)) * (y - x) ^ 2 := by
      intro k y hy
      cases k with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp; positivity
        | succ k =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          -- Apply MVT on `g(t) = t^(k+2) - (k+2) x^(k+1) t` on `[min x y, max x y]`
          let g : ℝ → ℝ := fun t => t ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) * t
          have hg_deriv : ∀ t : ℝ, HasDerivAt g (((k + 2 : ℕ) : ℝ) * (t ^ (k + 1) - x ^ (k + 1))) t := by
            intro t
            have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 2)) (((k + 2 : ℕ) : ℝ) * t ^ (k + 1)) t := by
              simpa using hasDerivAt_pow (k + 2) t
            have h2 : HasDerivAt (fun s : ℝ => ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) * s)
                (((k + 2 : ℕ) : ℝ) * x ^ (k + 1)) t := by
              simpa using (hasDerivAt_id t).const_mul (((k + 2 : ℕ) : ℝ) * x ^ (k + 1))
            convert h1.fun_sub h2 using 1; ring
          have hg_sub : g y - g x = y ^ (k + 2) - x ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) * (y - x) := by
            dsimp only [g]; ring
          rw [← hg_sub]
          let S : Set ℝ := Set.Icc (min x y) (max x y)
          have hS_conv : Convex ℝ S := convex_Icc _ _
          have hS_bd : ∀ t ∈ S, ‖deriv g t‖ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k * |y - x| := by
            intro t ht
            rw [(hg_deriv t).deriv, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (k + 2))]
            -- Apply MVT on `s ↦ s^(k+1)` between `x` and `t`
            have htx_abs : |t - x| ≤ |y - x| := by
              dsimp only [S] at ht
              rcases le_total x y with hxy | hyx
              · rw [min_eq_left hxy, max_eq_right hxy] at ht
                rw [abs_of_nonneg (sub_nonneg.2 ht.1), abs_of_nonneg (sub_nonneg.2 hxy)]; linarith [ht.2]
              · rw [min_eq_right hyx, max_eq_left hyx] at ht
                rw [abs_of_nonpos (sub_nonpos.2 ht.2), abs_of_nonpos (sub_nonpos.2 hyx)]; linarith [ht.1]
            have hpow_mvt : |t ^ (k + 1) - x ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k * |t - x| := by
              have hbound : ∀ s ∈ Set.Icc (min x t) (max x t),
                  ‖deriv (fun u : ℝ => u ^ (k + 1)) s‖ ≤ ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k := by
                intro s hs
                rw [(hasDerivAt_pow (k + 1) s).deriv, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (Nat.cast_nonneg (k + 1)), abs_pow]
                have hs_le : |s| ≤ 3 / 4 := by
                  have hxa : |x| ≤ 3 / 4 := by linarith
                  dsimp only [S] at ht
                  have hta : |t| ≤ 3 / 4 := abs_le.2
                    ⟨(le_min (abs_le.1 hxa).1 (abs_le.1 hy).1).trans ht.1,
                      ht.2.trans (max_le (abs_le.1 hxa).2 (abs_le.1 hy).2)⟩
                  have h1 : -(3 / 4 : ℝ) ≤ min x t := le_min (abs_le.1 hxa).1 (abs_le.1 hta).1
                  have h2 : max x t ≤ 3 / 4 := max_le (abs_le.1 hxa).2 (abs_le.1 hta).2
                  exact abs_le.2 ⟨h1.trans hs.1, hs.2.trans h2⟩
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs_le k) (Nat.cast_nonneg _)
              have hmv := (convex_Icc (min x t) (max x t)).norm_image_sub_le_of_norm_deriv_le
                (fun s _ => (hasDerivAt_pow (k + 1) s).differentiableAt) hbound
                ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
              simpa [Real.norm_eq_abs] using hmv
            have hk12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
            calc ((k + 2 : ℕ) : ℝ) * |t ^ (k + 1) - x ^ (k + 1)|
                ≤ ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k * |t - x|) :=
                  mul_le_mul_of_nonneg_left hpow_mvt (Nat.cast_nonneg _)
              _ ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k * |y - x|) := by gcongr
              _ = ((k + 2 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k * |y - x| := by ring
          have hmv := hS_conv.norm_image_sub_le_of_norm_deriv_le
            (fun t _ => (hg_deriv t).differentiableAt) hS_bd
            ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          calc |g y - g x| ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k * |y - x| * |y - x| := hmv
            _ = (((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k) * (y - x) ^ 2 := by
                rw [mul_assoc _ |y - x|, ← sq, sq_abs]
    have hM_sum : Summable (fun k : ℕ => ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2))) := by
      rw [← summable_nat_add_iff 2]
      simp only [Nat.add_sub_cancel]
      have hgeom : Summable (fun k : ℕ => (7 / 8 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      -- `((k + 2)^2) * (6/7)^k ≤ 100` for all `k`
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hgeom.mul_left 100)
      have hpoly : ((k + 2 : ℕ) : ℝ) ^ 2 * (6 / 7 : ℝ) ^ k ≤ 100 := by
        clear hquad_pow hx x hsum_f hsum_f' f f' n hgeom
        have hstep : ∀ m : ℕ, 12 ≤ m →
            ((m + 1 + 2 : ℕ) : ℝ) ^ 2 * (6 / 7 : ℝ) ^ (m + 1) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 * (6 / 7 : ℝ) ^ m := by
          intro m hm
          have hmR : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          rw [pow_succ]
          push_cast
          have hpos : 0 ≤ (6 / 7 : ℝ) ^ m := by positivity
          have hcoef : ((m : ℝ) + 1 + 2) ^ 2 * (6 / 7 : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by nlinarith
          calc ((m : ℝ) + 1 + 2) ^ 2 * ((6 / 7 : ℝ) ^ m * (6 / 7 : ℝ))
              = (((m : ℝ) + 1 + 2) ^ 2 * (6 / 7 : ℝ)) * (6 / 7 : ℝ) ^ m := by ring
            _ ≤ ((m : ℝ) + 2) ^ 2 * (6 / 7 : ℝ) ^ m := mul_le_mul_of_nonneg_right hcoef hpos
        have hle12 : ∀ m : ℕ, m ≤ 12 → ((m + 2 : ℕ) : ℝ) ^ 2 * (6 / 7 : ℝ) ^ m ≤ 100 := by
          intro m hm
          interval_cases m <;> norm_num
        induction k with
        | zero => exact hle12 0 (by omega)
        | succ k ih =>
          by_cases hk : k + 1 ≤ 12
          · exact hle12 (k + 1) hk
          · exact (hstep k (by omega)).trans ih
      calc ((k + 2 : ℕ) : ℝ) ^ 2 * (3 / 4 : ℝ) ^ k
          = (((k + 2 : ℕ) : ℝ) ^ 2 * (6 / 7 : ℝ) ^ k) * (7 / 8 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 100 * (7 / 8 : ℝ) ^ k := mul_le_mul_of_nonneg_right hpoly (by positivity)
    let M : ℝ := ∑' k : ℕ, ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2))
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => by positivity
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hopen : Metric.ball (0 : ℝ) (min (1 / 4) (c / (M + 1))) ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (by
        simp only [Metric.mem_ball, dist_self]
        exact lt_min (by norm_num) (div_pos hc (by linarith)))
    filter_upwards [hopen] with h hh
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh14 : |h| < 1 / 4 := lt_of_lt_of_le hh (min_le_left _ _)
    have hhc : |h| < c / (M + 1) := lt_of_lt_of_le hh (min_le_right _ _)
    have hxh : |x + h| ≤ 3 / 4 := by
      calc |x + h| ≤ |x| + |h| := abs_add_le x h
        _ ≤ 1 / 2 + 1 / 4 := by linarith
        _ = 3 / 4 := by norm_num
    have hsum1 : Summable (fun k : ℕ => cCoeff k * (x + h) ^ k) := hsum_f (x + h) (by linarith)
    have hsum2 : Summable (fun k : ℕ => cCoeff k * x ^ k) := hsum_f x (by linarith)
    have hsum3 : Summable (fun k : ℕ => (if k = 0 then (0 : ℝ) else (k : ℝ) * cCoeff k * x ^ (k - 1)) * h) := by
      have hs : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else (k : ℝ) * cCoeff k * x ^ (k - 1)) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_succ] using hsum_f' x hx
      exact hs.mul_right h
    have hf'_eq : h * f' x = ∑' k : ℕ, (if k = 0 then (0 : ℝ) else (k : ℝ) * cCoeff k * x ^ (k - 1)) * h := by
      rw [hsum3.tsum_eq_zero_add]
      simp only [↓reduceIte, zero_mul, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.cast_succ]
      rw [tsum_mul_right, mul_comm]
    have hrem : f (x + h) - f x - h * f' x =
        ∑' k : ℕ, cCoeff k * ((x + h) ^ k - x ^ k - (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h) := by
      dsimp only [f]
      rw [hf'_eq, ← hsum1.tsum_sub hsum2, ← (hsum1.sub hsum2).tsum_sub hsum3]
      congr 1; ext k
      split_ifs <;> ring
    have hterm_bd : ∀ k : ℕ, ‖cCoeff k * ((x + h) ^ k - x ^ k -
        (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h)‖ ≤
        ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2)) * h ^ 2 := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cCoeff_pos k)]
      have hq := hquad_pow k (x + h) hxh
      simp only [add_sub_cancel_left] at hq
      calc cCoeff k * |(x + h) ^ k - x ^ k - (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h|
          ≤ 1 * (((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2)) * h ^ 2) :=
            mul_le_mul (cCoeff_le_one k) hq (abs_nonneg _) zero_le_one
        _ = ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2)) * h ^ 2 := one_mul _
    have hnorm_sum : Summable (fun k : ℕ => ‖cCoeff k * ((x + h) ^ k - x ^ k -
        (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hM_sum.mul_right (h ^ 2))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hrem]
    calc |∑' k : ℕ, cCoeff k * ((x + h) ^ k - x ^ k -
            (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h)|
        = ‖∑' k : ℕ, cCoeff k * ((x + h) ^ k - x ^ k -
            (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖cCoeff k * ((x + h) ^ k - x ^ k -
            (if k = 0 then (0 : ℝ) else (k : ℝ) * x ^ (k - 1)) * h)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ((k : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (k - 2)) * h ^ 2 :=
          hnorm_sum.tsum_le_tsum hterm_bd (hM_sum.mul_right (h ^ 2))
      _ = M * h ^ 2 := by rw [tsum_mul_right]
      _ = (M * |h|) * |h| := by rw [← sq_abs h, sq]; ring
      _ ≤ c * |h| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
          have h1 : M * |h| ≤ M * (c / (M + 1)) := mul_le_mul_of_nonneg_left hhc.le hM_nn
          have h2 : M * (c / (M + 1)) ≤ c := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          exact h1.trans h2
  -- ODE identity: `2 * (1 - x) * f'(x) = f(x)` for `|x| < 1/2`
  have hode : ∀ x : ℝ, |x| < 1 / 2 → 2 * (1 - x) * f' x = f x := by
    intro x hx
    have h1 : Summable (fun k : ℕ => (2 * (k : ℝ) + 1) * cCoeff k * x ^ k) := by
      refine (hsum_f' x hx).mul_left 2 |>.congr fun k => ?_
      have := two_mul_succ_cCoeff k
      calc 2 * (((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k)
          = (2 * ((k : ℝ) + 1) * cCoeff (k + 1)) * x ^ k := by ring
        _ = (2 * (k : ℝ) + 1) * cCoeff k * x ^ k := by rw [this]
    have h2 : Summable (fun k : ℕ => 2 * ((k : ℝ) + 1) * cCoeff (k + 1) * x ^ (k + 1)) := by
      refine (hsum_f' x hx).mul_left (2 * x) |>.congr fun k => ?_
      rw [pow_succ]; ring
    have hlhs1 : 2 * f' x = ∑' k : ℕ, (2 * (k : ℝ) + 1) * cCoeff k * x ^ k := by
      dsimp only [f']
      rw [← tsum_mul_left]
      congr 1; ext k
      have := two_mul_succ_cCoeff k
      calc 2 * (((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k)
          = (2 * ((k : ℝ) + 1) * cCoeff (k + 1)) * x ^ k := by ring
        _ = (2 * (k : ℝ) + 1) * cCoeff k * x ^ k := by rw [this]
    have hlhs2 : 2 * x * f' x = ∑' k : ℕ, 2 * (k : ℝ) * cCoeff k * x ^ k := by
      have hshift : Summable (fun k : ℕ => 2 * (k : ℝ) * cCoeff k * x ^ k) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_succ] using h2
      rw [hshift.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_succ]
      dsimp only [f']
      rw [← tsum_mul_left]
      congr 1; ext k; rw [pow_succ]; ring
    have hshift : Summable (fun k : ℕ => 2 * (k : ℝ) * cCoeff k * x ^ k) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_succ] using h2
    calc 2 * (1 - x) * f' x = 2 * f' x - 2 * x * f' x := by ring
      _ = (∑' k : ℕ, (2 * (k : ℝ) + 1) * cCoeff k * x ^ k) -
            (∑' k : ℕ, 2 * (k : ℝ) * cCoeff k * x ^ k) := by rw [hlhs1, hlhs2]
      _ = ∑' k : ℕ, ((2 * (k : ℝ) + 1) * cCoeff k * x ^ k - 2 * (k : ℝ) * cCoeff k * x ^ k) :=
            (h1.tsum_sub hshift).symm
      _ = ∑' k : ℕ, cCoeff k * x ^ k := by congr 1; ext k; ring
  -- Hence `(1 - x) * f(x)^2 = 1` on `(-1/2, 1/2)`
  have hsq_eq : ∀ x : ℝ, |x| < 1 / 2 → (1 - x) * (f x) ^ 2 = 1 := by
    intro x hx
    let g : ℝ → ℝ := fun t => (1 - t) * (f t) ^ 2
    have hg_deriv : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt g 0 t := by
      intro t ht
      have ht_abs : |t| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => (f s) ^ 2) (2 * f t * f' t) t := by
        simpa [pow_one] using (hf_deriv t ht_abs).fun_pow 2
      have h3 := h1.fun_mul h2
      have hval : -1 * (f t) ^ 2 + (1 - t) * (2 * f t * f' t) = 0 := by
        have ho := hode t ht_abs
        calc -1 * (f t) ^ 2 + (1 - t) * (2 * f t * f' t)
            = -(f t) ^ 2 + f t * (2 * (1 - t) * f' t) := by ring
          _ = -(f t) ^ 2 + f t * f t := by rw [ho]
          _ = 0 := by ring
      rwa [hval] at h3
    have hconst : g x = g 0 := by
      have hmemx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
        have := abs_lt.1 hx; exact ⟨by linarith, this.2⟩
      have hmem0 : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
      have hmv := (convex_Ioo (-1 / 2 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
        (fun t ht => (hg_deriv t ht).differentiableAt)
        (fun t ht => by rw [(hg_deriv t ht).deriv, norm_zero])
        hmem0 hmemx
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
      exact hmv
    have hg0 : g 0 = 1 := by
      have hf0 : f 0 = 1 := by
        dsimp only [f]
        rw [(hsum_f 0 (by norm_num)).tsum_eq_zero_add]
        simp [cCoeff_zero]
      simp [g, hf0]
    simpa [g, hg0] using hconst
  -- Therefore `∑' k, (∑ j ∈ range (k + 1), c_j c_{k-j}) x^k = ∑' k, x^k` for `|x| < 1/2`
  let a : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), cCoeff j * cCoeff (k - j)
  have ha_le : ∀ k : ℕ, |a k| ≤ (k : ℝ) + 1 := by
    intro k
    have ha_nn : 0 ≤ a k := Finset.sum_nonneg fun j _ => mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _)
    rw [abs_of_nonneg ha_nn]
    calc a k ≤ ∑ _j ∈ range (k + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            calc cCoeff j * cCoeff (k - j) ≤ 1 * 1 :=
                  mul_le_mul (cCoeff_le_one _) (cCoeff_le_one _) (cCoeff_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (k : ℝ) + 1 := by simp [Nat.cast_succ]
  have hsum_eq : ∀ x : ℝ, |x| < 1 / 2 → (∑' k : ℕ, a k * x ^ k) = ∑' k : ℕ, x ^ k := by
    intro x hx
    have hnorm : Summable (fun k : ℕ => ‖cCoeff k * x ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => ?_) (summable_geometric_of_lt_one (abs_nonneg x) (by linarith))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cCoeff_pos k), abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) k) (cCoeff_le_one k)
    have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
    have hcp' : (f x) ^ 2 = ∑' k : ℕ, a k * x ^ k := by
      rw [sq, hcp]
      congr 1; ext k
      dsimp only [a]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjk]
    have hgeom : (∑' k : ℕ, x ^ k) = (1 - x)⁻¹ :=
      tsum_geometric_of_abs_lt_one (by linarith)
    have h1x : 1 - x ≠ 0 := by have := abs_lt.1 hx; linarith
    have hfsq : (f x) ^ 2 = (1 - x)⁻¹ := by
      have := hsq_eq x hx
      field_simp [h1x] at this ⊢
      linarith
    rw [← hcp', hfsq, hgeom]
  -- Extract `a k = 1` for all `k` by strong induction using `x → 0`
  suffices h_all : ∀ k : ℕ, a k = 1 from h_all n
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    -- Subtract the first `k` terms: `∑' m, (a (m + k) - 1) x^m = 0` for `0 < |x| < 1/2`
    have hdiff_sum : ∀ x : ℝ, |x| < 1 / 2 → Summable (fun m : ℕ => (a m - 1) * x ^ m) := by
      intro x hx
      have ha_sum : Summable (fun m : ℕ => a m * x ^ m) := by
        refine Summable.of_norm_bounded (g := fun m : ℕ => 2 * (3 / 4 : ℝ) ^ m)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hpow : ((m : ℝ) + 1) * (2 / 3 : ℝ) ^ m ≤ 2 := by
          clear hx x ih k n hsum_eq hsq_eq hode hf_deriv hsum_f' hsum_f f f' a ha_le
          induction m with
          | zero => norm_num
          | succ m ihm =>
            rcases eq_or_ne m 0 with rfl | hm0
            · norm_num
            · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
              have hstep : (((m + 1 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ (m + 1) ≤
                  ((m : ℝ) + 1) * (2 / 3 : ℝ) ^ m := by
                rw [pow_succ, Nat.cast_succ]
                have hpos : 0 ≤ (2 / 3 : ℝ) ^ m := by positivity
                nlinarith
              exact hstep.trans ihm
        calc |a m| * |x| ^ m ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul (ha_le m) (pow_le_pow_left₀ (abs_nonneg x) hx.le m) (by positivity) (by positivity)
          _ = (((m : ℝ) + 1) * (2 / 3 : ℝ) ^ m) * (3 / 4 : ℝ) ^ m := by
              rw [mul_assoc, ← mul_pow]; norm_num
          _ ≤ 2 * (3 / 4 : ℝ) ^ m := mul_le_mul_of_nonneg_right hpow (by positivity)
      have h1_sum : Summable (fun m : ℕ => (1 : ℝ) * x ^ m) := by
        simpa using summable_geometric_of_abs_lt_one (by linarith)
      exact (ha_sum.sub h1_sum).congr fun m => by ring
    have htail_zero : ∀ x : ℝ, 0 < x → x < 1 / 2 →
        (a k - 1) + x * ∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m = 0 := by
      intro x hx0 hx1
      have hxabs : |x| < 1 / 2 := by rw [abs_of_pos hx0]; exact hx1
      have htot : (∑' m : ℕ, (a m - 1) * x ^ m) = 0 := by
        have ha_sum : Summable (fun m : ℕ => a m * x ^ m) := by
          have := (hdiff_sum x hxabs).add (summable_geometric_of_abs_lt_one (by linarith))
          exact this.congr fun m => by ring
        have h1_sum : Summable (fun m : ℕ => x ^ m) :=
          summable_geometric_of_abs_lt_one (by linarith)
        calc (∑' m : ℕ, (a m - 1) * x ^ m)
            = (∑' m : ℕ, a m * x ^ m) - (∑' m : ℕ, x ^ m) := by
              rw [← ha_sum.tsum_sub h1_sum]; congr 1; ext m; ring
          _ = 0 := sub_eq_zero.2 (hsum_eq x hxabs)
      rw [← (hdiff_sum x hxabs).sum_add_tsum_nat_add (k + 1)] at htot
      have hfin : ∑ m ∈ range (k + 1), (a m - 1) * x ^ m = (a k - 1) * x ^ k := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ m ∈ range k, (a m - 1) * x ^ m = 0 :=
          Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.1 hm), sub_self, zero_mul]
        rw [hprev, zero_add]
      rw [hfin] at htot
      have htail : (∑' m : ℕ, (a (m + (k + 1)) - 1) * x ^ (m + (k + 1))) =
          x ^ k * (x * ∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        congr 1; ext m
        have hpow : x ^ (m + (k + 1)) = x ^ k * (x * x ^ m) := by
          rw [pow_add, pow_succ]; ring
        rw [hpow, Nat.add_assoc]; ring
      rw [htail] at htot
      have hfac : x ^ k * ((a k - 1) + x * ∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m) = 0 := by
        linarith
      exact (mul_eq_zero.1 hfac).resolve_left (pow_ne_zero k hx0.ne')
    -- Bound the tail uniformly for `0 < x < 1/4` to conclude `a k - 1 = 0`!
    by_contra hne
    have hpos : 0 < |a k - 1| := abs_pos.2 (sub_ne_zero.2 hne)
    let B : ℝ := ∑' m : ℕ, ((m + k + 1 : ℝ) + 2) * (1 / 4 : ℝ) ^ m
    have hB_sum : Summable (fun m : ℕ => ((m + k + 1 : ℝ) + 2) * (1 / 4 : ℝ) ^ m) := by
      have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        (hgeom.mul_left (((k : ℝ) + 3) * 2))
      have hlin : ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 2 := by
        clear hne hpos htail_zero hdiff_sum ih n hsum_eq hsq_eq hode hf_deriv hsum_f' hsum_f f f' a ha_le
        induction m with
        | zero => norm_num
        | succ m ihm =>
          have hstep : (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
            rw [pow_succ, Nat.cast_succ]
            have hpos : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
            nlinarith
          exact hstep.trans ihm
      calc ((m + k + 1 : ℝ) + 2) * (1 / 4 : ℝ) ^ m
          ≤ (((k : ℝ) + 3) * ((m : ℝ) + 1)) * (1 / 4 : ℝ) ^ m := by
            gcongr; nlinarith
        _ = ((k : ℝ) + 3) * (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by
            have h14 : (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            rw [h14]; ring
        _ ≤ ((k : ℝ) + 3) * 2 * (1 / 2 : ℝ) ^ m := by gcongr
    have hB_nn : 0 ≤ B := tsum_nonneg fun _ => by positivity
    let x : ℝ := min (1 / 4) (|a k - 1| / (2 * (B + 1)))
    have hx0 : 0 < x := lt_min (by norm_num) (by positivity)
    have hx14 : x ≤ 1 / 4 := min_le_left _ _
    have hx12 : x < 1 / 2 := lt_of_le_of_lt hx14 (by norm_num)
    have hx_bd : x * B < |a k - 1| := by
      have hx2 : x ≤ |a k - 1| / (2 * (B + 1)) := min_le_right _ _
      calc x * B ≤ (|a k - 1| / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right hx2 hB_nn
        _ < |a k - 1| := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have htail_bd : |∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m| ≤ B := by
      have hterm_le : ∀ m : ℕ, ‖(a (m + k + 1) - 1) * x ^ m‖ ≤
          ((m + k + 1 : ℝ) + 2) * (1 / 4 : ℝ) ^ m := by
        intro m
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
        have h1 : |a (m + k + 1) - 1| ≤ (m + k + 1 : ℝ) + 2 := by
          have htri := abs_sub (a (m + k + 1)) 1
          have hle := ha_le (m + k + 1)
          rw [abs_one] at htri
          push_cast at hle
          linarith
        exact mul_le_mul h1 (pow_le_pow_left₀ hx0.le hx14 m) (by positivity) (by positivity)
      have hnorm_sum : Summable (fun m : ℕ => ‖(a (m + k + 1) - 1) * x ^ m‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hB_sum
      calc |∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m|
          = ‖∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖(a (m + k + 1) - 1) * x ^ m‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ B := hnorm_sum.tsum_le_tsum hterm_le hB_sum
    have hzero := htail_zero x hx0 hx12
    have hcontra : |a k - 1| ≤ x * B := by
      have heq : a k - 1 = -(x * ∑' m : ℕ, (a (m + k + 1) - 1) * x ^ m) := by linarith
      rw [heq, abs_neg, abs_mul, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left htail_bd hx0.le
    linarith

/-- Complex power series `f(ζ) = ∑' k, c_k ζ^k` satisfies `f(ζ)^2 = (1 - ζ)⁻¹` for `‖ζ‖ < 1`. -/
lemma cCoeff_complex_tsum_sq {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    (∑' k : ℕ, (cCoeff k : ℂ) * ζ ^ k) ^ 2 = (1 - ζ)⁻¹ := by
  have hnorm : Summable (fun k : ℕ => ‖(cCoeff k : ℂ) * ζ ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg ζ) hζ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cCoeff_pos k), norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg ζ) k) (cCoeff_le_one k)
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm]
  have hterm : ∀ n : ℕ,
      (∑ j ∈ range (n + 1), ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * ζ ^ (n - j))) = ζ ^ n := by
    intro n
    have h1 : ∀ j ∈ range (n + 1),
        ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * ζ ^ (n - j)) =
          ((cCoeff j * cCoeff (n - j) : ℝ) : ℂ) * ζ ^ n := by
      intro j hj
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn, Complex.ofReal_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Complex.ofReal_sum,
      sum_cCoeff_mul_cCoeff n, Complex.ofReal_one, one_mul]
  simp_rw [hterm]
  exact tsum_geometric_of_norm_lt_one hζ

/-- Euclidean radial distance `r(z) = √(z.1² + z.2²)`. -/
def rad (z : ℝ × ℝ) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

lemma rad_nonneg (z : ℝ × ℝ) : 0 ≤ rad z := Real.sqrt_nonneg _

lemma rad_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < rad z := by
  refine Real.sqrt_pos.2 ?_
  by_contra h
  push Not at h
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact hz (Prod.ext h1 h2)

lemma rad_neg (z : ℝ × ℝ) : rad (-z) = rad z := by
  simp [rad]

lemma rad_smul {s : ℝ} (hs : 0 ≤ s) (z : ℝ × ℝ) : rad (s • z) = s * rad z := by
  change √((s * z.1) ^ 2 + (s * z.2) ^ 2) = s * √(z.1 ^ 2 + z.2 ^ 2)
  rw [show (s * z.1) ^ 2 + (s * z.2) ^ 2 = s ^ 2 * (z.1 ^ 2 + z.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- Unit complex direction `ω(u, v) = (-v + i u) / √(u² + v²)`. -/
def unitDir (z : ℝ × ℝ) : ℂ :=
  (((-z.2 : ℝ) : ℂ) + Complex.I * (z.1 : ℂ)) / (rad z : ℂ)

lemma norm_unitDir {z : ℝ × ℝ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  have hr : 0 < rad z := rad_pos hz
  dsimp only [unitDir]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hnum : ‖(((-z.2 : ℝ) : ℂ) + Complex.I * (z.1 : ℂ))‖ = rad z := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, neg_mul_neg]
    dsimp only [rad]; congr 1; ring
  rw [hnum, div_self hr.ne']

lemma unitDir_neg (z : ℝ × ℝ) : unitDir (-z) = -unitDir z := by
  rcases z with ⟨u, v⟩
  dsimp only [unitDir]
  rw [rad_neg]
  change (((-(-v) : ℝ) : ℂ) + Complex.I * ((-u : ℝ) : ℂ)) / (rad (u, v) : ℂ) =
    -(((((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) / (rad (u, v) : ℂ)))
  push_cast; ring

lemma unitDir_smul {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) : unitDir (s • z) = unitDir z := by
  rcases z with ⟨u, v⟩
  dsimp only [unitDir]
  rw [rad_smul hs.le]
  change (((-(s * v) : ℝ) : ℂ) + Complex.I * ((s * u : ℝ) : ℂ)) / ((s * rad (u, v) : ℝ) : ℂ) =
    ((((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) / (rad (u, v) : ℂ))
  push_cast
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  by_cases hr : (rad (u, v) : ℂ) = 0
  · simp [hr]
  · field_simp [hsC, hr]

/-- The degree-`n` angular Legendre profile `Lpoly n z = P_n(-z.2 / r(z))`, expressed via
the central binomial Cauchy product `∑_{j=0}^n c_j c_{n-j} Re(ω(z)^j conj(ω(z))^{n-j})`. -/
def Lpoly (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) *
    (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re

lemma abs_Lpoly_le_one (n : ℕ) {z : ℝ × ℝ} (hz : z ≠ 0) : |Lpoly n z| ≤ 1 := by
  have hω : ‖unitDir z‖ = 1 := norm_unitDir hz
  calc |Lpoly n z|
      ≤ ∑ j ∈ range (n + 1), |cCoeff j * cCoeff (n - j) *
          (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _))]
        have hre : |(unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| ≤ 1 := by
          calc |(unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re|
              ≤ ‖unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)‖ := Complex.abs_re_le_norm _
            _ = ‖unitDir z‖ ^ j * ‖starRingEnd ℂ (unitDir z)‖ ^ (n - j) := by
                rw [norm_mul, norm_pow, norm_pow]
            _ = 1 := by rw [Complex.norm_conj, hω, one_pow, one_pow, mul_one]
        exact mul_le_of_le_one_right (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _)) hre
    _ = 1 := sum_cCoeff_mul_cCoeff n

lemma Lpoly_neg (n : ℕ) (z : ℝ × ℝ) : Lpoly n (-z) = (-1 : ℝ) ^ n * Lpoly n z := by
  dsimp only [Lpoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [unitDir_neg, map_neg]
  have hpow : (-unitDir z) ^ j * (-(starRingEnd ℂ (unitDir z))) ^ (n - j) =
      ((-1 : ℂ) ^ n) * (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)) := by
    rw [neg_eq_neg_one_mul (unitDir z), neg_eq_neg_one_mul (starRingEnd ℂ (unitDir z)),
      mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn]
  rw [hpow]
  have hre : (((-1 : ℂ) ^ n) * (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j))).re =
      (-1 : ℝ) ^ n * (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re := by
    have hcast : ((-1 : ℂ) ^ n) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre]; ring

lemma Lpoly_smul (n : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) : Lpoly n (s • z) = Lpoly n z := by
  simp [Lpoly, unitDir_smul hs]

lemma Lpoly_zero_deg {z : ℝ × ℝ} : Lpoly 0 z = 1 := by
  simp [Lpoly, cCoeff_zero]

/-- The degree-`n` radial kernel `K1 n z = r(z)⁻¹ ^ (n + 1) * Lpoly n z = (1/n!) ∂_2^n (1/|z|)`. -/
def K1 (n : ℕ) (z : ℝ × ℝ) : ℝ := (rad z)⁻¹ ^ (n + 1) * Lpoly n z

lemma abs_K1_le (n : ℕ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    |K1 n z| ≤ (rad z)⁻¹ ^ (n + 1) := by
  have hr : 0 < rad z := rad_pos hz
  dsimp only [K1]
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.2 hr) _)]
  exact mul_le_of_le_one_right (by positivity) (abs_Lpoly_le_one n hz)

lemma K1_neg (n : ℕ) (z : ℝ × ℝ) : K1 n (-z) = (-1 : ℝ) ^ n * K1 n z := by
  dsimp only [K1]; rw [rad_neg, Lpoly_neg]; ring

lemma K1_smul (n : ℕ) {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    K1 n (s • z) = s⁻¹ ^ (n + 1) * K1 n z := by
  dsimp only [K1]; rw [rad_smul hs.le, mul_inv, mul_pow, Lpoly_smul n hs]; ring

/-- **Main Legendre / binomial radial expansion:**
For `z = (u, v) ≠ 0` and `|t| < r(z)`,
`1 / √(u² + (v + t)²) = ∑' n : ℕ, K1 n (u, v) * t ^ n`. -/
theorem hasSum_inv_sqrt_add {u v t : ℝ} (hz : (u, v) ≠ (0, 0)) (ht : |t| < rad (u, v)) :
    HasSum (fun n : ℕ => K1 n (u, v) * t ^ n) (1 / √(u ^ 2 + (v + t) ^ 2)) := by
  have hr : 0 < rad (u, v) := rad_pos hz
  let w : ℝ := t / rad (u, v)
  have hw : |w| < 1 := by
    dsimp only [w]; rw [abs_div, abs_of_pos hr, div_lt_one hr]; exact ht
  let ζ : ℂ := (w : ℂ) * unitDir (u, v)
  have hζ_norm : ‖ζ‖ < 1 := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir hz, mul_one]
    exact hw
  -- `‖1 - ζ‖² = (u² + (v + t)²) / r²`
  have h1sub_norm : ‖(1 : ℂ) - ζ‖ = √(u ^ 2 + (v + t) ^ 2) / rad (u, v) := by
    have hre : ((1 : ℂ) - ζ).re = 1 + v * t / (rad (u, v)) ^ 2 := by
      have hdiv : ζ =
          ((-(v * t) / (rad (u, v)) ^ 2 : ℝ) : ℂ) + Complex.I * ((u * t / (rad (u, v)) ^ 2 : ℝ) : ℂ) := by
        dsimp only [ζ, w, unitDir]
        push_cast
        have hrC : (rad (u, v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        field_simp [hrC]
      rw [hdiv]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have him : ((1 : ℂ) - ζ).im = -(u * t / (rad (u, v)) ^ 2) := by
      have hdiv : ζ =
          ((-(v * t) / (rad (u, v)) ^ 2 : ℝ) : ℂ) + Complex.I * ((u * t / (rad (u, v)) ^ 2 : ℝ) : ℂ) := by
        dsimp only [ζ, w, unitDir]
        push_cast
        have hrC : (rad (u, v) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        field_simp [hrC]
      rw [hdiv]
      simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      ring
    have hsq : (rad (u, v)) ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    have halg : (1 + v * t / (rad (u, v)) ^ 2) * (1 + v * t / (rad (u, v)) ^ 2) +
        -(u * t / (rad (u, v)) ^ 2) * -(u * t / (rad (u, v)) ^ 2) =
        (u ^ 2 + (v + t) ^ 2) / (rad (u, v)) ^ 2 := by
      have hr2 : (rad (u, v)) ^ 2 ≠ 0 := (pow_pos hr 2).ne'
      field_simp [hr2]
      nlinarith [hsq]
    rw [halg, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  -- `‖∑' k, c_k ζ^k‖² = ‖1 - ζ‖⁻¹ = rad(u,v) / √(u² + (v+t)²)`
  let S : ℂ := ∑' k : ℕ, (cCoeff k : ℂ) * ζ ^ k
  have hS_norm_sq : ‖S‖ ^ 2 = rad (u, v) / √(u ^ 2 + (v + t) ^ 2) := by
    have h1 := cCoeff_complex_tsum_sq hζ_norm
    have h2 : ‖S ^ 2‖ = ‖(1 - ζ)⁻¹‖ := congrArg norm h1
    rw [norm_pow, norm_inv, h1sub_norm, inv_div] at h2
    exact h2
  -- Expand `‖S‖² = (S * conj S).re` via Cauchy product of `S` and `conj S`!
  have hnorm_a : Summable (fun k : ℕ => ‖(cCoeff k : ℂ) * ζ ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg ζ) hζ_norm)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cCoeff_pos k), norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg ζ) k) (cCoeff_le_one k)
  have hnorm_b : Summable (fun k : ℕ => ‖(cCoeff k : ℂ) * (starRingEnd ℂ ζ) ^ k‖) := by
    refine hnorm_a.congr fun k => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
  have hconj_S : starRingEnd ℂ S = ∑' k : ℕ, (cCoeff k : ℂ) * (starRingEnd ℂ ζ) ^ k := by
    dsimp only [S]
    rw [Complex.conj_tsum]
    congr 1; ext k
    simp [map_mul, map_pow]
  have hprod_eq : S * starRingEnd ℂ S =
      ∑' n : ℕ, ∑ j ∈ range (n + 1),
        ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ζ) ^ (n - j)) := by
    rw [hconj_S]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm_a hnorm_b
  have hprod_sum : Summable (fun n : ℕ => ∑ j ∈ range (n + 1),
      ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ζ) ^ (n - j))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ‖ζ‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg ζ) hζ_norm) fun n => ?_
    calc ‖∑ j ∈ range (n + 1),
            ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ζ) ^ (n - j))‖
        ≤ ∑ j ∈ range (n + 1),
            ‖((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ζ) ^ (n - j))‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) * ‖ζ‖ ^ n := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (cCoeff_pos _), abs_of_pos (cCoeff_pos _),
            norm_pow, norm_pow, Complex.norm_conj]
          calc cCoeff j * ‖ζ‖ ^ j * (cCoeff (n - j) * ‖ζ‖ ^ (n - j))
              = cCoeff j * cCoeff (n - j) * (‖ζ‖ ^ j * ‖ζ‖ ^ (n - j)) := by ring
            _ = cCoeff j * cCoeff (n - j) * ‖ζ‖ ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
      _ = ‖ζ‖ ^ n := by rw [← Finset.sum_mul, sum_cCoeff_mul_cCoeff n, one_mul]
  have hre_hasSum : HasSum (fun n : ℕ => (∑ j ∈ range (n + 1),
      ((cCoeff j : ℂ) * ζ ^ j) * ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ζ) ^ (n - j))).re)
      (S * starRingEnd ℂ S).re := by
    rw [hprod_eq]
    exact Complex.reCLM.hasSum hprod_sum.hasSum
  have hre_lhs : (S * starRingEnd ℂ S).re = ‖S‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_re _
  rw [hre_lhs, hS_norm_sq] at hre_hasSum
  -- Multiply by `(rad (u, v))⁻¹` and simplify each term!
  have hscaled := hre_hasSum.mul_left (rad (u, v))⁻¹
  have hrhs : (rad (u, v))⁻¹ * (rad (u, v) / √(u ^ 2 + (v + t) ^ 2)) = 1 / √(u ^ 2 + (v + t) ^ 2) := by
    field_simp [hr.ne']
  rw [hrhs] at hscaled
  refine hscaled.congr_fun fun n => ?_
  dsimp only [K1, Lpoly, ζ]
  rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hterm_re :
      (((cCoeff j : ℂ) * ((w : ℂ) * unitDir (u, v)) ^ j) *
        ((cCoeff (n - j) : ℂ) * (starRingEnd ℂ ((w : ℂ) * unitDir (u, v))) ^ (n - j))).re =
      cCoeff j * cCoeff (n - j) * w ^ n *
        (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re := by
    rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
    have hrew : ((cCoeff j : ℂ) * ((w : ℂ) ^ j * unitDir (u, v) ^ j)) *
        ((cCoeff (n - j) : ℂ) * ((w : ℂ) ^ (n - j) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j))) =
        (((cCoeff j * cCoeff (n - j) * w ^ n : ℝ) : ℂ)) *
          (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) := by
      have hpow : (w : ℂ) ^ j * (w : ℂ) ^ (n - j) = (w : ℂ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      push_cast
      calc (cCoeff j : ℂ) * ((w : ℂ) ^ j * unitDir (u, v) ^ j) *
            ((cCoeff (n - j) : ℂ) * ((w : ℂ) ^ (n - j) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)))
          = (cCoeff j : ℂ) * (cCoeff (n - j) : ℂ) * ((w : ℂ) ^ j * (w : ℂ) ^ (n - j)) *
              (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) := by ring
        _ = (cCoeff j : ℂ) * (cCoeff (n - j) : ℂ) * (w : ℂ) ^ n *
              (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) := by rw [hpow]
    rw [hrew, Complex.re_ofReal_mul]
  rw [hterm_re]
  dsimp only [w]
  rw [div_pow, pow_succ']
  ring

theorem inv_sqrt_add_eq_tsum {u v t : ℝ} (hz : (u, v) ≠ (0, 0)) (ht : |t| < rad (u, v)) :
    1 / √(u ^ 2 + (v + t) ^ 2) = ∑' n : ℕ, K1 n (u, v) * t ^ n :=
  (hasSum_inv_sqrt_add hz ht).tsum_eq.symm

/-- Explicit horizontal derivative `K2 n (u, v) = ∂_u (K1 n) (u, v)` for `(u, v) ≠ 0`. -/
def K2 (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) *
    (-(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
        (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re +
      (if j = 0 then 0 else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) +
      (if n - j = 0 then 0 else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re))

/-- `HasDerivAt (fun u => K1 n (u, v)) (K2 n (u, v)) u` whenever `(u, v) ≠ (0, 0)`. -/
lemma hasDerivAt_K1_fst (n : ℕ) {u v : ℝ} (hz : (u, v) ≠ (0, 0)) :
    HasDerivAt (fun s : ℝ => K1 n (s, v)) (K2 n (u, v)) u := by
  have hr : 0 < rad (u, v) := rad_pos hz
  have hu2v2 : 0 < u ^ 2 + v ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ u ^ 2 + v ^ 2 by positivity)
    dsimp only [rad] at hr
    nlinarith
  -- Near `u`, `(s, v) ≠ (0, 0)`, and `K1 n (s, v) = ∑ j, c_j c_{n-j} * (s² + v²)^(-(2n+1)/2) * Re(A_j(s) * B_j(s))`
  let A : ℕ → ℝ → ℂ := fun j s => (((-v : ℝ) : ℂ) + Complex.I * (s : ℂ)) ^ j
  let B : ℕ → ℝ → ℂ := fun j s => (((-v : ℝ) : ℂ) - Complex.I * (s : ℂ)) ^ (n - j)
  let R : ℝ → ℝ := fun s => (s ^ 2 + v ^ 2) ^ (-((2 * (n : ℝ) + 1) / 2))
  have hterm_eq : ∀ᶠ s in 𝓝 u,
      K1 n (s, v) = ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) * (R s * (A j s * B j s).re) := by
    have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + v ^ 2} :=
      isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
    filter_upwards [hopen.mem_nhds hu2v2] with s hs
    have hrs : 0 < rad (s, v) := Real.sqrt_pos.2 hs
    dsimp only [K1, Lpoly, unitDir, R, A, B]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hconj : starRingEnd ℂ ((((-v : ℝ) : ℂ) + Complex.I * (s : ℂ)) / (rad (s, v) : ℂ)) =
        (((-v : ℝ) : ℂ) - Complex.I * (s : ℂ)) / (rad (s, v) : ℂ) := by
      simp [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    rw [hconj, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hjn]
    have hdiv_re : (((((-v : ℝ) : ℂ) + Complex.I * (s : ℂ)) ^ j *
          (((-v : ℝ) : ℂ) - Complex.I * (s : ℂ)) ^ (n - j)) / (rad (s, v) : ℂ) ^ n).re =
        (rad (s, v))⁻¹ ^ n * ((((-v : ℝ) : ℂ) + Complex.I * (s : ℂ)) ^ j *
          (((-v : ℝ) : ℂ) - Complex.I * (s : ℂ)) ^ (n - j)).re := by
      rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul, inv_pow]
    rw [hdiv_re]
    have hR_eq : (s ^ 2 + v ^ 2) ^ (-((2 * (n : ℝ) + 1) / 2)) = (rad (s, v))⁻¹ ^ (n + 1) * (rad (s, v))⁻¹ ^ n := by
      rw [← pow_add, inv_pow, ← Real.rpow_natCast (rad (s, v)), ← Real.rpow_neg hrs.le]
      dsimp only [rad]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
      congr 1; push_cast; ring
    rw [hR_eq]; ring
  -- Differentiate `R`
  have hR_deriv : HasDerivAt R (-(2 * (n : ℝ) + 1) * u * (rad (u, v))⁻¹ ^ (2 * n + 3)) u := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * u) u := by
      simpa [pow_one] using (hasDerivAt_pow 2 u).add_const (v ^ 2)
    have h2 := h1.rpow_const (p := -((2 * (n : ℝ) + 1) / 2)) (Or.inl hu2v2.ne')
    convert h2 using 1
    have hpow : (u ^ 2 + v ^ 2) ^ (-((2 * (n : ℝ) + 1) / 2) - 1) = (rad (u, v))⁻¹ ^ (2 * n + 3) := by
      rw [inv_pow, ← Real.rpow_natCast (rad (u, v)), ← Real.rpow_neg hr.le]
      dsimp only [rad]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu2v2.le]
      congr 1; push_cast; ring
    rw [hpow]; ring
  -- Differentiate `A j` and `B j`
  have hA_deriv : ∀ j : ℕ, HasDerivAt (A j)
      (if j = 0 then 0 else (j : ℂ) * Complex.I * (((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) ^ (j - 1)) u := by
    intro j
    have hlin : HasDerivAt (fun s : ℝ => ((-v : ℝ) : ℂ) + Complex.I * (s : ℂ)) Complex.I u := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.const_mul Complex.I).const_add ((-v : ℝ) : ℂ)
    cases j with
    | zero => simp [A, hasDerivAt_const]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      convert hlin.fun_pow (j + 1) using 1
      push_cast; ring
  have hB_deriv : ∀ j : ℕ, HasDerivAt (B j)
      (if n - j = 0 then 0 else -(((n - j : ℕ) : ℂ) * Complex.I *
        (((-v : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ (n - j - 1))) u := by
    intro j
    have hlin : HasDerivAt (fun s : ℝ => ((-v : ℝ) : ℂ) - Complex.I * (s : ℂ)) (-Complex.I) u := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      simpa using (hasDerivAt_const u ((-v : ℝ) : ℂ)).fun_sub (h1.const_mul Complex.I)
    rcases Nat.eq_zero_or_pos (n - j) with h0 | hpos
    · simp [B, h0, hasDerivAt_const]
    · have hne : n - j ≠ 0 := hpos.ne'
      simp only [hne, ↓reduceIte]
      convert hlin.fun_pow (n - j) using 1
      ring
  have hsum_deriv : HasDerivAt (fun s : ℝ => ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) *
      (R s * (A j s * B j s).re)) (K2 n (u, v)) u := by
    dsimp only [K2]
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hAB := (hA_deriv j).fun_mul (hB_deriv j)
    have hAB_re : HasDerivAt (fun s => (A j s * B j s).re)
        (((if j = 0 then 0 else (j : ℂ) * Complex.I * (((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) ^ (j - 1)) * B j u +
          A j u * (if n - j = 0 then 0 else -(((n - j : ℕ) : ℂ) * Complex.I *
            (((-v : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ (n - j - 1)))).re) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hAB
    have hprod := (hR_deriv.fun_mul hAB_re).const_mul (cCoeff j * cCoeff (n - j))
    convert hprod using 1
    congr 1
    -- Algebraically identify each of the 3 terms using `A j u = r^j ω^j` and `B j u = r^(n-j) conj(ω)^(n-j)`!
    have hconj_u : starRingEnd ℂ (unitDir (u, v)) =
        (((-v : ℝ) : ℂ) - Complex.I * (u : ℂ)) / (rad (u, v) : ℂ) := by
      dsimp only [unitDir]
      simp [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    have hAu : ∀ k : ℕ, (((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) ^ k =
        ((rad (u, v) ^ k : ℝ) : ℂ) * unitDir (u, v) ^ k := by
      intro k
      dsimp only [unitDir]
      rw [div_pow, Complex.ofReal_pow]
      have hrC : (rad (u, v) : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.2 hr.ne')
      field_simp [hrC]
    have hBu : ∀ k : ℕ, (((-v : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ k =
        ((rad (u, v) ^ k : ℝ) : ℂ) * (starRingEnd ℂ (unitDir (u, v))) ^ k := by
      intro k
      rw [hconj_u, div_pow, Complex.ofReal_pow]
      have hrC : (rad (u, v) : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.2 hr.ne')
      field_simp [hrC]
    have hRu : R u = (rad (u, v))⁻¹ ^ (2 * n + 1) := by
      dsimp only [R]
      rw [inv_pow, ← Real.rpow_natCast (rad (u, v)), ← Real.rpow_neg hr.le]
      dsimp only [rad]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu2v2.le]
      congr 1; push_cast; ring
    have hterm1 : -(2 * (n : ℝ) + 1) * u * (rad (u, v))⁻¹ ^ (2 * n + 3) * (A j u * B j u).re =
        -(2 * (n : ℝ) + 1) * u * (rad (u, v))⁻¹ ^ (n + 3) *
          (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re := by
      dsimp only [A, B]
      rw [hAu j, hBu (n - j)]
      have hrew : ((rad (u, v) ^ j : ℝ) : ℂ) * unitDir (u, v) ^ j *
          (((rad (u, v) ^ (n - j) : ℝ) : ℂ) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) =
          ((rad (u, v) ^ n : ℝ) : ℂ) * (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) := by
        rw [show rad (u, v) ^ n = rad (u, v) ^ j * rad (u, v) ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hjn],
          Complex.ofReal_mul]; ring
      rw [hrew, Complex.re_ofReal_mul]
      have hpow_cancel : (rad (u, v))⁻¹ ^ (2 * n + 3) * rad (u, v) ^ n = (rad (u, v))⁻¹ ^ (n + 3) := by
        rw [show 2 * n + 3 = (n + 3) + n by omega, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hr.ne', one_pow, mul_one]
      calc -(2 * (n : ℝ) + 1) * u * (rad (u, v))⁻¹ ^ (2 * n + 3) *
            (rad (u, v) ^ n * (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re)
          = -(2 * (n : ℝ) + 1) * u * ((rad (u, v))⁻¹ ^ (2 * n + 3) * rad (u, v) ^ n) *
              (unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re := by ring
        _ = _ := by rw [hpow_cancel]
    have hterm2 : R u * ((if j = 0 then (0 : ℂ) else (j : ℂ) * Complex.I * (((-v : ℝ) : ℂ) + Complex.I * (u : ℂ)) ^ (j - 1)) * B j u).re =
        if j = 0 then 0 else (j : ℝ) * (rad (u, v))⁻¹ ^ (n + 2) *
          (Complex.I * unitDir (u, v) ^ (j - 1) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp only [hj0, ↓reduceIte, B]
        rw [hAu (j - 1), hBu (n - j), hRu]
        have hsum_exp : j - 1 + (n - j) = n - 1 := by omega
        have hrew : (j : ℂ) * Complex.I * (((rad (u, v) ^ (j - 1) : ℝ) : ℂ) * unitDir (u, v) ^ (j - 1)) *
            (((rad (u, v) ^ (n - j) : ℝ) : ℂ) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) =
            (((j : ℝ) * rad (u, v) ^ (n - 1) : ℝ) : ℂ) *
              (Complex.I * unitDir (u, v) ^ (j - 1) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)) := by
          rw [show rad (u, v) ^ (n - 1) = rad (u, v) ^ (j - 1) * rad (u, v) ^ (n - j) by
            rw [← pow_add, hsum_exp]]
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
        have hpow_cancel : (rad (u, v))⁻¹ ^ (2 * n + 1) * rad (u, v) ^ (n - 1) = (rad (u, v))⁻¹ ^ (n + 2) := by
          have hn1 : 1 ≤ n := by omega
          rw [show 2 * n + 1 = (n + 2) + (n - 1) by omega, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hr.ne', one_pow, mul_one]
        calc (rad (u, v))⁻¹ ^ (2 * n + 1) *
              ((j : ℝ) * rad (u, v) ^ (n - 1) *
                (Complex.I * unitDir (u, v) ^ (j - 1) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re)
            = (j : ℝ) * ((rad (u, v))⁻¹ ^ (2 * n + 1) * rad (u, v) ^ (n - 1)) *
                (Complex.I * unitDir (u, v) ^ (j - 1) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j)).re := by ring
          _ = _ := by rw [hpow_cancel]
    have hterm3 : R u * (A j u * (if n - j = 0 then (0 : ℂ) else -(((n - j : ℕ) : ℂ) * Complex.I *
            (((-v : ℝ) : ℂ) - Complex.I * (u : ℂ)) ^ (n - j - 1)))).re =
        if n - j = 0 then 0 else -((n - j : ℕ) : ℝ) * (rad (u, v))⁻¹ ^ (n + 2) *
          (Complex.I * unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j - 1)).re := by
      by_cases hnj0 : n - j = 0
      · simp [hnj0]
      · simp only [hnj0, ↓reduceIte, A]
        rw [hAu j, hBu (n - j - 1), hRu]
        have hsum_exp : j + (n - j - 1) = n - 1 := by omega
        have hrew : ((rad (u, v) ^ j : ℝ) : ℂ) * unitDir (u, v) ^ j *
            -(((n - j : ℕ) : ℂ) * Complex.I *
              (((rad (u, v) ^ (n - j - 1) : ℝ) : ℂ) * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j - 1))) =
            ((-((n - j : ℕ) : ℝ) * rad (u, v) ^ (n - 1) : ℝ) : ℂ) *
              (Complex.I * unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j - 1)) := by
          rw [show rad (u, v) ^ (n - 1) = rad (u, v) ^ j * rad (u, v) ^ (n - j - 1) by
            rw [← pow_add, hsum_exp]]
          push_cast; ring
        rw [hrew, Complex.re_ofReal_mul]
        have hpow_cancel : (rad (u, v))⁻¹ ^ (2 * n + 1) * rad (u, v) ^ (n - 1) = (rad (u, v))⁻¹ ^ (n + 2) := by
          have hn1 : 1 ≤ n := by omega
          rw [show 2 * n + 1 = (n + 2) + (n - 1) by omega, pow_add, mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hr.ne', one_pow, mul_one]
        calc (rad (u, v))⁻¹ ^ (2 * n + 1) *
              (-((n - j : ℕ) : ℝ) * rad (u, v) ^ (n - 1) *
                (Complex.I * unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j - 1)).re)
            = -((n - j : ℕ) : ℝ) * ((rad (u, v))⁻¹ ^ (2 * n + 1) * rad (u, v) ^ (n - 1)) *
                (Complex.I * unitDir (u, v) ^ j * (starRingEnd ℂ (unitDir (u, v))) ^ (n - j - 1)).re := by ring
          _ = _ := by rw [hpow_cancel]
    rw [Complex.add_re, mul_add, hterm1, hterm2, hterm3]
    ring
  exact hsum_deriv.congr_of_eventuallyEq hterm_eq

/-- Sharp bound `|K2 n z| ≤ (3 * n + 1) * r(z)⁻¹ ^ (n + 2)` for `z ≠ 0`. -/
lemma abs_K2_le (n : ℕ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    |K2 n z| ≤ (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
  have hr : 0 < rad z := rad_pos hz
  have hω : ‖unitDir z‖ = 1 := norm_unitDir hz
  have hz1_le : |z.1| ≤ rad z := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
  have hre_le : ∀ a b : ℕ, |(unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b).re| ≤ 1 := fun a b => by
    calc |(unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b).re|
        ≤ ‖unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, hω, one_pow, one_pow, mul_one]
  have hIre_le : ∀ a b : ℕ, |(Complex.I * unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b).re| ≤ 1 := fun a b => by
    calc |(Complex.I * unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b).re|
        ≤ ‖Complex.I * unitDir z ^ a * (starRingEnd ℂ (unitDir z)) ^ b‖ := Complex.abs_re_le_norm _
      _ = 1 := by
          rw [norm_mul, norm_mul, Complex.norm_I, norm_pow, norm_pow, Complex.norm_conj, hω,
            one_pow, one_pow, mul_one, mul_one]
  dsimp only [K2]
  calc |∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) * _|
      ≤ ∑ j ∈ range (n + 1), |cCoeff j * cCoeff (n - j) * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (n + 1), cCoeff j * cCoeff (n - j) * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (cCoeff_nonneg _) (cCoeff_nonneg _))
        have h1 : |-(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
            (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| ≤
            (2 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1),
            abs_of_pos (by positivity : 0 < (rad z)⁻¹ ^ (n + 3))]
          have hcancel : rad z * (rad z)⁻¹ ^ (n + 3) = (rad z)⁻¹ ^ (n + 2) := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
          calc (2 * (n : ℝ) + 1) * |z.1| * (rad z)⁻¹ ^ (n + 3) *
                |(unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re|
              ≤ (2 * (n : ℝ) + 1) * rad z * (rad z)⁻¹ ^ (n + 3) * 1 := by
                gcongr; exact hre_le j (n - j)
            _ = (2 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
                rw [mul_one, mul_assoc, hcancel]
        have h2 : |if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
            (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| ≤
            (j : ℝ) * (rad z)⁻¹ ^ (n + 2) := by
          split_ifs
          · simp; positivity
          · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
              abs_of_pos (by positivity : 0 < (rad z)⁻¹ ^ (n + 2))]
            exact mul_le_of_le_one_right (by positivity) (hIre_le (j - 1) (n - j))
        have h3 : |if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
            (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re| ≤
            ((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) := by
          split_ifs
          · simp; positivity
          · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (n - j)),
              abs_of_pos (by positivity : 0 < (rad z)⁻¹ ^ (n + 2))]
            exact mul_le_of_le_one_right (by positivity) (hIre_le j (n - j - 1))
        have hnj_cast : (j : ℝ) + ((n - j : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hjn
        have htri : |-(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
              (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re +
            (if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
              (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) +
            (if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
              (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re)| ≤
            |-(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
              (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| +
            |if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
              (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re| +
            |if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
              (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hsum3 : (2 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) + (j : ℝ) * (rad z)⁻¹ ^ (n + 2) +
            ((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) = (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
          rw [← add_mul, ← add_mul]; congr 1; linarith
        exact htri.trans ((add_le_add (add_le_add h1 h2) h3).trans hsum3.le)
    _ = (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
        rw [← Finset.sum_mul, sum_cCoeff_mul_cCoeff n, one_mul]

/-- Exact opposite parity `K2 n (-z) = (-1) ^ (n + 1) * K2 n z`. -/
lemma K2_neg (n : ℕ) {z : ℝ × ℝ} (hz : z ≠ 0) :
    K2 n (-z) = (-1 : ℝ) ^ (n + 1) * K2 n z := by
  have hneg_ne : (-z.1, -z.2) ≠ (0, 0) := by
    intro h0; apply hz
    exact Prod.ext (neg_eq_zero.1 (congrArg Prod.fst h0)) (neg_eq_zero.1 (congrArg Prod.snd h0))
  have h1 : HasDerivAt (fun s : ℝ => K1 n (s, -z.2)) (K2 n (-z)) (-z.1) :=
    hasDerivAt_K1_fst n hneg_ne
  have h2 : HasDerivAt (fun s : ℝ => K1 n (-s, -z.2)) (-K2 n (-z)) z.1 := by
    simpa [Function.comp_def] using h1.comp z.1 (hasDerivAt_neg z.1)
  have heq : (fun s : ℝ => K1 n (-s, -z.2)) = fun s => (-1 : ℝ) ^ n * K1 n (s, z.2) := by
    ext s
    exact K1_neg n (s, z.2)
  rw [heq] at h2
  have h3 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ n * K1 n (s, z.2))
      ((-1 : ℝ) ^ n * K2 n z) z.1 :=
    (hasDerivAt_K1_fst n hz).const_mul ((-1 : ℝ) ^ n)
  have huniq := h2.unique h3
  rw [pow_succ]
  linarith

/-- Homogeneity `K2 n (s • z) = s⁻¹ ^ (n + 2) * K2 n z` for `s > 0`, `z ≠ 0`. -/
lemma K2_smul (n : ℕ) {s : ℝ} (hs : 0 < s) {z : ℝ × ℝ} (hz : z ≠ 0) :
    K2 n (s • z) = s⁻¹ ^ (n + 2) * K2 n z := by
  have h1 : HasDerivAt (fun u : ℝ => K1 n (u, s * z.2)) (K2 n (s • z)) (s * z.1) :=
    hasDerivAt_K1_fst n (by
      intro h0
      apply hz
      have h1 : s * z.1 = 0 := congrArg Prod.fst h0
      have h2 : s * z.2 = 0 := congrArg Prod.snd h0
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hs.ne') ((mul_eq_zero.1 h2).resolve_left hs.ne'))
  have h2 : HasDerivAt (fun u : ℝ => K1 n (s * u, s * z.2)) (K2 n (s • z) * s) z.1 := by
    have hlin : HasDerivAt (fun u : ℝ => s * u) s z.1 := by
      simpa using (hasDerivAt_id z.1).const_mul s
    exact h1.comp z.1 hlin
  have heq : (fun u : ℝ => K1 n (s * u, s * z.2)) = fun u => s⁻¹ ^ (n + 1) * K1 n (u, z.2) := by
    ext u; exact K1_smul n hs (u, z.2)
  rw [heq] at h2
  have h3 : HasDerivAt (fun u : ℝ => s⁻¹ ^ (n + 1) * K1 n (u, z.2))
      (s⁻¹ ^ (n + 1) * K2 n z) z.1 :=
    (hasDerivAt_K1_fst n hz).const_mul (s⁻¹ ^ (n + 1))
  have huniq := h2.unique h3
  have hmul : K2 n (s • z) = s⁻¹ * (s⁻¹ ^ (n + 1) * K2 n z) := by
    have := congrArg (fun x => s⁻¹ * x) huniq
    rw [mul_comm (K2 n (s • z)) s, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
    exact this
  rw [hmul, pow_succ']; ring

private lemma continuousOn_sum' {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `K1 n` on `ℝ² \ {0}`. -/
lemma continuousOn_K1 (n : ℕ) : ContinuousOn (K1 n) {(0 : ℝ × ℝ)}ᶜ := by
  have hrad_cont : Continuous rad :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_ne : ∀ z ∈ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)), rad z ≠ 0 :=
    fun z hz => (rad_pos hz).ne'
  have hdir_cont : ContinuousOn unitDir {(0 : ℝ × ℝ)}ᶜ := by
    refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp hrad_cont).continuousOn
      (fun z hz => Complex.ofReal_ne_zero.2 (hrad_ne z hz))
    exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
  refine ((hrad_cont.continuousOn.inv₀ hrad_ne).pow (n + 1)).mul ?_
  refine continuousOn_sum' _ fun j _ => ?_
  refine continuousOn_const.mul ?_
  exact Complex.continuous_re.comp_continuousOn
    ((hdir_cont.pow j).mul ((Complex.continuous_conj.comp_continuousOn hdir_cont).pow (n - j)))

/-- Continuity of `K2 n` on `ℝ² \ {0}`. -/
lemma continuousOn_K2 (n : ℕ) : ContinuousOn (K2 n) {(0 : ℝ × ℝ)}ᶜ := by
  have hrad_cont : Continuous rad :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_ne : ∀ z ∈ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)), rad z ≠ 0 :=
    fun z hz => (rad_pos hz).ne'
  have hdir_cont : ContinuousOn unitDir {(0 : ℝ × ℝ)}ᶜ := by
    refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp hrad_cont).continuousOn
      (fun z hz => Complex.ofReal_ne_zero.2 (hrad_ne z hz))
    exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
  have hconj_cont : ContinuousOn (fun z => starRingEnd ℂ (unitDir z)) {(0 : ℝ × ℝ)}ᶜ :=
    Complex.continuous_conj.comp_continuousOn hdir_cont
  unfold K2
  refine continuousOn_sum' _ fun j _ => continuousOn_const.mul ?_
  have ht1 : ContinuousOn (fun z => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
      (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {(0 : ℝ × ℝ)}ᶜ :=
    (((continuousOn_const.mul continuous_fst.continuousOn).mul
      ((hrad_cont.continuousOn.inv₀ hrad_ne).pow (n + 3))).mul
      (Complex.continuous_re.comp_continuousOn ((hdir_cont.pow j).mul (hconj_cont.pow (n - j)))))
  have ht2 : ContinuousOn (fun z => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {(0 : ℝ × ℝ)}ᶜ := by
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]; exact continuousOn_const
    · simp only [hj0, ↓reduceIte]
      exact (continuousOn_const.mul ((hrad_cont.continuousOn.inv₀ hrad_ne).pow (n + 2))).mul
        (Complex.continuous_re.comp_continuousOn
          ((continuousOn_const.mul (hdir_cont.pow (j - 1))).mul (hconj_cont.pow (n - j))))
  have ht3 : ContinuousOn (fun z => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
      (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) {(0 : ℝ × ℝ)}ᶜ := by
    by_cases hnj0 : n - j = 0
    · simp only [hnj0, ↓reduceIte]; exact continuousOn_const
    · simp only [hnj0, ↓reduceIte]
      exact (continuousOn_const.mul ((hrad_cont.continuousOn.inv₀ hrad_ne).pow (n + 2))).mul
        (Complex.continuous_re.comp_continuousOn
          ((continuousOn_const.mul (hdir_cont.pow j)).mul (hconj_cont.pow (n - j - 1))))
  exact (ht1.add ht2).add ht3

end SQG.Legendre
