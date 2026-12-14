/-
Self-contained Category C/D analytic lemmas for `Sqg/Strip/Finish.lean` and `Sqg/Strip/Assembly.lean`:

1. Uniform-in-`d` `D¹` and `D²` pointwise bounds for `Gcut ϱ d` away from the origin:
   `‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / (u.1² + u.2²)` and
   `‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖ ≤ K₂ / (u.1² + u.2²)^(3/2)`.
2. General `C^m` differentiation and derivative bounds for convolutions `z ↦ ∫ u, K u • F (z - u)`
   with integrable kernel `K` and `C^m`-bounded `F`.
3. **`Kd_Cm_bound_core`** (`sqg.tex` line 2484):
   `‖K_d W‖_{C^m} ≤ C_m (1 + log d) ‖W‖_{C^{m+1}}` via the smooth split
   `Gcut ϱ d = Gcut ϱ 1 + (Gcut ϱ d - Gcut ϱ 1)`.
4. **`gap_est_core`** (`sqg.tex` lines 2516–2521, `(e:gapest)`):
   `‖K_d(θ_Z - b)‖_{C¹({|Y| ≤ 3γ})} ≤ C ‖Z‖_∞` uniformly in `d ≥ 1` and `λ > 0`.
-/
import Sqg.Strip.Graphs

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Elementary bounds on `GevreyBump` derivatives and `Gcut ϱ d` -/

lemma sq_add_sq_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < u.1 ^ 2 + u.2 ^ 2 := by
  by_contra h
  push Not at h
  have h1 : u.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  have h2 : u.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  exact hu (Prod.ext h1 h2)

lemma gevreyBump_deriv_bound (ϱ : GevreyBump) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv k ϱ.toFun t‖ ≤ M := by
  obtain ⟨C, hbd⟩ := ϱ.gevrey
  refine ⟨max 0 (C ^ (k + 1) * (k.factorial : ℝ) ^ 2), le_max_left _ _, fun t => ?_⟩
  have h := hbd k t
  rw [Real.norm_eq_abs]
  exact h.trans (le_max_right _ _)

lemma gevreyBump_eq_zero_of_abs_ge_one (ϱ : GevreyBump) {t : ℝ} (ht : 1 ≤ |t|) :
    ϱ.toFun t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  exact hsupp t (by linarith)

lemma gevreyBump_deriv_eq_zero_of_abs_ge_one (ϱ : GevreyBump) {t : ℝ} (ht : 1 ≤ |t|) :
    deriv ϱ.toFun t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hopen : {x : ℝ | r < |x|} ∈ 𝓝 t :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (show r < |t| by linarith)
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with x hx
    exact hsupp x hx.le
  rw [hev.deriv_eq, deriv_const]

lemma gevreyBump_deriv2_eq_zero_of_abs_ge_one (ϱ : GevreyBump) {t : ℝ} (ht : 1 ≤ |t|) :
    deriv (deriv ϱ.toFun) t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hopen : {x : ℝ | r < |x|} ∈ 𝓝 t :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds (show r < |t| by linarith)
  have hev : deriv ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with x hx
    have hopenx : {y : ℝ | r < |y|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    have hevx : ϱ.toFun =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset hopenx fun y hy => hsupp y hy.le
    rw [hevx.deriv_eq, deriv_const]
  rw [hev.deriv_eq, deriv_const]

/-- For `u ≠ 0`, `Gcut ϱ d` is smooth at `u`. -/
lemma contDiffAt_Gcut (ϱ : GevreyBump) (d : ℝ) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (Gcut ϱ d) u := by
  have hr2 : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    intro h
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact hu (Prod.ext h1 h2)
  have hr_pos : 0 < √(u.1 ^ 2 + u.2 ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hr2.symm)
  have hden : 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ϱ.toFun (p.1 / d)) u :=
    (ϱ.smooth.contDiffAt).comp u (contDiffAt_fst.div_const d)
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ϱ.toFun (p.2 / d)) u :=
    (ϱ.smooth.contDiffAt).comp u (contDiffAt_snd.div_const d)
  have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2)) u :=
    (contDiffAt_sqrt hr2).comp u ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))
  exact (h1.mul h2).div (contDiffAt_const.mul hsq) hden

/-- On `ℝ × ℝ`, the operator norm of a linear functional `L : ℝ × ℝ →L[ℝ] ℝ` is at most
`|L (1, 0)| + |L (0, 1)|`. -/
lemma norm_clm_prod_real_le (L : (ℝ × ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v => ?_
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  have hv1 : |v.1| ≤ ‖v‖ := by
    have : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    simpa [Real.norm_eq_abs] using this
  have hv2 : |v.2| ≤ ‖v‖ := by
    have : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    simpa [Real.norm_eq_abs] using this
  calc |v.1 * L (1, 0) + v.2 * L (0, 1)|
      ≤ |v.1 * L (1, 0)| + |v.2 * L (0, 1)| := abs_add_le _ _
    _ = |v.1| * |L (1, 0)| + |v.2| * |L (0, 1)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * |L (1, 0)| + ‖v‖ * |L (0, 1)| :=
        add_le_add (mul_le_mul_of_nonneg_right hv1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hv2 (abs_nonneg _))
    _ = (|L (1, 0)| + |L (0, 1)|) * ‖v‖ := by ring

/-- Operator norm bound for a bilinear map `(ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ`. -/
lemma norm_clm_prod_prod_real_le (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) :
    ‖B‖ ≤ |B (1, 0) (1, 0)| + |B (1, 0) (0, 1)| + |B (0, 1) (1, 0)| + |B (0, 1) (0, 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound B (by positivity) fun v => ?_
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
  have h1 := norm_clm_prod_real_le (B (1, 0))
  have h2 := norm_clm_prod_real_le (B (0, 1))
  calc ‖v.1 • B (1, 0) + v.2 • B (0, 1)‖
      ≤ ‖v.1 • B (1, 0)‖ + ‖v.2 • B (0, 1)‖ := norm_add_le _ _
    _ = |v.1| * ‖B (1, 0)‖ + |v.2| * ‖B (0, 1)‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (|B (1, 0) (1, 0)| + |B (1, 0) (0, 1)|) +
        ‖v‖ * (|B (0, 1) (1, 0)| + |B (0, 1) (0, 1)|) :=
        add_le_add
          (mul_le_mul hv1 h1 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 h2 (norm_nonneg _) (norm_nonneg _))
    _ = (|B (1, 0) (1, 0)| + |B (1, 0) (0, 1)| + |B (0, 1) (1, 0)| + |B (0, 1) (0, 1)|) * ‖v‖ := by
        ring

/-- Explicit first partial derivatives of `Gcut ϱ d` at `u ≠ 0`. -/
lemma hasDerivAt_Gcut_fst (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u : ℝ × ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x => Gcut ϱ d (x, u.2))
      ((deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
       (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3))
      u.1 := by
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hden : 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 := by positivity
  have hϱ1 : HasDerivAt (fun x => ϱ.toFun (x / d)) (deriv ϱ.toFun (u.1 / d) * (1 / d)) u.1 := by
    have h0 := (ϱ.smooth.differentiable (by simp) (u.1 / d)).hasDerivAt
    exact h0.comp u.1 ((hasDerivAt_id u.1).div_const d)
  have hnum : HasDerivAt (fun x => ϱ.toFun (x / d) * ϱ.toFun (u.2 / d))
      (deriv ϱ.toFun (u.1 / d) * (1 / d) * ϱ.toFun (u.2 / d)) u.1 :=
    hϱ1.mul_const _
  have hsq : HasDerivAt (fun x => √(x ^ 2 + u.2 ^ 2))
      (2 * u.1 / (2 * √(u.1 ^ 2 + u.2 ^ 2))) u.1 := by
    have hi : HasDerivAt (fun x => x ^ 2 + u.2 ^ 2) (2 * u.1) u.1 := by
      simpa using (hasDerivAt_pow 2 u.1).add_const (u.2 ^ 2)
    simpa [div_eq_mul_inv, mul_comm] using hi.sqrt hr2.ne'
  have hbot : HasDerivAt (fun x => 2 * π * √(x ^ 2 + u.2 ^ 2))
      (2 * π * (2 * u.1 / (2 * √(u.1 ^ 2 + u.2 ^ 2)))) u.1 :=
    hsq.const_mul (2 * π)
  have hq := hnum.div hbot hden
  have hfun : (fun x => Gcut ϱ d (x, u.2)) =
      (fun x => ϱ.toFun (x / d) * ϱ.toFun (u.2 / d)) / fun x => 2 * π * √(x ^ 2 + u.2 ^ 2) := rfl
  rw [hfun]
  convert hq using 1
  field_simp [hr.ne', Real.pi_ne_zero, hd.ne']

lemma hasDerivAt_Gcut_snd (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u : ℝ × ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun y => Gcut ϱ d (u.1, y))
      ((ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
       (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3))
      u.2 := by
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hden : 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 := by positivity
  have hϱ2 : HasDerivAt (fun y => ϱ.toFun (y / d)) (deriv ϱ.toFun (u.2 / d) * (1 / d)) u.2 := by
    have h0 := (ϱ.smooth.differentiable (by simp) (u.2 / d)).hasDerivAt
    exact h0.comp u.2 ((hasDerivAt_id u.2).div_const d)
  have hnum : HasDerivAt (fun y => ϱ.toFun (u.1 / d) * ϱ.toFun (y / d))
      (ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) * (1 / d))) u.2 :=
    hϱ2.const_mul _
  have hsq : HasDerivAt (fun y => √(u.1 ^ 2 + y ^ 2))
      (2 * u.2 / (2 * √(u.1 ^ 2 + u.2 ^ 2))) u.2 := by
    have hi : HasDerivAt (fun y => u.1 ^ 2 + y ^ 2) (2 * u.2) u.2 := by
      simpa using (hasDerivAt_pow 2 u.2).const_add (u.1 ^ 2)
    simpa [div_eq_mul_inv, mul_comm] using hi.sqrt hr2.ne'
  have hbot : HasDerivAt (fun y => 2 * π * √(u.1 ^ 2 + y ^ 2))
      (2 * π * (2 * u.2 / (2 * √(u.1 ^ 2 + u.2 ^ 2)))) u.2 :=
    hsq.const_mul (2 * π)
  have hq := hnum.div hbot hden
  have hfun : (fun y => Gcut ϱ d (u.1, y)) =
      (fun y => ϱ.toFun (u.1 / d) * ϱ.toFun (y / d)) / fun y => 2 * π * √(u.1 ^ 2 + y ^ 2) := rfl
  rw [hfun]
  convert hq using 1
  field_simp [hr.ne', Real.pi_ne_zero, hd.ne']

lemma fderiv_Gcut_e1 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u : ℝ × ℝ} (hu : u ≠ 0) :
    fderiv ℝ (Gcut ϱ d) u (1, 0) =
      (deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
      (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3) := by
  have hfd := ((contDiffAt_Gcut ϱ d hu).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun x : ℝ => (x, u.2)) (1, 0) u.1 :=
    (hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2)
  have hcomp := hfd.comp_hasDerivAt u.1 hline
  exact hcomp.unique (hasDerivAt_Gcut_fst ϱ hd hu)

lemma fderiv_Gcut_e2 (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u : ℝ × ℝ} (hu : u ≠ 0) :
    fderiv ℝ (Gcut ϱ d) u (0, 1) =
      (ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
      (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3) := by
  have hfd := ((contDiffAt_Gcut ϱ d hu).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ => (u.1, y)) (0, 1) u.2 :=
    (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id u.2)
  have hcomp := hfd.comp_hasDerivAt u.2 hline
  exact hcomp.unique (hasDerivAt_Gcut_snd ϱ hd hu)

/-- Uniform-in-`d` first derivative bound: `‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / (u.1² + u.2²)` for
every `d > 0` and `u ≠ 0`. -/
lemma norm_fderiv_Gcut_le (ϱ : GevreyBump) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (d : ℝ), 0 < d → ∀ u : ℝ × ℝ, u ≠ 0 →
      ‖fderiv ℝ (Gcut ϱ d) u‖ ≤ K₁ / (u.1 ^ 2 + u.2 ^ 2) := by
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := gevreyBump_deriv_bound ϱ 1
  have hM₁' : ∀ t, |deriv ϱ.toFun t| ≤ M₁ := fun t => by
    have := hM₁ t; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
  refine ⟨2 * (√2 * M₁ + 1) / (2 * π), by positivity, fun d hd u hu => ?_⟩
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hsq : √(u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hr2.le
  by_cases hsupp : d ≤ |u.1| ∨ d ≤ |u.2|
  · -- Outside the support of `Gcut ϱ d`, all terms vanish!
    have hzero_all : ∀ (x y : ℝ), d ≤ |x| ∨ d ≤ |y| →
        ϱ.toFun (x / d) * ϱ.toFun (y / d) = 0 ∧
        deriv ϱ.toFun (x / d) * ϱ.toFun (y / d) = 0 ∧
        ϱ.toFun (x / d) * deriv ϱ.toFun (y / d) = 0 := by
      intro x y hxy
      rcases hxy with hx | hy
      · have hx1 : 1 ≤ |x / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 hx
        rw [gevreyBump_eq_zero_of_abs_ge_one ϱ hx1,
          gevreyBump_deriv_eq_zero_of_abs_ge_one ϱ hx1]; simp
      · have hy1 : 1 ≤ |y / d| := by rw [abs_div, abs_of_pos hd]; exact (one_le_div hd).2 hy
        rw [gevreyBump_eq_zero_of_abs_ge_one ϱ hy1,
          gevreyBump_deriv_eq_zero_of_abs_ge_one ϱ hy1]; simp
    obtain ⟨h00, h10, h01⟩ := hzero_all u.1 u.2 hsupp
    have he1 : fderiv ℝ (Gcut ϱ d) u (1, 0) = 0 := by
      rw [fderiv_Gcut_e1 ϱ hd hu]
      have h10' : deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) = 0 := by
        rw [div_mul_eq_mul_div, h10, zero_div]
      rw [h10', h00]; simp
    have he2 : fderiv ℝ (Gcut ϱ d) u (0, 1) = 0 := by
      rw [fderiv_Gcut_e2 ϱ hd hu]
      have h01' : ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) = 0 := by
        rw [mul_div_assoc', h01, zero_div]
      rw [h01', h00]; simp
    calc ‖fderiv ℝ (Gcut ϱ d) u‖
        ≤ |fderiv ℝ (Gcut ϱ d) u (1, 0)| + |fderiv ℝ (Gcut ϱ d) u (0, 1)| :=
          norm_clm_prod_real_le _
      _ = 0 := by rw [he1, he2]; simp
      _ ≤ 2 * (√2 * M₁ + 1) / (2 * π) / (u.1 ^ 2 + u.2 ^ 2) := by positivity
  · push Not at hsupp
    have hr_le : √(u.1 ^ 2 + u.2 ^ 2) ≤ √2 * d := by
      have : u.1 ^ 2 + u.2 ^ 2 ≤ 2 * d ^ 2 := by
        have h1 : u.1 ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hsupp.1.le)
        have h2 : u.2 ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hsupp.2.le)
        linarith
      calc √(u.1 ^ 2 + u.2 ^ 2) ≤ √(2 * d ^ 2) := Real.sqrt_le_sqrt this
        _ = √2 * √(d ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = √2 * d := by rw [Real.sqrt_sq hd.le]
    have hinv_d : 1 / d ≤ √2 / √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [div_le_div_iff₀ hd hr]; linarith
    have hu1_le : |u.1| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2])
    have hu2_le : |u.2| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1])
    have hϱ1_le : |ϱ.toFun (u.1 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hϱ2_le : |ϱ.toFun (u.2 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hpart1 : |fderiv ℝ (Gcut ϱ d) u (1, 0)| ≤ (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
      rw [fderiv_Gcut_e1 ϱ hd hu]
      have hA : |(deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))| ≤
          √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
        rw [abs_div, abs_mul, abs_div, abs_of_pos hd, abs_of_pos (show 0 < 2 * π * √(u.1 ^ 2 + u.2 ^ 2) by positivity)]
        have hnum : |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)| ≤
            M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := by
          have : |deriv ϱ.toFun (u.1 / d)| / d ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := by
            calc |deriv ϱ.toFun (u.1 / d)| / d = |deriv ϱ.toFun (u.1 / d)| * (1 / d) := by ring
              _ ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) :=
                mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nonneg
          calc |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)|
              ≤ |deriv ϱ.toFun (u.1 / d)| / d * 1 :=
                mul_le_mul_of_nonneg_left hϱ2_le (by positivity)
            _ = |deriv ϱ.toFun (u.1 / d)| / d := mul_one _
            _ ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := this
        calc |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)| / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))
            ≤ (M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2))) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
              field_simp [hr.ne', Real.pi_ne_zero, hr2.ne']; rw [hsq]
      have hB : |(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)| ≤
          1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3 by positivity)]
        have hnum : |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.1| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
          have h12 : |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| ≤ 1 := by
            calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| ≤ 1 * 1 :=
                  mul_le_mul hϱ1_le hϱ2_le (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.1|
              ≤ 1 * √(u.1 ^ 2 + u.2 ^ 2) := mul_le_mul h12 hu1_le (abs_nonneg _) zero_le_one
            _ = √(u.1 ^ 2 + u.2 ^ 2) := one_mul _
        calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.1| / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)
            ≤ √(u.1 ^ 2 + u.2 ^ 2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
              field_simp [hr.ne', Real.pi_ne_zero, hr2.ne']; rw [hsq]
      calc |((deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
              (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3))|
          ≤ |(deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))| +
            |(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)| :=
            abs_sub _ _
        _ ≤ √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) + 1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) :=
            add_le_add hA hB
        _ = (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by ring
    have hpart2 : |fderiv ℝ (Gcut ϱ d) u (0, 1)| ≤ (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
      rw [fderiv_Gcut_e2 ϱ hd hu]
      have hA : |(ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))| ≤
          √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
        rw [abs_div, abs_mul, abs_div, abs_of_pos hd, abs_of_pos (show 0 < 2 * π * √(u.1 ^ 2 + u.2 ^ 2) by positivity)]
        have hnum : |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d) ≤
            M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := by
          have : |deriv ϱ.toFun (u.2 / d)| / d ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := by
            calc |deriv ϱ.toFun (u.2 / d)| / d = |deriv ϱ.toFun (u.2 / d)| * (1 / d) := by ring
              _ ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) :=
                mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nonneg
          calc |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d)
              ≤ 1 * (|deriv ϱ.toFun (u.2 / d)| / d) :=
                mul_le_mul_of_nonneg_right hϱ1_le (by positivity)
            _ = |deriv ϱ.toFun (u.2 / d)| / d := one_mul _
            _ ≤ M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2)) := this
        calc |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))
            ≤ (M₁ * (√2 / √(u.1 ^ 2 + u.2 ^ 2))) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
              field_simp [hr.ne', Real.pi_ne_zero, hr2.ne']; rw [hsq]
      have hB : |(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)| ≤
          1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3 by positivity)]
        have hnum : |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.2| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
          have h12 : |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| ≤ 1 := by
            calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| ≤ 1 * 1 :=
                  mul_le_mul hϱ1_le hϱ2_le (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.2|
              ≤ 1 * √(u.1 ^ 2 + u.2 ^ 2) := mul_le_mul h12 hu2_le (abs_nonneg _) zero_le_one
            _ = √(u.1 ^ 2 + u.2 ^ 2) := one_mul _
        calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.2| / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)
            ≤ √(u.1 ^ 2 + u.2 ^ 2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by
              field_simp [hr.ne', Real.pi_ne_zero, hr2.ne']; rw [hsq]
      calc |((ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2)) -
              (ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3))|
          ≤ |(ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d)) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2))| +
            |(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2) / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)| :=
            abs_sub _ _
        _ ≤ √2 * M₁ / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) + 1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) :=
            add_le_add hA hB
        _ = (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := by ring
    calc ‖fderiv ℝ (Gcut ϱ d) u‖
        ≤ |fderiv ℝ (Gcut ϱ d) u (1, 0)| + |fderiv ℝ (Gcut ϱ d) u (0, 1)| :=
          norm_clm_prod_real_le _
      _ ≤ (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) +
          (√2 * M₁ + 1) / (2 * π * (u.1 ^ 2 + u.2 ^ 2)) := add_le_add hpart1 hpart2
      _ = 2 * (√2 * M₁ + 1) / (2 * π) / (u.1 ^ 2 + u.2 ^ 2) := by
          field_simp [Real.pi_ne_zero, hr2.ne']; ring

private lemma gevreyBump_hasDerivAt_shift (ϱ : GevreyBump) (d a : ℝ) :
    HasDerivAt (fun t => ϱ.toFun ((a + t) / d)) (deriv ϱ.toFun (a / d) / d) 0 := by
  have h0 : HasDerivAt ϱ.toFun (deriv ϱ.toFun (a / d)) ((a + 0) / d) := by
    rw [add_zero]; exact (ϱ.smooth.differentiable (by simp) (a / d)).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (a + t) / d) (1 / d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).div_const d
  simpa only [Function.comp_def, mul_one_div] using h0.comp 0 hlin

private lemma gevreyBump_deriv_hasDerivAt_shift (ϱ : GevreyBump) (d a : ℝ) :
    HasDerivAt (fun t => deriv ϱ.toFun ((a + t) / d)) (deriv (deriv ϱ.toFun) (a / d) / d) 0 := by
  have hsm : ContDiff ℝ 1 (deriv ϱ.toFun) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (ϱ.smooth.of_le (by simp))).2.2
  have h0 : HasDerivAt (deriv ϱ.toFun) (deriv (deriv ϱ.toFun) (a / d)) ((a + 0) / d) := by
    rw [add_zero]; exact (hsm.differentiable (by simp) (a / d)).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => (a + t) / d) (1 / d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a).div_const d
  simpa only [Function.comp_def, mul_one_div] using h0.comp 0 hlin

private lemma hasDerivAt_inv_sqrt_shift_fst {u : ℝ × ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ => (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2))⁻¹)
      (-u.1 / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)) 0 ∧
    HasDerivAt (fun t : ℝ => (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2) ^ 3)⁻¹)
      (-3 * u.1 / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 5)) 0 := by
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hR1 : HasDerivAt (fun t : ℝ => √((u.1 + t) ^ 2 + u.2 ^ 2))
      (u.1 / √(u.1 ^ 2 + u.2 ^ 2)) 0 := by
    have hi : HasDerivAt (fun t : ℝ => (u.1 + t) ^ 2 + u.2 ^ 2) (2 * u.1) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add u.1).pow 2
      simpa [add_zero] using this.add_const (u.2 ^ 2)
    have hs := hi.sqrt (by simpa [add_zero] using hr2.ne')
    convert hs using 1; simp only [add_zero]; field_simp [hr.ne']
  constructor
  · have h := (hR1.const_mul (2 * π)).inv (by simpa [add_zero] using (show 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 by positivity))
    convert h using 1; simp only [add_zero]; field_simp [hr.ne', Real.pi_ne_zero]
  · have h := ((hR1.pow 3).const_mul (2 * π)).inv (by simpa [add_zero] using (show 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3 ≠ 0 by positivity))
    convert h using 1; simp only [Pi.pow_apply, add_zero]; field_simp [hr.ne', Real.pi_ne_zero]; ring

private lemma hasDerivAt_inv_sqrt_shift_snd {u : ℝ × ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ => (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2))⁻¹)
      (-u.2 / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3)) 0 ∧
    HasDerivAt (fun t : ℝ => (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2) ^ 3)⁻¹)
      (-3 * u.2 / (2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 5)) 0 := by
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hR2 : HasDerivAt (fun t : ℝ => √(u.1 ^ 2 + (u.2 + t) ^ 2))
      (u.2 / √(u.1 ^ 2 + u.2 ^ 2)) 0 := by
    have hi : HasDerivAt (fun t : ℝ => u.1 ^ 2 + (u.2 + t) ^ 2) (2 * u.2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add u.2).pow 2
      simpa [add_zero] using this.const_add (u.1 ^ 2)
    have hs := hi.sqrt (by simpa [add_zero] using hr2.ne')
    convert hs using 1; simp only [add_zero]; field_simp [hr.ne']
  constructor
  · have h := (hR2.const_mul (2 * π)).inv (by simpa [add_zero] using (show 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ≠ 0 by positivity))
    convert h using 1; simp only [add_zero]; field_simp [hr.ne', Real.pi_ne_zero]
  · have h := ((hR2.pow 3).const_mul (2 * π)).inv (by simpa [add_zero] using (show 2 * π * √(u.1 ^ 2 + u.2 ^ 2) ^ 3 ≠ 0 by positivity))
    convert h using 1; simp only [Pi.pow_apply, add_zero]; field_simp [hr.ne', Real.pi_ne_zero]; ring

set_option maxHeartbeats 400000 in
/-- Uniform-in-`d` second derivative bound for `Gcut ϱ d` at `u ≠ 0`:
`‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖ ≤ K₂ / √(u.1² + u.2²) ^ 3`. -/
lemma norm_fderiv2_Gcut_le (ϱ : GevreyBump) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (d : ℝ), 0 < d → ∀ u : ℝ × ℝ, u ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖ ≤ K₂ / √(u.1 ^ 2 + u.2 ^ 2) ^ 3 := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := gevreyBump_deriv_bound ϱ 1
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := gevreyBump_deriv_bound ϱ 2
  have hM₁' : ∀ t, |deriv ϱ.toFun t| ≤ M₁ := fun t => by
    have := hM₁ t; rwa [iteratedDeriv_one, Real.norm_eq_abs] at this
  have hM₂' : ∀ t, |deriv (deriv ϱ.toFun) t| ≤ M₂ := fun t => by
    have := hM₂ t
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.norm_eq_abs] at this
    exact this
  let K : ℝ := 4 * (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π)
  refine ⟨K, by positivity, fun d hd u hu => ?_⟩
  have hr2 : 0 < u.1 ^ 2 + u.2 ^ 2 := sq_add_sq_pos_of_ne_zero hu
  have hr : 0 < √(u.1 ^ 2 + u.2 ^ 2) := Real.sqrt_pos.mpr hr2
  have hsq : √(u.1 ^ 2 + u.2 ^ 2) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt hr2.le
  -- Reduce to the 4 second partials via `norm_clm_prod_prod_real_le`.
  have hfd2 : HasFDerivAt (fderiv ℝ (Gcut ϱ d)) (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u) u :=
    ((contDiffAt_Gcut ϱ d hu).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hopen_ne : {v : ℝ × ℝ | v ≠ 0} ∈ 𝓝 u := isOpen_ne.mem_nhds hu
  have hpart : ∀ (v w : ℝ × ℝ),
      fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v w =
        deriv (fun t : ℝ => fderiv ℝ (Gcut ϱ d) (u + t • v) w) 0 := by
    intro v w
    have hline : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add u
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ (Gcut ϱ d) (u + t • v))
        (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v) 0 := by
      have hfd2' : HasFDerivAt (fderiv ℝ (Gcut ϱ d)) (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u)
          (u + (0 : ℝ) • v) := by simpa using hfd2
      exact hfd2'.comp_hasDerivAt 0 hline
    have h2 : HasDerivAt (fun t : ℝ => (fderiv ℝ (Gcut ϱ d) (u + t • v)) w)
        ((fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u v) w) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.deriv.symm
  -- If outside support `d ≤ |u.1| ∨ d ≤ |u.2|`, `Gcut ϱ d = 0` on a neighborhood of `u`!
  by_cases hsupp : d ≤ |u.1| ∨ d ≤ |u.2|
  · obtain ⟨r₀, hr₀, hsupp₀⟩ := ϱ.support
    have hzero_nhds : Gcut ϱ d =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      rcases hsupp with h1 | h2
      · have hopen : {v : ℝ × ℝ | r₀ < |v.1 / d|} ∈ 𝓝 u :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.div_const d))).mem_nhds
            (show r₀ < |u.1 / d| by rw [abs_div, abs_of_pos hd]; have := (one_le_div hd).2 h1; linarith)
        filter_upwards [hopen] with v hv
        unfold Gcut; rw [hsupp₀ _ hv.le]; simp
      · have hopen : {v : ℝ × ℝ | r₀ < |v.2 / d|} ∈ 𝓝 u :=
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_snd.div_const d))).mem_nhds
            (show r₀ < |u.2 / d| by rw [abs_div, abs_of_pos hd]; have := (one_le_div hd).2 h2; linarith)
        filter_upwards [hopen] with v hv
        unfold Gcut; rw [hsupp₀ _ hv.le]; simp
    have hfd_nhds : fderiv ℝ (Gcut ϱ d) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hzero_nhds.eventually_nhds] with v hv
      rw [Filter.EventuallyEq.fderiv_eq hv, fderiv_const_apply]
    have hzero_norm : ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖ = 0 := by
      rw [hfd_nhds.fderiv_eq, fderiv_const_apply]
      exact @norm_zero ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) _
    rw [hzero_norm]
    positivity
  · push Not at hsupp
    have hr_le : √(u.1 ^ 2 + u.2 ^ 2) ≤ √2 * d := by
      have : u.1 ^ 2 + u.2 ^ 2 ≤ 2 * d ^ 2 := by
        have h1 : u.1 ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hsupp.1.le)
        have h2 : u.2 ^ 2 ≤ d ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hd]; exact hsupp.2.le)
        linarith
      calc √(u.1 ^ 2 + u.2 ^ 2) ≤ √(2 * d ^ 2) := Real.sqrt_le_sqrt this
        _ = √2 * d := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd.le]
    have hinv_d : 1 / d ≤ √2 / √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [div_le_div_iff₀ hd hr]; linarith
    have hu1_le : |u.1| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.2])
    have hu2_le : |u.2| ≤ √(u.1 ^ 2 + u.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u.1])
    have hϱ1_le : |ϱ.toFun (u.1 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hϱ2_le : |ϱ.toFun (u.2 / d)| ≤ 1 := by
      rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    let hD1 := gevreyBump_hasDerivAt_shift ϱ d
    let hD2 := gevreyBump_deriv_hasDerivAt_shift ϱ d
    obtain ⟨hR1_inv, hR1_inv3⟩ := hasDerivAt_inv_sqrt_shift_fst hu
    obtain ⟨hR2_inv, hR2_inv3⟩ := hasDerivAt_inv_sqrt_shift_snd hu
    let R := √(u.1 ^ 2 + u.2 ^ 2)
    have hR_pos : 0 < R := hr
    have hbd_each : ∀ (A B C D : ℝ),
        |A| ≤ 2 * M₂ / (2 * π * R ^ 3) →
        |B| ≤ 2 * M₁ ^ 2 / (2 * π * R ^ 3) →
        |C| ≤ 2 * √2 * M₁ / (2 * π * R ^ 3) →
        |D| ≤ 4 / (2 * π * R ^ 3) →
        |A + B + C + D| ≤ (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by
      intro A B C D hA hB hC hD
      have h1 : |A + B + C + D| ≤ |A| + |B| + |C| + |D| := by
        linarith [abs_add_le (A + B + C) D, abs_add_le (A + B) C, abs_add_le A B]
      have hsum : 2 * M₂ / (2 * π * R ^ 3) + 2 * M₁ ^ 2 / (2 * π * R ^ 3) +
          2 * √2 * M₁ / (2 * π * R ^ 3) + 4 / (2 * π * R ^ 3) =
          (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by ring
      linarith
    -- Helper bounds for standard building blocks
    have h1d2 : (1 / d) ^ 2 ≤ 2 / R ^ 2 := by
      have := mul_le_mul hinv_d hinv_d (by positivity) (by positivity)
      calc (1 / d) ^ 2 = (1 / d) * (1 / d) := sq _
        _ ≤ (√2 / R) * (√2 / R) := this
        _ = 2 / R ^ 2 := by
            rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq]
    have hsumC : √2 * M₁ / (2 * π * R ^ 3) + √2 * M₁ / (2 * π * R ^ 3) =
        2 * √2 * M₁ / (2 * π * R ^ 3) := by ring
    have hsumD : 1 / (2 * π * R ^ 3) + 3 / (2 * π * R ^ 3) = 4 / (2 * π * R ^ 3) := by ring
    -- 1. `∂₁∂₁ Gcut`
    have h11 : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (1, 0) (1, 0)| ≤
        (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by
      rw [hpart (1, 0) (1, 0)]
      have hev : (fun t : ℝ => fderiv ℝ (Gcut ϱ d) (u + t • (1, 0)) (1, 0)) =ᶠ[𝓝 0]
          fun t : ℝ =>
            (deriv ϱ.toFun ((u.1 + t) / d) / d * ϱ.toFun (u.2 / d)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2))⁻¹ -
            (ϱ.toFun ((u.1 + t) / d) * ϱ.toFun (u.2 / d) * (u.1 + t)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2) ^ 3)⁻¹ := by
        have hcont : Continuous (fun t : ℝ => u + t • (1, 0)) := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hopen_ne)] with t ht
        rw [fderiv_Gcut_e1 ϱ hd ht]
        simp [div_eq_mul_inv]
      rw [hev.deriv_eq]
      have hdA := (((hD2 u.1).div_const d).mul_const (ϱ.toFun (u.2 / d))).mul hR1_inv
      have hdB := (((hD1 u.1).mul_const (ϱ.toFun (u.2 / d))).mul ((hasDerivAt_id 0).const_add u.1)).mul hR1_inv3
      have hsub : HasDerivAt (fun t : ℝ =>
            (deriv ϱ.toFun ((u.1 + t) / d) / d * ϱ.toFun (u.2 / d)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2))⁻¹ -
            (ϱ.toFun ((u.1 + t) / d) * ϱ.toFun (u.2 / d) * (u.1 + t)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2) ^ 3)⁻¹) _ 0 := hdA.sub hdB
      rw [hsub.deriv]
      simp only [Pi.mul_apply, add_zero, id_eq]
      set tA := deriv (deriv ϱ.toFun) (u.1 / d) / d / d * ϱ.toFun (u.2 / d) * (2 * π * R)⁻¹
      set tC1 := deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * (-u.1 / (2 * π * R ^ 3))
      set tC2 := -(deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * u.1 * (2 * π * R ^ 3)⁻¹)
      set tD1 := -(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * 1 * (2 * π * R ^ 3)⁻¹)
      set tD2 := -(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1 * (-3 * u.1 / (2 * π * R ^ 5)))
      have heq :
          deriv (deriv ϱ.toFun) (u.1 / d) / d / d * ϱ.toFun (u.2 / d) * (2 * π * R)⁻¹ +
            deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * (-u.1 / (2 * π * R ^ 3)) -
          ((deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * u.1 +
              ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * 1) * (2 * π * R ^ 3)⁻¹ +
            ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.1 * (-3 * u.1 / (2 * π * R ^ 5))) =
          tA + 0 + (tC1 + tC2) + (tD1 + tD2) := by
        simp only [tA, tC1, tC2, tD1, tD2]; ring
      rw [heq]
      refine hbd_each tA 0 (tC1 + tC2) (tD1 + tD2) ?_ (by positivity) ?_ ?_
      · simp only [tA, abs_mul, abs_div, abs_inv, abs_of_pos hd,
          abs_of_pos (show 0 < 2 * π * R by positivity)]
        calc |deriv (deriv ϱ.toFun) (u.1 / d)| / d / d * |ϱ.toFun (u.2 / d)| * (2 * π * R)⁻¹
            ≤ (M₂ * (1 / d) ^ 2) * 1 * (2 * π * R)⁻¹ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hϱ2_le (abs_nonneg _) (by positivity))
                (by positivity)
              have : |deriv (deriv ϱ.toFun) (u.1 / d)| / d / d =
                  |deriv (deriv ϱ.toFun) (u.1 / d)| * (1 / d) ^ 2 := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right (hM₂' _) (by positivity)
          _ ≤ (M₂ * (2 / R ^ 2)) * 1 * (2 * π * R)⁻¹ := by
              gcongr
          _ = 2 * M₂ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
      · refine (abs_add_le tC1 tC2).trans ?_
        have hC1 : |tC1| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC1, abs_mul, abs_div, abs_neg, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)| * (|u.1| / (2 * π * R ^ 3))
              ≤ (M₁ * (√2 / R)) * 1 * (R / (2 * π * R ^ 3)) := by
                refine mul_le_mul (mul_le_mul ?_ hϱ2_le (abs_nonneg _) (by positivity))
                  (div_le_div_of_nonneg_right hu1_le (by positivity)) (by positivity) (by positivity)
                calc |deriv ϱ.toFun (u.1 / d)| / d = |deriv ϱ.toFun (u.1 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        have hC2 : |tC2| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC2, abs_neg, abs_mul, abs_div, abs_inv, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)| * |u.1| * (2 * π * R ^ 3)⁻¹
              ≤ (M₁ * (√2 / R)) * 1 * R * (2 * π * R ^ 3)⁻¹ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul ?_ hϱ2_le (abs_nonneg _) (by positivity))
                    hu1_le (abs_nonneg _) (by positivity)) (by positivity)
                calc |deriv ϱ.toFun (u.1 / d)| / d = |deriv ϱ.toFun (u.1 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith [hsumC]
      · refine (abs_add_le tD1 tD2).trans ?_
        have hD1' : |tD1| ≤ 1 / (2 * π * R ^ 3) := by
          simp only [tD1, abs_neg, abs_mul, mul_one, abs_inv,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * (2 * π * R ^ 3)⁻¹
              ≤ 1 * 1 * (2 * π * R ^ 3)⁻¹ := by gcongr
            _ = 1 / (2 * π * R ^ 3) := by ring
        have hD2' : |tD2| ≤ 3 / (2 * π * R ^ 3) := by
          simp only [tD2, abs_neg, abs_mul, abs_div,
            abs_of_pos (show 0 < 2 * π * R ^ 5 by positivity)]
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.1| * (3 * |u.1| / (2 * π * R ^ 5))
              ≤ 1 * 1 * R * (3 * R / (2 * π * R ^ 5)) := by gcongr
            _ = 3 / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith [hsumD]
    -- 2. `∂₁∂₂ Gcut` (differentiating `fderiv_Gcut_e2` in `u.1`)
    have h12 : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (1, 0) (0, 1)| ≤
        (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by
      rw [hpart (1, 0) (0, 1)]
      have hev : (fun t : ℝ => fderiv ℝ (Gcut ϱ d) (u + t • (1, 0)) (0, 1)) =ᶠ[𝓝 0]
          fun t : ℝ =>
            (ϱ.toFun ((u.1 + t) / d) * (deriv ϱ.toFun (u.2 / d) / d)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2))⁻¹ -
            (ϱ.toFun ((u.1 + t) / d) * ϱ.toFun (u.2 / d) * u.2) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2) ^ 3)⁻¹ := by
        have hcont : Continuous (fun t : ℝ => u + t • (1, 0)) := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hopen_ne)] with t ht
        rw [fderiv_Gcut_e2 ϱ hd ht]; simp [div_eq_mul_inv]
      rw [hev.deriv_eq]
      have hdA := ((hD1 u.1).mul_const (deriv ϱ.toFun (u.2 / d) / d)).mul hR1_inv
      have hdB := (((hD1 u.1).mul_const (ϱ.toFun (u.2 / d))).mul_const u.2).mul hR1_inv3
      have hsub : HasDerivAt (fun t : ℝ =>
            (ϱ.toFun ((u.1 + t) / d) * (deriv ϱ.toFun (u.2 / d) / d)) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2))⁻¹ -
            (ϱ.toFun ((u.1 + t) / d) * ϱ.toFun (u.2 / d) * u.2) *
              (2 * π * √((u.1 + t) ^ 2 + u.2 ^ 2) ^ 3)⁻¹) _ 0 := hdA.sub hdB
      rw [hsub.deriv]
      simp only [add_zero]
      set tB := deriv ϱ.toFun (u.1 / d) / d * (deriv ϱ.toFun (u.2 / d) / d) * (2 * π * R)⁻¹
      set tC1 := ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * (-u.1 / (2 * π * R ^ 3))
      set tC2 := -(deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * u.2 * (2 * π * R ^ 3)⁻¹)
      set tD := -(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2 * (-3 * u.1 / (2 * π * R ^ 5)))
      have heq :
          deriv ϱ.toFun (u.1 / d) / d * (deriv ϱ.toFun (u.2 / d) / d) * (2 * π * R)⁻¹ +
            ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * (-u.1 / (2 * π * R ^ 3)) -
          (deriv ϱ.toFun (u.1 / d) / d * ϱ.toFun (u.2 / d) * u.2 * (2 * π * R ^ 3)⁻¹ +
            ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2 * (-3 * u.1 / (2 * π * R ^ 5))) =
          0 + tB + (tC1 + tC2) + tD := by
        simp only [tB, tC1, tC2, tD]; ring
      rw [heq]
      refine hbd_each 0 tB (tC1 + tC2) tD (by positivity) ?_ ?_ ?_
      · simp only [tB, abs_mul, abs_div, abs_inv, abs_of_pos hd,
          abs_of_pos (show 0 < 2 * π * R by positivity)]
        calc |deriv ϱ.toFun (u.1 / d)| / d * (|deriv ϱ.toFun (u.2 / d)| / d) * (2 * π * R)⁻¹
            ≤ (M₁ * (√2 / R)) * (M₁ * (√2 / R)) * (2 * π * R)⁻¹ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity))
                (by positivity)
              · calc |deriv ϱ.toFun (u.1 / d)| / d = |deriv ϱ.toFun (u.1 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
              · calc |deriv ϱ.toFun (u.2 / d)| / d = |deriv ϱ.toFun (u.2 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
          _ = 2 * M₁ ^ 2 / (2 * π * R ^ 3) := by
              have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
              field_simp [hR_pos.ne', Real.pi_ne_zero]; nlinarith [hsq2]
      · refine (abs_add_le tC1 tC2).trans ?_
        have hC1 : |tC1| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC1, abs_mul, abs_div, abs_neg, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d) * (|u.1| / (2 * π * R ^ 3))
              ≤ 1 * (M₁ * (√2 / R)) * (R / (2 * π * R ^ 3)) := by
                refine mul_le_mul (mul_le_mul hϱ1_le ?_ (by positivity) zero_le_one)
                  (div_le_div_of_nonneg_right hu1_le (by positivity)) (by positivity) (by positivity)
                calc |deriv ϱ.toFun (u.2 / d)| / d = |deriv ϱ.toFun (u.2 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        have hC2 : |tC2| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC2, abs_neg, abs_mul, abs_div, abs_inv, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |deriv ϱ.toFun (u.1 / d)| / d * |ϱ.toFun (u.2 / d)| * |u.2| * (2 * π * R ^ 3)⁻¹
              ≤ (M₁ * (√2 / R)) * 1 * R * (2 * π * R ^ 3)⁻¹ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul ?_ hϱ2_le (abs_nonneg _) (by positivity))
                    hu2_le (abs_nonneg _) (by positivity)) (by positivity)
                calc |deriv ϱ.toFun (u.1 / d)| / d = |deriv ϱ.toFun (u.1 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith [hsumC]
      · simp only [tD, abs_neg, abs_mul, abs_div,
          abs_of_pos (show 0 < 2 * π * R ^ 5 by positivity)]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.2| * (3 * |u.1| / (2 * π * R ^ 5))
            ≤ 1 * 1 * R * (3 * R / (2 * π * R ^ 5)) := by gcongr
          _ = 3 / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
          _ ≤ 4 / (2 * π * R ^ 3) := by gcongr; norm_num
    -- 3. `∂₂∂₁ Gcut = ∂₁∂₂ Gcut` by symmetry of the Hessian!
    have h21 : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (0, 1) (1, 0)| ≤
        (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by
      have hsymm := (contDiffAt_Gcut ϱ d hu).isSymmSndFDerivAt (by simp)
      rw [hsymm.eq (0, 1) (1, 0)]
      exact h12
    -- 4. `∂₂∂₂ Gcut`
    have h22 : |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (0, 1) (0, 1)| ≤
        (2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3) := by
      rw [hpart (0, 1) (0, 1)]
      have hev : (fun t : ℝ => fderiv ℝ (Gcut ϱ d) (u + t • (0, 1)) (0, 1)) =ᶠ[𝓝 0]
          fun t : ℝ =>
            (ϱ.toFun (u.1 / d) * (deriv ϱ.toFun ((u.2 + t) / d) / d)) *
              (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2))⁻¹ -
            (ϱ.toFun (u.1 / d) * ϱ.toFun ((u.2 + t) / d) * (u.2 + t)) *
              (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2) ^ 3)⁻¹ := by
        have hcont : Continuous (fun t : ℝ => u + t • (0, 1)) := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (by simpa using hopen_ne)] with t ht
        rw [fderiv_Gcut_e2 ϱ hd ht]; simp [div_eq_mul_inv]
      rw [hev.deriv_eq]
      have hdA := (((hD2 u.2).div_const d).const_mul (ϱ.toFun (u.1 / d))).mul hR2_inv
      have hdB := (((hD1 u.2).const_mul (ϱ.toFun (u.1 / d))).mul ((hasDerivAt_id 0).const_add u.2)).mul hR2_inv3
      have hsub : HasDerivAt (fun t : ℝ =>
            (ϱ.toFun (u.1 / d) * (deriv ϱ.toFun ((u.2 + t) / d) / d)) *
              (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2))⁻¹ -
            (ϱ.toFun (u.1 / d) * ϱ.toFun ((u.2 + t) / d) * (u.2 + t)) *
              (2 * π * √(u.1 ^ 2 + (u.2 + t) ^ 2) ^ 3)⁻¹) _ 0 := hdA.sub hdB
      rw [hsub.deriv]
      simp only [Pi.mul_apply, add_zero, id_eq]
      set tA := ϱ.toFun (u.1 / d) * (deriv (deriv ϱ.toFun) (u.2 / d) / d / d) * (2 * π * R)⁻¹
      set tC1 := ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * (-u.2 / (2 * π * R ^ 3))
      set tC2 := -(ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * u.2 * (2 * π * R ^ 3)⁻¹)
      set tD1 := -(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * 1 * (2 * π * R ^ 3)⁻¹)
      set tD2 := -(ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2 * (-3 * u.2 / (2 * π * R ^ 5)))
      have heq :
          ϱ.toFun (u.1 / d) * (deriv (deriv ϱ.toFun) (u.2 / d) / d / d) * (2 * π * R)⁻¹ +
            ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * (-u.2 / (2 * π * R ^ 3)) -
          ((ϱ.toFun (u.1 / d) * (deriv ϱ.toFun (u.2 / d) / d) * u.2 +
              ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * 1) * (2 * π * R ^ 3)⁻¹ +
            ϱ.toFun (u.1 / d) * ϱ.toFun (u.2 / d) * u.2 * (-3 * u.2 / (2 * π * R ^ 5))) =
          tA + 0 + (tC1 + tC2) + (tD1 + tD2) := by
        simp only [tA, tC1, tC2, tD1, tD2]; ring
      rw [heq]
      refine hbd_each tA 0 (tC1 + tC2) (tD1 + tD2) ?_ (by positivity) ?_ ?_
      · simp only [tA, abs_mul, abs_div, abs_inv, abs_of_pos hd,
          abs_of_pos (show 0 < 2 * π * R by positivity)]
        calc |ϱ.toFun (u.1 / d)| * (|deriv (deriv ϱ.toFun) (u.2 / d)| / d / d) * (2 * π * R)⁻¹
            ≤ 1 * (M₂ * (1 / d) ^ 2) * (2 * π * R)⁻¹ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hϱ1_le ?_ (by positivity) zero_le_one)
                (by positivity)
              have : |deriv (deriv ϱ.toFun) (u.2 / d)| / d / d =
                  |deriv (deriv ϱ.toFun) (u.2 / d)| * (1 / d) ^ 2 := by ring
              rw [this]; exact mul_le_mul_of_nonneg_right (hM₂' _) (by positivity)
          _ ≤ 1 * (M₂ * (2 / R ^ 2)) * (2 * π * R)⁻¹ := by gcongr
          _ = 2 * M₂ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
      · refine (abs_add_le tC1 tC2).trans ?_
        have hC1 : |tC1| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC1, abs_mul, abs_div, abs_neg, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d) * (|u.2| / (2 * π * R ^ 3))
              ≤ 1 * (M₁ * (√2 / R)) * (R / (2 * π * R ^ 3)) := by
                refine mul_le_mul (mul_le_mul hϱ1_le ?_ (by positivity) zero_le_one)
                  (div_le_div_of_nonneg_right hu2_le (by positivity)) (by positivity) (by positivity)
                calc |deriv ϱ.toFun (u.2 / d)| / d = |deriv ϱ.toFun (u.2 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        have hC2 : |tC2| ≤ √2 * M₁ / (2 * π * R ^ 3) := by
          simp only [tC2, abs_neg, abs_mul, abs_div, abs_inv, abs_of_pos hd,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |ϱ.toFun (u.1 / d)| * (|deriv ϱ.toFun (u.2 / d)| / d) * |u.2| * (2 * π * R ^ 3)⁻¹
              ≤ 1 * (M₁ * (√2 / R)) * R * (2 * π * R ^ 3)⁻¹ := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul hϱ1_le ?_ (by positivity) zero_le_one)
                    hu2_le (abs_nonneg _) (by positivity)) (by positivity)
                calc |deriv ϱ.toFun (u.2 / d)| / d = |deriv ϱ.toFun (u.2 / d)| * (1 / d) := by ring
                  _ ≤ M₁ * (√2 / R) := mul_le_mul (hM₁' _) hinv_d (by positivity) hM₁_nn
            _ = √2 * M₁ / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith [hsumC]
      · refine (abs_add_le tD1 tD2).trans ?_
        have hD1' : |tD1| ≤ 1 / (2 * π * R ^ 3) := by
          simp only [tD1, abs_neg, abs_mul, mul_one, abs_inv,
            abs_of_pos (show 0 < 2 * π * R ^ 3 by positivity)]
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * (2 * π * R ^ 3)⁻¹
              ≤ 1 * 1 * (2 * π * R ^ 3)⁻¹ := by gcongr
            _ = 1 / (2 * π * R ^ 3) := by ring
        have hD2' : |tD2| ≤ 3 / (2 * π * R ^ 3) := by
          simp only [tD2, abs_neg, abs_mul, abs_div,
            abs_of_pos (show 0 < 2 * π * R ^ 5 by positivity)]
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          calc |ϱ.toFun (u.1 / d)| * |ϱ.toFun (u.2 / d)| * |u.2| * (3 * |u.2| / (2 * π * R ^ 5))
              ≤ 1 * 1 * R * (3 * R / (2 * π * R ^ 5)) := by gcongr
            _ = 3 / (2 * π * R ^ 3) := by field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith [hsumD]
    calc ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u‖
        ≤ |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (1, 0) (1, 0)| +
          |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (1, 0) (0, 1)| +
          |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (0, 1) (1, 0)| +
          |fderiv ℝ (fderiv ℝ (Gcut ϱ d)) u (0, 1) (0, 1)| :=
          norm_clm_prod_prod_real_le _
      _ ≤ 4 * ((2 * M₂ + 2 * M₁ ^ 2 + 2 * √2 * M₁ + 4) / (2 * π * R ^ 3)) := by linarith
      _ = K / R ^ 3 := by simp only [K]; ring

end SQG.FinishAux
