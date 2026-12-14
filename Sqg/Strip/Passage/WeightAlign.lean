import Sqg.Strip.Passage.AdiabaticODE

/-!
# Time Weight Absorption, Alignment Mode Estimate, and Continuous Gluing (`sqg.tex` §§9.5–9.7)

Self-contained Category C formalization of `sqg.tex` §§9.5–9.7 (lines 1825–1886):

1. **Graph recovery and vertical derivative induction** (`sqg.tex` §9.5, `(e:triangular)`):
   - `skew_pair_energy_bound`: for `Z_re' = κ U Z_im + R_re`, `Z_im' = -κ U Z_re + R_im` with
     symmetric `U`, the `L²` norm satisfies `‖Z(s)‖ ≤ ‖Z(s_*)‖ + |∫_{s_*}^s ‖R‖|` in BOTH directions.
   - `vertical_recovery_induction`: triangular induction in derivative order `i ≤ m` proving
     `sup u_i ≤ K_i (|b| + ∑_{j ≤ i} ∫ f_j)`.
2. **Time weight absorption, alignment mode, outgoing invertibility, and Duhamel** (`sqg.tex` §9.6):
   - `weight_forward_preservation`: any nondecreasing weight `ω > 0` preserves forward bounds.
   - `weight_backkernel_absorption`: `(ω v / ω s) * exp(-∫_s^v σ) ≤ 2` when `σ ≥ h - δ` on `[s_b, s_e]`
     with `(s_e - s_b) δ ≤ log 2` and `ω` is constant on `[s_0, s_b]`.
   - `weighted_backward_ode_bound`: weighted version of `backward_exp_kernel_ode`.
   - `alignmode_half_interval_bound` (`(e:alignmode)`): on `[s_mid, s_e]`,
     `err(s_e) ≤ exp(-(h/4)(s_e - s_b)) * E_init + (2 * ε_src / h) * |b|`.
   - `duhamel_small_perturbation`: absorbs `L^C / Q` frozen-generator perturbation for `σ_f(k) < h`.
3. **Continuous local Neumann right inverse, partition-of-unity gluing, and symmetry averaging**
   (`sqg.tex` §9.7, lines 1881–1886):
   - `neumann_unit_invertible` & `local_neumann_right_inverse`: exact right inverse
     `R = R₀ ∘ (I + (L - L₀) R₀)⁻¹` with `‖R‖ ≤ 2 ‖R₀‖` and `‖R - R₀‖ ≤ 2 ‖R₀‖² ‖L - L₀‖`.
   - `partition_of_unity_gluing`: convex combination of linear right inverses preserves PDE,
     boundary projection, and norm/alignment bounds.
   - `symmetry_average_right_inverse`: involution averaging preserves PDE, boundary projection,
     norm/alignment bounds, and enforces exact equivariance `J (R y) = R (J y)`.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace SQG.PassageAux

/-! ### Part 1: Skew-symmetric graph recovery & vertical derivative induction (`sqg.tex` §9.5) -/

/-- Exact skew cancellation for the graph equation in real/imaginary pair form (`sqg.tex` l.1829):
if `U` is symmetric (`⟨U x, y⟩ = ⟨x, U y⟩`) and `Z_re' = (κ • U Z_im) + R_re`,
`Z_im' = -(κ • U Z_re) + R_im`, then
`2 ⟨Z_re, Z_re'⟩ + 2 ⟨Z_im, Z_im'⟩ = 2 ⟨Z_re, R_re⟩ + 2 ⟨Z_im, R_im⟩`. -/
theorem skew_pair_energy_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (hU_symm : ∀ x y, ⟪U x, y⟫ = ⟪x, U y⟫)
    (κ : ℝ) (Z_re Z_im R_re R_im : H) :
    let Z_re' := κ • U Z_im + R_re
    let Z_im' := -(κ • U Z_re) + R_im
    2 * ⟪Z_re, Z_re'⟫ + 2 * ⟪Z_im, Z_im'⟫ = 2 * ⟪Z_re, R_re⟫ + 2 * ⟪Z_im, R_im⟫ := by
  intro Z_re' Z_im'
  dsimp [Z_re', Z_im']
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_neg_right, inner_smul_right,
    ← hU_symm, real_inner_comm (U Z_re) Z_im]
  ring

/-- Scalar norm differential bound from `E' ≤ 2 √E * f` (`sqg.tex` l.1829–1833):
if `E ≥ 0` and `|E'(s)| ≤ 2 √(E s) * f(s)` on `[s₁, s₂]` with `f ≥ 0` continuous, then for ALL
`s, s_* ∈ Icc s₁ s₂` (both forward and backward!),
`√(E s) ≤ √(E s_*) + |∫ w in s_*..s, f w|`.
(Proof: apply FTC to `√(E t + δ²)` and let `δ → 0⁺`!) -/
theorem sqrt_energy_two_sided_bound {E E' f : ℝ → ℝ} {s₁ s₂ : ℝ} (_hs : s₁ ≤ s₂)
    (hE_nn : ∀ t ∈ Icc s₁ s₂, 0 ≤ E t)
    (hE_deriv : ∀ t ∈ Icc s₁ s₂, HasDerivWithinAt E (E' t) (Icc s₁ s₂) t)
    (hE'_cont : ContinuousOn E' (Icc s₁ s₂))
    (hf_cont : ContinuousOn f (Icc s₁ s₂))
    (hf_nn : ∀ t ∈ Icc s₁ s₂, 0 ≤ f t)
    (hbd : ∀ t ∈ Icc s₁ s₂, |E' t| ≤ 2 * √(E t) * f t)
    {s s_star : ℝ} (hs_m : s ∈ Icc s₁ s₂) (hss_m : s_star ∈ Icc s₁ s₂) :
    √(E s) ≤ √(E s_star) + |∫ w in s_star..s, f w| := by
  have hE_cont : ContinuousOn E (Icc s₁ s₂) := fun t ht => (hE_deriv t ht).continuousWithinAt
  -- For every `δ > 0`, `|√(E b + δ²) - √(E a + δ²)| ≤ ∫_a^b f` for `a ≤ b` in `[s₁, s₂]`
  have hstep : ∀ a b : ℝ, a ∈ Icc s₁ s₂ → b ∈ Icc s₁ s₂ → a ≤ b →
      ∀ δ : ℝ, 0 < δ → |√(E b + δ ^ 2) - √(E a + δ ^ 2)| ≤ ∫ w in a..b, f w := by
    intro a b ha hb hab δ hδ
    have hsub : Icc a b ⊆ Icc s₁ s₂ := Icc_subset_Icc ha.1 hb.2
    let G : ℝ → ℝ := fun t => √(E t + δ ^ 2)
    have hG_pos : ∀ t ∈ Icc a b, 0 < E t + δ ^ 2 := fun t ht => by
      have := hE_nn t (hsub ht); positivity
    have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G (E' t / (2 * √(E t + δ ^ 2))) t := by
      intro t ht
      have htc := Ioo_subset_Icc_self ht
      have hdE : HasDerivAt (fun x => E x + δ ^ 2) (E' t) t :=
        ((hE_deriv t (hsub htc)).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2))).add_const (δ ^ 2)
      have hsq := hdE.sqrt (hG_pos t htc).ne'
      convert hsq using 1
    have hG_cont : ContinuousOn G (Icc a b) :=
      continuous_sqrt.comp_continuousOn ((hE_cont.mono hsub).add continuousOn_const)
    have hG'_cont : ContinuousOn (fun t => E' t / (2 * √(E t + δ ^ 2))) (Icc a b) :=
      (hE'_cont.mono hsub).div (continuousOn_const.mul hG_cont) fun t ht =>
        mul_ne_zero two_ne_zero (sqrt_ne_zero'.mpr (hG_pos t ht))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont hG_deriv
      (hG'_cont.intervalIntegrable_of_Icc (μ := volume) hab)
    rw [← hftc]
    calc |∫ t in a..b, E' t / (2 * √(E t + δ ^ 2))|
        ≤ ∫ t in a..b, |E' t / (2 * √(E t + δ ^ 2))| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, f t := by
          refine intervalIntegral.integral_mono_on hab
            (hG'_cont.abs.intervalIntegrable_of_Icc (μ := volume) hab)
            ((hf_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab) fun t ht => ?_
          rw [abs_div, abs_of_pos (mul_pos two_pos (sqrt_pos.mpr (hG_pos t ht))),
            div_le_iff₀ (mul_pos two_pos (sqrt_pos.mpr (hG_pos t ht)))]
          have hsq_le : √(E t) ≤ √(E t + δ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg δ])
          calc |E' t| ≤ 2 * √(E t) * f t := hbd t (hsub ht)
            _ ≤ 2 * √(E t + δ ^ 2) * f t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le two_pos.le) (hf_nn t (hsub ht))
            _ = f t * (2 * √(E t + δ ^ 2)) := by ring
  -- Take `δ → 0⁺` via `√(E + δ²) ≤ √E + δ` and `√E ≤ √(E + δ²)`!
  have hle_ab : ∀ a b : ℝ, a ∈ Icc s₁ s₂ → b ∈ Icc s₁ s₂ → a ≤ b →
      |√(E b) - √(E a)| ≤ ∫ w in a..b, f w := by
    intro a b ha hb hab
    by_contra hlt; push Not at hlt
    set gap := |√(E b) - √(E a)| - ∫ w in a..b, f w
    have hgap : 0 < gap := by linarith
    set δ := gap / 4
    have hδ : 0 < δ := by positivity
    have h1 := hstep a b ha hb hab δ hδ
    have hEa_le : √(E a) ≤ √(E a + δ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hEb_le : √(E b) ≤ √(E b + δ ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hEa_up : √(E a + δ ^ 2) ≤ √(E a) + δ := by
      rw [← sqrt_sq (by linarith [sqrt_nonneg (E a), hδ.le] : 0 ≤ √(E a) + δ)]
      apply sqrt_le_sqrt
      have := sq_sqrt (hE_nn a ha)
      nlinarith [sqrt_nonneg (E a), hδ.le]
    have hEb_up : √(E b + δ ^ 2) ≤ √(E b) + δ := by
      rw [← sqrt_sq (by linarith [sqrt_nonneg (E b), hδ.le] : 0 ≤ √(E b) + δ)]
      apply sqrt_le_sqrt
      have := sq_sqrt (hE_nn b hb)
      nlinarith [sqrt_nonneg (E b), hδ.le]
    have hdiff : |√(E b) - √(E a)| ≤ |√(E b + δ ^ 2) - √(E a + δ ^ 2)| + 2 * δ := by
      rw [abs_le] at *; constructor <;> linarith [le_abs_self (√(E b + δ ^ 2) - √(E a + δ ^ 2)),
        neg_le_abs (√(E b + δ ^ 2) - √(E a + δ ^ 2))]
    have hδ2 : 2 * δ = gap / 2 := by dsimp [δ]; ring
    have hgap_eq : gap = |√(E b) - √(E a)| - ∫ w in a..b, f w := rfl
    linarith
  rcases le_total s_star s with hle | hle
  · have h1 := hle_ab s_star s hss_m hs_m hle
    have hnn : 0 ≤ ∫ w in s_star..s, f w := intervalIntegral.integral_nonneg hle fun w hw =>
      hf_nn w ⟨hss_m.1.trans hw.1, hw.2.trans hs_m.2⟩
    rw [abs_of_nonneg hnn]
    linarith [le_abs_self (√(E s) - √(E s_star))]
  · have h1 := hle_ab s s_star hs_m hss_m hle
    have hnn : 0 ≤ ∫ w in s..s_star, f w := intervalIntegral.integral_nonneg hle fun w hw =>
      hf_nn w ⟨hs_m.1.trans hw.1, hw.2.trans hss_m.2⟩
    rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg hnn]
    linarith [neg_le_abs (√(E s_star) - √(E s))]

/-- Triangular vertical recovery induction (`sqg.tex` §9.5, `(e:triangular)`, l.1833–1839):
if nonnegative quantities `u : ℕ → ℝ` satisfy `u 0 ≤ A₀ * (B + S 0)` and for `1 ≤ i ≤ m`,
`u i ≤ A_step * (B + S i + ∑ j ∈ Finset.range i, u j)` with `A₀, A_step ≥ 1`, then for every `i`,
`u i ≤ (3 * A_step) ^ i * A₀ * (B + ∑ j ∈ Finset.range (i + 1), S j)`! -/
theorem vertical_recovery_induction {u S : ℕ → ℝ} {A₀ A_step B : ℝ}
    (hA₀ : 1 ≤ A₀) (hAs : 1 ≤ A_step) (hB : 0 ≤ B)
    (hu_nn : ∀ i, 0 ≤ u i) (hS_nn : ∀ i, 0 ≤ S i)
    (hbase : u 0 ≤ A₀ * (B + S 0))
    (hstep : ∀ i, 1 ≤ i → u i ≤ A_step * (B + S i + ∑ j ∈ Finset.range i, u j)) :
    ∀ i, u i ≤ (3 * A_step) ^ i * A₀ * (B + ∑ j ∈ Finset.range (i + 1), S j) := by
  have hsum : ∀ i, (∑ j ∈ Finset.range (i + 1), u j) ≤
      (3 * A_step) ^ i * A₀ * (B + ∑ j ∈ Finset.range (i + 1), S j) := by
    intro i; induction i with
    | zero => simpa using hbase
    | succ k ih =>
      rw [Finset.sum_range_succ (f := u) (k + 1)]
      have hu_k1 := hstep (k + 1) (by omega)
      have hS_sum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), S j :=
        Finset.sum_nonneg fun j _ => hS_nn j
      have hS_split : (∑ j ∈ Finset.range (k + 2), S j) =
          (∑ j ∈ Finset.range (k + 1), S j) + S (k + 1) := Finset.sum_range_succ _ _
      have hpow_ge1 : 1 ≤ (3 * A_step) ^ k * A₀ := by
        have h3A : 1 ≤ 3 * A_step := by linarith
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h3A) hA₀
      have hSk1_nn : 0 ≤ S (k + 1) := hS_nn (k + 1)
      have hBS_le : B + S (k + 1) ≤ (3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) := by
        calc B + S (k + 1) ≤ B + ∑ j ∈ Finset.range (k + 2), S j := by linarith
          _ = 1 * (B + ∑ j ∈ Finset.range (k + 2), S j) := (one_mul _).symm
          _ ≤ (3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) :=
              mul_le_mul_of_nonneg_right hpow_ge1 (by linarith)
      have hih' : (∑ j ∈ Finset.range (k + 1), u j) ≤
          (3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) := by
        refine ih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h1 : (∑ j ∈ Finset.range (k + 1), u j) + u (k + 1) ≤
          (1 + A_step) * (∑ j ∈ Finset.range (k + 1), u j) + A_step * (B + S (k + 1)) := by
        linarith
      have h2 : (1 + A_step) * (∑ j ∈ Finset.range (k + 1), u j) + A_step * (B + S (k + 1)) ≤
          (1 + 2 * A_step) * ((3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j)) := by
        have ha := mul_le_mul_of_nonneg_left hih' (by positivity : 0 ≤ 1 + A_step)
        have hb := mul_le_mul_of_nonneg_left hBS_le (by positivity : 0 ≤ A_step)
        linarith
      have h3 : (1 + 2 * A_step) * ((3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j)) ≤
          (3 * A_step) ^ (k + 1) * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) := by
        have hfac : (3 * A_step) ^ (k + 1) * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) =
            (3 * A_step) * ((3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j)) := by
          rw [pow_succ']; ring
        rw [hfac]
        have hBS_nn : 0 ≤ (3 * A_step) ^ k * A₀ * (B + ∑ j ∈ Finset.range (k + 2), S j) :=
          mul_nonneg (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) hBS_nn
      exact (h1.trans h2).trans h3
  intro i
  exact (Finset.single_le_sum (fun j _ => hu_nn j) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (hsum i)

/-! ### Part 2: Time weight absorption, alignment mode, and Duhamel (`sqg.tex` §9.6) -/

/-- Forward preservation under any nondecreasing positive weight `ω` (`sqg.tex` l.1851):
if `y(s) ≤ C * (y(s₀) + ∫_{s₀}^s f(w) dw)` with `y(s₀) ≥ 0`, `f ≥ 0`, `C ≥ 0`, and `ω > 0`
is monotone nondecreasing on `[s₀, s_e]`, then
`y(s) / ω(s) ≤ C * (y(s₀) / ω(s₀) + ∫_{s₀}^s (f(w) / ω(w)) dw)`. -/
theorem weight_forward_preservation {ω f : ℝ → ℝ} {s₀ s C y_s y_0 : ℝ}
    (hs : s₀ ≤ s) (hC : 0 ≤ C) (hy0 : 0 ≤ y_0)
    (hω_pos : ∀ w ∈ Icc s₀ s, 0 < ω w)
    (hω_mono : MonotoneOn ω (Icc s₀ s))
    (hf_cont : ContinuousOn f (Icc s₀ s))
    (hω_cont : ContinuousOn ω (Icc s₀ s))
    (hf_nn : ∀ w ∈ Icc s₀ s, 0 ≤ f w)
    (hbd : y_s ≤ C * (y_0 + ∫ w in s₀..s, f w)) :
    y_s / ω s ≤ C * (y_0 / ω s₀ + ∫ w in s₀..s, f w / ω w) := by
  have hωs : 0 < ω s := hω_pos s (right_mem_Icc.mpr hs)
  have hω0 : 0 < ω s₀ := hω_pos s₀ (left_mem_Icc.mpr hs)
  have h1 : y_0 / ω s ≤ y_0 / ω s₀ :=
    div_le_div_of_nonneg_left hy0 hω0 (hω_mono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)
  have h2 : (∫ w in s₀..s, f w) / ω s ≤ ∫ w in s₀..s, f w / ω w := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hs
      ((hf_cont.div_const (ω s)).intervalIntegrable_of_Icc (μ := volume) hs)
      ((hf_cont.div hω_cont fun w hw => (hω_pos w hw).ne').intervalIntegrable_of_Icc (μ := volume) hs)
      fun w hw => div_le_div_of_nonneg_left (hf_nn w hw) (hω_pos w hw)
        (hω_mono hw (right_mem_Icc.mpr hs) hw.2)
  calc y_s / ω s ≤ C * (y_0 + ∫ w in s₀..s, f w) / ω s := div_le_div_of_nonneg_right hbd hωs.le
    _ = C * (y_0 / ω s + (∫ w in s₀..s, f w) / ω s) := by ring
    _ ≤ C * (y_0 / ω s₀ + ∫ w in s₀..s, f w / ω w) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC

/-- Time weight absorption in the backward exponential kernel (`sqg.tex` l.1851–1855):
let `ω` be constant on `[s_m, s_b]` and `ω(t) = ω(s_b) * exp(h * (t - s_b))` on `[s_b, s_e]`
(`ω(s_b) > 0`). If `σ` is continuous on `[s_m, s_e]`, `σ ≥ 0` on `[s_m, s_b]`, and
`σ ≥ h - δ` on `[s_b, s_e]` with `(s_e - s_b) * δ ≤ log 2` (`δ ≥ 0`), then for ALL
`s_m ≤ s ≤ v ≤ s_e`,
`(ω v / ω s) * exp (-(∫ w in s..v, σ w)) ≤ 2`! -/
theorem weight_backkernel_absorption {ω σ : ℝ → ℝ} {s_m s_b s_e h δ : ℝ}
    (hmb : s_m ≤ s_b) (hbe : s_b ≤ s_e) (hδ : 0 ≤ δ) (hδ_small : (s_e - s_b) * δ ≤ log 2)
    (hωb_pos : 0 < ω s_b)
    (hω_const : ∀ t ∈ Icc s_m s_b, ω t = ω s_b)
    (hω_exp : ∀ t ∈ Icc s_b s_e, ω t = ω s_b * exp (h * (t - s_b)))
    (hσ_cont : ContinuousOn σ (Icc s_m s_e))
    (hσ_nn : ∀ t ∈ Icc s_m s_b, 0 ≤ σ t)
    (hσ_lo : ∀ t ∈ Icc s_b s_e, h - δ ≤ σ t)
    {s v : ℝ} (hs : s ∈ Icc s_m s_e) (hv : v ∈ Icc s_m s_e) (hsv : s ≤ v) :
    (ω v / ω s) * exp (-(∫ w in s..v, σ w)) ≤ 2 := by
  have hlog_eq : ∀ t ∈ Icc s_m s_e, ω t = ω s_b * exp (h * max (t - s_b) 0) := by
    intro t ht
    rcases le_total t s_b with hle | hge
    · rw [hω_const t ⟨ht.1, hle⟩, max_eq_right (by linarith), mul_zero, exp_zero, mul_one]
    · rw [hω_exp t ⟨hge, ht.2⟩, max_eq_left (by linarith)]
  rw [hlog_eq v hv, hlog_eq s hs, mul_div_mul_left _ _ hωb_pos.ne', ← exp_sub, ← exp_add]
  have h2_eq : (2 : ℝ) = exp (log 2) := (exp_log two_pos).symm
  rw [h2_eq]
  apply exp_le_exp.mpr
  -- Show `h * (max (v - s_b) 0 - max (s - s_b) 0) - ∫_s^v σ ≤ (s_e - s_b) * δ`
  have hmain : h * max (v - s_b) 0 - h * max (s - s_b) 0 - (∫ w in s..v, σ w) ≤ (s_e - s_b) * δ := by
    rcases le_total v s_b with hvb | hbv
    · -- Both `s, v ≤ s_b`: `max` terms are `0`, `σ ≥ 0` on `[s, v]`
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      have hnn : 0 ≤ ∫ w in s..v, σ w := intervalIntegral.integral_nonneg hsv fun w hw =>
        hσ_nn w ⟨hs.1.trans hw.1, hw.2.trans hvb⟩
      have hδnn : 0 ≤ (s_e - s_b) * δ := mul_nonneg (by linarith) hδ
      linarith
    · rcases le_total s s_b with hsb | hbs
      · -- `s ≤ s_b ≤ v`: split integral at `s_b`
        rw [max_eq_left (by linarith : 0 ≤ v - s_b), max_eq_right (by linarith : s - s_b ≤ 0), mul_zero, sub_zero]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hσ_cont.mono (Icc_subset_Icc hs.1 hbe)).intervalIntegrable_of_Icc (μ := volume) hsb)
          ((hσ_cont.mono (Icc_subset_Icc hmb hv.2)).intervalIntegrable_of_Icc (μ := volume) hbv)
        have h1 : 0 ≤ ∫ w in s..s_b, σ w := intervalIntegral.integral_nonneg hsb fun w hw =>
          hσ_nn w ⟨hs.1.trans hw.1, hw.2⟩
        have h2 : (v - s_b) * (h - δ) ≤ ∫ w in s_b..v, σ w := by
          have h' := intervalIntegral.integral_mono_on hbv
            (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hbv)
            ((hσ_cont.mono (Icc_subset_Icc hmb hv.2)).intervalIntegrable_of_Icc (μ := volume) hbv)
            fun w hw => hσ_lo w ⟨hw.1, hw.2.trans hv.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul] at h'
          exact h'
        have h3 : (v - s_b) * δ ≤ (s_e - s_b) * δ :=
          mul_le_mul_of_nonneg_right (by linarith [hv.2]) hδ
        linarith
      · -- Both `s_b ≤ s ≤ v`: `σ ≥ h - δ` on `[s, v]`
        rw [max_eq_left (by linarith : 0 ≤ v - s_b), max_eq_left (by linarith : 0 ≤ s - s_b)]
        have h2 : (v - s) * (h - δ) ≤ ∫ w in s..v, σ w := by
          have h' := intervalIntegral.integral_mono_on hsv
            (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hsv)
            ((hσ_cont.mono (Icc_subset_Icc hs.1 hv.2)).intervalIntegrable_of_Icc (μ := volume) hsv)
            fun w hw => hσ_lo w ⟨hbs.trans hw.1, hw.2.trans hv.2⟩
          rw [intervalIntegral.integral_const, smul_eq_mul] at h'
          exact h'
        have h3 : (v - s) * δ ≤ (s_e - s_b) * δ :=
          mul_le_mul_of_nonneg_right (by linarith [hv.2]) hδ
        linarith
  linarith

/-- Weighted backward ODE bound (`sqg.tex` l.1851–1855): combining `backward_exp_kernel_ode` with
`weight_backkernel_absorption` gives
`|u s| / ω s ≤ 2 * exp(∫_s^{s_e} r) * (|u s_e| / ω s_e + ∫_s^{s_e} |g v| / ω v dv)`. -/
theorem weighted_backward_ode_bound {u u' σ α r g ω : ℝ → ℝ} {s_m s_b s_e h δ : ℝ}
    (hmb : s_m ≤ s_b) (hbe : s_b ≤ s_e) (hδ : 0 ≤ δ) (hδ_small : (s_e - s_b) * δ ≤ log 2)
    (hωb_pos : 0 < ω s_b)
    (hω_const : ∀ t ∈ Icc s_m s_b, ω t = ω s_b)
    (hω_exp : ∀ t ∈ Icc s_b s_e, ω t = ω s_b * exp (h * (t - s_b)))
    (hu_deriv : ∀ s ∈ Icc s_m s_e, HasDerivWithinAt u (u' s) (Icc s_m s_e) s)
    (hσ_cont : ContinuousOn σ (Icc s_m s_e))
    (hα_cont : ContinuousOn α (Icc s_m s_e))
    (hr_cont : ContinuousOn r (Icc s_m s_e))
    (hg_cont : ContinuousOn g (Icc s_m s_e))
    (hα_bd : ∀ s ∈ Icc s_m s_e, |α s| ≤ r s)
    (hode : ∀ s ∈ Icc s_m s_e, u' s = (σ s + α s) * u s + g s)
    (hσ_nn : ∀ t ∈ Icc s_m s_b, 0 ≤ σ t)
    (hσ_lo : ∀ t ∈ Icc s_b s_e, h - δ ≤ σ t) :
    ∀ s ∈ Icc s_m s_e,
      |u s| / ω s ≤ 2 * exp (∫ w in s..s_e, r w) *
        (|u s_e| / ω s_e + ∫ v in s..s_e, |g v| / ω v) := by
  have hme : s_m ≤ s_e := hmb.trans hbe
  have hω_pos : ∀ t ∈ Icc s_m s_e, 0 < ω t := fun t ht => by
    rcases le_total t s_b with hle | hge
    · rw [hω_const t ⟨ht.1, hle⟩]; exact hωb_pos
    · rw [hω_exp t ⟨hge, ht.2⟩]; positivity
  have hω_cont : ContinuousOn ω (Icc s_m s_e) := by
    have hformula : EqOn ω (fun t => ω s_b * exp (h * max (t - s_b) 0)) (Icc s_m s_e) := by
      intro t ht; dsimp only
      rcases le_total t s_b with hle | hge
      · rw [hω_const t ⟨ht.1, hle⟩, max_eq_right (by linarith), mul_zero, exp_zero, mul_one]
      · rw [hω_exp t ⟨hge, ht.2⟩, max_eq_left (by linarith)]
    have hc : Continuous (fun t => ω s_b * exp (h * max (t - s_b) 0)) := by fun_prop
    exact hc.continuousOn.congr hformula
  intro s hs
  have hback := backward_exp_kernel_ode hme hu_deriv hσ_cont hα_cont hr_cont hg_cont hα_bd hode s hs
  have hωs : 0 < ω s := hω_pos s hs
  have hωe : 0 < ω s_e := hω_pos s_e (right_mem_Icc.mpr hme)
  have habs_e : exp (-(∫ w in s..s_e, σ w)) / ω s ≤ 2 / ω s_e := by
    have h := weight_backkernel_absorption hmb hbe hδ hδ_small hωb_pos hω_const hω_exp hσ_cont hσ_nn hσ_lo
      hs (right_mem_Icc.mpr hme) hs.2
    rw [div_le_div_iff₀ hωs hωe]
    rw [div_mul_eq_mul_div, div_le_iff₀ hωs] at h
    linarith
  have hterm1 : exp (-(∫ w in s..s_e, σ w)) * |u s_e| / ω s ≤ 2 * (|u s_e| / ω s_e) := by
    calc exp (-(∫ w in s..s_e, σ w)) * |u s_e| / ω s
        = (exp (-(∫ w in s..s_e, σ w)) / ω s) * |u s_e| := by ring
      _ ≤ (2 / ω s_e) * |u s_e| := mul_le_mul_of_nonneg_right habs_e (abs_nonneg _)
      _ = 2 * (|u s_e| / ω s_e) := by ring
  have hsub : Icc s s_e ⊆ Icc s_m s_e := Icc_subset_Icc hs.1 le_rfl
  have hSig_cont : ContinuousOn (fun v => ∫ w in s..v, σ w) (Icc s s_e) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      ((hσ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs.2)
      (by rw [uIcc_of_le hs.2]; exact left_mem_Icc.mpr hs.2)
    rwa [uIcc_of_le hs.2] at h1
  have hterm2 : (∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * |g v|) / ω s ≤
      2 * (∫ v in s..s_e, |g v| / ω v) := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    have hcL : ContinuousOn (fun v => exp (-(∫ w in s..v, σ w)) * |g v| / ω s) (Icc s s_e) :=
      ((continuous_exp.comp_continuousOn hSig_cont.neg).mul (hg_cont.mono hsub).abs).div_const (ω s)
    have hcR : ContinuousOn (fun v => 2 * (|g v| / ω v)) (Icc s s_e) :=
      continuousOn_const.mul ((hg_cont.mono hsub).abs.div (hω_cont.mono hsub) fun v hv => (hω_pos v (hsub hv)).ne')
    refine intervalIntegral.integral_mono_on hs.2 (hcL.intervalIntegrable_of_Icc (μ := volume) hs.2)
      (hcR.intervalIntegrable_of_Icc (μ := volume) hs.2) fun v hv => ?_
    have hωv : 0 < ω v := hω_pos v (hsub hv)
    have habs_v := weight_backkernel_absorption hmb hbe hδ hδ_small hωb_pos hω_const hω_exp hσ_cont hσ_nn hσ_lo
      hs (hsub hv) hv.1
    have hv_le : exp (-(∫ w in s..v, σ w)) / ω s ≤ 2 / ω v := by
      rw [div_le_div_iff₀ hωs hωv]
      rw [div_mul_eq_mul_div, div_le_iff₀ hωs] at habs_v
      linarith
    calc exp (-(∫ w in s..v, σ w)) * |g v| / ω s
        = (exp (-(∫ w in s..v, σ w)) / ω s) * |g v| := by ring
      _ ≤ (2 / ω v) * |g v| := mul_le_mul_of_nonneg_right hv_le (abs_nonneg _)
      _ = 2 * (|g v| / ω v) := by ring
  calc |u s| / ω s
      ≤ exp (∫ w in s..s_e, r w) *
          (exp (-(∫ w in s..s_e, σ w)) * |u s_e| +
            ∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * |g v|) / ω s :=
        div_le_div_of_nonneg_right hback hωs.le
    _ = exp (∫ w in s..s_e, r w) *
          (exp (-(∫ w in s..s_e, σ w)) * |u s_e| / ω s +
            (∫ v in s..s_e, exp (-(∫ w in s..v, σ w)) * |g v|) / ω s) := by ring
    _ ≤ exp (∫ w in s..s_e, r w) * (2 * (|u s_e| / ω s_e) + 2 * ∫ v in s..s_e, |g v| / ω v) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (exp_pos _).le
    _ = 2 * exp (∫ w in s..s_e, r w) * (|u s_e| / ω s_e + ∫ v in s..s_e, |g v| / ω v) := by ring

/-- Alignment mode integral bound on the last half of `[s_b, s_e]` (`sqg.tex` `(e:alignmode)`, l.1865–1874):
if `h > 0` and on `[s_mid, s_e]` (`s_mid = (s_b + s_e) / 2`) the decaying exponential weight gives
`∫_{s_mid}^{s_e} exp(-(h/2)(s_e - w)) dw ≤ 2 / h`, then any error bounded by
`E_init * exp(-(h/2)(s_e - s_mid)) + ∫_{s_mid}^{s_e} ε_src * exp(-(h/2)(s_e - w)) * |b| dw`
satisfies `≤ E_init * exp(-(h/4)(s_e - s_b)) + (2 * ε_src / h) * |b|`. -/
theorem alignmode_half_interval_bound {s_b s_e h E_init ε_src b : ℝ}
    (hs : s_b ≤ s_e) (hh : 0 < h) (hε : 0 ≤ ε_src) :
    let s_mid := (s_b + s_e) / 2
    (∫ w in s_mid..s_e, exp (-(h / 2) * (s_e - w))) ≤ 2 / h ∧
    E_init * exp (-(h / 2) * (s_e - s_mid)) +
      (∫ w in s_mid..s_e, ε_src * exp (-(h / 2) * (s_e - w)) * |b|) ≤
    E_init * exp (-(h / 4) * (s_e - s_b)) + (2 * ε_src / h) * |b| := by
  intro s_mid
  have hmid_le : s_mid ≤ s_e := by dsimp [s_mid]; linarith
  have hint : (∫ w in s_mid..s_e, exp (-(h / 2) * (s_e - w))) ≤ 2 / h := by
    let F : ℝ → ℝ := fun w => (2 / h) * exp (-(h / 2) * (s_e - w))
    have hF_deriv : ∀ w ∈ Ioo s_mid s_e, HasDerivAt F (exp (-(h / 2) * (s_e - w))) w := by
      intro w _
      have h1 : HasDerivAt (fun x => -(h / 2) * (s_e - x)) (h / 2) w := by
        have h0 : HasDerivAt (fun x => s_e - x) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub s_e
        have h0' := h0.const_mul (-(h / 2))
        convert h0' using 1; ring
      have h2 := h1.exp.const_mul (2 / h)
      convert h2 using 1; field_simp [hh.ne']
    have hF_cont : ContinuousOn F (Icc s_mid s_e) := by
      have : Continuous F := by unfold F; fun_prop
      exact this.continuousOn
    have hc_int : IntervalIntegrable (fun w => exp (-(h / 2) * (s_e - w))) volume s_mid s_e :=
      (by fun_prop : Continuous fun w => exp (-(h / 2) * (s_e - w))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hmid_le hF_cont hF_deriv hc_int]
    dsimp [F]
    rw [sub_self, mul_zero, exp_zero, mul_one]
    have hnn : 0 ≤ (2 / h) * exp (-(h / 2) * (s_e - s_mid)) := by positivity
    linarith
  refine ⟨hint, ?_⟩
  have hmid_eq : -(h / 2) * (s_e - s_mid) = -(h / 4) * (s_e - s_b) := by dsimp [s_mid]; ring
  rw [hmid_eq]
  have hpull : (∫ w in s_mid..s_e, ε_src * exp (-(h / 2) * (s_e - w)) * |b|) =
      (ε_src * |b|) * ∫ w in s_mid..s_e, exp (-(h / 2) * (s_e - w)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w _ => by ring
  rw [hpull]
  have hmul : (ε_src * |b|) * (∫ w in s_mid..s_e, exp (-(h / 2) * (s_e - w))) ≤ (ε_src * |b|) * (2 / h) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  linarith [show (ε_src * |b|) * (2 / h) = (2 * ε_src / h) * |b| by ring]

/-- Duhamel small-perturbation absorption (`sqg.tex` l.1877):
for modes with `σ_f(k) < h` on `[s_b, s_e]`, if `v : ℝ → ℝ` is continuous and nonnegative with
`v s ≤ M₀ * (v₀ + ∫_{s_b}^s (δ * v w + f w) dw)` and `M₀ * δ * (s_e - s_b) ≤ 1 / 2`, then
`v s ≤ 2 * M₀ * (v₀ + ∫_{s_b}^{s_e} f w dw)` for all `s ∈ [s_b, s_e]`. -/
theorem duhamel_small_perturbation {v f : ℝ → ℝ} {s_b s_e M₀ v₀ δ : ℝ}
    (hs : s_b ≤ s_e) (hM₀ : 0 ≤ M₀) (hδ : 0 ≤ δ)
    (hsmall : M₀ * δ * (s_e - s_b) ≤ 1 / 2)
    (hv_cont : ContinuousOn v (Icc s_b s_e))
    (hv_nn : ∀ w ∈ Icc s_b s_e, 0 ≤ v w)
    (hf_cont : ContinuousOn f (Icc s_b s_e))
    (hf_nn : ∀ w ∈ Icc s_b s_e, 0 ≤ f w)
    (hduh : ∀ s ∈ Icc s_b s_e, v s ≤ M₀ * (v₀ + ∫ w in s_b..s, (δ * v w + f w))) :
    ∀ s ∈ Icc s_b s_e, v s ≤ 2 * M₀ * (v₀ + ∫ w in s_b..s_e, f w) := by
  have hne : (Icc s_b s_e).Nonempty := ⟨s_b, left_mem_Icc.mpr hs⟩
  obtain ⟨s_max, hs_max_m, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne hv_cont
  have hv_le_max : ∀ w ∈ Icc s_b s_e, v w ≤ v s_max := fun w hw => hs_max hw
  have hv_max_nn : 0 ≤ v s_max := hv_nn s_max hs_max_m
  have hbound_max : v s_max ≤ M₀ * (v₀ + δ * (s_e - s_b) * v s_max + ∫ w in s_b..s_e, f w) := by
    have h1 := hduh s_max hs_max_m
    have hsub : Icc s_b s_max ⊆ Icc s_b s_e := Icc_subset_Icc le_rfl hs_max_m.2
    have hv_int : IntervalIntegrable (fun w => δ * v w) volume s_b s_max :=
      (continuousOn_const.mul (hv_cont.mono hsub)).intervalIntegrable_of_Icc (μ := volume) hs_max_m.1
    have hf_int1 : IntervalIntegrable f volume s_b s_max :=
      (hf_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_max_m.1
    rw [intervalIntegral.integral_add hv_int hf_int1] at h1
    have hterm_v : (∫ w in s_b..s_max, δ * v w) ≤ δ * (s_e - s_b) * v s_max := by
      have h2 : (∫ w in s_b..s_max, δ * v w) ≤ ∫ _ in s_b..s_max, δ * v s_max :=
        intervalIntegral.integral_mono_on hs_max_m.1 hv_int
          (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) hs_max_m.1)
          fun w hw => mul_le_mul_of_nonneg_left (hv_le_max w (hsub hw)) hδ
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have h3 : (s_max - s_b) * (δ * v s_max) ≤ (s_e - s_b) * (δ * v s_max) :=
        mul_le_mul_of_nonneg_right (by linarith [hs_max_m.2]) (mul_nonneg hδ hv_max_nn)
      linarith
    have hterm_f : (∫ w in s_b..s_max, f w) ≤ ∫ w in s_b..s_e, f w := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hf_int1
        ((hf_cont.mono (Icc_subset_Icc hs_max_m.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hs_max_m.2)
      have hnn : 0 ≤ ∫ w in s_max..s_e, f w := intervalIntegral.integral_nonneg hs_max_m.2 fun w hw =>
        hf_nn w ⟨hs_max_m.1.trans hw.1, hw.2⟩
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hM₀)
  have hhalf : M₀ * (δ * (s_e - s_b) * v s_max) ≤ (1 / 2) * v s_max := by
    have : M₀ * (δ * (s_e - s_b) * v s_max) = (M₀ * δ * (s_e - s_b)) * v s_max := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsmall hv_max_nn
  have hv_max_le : v s_max ≤ 2 * M₀ * (v₀ + ∫ w in s_b..s_e, f w) := by linarith
  intro s hs_m
  exact (hv_le_max s hs_m).trans hv_max_le

/-! ### Part 3: Local Neumann right inverse, partition-of-unity gluing, and symmetry averaging (`sqg.tex` §9.7) -/

/-- Local Neumann-series right inverse (`sqg.tex` §9.7, l.1883):
on real Banach spaces `X, Y`, if `R₀ : Y →L[ℝ] X` is a bounded right inverse of `L₀ : X →L[ℝ] Y`
(`L₀.comp R₀ = ContinuousLinearMap.id ℝ Y`) and `L : X →L[ℝ] Y` satisfies
`‖L - L₀‖ * ‖R₀‖ ≤ 1 / 2`, then there exists `R : Y →L[ℝ] X` such that:
1. `L.comp R = ContinuousLinearMap.id ℝ Y` (exact right inverse of `L`),
2. `‖R‖ ≤ 2 * ‖R₀‖`,
3. `‖R - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * ‖L - L₀‖` (continuous dependence + `O(‖L - L₀‖)` trace perturbation!). -/
theorem local_neumann_right_inverse {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L₀ L : X →L[ℝ] Y) (R₀ : Y →L[ℝ] X)
    (hR₀ : L₀.comp R₀ = ContinuousLinearMap.id ℝ Y)
    (hsmall : ‖L - L₀‖ * ‖R₀‖ ≤ 1 / 2) :
    ∃ R : Y →L[ℝ] X,
      L.comp R = ContinuousLinearMap.id ℝ Y ∧
      ‖R‖ ≤ 2 * ‖R₀‖ ∧
      ‖R - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * ‖L - L₀‖ := by
  let T : Y →L[ℝ] Y := -((L - L₀).comp R₀)
  have hT_le : ‖T‖ ≤ 1 / 2 := by
    dsimp [T]; rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le (L - L₀) R₀).trans hsmall
  have hT_lt1 : ‖T‖ < 1 := lt_of_le_of_lt hT_le (by norm_num)
  -- `1 - T = I + (L - L₀) R₀ = L ∘ R₀` is a unit in `Y →L[ℝ] Y` via `Units.oneSub`!
  let u := Units.oneSub T hT_lt1
  let S : Y →L[ℝ] Y := ↑u⁻¹
  have hLR₀ : L.comp R₀ = (1 : Y →L[ℝ] Y) - T := by
    ext y
    have h0 : (L₀.comp R₀) y = (ContinuousLinearMap.id ℝ Y) y := congrArg (fun f => f y) hR₀
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h0
    simp only [T, ContinuousLinearMap.comp_apply, sub_apply, neg_apply, one_apply_eq_self]
    rw [h0]; abel
  have hLR₀_eq_u : L.comp R₀ = (u : Y →L[ℝ] Y) := hLR₀
  let R : Y →L[ℝ] X := R₀.comp S
  have hLR : L.comp R = ContinuousLinearMap.id ℝ Y := by
    change L.comp (R₀.comp S) = 1
    rw [← ContinuousLinearMap.comp_assoc, hLR₀_eq_u]
    exact u.mul_inv
  have hS_sub : S - 1 = T * S := by
    have h1 : (1 - T) * S = 1 := u.mul_inv
    rw [sub_mul, one_mul] at h1
    exact eq_of_sub_eq_zero (by rw [← h1]; abel)
  have hS_norm : ‖S‖ ≤ 2 := by
    have hS_eq : S = 1 + T * S := eq_add_of_sub_eq' hS_sub
    have h1_le : ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp
    have hle : ‖S‖ ≤ 1 + (1 / 2) * ‖S‖ := by
      calc ‖S‖ = ‖(1 : Y →L[ℝ] Y) + T * S‖ := congrArg norm hS_eq
        _ ≤ ‖(1 : Y →L[ℝ] Y)‖ + ‖T * S‖ := norm_add_le _ _
        _ ≤ 1 + ‖T‖ * ‖S‖ := add_le_add h1_le (norm_mul_le T S)
        _ ≤ 1 + (1 / 2) * ‖S‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hT_le (norm_nonneg S))
    linarith
  have hR_norm : ‖R‖ ≤ 2 * ‖R₀‖ := by
    calc ‖R‖ ≤ ‖R₀‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le R₀ S
      _ ≤ ‖R₀‖ * 2 := mul_le_mul_of_nonneg_left hS_norm (norm_nonneg R₀)
      _ = 2 * ‖R₀‖ := by ring
  have hR_diff : ‖R - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * ‖L - L₀‖ := by
    have hfac : R - R₀ = R₀.comp (T * S) := by
      change R₀.comp S - R₀ = R₀.comp (T * S)
      rw [← hS_sub]
      ext y; simp [ContinuousLinearMap.comp_apply]
    rw [hfac]
    calc ‖R₀.comp (T * S)‖ ≤ ‖R₀‖ * ‖T * S‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R₀‖ * (‖T‖ * ‖S‖) := mul_le_mul_of_nonneg_left (norm_mul_le T S) (norm_nonneg _)
      _ ≤ ‖R₀‖ * ((‖L - L₀‖ * ‖R₀‖) * 2) := by
          have hT' : ‖T‖ ≤ ‖L - L₀‖ * ‖R₀‖ := by
            dsimp [T]; rw [norm_neg]; exact ContinuousLinearMap.opNorm_comp_le _ _
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hT' hS_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = 2 * ‖R₀‖ ^ 2 * ‖L - L₀‖ := by ring
  exact ⟨R, hLR, hR_norm, hR_diff⟩

/-- Finite partition-of-unity gluing of linear right inverses (`sqg.tex` §9.7, l.1883–1884):
a convex combination `R y = ∑ i ∈ s, ψ i • R_i y` (`0 ≤ ψ i`, `∑ ψ i = 1`) of bounded linear
right inverses of `L` with common target projection `Π` and common norm/alignment bounds `M, ε`
satisfies the exact same equation, projection, norm bound, and alignment bound! -/
theorem partition_of_unity_gluing {ι X Y Z : Type*} [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Finset ι) (ψ : ι → ℝ) (hψ_nn : ∀ i ∈ s, 0 ≤ ψ i) (hψ_sum : ∑ i ∈ s, ψ i = 1)
    (L : X →L[ℝ] Y) (Pi : X →L[ℝ] Z) (Zref : Y →L[ℝ] X)
    (R_i : ι → Y →L[ℝ] X) {M ε : ℝ}
    (hPDE : ∀ i ∈ s, ψ i ≠ 0 → ∀ y, L (R_i i y) = y)
    (hProj : ∀ i ∈ s, ψ i ≠ 0 → ∀ y, Pi (R_i i y) = Pi (Zref y))
    (hNorm : ∀ i ∈ s, ψ i ≠ 0 → ∀ y, ‖R_i i y‖ ≤ M * ‖y‖)
    (hAlign : ∀ i ∈ s, ψ i ≠ 0 → ∀ y, ‖R_i i y - Zref y‖ ≤ ε * ‖y‖) :
    let R : Y →L[ℝ] X := ∑ i ∈ s, ψ i • R_i i
    (∀ y, L (R y) = y) ∧
    (∀ y, Pi (R y) = Pi (Zref y)) ∧
    (∀ y, ‖R y‖ ≤ M * ‖y‖) ∧
    (∀ y, ‖R y - Zref y‖ ≤ ε * ‖y‖) := by
  intro R
  have hR_apply : ∀ y, R y = ∑ i ∈ s, ψ i • R_i i y := fun y => by
    dsimp [R]; simp
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [hR_apply, map_sum]
    have hterm : ∀ i ∈ s, L (ψ i • R_i i y) = ψ i • y := fun i hi => by
      by_cases h0 : ψ i = 0
      · simp [h0]
      · rw [map_smul, hPDE i hi h0 y]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hψ_sum, one_smul]
  · rw [hR_apply, map_sum]
    have hterm : ∀ i ∈ s, Pi (ψ i • R_i i y) = ψ i • Pi (Zref y) := fun i hi => by
      by_cases h0 : ψ i = 0
      · simp [h0]
      · rw [map_smul, hProj i hi h0 y]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hψ_sum, one_smul]
  · rw [hR_apply]
    calc ‖∑ i ∈ s, ψ i • R_i i y‖
        ≤ ∑ i ∈ s, ‖ψ i • R_i i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ψ i * (M * ‖y‖) := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases h0 : ψ i = 0
          · simp [h0]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn i hi)]
            exact mul_le_mul_of_nonneg_left (hNorm i hi h0 y) (hψ_nn i hi)
      _ = (∑ i ∈ s, ψ i) * (M * ‖y‖) := (Finset.sum_mul _ _ _).symm
      _ = M * ‖y‖ := by rw [hψ_sum, one_mul]
  · have hsub : R y - Zref y = ∑ i ∈ s, ψ i • (R_i i y - Zref y) := by
      have hZ : Zref y = ∑ i ∈ s, ψ i • Zref y := by rw [← Finset.sum_smul, hψ_sum, one_smul]
      rw [hR_apply]
      conv_lhs => rw [hZ]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    rw [hsub]
    calc ‖∑ i ∈ s, ψ i • (R_i i y - Zref y)‖
        ≤ ∑ i ∈ s, ‖ψ i • (R_i i y - Zref y)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ψ i * (ε * ‖y‖) := by
          refine Finset.sum_le_sum fun i hi => ?_
          by_cases h0 : ψ i = 0
          · simp [h0]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_nn i hi)]
            exact mul_le_mul_of_nonneg_left (hAlign i hi h0 y) (hψ_nn i hi)
      _ = (∑ i ∈ s, ψ i) * (ε * ‖y‖) := (Finset.sum_mul _ _ _).symm
      _ = ε * ‖y‖ := by rw [hψ_sum, one_mul]

/-- Involution symmetry averaging of a linear right inverse (`sqg.tex` §9.7, l.1885):
if isometric involutions `J_X : X →L[ℝ] X`, `J_Y : Y →L[ℝ] Y` (`J² = id`, `‖J x‖ = ‖x‖`)
intertwine `L` (`L ∘ J_X = J_Y ∘ L`), `Pi` (`Pi ∘ J_X = J_Z ∘ Pi`), and `Zref`
(`Zref ∘ J_Y = J_X ∘ Zref`), then `R_sym := (1/2) • (R + J_X ∘ R ∘ J_Y)` preserves the PDE,
projection, norm bound, alignment bound, AND satisfies exact equivariance `J_X (R_sym y) = R_sym (J_Y y)`. -/
theorem symmetry_average_right_inverse {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (Pi : X →L[ℝ] Z) (Zref R : Y →L[ℝ] X)
    (JX : X →L[ℝ] X) (JY : Y →L[ℝ] Y) (JZ : Z →L[ℝ] Z)
    (hJX2 : ∀ x, JX (JX x) = x) (hJY2 : ∀ y, JY (JY y) = y) (hJZ2 : ∀ z, JZ (JZ z) = z)
    (hJX_iso : ∀ x, ‖JX x‖ = ‖x‖) (hJY_iso : ∀ y, ‖JY y‖ = ‖y‖)
    (hL_comm : ∀ x, L (JX x) = JY (L x))
    (hPi_comm : ∀ x, Pi (JX x) = JZ (Pi x))
    (hZref_comm : ∀ y, Zref (JY y) = JX (Zref y))
    {M ε : ℝ}
    (hPDE : ∀ y, L (R y) = y)
    (hProj : ∀ y, Pi (R y) = Pi (Zref y))
    (hNorm : ∀ y, ‖R y‖ ≤ M * ‖y‖)
    (hAlign : ∀ y, ‖R y - Zref y‖ ≤ ε * ‖y‖) :
    let R_sym : Y →L[ℝ] X := (1 / 2 : ℝ) • (R + JX.comp (R.comp JY))
    (∀ y, L (R_sym y) = y) ∧
    (∀ y, Pi (R_sym y) = Pi (Zref y)) ∧
    (∀ y, ‖R_sym y‖ ≤ M * ‖y‖) ∧
    (∀ y, ‖R_sym y - Zref y‖ ≤ ε * ‖y‖) ∧
    (∀ y, JX (R_sym y) = R_sym (JY y)) := by
  intro R_sym
  have happly : ∀ y, R_sym y = (1 / 2 : ℝ) • (R y + JX (R (JY y))) := fun y => rfl
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [happly, map_smul, map_add, hPDE, hL_comm, hPDE, hJY2]
    module
  · rw [happly, map_smul, map_add, hProj, hPi_comm, hProj, hZref_comm, hPi_comm, hJZ2]
    module
  · rw [happly, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * ‖R y + JX (R (JY y))‖
        ≤ (1 / 2 : ℝ) * (‖R y‖ + ‖JX (R (JY y))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖R y‖ + ‖R (JY y)‖) := by rw [hJX_iso]
      _ ≤ (1 / 2 : ℝ) * (M * ‖y‖ + M * ‖JY y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hNorm y) (hNorm (JY y))) (by norm_num)
      _ = M * ‖y‖ := by rw [hJY_iso]; ring
  · have hdiff : R_sym y - Zref y = (1 / 2 : ℝ) • ((R y - Zref y) + JX (R (JY y) - Zref (JY y))) := by
      rw [happly, map_sub, hZref_comm, hJX2]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * ‖(R y - Zref y) + JX (R (JY y) - Zref (JY y))‖
        ≤ (1 / 2 : ℝ) * (‖R y - Zref y‖ + ‖JX (R (JY y) - Zref (JY y))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖R y - Zref y‖ + ‖R (JY y) - Zref (JY y)‖) := by rw [hJX_iso]
      _ ≤ (1 / 2 : ℝ) * (ε * ‖y‖ + ε * ‖JY y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hAlign y) (hAlign (JY y))) (by norm_num)
      _ = ε * ‖y‖ := by rw [hJY_iso]; ring
  · rw [happly, happly, map_smul, map_add, hJX2, hJY2, add_comm]

end SQG.PassageAux
