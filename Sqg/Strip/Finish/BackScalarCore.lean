/-
Original Category C mathematical core of **Lemma 13.1 (`l:backscalar`, `sqg.tex` §§13.2, lines
2449–2495)** and **§13.3 (`passive`, lines 2498–2508)** — zero `sorry`, zero external results!

Contents:
1. Running-max weights `(e:scalarnorm)` (`sqg.tex` l.2462–2474):
   `Gstar`, `weightA`, `weightC0`, proving:
   - `0 < weightA t ≤ 1`, `weightA t ≥ L⁻²`, `A' / A = 2 χ` (`hasDerivWithinAt_weightA`)
   - `0 < weightC0 t ≤ Q⁻⁶¹⁰`, `MonotoneOn (weightC0 ...) (Icc 0 t0)` (`C₀' ≥ 0`)
   - `weightC0 t / weightA t ≤ Q⁻⁶¹⁰ * L²` (`weightC0_div_weightA_le`)
   - `weightA t / weightC0 t ≤ Q⁶¹⁰` (`weightA_div_weightC0_le`)
   - Weight conversion bounds `(L² Q⁶¹⁰)⁻ᵐ ≤ A^i C₀^j ≤ 1` for `i + j ≤ m`.
2. Algebraic first-power weight-ratio loss lemma (`sqg.tex` l.2478–2482):
   `weight_ratio_commutator_le` — commuting `D_{ij} = A^i C₀^j ∂_X^i ∂_Y^j` through `V · ∇`
   loses at most the FIRST power `1 + A/C₀ + C₀/A` regardless of differentiation order `m`.
3. Exact dilation & divergence cancellation (`sqg.tex` l.2476):
   `dilation_weight_cancel_deriv` — `d/dt (g(t)⁻² * (A(t)^i)^2) = (4i - 2) χ * g(t)⁻² * A(t)^{2i}`.
4. Integrated rate estimate `∫_0^{t₀} a_m(t) dt ≤ 1/4` (`sqg.tex` l.2491–2494):
   `integrated_rate_small` from `OldHyp`, `(e:tinyself)`, `SlowOut.Good`, and `Params`.
5. Backward linear Grönwall (`backward_linear_gronwall`) and backward Riccati bootstrap
   (`backward_riccati_bootstrap`, `(e:backineq)`, `sqg.tex` l.2489–2495), plus
   the concrete `backscalar_bootstrap_close` showing `N(t) ≤ exp (-α₀ L / 4)` and
   conversion back to `H^k` with `c₃ = α₀ / 8` independent of `k`.
6. Passive linear Grönwall & weight conversion (`passive_gronwall_close`, `(e:passive)`, l.2504–2508).
-/
import Sqg.Skeleton.Strip

open Real Set MeasureTheory Filter
open scoped Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Private large-exponent helpers (avoid `npowRec` `maxRecDepth` on `610`, `1500`, `10001`) -/

private lemma pow_pos_nat (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 < x ^ n := pow_pos hx n
private lemma pow_nonneg_nat (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x ^ n := pow_nonneg hx n
private lemma one_le_pow_nat (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : 1 ≤ x ^ n := one_le_pow₀ hx
private lemma pow_le_pow_nat (x : ℝ) (hx : 1 ≤ x) (a b : ℕ) (h : a ≤ b) : x ^ a ≤ x ^ b :=
  pow_le_pow_right₀ hx h
private lemma exp_nat_mul_log (x : ℝ) (hx : 0 < x) (n : ℕ) :
    exp ((n : ℝ) * log x) = x ^ n := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

private lemma H_le_Q_cube_of_one_le {L1 : ℝ} (hL1 : 1 ≤ L1) {j : ℕ} (hj : 1 ≤ j) :
    Params.H L1 j ≤ Params.Q L1 j ^ 3 := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Params.H_one]
    exact one_le_pow₀ (Params.one_le_Q L1 1)
  | succ j hj ih =>
    rw [Params.H_succ L1 j hj]
    have hQ : Params.Q L1 j ^ 3 ≤ Params.Q L1 (j + 1) ^ 2 := by
      unfold Params.Q
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      apply Real.exp_le_exp.mpr
      rw [Params.log_L_succ L1 j hL1]
      push_cast
      nlinarith [sq_nonneg (log (Params.L L1 j))]
    have hpos : 0 ≤ Params.Q L1 (j + 1) := (Params.Q_pos L1 (j + 1)).le
    calc Params.Q L1 (j + 1) * Params.H L1 j
        ≤ Params.Q L1 (j + 1) * Params.Q L1 j ^ 3 := mul_le_mul_of_nonneg_left ih hpos
      _ ≤ Params.Q L1 (j + 1) * Params.Q L1 (j + 1) ^ 2 := mul_le_mul_of_nonneg_left hQ hpos
      _ = Params.Q L1 (j + 1) ^ 3 := by ring

/-! ### Part 1: Running-max weights `(e:scalarnorm)` (`sqg.tex` lines 2462–2474) -/

/-- `G_* = max_{[0, t₀]} g` (`sqg.tex` line 2463). -/
def Gstar (F : ℝ → Mat2) (t0 : ℝ) : ℝ :=
  sSup (Frame.g F '' Icc 0 t0)

/-- `A(t) = g(t)² / G_*²` (`sqg.tex` line 2463). -/
def weightA (F : ℝ → Mat2) (t0 t : ℝ) : ℝ :=
  Frame.g F t ^ 2 / Gstar F t0 ^ 2

/-- `C₀(t) = Q⁻⁶¹⁰ max_{0 ≤ t' ≤ t} A(t')` (`sqg.tex` line 2464). -/
def weightC0 (lv : Level) (F : ℝ → Mat2) (t0 t : ℝ) : ℝ :=
  (lv.Q ^ (610 : ℝ))⁻¹ * sSup (weightA F t0 '' Icc 0 t)

lemma continuousOn_frame_g {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) :
    ContinuousOn (Frame.g F) (Icc 0 lv.T) := by
  unfold Frame.g
  have hc0 : ContinuousOn (fun t => F t 0 0) (Icc 0 lv.T) := fun t ht =>
    (hold.flow.entry ht 0 0).continuousWithinAt
  have hc1 : ContinuousOn (fun t => F t 1 0) (Icc 0 lv.T) := fun t ht =>
    (hold.flow.entry ht 1 0).continuousWithinAt
  exact ContinuousOn.sqrt ((hc0.pow 2).add (hc1.pow 2))

lemma Gstar_attained {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) :
    ∃ t_max ∈ Icc 0 t0, Frame.g F t_max = Gstar F t0 ∧
      ∀ t ∈ Icc 0 t0, Frame.g F t ≤ Gstar F t0 := by
  have hne : (Icc 0 t0).Nonempty := ⟨0, le_rfl, ht0.1⟩
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0.2
  obtain ⟨t_max, ht_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne ((continuousOn_frame_g hold).mono hsub)
  have hbdd : BddAbove (Frame.g F '' Icc 0 t0) :=
    ⟨Frame.g F t_max, by rintro _ ⟨t, ht, rfl⟩; exact ht_max ht⟩
  have heq : Gstar F t0 = Frame.g F t_max := by
    apply le_antisymm
    · exact csSup_le (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact ht_max ht)
    · exact le_csSup hbdd ⟨t_max, ht_mem, rfl⟩
  exact ⟨t_max, ht_mem, heq.symm, fun t ht => heq ▸ ht_max ht⟩

lemma Gstar_pos {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) :
    0 < Gstar F t0 := by
  obtain ⟨t_max, ht_mem, heq, _⟩ := Gstar_attained hold ht0
  rw [← heq]
  exact hold.flow.g_pos hold.trace ⟨ht_mem.1, ht_mem.2.trans ht0.2⟩

lemma weightA_bounds {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T)
    {t : ℝ} (ht : t ∈ Icc 0 t0) :
    0 < weightA F t0 t ∧ weightA F t0 t ≤ 1 := by
  have hGpos := Gstar_pos hold ht0
  have hgpos := hold.flow.g_pos hold.trace ⟨ht.1, ht.2.trans ht0.2⟩
  obtain ⟨_, _, _, hle⟩ := Gstar_attained hold ht0
  refine ⟨div_pos (sq_pos_of_pos hgpos) (sq_pos_of_pos hGpos), ?_⟩
  rw [weightA, div_le_one (sq_pos_of_pos hGpos)]
  exact pow_le_pow_left₀ hgpos.le (hle t ht) 2

lemma weightA_ratio_le {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T)
    {t' t : ℝ} (ht' : 0 ≤ t') (hle : t' ≤ t) (ht : t ≤ t0) :
    weightA F t0 t' / weightA F t0 t ≤ lv.L ^ 2 := by
  have hGpos := Gstar_pos hold ht0
  have hg_t := hold.flow.g_pos hold.trace ⟨ht'.trans hle, ht.trans ht0.2⟩
  have hg_t' := hold.flow.g_pos hold.trace ⟨ht', (hle.trans ht).trans ht0.2⟩
  have hrat := hold.ratio t' t ht' hle (ht.trans ht0.2)
  have heq : weightA F t0 t' / weightA F t0 t = (Frame.g F t' / Frame.g F t) ^ 2 := by
    unfold weightA
    field_simp [hGpos.ne', hg_t.ne']
  rw [heq]
  exact pow_le_pow_left₀ (div_nonneg hg_t'.le hg_t.le) hrat 2

lemma weightA_continuousOn {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) :
    ContinuousOn (weightA F t0) (Icc 0 t0) := by
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0.2
  exact (((continuousOn_frame_g hold).mono hsub).pow 2).div_const _

/-- Exact ODE `A'(t) = 2 χ(t) A(t)` on `[0, t₀]` (`sqg.tex` line 2472). -/
lemma hasDerivWithinAt_weightA {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T)
    {t : ℝ} (ht : t ∈ Icc 0 t0) :
    HasDerivWithinAt (weightA F t0) (2 * Frame.chi M F t * weightA F t0 t) (Icc 0 t0) t := by
  have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans ht0.2⟩
  have hpos_sq : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := hold.flow.pos hold.trace htT
  have h00 := hold.flow.entry htT 0 0
  have h10 := hold.flow.entry htT 1 0
  have hsq_deriv : HasDerivWithinAt (fun s => F s 0 0 ^ 2 + F s 1 0 ^ 2)
      (2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
       2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0)) (Icc 0 lv.T) t := by
    have h1 : HasDerivWithinAt (fun s => F s 0 0 ^ 2)
        (2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0)) (Icc 0 lv.T) t := by
      have := h00.pow 2; convert this using 1; ring
    have h2 : HasDerivWithinAt (fun s => F s 1 0 ^ 2)
        (2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0)) (Icc 0 lv.T) t := by
      have := h10.pow 2; convert this using 1; ring
    exact h1.add h2
  have hchi_eq : 2 * F t 0 0 * (M t 0 0 * F t 0 0 + M t 0 1 * F t 1 0) +
      2 * F t 1 0 * (M t 1 0 * F t 0 0 + M t 1 1 * F t 1 0) =
      2 * Frame.chi M F t * Frame.g F t ^ 2 := by
    rw [Frame.chi_eq M hpos_sq, Frame.g_sq]
    unfold Stretch.chiR
    field_simp [hpos_sq.ne']
  have hA_eq : weightA F t0 = fun s => (F s 0 0 ^ 2 + F s 1 0 ^ 2) / Gstar F t0 ^ 2 :=
    funext fun s => by simp only [weightA, Frame.g_sq]
  have hA_deriv : HasDerivWithinAt (weightA F t0)
      ((2 * Frame.chi M F t * Frame.g F t ^ 2) / Gstar F t0 ^ 2) (Icc 0 lv.T) t := by
    rw [hA_eq, ← hchi_eq]
    exact hsq_deriv.div_const (Gstar F t0 ^ 2)
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0.2
  have hfinal := hA_deriv.mono hsub
  convert hfinal using 1
  unfold weightA; ring

/-- Running-max properties of `C₀(t)` (`sqg.tex` lines 2470–2473):
1. `0 < C₀(t) ≤ Q⁻⁶¹⁰ ≤ 1`
2. `MonotoneOn C₀ (Icc 0 t0)` (`C₀' ≥ 0`)
3. `C₀(t) / A(t) ≤ Q⁻⁶¹⁰ * L²`
4. `A(t) / C₀(t) ≤ Q⁶¹⁰`. -/
lemma weightC0_props {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hQ1 : 1 ≤ lv.Q) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) :
    let C0 := weightC0 lv F t0
    let A := weightA F t0
    (∀ t ∈ Icc 0 t0, 0 < C0 t ∧ C0 t ≤ (lv.Q ^ (610 : ℝ))⁻¹ ∧ C0 t ≤ 1) ∧
    MonotoneOn C0 (Icc 0 t0) ∧
    (∀ t ∈ Icc 0 t0, C0 t / A t ≤ (lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) ∧
    (∀ t ∈ Icc 0 t0, A t / C0 t ≤ lv.Q ^ (610 : ℝ)) := by
  intro C0 A
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ610_ge1 : (1 : ℝ) ≤ lv.Q ^ (610 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hA_cont : ContinuousOn A (Icc 0 t0) := weightA_continuousOn hold ht0
  have hsup_bdd : ∀ t ∈ Icc 0 t0, BddAbove (A '' Icc 0 t) ∧ (A '' Icc 0 t).Nonempty ∧
      A t ≤ sSup (A '' Icc 0 t) ∧ sSup (A '' Icc 0 t) ≤ 1 := by
    intro t ht
    have hne : (Icc 0 t).Nonempty := ⟨t, ht.1, le_rfl⟩
    have hbdd : BddAbove (A '' Icc 0 t) :=
      ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (weightA_bounds hold ht0 ⟨hs.1, hs.2.trans ht.2⟩).2⟩
    refine ⟨hbdd, hne.image _, le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
      csSup_le (hne.image _) (by rintro _ ⟨s, hs, rfl⟩; exact (weightA_bounds hold ht0 ⟨hs.1, hs.2.trans ht.2⟩).2)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, _, hAt_le, hsup_le1⟩ := hsup_bdd t ht
    have hAt_pos := (weightA_bounds hold ht0 ht).1
    have hsup_pos : 0 < sSup (A '' Icc 0 t) := lt_of_lt_of_le hAt_pos hAt_le
    refine ⟨mul_pos (inv_pos.mpr hQ610_pos) hsup_pos, ?_, ?_⟩
    · calc (lv.Q ^ (610 : ℝ))⁻¹ * sSup (A '' Icc 0 t) ≤ (lv.Q ^ (610 : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hsup_le1 (inv_nonneg.mpr hQ610_pos.le)
        _ = (lv.Q ^ (610 : ℝ))⁻¹ := mul_one _
    · calc (lv.Q ^ (610 : ℝ))⁻¹ * sSup (A '' Icc 0 t) ≤ (lv.Q ^ (610 : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hsup_le1 (inv_nonneg.mpr hQ610_pos.le)
        _ = (lv.Q ^ (610 : ℝ))⁻¹ := mul_one _
        _ ≤ 1 := inv_le_one_of_one_le₀ hQ610_ge1
  · intro t₁ ht₁ t₂ ht₂ hle
    dsimp only [C0, weightC0]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hQ610_pos.le)
    obtain ⟨_, hne₁, _, _⟩ := hsup_bdd t₁ ht₁
    obtain ⟨hbdd₂, _, _, _⟩ := hsup_bdd t₂ ht₂
    exact csSup_le_csSup hbdd₂ hne₁ (Set.image_mono (Icc_subset_Icc_right hle))
  · intro t ht
    have hAt_pos := (weightA_bounds hold ht0 ht).1
    obtain ⟨_, hne, _, _⟩ := hsup_bdd t ht
    have hsup_le : sSup (A '' Icc 0 t) ≤ lv.L ^ 2 * A t := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      have hrat := weightA_ratio_le hold ht0 hs.1 hs.2 ht.2
      exact (div_le_iff₀ hAt_pos).mp hrat
    dsimp only [C0, weightC0]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hAt_pos).mpr hsup_le) (inv_nonneg.mpr hQ610_pos.le)
  · intro t ht
    have hAt_pos := (weightA_bounds hold ht0 ht).1
    obtain ⟨_, _, hAt_le, _⟩ := hsup_bdd t ht
    have hsup_pos : 0 < sSup (A '' Icc 0 t) := lt_of_lt_of_le hAt_pos hAt_le
    dsimp only [C0, weightC0]
    rw [div_le_iff₀ (mul_pos (inv_pos.mpr hQ610_pos) hsup_pos),
      ← mul_assoc, mul_inv_cancel₀ hQ610_pos.ne', one_mul]
    exact hAt_le

/-- Weight conversion bounds (`sqg.tex` lines 2469, 2486): for `i + j ≤ m`,
`((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m ≤ A(t)^i * C₀(t)^j ≤ 1`. -/
lemma weight_conversion_bounds {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) (hQ1 : 1 ≤ lv.Q) (hL1 : 1 ≤ lv.L) (hl0 : 0 ≤ lv.l)
    {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T) {t : ℝ} (ht : t ∈ Icc 0 t0)
    {m i j : ℕ} (hij : i + j ≤ m) :
    ((lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹) ^ m ≤
      weightA F t0 t ^ i * weightC0 lv F t0 t ^ j ∧
    weightA F t0 t ^ i * weightC0 lv F t0 t ^ j ≤ 1 := by
  have hQpos : 0 < lv.Q := lt_of_lt_of_le one_pos hQ1
  have hLpos : 0 < lv.L := lt_of_lt_of_le one_pos hL1
  have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ610_ge1 : (1 : ℝ) ≤ lv.Q ^ (610 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
  have hAt := weightA_bounds hold ht0 ht
  have hC0 := (weightC0_props hold hQ1 ht0).1 t ht
  -- Upper bound `≤ 1`
  have hupper : weightA F t0 t ^ i * weightC0 lv F t0 t ^ j ≤ 1 := by
    calc weightA F t0 t ^ i * weightC0 lv F t0 t ^ j
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hAt.1.le hAt.2) (pow_le_one₀ hC0.1.le hC0.2.2)
            (pow_nonneg hC0.1.le j) zero_le_one
      _ = 1 := one_mul 1
  -- Lower bound on `g(t)`: `g(0) = 1` and `g(0) / g(t) ≤ lv.L` → `lv.L⁻¹ ≤ g(t)`
  have hg0 : Frame.g F 0 = 1 := by simp [Frame.g, hold.flow.init]
  have hgt_pos : 0 < Frame.g F t := hold.flow.g_pos hold.trace ⟨ht.1, ht.2.trans ht0.2⟩
  have hgt_ge : lv.L⁻¹ ≤ Frame.g F t := by
    have hrat := hold.ratio 0 t le_rfl ht.1 (ht.2.trans ht0.2)
    rw [hg0, one_div] at hrat
    exact (inv_le_comm₀ hgt_pos hLpos).mp hrat
  -- Upper bound on `G_* = g(t_max) ≤ lv.L * lv.R F ≤ lv.L * exp (|K.C| * lv.l)`
  obtain ⟨t_max, ht_max_mem, ht_max_eq, _⟩ := Gstar_attained hold ht0
  have hR_pos : 0 < lv.R F := hold.flow.g_pos hold.trace ⟨ht0.1.trans ht0.2, le_rfl⟩
  have hGstar_le : Gstar F t0 ≤ lv.L * exp (|K.C| * lv.l) := by
    have hrat := hold.ratio t_max lv.T ht_max_mem.1 (ht_max_mem.2.trans ht0.2) le_rfl
    have h1 : Gstar F t0 ≤ lv.L * lv.R F := by
      rw [← ht_max_eq]
      exact (div_le_iff₀ hR_pos).mp hrat
    have h2 : lv.R F ≤ exp (|K.C| * lv.l) :=
      hold.R_upper.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K.C) hl0))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hLpos.le)
  have hGpos := Gstar_pos hold ht0
  -- Hence `weightA F t0 t ≥ (lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹`
  have hA_ge : (lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹ ≤ weightA F t0 t := by
    have hden_le : Gstar F t0 ^ 2 ≤ lv.L ^ 2 * exp (2 * |K.C| * lv.l) := by
      calc Gstar F t0 ^ 2 ≤ (lv.L * exp (|K.C| * lv.l)) ^ 2 :=
            pow_le_pow_left₀ hGpos.le hGstar_le 2
        _ = lv.L ^ 2 * (exp (|K.C| * lv.l) * exp (|K.C| * lv.l)) := by ring
        _ = lv.L ^ 2 * exp (2 * |K.C| * lv.l) := by rw [← Real.exp_add]; congr 2; ring
    have hnum_ge : (lv.L ^ 2)⁻¹ ≤ Frame.g F t ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hLpos.le) hgt_ge 2
    unfold weightA
    rw [div_eq_mul_inv]
    calc (lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹
        = (lv.L ^ 2)⁻¹ * (lv.L ^ 2 * exp (2 * |K.C| * lv.l))⁻¹ := by
          rw [← mul_inv]; congr 1; ring
      _ ≤ Frame.g F t ^ 2 * (Gstar F t0 ^ 2)⁻¹ :=
          mul_le_mul hnum_ge ((inv_le_inv₀ (by positivity) (sq_pos_of_pos hGpos)).mpr hden_le)
            (by positivity) (sq_nonneg _)
  -- And `weightC0 ≥ (lv.Q ^ (610 : ℝ))⁻¹ * weightA`
  let Wmin : ℝ := (lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹
  have hWmin_pos : 0 < Wmin := by dsimp [Wmin]; positivity
  have hWmin_le1 : Wmin ≤ 1 := by
    dsimp [Wmin]
    refine inv_le_one_of_one_le₀ ?_
    have hL4 : (1 : ℝ) ≤ lv.L ^ 4 := one_le_pow₀ hL1
    have hexp1 : (1 : ℝ) ≤ exp (2 * |K.C| * lv.l) := one_le_exp (by positivity)
    have h1 : (1 : ℝ) ≤ lv.Q ^ (610 : ℝ) * lv.L ^ 4 := one_le_mul_of_one_le_of_one_le hQ610_ge1 hL4
    exact one_le_mul_of_one_le_of_one_le h1 hexp1
  have hA_ge_Wmin : Wmin ≤ weightA F t0 t := by
    have h1 : Wmin ≤ (lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹ := by
      dsimp [Wmin]
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      calc lv.L ^ 4 * exp (2 * |K.C| * lv.l)
          = 1 * (lv.L ^ 4 * exp (2 * |K.C| * lv.l)) := (one_mul _).symm
        _ ≤ lv.Q ^ (610 : ℝ) * (lv.L ^ 4 * exp (2 * |K.C| * lv.l)) :=
            mul_le_mul_of_nonneg_right hQ610_ge1 (by positivity)
        _ = lv.Q ^ (610 : ℝ) * lv.L ^ 4 * exp (2 * |K.C| * lv.l) := by ring
    exact h1.trans hA_ge
  have hC0_ge_Wmin : Wmin ≤ weightC0 lv F t0 t := by
    have hAC := (weightC0_props hold hQ1 ht0).2.2.2 t ht
    have hC0_ge : (lv.Q ^ (610 : ℝ))⁻¹ * weightA F t0 t ≤ weightC0 lv F t0 t := by
      have h1 := (div_le_iff₀ hC0.1).mp hAC
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hQ610_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hQ610_pos.ne', one_mul] at h2
    calc Wmin = (lv.Q ^ (610 : ℝ))⁻¹ * (lv.L ^ 4 * exp (2 * |K.C| * lv.l))⁻¹ := by
          dsimp [Wmin]; rw [← mul_inv]; congr 1; ring
      _ ≤ (lv.Q ^ (610 : ℝ))⁻¹ * weightA F t0 t := mul_le_mul_of_nonneg_left hA_ge (inv_nonneg.mpr hQ610_pos.le)
      _ ≤ weightC0 lv F t0 t := hC0_ge
  have hlower : Wmin ^ m ≤ weightA F t0 t ^ i * weightC0 lv F t0 t ^ j := by
    calc Wmin ^ m ≤ Wmin ^ (i + j) := pow_le_pow_of_le_one hWmin_pos.le hWmin_le1 hij
      _ = Wmin ^ i * Wmin ^ j := pow_add Wmin i j
      _ ≤ weightA F t0 t ^ i * weightC0 lv F t0 t ^ j :=
          mul_le_mul (pow_le_pow_left₀ hWmin_pos.le hA_ge_Wmin i)
            (pow_le_pow_left₀ hWmin_pos.le hC0_ge_Wmin j) (pow_nonneg hWmin_pos.le j) (pow_nonneg hAt.1.le i)
  exact ⟨hlower, hupper⟩

/-! ### Part 2: First-power weight-ratio loss & dilation cancellation (`sqg.tex` lines 2476–2482) -/

/-- **Novel commutator weight-ratio lemma (`sqg.tex` lines 2478–2482):**
When differentiating `V · ∇u` with `D_{ij} = A^i C₀^j ∂_X^i ∂_Y^j` and at least one derivative
(`1 ≤ p + q`) hits the coefficient `V`, the ratio of weights left on the `u`-derivative
`∂_X^{i - p + 1} ∂_Y^{j - q} u` or `∂_X^{i - p} ∂_Y^{j - q + 1} u` is bounded by the
**FIRST power** `1 + A / C₀ + C₀ / A`, independently of the total order `i + j`! -/
lemma weight_ratio_commutator_le {A C₀ : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hC0 : 0 < C₀) (hC1 : C₀ ≤ 1) {i j p q : ℕ}
    (hp : p ≤ i) (hq : q ≤ j) (hpq : 1 ≤ p + q) :
    A ^ i * C₀ ^ j / (A ^ (i - p + 1) * C₀ ^ (j - q)) ≤ 1 + A / C₀ + C₀ / A ∧
    A ^ i * C₀ ^ j / (A ^ (i - p) * C₀ ^ (j - q + 1)) ≤ 1 + A / C₀ + C₀ / A := by
  have h1 : A ^ i * C₀ ^ j / (A ^ (i - p + 1) * C₀ ^ (j - q)) = A ^ p * C₀ ^ q / A := by
    have haux : A ^ ((i - p) + p) * C₀ ^ ((j - q) + q) / (A ^ (i - p + 1) * C₀ ^ (j - q)) =
        A ^ p * C₀ ^ q / A := by
      rw [pow_add, pow_add, pow_succ]
      field_simp [hA0.ne', hC0.ne']
    rwa [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq] at haux
  have h2 : A ^ i * C₀ ^ j / (A ^ (i - p) * C₀ ^ (j - q + 1)) = A ^ p * C₀ ^ q / C₀ := by
    have haux : A ^ ((i - p) + p) * C₀ ^ ((j - q) + q) / (A ^ (i - p) * C₀ ^ (j - q + 1)) =
        A ^ p * C₀ ^ q / C₀ := by
      rw [pow_add, pow_add, pow_succ]
      field_simp [hA0.ne', hC0.ne']
    rwa [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq] at haux
  rw [h1, h2]
  have hAC_nn : 0 ≤ A / C₀ := div_nonneg hA0.le hC0.le
  have hCA_nn : 0 ≤ C₀ / A := div_nonneg hC0.le hA0.le
  have hAp_le1 : ∀ n : ℕ, A ^ n ≤ 1 := fun n => pow_le_one₀ hA0.le hA1
  have hCq_le1 : ∀ n : ℕ, C₀ ^ n ≤ 1 := fun n => pow_le_one₀ hC0.le hC1
  by_cases hp1 : 1 ≤ p
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hA_cancel : A ^ (p' + 1) * C₀ ^ q / A = A ^ p' * C₀ ^ q := by
      rw [pow_succ]; field_simp [hA0.ne']
    have hC_ratio : A ^ (p' + 1) * C₀ ^ q / C₀ = (A / C₀) * (A ^ p' * C₀ ^ q) := by
      rw [pow_succ]; field_simp [hC0.ne']
    have hprod_le1 : A ^ p' * C₀ ^ q ≤ 1 := by
      calc A ^ p' * C₀ ^ q ≤ 1 * 1 :=
            mul_le_mul (hAp_le1 p') (hCq_le1 q) (pow_nonneg hC0.le q) zero_le_one
        _ = 1 := one_mul 1
    constructor
    · rw [hA_cancel]; linarith
    · rw [hC_ratio]
      have : (A / C₀) * (A ^ p' * C₀ ^ q) ≤ A / C₀ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_le1 hAC_nn
      linarith
  · have hq1 : 1 ≤ q := by omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hC_cancel : A ^ p * C₀ ^ (q' + 1) / C₀ = A ^ p * C₀ ^ q' := by
      rw [pow_succ]; field_simp [hC0.ne']
    have hA_ratio : A ^ p * C₀ ^ (q' + 1) / A = (C₀ / A) * (A ^ p * C₀ ^ q') := by
      rw [pow_succ]; field_simp [hA0.ne']
    have hprod_le1 : A ^ p * C₀ ^ q' ≤ 1 := by
      calc A ^ p * C₀ ^ q' ≤ 1 * 1 :=
            mul_le_mul (hAp_le1 p) (hCq_le1 q') (pow_nonneg hC0.le q') zero_le_one
        _ = 1 := one_mul 1
    constructor
    · rw [hA_ratio]
      have : (C₀ / A) * (A ^ p * C₀ ^ q') ≤ C₀ / A := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_le1 hCA_nn
      linarith
    · rw [hC_cancel]; linarith

/-- Exact dilation/divergence cancellation (`sqg.tex` line 2476):
`d/dt (g(t)⁻² * A(t)^{2i}) = (4i - 2) χ(t) * g(t)⁻² * A(t)^{2i}`. -/
lemma dilation_weight_cancel_deriv {K : OldConsts} {τ : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ lv M F b0) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 lv.T)
    (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 t0) :
    HasDerivWithinAt (fun s => (Frame.g F s ^ 2)⁻¹ * (weightA F t0 s ^ i) ^ 2)
      (((4 * (i : ℝ) - 2) * Frame.chi M F t) * ((Frame.g F t ^ 2)⁻¹ * (weightA F t0 t ^ i) ^ 2))
      (Icc 0 t0) t := by
  have hA := hasDerivWithinAt_weightA hold ht0 ht
  have hGpos := Gstar_pos hold ht0
  have hAt_pos := (weightA_bounds hold ht0 ht).1
  have hgt_pos := hold.flow.g_pos hold.trace ⟨ht.1, ht.2.trans ht0.2⟩
  -- Rewrite `(g(s)²)⁻¹ = G_*⁻² * (A(s))⁻¹`!
  have heq : (fun s => (Frame.g F s ^ 2)⁻¹ * (weightA F t0 s ^ i) ^ 2) =
      fun s => (Gstar F t0 ^ 2)⁻¹ * ((weightA F t0 s)⁻¹ * (weightA F t0 s) ^ (2 * i)) := by
    funext s
    unfold weightA
    rw [← pow_mul, mul_comm i 2, inv_div]
    field_simp [hGpos.ne']
  rw [heq]
  have hinv : HasDerivWithinAt (fun s => (weightA F t0 s)⁻¹)
      (-(2 * Frame.chi M F t * weightA F t0 t) / weightA F t0 t ^ 2) (Icc 0 t0) t :=
    hA.inv hAt_pos.ne'
  have hpow : HasDerivWithinAt (fun s => weightA F t0 s ^ (2 * i))
      (((2 * i : ℕ) : ℝ) * weightA F t0 t ^ (2 * i - 1) * (2 * Frame.chi M F t * weightA F t0 t)) (Icc 0 t0) t :=
    hA.pow (2 * i)
  have hprod := (hinv.mul hpow).const_mul (Gstar F t0 ^ 2)⁻¹
  convert hprod using 1
  have hpow_eq : (weightA F t0 t ^ i) ^ 2 = weightA F t0 t ^ (2 * i) := by
    rw [← pow_mul, mul_comm]
  rw [hpow_eq]
  have hgt_eq : (Frame.g F t ^ 2)⁻¹ = (Gstar F t0 ^ 2)⁻¹ * (weightA F t0 t)⁻¹ := by
    unfold weightA; rw [inv_div]; field_simp [hGpos.ne']
  rw [hgt_eq]
  cases i with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_sub, mul_one]
    field_simp [hAt_pos.ne']
    ring
  | succ k =>
    have hpow_succ : weightA F t0 t ^ (2 * (k + 1)) =
        weightA F t0 t ^ (2 * (k + 1) - 1) * weightA F t0 t := by
      conv_lhs => rw [show 2 * (k + 1) = (2 * (k + 1) - 1) + 1 by omega, pow_succ]
    rw [hpow_succ]
    push_cast
    field_simp [hAt_pos.ne']
    ring

/-! ### Part 3: Backward linear Grönwall and backward Riccati bootstrap (`(e:backineq)`) -/

/-- **Backward linear Grönwall inequality** on `[t₁, t₂]`:
if `N` is continuous on `[t₁, t₂]`, `a ≥ 0` is continuous on `[t₁, t₂]`, `0 ≤ C`, and
`∀ t ∈ Icc t₁ t₂, N t ≤ C + ∫ u in t..t₂, a u * N u`,
then `∀ t ∈ Icc t₁ t₂, N t ≤ C * exp (∫ u in t..t₂, a u)`. -/
lemma backward_linear_gronwall {t₁ t₂ C : ℝ} (ht : t₁ ≤ t₂) {N a : ℝ → ℝ}
    (hN_cont : ContinuousOn N (Icc t₁ t₂)) (ha_cont : ContinuousOn a (Icc t₁ t₂))
    (ha_nn : ∀ u ∈ Icc t₁ t₂, 0 ≤ a u)
    (hineq : ∀ t ∈ Icc t₁ t₂, N t ≤ C + ∫ u in t..t₂, a u * N u) :
    ∀ t ∈ Icc t₁ t₂, N t ≤ C * exp (∫ u in t..t₂, a u) := by
  let I : ℝ → ℝ := fun t => C + ∫ u in t..t₂, a u * N u
  let A : ℝ → ℝ := fun t => ∫ u in t..t₂, a u
  let M : ℝ → ℝ := fun t => exp (-A t) * I t
  have haN_cont : ContinuousOn (fun u => a u * N u) (Icc t₁ t₂) := ha_cont.mul hN_cont
  have hI_cont : ContinuousOn I (Icc t₁ t₂) := by
    have hprim : ContinuousOn (fun s => ∫ u in t₂..s, a u * N u) (Icc t₁ t₂) := by
      have hint : IntegrableOn (fun u => a u * N u) (uIcc t₂ t₁) volume := by
        rw [Set.uIcc_of_ge ht]; exact haN_cont.integrableOn_Icc
      have h1 := intervalIntegral.continuousOn_primitive_interval (a := t₂) (b := t₁) hint
      rwa [Set.uIcc_of_ge ht] at h1
    have hneg : I = fun s => C - ∫ u in t₂..s, a u * N u := funext fun s => by
      dsimp only [I]; rw [intervalIntegral.integral_symm t₂ s]; ring
    rw [hneg]; exact continuousOn_const.sub hprim
  have hA_cont : ContinuousOn A (Icc t₁ t₂) := by
    have hprim : ContinuousOn (fun s => ∫ u in t₂..s, a u) (Icc t₁ t₂) := by
      have hint : IntegrableOn a (uIcc t₂ t₁) volume := by
        rw [Set.uIcc_of_ge ht]; exact ha_cont.integrableOn_Icc
      have h1 := intervalIntegral.continuousOn_primitive_interval (a := t₂) (b := t₁) hint
      rwa [Set.uIcc_of_ge ht] at h1
    have hneg : A = fun s => -(∫ u in t₂..s, a u) := funext fun s => by
      dsimp only [A]; rw [intervalIntegral.integral_symm t₂ s]
    rw [hneg]; exact hprim.neg
  have hM_cont : ContinuousOn M (Icc t₁ t₂) :=
    (Real.continuous_exp.comp_continuousOn hA_cont.neg).mul hI_cont
  have hI_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt I (-(a t * N t)) t := by
    intro t ht_mem
    have htI : t ∈ Icc t₁ t₂ := ⟨ht_mem.1.le, ht_mem.2.le⟩
    have hnhds : Icc t₁ t₂ ∈ 𝓝 t := Icc_mem_nhds ht_mem.1 ht_mem.2
    have hneg : ∀ s, I s = C - ∫ u in t₂..s, a u * N u := fun s => by
      dsimp only [I]; rw [intervalIntegral.integral_symm t₂ s]; ring
    have hint_t : IntervalIntegrable (fun u => a u * N u) volume t₂ t :=
      (haN_cont.mono (by rw [Set.uIcc_of_ge htI.2]; exact Icc_subset_Icc htI.1 le_rfl)).intervalIntegrable
    have hcont_at : ContinuousAt (fun x => a x * N x) t := (haN_cont t htI).continuousAt hnhds
    have hmeas : StronglyMeasurableAtFilter (fun x => a x * N x) (𝓝 t) volume :=
      (haN_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_eq_nhds.mpr hnhds).ge
    have h1 := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at
    have h2 := (hasDerivAt_const t C).sub h1
    rw [zero_sub] at h2
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hneg)
  have hA_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt A (-a t) t := by
    intro t ht_mem
    have htI : t ∈ Icc t₁ t₂ := ⟨ht_mem.1.le, ht_mem.2.le⟩
    have hnhds : Icc t₁ t₂ ∈ 𝓝 t := Icc_mem_nhds ht_mem.1 ht_mem.2
    have hneg : ∀ s, A s = -(∫ u in t₂..s, a u) := fun s => by
      dsimp only [A]; rw [intervalIntegral.integral_symm t₂ s]
    have hint_t : IntervalIntegrable a volume t₂ t :=
      (ha_cont.mono (by rw [Set.uIcc_of_ge htI.2]; exact Icc_subset_Icc htI.1 le_rfl)).intervalIntegrable
    have hcont_at : ContinuousAt a t := (ha_cont t htI).continuousAt hnhds
    have hmeas : StronglyMeasurableAtFilter a (𝓝 t) volume :=
      (ha_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_eq_nhds.mpr hnhds).ge
    have h1 := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_at
    exact h1.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall hneg)
  -- `M'(t) = exp (-A t) * a t * (I t - N t) ≥ 0`, so `M` is monotone non-decreasing on `[t₁, t₂]`!
  have hM_deriv : ∀ t ∈ Ioo t₁ t₂, HasDerivAt M (exp (-A t) * a t * (I t - N t)) t := by
    intro t ht_mem
    have hexp : HasDerivAt (fun s => exp (-A s)) (exp (-A t) * a t) t := by
      have h := ((hA_deriv t ht_mem).neg).exp
      have hneg_a : - -a t = a t := neg_neg _
      rw [hneg_a] at h
      exact h
    have hprod := hexp.mul (hI_deriv t ht_mem)
    convert hprod using 1; ring
  have hM_mono : MonotoneOn M (Icc t₁ t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hM_cont
      (fun t ht_mem => (hM_deriv t (by rwa [interior_Icc] at ht_mem)).differentiableAt.differentiableWithinAt)
      (fun t ht_mem => ?_)
    have htO : t ∈ Ioo t₁ t₂ := by rwa [interior_Icc] at ht_mem
    have htI : t ∈ Icc t₁ t₂ := ⟨htO.1.le, htO.2.le⟩
    rw [(hM_deriv t htO).deriv]
    have hdiff : 0 ≤ I t - N t := sub_nonneg.mpr (hineq t htI)
    exact mul_nonneg (mul_nonneg (exp_pos _).le (ha_nn t htI)) hdiff
  intro t ht_mem
  have hMt : M t ≤ M t₂ := hM_mono ht_mem ⟨ht, le_rfl⟩ ht_mem.2
  have hMt2 : M t₂ = C := by simp [M, A, I]
  rw [hMt2] at hMt
  have hIt : I t ≤ C * exp (A t) := by
    have hmul := mul_le_mul_of_nonneg_left hMt (exp_pos (A t)).le
    dsimp only [M] at hmul
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
    exact hmul
  exact (hineq t ht_mem).trans hIt

/-- **Backward Riccati / bootstrap lemma (`(e:backineq)`, `sqg.tex` lines 2489–2495):**
If `N` is continuous nonneg on `[0, t₀]` with `N(t₀) ≤ δ_T` and satisfies the integral Riccati
inequality `N(t) ≤ N(t₀) + ∫_t^{t₀} (a(u) N(u) + β N(u)² + ε) du` (in fact even just
for all `t ∈ [t₁, t₀]` whenever `N ≤ R` on `[t₁, t₀]`), and
`exp (∫_0^{t₀} a) * (δ_T + t₀ * (β R² + ε)) < R`,
then **`∀ t ∈ [0, t₀], N(t) ≤ R`**! -/
theorem backward_riccati_bootstrap {t0 δT β ε R : ℝ} (ht0 : 0 ≤ t0) (hβ : 0 ≤ β)
    (hε : 0 ≤ ε) (hR : 0 < R) {N a : ℝ → ℝ}
    (hN_cont : ContinuousOn N (Icc 0 t0)) (hN_nn : ∀ t ∈ Icc 0 t0, 0 ≤ N t)
    (ha_cont : ContinuousOn a (Icc 0 t0)) (ha_nn : ∀ t ∈ Icc 0 t0, 0 ≤ a t)
    (hN_term : N t0 ≤ δT)
    (hric : ∀ t ∈ Icc 0 t0, N t ≤ N t0 + ∫ u in t..t0, (a u * N u + β * N u ^ 2 + ε))
    (hboot : (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in (0 : ℝ)..t0, a u) < R) :
    ∀ t ∈ Icc 0 t0, N t ≤ R := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hN_bad⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 t0 | R ≤ N t}
  have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, hN_bad.le⟩
  have hS_bdd : BddAbove S := ⟨t0, fun t ht => ht.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ Icc 0 t0 :=
    ⟨le_csSup_of_le hS_bdd ⟨ht_bad, hN_bad.le⟩ ht_bad.1, csSup_le hS_ne fun t ht => ht.1.2⟩
  -- `S` is closed in `[0, t₀]` since `N` is continuous on `[0, t₀]`, so `t₁ ∈ S` (`R ≤ N t₁`)!
  have hS_closed : IsClosed S := by
    have hpre : S = (Icc 0 t0) ∩ N ⁻¹' Ici R := by ext t; simp [S]
    rw [hpre]
    exact hN_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht₁_in_S : t₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  -- Notice `N t0 ≤ δT < R` (since `exp (∫ a) ≥ 1`, `t0 * (β R² + ε) ≥ 0`)
  have hint_a_nn : 0 ≤ ∫ u in (0 : ℝ)..t0, a u :=
    intervalIntegral.integral_nonneg ht0 fun u hu => ha_nn u hu
  have hexp_ge1 : 1 ≤ exp (∫ u in (0 : ℝ)..t0, a u) := one_le_exp hint_a_nn
  have hδT_lt_R : δT < R := by
    have h1 : δT ≤ δT + t0 * (β * R ^ 2 + ε) := by
      have : 0 ≤ t0 * (β * R ^ 2 + ε) := mul_nonneg ht0 (by positivity)
      linarith
    by_cases hpos : 0 ≤ δT + t0 * (β * R ^ 2 + ε)
    · have h2 : δT + t0 * (β * R ^ 2 + ε) ≤ (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in (0 : ℝ)..t0, a u) :=
        le_mul_of_one_le_right hpos hexp_ge1
      linarith
    · push Not at hpos; linarith [hR]
  have ht₁_lt : t₁ < t0 := by
    rcases eq_or_lt_of_le ht₁_mem.2 with heq | hlt
    · have : R ≤ N t0 := heq ▸ ht₁_in_S.2; linarith
    · exact hlt
  -- For every `u ∈ Icc t₁ t0`, `N u ≤ R` (strictly `< R` on `Ioc t₁ t0`, and `N t₁ = R` by continuity!)
  have hN_le_R : ∀ u ∈ Icc t₁ t0, N u ≤ R := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · -- `N t₁ ≤ R` by right-continuity at `t₁ < t0`
      by_contra hNgt
      push Not at hNgt
      have hcont_at : ContinuousWithinAt N (Icc 0 t0) t₁ := hN_cont t₁ ht₁_mem
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont_at (N t₁ - R) (by linarith)
      let t' := min t0 (t₁ + δ / 2)
      have ht'_gt : t₁ < t' := lt_min ht₁_lt (by linarith)
      have ht'_mem : t' ∈ Icc 0 t0 := ⟨ht₁_mem.1.trans ht'_gt.le, min_le_left _ _⟩
      have hdist : dist t' t₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : t' ≤ t₁ + δ / 2 := min_le_right _ _
        linarith
      have hNt' : R < N t' := by
        have h1 := hclose ht'_mem hdist
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have : t' ≤ t₁ := le_csSup hS_bdd ⟨ht'_mem, hNt'.le⟩
      linarith
    · by_contra hNgt
      push Not at hNgt
      have : u ≤ t₁ := le_csSup hS_bdd ⟨⟨ht₁_mem.1.trans hu.1, hu.2⟩, hNgt.le⟩
      linarith
  -- Now on `[t₁, t₀]`, `N` satisfies the linear Grönwall inequality with `C = δT + t0 * (β * R² + ε)`!
  have hsub : Icc t₁ t0 ⊆ Icc 0 t0 := Icc_subset_Icc_left ht₁_mem.1
  have hlin : ∀ t ∈ Icc t₁ t0,
      N t ≤ (δT + t0 * (β * R ^ 2 + ε)) + ∫ u in t..t0, a u * N u := by
    intro t ht_mem
    have h1 := hric t (hsub ht_mem)
    have hcont_aN : ContinuousOn (fun u => a u * N u) (Icc t t0) :=
      (ha_cont.mul hN_cont).mono (Icc_subset_Icc_left (ht₁_mem.1.trans ht_mem.1))
    have hcont_bN : ContinuousOn (fun u => β * N u ^ 2 + ε) (Icc t t0) :=
      ((continuousOn_const.mul (hN_cont.pow 2)).add continuousOn_const).mono
        (Icc_subset_Icc_left (ht₁_mem.1.trans ht_mem.1))
    have hsplit : ∫ u in t..t0, (a u * N u + β * N u ^ 2 + ε) =
        (∫ u in t..t0, a u * N u) + ∫ u in t..t0, (β * N u ^ 2 + ε) := by
      have heq : (fun u => a u * N u + β * N u ^ 2 + ε) = fun u => a u * N u + (β * N u ^ 2 + ε) := by
        funext u; ring
      rw [heq, intervalIntegral.integral_add (hcont_aN.intervalIntegrable_of_Icc ht_mem.2)
        (hcont_bN.intervalIntegrable_of_Icc ht_mem.2)]
    have hrem : ∫ u in t..t0, (β * N u ^ 2 + ε) ≤ t0 * (β * R ^ 2 + ε) := by
      have hmono := intervalIntegral.integral_mono_on ht_mem.2
        (hcont_bN.intervalIntegrable_of_Icc ht_mem.2)
        ((continuousOn_const (c := β * R ^ 2 + ε)).intervalIntegrable_of_Icc (μ := volume) ht_mem.2)
        fun u hu => by
          have hNu := hN_le_R u ⟨ht_mem.1.trans hu.1, hu.2⟩
          have hNu_nn := hN_nn u (hsub ⟨ht_mem.1.trans hu.1, hu.2⟩)
          have hsq : N u ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hNu_nn hNu 2
          linarith [mul_le_mul_of_nonneg_left hsq hβ]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have ht_nn : 0 ≤ t := ht₁_mem.1.trans ht_mem.1
      have hlen : t0 - t ≤ t0 := by linarith
      exact hmono.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
    linarith
  have hgron := backward_linear_gronwall ht₁_lt.le (hN_cont.mono hsub) (ha_cont.mono hsub)
    (fun u hu => ha_nn u (hsub hu)) hlin t₁ ⟨le_rfl, ht₁_lt.le⟩
  have hint_le : ∫ u in t₁..t0, a u ≤ ∫ u in (0 : ℝ)..t0, a u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((ha_cont.mono (Icc_subset_Icc_right ht₁_mem.2)).intervalIntegrable_of_Icc (μ := volume) ht₁_mem.1)
      ((ha_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht₁_mem.2)
    have h0 : 0 ≤ ∫ u in (0 : ℝ)..t₁, a u :=
      intervalIntegral.integral_nonneg ht₁_mem.1 fun u hu => ha_nn u ⟨hu.1, hu.2.trans ht₁_mem.2⟩
    linarith
  have hC_nn : 0 ≤ δT + t0 * (β * R ^ 2 + ε) := by
    have : 0 ≤ N t0 := hN_nn t0 ⟨ht0, le_rfl⟩
    have : 0 ≤ t0 * (β * R ^ 2 + ε) := mul_nonneg ht0 (by positivity)
    linarith
  have hcontra : R ≤ (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in (0 : ℝ)..t0, a u) :=
    calc R ≤ N t₁ := ht₁_in_S.2
      _ ≤ (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in t₁..t0, a u) := hgron
      _ ≤ (δT + t0 * (β * R ^ 2 + ε)) * exp (∫ u in (0 : ℝ)..t0, a u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hC_nn
  linarith

/-! ### Part 4: Quantitative closing of Lemma 13.1 (`backscalar`) & §13.3 (`passive`) -/

private lemma rate_term1_alg {T Cm KC Kpos Hp L Q Q610 : ℝ}
    (hCm : 0 < Cm) (hQpos : 0 < Q) (hQ610_pos : 0 < Q610)
    (hT_nn : 0 ≤ T) (hT_le : T ≤ L ^ 12) (_hL_nn : 0 ≤ L) (hHp_nn : 0 ≤ Hp)
    (hKC : KC ≤ Kpos) (hKpos : 0 < Kpos) (hHp_le : Hp ≤ Q ^ 3)
    (h2K_Q : 16 * Cm * (2 * Kpos) ≤ Q) (hL14_Q : L ^ 14 ≤ Q) (hQ5_610 : Q ^ 5 ≤ Q610) :
    T * (Cm * ((2 * KC * Hp) * (Q610⁻¹ * L ^ 2))) ≤ 1 / 16 := by
  have hKC_Hp : 2 * KC * Hp ≤ 2 * Kpos * Q ^ 3 := by
    by_cases hKnn : 0 ≤ KC
    · exact mul_le_mul (by linarith) hHp_le hHp_nn (by positivity)
    · push Not at hKnn
      have : 2 * KC * Hp ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hHp_nn
      exact this.trans (by positivity)
  have h1 : T * L ^ 2 ≤ L ^ 12 * L ^ 2 := mul_le_mul_of_nonneg_right hT_le (sq_nonneg _)
  have hnum : 16 * (T * (Cm * ((2 * KC * Hp) * L ^ 2))) ≤ Q610 := by
    calc 16 * (T * (Cm * ((2 * KC * Hp) * L ^ 2)))
        ≤ 16 * (T * (Cm * ((2 * Kpos * Q ^ 3) * L ^ 2))) := by gcongr
      _ = 16 * Cm * (2 * Kpos * Q ^ 3) * (T * L ^ 2) := by ring
      _ ≤ 16 * Cm * (2 * Kpos * Q ^ 3) * (L ^ 12 * L ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (16 * Cm * (2 * Kpos)) * (L ^ 14) * Q ^ 3 := by ring
      _ ≤ Q * Q * Q ^ 3 := by
          have := mul_le_mul h2K_Q hL14_Q (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = Q ^ 5 := by ring
      _ ≤ Q610 := hQ5_610
  have hrew : T * (Cm * ((2 * KC * Hp) * (Q610⁻¹ * L ^ 2))) =
      (T * (Cm * ((2 * KC * Hp) * L ^ 2))) / Q610 := by
    rw [div_eq_mul_inv]; ring
  rw [hrew, div_le_div_iff₀ hQ610_pos (by norm_num)]
  linarith

private lemma rate_term2_alg {T Cm Cr L Q Q610 Q1500 logd : ℝ}
    (hCm : 0 < Cm) (hCr : 0 < Cr) (hQpos : 0 < Q) (hQ610_nn : 0 ≤ Q610) (hQ1500_pos : 0 < Q1500)
    (hT_nn : 0 ≤ T) (hT_le : T ≤ L ^ 12) (hL_nn : 0 ≤ L) (hlogd_le : 1 + logd ≤ L)
    (hCr_Q : 16 * Cm * Cr ≤ Q) (hL13_Q : L ^ 13 ≤ Q) (hQ615 : Q * Q * Q610 * Q ^ 3 ≤ Q1500) :
    T * (Cm * (Q610 * ((Cr * Q ^ 3 / Q1500) * (1 + logd)))) ≤ 1 / 16 := by
  have h1 : T * (1 + logd) ≤ L ^ 12 * L := by
    by_cases hnn : 0 ≤ 1 + logd
    · exact mul_le_mul hT_le hlogd_le hnn (by positivity)
    · push Not at hnn
      exact (mul_nonpos_of_nonneg_of_nonpos hT_nn hnn.le).trans (by positivity)
  have hnum : 16 * (T * (Cm * (Q610 * (Cr * Q ^ 3 * (1 + logd))))) ≤ Q1500 := by
    calc 16 * (T * (Cm * (Q610 * (Cr * Q ^ 3 * (1 + logd)))))
        = (16 * Cm * Cr) * (T * (1 + logd)) * Q610 * Q ^ 3 := by ring
      _ ≤ (16 * Cm * Cr) * (L ^ 13) * Q610 * Q ^ 3 := by
          have h13 : L ^ 12 * L = L ^ 13 := by ring
          rw [← h13]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hQ610_nn) (by positivity)
      _ ≤ Q * Q * Q610 * Q ^ 3 := by
          have hmul := mul_le_mul hCr_Q hL13_Q (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hQ610_nn) (by positivity)
      _ ≤ Q1500 := hQ615
  have hrew : T * (Cm * (Q610 * ((Cr * Q ^ 3 / Q1500) * (1 + logd)))) =
      (T * (Cm * (Q610 * (Cr * Q ^ 3 * (1 + logd))))) / Q1500 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hrew, div_le_div_iff₀ hQ1500_pos (by norm_num)]
  linarith

private lemma rate_term3_alg {T Cm Q610 QA D910 Qbound : ℝ}
    (hCm : 0 < Cm) (hD_pos : 0 < D910)
    (hQA_le : T * Q610 * QA ≤ Qbound) (hQ_D : Qbound ≤ (1 / (16 * Cm)) * D910) :
    T * (Cm * (Q610 * (QA / D910))) ≤ 1 / 16 := by
  have hrew : T * (Cm * (Q610 * (QA / D910))) = Cm * (T * Q610 * QA) / D910 := by ring
  rw [hrew, div_le_iff₀ hD_pos]
  calc Cm * (T * Q610 * QA)
      ≤ Cm * Qbound := mul_le_mul_of_nonneg_left hQA_le hCm.le
    _ ≤ Cm * ((1 / (16 * Cm)) * D910) := mul_le_mul_of_nonneg_left hQ_D hCm.le
    _ = 1 / 16 * D910 := by field_simp [hCm.ne']

private lemma rate_term4_alg {T Cm CV Q Q610 cL : ℝ}
    (hCm : 0 < Cm) (hCV : 0 < CV) (hT_nn : 0 ≤ T) (hT_Q : T ≤ Q) (hQ610_nn : 0 ≤ Q610)
    (hQ611_exp : Q * Q610 ≤ exp (cL / 2)) (h16_exp : 16 * Cm * CV ≤ exp (cL / 2)) :
    T * (Cm * (Q610 * (CV * exp (-cL)))) ≤ 1 / 16 := by
  have hprod : 16 * (T * (Cm * (Q610 * (CV * exp (-cL))))) ≤ 1 := by
    calc 16 * (T * (Cm * (Q610 * (CV * exp (-cL)))))
        = (16 * Cm * CV) * (T * Q610) * exp (-cL) := by ring
      _ ≤ (16 * Cm * CV) * (Q * Q610) * exp (-cL) := by
          have h1 : T * Q610 ≤ Q * Q610 := mul_le_mul_of_nonneg_right hT_Q hQ610_nn
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (exp_pos _).le
      _ ≤ exp (cL / 2) * exp (cL / 2) * exp (-cL) := by
          have hnn : 0 ≤ Q * Q610 := mul_nonneg (hT_nn.trans hT_Q) hQ610_nn
          have := mul_le_mul h16_exp hQ611_exp hnn (exp_pos _).le
          exact mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = exp (cL / 2 + cL / 2 + -cL) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = 1 := by rw [show cL / 2 + cL / 2 + -cL = 0 by ring, Real.exp_zero]
  linarith

private lemma rate_sum_alg {T Cm a b c d : ℝ}
    (h1 : T * (Cm * a) ≤ 1 / 16) (h2 : T * (Cm * (b * c)) ≤ 1 / 16)
    (h3 : T * (Cm * (b * d)) ≤ 1 / 16) {e : ℝ} (h4 : T * (Cm * (b * e)) ≤ 1 / 16) :
    T * (Cm * (a + b * (c + d + e))) ≤ 1 / 4 := by
  have hsum : T * (Cm * (a + b * (c + d + e))) =
      T * (Cm * a) + T * (Cm * (b * c)) + T * (Cm * (b * d)) + T * (Cm * (b * e)) := by ring
  linarith

private lemma log_div_hundred_mul_le {D M : ℝ} (hD : 0 < D) (hM : 1 ≤ M) :
    log (D / (100 * M)) ≤ log D := by
  have h100 : (1 : ℝ) ≤ 100 * M := by linarith
  exact Real.log_le_log (div_pos hD (by linarith)) (div_le_self hD.le h100)

/-- **Integrated rate `∫_0^{t₀} a_m(t) dt ≤ 1 / 4`** (`sqg.tex` lines 2491–2494) for large `L`! -/
lemma integrated_rate_small (K : OldConsts) (Cr CV c₁ Cm A : ℝ)
    (hCr : 0 < Cr) (hCV : 0 < CV) (hc₁ : 0 < c₁) (hCm : 0 < Cm) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      lv.T * (Cm * ((2 * K.C * lv.Hp) * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2) +
        lv.Q ^ (610 : ℝ) * ((Cr * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (1 + log lv.d) +
          lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) + CV * exp (-c₁ * lv.L)))) ≤ 1 / 4 := by
  let Kpos : ℝ := max (|K.C| + 1) 1
  have hKpos : 0 < Kpos := by positivity
  obtain ⟨x_D, hxD1, hxD⟩ := Params.log_pow_le_sqrt ((|A| + 620) * (25 / 16))
    (log (1 / (16 * Cm))) (0.001 * (9 / 10)) (by positivity) 2
  obtain ⟨x_c1, hxc1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).bound
      (c := c₁ / (2 * 620)) (by positivity))
  let B0 : ℝ := max (max 100 (|log (16 * Cm * (2 * Kpos + Cr + CV + 1))| + 20))
    (max (x_D ^ (5 / 4 : ℝ)) (max x_c1 (2 * (|log (16 * Cm * CV + 1)| + 1) / c₁ + 1)))
  refine ⟨max (exp B0) B0, fun L1 j h1 hj hL => ?_⟩
  intro lv
  have hL_ge_eB0 : exp B0 ≤ lv.L := (le_max_left _ _).trans hL
  have hL_ge_B0 : B0 ≤ lv.L := (le_max_right _ _).trans hL
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hL1 : 1 ≤ lv.L := Params.one_le_L L1 j h1
  have hlogL : B0 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos B0) hL_ge_eB0
    rwa [log_exp] at this
  have hB0_ge_100 : 100 ≤ B0 := (le_max_left _ _).trans (le_max_left _ _)
  have hlogL_100 : 100 ≤ log lv.L := hB0_ge_100.trans hlogL
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hT_nn : 0 ≤ lv.T := by show 0 ≤ L1 ^ 12; positivity
  have hT_le : lv.T ≤ lv.L ^ 12 := by
    show L1 ^ 12 ≤ (Params.L L1 j) ^ 12
    exact pow_le_pow_left₀ (by linarith only [h1]) (Params.L1_le_L L1 j h1 (by omega)) 12
  have hL20_Q : lv.L ^ 20 ≤ lv.Q := by
    have h1 : 20 * log lv.L ≤ log lv.L ^ 2 := by nlinarith only [hlogL_100]
    have h2 := Real.exp_le_exp.mpr h1
    have hpow : lv.L ^ 20 = exp (20 * log lv.L) := (exp_nat_mul_log lv.L hLpos 20).symm
    rw [hpow]; exact h2
  have hT_Q : lv.T ≤ lv.Q := hT_le.trans ((pow_le_pow_nat lv.L hL1 12 20 (by norm_num)).trans hL20_Q)
  have hconst_Q : 16 * Cm * (2 * Kpos + Cr + CV + 1) ≤ lv.Q := by
    have h1 : log (16 * Cm * (2 * Kpos + Cr + CV + 1)) ≤ B0 := by
      have habs := le_abs_self (log (16 * Cm * (2 * Kpos + Cr + CV + 1)))
      have h2 : |log (16 * Cm * (2 * Kpos + Cr + CV + 1))| + 20 ≤ B0 :=
        (le_max_right _ _).trans (le_max_left _ _)
      linarith only [habs, h2]
    have h2 : log (16 * Cm * (2 * Kpos + Cr + CV + 1)) ≤ log lv.L ^ 2 := by
      nlinarith only [h1, hlogL, hlogL_100]
    have hexp := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log (by positivity)] at hexp
  have hHp_le : lv.Hp ≤ lv.Q ^ 3 := by
    have hHp1 : Params.H L1 (j - 1) ≤ Params.Q L1 (j - 1) ^ 3 :=
      H_le_Q_cube_of_one_le h1 (by omega)
    have hQp_le : Params.Q L1 (j - 1) ≤ lv.Q := by
      show exp (log (Params.L L1 (j - 1)) ^ 2) ≤ exp (log (Params.L L1 j) ^ 2)
      apply Real.exp_le_exp.mpr
      rw [Params.log_L_pred L1 j h1 hj]
      nlinarith only [sq_nonneg (log (Params.L L1 (j - 1)))]
    exact hHp1.trans (pow_le_pow_left₀ (Params.Q_pos L1 (j - 1)).le hQp_le 3)
  have hlogd_le : 1 + log lv.d ≤ lv.L := by
    have hlogd : log lv.d ≤ 0.001 * √lv.l := by
      have hcalM_ge1 : (1 : ℝ) ≤ lv.calM := one_le_pow_nat lv.Q hQ1 10000
      calc log lv.d ≤ log lv.D := log_div_hundred_mul_le (exp_pos _) hcalM_ge1
        _ = 0.001 * √lv.l := log_exp _
    have hl_le_L : lv.l ≤ lv.L := by
      have hlog_le : log lv.l ≤ log lv.L := by
        rw [show lv.L = Params.L L1 j from rfl, show lv.l = Params.L L1 (j - 1) from rfl,
          Params.log_L_pred L1 j h1 hj]
        have : 0 ≤ log (Params.L L1 (j - 1)) := Real.log_nonneg (Params.one_le_L L1 (j - 1) h1)
        linarith only [this]
      exact (Real.log_le_log_iff (Params.L_pos L1 (j - 1) h1) hLpos).mp hlog_le
    have hsqrt_le : √lv.l ≤ lv.L := by
      have hl1 : 1 ≤ lv.l := Params.one_le_L L1 (j - 1) h1
      exact (Real.sqrt_le_iff.mpr ⟨by linarith only [hl1], by nlinarith only [hl1]⟩).trans hl_le_L
    have hL_ge_2 : 2 ≤ lv.L := by linarith only [hB0_ge_100, hL_ge_B0]
    linarith only [hlogd, hsqrt_le, hL_ge_2]
  have hQ610_pos : 0 < lv.Q ^ (610 : ℝ) := Real.rpow_pos_of_pos hQpos _
  have hQ1500_pos : 0 < lv.Q ^ (1500 : ℝ) := Real.rpow_pos_of_pos hQpos _
  -- Term 1
  have hterm1 : lv.T * (Cm * ((2 * K.C * lv.Hp) * ((lv.Q ^ (610 : ℝ))⁻¹ * lv.L ^ 2))) ≤ 1 / 16 := by
    have hKC : K.C ≤ Kpos := le_trans (le_abs_self K.C) (by dsimp [Kpos]; linarith only [le_max_left (|K.C| + 1) 1])
    have hHp_nn : 0 ≤ lv.Hp := by
      show 0 ≤ ∏ i ∈ Finset.Icc 2 (j - 1), Params.Q L1 i
      exact Finset.prod_nonneg fun i _ => (Params.Q_pos L1 i).le
    have h2K_Q : 16 * Cm * (2 * Kpos) ≤ lv.Q :=
      (mul_le_mul_of_nonneg_left (by linarith only [hCr, hCV] : 2 * Kpos ≤ 2 * Kpos + Cr + CV + 1)
        (by positivity)).trans hconst_Q
    have hQ5_610 : lv.Q ^ 5 ≤ lv.Q ^ (610 : ℝ) := by
      rw [← Real.rpow_natCast lv.Q 5]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    exact rate_term1_alg hCm hQpos hQ610_pos hT_nn hT_le hLpos.le hHp_nn hKC hKpos hHp_le h2K_Q
      ((pow_le_pow_nat lv.L hL1 14 20 (by norm_num)).trans hL20_Q) hQ5_610
  -- Term 2
  have hterm2 : lv.T * (Cm * (lv.Q ^ (610 : ℝ) * ((Cr * lv.Q ^ 3 / lv.Q ^ (1500 : ℝ)) * (1 + log lv.d)))) ≤ 1 / 16 := by
    have hCr_Q : 16 * Cm * Cr ≤ lv.Q :=
      (mul_le_mul_of_nonneg_left (by linarith only [hKpos, hCV] : Cr ≤ 2 * Kpos + Cr + CV + 1)
        (by positivity)).trans hconst_Q
    have hQ615 : lv.Q * lv.Q * lv.Q ^ (610 : ℝ) * lv.Q ^ 3 ≤ lv.Q ^ (1500 : ℝ) := by
      have h1 : lv.Q * lv.Q * lv.Q ^ (610 : ℝ) * lv.Q ^ 3 = lv.Q ^ (615 : ℝ) := by
        rw [show (615 : ℝ) = ((1 + 1) + 610) + 3 by norm_num,
          Real.rpow_add hQpos, Real.rpow_add hQpos, Real.rpow_add hQpos,
          Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    exact rate_term2_alg hCm hCr hQpos hQ610_pos.le hQ1500_pos hT_nn hT_le hLpos.le hlogd_le hCr_Q
      ((pow_le_pow_nat lv.L hL1 13 20 (by norm_num)).trans hL20_Q) hQ615
  -- Term 3
  have hterm3 : lv.T * (Cm * (lv.Q ^ (610 : ℝ) * (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)))) ≤ 1 / 16 := by
    have hl_ge : x_D ≤ lv.l := by
      have hL_ge_xD : x_D ^ (5 / 4 : ℝ) ≤ lv.L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge_B0
      rw [show lv.L = lv.l ^ (5 / 4 : ℝ) from Params.L_pred L1 j h1 hj] at hL_ge_xD
      exact (Real.rpow_le_rpow_iff (by linarith only [hxD1]) (Params.L_pos L1 (j - 1) h1).le
        (by norm_num : (0 : ℝ) < 5 / 4)).mp hL_ge_xD
    have hkey := hxD lv.l hl_ge
    have hD_pos : 0 < lv.D ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (exp_pos _) _
    have hQA_le : lv.T * lv.Q ^ (610 : ℝ) * lv.Q ^ A ≤ lv.Q ^ (|A| + 620) := by
      have h611 : lv.Q * lv.Q ^ (610 : ℝ) = lv.Q ^ (611 : ℝ) := by
        rw [show (611 : ℝ) = 1 + 610 by norm_num, Real.rpow_add hQpos, Real.rpow_one]
      have hT_Q1 : lv.T * lv.Q ^ (610 : ℝ) ≤ lv.Q ^ (611 : ℝ) := by
        rw [← h611]; exact mul_le_mul_of_nonneg_right hT_Q hQ610_pos.le
      calc lv.T * lv.Q ^ (610 : ℝ) * lv.Q ^ A
          ≤ lv.Q ^ (611 : ℝ) * lv.Q ^ A := mul_le_mul_of_nonneg_right hT_Q1 (Real.rpow_pos_of_pos hQpos _).le
        _ = lv.Q ^ ((611 : ℝ) + A) := (Real.rpow_add hQpos _ _).symm
        _ ≤ lv.Q ^ (|A| + 620) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith only [le_abs_self A])
    have hQ_D : lv.Q ^ (|A| + 620) ≤ (1 / (16 * Cm)) * lv.D ^ (9 / 10 : ℝ) := by
      show exp (log lv.L ^ 2) ^ (|A| + 620) ≤ (1 / (16 * Cm)) * exp (0.001 * √lv.l) ^ (9 / 10 : ℝ)
      rw [← Real.exp_mul, ← Real.exp_mul, show lv.L = Params.L L1 j from rfl,
        Params.log_L_pred L1 j h1 hj]
      calc exp ((5 / 4 * log lv.l) ^ 2 * (|A| + 620))
          ≤ exp (log (1 / (16 * Cm)) + 0.001 * (9 / 10) * √lv.l) := by
            apply Real.exp_le_exp.mpr
            have hmul : (5 / 4 * log lv.l) ^ 2 * (|A| + 620) = ((|A| + 620) * (25 / 16)) * log lv.l ^ 2 := by ring
            linarith only [hkey, hmul]
        _ = (1 / (16 * Cm)) * exp (0.001 * √lv.l * (9 / 10)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]; congr 2; ring
    exact rate_term3_alg hCm hD_pos hQA_le hQ_D
  -- Term 4
  have hterm4 : lv.T * (Cm * (lv.Q ^ (610 : ℝ) * (CV * exp (-c₁ * lv.L)))) ≤ 1 / 16 := by
    have hL_xc1 : x_c1 ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge_B0
    have hlog2_le : log lv.L ^ 2 ≤ (c₁ / (2 * 620)) * lv.L := by
      have hx := hxc1 lv.L hL_xc1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, Real.rpow_one,
        abs_of_nonneg (sq_nonneg _), abs_of_pos hLpos] at hx
      exact hx
    have hL_const : 2 * (|log (16 * Cm * CV + 1)| + 1) / c₁ + 1 ≤ lv.L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge_B0
    have hconst_le : log (16 * Cm * CV + 1) ≤ (c₁ * lv.L) / 2 := by
      have h1 : |log (16 * Cm * CV + 1)| + 1 ≤ (c₁ / 2) * lv.L := by
        have hmul := mul_le_mul_of_nonneg_left hL_const (by positivity : (0 : ℝ) ≤ c₁ / 2)
        have heq : c₁ / 2 * (2 * (|log (16 * Cm * CV + 1)| + 1) / c₁ + 1) =
            (|log (16 * Cm * CV + 1)| + 1) + c₁ / 2 := by field_simp [hc₁.ne']
        linarith only [hmul, heq, hc₁]
      linarith only [h1, le_abs_self (log (16 * Cm * CV + 1))]
    have hQ611_exp : lv.Q * lv.Q ^ (610 : ℝ) ≤ exp ((c₁ * lv.L) / 2) := by
      have h611 : lv.Q * lv.Q ^ (610 : ℝ) = exp ((611 : ℝ) * log lv.L ^ 2) := by
        have h1 : lv.Q * lv.Q ^ (610 : ℝ) = lv.Q ^ (611 : ℝ) := by
          rw [show (611 : ℝ) = 1 + 610 by norm_num, Real.rpow_add hQpos, Real.rpow_one]
        rw [h1]
        show exp (log lv.L ^ 2) ^ (611 : ℝ) = _
        rw [← Real.exp_mul]; congr 1; ring
      rw [h611]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hlog2_le (by norm_num : (0 : ℝ) ≤ 620)
      have hsq : 0 ≤ log lv.L ^ 2 := sq_nonneg _
      have heq : (620 : ℝ) * ((c₁ / (2 * 620)) * lv.L) = (c₁ * lv.L) / 2 := by ring
      linarith only [hmul, hsq, heq]
    have h16_exp : 16 * Cm * CV ≤ exp ((c₁ * lv.L) / 2) := by
      calc 16 * Cm * CV ≤ 16 * Cm * CV + 1 := by linarith only []
        _ = exp (log (16 * Cm * CV + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ exp ((c₁ * lv.L) / 2) := Real.exp_le_exp.mpr hconst_le
    rw [show -c₁ * lv.L = -(c₁ * lv.L) by ring]
    exact rate_term4_alg hCm hCV hT_nn hT_Q hQ610_pos.le hQ611_exp h16_exp
  exact rate_sum_alg hterm1 hterm2 hterm3 hterm4

/-- **Closing the bootstrap of Lemma 13.1 (`sqg.tex` line 2494):**
With `R = exp (-α₀ L / 4)`, `δT = exp (-α₀ L / 2 + Cm l)`, `β = Cr * exp (Cm l)`,
`ε = exp (-c₁ L + Cm l)` (and `α₀ < c₁ / 4`), the bootstrap condition
`(δT + T * (β * R² + ε)) * exp (1 / 4) < R` holds for all large `L`, and multiplying
`R` by the weight-conversion factor `exp (Cm l)` yields `≤ exp (-α₀ L / 8)` (so `c₃ = α₀ / 8`
is independent of the derivative order `m`)! -/
lemma backscalar_bootstrap_close {α₀ c₁ Cr Cm : ℝ}
    (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) (hCr : 0 < Cr) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      let R := exp (-α₀ * lv.L / 4)
      (exp (-α₀ * lv.L / 2 + Cm * lv.l) +
          lv.T * (Cr * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l))) *
        exp (1 / 4 : ℝ) < R ∧
      exp (Cm * lv.l) * R ≤ exp (-(α₀ / 8) * lv.L) := by
  -- Direct elementary thresholds using `lv.L = lv.l ^ (5/4)` (so `lv.l = lv.L ^ (4/5)`!)
  obtain ⟨L_T, h_T⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (1 : ℝ) (s := 1) (by norm_num)).bound
      (c := α₀ / (16 * 12)) (by positivity))
  let M_l : ℝ := max 2 ((16 / α₀) * (|Cm| + 1))
  let L_thr : ℝ := max (max (M_l ^ 5) L_T) (max (16 * (|log (8 * (Cr + 1))| + 1) / α₀) 2)
  refine ⟨L_thr, fun L1 j h1 hj hL => ?_⟩
  intro lv R
  have hL_pos : 0 < lv.L := Params.L_pos L1 j h1
  have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) h1
  have hL_ge_2 : 2 ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL_ge_T : L_T ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_ge_M5 : M_l ^ 5 ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_ge_const : 16 * (|log (8 * (Cr + 1))| + 1) / α₀ ≤ lv.L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  -- Key 1: `(|Cm| + 1) * lv.l ≤ (α₀ / 16) * lv.L` (since `lv.L = lv.l * lv.l ^ (1/4)` and `lv.l ^ (1/4) ≥ M_l`)
  have hl_pow : lv.L = lv.l * lv.l ^ (1 / 4 : ℝ) := by
    rw [show lv.L = lv.l ^ (5 / 4 : ℝ) from Params.L_pred L1 j h1 hj,
      show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hl_pos, Real.rpow_one]
  have hm_ge : M_l ≤ lv.l ^ (1 / 4 : ℝ) := by
    have hM_nn : 0 ≤ M_l := by dsimp [M_l]; linarith [le_max_left (2 : ℝ) ((16 / α₀) * (|Cm| + 1))]
    have hpow5 : (lv.l ^ (1 / 4 : ℝ)) ^ 5 = lv.L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl_pos.le]
      norm_num
      exact (Params.L_pred L1 j h1 hj).symm
    rw [← hpow5] at hL_ge_M5
    exact (pow_le_pow_iff_left₀ hM_nn (Real.rpow_nonneg hl_pos.le _) (by norm_num : 5 ≠ 0)).mp hL_ge_M5
  have hCm_l : Cm * lv.l ≤ (α₀ / 16) * lv.L := by
    have h1 : (16 / α₀) * (|Cm| + 1) ≤ lv.l ^ (1 / 4 : ℝ) := (le_max_right _ _).trans hm_ge
    have h2 : (|Cm| + 1) ≤ (α₀ / 16) * lv.l ^ (1 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ α₀ / 16)
      have heq : (α₀ / 16) * ((16 / α₀) * (|Cm| + 1)) = |Cm| + 1 := by field_simp [hα₀.ne']
      linarith
    calc Cm * lv.l ≤ (|Cm| + 1) * lv.l := mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cm]) hl_pos.le
      _ ≤ ((α₀ / 16) * lv.l ^ (1 / 4 : ℝ)) * lv.l := mul_le_mul_of_nonneg_right h2 hl_pos.le
      _ = (α₀ / 16) * (lv.l * lv.l ^ (1 / 4 : ℝ)) := by ring
      _ = (α₀ / 16) * lv.L := by rw [← hl_pow]
  -- Key 2: `lv.T ≤ exp ((α₀ / 16) * lv.L)`
  have hT_exp : lv.T ≤ exp ((α₀ / 16) * lv.L) := by
    have hT_le : lv.T ≤ lv.L ^ 12 := by
      show L1 ^ 12 ≤ (Params.L L1 j) ^ 12
      exact pow_le_pow_left₀ (by linarith) (Params.L1_le_L L1 j h1 (by omega)) 12
    have hlogL : log lv.L ≤ (α₀ / (16 * 12)) * lv.L := by
      have h1 := h_T lv.L hL_ge_T
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, Real.rpow_one,
        abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_pos hL_pos] at h1
      exact h1
    have h12 : lv.L ^ 12 ≤ exp ((α₀ / 16) * lv.L) := by
      have hpow : lv.L ^ 12 = exp (12 * log lv.L) := by
        have : exp (12 * log lv.L) = (exp (log lv.L)) ^ 12 := by
          rw [← Real.exp_natCast_mul]; norm_cast
        rw [this, Real.exp_log hL_pos]
      rw [hpow]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hlogL (by norm_num : (0 : ℝ) ≤ 12)
      linarith
    exact hT_le.trans h12
  -- Key 3: `8 * (Cr + 1) ≤ exp ((α₀ / 16) * lv.L)`
  have h8Cr : 8 * (Cr + 1) ≤ exp ((α₀ / 16) * lv.L) := by
    have h1 : |log (8 * (Cr + 1))| + 1 ≤ (α₀ / 16) * lv.L := by
      have := mul_le_mul_of_nonneg_left hL_ge_const (by positivity : (0 : ℝ) ≤ α₀ / 16)
      have heq : (α₀ / 16) * (16 * (|log (8 * (Cr + 1))| + 1) / α₀) = |log (8 * (Cr + 1))| + 1 := by
        field_simp [hα₀.ne']
      linarith
    calc 8 * (Cr + 1) = exp (log (8 * (Cr + 1))) := (Real.exp_log (by positivity)).symm
      _ ≤ exp ((α₀ / 16) * lv.L) := Real.exp_le_exp.mpr (by linarith [le_abs_self (log (8 * (Cr + 1)))])
  -- Now prove both inequalities!
  constructor
  · -- First: each of the 3 terms inside `(...)` is `≤ (1 / 8) * R`, and `(3 / 8) * exp (1/4) < 1`!
    have hexp14 : exp (1 / 4 : ℝ) < 2 := by
      have h1 : exp (1 / 4 : ℝ) ^ 4 = exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      have h2 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : exp (1 / 4 : ℝ) ^ 4 < 2 ^ 4 := by linarith
      exact (pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).mp h3
    have hR_pos : 0 < R := exp_pos _
    have hp1 : exp (-α₀ * lv.L / 2 + Cm * lv.l) ≤ (1 / 8) * R := by
      have h8 : (8 : ℝ) ≤ exp ((α₀ / 16) * lv.L) := (by linarith : (8 : ℝ) ≤ 8 * (Cr + 1)).trans h8Cr
      have hle : 8 * exp (-α₀ * lv.L / 2 + Cm * lv.l) ≤ R := by
        calc 8 * exp (-α₀ * lv.L / 2 + Cm * lv.l)
            ≤ exp ((α₀ / 16) * lv.L) * exp (-α₀ * lv.L / 2 + (α₀ / 16) * lv.L) :=
              mul_le_mul h8 (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
          _ = exp ((α₀ / 16) * lv.L + (-α₀ * lv.L / 2 + (α₀ / 16) * lv.L)) := (Real.exp_add _ _).symm
          _ ≤ exp (-α₀ * lv.L / 4) := Real.exp_le_exp.mpr (by linarith [mul_pos hα₀ hL_pos])
      linarith
    have hp2 : lv.T * (Cr * exp (Cm * lv.l) * R ^ 2) ≤ (1 / 8) * R := by
      have hR2 : R ^ 2 = exp (-α₀ * lv.L / 2) := by
        dsimp [R]; rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hR2]
      have h8C : 8 * Cr ≤ exp ((α₀ / 16) * lv.L) := (by linarith : 8 * Cr ≤ 8 * (Cr + 1)).trans h8Cr
      have hle : 8 * (lv.T * (Cr * exp (Cm * lv.l) * exp (-α₀ * lv.L / 2))) ≤ R := by
        calc 8 * (lv.T * (Cr * exp (Cm * lv.l) * exp (-α₀ * lv.L / 2)))
            = (8 * Cr) * lv.T * exp (Cm * lv.l) * exp (-α₀ * lv.L / 2) := by ring
          _ ≤ exp ((α₀ / 16) * lv.L) * exp ((α₀ / 16) * lv.L) *
                exp ((α₀ / 16) * lv.L) * exp (-α₀ * lv.L / 2) := by
              have h1 := mul_le_mul h8C hT_exp (by show 0 ≤ L1 ^ 12; positivity) (exp_pos _).le
              have h2 := mul_le_mul h1 (Real.exp_le_exp.mpr hCm_l) (exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
          _ = exp ((α₀ / 16) * lv.L + (α₀ / 16) * lv.L + (α₀ / 16) * lv.L + (-α₀ * lv.L / 2)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ ≤ exp (-α₀ * lv.L / 4) := Real.exp_le_exp.mpr (by linarith [mul_pos hα₀ hL_pos])
      linarith
    have hp3 : lv.T * exp (-c₁ * lv.L + Cm * lv.l) ≤ (1 / 8) * R := by
      have h8 : (8 : ℝ) ≤ exp ((α₀ / 16) * lv.L) := (by linarith : (8 : ℝ) ≤ 8 * (Cr + 1)).trans h8Cr
      have hle : 8 * (lv.T * exp (-c₁ * lv.L + Cm * lv.l)) ≤ R := by
        calc 8 * (lv.T * exp (-c₁ * lv.L + Cm * lv.l))
            = 8 * lv.T * exp (-c₁ * lv.L + Cm * lv.l) := by ring
          _ ≤ exp ((α₀ / 16) * lv.L) * exp ((α₀ / 16) * lv.L) *
                exp (-4 * α₀ * lv.L + (α₀ / 16) * lv.L) := by
              have h1 := mul_le_mul h8 hT_exp (by show 0 ≤ L1 ^ 12; positivity) (exp_pos _).le
              have h2 : -c₁ * lv.L + Cm * lv.l ≤ -4 * α₀ * lv.L + (α₀ / 16) * lv.L := by
                have : 4 * α₀ * lv.L ≤ c₁ * lv.L := mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
                linarith
              exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (exp_pos _).le (by positivity)
          _ = exp ((α₀ / 16) * lv.L + (α₀ / 16) * lv.L + (-4 * α₀ * lv.L + (α₀ / 16) * lv.L)) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ exp (-α₀ * lv.L / 4) := Real.exp_le_exp.mpr (by linarith [mul_pos hα₀ hL_pos])
      linarith
    have hsum : exp (-α₀ * lv.L / 2 + Cm * lv.l) +
          lv.T * (Cr * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l)) ≤ (3 / 8) * R := by
      have hdist : lv.T * (Cr * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l)) =
          lv.T * (Cr * exp (Cm * lv.l) * R ^ 2) + lv.T * exp (-c₁ * lv.L + Cm * lv.l) := by ring
      linarith
    have hsum_nn : 0 ≤ exp (-α₀ * lv.L / 2 + Cm * lv.l) +
          lv.T * (Cr * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l)) := by
      have hT_nn : 0 ≤ lv.T := by show 0 ≤ L1 ^ 12; positivity
      positivity
    calc (exp (-α₀ * lv.L / 2 + Cm * lv.l) +
            lv.T * (Cr * exp (Cm * lv.l) * R ^ 2 + exp (-c₁ * lv.L + Cm * lv.l))) * exp (1 / 4 : ℝ)
        ≤ ((3 / 8) * R) * exp (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hsum (exp_pos _).le
      _ < ((3 / 8) * R) * 2 := mul_lt_mul_of_pos_left hexp14 (by positivity)
      _ = (3 / 4) * R := by ring
      _ < R := by linarith
  · -- Second: `exp (Cm * lv.l) * R ≤ exp (-(α₀ / 8) * lv.L)`
    dsimp [R]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_pos hα₀ hL_pos])

private lemma passive_alg {Q610 M' L l T a : ℝ} {i : ℕ}
    (hpre_le : (Q610 * L ^ 4 * exp (a * l)) ^ i * (T * exp (1 / 4 : ℝ)) ≤ exp (M' / 2)) :
    (Q610 * L ^ 4 * exp (a * l)) ^ i * (T * exp (-M') * exp (1 / 4 : ℝ)) ≤ exp (-M' / 2) := by
  calc (Q610 * L ^ 4 * exp (a * l)) ^ i * (T * exp (-M') * exp (1 / 4 : ℝ))
      = ((Q610 * L ^ 4 * exp (a * l)) ^ i * (T * exp (1 / 4 : ℝ))) * exp (-M') := by ring
    _ ≤ exp (M' / 2) * exp (-M') := mul_le_mul_of_nonneg_right hpre_le (exp_pos _).le
    _ = exp (-M' / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **Passive linear Grönwall & weight conversion (`(e:passive)`, `sqg.tex` lines 2504–2508):**
For any fixed order `i` and `K : OldConsts`, converting the passive Grönwall bound back by
`(Q⁶¹⁰ L⁴ exp (2 |K.C| l)) ^ i` gives `≤ exp (-calM' / 2)` for large `L`! -/
lemma passive_gronwall_close (K : OldConsts) (i : ℕ) :
    ∃ L₀ : ℝ, ∀ (L1 : ℝ) (j : ℕ), 1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j →
      let lv := level L1 j
      ∀ Q610 M' : ℝ, Q610 = lv.Q ^ 610 → M' = lv.Q ^ 10001 →
        (Q610 * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ i *
          (lv.T * exp (-M') * exp (1 / 4 : ℝ)) ≤ exp (-M' / 2) := by
  let Ctot : ℝ := 610 * (i : ℝ) + 4 * (i : ℝ) + 12 + 2 * |K.C| * (i : ℝ) + 2
  refine ⟨exp (max 10 Ctot), fun L1 j h1 hj hL => ?_⟩
  intro lv Q610 M' hQ610 hM'
  have hLpos : 0 < lv.L := Params.L_pos L1 j h1
  have hQ1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ3_le : lv.Q ^ 3 ≤ M' := by
    rw [hM']; exact pow_le_pow_nat lv.Q hQ1 3 10001 (by norm_num)
  have hq : exp ((610 : ℝ) * log lv.Q) = Q610 := by
    rw [hQ610]; simpa using exp_nat_mul_log lv.Q hQpos 610
  clear hQ610 hM'
  have hlogL : max 10 Ctot ≤ log lv.L := by
    have := Real.log_le_log (exp_pos _) hL
    rwa [log_exp] at this
  have hlogL_10 : 10 ≤ log lv.L := (le_max_left _ _).trans hlogL
  have hlogL_C : Ctot ≤ log lv.L := (le_max_right _ _).trans hlogL
  have hQ_ge_L : lv.L ≤ lv.Q := by
    show lv.L ≤ exp (log lv.L ^ 2)
    calc lv.L = exp (log lv.L) := (Real.exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := Real.exp_le_exp.mpr (by nlinarith only [hlogL_10])
  have hQ_ge_C : Ctot ≤ lv.Q :=
    hlogL_C.trans ((Real.log_le_self hLpos.le).trans hQ_ge_L)
  have hQ_ge_10 : 10 ≤ lv.Q :=
    hlogL_10.trans ((Real.log_le_self hLpos.le).trans hQ_ge_L)
  have hl_le_L : lv.l ≤ lv.L := by
    have hlog_le : log lv.l ≤ log lv.L := by
      rw [show lv.L = Params.L L1 j from rfl, show lv.l = Params.L L1 (j - 1) from rfl,
        Params.log_L_pred L1 j h1 hj]
      have : 0 ≤ log (Params.L L1 (j - 1)) := Real.log_nonneg (Params.one_le_L L1 (j - 1) h1)
      linarith only [this]
    exact (Real.log_le_log_iff (Params.L_pos L1 (j - 1) h1) hLpos).mp hlog_le
  have hT_le : lv.T ≤ lv.L ^ 12 := by
    show L1 ^ 12 ≤ (Params.L L1 j) ^ 12
    exact pow_le_pow_left₀ (by linarith only [h1]) (Params.L1_le_L L1 j h1 (by omega)) 12
  have hpre_le : (Q610 * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ i * (lv.T * exp (1 / 4 : ℝ)) ≤
      exp (M' / 2) := by
    have hlogQ_le : log lv.Q ≤ lv.Q := Real.log_le_self hQpos.le
    have hlogL_le : log lv.L ≤ lv.Q := (Real.log_le_self hLpos.le).trans hQ_ge_L
    have hl_le_Q : lv.l ≤ lv.Q := hl_le_L.trans hQ_ge_L
    have h1_eq : Q610 * lv.L ^ 4 * exp (2 * |K.C| * lv.l) =
        exp (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l) := by
      rw [Real.exp_add, Real.exp_add, hq]
      have hl4 : exp ((4 : ℝ) * log lv.L) = lv.L ^ 4 := by
        simpa using exp_nat_mul_log lv.L hLpos 4
      rw [hl4]
    have h2 : (Q610 * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ i =
        exp ((i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l)) := by
      rw [h1_eq, ← Real.exp_natCast_mul]
    have h3 : lv.T ≤ exp (12 * log lv.L) := by
      have : exp ((12 : ℝ) * log lv.L) = lv.L ^ 12 := by
        simpa using exp_nat_mul_log lv.L hLpos 12
      rw [this]; exact hT_le
    have hexp_bound : (i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l) +
        (12 * log lv.L + 1 / 4) ≤ M' / 2 := by
      have hlin : (i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l) +
          (12 * log lv.L + 1 / 4) ≤ Ctot * lv.Q := by
        have hA : 610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l ≤
            (610 + 4 + 2 * |K.C|) * lv.Q := by
          have : 2 * |K.C| * lv.l ≤ 2 * |K.C| * lv.Q := mul_le_mul_of_nonneg_left hl_le_Q (by positivity)
          linarith
        have hB : (i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l) ≤
            (i : ℝ) * ((610 + 4 + 2 * |K.C|) * lv.Q) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg i)
        dsimp [Ctot]
        nlinarith
      have hQ2_half : Ctot * lv.Q ≤ lv.Q ^ 3 / 2 := by
        have h1 : Ctot * lv.Q ≤ lv.Q * lv.Q := mul_le_mul_of_nonneg_right hQ_ge_C hQpos.le
        have h2 : 2 * (lv.Q * lv.Q) ≤ lv.Q ^ 3 := by
          calc 2 * (lv.Q * lv.Q) ≤ lv.Q * (lv.Q * lv.Q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = lv.Q ^ 3 := by ring
        linarith
      linarith
    calc (Q610 * lv.L ^ 4 * exp (2 * |K.C| * lv.l)) ^ i * (lv.T * exp (1 / 4 : ℝ))
        ≤ exp ((i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l)) *
            (exp (12 * log lv.L) * exp (1 / 4 : ℝ)) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (exp_pos _).le) (exp_pos _).le
      _ = exp ((i : ℝ) * (610 * log lv.Q + 4 * log lv.L + 2 * |K.C| * lv.l) + (12 * log lv.L + 1 / 4)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ exp (M' / 2) := Real.exp_le_exp.mpr hexp_bound
  exact passive_alg hpre_le

end SQG.FinishAux
