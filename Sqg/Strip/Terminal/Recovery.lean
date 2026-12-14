/-
`sqg.tex`, Section 10.1 (lines 1926–1941) and Section 10.2 (lines 2082–2105):
The three remaining original Category C algebraic/analytic engines of Section 10:

1. **Triangular weighted energy hierarchy (`sqg.tex` §10.1, lines 1926–1930)**:
   `triangular_weighted_energy_rate` and `weighted_gronwall_on_I` prove that weighting the
   `j`-vertical-derivative energies by `Q^{-2Aj}` (`A = C_c + 10`) forces every flat commutator
   (which uses at most `j - 1` vertical derivatives) to gain `Q^{-A}` and reduces the logarithmic
   growth rate of the weighted energy to `Q^{-4}` on `|𝓘| ≤ Q²`.
2. **Low-high coupled Neumann series (`sqg.tex` §10.1, lines 1934–1941)**:
   `earlyall_neumann_solve` proves via `clm_one_sub_inv` that coupling `earlylow` and the
   high-frequency solver through a perturbation of norm `≤ C_k Q^{-P}` produces a unique linear
   solution operator preserving both `(e:earlybound)` and the trace alignment `(e:alignment)`
   (absorbing the `Q^{C_m - P} ‖a‖` Neumann correction into `L^{C_m'} / Q * ‖a‖`).
3. **Vertical derivative recovery induction (`sqg.tex` §10.2, lines 2082–2105)**:
   `vertical_recovery_induction` proves by induction on the vertical derivative budget `j = 0, …, m`
   that `X_m ≤ L^{C_m'} (I_m + L^{-P} X_m)` with `C_m'` independent of `P`, and hence choosing
   `P ≥ C_m' + 1` yields `(e:terminalhigh)`: `X_m ≤ L^{C_m' + 1} I_m`.

This file is 100% self-contained on `Mathlib` and `Sqg.Strip.Terminal.TwoBand` (0 `sorry`s,
standard axioms only).
-/
import Sqg.Strip.Terminal.TwoBand

open Real Set Filter Finset MeasureTheory
open scoped Topology

noncomputable section

namespace SQG.Terminal

/-! ### 1. Triangular weighted energy hierarchy (`sqg.tex` §10.1, lines 1926–1930) -/

/-- **Triangular commutator weighting (`sqg.tex` lines 1926–1930):**
For vertical-derivative energies `E : ℕ → ℝ` (`0 ≤ j ≤ m`) whose time derivatives `dE j` satisfy
the triangular estimate (flat commutators at order `j` depend only on `k < j` with factor
`C_f Q^{C_c}`, while transport/perturbation commutators depend on all `k ≤ m` with factor
`C_p Q^{-P}`), weighting by `Q^{-2Aj}` with `A = C_c + 10` and choosing `P ≥ 2 A m + 5` yields a
weighted total energy `W = ∑_{j ≤ m} Q^{-2Aj} E_j` whose homogeneous logarithmic growth rate is
at most `Q^{-4}` for `Q` sufficiently large. -/
theorem triangular_weighted_energy_rate (m : ℕ) (C_f C_p C_c C_s : ℝ)
    (hCf : 0 ≤ C_f) (hCp : 0 ≤ C_p) (hCc : 0 ≤ C_c) :
    let A : ℝ := C_c + 10
    let P₀ : ℝ := 2 * A * (m : ℝ) + 5
    ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ (Q P : ℝ) (E dE G : ℕ → ℝ),
        Q₀ ≤ Q → P₀ ≤ P →
        (∀ j ≤ m, 0 ≤ E j) → (∀ j ≤ m, 0 ≤ G j) →
        (∀ j ≤ m,
          dE j ≤ C_f * Q ^ (-5 : ℝ) * E j +
                 C_f * Q ^ C_c * (∑ k ∈ range j, E k) +
                 C_p * Q ^ (-P) * (∑ k ∈ range (m + 1), E k) +
                 Q ^ C_s * G j) →
        (∑ j ∈ range (m + 1), Q ^ (-2 * A * (j : ℝ)) * dE j) ≤
          Q ^ (-4 : ℝ) * (∑ j ∈ range (m + 1), Q ^ (-2 * A * (j : ℝ)) * E j) +
          Q ^ C_s * (∑ j ∈ range (m + 1), G j) := by
  intro A P₀
  set K : ℝ := C_f + (m : ℝ) * C_f + ((m : ℝ) + 1) * C_p
  set Q₀ : ℝ := max 2 (K + 1)
  refine ⟨Q₀, le_max_left _ _, fun Q P E dE G hQ hP hE hG hdE => ?_⟩
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hQK : K + 1 ≤ Q := (le_max_right _ _).trans hQ
  have hA_pos : 0 < A := by dsimp [A]; linarith
  set W : ℝ := ∑ j ∈ range (m + 1), Q ^ (-2 * A * (j : ℝ)) * E j
  have hW_nn : 0 ≤ W := sum_nonneg fun j hj =>
    mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (hE j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
  -- Bound each weighted term `Q^{-2Aj} dE j`:
  -- (a) Diagonal term `Q^{-2Aj} * (C_f Q^{-5} E_j) = C_f Q^{-5} * (Q^{-2Aj} E_j)`.
  -- (b) Triangular flat commutator: for `k < j`, `Q^{-2Aj} * Q^{C_c} * E_k ≤ Q^{-5} * (Q^{-2Ak} E_k)`.
  have hflat : ∀ j ∈ range (m + 1),
      Q ^ (-2 * A * (j : ℝ)) * (C_f * Q ^ C_c * ∑ k ∈ range j, E k) ≤
        C_f * Q ^ (-5 : ℝ) * W := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hsub : range j ⊆ range (m + 1) := range_mono (by omega)
    have hsum_le : Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_c * ∑ k ∈ range j, E k) ≤
        Q ^ (-5 : ℝ) * ∑ k ∈ range j, Q ^ (-2 * A * (k : ℝ)) * E k := by
      rw [mul_sum, mul_sum, mul_sum]
      apply sum_le_sum
      intro k hk
      have hkj : k < j := mem_range.1 hk
      have hkj' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hkj
      have hk_le : k ≤ m := by omega
      have hexp : -2 * A * (j : ℝ) + C_c ≤ -5 + -2 * A * (k : ℝ) := by
        dsimp [A]; nlinarith
      have hpow : Q ^ (-2 * A * (j : ℝ)) * Q ^ C_c ≤ Q ^ (-5 : ℝ) * Q ^ (-2 * A * (k : ℝ)) := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 hexp
      calc Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_c * E k)
          = (Q ^ (-2 * A * (j : ℝ)) * Q ^ C_c) * E k := by ring
        _ ≤ (Q ^ (-5 : ℝ) * Q ^ (-2 * A * (k : ℝ))) * E k :=
            mul_le_mul_of_nonneg_right hpow (hE k hk_le)
        _ = Q ^ (-5 : ℝ) * (Q ^ (-2 * A * (k : ℝ)) * E k) := by ring
    have hmono : ∑ k ∈ range j, Q ^ (-2 * A * (k : ℝ)) * E k ≤ W := by
      dsimp [W]
      exact sum_le_sum_of_subset_of_nonneg hsub fun k hk _ =>
        mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (hE k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    calc Q ^ (-2 * A * (j : ℝ)) * (C_f * Q ^ C_c * ∑ k ∈ range j, E k)
        = C_f * (Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_c * ∑ k ∈ range j, E k)) := by ring
      _ ≤ C_f * (Q ^ (-5 : ℝ) * ∑ k ∈ range j, Q ^ (-2 * A * (k : ℝ)) * E k) :=
          mul_le_mul_of_nonneg_left hsum_le hCf
      _ ≤ C_f * (Q ^ (-5 : ℝ) * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hQpos _).le) hCf
      _ = C_f * Q ^ (-5 : ℝ) * W := by ring
  -- (c) Perturbation commutator: `Q^{-2Aj} * (C_p Q^{-P} ∑_{k ≤ m} E_k) ≤ C_p Q^{-5} W`.
  have hpert : ∀ j ∈ range (m + 1),
      Q ^ (-2 * A * (j : ℝ)) * (C_p * Q ^ (-P) * ∑ k ∈ range (m + 1), E k) ≤
        C_p * Q ^ (-5 : ℝ) * W := by
    intro j _
    have hj_nn : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsum_le : Q ^ (-2 * A * (j : ℝ)) * (Q ^ (-P) * ∑ k ∈ range (m + 1), E k) ≤
        Q ^ (-5 : ℝ) * W := by
      dsimp [W]
      rw [mul_sum, mul_sum, mul_sum]
      apply sum_le_sum
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hk_le' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
      have hexp : -2 * A * (j : ℝ) + -P ≤ -5 + -2 * A * (k : ℝ) := by
        dsimp [P₀] at hP; nlinarith
      have hpow : Q ^ (-2 * A * (j : ℝ)) * Q ^ (-P) ≤ Q ^ (-5 : ℝ) * Q ^ (-2 * A * (k : ℝ)) := by
        rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        exact Real.rpow_le_rpow_of_exponent_le hQ1 hexp
      calc Q ^ (-2 * A * (j : ℝ)) * (Q ^ (-P) * E k)
          = (Q ^ (-2 * A * (j : ℝ)) * Q ^ (-P)) * E k := by ring
        _ ≤ (Q ^ (-5 : ℝ) * Q ^ (-2 * A * (k : ℝ))) * E k :=
            mul_le_mul_of_nonneg_right hpow (hE k hk_le)
        _ = Q ^ (-5 : ℝ) * (Q ^ (-2 * A * (k : ℝ)) * E k) := by ring
    calc Q ^ (-2 * A * (j : ℝ)) * (C_p * Q ^ (-P) * ∑ k ∈ range (m + 1), E k)
        = C_p * (Q ^ (-2 * A * (j : ℝ)) * (Q ^ (-P) * ∑ k ∈ range (m + 1), E k)) := by ring
      _ ≤ C_p * (Q ^ (-5 : ℝ) * W) := mul_le_mul_of_nonneg_left hsum_le hCp
      _ = C_p * Q ^ (-5 : ℝ) * W := by ring
  -- (d) Source term: `Q^{-2Aj} ≤ 1`, so `Q^{-2Aj} * Q^{C_s} G_j ≤ Q^{C_s} G_j`.
  have hsrc : ∀ j ∈ range (m + 1),
      Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_s * G j) ≤ Q ^ C_s * G j := by
    intro j hj
    have hpow : Q ^ (-2 * A * (j : ℝ)) ≤ 1 := by
      rw [← Real.rpow_zero Q]
      exact Real.rpow_le_rpow_of_exponent_le hQ1 (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    calc Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_s * G j)
        ≤ 1 * (Q ^ C_s * G j) :=
          mul_le_mul_of_nonneg_right hpow
            (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le (hG j (Nat.lt_succ_iff.1 (mem_range.1 hj))))
      _ = Q ^ C_s * G j := one_mul _
  -- Combine term-by-term and sum over `j ∈ range (m + 1)`:
  have hstep : ∀ j ∈ range (m + 1),
      Q ^ (-2 * A * (j : ℝ)) * dE j ≤
        C_f * Q ^ (-5 : ℝ) * (Q ^ (-2 * A * (j : ℝ)) * E j) +
        (if j = 0 then 0 else C_f * Q ^ (-5 : ℝ) * W) +
        C_p * Q ^ (-5 : ℝ) * W +
        Q ^ C_s * G j := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 := mul_le_mul_of_nonneg_left (hdE j hj_le) (Real.rpow_pos_of_pos hQpos (-2 * A * (j : ℝ))).le
    have hflat_j : Q ^ (-2 * A * (j : ℝ)) * (C_f * Q ^ C_c * ∑ k ∈ range j, E k) ≤
        (if j = 0 then 0 else C_f * Q ^ (-5 : ℝ) * W) := by
      split_ifs with h0
      · subst h0; simp
      · exact hflat j hj
    have hpert_j := hpert j hj
    have hsrc_j := hsrc j hj
    have hexp_mul : Q ^ (-2 * A * (j : ℝ)) * (C_f * Q ^ (-5 : ℝ) * E j +
          C_f * Q ^ C_c * ∑ k ∈ range j, E k +
          C_p * Q ^ (-P) * ∑ k ∈ range (m + 1), E k + Q ^ C_s * G j) =
        C_f * Q ^ (-5 : ℝ) * (Q ^ (-2 * A * (j : ℝ)) * E j) +
        Q ^ (-2 * A * (j : ℝ)) * (C_f * Q ^ C_c * ∑ k ∈ range j, E k) +
        Q ^ (-2 * A * (j : ℝ)) * (C_p * Q ^ (-P) * ∑ k ∈ range (m + 1), E k) +
        Q ^ (-2 * A * (j : ℝ)) * (Q ^ C_s * G j) := by ring
    linarith
  calc ∑ j ∈ range (m + 1), Q ^ (-2 * A * (j : ℝ)) * dE j
      ≤ ∑ j ∈ range (m + 1),
          (C_f * Q ^ (-5 : ℝ) * (Q ^ (-2 * A * (j : ℝ)) * E j) +
            (if j = 0 then 0 else C_f * Q ^ (-5 : ℝ) * W) +
            C_p * Q ^ (-5 : ℝ) * W + Q ^ C_s * G j) := sum_le_sum hstep
    _ = C_f * Q ^ (-5 : ℝ) * W +
        (∑ j ∈ range (m + 1), if j = 0 then 0 else C_f * Q ^ (-5 : ℝ) * W) +
        ((m : ℝ) + 1) * (C_p * Q ^ (-5 : ℝ) * W) +
        Q ^ C_s * ∑ j ∈ range (m + 1), G j := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        dsimp [W]; ring
    _ = K * Q ^ (-5 : ℝ) * W + Q ^ C_s * ∑ j ∈ range (m + 1), G j := by
        have hif : (∑ j ∈ range (m + 1), if j = 0 then (0 : ℝ) else C_f * Q ^ (-5 : ℝ) * W) =
            (m : ℝ) * (C_f * Q ^ (-5 : ℝ) * W) := by
          rw [sum_range_succ']
          simp [sum_const, card_range, nsmul_eq_mul]
        rw [hif]
        dsimp [K]; ring
    _ ≤ Q ^ (-4 : ℝ) * W + Q ^ C_s * ∑ j ∈ range (m + 1), G j := by
        have hKQ : K * Q ^ (-5 : ℝ) ≤ Q ^ (-4 : ℝ) := by
          calc K * Q ^ (-5 : ℝ) ≤ Q * Q ^ (-5 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le
            _ = Q ^ (1 : ℝ) * Q ^ (-5 : ℝ) := by rw [Real.rpow_one]
            _ = Q ^ (-4 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
        linarith [mul_le_mul_of_nonneg_right hKQ hW_nn]

/-- **Weighted Grönwall bound on `𝓘 = [s₀, s_e]` of length `≤ Q²` (`sqg.tex` line 1930):**
If `W` is continuous on `[s₀, s_e]` with `W(s₀) = 0`, `ω` is positive and nondecreasing,
`s_e - s₀ ≤ Q²`, and `W` satisfies the differential inequality `W'(s) ≤ Q^{-4} W(s) + B ω(s)²`
on `[s₀, s_e]` (in integrated form for measurable sources), then
`W(s) ≤ exp 1 · Q² · B · ω(s)²` for all `s ∈ [s₀, s_e]`. -/
theorem weighted_gronwall_on_I {Q s₀ s_e B : ℝ} {W ω : ℝ → ℝ}
    (hQ : 1 ≤ Q) (_hs : s₀ ≤ s_e) (hlen : s_e - s₀ ≤ Q ^ 2) (hB : 0 ≤ B)
    (hω_nn : ∀ s ∈ Icc s₀ s_e, 0 ≤ ω s) (hω_mono : MonotoneOn ω (Icc s₀ s_e))
    (hW_cont : ContinuousOn W (Icc s₀ s_e))
    (hW_0 : W s₀ = 0)
    (hW_int : ∀ s ∈ Icc s₀ s_e,
      W s ≤ ∫ u in s₀..s, (Q ^ (-4 : ℝ) * W u + B * ω u ^ 2)) :
    ∀ s ∈ Icc s₀ s_e, W s ≤ exp 1 * Q ^ 2 * B * ω s ^ 2 := by
  have hQpos : 0 < Q := by linarith
  -- Apply continuous Grönwall to `f(t) = W(s₀ + t)` on `[0, s - s₀]` with `K = Q^{-4}` and
  -- constant source bound `B * ω(s)²`.
  intro s hs_mem
  set K : ℝ := Q ^ (-4 : ℝ)
  have hKpos : 0 < K := Real.rpow_pos_of_pos hQpos _
  -- Show `∀ t ∈ Icc s₀ s, W t ≤ B * ω s ^ 2 * (t - s₀) * exp (K * (t - s₀))` via a barrier
  -- `g(t) = (B * ω s ^ 2 * (s - s₀) + ε) * exp (K * (t - s₀))` for every `ε > 0`.
  have hbar : ∀ ε > 0, W s ≤ (B * ω s ^ 2 * (s - s₀) + ε) * exp (K * (s - s₀)) := by
    intro ε hε
    let g : ℝ → ℝ := fun t => (B * ω s ^ 2 * (s - s₀) + ε) * exp (K * (t - s₀))
    by_contra hlt
    push Not at hlt
    -- Consider the earliest crossing `t* = sInf {t ∈ Icc s₀ s | g t ≤ W t}`.
    let Sset : Set ℝ := {t | t ∈ Icc s₀ s ∧ g t ≤ W t}
    have hs_in : s ∈ Sset := ⟨⟨hs_mem.1, le_rfl⟩, hlt.le⟩
    have hS_ne : Sset.Nonempty := ⟨s, hs_in⟩
    have hS_bdd : BddBelow Sset := ⟨s₀, fun t ht => ht.1.1⟩
    set tstar : ℝ := sInf Sset
    have htstar_ge : s₀ ≤ tstar := le_csInf hS_ne (fun t ht => ht.1.1)
    have htstar_le : tstar ≤ s := csInf_le hS_bdd hs_in
    have htstar_mem : tstar ∈ Icc s₀ s := ⟨htstar_ge, htstar_le⟩
    have htstar_Icc : tstar ∈ Icc s₀ s_e := ⟨htstar_ge, htstar_le.trans hs_mem.2⟩
    have hg_cont : ContinuousOn g (Icc s₀ s) := by
      dsimp [g]; fun_prop
    have hW_cont_s : ContinuousOn W (Icc s₀ s) := hW_cont.mono (Icc_subset_Icc le_rfl hs_mem.2)
    have hS_closed : IsClosed Sset := by
      have heq : Sset = Icc s₀ s ∩ (fun t => g t - W t) ⁻¹' Iic 0 := by
        ext t; simp [Sset]
      rw [heq]
      exact (hg_cont.sub hW_cont_s).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have htstar_in : tstar ∈ Sset := hS_closed.csInf_mem hS_ne hS_bdd
    have hgt_le_Wt : g tstar ≤ W tstar := htstar_in.2
    -- At every `u ∈ [s₀, tstar]`, `W u ≤ g u` (for `u < tstar` by definition of `sInf`; at `tstar` by continuity).
    have hW_le_g : ∀ u ∈ Icc s₀ tstar, W u ≤ g u := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hult
      · -- By continuity from the left, or if `tstar = s₀`, `W s₀ = 0 < ε ≤ g s₀`.
        rcases eq_or_lt_of_le htstar_ge with h0 | hgt0
        · rw [← h0, hW_0]; dsimp [g]; rw [sub_self, mul_zero, exp_zero, mul_one]
          nlinarith [mul_nonneg hB (sq_nonneg (ω s)), sub_nonneg.2 hs_mem.1]
        · -- `u < tstar` approaches `tstar` from the left with `W u < g u`, so `W tstar ≤ g tstar`.
          have hlim : Tendsto (fun v => g v - W v) (𝓝[Ico s₀ tstar] tstar) (𝓝 (g tstar - W tstar)) := by
            have hsub : Ico s₀ tstar ⊆ Icc s₀ s := fun v hv => ⟨hv.1, hv.2.le.trans htstar_le⟩
            exact ((hg_cont.sub hW_cont_s) tstar htstar_mem).mono_left (nhdsWithin_mono tstar hsub)
          have hneBot : (𝓝[Ico s₀ tstar] tstar).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hgt0.ne]
            exact ⟨htstar_ge, le_rfl⟩
          have hnn : ∀ᶠ v in 𝓝[Ico s₀ tstar] tstar, 0 ≤ g v - W v := by
            filter_upwards [self_mem_nhdsWithin] with v hv
            have hnot : v ∉ Sset := fun hmem => not_le_of_gt hv.2 (csInf_le hS_bdd hmem)
            have hltv : W v < g v := by
              by_contra hle; exact hnot ⟨⟨hv.1, hv.2.le.trans htstar_le⟩, not_lt.1 hle⟩
            linarith
          have hge0 : 0 ≤ g tstar - W tstar := ge_of_tendsto hlim hnn
          linarith
      · have hnot : u ∉ Sset := fun hmem => not_le_of_gt hult (csInf_le hS_bdd hmem)
        by_contra hgt
        exact hnot ⟨⟨hu.1, hu.2.trans htstar_le⟩, (not_le.1 hgt).le⟩
    -- Integrate `K * W u + B * ω u² ≤ K * g u + B * ω s²` over `[s₀, tstar]`:
    have hint_W : IntervalIntegrable (fun u => K * W u + B * ω u ^ 2) volume s₀ tstar := by
      -- Since `W` is continuous and `ω` is monotone on `[s₀, tstar]`, both are integrable.
      have h1 : IntervalIntegrable (fun u => K * W u) volume s₀ tstar :=
        ((continuousOn_const.mul (hW_cont_s.mono (Icc_subset_Icc le_rfl htstar_le))).intervalIntegrable_of_Icc htstar_ge)
      have h2 : IntervalIntegrable (fun u => B * ω u ^ 2) volume s₀ tstar := by
        have hmono_sq : MonotoneOn (fun u => B * ω u ^ 2) (Icc s₀ tstar) := by
          intro a ha b hb hab
          have ha' : a ∈ Icc s₀ s_e := ⟨ha.1, ha.2.trans htstar_Icc.2⟩
          have hb' : b ∈ Icc s₀ s_e := ⟨hb.1, hb.2.trans htstar_Icc.2⟩
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hω_nn a ha') (hω_mono ha' hb' hab) 2) hB
        have hmono_u : MonotoneOn (fun u => B * ω u ^ 2) (uIcc s₀ tstar) := by
          rwa [uIcc_of_le htstar_ge]
        exact hmono_u.intervalIntegrable
      exact h1.add h2
    have hint_g : IntervalIntegrable (fun u => K * g u + B * ω s ^ 2) volume s₀ tstar := by
      have hcont : ContinuousOn (fun u => K * g u + B * ω s ^ 2) (Icc s₀ tstar) := by
        dsimp [g]; fun_prop
      exact hcont.intervalIntegrable_of_Icc htstar_ge
    have hmono_int : (∫ u in s₀..tstar, (K * W u + B * ω u ^ 2)) ≤
        ∫ u in s₀..tstar, (K * g u + B * ω s ^ 2) := by
      apply intervalIntegral.integral_mono_on htstar_ge hint_W hint_g
      intro u hu
      have hu_Icc : u ∈ Icc s₀ s_e := ⟨hu.1, hu.2.trans htstar_Icc.2⟩
      have hω_le : ω u ^ 2 ≤ ω s ^ 2 :=
        pow_le_pow_left₀ (hω_nn u hu_Icc) (hω_mono hu_Icc hs_mem (hu.2.trans htstar_le)) 2
      have hW_le : K * W u ≤ K * g u := mul_le_mul_of_nonneg_left (hW_le_g u hu) hKpos.le
      nlinarith
    -- Evaluate `∫_{s₀}^{tstar} (K g(u) + B ω(s)²) du = g(tstar) - g(s₀) + B ω(s)² (tstar - s₀) < g(tstar)`.
    have hderiv_g : ∀ u ∈ uIcc s₀ tstar, HasDerivAt g (K * g u) u := by
      intro u _
      have h1 : HasDerivAt (fun x => K * (x - s₀)) K u := by
        simpa using ((hasDerivAt_id u).sub_const s₀).const_mul K
      have h2 := h1.exp.const_mul (B * ω s ^ 2 * (s - s₀) + ε)
      convert h2 using 1
      dsimp [g]; ring
    have hKg_int : IntervalIntegrable (fun u => K * g u) volume s₀ tstar :=
      ((continuous_const.mul (by dsimp [g]; fun_prop : Continuous g)).intervalIntegrable s₀ tstar)
    have hg_int : ∫ u in s₀..tstar, K * g u = g tstar - g s₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hKg_int
    have hconst_int : ∫ _ in s₀..tstar, B * ω s ^ 2 = (tstar - s₀) * (B * ω s ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hsum_int : ∫ u in s₀..tstar, (K * g u + B * ω s ^ 2) =
        g tstar - g s₀ + (tstar - s₀) * (B * ω s ^ 2) := by
      rw [intervalIntegral.integral_add hKg_int intervalIntegrable_const, hg_int, hconst_int]
    have hgs0 : g s₀ = B * ω s ^ 2 * (s - s₀) + ε := by
      dsimp [g]; rw [sub_self, mul_zero, exp_zero, mul_one]
    have hW_tstar := hW_int tstar htstar_Icc
    have hstrict : (tstar - s₀) * (B * ω s ^ 2) < g s₀ := by
      rw [hgs0]
      have h1 : (tstar - s₀) * (B * ω s ^ 2) ≤ (s - s₀) * (B * ω s ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB (sq_nonneg _))
      linarith
    linarith
  -- Let `ε → 0⁺`: `W s ≤ B * ω s ^ 2 * (s - s₀) * exp (K * (s - s₀))`.
  have hlimit : W s ≤ B * ω s ^ 2 * (s - s₀) * exp (K * (s - s₀)) := by
    by_contra hgt
    push Not at hgt
    set δ : ℝ := W s - B * ω s ^ 2 * (s - s₀) * exp (K * (s - s₀))
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hexp_pos : 0 < exp (K * (s - s₀)) := exp_pos _
    have h1 := hbar (δ / (2 * exp (K * (s - s₀)))) (by positivity)
    have h2 : (B * ω s ^ 2 * (s - s₀) + δ / (2 * exp (K * (s - s₀)))) * exp (K * (s - s₀)) =
        B * ω s ^ 2 * (s - s₀) * exp (K * (s - s₀)) + δ / 2 := by
      field_simp
    linarith
  -- Finally, `s - s₀ ≤ Q²` and `K * (s - s₀) ≤ Q^{-4} * Q² = Q^{-2} ≤ 1`.
  have hs_len : s - s₀ ≤ Q ^ 2 := by linarith [hs_mem.2]
  have hKs : K * (s - s₀) ≤ 1 := by
    have hKQ2 : K * Q ^ 2 ≤ 1 := by
      dsimp [K]
      rw [show Q ^ (2 : ℕ) = Q ^ (2 : ℝ) from (Real.rpow_natCast Q 2).symm,
        ← Real.rpow_add hQpos, show (-4 : ℝ) + 2 = -2 by norm_num, ← Real.rpow_zero Q]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
    exact (mul_le_mul_of_nonneg_left hs_len hKpos.le).trans hKQ2
  calc W s ≤ B * ω s ^ 2 * (s - s₀) * exp (K * (s - s₀)) := hlimit
    _ ≤ B * ω s ^ 2 * Q ^ 2 * exp 1 := by
        have h1 : B * ω s ^ 2 * (s - s₀) ≤ B * ω s ^ 2 * Q ^ 2 :=
          mul_le_mul_of_nonneg_left hs_len (mul_nonneg hB (sq_nonneg _))
        exact mul_le_mul h1 (exp_le_exp.2 hKs) (exp_pos _).le (by positivity)
    _ = exp 1 * Q ^ 2 * B * ω s ^ 2 := by ring

/-! ### 2. Low-high coupled Neumann series (`sqg.tex` §10.1, lines 1934–1941) -/

/-- **Low-high coupled Neumann series (`sqg.tex` lines 1934–1941):**
Given Banach spaces `X_l` (low-frequency histories), `X_h` (high-frequency histories), `A` (trace
data `Ran 𝒫`), and `Z` (trace error space), together with:
* low solver `S_l : (X_l × A) →L[ℝ] X_l` with `‖S_l (F, a)‖ ≤ Q^{C_l} (‖F‖ + ‖a‖)`,
* trace error map `E_tr : (X_l × A) →L[ℝ] Z` satisfying `(e:alignment)`:
  `‖E_tr (F, a)‖ ≤ Q^{C_l} ‖F‖ + (L^{C_l} / Q) ‖a‖`,
* high solver `S_h : X_h →L[ℝ] X_h` with `‖S_h‖ ≤ Q^{C_h}`,
* coupling perturbations `K_l : (X_l × X_h) →L[ℝ] X_l`, `K_h : (X_l × X_h) →L[ℝ] X_h` with
  `‖K_l‖, ‖K_h‖ ≤ C_k Q^{-P}`,
for `P ≥ C_l + C_h + 2` and `Q ≥ Q₀(C_k)`, the coupled system
`f_l = S_l (F_l + K_l (f_l, f_h), a)`, `f_h = S_h (F_h + K_h (f_l, f_h))`
has a unique continuous linear solution operator `Sol : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h)`
satisfying BOTH `(e:earlybound)` and `(e:alignment)`! -/
theorem earlyall_neumann_solve (C_l C_h C_k : ℝ) (hCl : 0 ≤ C_l) (_hCh : 0 ≤ C_h) (hCk : 0 < C_k) :
    let P₀ : ℝ := max C_l C_h + C_l + 2
    ∃ Q₀ : ℝ, 2 ≤ Q₀ ∧
      ∀ {X_l X_h A Z : Type*}
        [NormedAddCommGroup X_l] [NormedSpace ℝ X_l] [CompleteSpace X_l]
        [NormedAddCommGroup X_h] [NormedSpace ℝ X_h] [CompleteSpace X_h]
        [NormedAddCommGroup A] [NormedSpace ℝ A]
        [NormedAddCommGroup Z] [NormedSpace ℝ Z]
        (L Q P : ℝ)
        (S_l : (X_l × A) →L[ℝ] X_l) (E_tr : (X_l × A) →L[ℝ] Z)
        (S_h : X_h →L[ℝ] X_h)
        (K_l : (X_l × X_h) →L[ℝ] X_l) (K_h : (X_l × X_h) →L[ℝ] X_h),
        1 ≤ L → Q₀ ≤ Q → P₀ ≤ P →
        (∀ F a, ‖S_l (F, a)‖ ≤ Q ^ C_l * (‖F‖ + ‖a‖)) →
        (∀ F a, ‖E_tr (F, a)‖ ≤ Q ^ C_l * ‖F‖ + (L ^ C_l / Q) * ‖a‖) →
        ‖S_h‖ ≤ Q ^ C_h →
        ‖K_l‖ ≤ C_k * Q ^ (-P) →
        ‖K_h‖ ≤ C_k * Q ^ (-P) →
        ∃ Sol : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h),
          (∀ F a,
            (Sol (F, a)).1 = S_l (F.1 + K_l (Sol (F, a)), a) ∧
            (Sol (F, a)).2 = S_h (F.2 + K_h (Sol (F, a)))) ∧
          (∀ F a x,
            x.1 = S_l (F.1 + K_l x, a) → x.2 = S_h (F.2 + K_h x) → x = Sol (F, a)) ∧
          (∀ F a,
            ‖Sol (F, a)‖ ≤ 4 * Q ^ (max C_l C_h) * (‖F‖ + ‖a‖)) ∧
          (∀ F a,
            ‖E_tr (F.1 + K_l (Sol (F, a)), a)‖ ≤
              2 * Q ^ C_l * ‖F‖ + ((L ^ C_l + 1) / Q) * ‖a‖) := by
  intro P₀
  set Q₀ : ℝ := max 2 (8 * C_k)
  refine ⟨Q₀, le_max_left _ _, ?_⟩
  intro X_l X_h A Z _ _ _ _ _ _ _ _ _ _ L Q P S_l E_tr S_h K_l K_h
    hL hQ hP hSl hEtr hSh hKl hKh
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hQ8Ck : 8 * C_k ≤ Q := (le_max_right _ _).trans hQ
  set M : ℝ := max C_l C_h
  have hClM : C_l ≤ M := le_max_left _ _
  have hChM : C_h ≤ M := le_max_right _ _
  -- Define `S_l_src : X_l →L[ℝ] X_l := fun F => S_l (F, 0)`.
  let inlA : X_l →L[ℝ] (X_l × A) := ContinuousLinearMap.inl ℝ X_l A
  let S_l_src : X_l →L[ℝ] X_l := S_l.comp inlA
  have hSl_src_norm : ‖S_l_src‖ ≤ Q ^ C_l := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_pos_of_pos hQpos _).le fun F => ?_
    simpa [S_l_src, inlA] using hSl F 0
  -- Coupled operator `T : (X_l × X_h) →L[ℝ] (X_l × X_h)` given by `(S_l_src ∘ K_l, S_h ∘ K_h)`.
  let T : (X_l × X_h) →L[ℝ] (X_l × X_h) := (S_l_src.comp K_l).prod (S_h.comp K_h)
  have hT_norm : ‖T‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rw [Prod.norm_def]
    have h1 : ‖S_l_src (K_l x)‖ ≤ (1 / 2) * ‖x‖ := by
      have hexp : C_l + -P ≤ -1 := by dsimp [P₀, M] at hP; linarith
      calc ‖S_l_src (K_l x)‖ ≤ ‖S_l_src‖ * (‖K_l‖ * ‖x‖) :=
            (S_l_src.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K_l.le_opNorm x) (norm_nonneg _))
        _ ≤ Q ^ C_l * ((C_k * Q ^ (-P)) * ‖x‖) :=
            mul_le_mul hSl_src_norm (mul_le_mul_of_nonneg_right hKl (norm_nonneg _))
              (by positivity) (by positivity)
        _ = C_k * (Q ^ C_l * Q ^ (-P)) * ‖x‖ := by ring
        _ = C_k * Q ^ (C_l + -P) * ‖x‖ := by rw [← Real.rpow_add hQpos]
        _ ≤ C_k * Q ^ (-1 : ℝ) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) hCk.le)
              (norm_nonneg _)
        _ ≤ (1 / 2) * ‖x‖ := by
            rw [Real.rpow_neg_one]
            have hdiv : C_k * Q⁻¹ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_iff₀ hQpos]; linarith
            exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    have h2 : ‖S_h (K_h x)‖ ≤ (1 / 2) * ‖x‖ := by
      have hexp : C_h + -P ≤ -1 := by dsimp [P₀, M] at hP; linarith
      calc ‖S_h (K_h x)‖ ≤ ‖S_h‖ * (‖K_h‖ * ‖x‖) :=
            (S_h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K_h.le_opNorm x) (norm_nonneg _))
        _ ≤ Q ^ C_h * ((C_k * Q ^ (-P)) * ‖x‖) :=
            mul_le_mul hSh (mul_le_mul_of_nonneg_right hKh (norm_nonneg _))
              (by positivity) (by positivity)
        _ = C_k * (Q ^ C_h * Q ^ (-P)) * ‖x‖ := by ring
        _ = C_k * Q ^ (C_h + -P) * ‖x‖ := by rw [← Real.rpow_add hQpos]
        _ ≤ C_k * Q ^ (-1 : ℝ) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) hCk.le)
              (norm_nonneg _)
        _ ≤ (1 / 2) * ‖x‖ := by
            rw [Real.rpow_neg_one]
            have hdiv : C_k * Q⁻¹ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_iff₀ hQpos]; linarith
            exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    exact max_le h1 h2
  obtain ⟨R, hR_left, hR_right, hR_norm⟩ := clm_one_sub_inv T hT_norm
  -- Uncoupled base solution map `B : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h)`: `(F, a) ↦ (S_l (F.1, a), S_h F.2)`.
  let pF : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h) := ContinuousLinearMap.fst ℝ (X_l × X_h) A
  let pA : ((X_l × X_h) × A) →L[ℝ] A := ContinuousLinearMap.snd ℝ (X_l × X_h) A
  let pFl : ((X_l × X_h) × A) →L[ℝ] X_l := (ContinuousLinearMap.fst ℝ X_l X_h).comp pF
  let pFh : ((X_l × X_h) × A) →L[ℝ] X_h := (ContinuousLinearMap.snd ℝ X_l X_h).comp pF
  let B : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h) := (S_l.comp (pFl.prod pA)).prod (S_h.comp pFh)
  let Sol : ((X_l × X_h) × A) →L[ℝ] (X_l × X_h) := R.comp B
  have hB_app : ∀ F a, B (F, a) = (S_l (F.1, a), S_h F.2) := fun _ _ => rfl
  have hSol_app : ∀ F a, Sol (F, a) = R (S_l (F.1, a), S_h F.2) := fun _ _ => rfl
  have hR_eq : ∀ y, R y = y + T (R y) := by
    intro y
    have h := congrArg (fun f => f y) hR_right
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at h
    exact eq_add_of_sub_eq h
  have hSl_add : ∀ x₁ x₂ a, S_l (x₁ + x₂, a) = S_l (x₁, a) + S_l_src x₂ := by
    intro x₁ x₂ a
    have hsplit : (x₁ + x₂, a) = (x₁, a) + (x₂, (0 : A)) := by ext <;> simp
    rw [hsplit, map_add]; rfl
  have hB_norm : ∀ F a, ‖B (F, a)‖ ≤ 2 * Q ^ M * (‖F‖ + ‖a‖) := by
    intro F a
    rw [hB_app, Prod.norm_def]
    have hFl : ‖F.1‖ ≤ ‖F‖ := norm_fst_le F
    have hFh : ‖F.2‖ ≤ ‖F‖ := norm_snd_le F
    have h1 : ‖S_l (F.1, a)‖ ≤ 2 * Q ^ M * (‖F‖ + ‖a‖) := by
      have hQle : Q ^ C_l ≤ Q ^ M := Real.rpow_le_rpow_of_exponent_le hQ1 hClM
      calc ‖S_l (F.1, a)‖ ≤ Q ^ C_l * (‖F.1‖ + ‖a‖) := hSl F.1 a
        _ ≤ Q ^ M * (‖F‖ + ‖a‖) := mul_le_mul hQle (add_le_add hFl le_rfl) (by positivity) (by positivity)
        _ ≤ 2 * Q ^ M * (‖F‖ + ‖a‖) := by nlinarith [Real.rpow_pos_of_pos hQpos M, norm_nonneg F, norm_nonneg a]
    have h2 : ‖S_h F.2‖ ≤ 2 * Q ^ M * (‖F‖ + ‖a‖) := by
      have hQle : Q ^ C_h ≤ Q ^ M := Real.rpow_le_rpow_of_exponent_le hQ1 hChM
      calc ‖S_h F.2‖ ≤ ‖S_h‖ * ‖F.2‖ := S_h.le_opNorm F.2
        _ ≤ Q ^ C_h * ‖F‖ := mul_le_mul hSh hFh (norm_nonneg _) (by positivity)
        _ ≤ Q ^ M * ‖F‖ := mul_le_mul_of_nonneg_right hQle (norm_nonneg _)
        _ ≤ 2 * Q ^ M * (‖F‖ + ‖a‖) := by nlinarith [Real.rpow_pos_of_pos hQpos M, norm_nonneg F, norm_nonneg a]
    exact max_le h1 h2
  have hSol_norm : ∀ F a, ‖Sol (F, a)‖ ≤ 4 * Q ^ M * (‖F‖ + ‖a‖) := by
    intro F a
    calc ‖Sol (F, a)‖ = ‖R (B (F, a))‖ := rfl
      _ ≤ ‖R‖ * ‖B (F, a)‖ := R.le_opNorm _
      _ ≤ 2 * (2 * Q ^ M * (‖F‖ + ‖a‖)) :=
          mul_le_mul hR_norm (hB_norm F a) (norm_nonneg _) (by norm_num)
      _ = 4 * Q ^ M * (‖F‖ + ‖a‖) := by ring
  refine ⟨Sol, ?_, ?_, hSol_norm, ?_⟩
  · -- Solution equations:
    intro F a
    have h := hR_eq (B (F, a))
    change Sol (F, a) = B (F, a) + T (Sol (F, a)) at h
    constructor
    · have h1 := congrArg Prod.fst h
      simp only [Prod.fst_add, hB_app] at h1
      rw [hSl_add]; exact h1
    · have h2 := congrArg Prod.snd h
      simp only [Prod.snd_add, hB_app] at h2
      rw [map_add]; exact h2
  · -- Uniqueness:
    intro F a x hx1 hx2
    have hsub : (ContinuousLinearMap.id ℝ (X_l × X_h) - T) x = B (F, a) := by
      ext
      · simp only [sub_apply, ContinuousLinearMap.id_apply, Prod.fst_sub, hB_app]
        have hx1' : x.1 = S_l (F.1, a) + S_l_src (K_l x) := by rw [hx1, hSl_add]
        exact sub_eq_of_eq_add hx1'
      · simp only [sub_apply, ContinuousLinearMap.id_apply, Prod.snd_sub, hB_app]
        have hx2' : x.2 = S_h F.2 + S_h (K_h x) := by rw [hx2, map_add]
        exact sub_eq_of_eq_add hx2'
    have hap := congrArg (fun f => f x) hR_left
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hap
    rw [← hap, hsub]; rfl
  · -- Alignment `(e:alignment)`: `‖E_tr (F.1 + K_l (Sol (F, a)), a)‖ ≤ 2 Q^{C_l} ‖F‖ + ((L^{C_l}+1)/Q) ‖a‖`.
    intro F a
    have h1 := hEtr (F.1 + K_l (Sol (F, a))) a
    have hFl : ‖F.1‖ ≤ ‖F‖ := norm_fst_le F
    have hKl_sol : Q ^ C_l * ‖K_l (Sol (F, a))‖ ≤ Q ^ (-1 : ℝ) * (‖F‖ + ‖a‖) := by
      have hexp : C_l + M + -P ≤ -2 := by dsimp [P₀, M] at hP; linarith
      calc Q ^ C_l * ‖K_l (Sol (F, a))‖
          ≤ Q ^ C_l * (‖K_l‖ * ‖Sol (F, a)‖) :=
            mul_le_mul_of_nonneg_left (K_l.le_opNorm _) (Real.rpow_pos_of_pos hQpos _).le
        _ ≤ Q ^ C_l * ((C_k * Q ^ (-P)) * (4 * Q ^ M * (‖F‖ + ‖a‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hKl (hSol_norm F a) (norm_nonneg _) (by positivity))
              (Real.rpow_pos_of_pos hQpos _).le
        _ = (4 * C_k) * (Q ^ C_l * Q ^ M * Q ^ (-P)) * (‖F‖ + ‖a‖) := by ring
        _ = (4 * C_k) * Q ^ (C_l + M + -P) * (‖F‖ + ‖a‖) := by
            rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        _ ≤ (4 * C_k) * Q ^ (-2 : ℝ) * (‖F‖ + ‖a‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) (by positivity))
              (by positivity)
        _ ≤ Q ^ (-1 : ℝ) * (‖F‖ + ‖a‖) := by
            have h4 : (4 * C_k) * Q ^ (-2 : ℝ) ≤ Q ^ (-1 : ℝ) := by
              calc (4 * C_k) * Q ^ (-2 : ℝ) ≤ Q * Q ^ (-2 : ℝ) :=
                    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le
                _ = Q ^ (1 : ℝ) * Q ^ (-2 : ℝ) := by rw [Real.rpow_one]
                _ = Q ^ (-1 : ℝ) := by rw [← Real.rpow_add hQpos]; norm_num
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hQneg_le_QCl : Q ^ (-1 : ℝ) ≤ Q ^ C_l :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hQneg_eq : Q ^ (-1 : ℝ) = 1 / Q := by rw [Real.rpow_neg_one, one_div]
    calc ‖E_tr (F.1 + K_l (Sol (F, a)), a)‖
        ≤ Q ^ C_l * ‖F.1 + K_l (Sol (F, a))‖ + (L ^ C_l / Q) * ‖a‖ := h1
      _ ≤ Q ^ C_l * (‖F.1‖ + ‖K_l (Sol (F, a))‖) + (L ^ C_l / Q) * ‖a‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_pos_of_pos hQpos _).le) le_rfl
      _ = Q ^ C_l * ‖F.1‖ + Q ^ C_l * ‖K_l (Sol (F, a))‖ + (L ^ C_l / Q) * ‖a‖ := by ring
      _ ≤ Q ^ C_l * ‖F‖ + Q ^ (-1 : ℝ) * (‖F‖ + ‖a‖) + (L ^ C_l / Q) * ‖a‖ := by
          have hFl' := mul_le_mul_of_nonneg_left hFl (Real.rpow_pos_of_pos hQpos C_l).le
          linarith
      _ ≤ 2 * Q ^ C_l * ‖F‖ + ((L ^ C_l + 1) / Q) * ‖a‖ := by
          have hF' : Q ^ (-1 : ℝ) * ‖F‖ ≤ Q ^ C_l * ‖F‖ :=
            mul_le_mul_of_nonneg_right hQneg_le_QCl (norm_nonneg F)
          have ha' : Q ^ (-1 : ℝ) * ‖a‖ + (L ^ C_l / Q) * ‖a‖ = ((L ^ C_l + 1) / Q) * ‖a‖ := by
            rw [hQneg_eq]; ring
          linarith

/-! ### 3. Vertical derivative recovery induction (`sqg.tex` §10.2, lines 2082–2105) -/

/-- **Vertical derivative recovery induction (`sqg.tex` lines 2088–2105):**
Let `Y j` (`0 ≤ j ≤ m`) denote the weighted `H^m` norm with at most `j` vertical derivatives
(`Y m = X_m`), and `I_m` the input norm. Suppose:
* `j = 0`: `Y 0 ≤ C₁ (I_m + L^{C_v} (I_m + L^{-P} Y m) + L^{-10} Y 0 + L^{12 - P} Y m)`,
* `j → j + 1`: `Y (j+1) ≤ C₁ (I_m + L^{12} Y j + L^{-10} Y (j+1) + L^{12 - P} Y m)` (coming from
  `(e:triangular)` dropping vertical derivatives by `1` at the same total order, `r₀ / h ≲ L^{-10}`
  absorbing the smooth commutator at order `j + 1`, and `c_r` contributing `L^{12 - P} Y m`).

Then there exist `C_m'` and `L₀` **independent of `P`** such that:
1. `Y m ≤ L^{C_m'} (I_m + L^{-P} Y m)` for all `P ≥ 0` (`sqg.tex` line 2103), and
2. choosing `P ≥ C_m' + 1` yields `(e:terminalhigh)`: `Y m ≤ L^{C_m' + 1} I_m` (`sqg.tex` l.2105). -/
theorem vertical_recovery_induction (m : ℕ) (C₁ C_v : ℝ) (hC₁ : 1 ≤ C₁) (_hCv : 0 ≤ C_v) :
    ∃ (C_m' L₀ : ℝ), 0 ≤ C_m' ∧ 2 ≤ L₀ ∧
      ∀ (L P I_m : ℝ) (Y : ℕ → ℝ),
        L₀ ≤ L → 0 ≤ P → 0 ≤ I_m →
        (∀ j ≤ m, 0 ≤ Y j) →
        Y 0 ≤ C₁ * (I_m + L ^ C_v * (I_m + L ^ (-P) * Y m) +
          L ^ (-10 : ℝ) * Y 0 + L ^ (12 - P) * Y m) →
        (∀ j < m, Y (j + 1) ≤ C₁ * (I_m + L ^ (12 : ℝ) * Y j +
          L ^ (-10 : ℝ) * Y (j + 1) + L ^ (12 - P) * Y m)) →
        Y m ≤ L ^ C_m' * (I_m + L ^ (-P) * Y m) ∧
        (C_m' + 1 ≤ P → Y m ≤ L ^ (C_m' + 1) * I_m) := by
  set D : ℝ := max C_v 12
  have hD_Cv : C_v ≤ D := le_max_left _ _
  have hD_12 : 12 ≤ D := le_max_right _ _
  have hD_nn : 0 ≤ D := by linarith
  -- At step `j`, we prove `Y j ≤ L ^ (D + 2 + 14 * j) * (I_m + L ^ (-P) * Y m)`.
  set C_m' : ℝ := D + 2 + 14 * (m : ℝ)
  set L₀ : ℝ := max 2 (4 * C₁ + 2)
  refine ⟨C_m', L₀, by positivity, le_max_left _ _, fun L P I_m Y hL hP hIm hYnn hbase hstep => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hL_4C : 4 * C₁ + 2 ≤ L := (le_max_right _ _).trans hL
  -- Common smallness: `C₁ * L^{-10} ≤ 1/2`.
  have hsmall : C₁ * L ^ (-10 : ℝ) ≤ 1 / 2 := by
    have h1 : L ^ (-10 : ℝ) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc C₁ * L ^ (-10 : ℝ) ≤ C₁ * L ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = C₁ / L := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
  -- Key inductive bound: `∀ j ≤ m, Y j ≤ L ^ (D + 2 + 14 * j) * (I_m + L ^ (-P) * Y m)`.
  have hind : ∀ j ≤ m, Y j ≤ L ^ (D + 2 + 14 * (j : ℝ)) * (I_m + L ^ (-P) * Y m) := by
    intro j hj
    induction j with
    | zero =>
      -- `Y 0 ≤ 2 C₁ (I_m + L^{C_v}(I_m + L^{-P} Y_m) + L^{12 - P} Y_m) ≤ 4 C₁ L^D (I_m + L^{-P} Y_m) ≤ L^{D + 2} (...)`.
      have hY0_nn := hYnn 0 (Nat.zero_le m)
      have hYm_nn := hYnn m le_rfl
      have h_abs : (1 / 2) * Y 0 ≤ C₁ * (I_m + L ^ C_v * (I_m + L ^ (-P) * Y m) + L ^ (12 - P) * Y m) := by
        have h1 : C₁ * L ^ (-10 : ℝ) * Y 0 ≤ (1 / 2) * Y 0 :=
          mul_le_mul_of_nonneg_right hsmall hY0_nn
        linarith
      have hLD1 : 1 ≤ L ^ D := Real.one_le_rpow hL1 hD_nn
      have hLCv_D : L ^ C_v ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1 hD_Cv
      have hL12_D : L ^ (12 - P) = L ^ (12 : ℝ) * L ^ (-P) := by
        rw [← Real.rpow_add hLpos]; rfl
      have hL12_le_D : L ^ (12 : ℝ) ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1 hD_12
      have hinner : I_m + L ^ C_v * (I_m + L ^ (-P) * Y m) + L ^ (12 - P) * Y m ≤
          2 * L ^ D * (I_m + L ^ (-P) * Y m) := by
        rw [hL12_D]
        have ha : I_m ≤ L ^ D * I_m := by nlinarith
        have hb : L ^ C_v * (I_m + L ^ (-P) * Y m) ≤ L ^ D * (I_m + L ^ (-P) * Y m) :=
          mul_le_mul_of_nonneg_right hLCv_D (by positivity)
        have hc : L ^ (12 : ℝ) * L ^ (-P) * Y m ≤ L ^ D * (L ^ (-P) * Y m) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hL12_le_D (by positivity)
        linarith
      have h4C_L2 : 4 * C₁ * L ^ D ≤ L ^ (D + 2 + 14 * ((0 : ℕ) : ℝ)) := by
        have hpow : L ^ (D + 2 + 14 * ((0 : ℕ) : ℝ)) = L ^ (2 : ℝ) * L ^ D := by
          rw [← Real.rpow_add hLpos]; congr 1; simp [add_comm]
        rw [hpow]
        have h4 : 4 * C₁ ≤ L ^ (2 : ℝ) := by
          have hLsq : L ≤ L ^ (2 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one L]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          linarith
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
      calc Y 0 ≤ 2 * C₁ * (I_m + L ^ C_v * (I_m + L ^ (-P) * Y m) + L ^ (12 - P) * Y m) := by linarith
        _ ≤ 2 * C₁ * (2 * L ^ D * (I_m + L ^ (-P) * Y m)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (4 * C₁ * L ^ D) * (I_m + L ^ (-P) * Y m) := by ring
        _ ≤ L ^ (D + 2 + 14 * ((0 : ℕ) : ℝ)) * (I_m + L ^ (-P) * Y m) :=
            mul_le_mul_of_nonneg_right h4C_L2 (by positivity)
    | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      have hj_le : j ≤ m := Nat.le_of_lt hj_lt
      have hIH := ih hj_le
      have hYj1_nn := hYnn (j + 1) hj
      have hYm_nn := hYnn m le_rfl
      have hst := hstep j hj_lt
      have h_abs : (1 / 2) * Y (j + 1) ≤ C₁ * (I_m + L ^ (12 : ℝ) * Y j + L ^ (12 - P) * Y m) := by
        have h1 : C₁ * L ^ (-10 : ℝ) * Y (j + 1) ≤ (1 / 2) * Y (j + 1) :=
          mul_le_mul_of_nonneg_right hsmall hYj1_nn
        linarith
      set E : ℝ := D + 2 + 14 * (j : ℝ)
      have hE_ge12 : 12 ≤ E := by dsimp [E]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hE12_ge : 12 ≤ 12 + E := by linarith
      have hL12E_ge1 : 1 ≤ L ^ (12 + E) := Real.one_le_rpow hL1 (by linarith)
      have hL12_le : L ^ (12 : ℝ) ≤ L ^ (12 + E) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hL12_D : L ^ (12 - P) = L ^ (12 : ℝ) * L ^ (-P) := by
        rw [← Real.rpow_add hLpos]; rfl
      have hinner : I_m + L ^ (12 : ℝ) * Y j + L ^ (12 - P) * Y m ≤
          2 * L ^ (12 + E) * (I_m + L ^ (-P) * Y m) := by
        rw [hL12_D]
        have ha : I_m ≤ L ^ (12 + E) * I_m := by nlinarith
        have hb : L ^ (12 : ℝ) * Y j ≤ L ^ (12 + E) * (I_m + L ^ (-P) * Y m) := by
          calc L ^ (12 : ℝ) * Y j
              ≤ L ^ (12 : ℝ) * (L ^ E * (I_m + L ^ (-P) * Y m)) :=
                mul_le_mul_of_nonneg_left hIH (Real.rpow_pos_of_pos hLpos _).le
            _ = (L ^ (12 : ℝ) * L ^ E) * (I_m + L ^ (-P) * Y m) := by ring
            _ = L ^ (12 + E) * (I_m + L ^ (-P) * Y m) := by rw [← Real.rpow_add hLpos]
        have hc : L ^ (12 : ℝ) * L ^ (-P) * Y m ≤ L ^ (12 + E) * (L ^ (-P) * Y m) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hL12_le (by positivity)
        linarith
      have h4C_L2 : 4 * C₁ * L ^ (12 + E) ≤ L ^ (D + 2 + 14 * ((j + 1 : ℕ) : ℝ)) := by
        have hpow : L ^ (D + 2 + 14 * ((j + 1 : ℕ) : ℝ)) = L ^ (2 : ℝ) * L ^ (12 + E) := by
          rw [← Real.rpow_add hLpos]; congr 1; dsimp [E]; push_cast; ring
        rw [hpow]
        have h4 : 4 * C₁ ≤ L ^ (2 : ℝ) := by
          have hLsq : L ≤ L ^ (2 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one L]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          linarith
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
      calc Y (j + 1) ≤ 2 * C₁ * (I_m + L ^ (12 : ℝ) * Y j + L ^ (12 - P) * Y m) := by linarith
        _ ≤ 2 * C₁ * (2 * L ^ (12 + E) * (I_m + L ^ (-P) * Y m)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (4 * C₁ * L ^ (12 + E)) * (I_m + L ^ (-P) * Y m) := by ring
        _ ≤ L ^ (D + 2 + 14 * ((j + 1 : ℕ) : ℝ)) * (I_m + L ^ (-P) * Y m) :=
            mul_le_mul_of_nonneg_right h4C_L2 (by positivity)
  have hmain : Y m ≤ L ^ C_m' * (I_m + L ^ (-P) * Y m) := hind m le_rfl
  refine ⟨hmain, fun hP_big => ?_⟩
  -- For `P ≥ C_m' + 1` and `L ≥ 2`, `L^{C_m' - P} ≤ L^{-1} ≤ 1/2`, so `Y m ≤ 2 L^{C_m'} I_m ≤ L^{C_m' + 1} I_m`.
  have hsmall_P : L ^ C_m' * L ^ (-P) ≤ 1 / 2 := by
    rw [← Real.rpow_add hLpos]
    calc L ^ (C_m' + -P) ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = L⁻¹ := Real.rpow_neg_one L
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hL2
  have h1 : Y m ≤ L ^ C_m' * I_m + (1 / 2) * Y m := by
    have hmul : L ^ C_m' * L ^ (-P) * Y m ≤ (1 / 2) * Y m :=
      mul_le_mul_of_nonneg_right hsmall_P (hYnn m le_rfl)
    linarith
  have h2 : 2 * L ^ C_m' ≤ L ^ (C_m' + 1) := by
    rw [Real.rpow_add hLpos C_m' 1, Real.rpow_one, mul_comm (L ^ C_m') L]
    exact mul_le_mul_of_nonneg_right hL2 (Real.rpow_pos_of_pos hLpos C_m').le
  calc Y m ≤ 2 * L ^ C_m' * I_m := by linarith
    _ ≤ L ^ (C_m' + 1) * I_m := mul_le_mul_of_nonneg_right h2 hIm

end SQG.Terminal
