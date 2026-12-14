/-
`sqg.tex`, Section 11.1 (`l:join`, lines 2113–2141): joining `𝓘 = [s₀, s_e]` and `𝒥 = [s_e, 0]`.

Proved here with 0 `sorry`s:
* `L_pow_div_Q_le`, `join_s0_le_se`: quantitative thresholds (`C L^D / Q ≤ 1/2`, `s₀ ≤ s_e < 0`).
* `ProjEq_linear_comb`, `ProjEq_sub_liftZ`: linearity of `ProjEq` on continuous functions and
  `ProjEq ... (f - liftZ a) 0 0` via `Passage.lift_proj`.
* `JoinB4`: the three minimal Category B4 regularity hypotheses (cylinder Sobolev `H^i ↪ C^1`
  for `i ≥ 4`, continuity of `liftZ`, and linearity of `lateRHS` on `C¹ ∩ H^{m-1}`).
* `join_of_b4`: complete proof of Lemma `l:join` (`SQG.join`) from `Terminal.earlyall`,
  `Terminal.terminal`, `Passage.lift_proj`, `Terminal.ApStrict.ok`, `RanPNorm`, and `JoinB4`.

STATEMENT CHANGES (coordinator-approved #177):
* `JoinB4.lateRHS_lin` (internal helper structure, NOT in `Nonlinear.lean`'s public API):
  added the missing large-`L` / `LevelOK` / `Tuned` guard `∀ C₀, ∃ L₀, ∀ lv lamf ε q Pv N rf,
  L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → ...` (all already in scope at the sole
  call site inside `join_of_b4`). Without `L₀ ≤ lv.L`, `rf.Z` need not be small/`GraphOK`,
  so `graphAZ` and `Tcut` need not be differentiable. `SQG.join`'s public signature is unchanged.
-/
import Sqg.Strip.Nonlinear.RanPNorm

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.Nonlinear

/-! ### 1. Quantitative thresholds (`L^D / Q ≤ 1/2` and `s₀ ≤ s_e < 0`) -/

/-- Super-polynomial dominance of `Q = exp((log L)²)` over any power `C * L^D`:
for every `C, D : ℝ`, there is `L₀ ≥ e` such that `C * L^D / exp((log L)²) ≤ 1/2` for `L ≥ L₀`. -/
theorem L_pow_div_Q_le (C D : ℝ) :
    ∃ L₀ : ℝ, exp 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ D / exp (log L ^ 2) ≤ 1 / 2 := by
  set K : ℝ := max (2 * |C|) 1
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith
  set B : ℝ := max 1 (|D| + log K + 1)
  refine ⟨exp B, exp_le_exp.2 (le_max_left _ _), fun L hL => ?_⟩
  have hL_ge_e : exp 1 ≤ L := le_trans (exp_le_exp.2 (le_max_left _ _)) hL
  have hL_pos : 0 < L := lt_of_lt_of_le (exp_pos 1) hL_ge_e
  have hlog_ge : B ≤ log L := by
    have := log_le_log (exp_pos B) hL
    rwa [log_exp] at this
  have hlog_ge1 : 1 ≤ log L := (le_max_left _ _).trans hlog_ge
  have hlog_ge2 : |D| + log K + 1 ≤ log L := (le_max_right _ _).trans hlog_ge
  have hexp_le : D * log L + log K ≤ log L ^ 2 := by
    have hD : D * log L ≤ |D| * log L :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith)
    have hlogK_nn : 0 ≤ log K := log_nonneg hK_ge1
    nlinarith
  have hprod_le : K * L ^ D ≤ exp (log L ^ 2) := by
    have hlhs : K * L ^ D = exp (D * log L + log K) := by
      rw [exp_add, exp_log hK_pos, Real.rpow_def_of_pos hL_pos, mul_comm (log L) D, mul_comm]
    rw [hlhs]
    exact exp_le_exp.2 hexp_le
  rw [div_le_iff₀ (exp_pos _)]
  have h2C : 2 * C ≤ K := by
    calc 2 * C ≤ 2 * |C| := by linarith [le_abs_self C]
      _ ≤ K := le_max_left _ _
  have h1 : 2 * C * L ^ D ≤ K * L ^ D :=
    mul_le_mul_of_nonneg_right h2C (Real.rpow_pos_of_pos hL_pos D).le
  linarith

/-- For any `C, D : ℝ`, `C * L^D ≤ exp((log L)²)` for sufficiently large `L`. -/
theorem L_pow_le_Q (C D : ℝ) :
    ∃ L₀ : ℝ, exp 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ D ≤ exp (log L ^ 2) := by
  obtain ⟨L₀, hL₀, h⟩ := L_pow_div_Q_le C D
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have h1 := (div_le_iff₀ (exp_pos (log L ^ 2))).1 (h L hL)
  linarith [exp_pos (log L ^ 2)]

/-- Under `LevelOK`, `Tuned`, and `cf.OK`, for `L` sufficiently large we have `cf.s0 ≤ lv.se lamf < 0`. -/
theorem join_s0_le_se {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (cr Cr : ℝ) (hcr : 0 < cr) :
    ∃ L₀ : ℝ, exp 1 ≤ L₀ ∧ ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
      cf.s0 ≤ lv.se lamf ∧ lv.se lamf < 0 := by
  obtain ⟨L₁, hL₁, hSbd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  obtain ⟨L₂, hL₂, hQdom⟩ := L_pow_le_Q (cr⁻¹) 13
  refine ⟨max (exp 1) (max L₁ L₂), le_max_left _ _, fun lv lamf q Pv cf hL hlv hT hcf => ?_⟩
  have hLe : exp 1 ≤ lv.L := (le_max_left _ _).trans hL
  have hL1 : L₁ ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL2 : L₂ ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL1' : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  obtain ⟨_, hS_pos, _, _, hS_le⟩ := hSbd lv lamf q Pv hL1 hlv.Q_eq hT
  have hse_neg : lv.se lamf < 0 := by unfold Level.se; linarith
  have hl_ge1 : 1 ≤ lv.l := by
    rw [hlv.l_eq]
    exact Real.one_le_rpow hL1' (by norm_num)
  have hl11_ge1 : 1 ≤ lv.l ^ 11 := one_le_pow₀ hl_ge1
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := hlv.Q_eq
  have hS_le_crQ : lv.S lamf ≤ cr * lv.Q := by
    have h1 := hQdom lv.L hL2
    rw [← hQ_eq] at h1
    have h2 : lv.L ^ (13 : ℝ) ≤ cr * lv.Q := by
      have := mul_le_mul_of_nonneg_left h1 hcr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcr.ne', one_mul] at this
    have h121 : (12 + 1 : ℝ) = 13 := by norm_num
    rw [h121] at hS_le
    exact hS_le.trans h2
  have hs0_le : cf.s0 ≤ lv.se lamf := by
    have h1 : cr * lv.Q ≤ cr * lv.Q * lv.l ^ 11 :=
      le_mul_of_one_le_right (mul_nonneg hcr.le (by rw [hQ_eq]; exact (exp_pos _).le)) hl11_ge1
    have h2 := hcf.s0_lower
    unfold Level.se
    linarith
  exact ⟨hs0_le, hse_neg⟩

/-! ### 2. `ProjEq` linearity & subtraction via `Passage.lift_proj` -/

/-- Helper: if `f` is continuous on `univ ×ˢ S.P.E`, then `x ↦ f (x, y) * cos/sin` is
`IntervalIntegrable` on `0..(2πN)`, and `fcos/fsin` are continuous (hence bounded) on `S.P.E`. -/
private lemma continuousOn_fcos_fsin {P : Profile} {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ P.E)) :
    ContinuousOn (fcos N n f) P.E ∧ ContinuousOn (fsin N n f) P.E := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN_pos : 0 < 2 * π * (N : ℝ) := by positivity
  have hcont_int : ∀ (trig : ℝ → ℝ), Continuous trig →
      ContinuousOn (fun y => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * trig x) P.E := by
    intro trig htrig
    refine continuousOn_const.mul ?_
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hK : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      isCompact_Icc.prod (isCompact_E P)
    have hsub : Icc (0 : ℝ) (2 * π * N) ×ˢ P.E ⊆ univ ×ˢ P.E :=
      prod_mono (subset_univ _) subset_rfl
    have hprod_cont : ContinuousOn (fun p : ℝ × ℝ => f p * trig p.1)
        (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      (hf.mono hsub).mul (htrig.comp continuous_fst).continuousOn
    have huc := hK.uniformContinuousOn_of_continuous hprod_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc
      (ε / (4 * π * (N : ℝ))) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    change |(∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * trig x) -
        ∫ x in (0 : ℝ)..(2 * π * N), f (x, y₀) * trig x| < ε
    have hint1 : IntervalIntegrable (fun x => f (x, y) * trig x) volume 0 (2 * π * N) :=
      ((hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨trivial, hy⟩)).mul htrig.continuousOn).intervalIntegrable
    have hint2 : IntervalIntegrable (fun x => f (x, y₀) * trig x) volume 0 (2 * π * N) :=
      ((hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x _ => ⟨trivial, hy₀⟩)).mul htrig.continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd : ‖∫ x in (0 : ℝ)..(2 * π * N), (f (x, y) * trig x - f (x, y₀) * trig x)‖ ≤
        (ε / (4 * π * (N : ℝ))) * |2 * π * (N : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le h2piN_pos.le] at hx
      have hp1 : (x, y) ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := ⟨⟨hx.1.le, hx.2⟩, hy⟩
      have hp2 : (x, y₀) ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := ⟨⟨hx.1.le, hx.2⟩, hy₀⟩
      have hpd : dist (x, y) (x, y₀) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist
      have hlt := hδ (x, y) hp1 (x, y₀) hp2 hpd
      rw [Real.dist_eq] at hlt
      exact hlt.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2piN_pos] at hbd
    have hhalf : ε / (4 * π * (N : ℝ)) * (2 * π * (N : ℝ)) = ε / 2 := by field_simp; ring
    linarith
  exact ⟨hcont_int (fun x => cos (n * x / N)) (by fun_prop),
    hcont_int (fun x => sin (n * x / N)) (by fun_prop)⟩

/-- Helper: `pairP Pv w` and `pairQ q w` are integrable on `S.P.E` whenever `Pv, q ∈ S.L2` and
`w` is continuous on `S.P.E`. -/
private lemma integrableOn_pair_of_continuousOn {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {q Pv w : ℝ → ℝ} (hq : S.L2 q) (hPv : S.L2 Pv) (hw : ContinuousOn w S.P.E) :
    IntegrableOn (fun y => Pv |y| * Real.sign y * S.P.φ y * w y) S.P.E volume ∧
    IntegrableOn (fun y => q |y| * S.P.φ y * w y) S.P.E volume := by
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_le : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hE_fin : IsFiniteMeasure (volume.restrict S.P.E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_E S.P).measure_lt_top⟩
  have hqE : IntegrableOn (fun y => q |y|) S.P.E volume := by
    have hq_mem : MemLp (fun y => q |y|) 2 (volume.restrict S.P.E) := by
      have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))
          (volume.restrict (Icc S.P.lo S.P.hi)) := by
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Icc S.P.lo S.P.hi) measurableSet_Icc
        have hpre : Neg.neg ⁻¹' Icc S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) := by
          ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rwa [hpre] at h1
      have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := by
        ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]; exact ⟨Or.inr, fun h => h.elim (fun h1 => by linarith) id⟩
        · rw [abs_of_nonpos hy]
          exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
            fun h => h.elim (fun h1 => ⟨by linarith, by linarith⟩) (fun h2 => by linarith)⟩
      have hmeas : AEStronglyMeasurable (fun y => q |y|) (volume.restrict S.P.E) := by
        rw [hE_eq]
        refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
        · exact (hq.comp_measurePreserving hmp).aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            simp only [Function.comp_apply]; rw [abs_of_neg (by linarith [hy.2, hlo_pos])])
        · exact hq.aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)])
      have hq2 : IntegrableOn (fun y => q y ^ 2) (Icc S.P.lo S.P.hi) volume :=
        (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).1 hq
      have hsq : IntegrableOn (fun y => q |y| ^ 2) S.P.E volume := by
        rw [hE_eq]
        refine (IntegrableOn.congr_fun
            (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hq2).comp_measurePreserving hmp))
            (fun y hy => by change q (-y) ^ 2 = q |y| ^ 2; rw [abs_of_neg (by linarith [hy.2, hlo_pos])])
            measurableSet_Icc).union
          (IntegrableOn.congr_fun hq2
            (fun y hy => by rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)]) measurableSet_Icc)
      exact (memLp_two_iff_integrable_sq hmeas).2 hsq
    exact hq_mem.integrable one_le_two
  have hPE : IntegrableOn (fun y => Pv |y|) S.P.E volume := by
    have hP_mem : MemLp (fun y => Pv |y|) 2 (volume.restrict S.P.E) := by
      have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))
          (volume.restrict (Icc S.P.lo S.P.hi)) := by
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Icc S.P.lo S.P.hi) measurableSet_Icc
        have hpre : Neg.neg ⁻¹' Icc S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) := by
          ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rwa [hpre] at h1
      have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := by
        ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]; exact ⟨Or.inr, fun h => h.elim (fun h1 => by linarith) id⟩
        · rw [abs_of_nonpos hy]
          exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
            fun h => h.elim (fun h1 => ⟨by linarith, by linarith⟩) (fun h2 => by linarith)⟩
      have hmeas : AEStronglyMeasurable (fun y => Pv |y|) (volume.restrict S.P.E) := by
        rw [hE_eq]
        refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
        · exact (hPv.comp_measurePreserving hmp).aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            simp only [Function.comp_apply]; rw [abs_of_neg (by linarith [hy.2, hlo_pos])])
        · exact hPv.aestronglyMeasurable.congr (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)])
      have hP2 : IntegrableOn (fun y => Pv y ^ 2) (Icc S.P.lo S.P.hi) volume :=
        (memLp_two_iff_integrable_sq hPv.aestronglyMeasurable).1 hPv
      have hsq : IntegrableOn (fun y => Pv |y| ^ 2) S.P.E volume := by
        rw [hE_eq]
        refine (IntegrableOn.congr_fun
            (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hP2).comp_measurePreserving hmp))
            (fun y hy => by change Pv (-y) ^ 2 = Pv |y| ^ 2; rw [abs_of_neg (by linarith [hy.2, hlo_pos])])
            measurableSet_Icc).union
          (IntegrableOn.congr_fun hP2
            (fun y hy => by rw [abs_of_pos (lt_of_lt_of_le hlo_pos hy.1)]) measurableSet_Icc)
      exact (memLp_two_iff_integrable_sq hmeas).2 hsq
    exact hP_mem.integrable one_le_two
  obtain ⟨M1, hM1⟩ := (isCompact_E S.P).exists_bound_of_continuousOn
    (hS.strip.φ_smooth.continuous.continuousOn.mul hw)
  have hsign_cont : ContinuousOn (fun y : ℝ => Real.sign y) S.P.E := by
    intro y hy
    have hne : y ≠ 0 := by
      intro h0; subst h0; have : S.P.lo ≤ |(0 : ℝ)| := hy.1; rw [abs_zero] at this; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (continuousAt_const (y := (-1 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with z hz
          exact Real.sign_of_neg hz)
        (Real.sign_of_neg hlt)
    · exact (continuousAt_const (y := (1 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hgt))] with z hz
          exact Real.sign_of_pos hz)
        (Real.sign_of_pos hgt)
  obtain ⟨M2, hM2⟩ := (isCompact_E S.P).exists_bound_of_continuousOn
    ((hsign_cont.mul hS.strip.φ_smooth.continuous.continuousOn).mul hw)
  constructor
  · have hmul := hPE.bdd_mul
      (((hsign_cont.mul hS.strip.φ_smooth.continuous.continuousOn).mul hw).aestronglyMeasurable
        (measurableSet_E S.P))
      ((ae_restrict_iff' (measurableSet_E S.P)).2 (Eventually.of_forall hM2))
    exact hmul.congr (Eventually.of_forall fun y => by
      show (Real.sign y * S.P.φ y * w y) * Pv |y| = Pv |y| * Real.sign y * S.P.φ y * w y
      ring)
  · have hmul := hqE.bdd_mul
      ((hS.strip.φ_smooth.continuous.continuousOn.mul hw).aestronglyMeasurable (measurableSet_E S.P))
      ((ae_restrict_iff' (measurableSet_E S.P)).2 (Eventually.of_forall hM1))
    exact hmul.congr (Eventually.of_forall fun y => by
      show (S.P.φ y * w y) * q |y| = q |y| * S.P.φ y * w y
      ring)

/-- Linearity of `ProjEq` on functions continuous on `univ ×ˢ S.P.E`. -/
theorem ProjEq_linear_comb {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {q Pv : ℝ → ℝ} {N : ℕ} {Ap : Finset ℕ} (hL : 0 < lv.L) (hT : Tuned S lv.L lamf q Pv)
    (hN : 1 ≤ N) (hAp : ApOK S lv lamf N Ap)
    {f₁ f₂ : ℝ × ℝ → ℝ} {α₁ β₁ α₂ β₂ : ℕ → ℝ} (t : ℝ)
    (hf₁ : ContinuousOn f₁ (univ ×ˢ S.P.E)) (hf₂ : ContinuousOn f₂ (univ ×ˢ S.P.E))
    (hp₁ : ProjEq S lamf N Ap f₁ α₁ β₁) (hp₂ : ProjEq S lamf N Ap f₂ α₂ β₂) :
    ProjEq S lamf N Ap (fun p => f₁ p + t * f₂ p)
      (fun n => α₁ n + t * α₂ n) (fun n => β₁ n + t * β₂ n) := by
  intro n hn
  have hcr := isCritical_of_mem_ApOK hL hT hN hAp hn
  have hfc_eq : ∀ y ∈ S.P.E, fcos N n (fun p => f₁ p + t * f₂ p) y =
      fcos N n f₁ y + t * fcos N n f₂ y := by
    intro y hy
    unfold fcos
    have hi1 : IntervalIntegrable (fun x => f₁ (x, y) * cos (n * x / N)) volume 0 (2 * π * N) :=
      ((hf₁.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop : Continuous fun x : ℝ => cos (n * x / N)).continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => f₂ (x, y) * cos (n * x / N)) volume 0 (2 * π * N) :=
      ((hf₂.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop : Continuous fun x : ℝ => cos (n * x / N)).continuousOn).intervalIntegrable
    have hfun : (fun x => (f₁ (x, y) + t * f₂ (x, y)) * cos (n * x / N)) =
        fun x => f₁ (x, y) * cos (n * x / N) + t * (f₂ (x, y) * cos (n * x / N)) := by ext x; ring
    rw [hfun, intervalIntegral.integral_add hi1 (hi2.const_mul t),
      intervalIntegral.integral_const_mul]; ring
  have hfs_eq : ∀ y ∈ S.P.E, fsin N n (fun p => f₁ p + t * f₂ p) y =
      fsin N n f₁ y + t * fsin N n f₂ y := by
    intro y hy
    unfold fsin
    have hi1 : IntervalIntegrable (fun x => f₁ (x, y) * sin (n * x / N)) volume 0 (2 * π * N) :=
      ((hf₁.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop : Continuous fun x : ℝ => sin (n * x / N)).continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x => f₂ (x, y) * sin (n * x / N)) volume 0 (2 * π * N) :=
      ((hf₂.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨trivial, hy⟩)).mul (by fun_prop : Continuous fun x : ℝ => sin (n * x / N)).continuousOn).intervalIntegrable
    have hfun : (fun x => (f₁ (x, y) + t * f₂ (x, y)) * sin (n * x / N)) =
        fun x => f₁ (x, y) * sin (n * x / N) + t * (f₂ (x, y) * sin (n * x / N)) := by ext x; ring
    rw [hfun, intervalIntegral.integral_add hi1 (hi2.const_mul t),
      intervalIntegral.integral_const_mul]; ring
  have hc1 := continuousOn_fcos_fsin hN n hf₁
  have hc2 := continuousOn_fcos_fsin hN n hf₂
  have hiP1 := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc1.1).1
  have hiQ1 := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc1.1).2
  have hiP1s := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc1.2).1
  have hiQ1s := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc1.2).2
  have hiP2 := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc2.1).1
  have hiQ2 := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc2.1).2
  have hiP2s := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc2.2).1
  have hiQ2s := (integrableOn_pair_of_continuousOn hS hcr.q_L2 hcr.P_L2 hc2.2).2
  have hpairP_c : S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (fun p => f₁ p + t * f₂ p)) =
      S.pairP (S.pOf (lamf * n / N) 0) (fcos N n f₁) +
        t * S.pairP (S.pOf (lamf * n / N) 0) (fcos N n f₂) := by
    unfold Shear.pairP
    rw [setIntegral_congr_fun (measurableSet_E S.P) (fun y hy => by rw [hfc_eq y hy])]
    have hfun : (fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y *
        (fcos N n f₁ y + t * fcos N n f₂ y)) =
        fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * fcos N n f₁ y +
          t * (S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * fcos N n f₂ y) := by ext y; ring
    rw [hfun, integral_add hiP1 (hiP2.const_mul t), integral_const_mul]
  have hpairQ_c : S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (fun p => f₁ p + t * f₂ p)) =
      S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n f₁) +
        t * S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n f₂) := by
    unfold Shear.pairQ
    rw [setIntegral_congr_fun (measurableSet_E S.P) (fun y hy => by rw [hfc_eq y hy])]
    have hfun : (fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y *
        (fcos N n f₁ y + t * fcos N n f₂ y)) =
        fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y * fcos N n f₁ y +
          t * (S.qOf (lamf * n / N) 0 |y| * S.P.φ y * fcos N n f₂ y) := by ext y; ring
    rw [hfun, integral_add hiQ1 (hiQ2.const_mul t), integral_const_mul]
  have hpairP_s : S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (fun p => f₁ p + t * f₂ p)) =
      S.pairP (S.pOf (lamf * n / N) 0) (fsin N n f₁) +
        t * S.pairP (S.pOf (lamf * n / N) 0) (fsin N n f₂) := by
    unfold Shear.pairP
    rw [setIntegral_congr_fun (measurableSet_E S.P) (fun y hy => by rw [hfs_eq y hy])]
    have hfun : (fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y *
        (fsin N n f₁ y + t * fsin N n f₂ y)) =
        fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * fsin N n f₁ y +
          t * (S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * fsin N n f₂ y) := by ext y; ring
    rw [hfun, integral_add hiP1s (hiP2s.const_mul t), integral_const_mul]
  have hpairQ_s : S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (fun p => f₁ p + t * f₂ p)) =
      S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n f₁) +
        t * S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n f₂) := by
    unfold Shear.pairQ
    rw [setIntegral_congr_fun (measurableSet_E S.P) (fun y hy => by rw [hfs_eq y hy])]
    have hfun : (fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y *
        (fsin N n f₁ y + t * fsin N n f₂ y)) =
        fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y * fsin N n f₁ y +
          t * (S.qOf (lamf * n / N) 0 |y| * S.P.φ y * fsin N n f₂ y) := by ext y; ring
    rw [hfun, integral_add hiQ1s (hiQ2s.const_mul t), integral_const_mul]
  obtain ⟨hre1, him1⟩ := hp₁ n hn
  obtain ⟨hre2, him2⟩ := hp₂ n hn
  unfold Shear.growRe at hre1 hre2 ⊢
  unfold Shear.growIm at him1 him2 ⊢
  dsimp only
  rw [hpairP_c, hpairQ_s, hpairP_s, hpairQ_c, ← hre1, ← hre2, ← him1, ← him2]
  constructor <;> ring

/-- `liftZ` is `2πN`-periodic in `x`. -/
lemma perX_liftZ (S : Shear) (lamf : ℝ) (N : ℕ) (hN : 1 ≤ N) (Ap : Finset ℕ) (α β : ℕ → ℝ) :
    PerX N (liftZ S lamf N Ap α β) := by
  intro p
  unfold liftZ
  refine Finset.sum_congr rfl fun n _ => ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + n * (2 * π) := by
    field_simp
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- `liftZ` is linear in `(α, β)`. -/
lemma liftZ_linear (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (α₁ β₁ α₂ β₂ : ℕ → ℝ)
    (t : ℝ) (p : ℝ × ℝ) :
    liftZ S lamf N Ap (fun n => α₁ n + t * α₂ n) (fun n => β₁ n + t * β₂ n) p =
      liftZ S lamf N Ap α₁ β₁ p + t * liftZ S lamf N Ap α₂ β₂ p := by
  unfold liftZ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => by ring

/-- `liftZ` only depends on `(α, β)` restricted to `Ap`. -/
lemma liftZ_congr_Ap (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) {α₁ β₁ α₂ β₂ : ℕ → ℝ}
    (hα : ∀ n ∈ Ap, α₁ n = α₂ n) (hβ : ∀ n ∈ Ap, β₁ n = β₂ n) (p : ℝ × ℝ) :
    liftZ S lamf N Ap α₁ β₁ p = liftZ S lamf N Ap α₂ β₂ p := by
  unfold liftZ
  refine Finset.sum_congr rfl fun n hn => by rw [hα n hn, hβ n hn]

/-- `ranP` only depends on `(α, β)` restricted to `Ap`. -/
lemma ranP_congr_Ap (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) {α₁ β₁ α₂ β₂ : ℕ → ℝ}
    (hα : ∀ n ∈ Ap, α₁ n = α₂ n) (hβ : ∀ n ∈ Ap, β₁ n = β₂ n) (p : ℝ × ℝ) :
    ranP S lamf N Ap α₁ β₁ p = ranP S lamf N Ap α₂ β₂ p := by
  unfold ranP
  refine Finset.sum_congr rfl fun n hn => by rw [hα n hn, hβ n hn]

/-! ### 3. Minimal Category B4 regularity hypotheses for Lemma `l:join` -/

/-- The three minimal Category B4 classical regularity facts used to wire `Terminal.earlyall`
and `Terminal.terminal` together in Lemma `l:join` (`SQG.join`):
1. `hm_c1`: 2D cylinder Sobolev embedding `H^i(𝕋_N × E) ↪ C¹(𝕋_N × E)` (`i ≥ 4`), upgrading
   continuous `H^{m-1}` traces/solutions (`m - 1 ≥ 7`) to `ContDiffOn ℝ 1`.
2. `liftZ_cont`: continuity of the smooth finite-mode lift `liftZ` on `ℝ × E`.
3. `lateRHS_lin`: pointwise linearity of the linearized evolution operator `lateRHS` in `(F, f)`
   on `C¹ ∩ H^{m-1}` graphs. -/
structure JoinB4 (ϱ : GevreyBump) (S : Shear) (m : ℕ) : Prop where
  hm_c1 : ∀ (N : ℕ) (i : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ),
    1 ≤ N → 4 ≤ i → PerX N f → ContinuousOn f (univ ×ˢ S.P.E) → HmLe N S.P i f A →
    ContDiffOn ℝ 1 f (univ ×ˢ S.P.E)
  liftZ_cont : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ),
    1 ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
    ContinuousOn (liftZ S lamf N Ap α β) (univ ×ˢ S.P.E)
  lateRHS_lin : ∀ C₀ : ℝ, ∃ L₀ : ℝ, ∀ (lv : Level) (lamf ε : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (rf : LateRef),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
    1 ≤ N → rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ ε →
    ∀ s ∈ Icc (lv.se lamf) 0,
    ∀ (F₁ F₂ : ℝ → ℝ × ℝ → ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (t : ℝ),
      PerX N f₁ → PerX N f₂ →
      ContDiffOn ℝ 1 f₁ (univ ×ˢ S.P.E) → ContDiffOn ℝ 1 f₂ (univ ×ˢ S.P.E) →
      (∃ A, HmLe N S.P (m - 1) f₁ A) → (∃ A, HmLe N S.P (m - 1) f₂ A) →
      ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) s (fun q => f₁ q + t * f₂ q) p =
          lateRHS ϱ S.P rf F₁ s f₁ p + t * lateRHS ϱ S.P rf F₂ s f₂ p

/-! ### 4. Complete proof of Lemma `l:join` (`SQG.join`) modulo `JoinB4` -/

private lemma ranPNorm_zero (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) :
    ranPNorm S lamf N Ap (0 : ↥Ap → ℝ × ℝ) = 0 := by
  unfold ranPNorm
  have hsum : (∑ n : ↥Ap, modeWeight S lamf N n.1 *
      (((0 : ↥Ap → ℝ × ℝ) n).1 ^ 2 + ((0 : ↥Ap → ℝ × ℝ) n).2 ^ 2)) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp
  rw [hsum, sqrt_zero]

private lemma eq_zero_of_ranPNorm_le_zero {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    (hw : ∀ n : ↥Ap, 0 < modeWeight S lamf N n.1) {a : ↥Ap → ℝ × ℝ}
    (h : ranPNorm S lamf N Ap a ≤ 0) : a = 0 := by
  have hnn : 0 ≤ ∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hw n).le (by positivity)
  have h0eq : ranPNorm S lamf N Ap a = 0 := le_antisymm h (sqrt_nonneg _)
  have hsum0 : ∑ n : ↥Ap, modeWeight S lamf N n.1 * ((a n).1 ^ 2 + (a n).2 ^ 2) = 0 := by
    have hsq := congr_arg (· ^ 2) h0eq
    unfold ranPNorm at hsq
    rwa [sq_sqrt hnn, zero_pow (by norm_num)] at hsq
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun (n : ↥Ap) _ =>
    mul_nonneg (hw n).le (by positivity))).1 hsum0
  ext n
  · have hn0 := hall0 n (Finset.mem_univ n)
    have hsq0 : (a n).1 ^ 2 + (a n).2 ^ 2 = 0 := (mul_eq_zero.1 hn0).resolve_left (hw n).ne'
    have h1 : (a n).1 ^ 2 = 0 := by nlinarith [sq_nonneg (a n).2]
    exact sq_eq_zero_iff.1 h1
  · have hn0 := hall0 n (Finset.mem_univ n)
    have hsq0 : (a n).1 ^ 2 + (a n).2 ^ 2 = 0 := (mul_eq_zero.1 hn0).resolve_left (hw n).ne'
    have h2 : (a n).2 ^ 2 = 0 := by nlinarith [sq_nonneg (a n).1]
    exact sq_eq_zero_iff.1 h2

private lemma join_const_bounds {L Q Cm_e Cm_t K' B aN : ℝ}
    (hL1 : 1 ≤ L) (hQ1 : 1 ≤ Q) (hK'_ge1 : 1 ≤ K') (hB_nn : 0 ≤ B) (haN_nn : 0 ≤ aN)
    (hcontr : K' * L ^ (24.5 + max Cm_e 0) / Q ≤ 1 / 2)
    (habs2 : 4 * K' * L ^ (24.5 + max Cm_t 0) ≤ Q)
    (habs3 : 4 * L ^ max Cm_t 0 ≤ Q)
    (haN_bd : aN ≤ 2 * K' * L ^ (24.5 : ℝ) * (Q ^ max Cm_e 0 + 1) * B) :
    Q ^ Cm_e * (B + aN) ≤ Q ^ (2 * max Cm_e 0 + 3) * B ∧
    L ^ Cm_t * ((Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B) ≤ Q ^ (2 * max Cm_e 0 + 3) * B := by
  set K_e : ℝ := max Cm_e 0
  set K_t : ℝ := max Cm_t 0
  have hLpos : 0 < L := by linarith
  have hQpos : 0 < Q := by linarith
  have hKe_nn : 0 ≤ K_e := le_max_right _ _
  have hKt_nn : 0 ≤ K_t := le_max_right _ _
  have hQ_ge_Cme : Q ^ Cm_e ≤ Q ^ K_e := Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
  have hL_ge_Cme : L ^ Cm_e ≤ L ^ K_e := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hL_ge_Cmt : L ^ Cm_t ≤ L ^ K_t := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hQ_Ke_ge1 : 1 ≤ Q ^ K_e := Real.one_le_rpow hQ1 hKe_nn
  have hL_Kt_ge1 : 1 ≤ L ^ K_t := Real.one_le_rpow hL1 hKt_nn
  have hL24_ge1 : 1 ≤ L ^ (24.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hQ_ge4 : 4 ≤ Q := by linarith
  have haN_Q : aN ≤ Q ^ (K_e + 1) * B := by
    have hK_le : 4 * K' * L ^ (24.5 : ℝ) ≤ Q := by
      have h1 : L ^ (24.5 : ℝ) ≤ L ^ (24.5 + K_t) := by
        rw [Real.rpow_add hLpos]
        exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hLpos _).le hL_Kt_ge1
      calc 4 * K' * L ^ (24.5 : ℝ) ≤ 4 * K' * L ^ (24.5 + K_t) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ Q := habs2
    calc aN ≤ 2 * K' * L ^ (24.5 : ℝ) * (Q ^ K_e + 1) * B := haN_bd
      _ ≤ 2 * K' * L ^ (24.5 : ℝ) * (2 * Q ^ K_e) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hB_nn
      _ = (4 * K' * L ^ (24.5 : ℝ)) * Q ^ K_e * B := by ring
      _ ≤ Q * Q ^ K_e * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (Real.rpow_pos_of_pos hQpos _).le) hB_nn
      _ = Q ^ (K_e + 1) * B := by rw [Real.rpow_add hQpos, Real.rpow_one]; ring
  have hQ_Ke1_ge1 : 1 ≤ Q ^ (K_e + 1) := by rw [Real.rpow_add hQpos, Real.rpow_one]; nlinarith
  constructor
  · have hsum : B + aN ≤ 2 * Q ^ (K_e + 1) * B := by
      have : B ≤ Q ^ (K_e + 1) * B := le_mul_of_one_le_left hB_nn hQ_Ke1_ge1
      linarith
    have hexp : Q ^ K_e * (Q * Q ^ (K_e + 1)) = Q ^ (2 * K_e + 2) := by
      conv_rhs => rw [show (2 * K_e + 2 : ℝ) = K_e + (1 + (K_e + 1)) by ring,
        Real.rpow_add hQpos, Real.rpow_add hQpos, Real.rpow_one]
    calc Q ^ Cm_e * (B + aN)
        ≤ Q ^ K_e * (2 * Q ^ (K_e + 1) * B) :=
          mul_le_mul hQ_ge_Cme hsum (add_nonneg hB_nn haN_nn) (Real.rpow_pos_of_pos hQpos _).le
      _ ≤ Q ^ K_e * (Q * Q ^ (K_e + 1) * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le) hB_nn)
            (Real.rpow_pos_of_pos hQpos _).le
      _ = (Q ^ K_e * (Q * Q ^ (K_e + 1))) * B := by ring
      _ = Q ^ (2 * K_e + 2) * B := by rw [hexp]
      _ ≤ Q ^ (2 * K_e + 3) * B :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) hB_nn
  · have hLdiv : L ^ Cm_e / Q ≤ 1 := by
      have h1 : L ^ Cm_e ≤ K' * L ^ (24.5 + K_e) := by
        rw [Real.rpow_add hLpos]
        have ha : 1 ≤ K' * L ^ (24.5 : ℝ) := one_le_mul_of_one_le_of_one_le hK'_ge1 hL24_ge1
        calc L ^ Cm_e ≤ L ^ K_e := hL_ge_Cme
          _ ≤ (K' * L ^ (24.5 : ℝ)) * L ^ K_e := le_mul_of_one_le_left (Real.rpow_pos_of_pos hLpos _).le ha
          _ = K' * (L ^ (24.5 : ℝ) * L ^ K_e) := by ring
      have h3 : L ^ Cm_e / Q ≤ 1 / 2 := (div_le_div_of_nonneg_right h1 hQpos.le).trans hcontr
      linarith
    have hterm2 : L ^ Cm_e / Q * aN ≤ Q ^ (K_e + 1) * B :=
      (mul_le_of_le_one_left haN_nn hLdiv).trans haN_Q
    have hQ_Cme_le : Q ^ Cm_e ≤ Q ^ (K_e + 1) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [le_max_left Cm_e 0])
    have hinner : (Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B ≤ 3 * Q ^ (K_e + 1) * B := by
      have h1 : Q ^ Cm_e * B ≤ Q ^ (K_e + 1) * B := mul_le_mul_of_nonneg_right hQ_Cme_le hB_nn
      have h2 : B ≤ Q ^ (K_e + 1) * B := le_mul_of_one_le_left hB_nn hQ_Ke1_ge1
      linarith
    have hnn_in : 0 ≤ (Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B :=
      add_nonneg (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQpos _).le hB_nn)
        (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQpos.le) haN_nn)) hB_nn
    have hexp2 : Q * Q ^ (K_e + 1) = Q ^ (K_e + 2) := by
      conv_rhs => rw [show (K_e + 2 : ℝ) = 1 + (K_e + 1) by ring, Real.rpow_add hQpos, Real.rpow_one]
    calc L ^ Cm_t * ((Q ^ Cm_e * B + L ^ Cm_e / Q * aN) + B)
        ≤ L ^ K_t * (3 * Q ^ (K_e + 1) * B) :=
          mul_le_mul hL_ge_Cmt hinner hnn_in (Real.rpow_pos_of_pos hLpos _).le
      _ = (3 * L ^ K_t) * Q ^ (K_e + 1) * B := by ring
      _ ≤ Q * Q ^ (K_e + 1) * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hQpos _).le) hB_nn
      _ = Q ^ (K_e + 2) * B := by rw [hexp2]
      _ ≤ Q ^ (2 * K_e + 3) * B :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) hB_nn

/-- **Lemma `l:join`** (`sqg.tex` lines 2125–2141), proved completely (0 `sorry`s) from
`Terminal.earlyall`, `Terminal.terminal`, `Passage.lift_proj`, `Terminal.ApStrict.ok`,
`RanPNorm`, and the three minimal Category B4 regularity hypotheses `JoinB4`. -/
theorem join_of_b4 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ)
    (hB4 : JoinB4 ϱ S m) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (cf : Coeffs) (pt : EarlyPert) (rf : LateRef),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      cf.OK cr Cr lv lamf →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm)) →
      ∃ Sol : (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        ∀ F F' : ℝ → ℝ × ℝ → ℝ,
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F' →
          (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol (fun s p => F s p + t * F' s p) s p = Sol F s p + t * Sol F' s p) ∧
          Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F) ∧
          HmContOn N S.P (m - 2) (Icc cf.s0 0) (Sol F) ∧
          MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol F) ∧
          MildSol S.P (Icc (lv.se lamf) 0) (lateRHS ϱ S.P rf F) (Sol F) ∧
          ProjEq S lamf N Ap (Sol F 0) (fun _ => 0) (fun _ => 0) ∧
          ∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) →
            WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
            WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F) (lv.Q ^ Cm * A) := by
  obtain ⟨Pm_e, Cm_e, L0_e, hearly⟩ := earlyall ϱ hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨Pm_t, Cm_t, C'_t, L0_t, hterm⟩ := terminal ϱ hS m hm C₀
  obtain ⟨L0_lp, hlp⟩ := lift_proj hS
  obtain ⟨L0_se, hL0_se, hse_ord⟩ := join_s0_le_se hS cr Cr hcr
  obtain ⟨L0_lin, hlin_b4⟩ := hB4.lateRHS_lin C₀
  set K_e : ℝ := max Cm_e 0
  set K_t : ℝ := max Cm_t 0
  set K' : ℝ := max |C'_t| 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Quantitative thresholds:
  -- (1) Contraction: `K' * L^{24.5 + K_e} / Q ≤ 1/2`.
  obtain ⟨L_c1, hL_c1, hc1⟩ := L_pow_div_Q_le K' (24.5 + K_e)
  -- (2) Constant absorption: `4 * K' * L^{24.5 + K_t} ≤ Q`.
  obtain ⟨L_c2, hL_c2, hc2⟩ := L_pow_le_Q (4 * K') (24.5 + K_t)
  -- (3) Constant absorption: `4 * L^{K_t} ≤ Q`.
  obtain ⟨L_c3, hL_c3, hc3⟩ := L_pow_le_Q 4 K_t
  set Pm : ℝ := max Pm_e Pm_t
  set Cm : ℝ := 2 * K_e + 3
  set L₀ : ℝ := max L0_lin (max (max (max L0_e L0_t) (max L0_lp L0_se)) (max (max L_c1 L_c2) L_c3))
  refine ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap cf pt rf hL hlv hT hN hApS hcf hpt hrf => ?_⟩
  have hL_lin : L0_lin ≤ lv.L := (le_max_left _ _).trans hL
  have hL_rest : max (max (max L0_e L0_t) (max L0_lp L0_se)) (max (max L_c1 L_c2) L_c3) ≤ lv.L :=
    (le_max_right _ _).trans hL
  have hL_e : L0_e ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_t : L0_t ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_lp : L0_lp ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_se : L0_se ≤ lv.L := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_rest)
  have hL_1 : L_c1 ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_rest)
  have hL_2 : L_c2 ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_rest)
  have hL_3 : L_c3 ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans hL_rest)
  have hLe : exp 1 ≤ lv.L := hL0_se.trans hL_se
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp zero_le_one) hLe
  have hLpos : 0 < lv.L := by linarith
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := hlv.Q_eq
  have hQ_ge1 : 1 ≤ lv.Q := by rw [hQ_eq]; exact one_le_exp (sq_nonneg _)
  have hQ_pos : 0 < lv.Q := by linarith
  have hApOK : ApOK S lv lamf N Ap := hApS.ok
  obtain ⟨hs0_le_se, hse_neg⟩ := hse_ord lv lamf q Pv cf hL_se hlv hT hcf
  -- Monotonicity of `pt.OK` and `rf.OK` from `Pm = max Pm_e Pm_t` to `Pm_e`, `Pm_t`:
  have hpt_e : pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_e)) :=
    EarlyPert_OK_mono (Real.rpow_pos_of_pos hQ_pos _).le
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg (le_max_left _ _))) hpt
  have hrf_t : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_t)) :=
    LateRef_OK_mono (Real.rpow_pos_of_pos hLpos _).le
      (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _))) hrf
  -- Obtain the early linear solver `Sol_e` and late terminal solver `hterm'`:
  obtain ⟨Sol_e, hSol_e⟩ := hearly lv lamf q Pv N Ap cf pt hL_e hlv hT hN hApOK hcf hpt_e
  have hterm' := hterm lv lamf q Pv N Ap rf hL_t hlv hT hN hApS hrf_t
  have hlp' := hlp lv lamf q Pv N Ap hL_lp hlv hT hN hApOK
  -- Shorthand for the finite-dimensional coefficient space `V := ↥Ap → ℝ × ℝ` and its norm `‖·‖_V`:
  let V := ↥Ap → ℝ × ℝ
  let αOf : V → ℕ → ℝ := fun a => extCoeff Ap (fun n => (a n).1)
  let βOf : V → ℕ → ℝ := fun a => extCoeff Ap (fun n => (a n).2)
  let normV : V → ℝ := ranPNorm S lamf N Ap
  have hnormV_nn : ∀ a : V, 0 ≤ normV a := fun _ => sqrt_nonneg _
  have hw_pos : ∀ n : ↥Ap, 0 < modeWeight S lamf N n.1 :=
    fun n => modeWeight_pos hS hLpos hT hN hApOK n.2
  -- Key quantitative inequalities at this `lv.L`:
  have hcontr_rate : K' * lv.L ^ (24.5 + K_e) / lv.Q ≤ 1 / 2 := by
    rw [hQ_eq]; exact hc1 lv.L hL_1
  have habs2 : 4 * K' * lv.L ^ (24.5 + K_t) ≤ lv.Q := by
    rw [hQ_eq]; exact hc2 lv.L hL_2
  have habs3 : 4 * lv.L ^ K_t ≤ lv.Q := by
    rw [hQ_eq]; exact hc3 lv.L hL_3
  have hQ_ge_Cme : lv.Q ^ Cm_e ≤ lv.Q ^ K_e :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)
  have hL_ge_Cme : lv.L ^ Cm_e ≤ lv.L ^ K_e :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hL_ge_Cmt : lv.L ^ Cm_t ≤ lv.L ^ K_t :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hQ_Ke_ge1 : 1 ≤ lv.Q ^ K_e := Real.one_le_rpow hQ_ge1 (le_max_right _ _)
  have hL_Kt_ge1 : 1 ≤ lv.L ^ K_t := Real.one_le_rpow hL1 (le_max_right _ _)
  have hL24_ge1 : 1 ≤ lv.L ^ (24.5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  -- For any admissible source `F` on `[cf.s0, 0]` and any `a : V`, `fI(F, a) := Sol_e F (αOf a) (βOf a) se - liftZ a`
  -- satisfies ALL hypotheses of `terminal` at `i = m - 1` (and at `i = m` whenever `F` has `WHmLe m`).
  let fIOf : (ℝ → ℝ × ℝ → ℝ) → V → ℝ × ℝ → ℝ := fun F a p =>
    Sol_e F (αOf a) (βOf a) (lv.se lamf) p - liftZ S lamf N Ap (αOf a) (βOf a) p
  have hfI_ok : ∀ (F : ℝ → ℝ × ℝ → ℝ) (a : V) (i : ℕ) (A₁ : ℝ),
      (i = m - 1 ∨ i = m) → 0 ≤ A₁ →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
      WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A₁ →
      HmGraph N S.P i (fIOf F a) (lv.Q ^ Cm_e * A₁ + lv.L ^ Cm_e / lv.Q * normV a) ∧
      ProjEq S lamf N Ap (fIOf F a) (fun _ => 0) (fun _ => 0) := by
    intro F a i A₁ hi hA₁ hF_src hF_bd
    have hF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF_src
    have hSe := hSol_e F F (αOf a) (βOf a) (αOf a) (βOf a) hF_e hF_e
    have hF_bd_e : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ :=
      ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hF_bd).1
    have hran_bd : HmLe N S.P 0 (ranP S lamf N Ap (αOf a) (βOf a)) (normV a) :=
      HmLe_ranP_of_ranPNorm hS hLpos hT hN hApOK a
    have halign := (hSe.2.2.2.2.2.2 i A₁ (normV a) hi hA₁ (hnormV_nn a) hF_bd_e hran_bd).2
    have hper_u : PerX N (Sol_e F (αOf a) (βOf a) (lv.se lamf)) :=
      hSe.2.1.per (lv.se lamf) ⟨hs0_le_se, le_rfl⟩
    have hper_l : PerX N (liftZ S lamf N Ap (αOf a) (βOf a)) :=
      perX_liftZ S lamf N hN Ap (αOf a) (βOf a)
    have hper_fI : PerX N (fIOf F a) := fun p => by
      dsimp [fIOf]; rw [hper_u p, hper_l p]
    have hcont_u : ContinuousOn (Sol_e F (αOf a) (βOf a) (lv.se lamf)) (univ ×ˢ S.P.E) :=
      hSe.2.1.cont (lv.se lamf) ⟨hs0_le_se, le_rfl⟩
    have hcont_l : ContinuousOn (liftZ S lamf N Ap (αOf a) (βOf a)) (univ ×ˢ S.P.E) :=
      hB4.liftZ_cont lv lamf q Pv N Ap (αOf a) (βOf a) hL1 hlv hT hN hApOK
    have hcont_fI : ContinuousOn (fIOf F a) (univ ×ˢ S.P.E) := hcont_u.sub hcont_l
    have hi4 : 4 ≤ i := by omega
    have hc1_fI : ContDiffOn ℝ 1 (fIOf F a) (univ ×ˢ S.P.E) :=
      hB4.hm_c1 N i (fIOf F a) _ hN hi4 hper_fI hcont_fI halign
    have hproj_u : ProjEq S lamf N Ap (Sol_e F (αOf a) (βOf a) (lv.se lamf)) (αOf a) (βOf a) :=
      hSe.2.2.2.2.1
    have hproj_l : ProjEq S lamf N Ap (liftZ S lamf N Ap (αOf a) (βOf a)) (αOf a) (βOf a) :=
      hlp' (αOf a) (βOf a)
    have hproj_fI : ProjEq S lamf N Ap (fIOf F a) (fun _ => 0) (fun _ => 0) := by
      have h1 := ProjEq_linear_comb hS hLpos hT hN hApOK (-1 : ℝ) hcont_u hcont_l hproj_u hproj_l
      have hfun : (fun p => Sol_e F (αOf a) (βOf a) (lv.se lamf) p +
          (-1 : ℝ) * liftZ S lamf N Ap (αOf a) (βOf a) p) = fIOf F a := by ext p; dsimp [fIOf]; ring
      have h0a : (fun n => αOf a n + (-1 : ℝ) * αOf a n) = fun _ => 0 := by ext n; ring
      have h0b : (fun n => βOf a n + (-1 : ℝ) * βOf a n) = fun _ => 0 := by ext n; ring
      rwa [hfun, h0a, h0b] at h1
    exact ⟨⟨hper_fI, hc1_fI, halign⟩, hproj_fI⟩
  -- For any `F` with `Src (m - 1)` on `[cf.s0, 0]` and any `a : V`, solve `terminal` at `i = m - 1`!
  have hsolve_late : ∀ (F : ℝ → ℝ × ℝ → ℝ) (a : V),
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
      ∃ (v : ℝ → ℝ × ℝ → ℝ) (b : V),
        IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F a) F v (αOf b) (βOf b) ∧
        (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
          IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F a) F f' α' β' →
          (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = v s p) ∧
          ∀ n ∈ Ap, α' n = αOf b n ∧ β' n = βOf b n) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 (fIOf F a) A₁ →
          WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          normV b ≤ K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
        (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P (m - 1) (fIOf F a) A₁ →
          WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
          WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) v
            (lv.L ^ Cm_t * (A₁ + A₂))) := by
    intro F a hF_src
    obtain ⟨A₀, hA₀⟩ := hF_src.bdd
    have hA₀' : WHmLe N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F |A₀| := fun s hs =>
      HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hA₀ s hs)
    obtain ⟨hgr, hpr⟩ := hfI_ok F a (m - 1) |A₀| (Or.inl rfl) (abs_nonneg A₀) hF_src hA₀'
    have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF_src
    obtain ⟨v, α, β, hts, huniq, hlow, hhigh⟩ :=
      hterm' (m - 1) (fIOf F a) F _ (Or.inl rfl) hgr hpr hF_l
    let b : V := fun n => (α n.1, β n.1)
    have hα_eq : ∀ n ∈ Ap, αOf b n = α n := fun n hn => extCoeff_mem Ap _ hn
    have hβ_eq : ∀ n ∈ Ap, βOf b n = β n := fun n hn => extCoeff_mem Ap _ hn
    have hts' : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F a) F v (αOf b) (βOf b) :=
      ⟨hts.src, hts.cont, hts.eqn,
        fun p hp => by rw [hts.init p hp, liftZ_congr_Ap S lamf N Ap hα_eq hβ_eq p], hts.final⟩
    refine ⟨v, b, hts', fun f' α' β' hts2 => ?_, fun A₁ A₂ hA1 hA2 h1 h2 => ?_, hhigh⟩
    · obtain ⟨hf_eq, hab_eq⟩ := huniq f' α' β' hts2
      exact ⟨hf_eq, fun n hn => by rw [hα_eq n hn, hβ_eq n hn]; exact hab_eq n hn⟩
    · have hlow2 := (hlow A₁ A₂ hA1 hA2 h1 h2).2
      have hcongr : ranP S lamf N Ap (αOf b) (βOf b) = ranP S lamf N Ap α β :=
        funext fun p => ranP_congr_Ap S lamf N Ap hα_eq hβ_eq p
      rw [← hcongr] at hlow2
      have hsq : (C'_t * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 ≤
          (K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← sq_abs C'_t]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)) (sq_nonneg _)
      exact ranPNorm_le_of_HmLe hS hLpos hT hN hApOK b
        (mul_nonneg (mul_nonneg hK'_pos.le (Real.rpow_pos_of_pos hLpos _).le) (add_nonneg hA1 hA2))
        (HmLe_mono_sq hsq hlow2)
  -- Pick canonical `vOf F a` and `bOf F a` via `Classical.choose` on `hsolve_late`:
  classical
  let vOf : (ℝ → ℝ × ℝ → ℝ) → V → ℝ → ℝ × ℝ → ℝ := fun F a =>
    if h : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F then (hsolve_late F a h).choose
    else fun _ _ => 0
  let bOf : (ℝ → ℝ × ℝ → ℝ) → V → V := fun F a =>
    if h : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F then (hsolve_late F a h).choose_spec.choose
    else 0
  have hvb_spec : ∀ F a (h : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F),
      IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F a) F (vOf F a) (αOf (bOf F a)) (βOf (bOf F a)) ∧
      (∀ (f' : ℝ → ℝ × ℝ → ℝ) (α' β' : ℕ → ℝ),
        IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F a) F f' α' β' →
        (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f' s p = vOf F a s p) ∧
        ∀ n ∈ Ap, α' n = αOf (bOf F a) n ∧ β' n = βOf (bOf F a) n) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P 0 (fIOf F a) A₁ →
        WHmLe N S.P 0 (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
        normV (bOf F a) ≤ K' * lv.L ^ (24.5 : ℝ) * (A₁ + A₂)) ∧
      (∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ → HmLe N S.P (m - 1) (fIOf F a) A₁ →
        WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F A₂ →
        WHmLe N S.P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (vOf F a)
          (lv.L ^ Cm_t * (A₁ + A₂))) := by
    intro F a h
    have hsp := (hsolve_late F a h).choose_spec.choose_spec
    have hv : vOf F a = (hsolve_late F a h).choose := by simp only [vOf, h, ↓reduceDIte]
    have hb : bOf F a = (hsolve_late F a h).choose_spec.choose := by simp only [bOf, h, ↓reduceDIte]
    rw [hv, hb]; exact hsp
  -- Linearity of `(F, a) ↦ (vOf F a, bOf F a)` via uniqueness in `terminal`!
  have hvb_lin : ∀ (F₁ F₂ : ℝ → ℝ × ℝ → ℝ) (a₁ a₂ : V) (t : ℝ)
      (hF₁ : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₁)
      (hF₂ : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂),
      (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        vOf (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂) s p =
          vOf F₁ a₁ s p + t * vOf F₂ a₂ s p) ∧
      bOf (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂) = bOf F₁ a₁ + t • bOf F₂ a₂ := by
    intro F₁ F₂ a₁ a₂ t hF₁ hF₂
    have hF12 : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => F₁ s p + t * F₂ s p) :=
      Src_add (fun s _ => Wstar_nonneg lv lamf α₀ s) hF₁ (Src_smul t hF₂)
    have hsp1 := (hvb_spec F₁ a₁ hF₁).1
    have hsp2 := (hvb_spec F₂ a₂ hF₂).1
    have hα_lin : ∀ n, αOf (a₁ + t • a₂) n = αOf a₁ n + t * αOf a₂ n := fun n => by
      by_cases hn : n ∈ Ap
      · simp only [αOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [αOf, extCoeff, hn]
    have hβ_lin : ∀ n, βOf (a₁ + t • a₂) n = βOf a₁ n + t * βOf a₂ n := fun n => by
      by_cases hn : n ∈ Ap
      · simp only [βOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [βOf, extCoeff, hn]
    -- Build `IsTerminalSol` for `(v₁ + t v₂, b₁ + t b₂)`!
    let v12 : ℝ → ℝ × ℝ → ℝ := fun s p => vOf F₁ a₁ s p + t * vOf F₂ a₂ s p
    have hts12 : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1)
        (fIOf (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂))
        (fun s p => F₁ s p + t * F₂ s p) v12
        (fun n => αOf (bOf F₁ a₁) n + t * αOf (bOf F₂ a₂) n)
        (fun n => βOf (bOf F₁ a₁) n + t * βOf (bOf F₂ a₂) n) := by
      refine ⟨Src_add (fun _ _ => (exp_pos _).le) hsp1.src (Src_smul t hsp2.src),
        HmContOn_add hsp1.cont (HmContOn_smul t hsp2.cont), ?_, ?_, ?_⟩
      · -- `MildSol` via `hB4.lateRHS_lin`:
        intro s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi1, heq1⟩ := hsp1.eqn s₁ hs₁ s₂ hs₂ p hp
        obtain ⟨hi2, heq2⟩ := hsp2.eqn s₁ hs₁ s₂ hs₂ p hp
        have hlin_pt : ∀ σ ∈ Icc (lv.se lamf) 0,
            lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p =
              lateRHS ϱ S.P rf F₁ σ (vOf F₁ a₁ σ) p + t * lateRHS ϱ S.P rf F₂ σ (vOf F₂ a₂ σ) p := by
          intro σ hσ
          obtain ⟨B₁, hB₁⟩ := hsp1.src.bdd
          obtain ⟨B₂, hB₂⟩ := hsp2.src.bdd
          have hc1_1 := hB4.hm_c1 N (m - 1) (vOf F₁ a₁ σ) _ hN (by omega)
            (hsp1.src.per σ hσ) (hsp1.src.cont σ hσ) (hB₁ σ hσ)
          have hc1_2 := hB4.hm_c1 N (m - 1) (vOf F₂ a₂ σ) _ hN (by omega)
            (hsp2.src.per σ hσ) (hsp2.src.cont σ hσ) (hB₂ σ hσ)
          exact hlin_b4 lv lamf (lv.L ^ (-Pm_t)) q Pv N rf hL_lin hlv hT hN hrf_t σ hσ F₁ F₂
            (vOf F₁ a₁ σ) (vOf F₂ a₂ σ) t (hsp1.src.per σ hσ) (hsp2.src.per σ hσ)
            hc1_1 hc1_2 ⟨_, hB₁ σ hσ⟩ ⟨_, hB₂ σ hσ⟩ p hp
        have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
        have hae : EqOn (fun σ => lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p)
            (fun σ => lateRHS ϱ S.P rf F₁ σ (vOf F₁ a₁ σ) p +
              t * lateRHS ϱ S.P rf F₂ σ (vOf F₂ a₂ σ) p) (uIcc s₁ s₂) :=
          fun σ hσ => hlin_pt σ (hsub hσ)
        have hint : IntervalIntegrable
            (fun σ => lateRHS ϱ S.P rf (fun σ q => F₁ σ q + t * F₂ σ q) σ (v12 σ) p) volume s₁ s₂ := by
          have hsum := hi1.add (hi2.const_mul t)
          rw [intervalIntegrable_iff] at hsum ⊢
          exact hsum.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ =>
            (hae (Ioc_subset_Icc_self hσ)).symm)
        refine ⟨hint, ?_⟩
        rw [intervalIntegral.integral_congr hae,
          intervalIntegral.integral_add hi1 (hi2.const_mul t),
          intervalIntegral.integral_const_mul, ← heq1, ← heq2]
        dsimp only [v12]; ring
      · -- `init`:
        intro p hp
        have hF1_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₁
        have hF2_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF₂
        have hSe_lin := (hSol_e F₁ F₂ (αOf a₁) (βOf a₁) (αOf a₂) (βOf a₂) hF1_e hF2_e).1
          t (lv.se lamf) ⟨hs0_le_se, le_rfl⟩ p hp
        have hα_fun : αOf (a₁ + t • a₂) = fun n => αOf a₁ n + t * αOf a₂ n := funext hα_lin
        have hβ_fun : βOf (a₁ + t • a₂) = fun n => βOf a₁ n + t * βOf a₂ n := funext hβ_lin
        dsimp [v12, fIOf]
        rw [hsp1.init p hp, hsp2.init p hp, hα_fun, hβ_fun, hSe_lin,
          liftZ_linear, liftZ_linear]
        dsimp [fIOf]; ring
      · -- `final`:
        have h0 := ProjEq_linear_comb hS hLpos hT hN hApOK t
          (hsp1.src.cont 0 ⟨hse_neg.le, le_rfl⟩) (hsp2.src.cont 0 ⟨hse_neg.le, le_rfl⟩)
          hsp1.final hsp2.final
        have h0f : (fun _ : ℕ => (0 : ℝ) + t * 0) = fun _ => 0 := by ext _; ring
        rwa [h0f] at h0
    obtain ⟨hv_eq, hb_eq⟩ := (hvb_spec (fun s p => F₁ s p + t * F₂ s p) (a₁ + t • a₂) hF12).2.1
      v12 _ _ hts12
    refine ⟨fun s hs p hp => (hv_eq s hs p hp).symm, ?_⟩
    ext ⟨n, hn⟩
    · have h1 := (hb_eq n hn).1
      dsimp only [αOf] at h1
      rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h1
      exact h1.symm
    · have h2 := (hb_eq n hn).2
      dsimp only [βOf] at h2
      rw [extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn, extCoeff_mem Ap _ hn] at h2
      exact h2.symm
  -- Build the linear contraction operator `T : V →ₗ[ℝ] V`, `T a = bOf 0 a`!
  have h0_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun _ _ => 0) :=
    Src_zero_fun N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀)
  let Tlin : V →ₗ[ℝ] V :=
    { toFun := fun a => bOf (fun _ _ => 0) a
      map_add' := fun a₁ a₂ => by
        have h := (hvb_lin (fun _ _ => 0) (fun _ _ => 0) a₁ a₂ 1 h0_src h0_src).2
        have h0 : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + 1 * 0) = fun _ _ => 0 := by ext _ _; ring
        simpa [h0] using h
      map_smul' := fun r a => by
        have h := (hvb_lin (fun _ _ => 0) (fun _ _ => 0) 0 a r h0_src h0_src).2
        have h0 : (fun (_ : ℝ) (_ : ℝ × ℝ) => (0 : ℝ) + r * 0) = fun _ _ => 0 := by ext _ _; ring
        have hb0 : bOf (fun _ _ => 0) 0 = 0 := by
          have hgr0 := (hfI_ok (fun _ _ => 0) 0 (m - 1) 0 (Or.inl rfl) le_rfl h0_src
            (fun _ _ => HmLe_zero_fun _ _ _ _)).1.bound
          rw [show normV 0 = 0 from ranPNorm_zero S lamf N Ap, mul_zero, mul_zero, add_zero] at hgr0
          have hbd0 := (hvb_spec (fun _ _ => 0) 0 h0_src).2.2.1 0 0 le_rfl le_rfl
            (HmLe_mono_m (Nat.zero_le _) hgr0) (fun _ _ => HmLe_zero_fun _ _ _ _)
          rw [add_zero, mul_zero] at hbd0
          exact eq_zero_of_ranPNorm_le_zero hw_pos hbd0
        simpa [h0, hb0] using h }
  -- Prove contraction bound `normV (Tlin a) ≤ (1/2) * normV a`!
  have hT_contr : ∀ a : V, normV (Tlin a) ≤ (1 / 2 : ℝ) * normV a := by
    intro a
    have hgr := (hfI_ok (fun _ _ => 0) a (m - 1) 0 (Or.inl rfl) le_rfl h0_src
      (fun _ _ => HmLe_zero_fun _ _ _ _)).1.bound
    rw [mul_zero, zero_add] at hgr
    have hgr0 : HmLe N S.P 0 (fIOf (fun _ _ => 0) a) (lv.L ^ Cm_e / lv.Q * normV a) :=
      HmLe_mono_m (Nat.zero_le _) hgr
    have hbd := (hvb_spec (fun _ _ => 0) a h0_src).2.2.1 (lv.L ^ Cm_e / lv.Q * normV a) 0
      (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn a)) le_rfl
      hgr0 (fun _ _ => HmLe_zero_fun _ _ _ _)
    rw [add_zero] at hbd
    have hstep : K' * lv.L ^ (24.5 : ℝ) * (lv.L ^ Cm_e / lv.Q * normV a) ≤
        (K' * lv.L ^ (24.5 + K_e) / lv.Q) * normV a := by
      have hpow : lv.L ^ (24.5 : ℝ) * lv.L ^ Cm_e ≤ lv.L ^ (24.5 + K_e) := by
        rw [Real.rpow_add hLpos]
        exact mul_le_mul_of_nonneg_left hL_ge_Cme (Real.rpow_pos_of_pos hLpos _).le
      have heq : K' * lv.L ^ (24.5 : ℝ) * (lv.L ^ Cm_e / lv.Q * normV a) =
          (K' * (lv.L ^ (24.5 : ℝ) * lv.L ^ Cm_e) / lv.Q) * normV a := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK'_pos.le) hQ_pos.le)
        (hnormV_nn a)
    exact hbd.trans (hstep.trans (mul_le_mul_of_nonneg_right hcontr_rate (hnormV_nn a)))
  -- Invert `I - Tlin` via `join_affine_contraction`!
  obtain ⟨invT, hinv_fix, hinv_bd⟩ := join_affine_contraction (fun n : ↥Ap => modeWeight S lamf N n.1)
    hw_pos Tlin hT_contr
  let aStar : (ℝ → ℝ × ℝ → ℝ) → V := fun F => invT (bOf F 0)
  -- Fixed point identity: `bOf F (aStar F) = aStar F`!
  have haStar_fix : ∀ F, Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
      bOf F (aStar F) = aStar F := by
    intro F hF
    have hlin := (hvb_lin F (fun _ _ => 0) 0 (aStar F) 1 hF h0_src).2
    have hF_eq : (fun s p => F s p + 1 * (0 : ℝ)) = F := by ext s p; ring
    have ha_eq : (0 : V) + (1 : ℝ) • aStar F = aStar F := by simp
    rw [hF_eq, ha_eq] at hlin
    rw [hlin]
    simpa [Tlin, aStar] using hinv_fix (bOf F 0)
  -- Linearity of `aStar F`:
  have haStar_lin : ∀ F₁ F₂ t,
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₁ →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂ →
      aStar (fun s p => F₁ s p + t * F₂ s p) = aStar F₁ + t • aStar F₂ := by
    intro F₁ F₂ t hF₁ hF₂
    have hlin := (hvb_lin F₁ F₂ 0 0 t hF₁ hF₂).2
    have h00 : (0 : V) + t • (0 : V) = 0 := by simp
    rw [h00] at hlin
    dsimp [aStar]
    rw [hlin, map_add, map_smul]
  -- Define the glued solution `Sol F`:
  let Sol : (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ := fun F s p =>
    if s ≤ lv.se lamf then Sol_e F (αOf (aStar F)) (βOf (aStar F)) s p
    else vOf F (aStar F) s p
  refine ⟨Sol, fun F F' hF hF' => ?_⟩
  have hF_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF
  have hF'_e := Src_Wstar_early hα₀.le hLpos.le hs0_le_se hse_neg.le hF'
  have hF_l := Src_Wstar_late hα₀.le hLpos.le hs0_le_se hse_neg.le hF
  have hSe := hSol_e F F (αOf (aStar F)) (βOf (aStar F)) (αOf (aStar F)) (βOf (aStar F)) hF_e hF_e
  have hts := (hvb_spec F (aStar F) hF).1
  -- Exact agreement at the joining time `s_e` on `S.P.E`:
  have hmatch_se : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      vOf F (aStar F) (lv.se lamf) p = Sol_e F (αOf (aStar F)) (βOf (aStar F)) (lv.se lamf) p := by
    intro p hp
    rw [hts.init p hp, haStar_fix F hF]
    dsimp [fIOf]; ring
  -- Helper: `Sol F s p = Sol_e ... s p` on `𝓘` and `Sol F s p = vOf ... s p` on `𝒥` (for `p.2 ∈ S.P.E`).
  have hSol_on_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), Sol F s = Sol_e F (αOf (aStar F)) (βOf (aStar F)) s := by
    intro s hs; ext p; dsimp [Sol]; exact ite_eq_left_iff.2 fun h => absurd hs.2 h
  have hSol_on_J_gt : ∀ s ∈ Ioc (lv.se lamf) 0, Sol F s = vOf F (aStar F) s := by
    intro s hs; ext p; dsimp [Sol]; exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 hs.1)
  have hSol_on_J_E : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      Sol F s p = vOf F (aStar F) s p := by
    intro s hs p hp
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · dsimp [Sol]; rw [ite_eq_left_iff.2 fun h => absurd le_rfl h, ← hmatch_se p hp]
    · rw [hSol_on_J_gt s ⟨hgt, hs.2⟩]
  -- Prove the weighted `H^i` estimate for BOTH `i = m - 1` and `i = m` first (so `Src` can reuse it):
  have hwhm_bound : ∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) →
      WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
      WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F) (lv.Q ^ Cm * A) := by
    intro i A hi hFA
    set B : ℝ := |A|
    have hB_nn : 0 ≤ B := abs_nonneg A
    have hFB : WHmLe N S.P i (Icc cf.s0 0) (lv.Wstar lamf α₀) F B := fun s hs =>
      HmLe_mono_sq (by rw [mul_pow, mul_pow, sq_abs]) (hFA s hs)
    have hFB_e : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F B :=
      ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hFB).1
    have hFB_l : WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F B :=
      ((WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).1 hFB).2
    -- Step 1: Bound `normV (aStar F) ≤ 2 * K' * L^{24.5} * (Q^{K_e} + 1) * B`!
    have hfI0_bd : HmLe N S.P 0 (fIOf F 0) (lv.Q ^ Cm_e * B) := by
      have hgr0 := (hfI_ok F 0 i B hi hB_nn hF hFB).1.bound
      rw [show normV 0 = 0 from ranPNorm_zero S lamf N Ap, mul_zero, add_zero] at hgr0
      exact HmLe_mono_m (Nat.zero_le _) hgr0
    have hb0_bd : normV (bOf F 0) ≤ K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ Cm_e * B + B) :=
      (hvb_spec F 0 hF).2.2.1 (lv.Q ^ Cm_e * B) B
        (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn) hB_nn
        hfI0_bd (WHmLe_mono_m (Nat.zero_le _) hFB_l)
    have haStar_bd : normV (aStar F) ≤ 2 * K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ K_e + 1) * B := by
      have h1 : normV (aStar F) ≤ 2 * normV (bOf F 0) := hinv_bd (bOf F 0)
      have h2 : lv.Q ^ Cm_e * B + B ≤ (lv.Q ^ K_e + 1) * B := by
        have := mul_le_mul_of_nonneg_right hQ_ge_Cme hB_nn; linarith
      calc normV (aStar F) ≤ 2 * normV (bOf F 0) := h1
        _ ≤ 2 * (K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ Cm_e * B + B)) :=
            mul_le_mul_of_nonneg_left hb0_bd zero_le_two
        _ ≤ 2 * (K' * lv.L ^ (24.5 : ℝ) * ((lv.Q ^ K_e + 1) * B)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK'_pos.le (Real.rpow_pos_of_pos hLpos _).le))
              zero_le_two
        _ = 2 * K' * lv.L ^ (24.5 : ℝ) * (lv.Q ^ K_e + 1) * B := by ring
    obtain ⟨hC_early_le, hC_late_le⟩ :=
      join_const_bounds hL1 hQ_ge1 (le_max_right |C'_t| 1) hB_nn (hnormV_nn (aStar F))
        hcontr_rate habs2 habs3 haStar_bd
    -- Step 2: Early interval `𝓘` bound `≤ Q^{Cm} * B`:
    have hI_bd : WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol F) (lv.Q ^ Cm * B) := by
      have hran := HmLe_ranP_of_ranPNorm hS hLpos hT hN hApOK (aStar F)
      have hSe_bd := (hSe.2.2.2.2.2.2 i B (normV (aStar F)) hi hB_nn (hnormV_nn (aStar F)) hFB_e hran).1
      refine WHmLe_congr_E (fun s hs _ _ => (congr_fun (hSol_on_I s hs) _).symm) ?_
      exact WHmLe_mono_C (fun _ _ => (exp_pos _).le)
        (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (add_nonneg hB_nn (hnormV_nn _)))
        hC_early_le hSe_bd
    -- Step 3: Late interval `𝒥` bound `≤ Q^{Cm} * B` (handles BOTH `i = m - 1` and `i = m` via uniqueness!):
    have hJ_bd : WHmLe N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Sol F) (lv.Q ^ Cm * B) := by
      obtain ⟨hgr_i, hpr_i⟩ := hfI_ok F (aStar F) i B hi hB_nn hF hFB
      have hF_l_i : Src N S.P i (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) F :=
        ⟨hF_l.per, hF_l.cont, hF_l.meas, ⟨B, hFB_l⟩⟩
      obtain ⟨vi, αi, βi, htsi, _, _, hhigh_i⟩ :=
        hterm' i (fIOf F (aStar F)) F _ hi hgr_i hpr_i hF_l_i
      have hm1_le_i : m - 1 ≤ i := by omega
      have htsi_m1 : IsTerminalSol ϱ S lv lamf N Ap rf (m - 1) (fIOf F (aStar F)) F vi αi βi :=
        ⟨Src_mono_m hm1_le_i htsi.src, HmContOn_mono_m (Nat.sub_le_sub_right hm1_le_i 1) htsi.cont,
          htsi.eqn, htsi.init, htsi.final⟩
      have hvi_eq : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          vi s p = vOf F (aStar F) s p :=
        ((hvb_spec F (aStar F) hF).2.1 vi αi βi htsi_m1).1
      have hvi_bd := hhigh_i (lv.Q ^ Cm_e * B + lv.L ^ Cm_e / lv.Q * normV (aStar F)) B
        (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn)
          (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _)))
        hB_nn hgr_i.bound hFB_l
      refine WHmLe_congr_E (fun s hs p hp => (hvi_eq s hs p hp).trans (hSol_on_J_E s hs p hp).symm) ?_
      exact WHmLe_mono_C (fun _ _ => (exp_pos _).le)
        (mul_nonneg (Real.rpow_pos_of_pos hLpos _).le
          (add_nonneg (add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hB_nn)
            (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hLpos _).le hQ_pos.le) (hnormV_nn _))) hB_nn))
        hC_late_le hvi_bd
    have hboth := (WHmLe_Wstar_iff hα₀.le hLpos.le hs0_le_se hse_neg.le).2 ⟨hI_bd, hJ_bd⟩
    intro s hs
    exact HmLe_mono_sq (by rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]) (hboth s hs)
  -- Assemble all 7 conclusions of `SQG.join`!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hwhm_bound⟩
  · -- (1) Linearity of `Sol`:
    intro t s hs p hp
    have hlin_a := haStar_lin F F' t hF hF'
    have hα_eq : αOf (aStar (fun s p => F s p + t * F' s p)) =
        fun n => αOf (aStar F) n + t * αOf (aStar F') n := by
      ext n; rw [hlin_a]; by_cases hn : n ∈ Ap
      · simp only [αOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [αOf, extCoeff, hn]
    have hβ_eq : βOf (aStar (fun s p => F s p + t * F' s p)) =
        fun n => βOf (aStar F) n + t * βOf (aStar F') n := by
      ext n; rw [hlin_a]; by_cases hn : n ∈ Ap
      · simp only [βOf, extCoeff, hn, ↓reduceDIte]; rfl
      · simp [βOf, extCoeff, hn]
    dsimp [Sol]
    split_ifs with hle
    · rw [hα_eq, hβ_eq]
      exact (hSol_e F F' (αOf (aStar F)) (βOf (aStar F)) (αOf (aStar F')) (βOf (aStar F'))
        hF_e hF'_e).1 t s ⟨hs.1, hle⟩ p hp
    · rw [hlin_a]
      exact (hvb_lin F F' (aStar F) (aStar F') t hF hF').1 s ⟨(not_le.1 hle).le, hs.2⟩ p hp
  · -- (2) `Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol F)`:
    have hunion : Icc cf.s0 0 = Icc cf.s0 (lv.se lamf) ∪ Icc (lv.se lamf) 0 :=
      (Icc_union_Icc_eq_Icc hs0_le_se hse_neg.le).symm
    obtain ⟨A₀, hA₀⟩ := hF.bdd
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun p hp => ?_, ⟨lv.Q ^ Cm * A₀, hwhm_bound (m - 1) A₀ (Or.inl rfl) hA₀⟩⟩
    · rcases le_total s (lv.se lamf) with hle | hge
      · rw [hSol_on_I s ⟨hs.1, hle⟩]; exact hSe.2.1.per s ⟨hs.1, hle⟩
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hSol_on_I _ ⟨hs0_le_se, le_rfl⟩]; exact hSe.2.1.per _ ⟨hs0_le_se, le_rfl⟩
        · rw [hSol_on_J_gt s ⟨hgt, hs.2⟩]; exact hts.src.per s ⟨hge, hs.2⟩
    · rcases le_total s (lv.se lamf) with hle | hge
      · rw [hSol_on_I s ⟨hs.1, hle⟩]; exact hSe.2.1.cont s ⟨hs.1, hle⟩
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hSol_on_I _ ⟨hs0_le_se, le_rfl⟩]; exact hSe.2.1.cont _ ⟨hs0_le_se, le_rfl⟩
        · rw [hSol_on_J_gt s ⟨hgt, hs.2⟩]; exact hts.src.cont s ⟨hge, hs.2⟩
    · rw [hunion]
      refine aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩
      · exact (hSe.2.1.meas p hp).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [hSol_on_I s hs])
      · exact (hts.src.meas p hp).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hSol_on_J_E s hs p hp).symm)
  · -- (3) `HmContOn N S.P (m - 2) (Icc cf.s0 0) (Sol F)`:
    refine HmContOn_glue hs0_le_se hse_neg.le ?_ ?_
    · refine HmContOn_congr_E (fun s hs _ _ => (congr_fun (hSol_on_I s hs) _).symm) ?_
      exact HmContOn_mono_m (by omega) hSe.2.2.1
    · refine HmContOn_congr_E (fun s hs p hp => (hSol_on_J_E s hs p hp).symm) ?_
      exact HmContOn_mono_m (by omega) hts.cont
  · -- (4) `MildSol` on `𝓘`:
    intro s₁ hs₁ s₂ hs₂ p hp
    obtain ⟨hi, heq⟩ := hSe.2.2.2.1 s₁ hs₁ s₂ hs₂ p hp
    have hsub : uIcc s₁ s₂ ⊆ Icc cf.s0 (lv.se lamf) := uIcc_subset_Icc hs₁ hs₂
    have hae : EqOn (fun σ => earlyRHS ϱ S.P cf pt F σ (Sol F σ) p)
        (fun σ => earlyRHS ϱ S.P cf pt F σ (Sol_e F (αOf (aStar F)) (βOf (aStar F)) σ) p)
        (uIcc s₁ s₂) := fun σ hσ => by dsimp only; rw [hSol_on_I σ (hsub hσ)]
    refine ⟨hi.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
        (hae (uIoc_subset_uIcc hσ)).symm), ?_⟩
    rw [hSol_on_I s₂ hs₂, hSol_on_I s₁ hs₁, intervalIntegral.integral_congr hae, heq]
  · -- (5) `MildSol` on `𝒥`:
    exact MildSol_congr_endpoint_left hts.eqn hSol_on_J_gt
      (fun p hp => hSol_on_J_E (lv.se lamf) ⟨le_rfl, hse_neg.le⟩ p hp)
  · -- (6) `ProjEq S lamf N Ap (Sol F 0) 0 0`:
    have h0 : Sol F 0 = vOf F (aStar F) 0 := hSol_on_J_gt 0 ⟨hse_neg, le_rfl⟩
    rw [h0]
    exact hts.final

end SQG.Nonlinear
