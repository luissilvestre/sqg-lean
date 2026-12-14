/-
Concrete instantiation of `(B5.3)` of `SlowB5` (`sqg.tex` §12, lines 2345–2369):
* `LateSpace P m L1 j := WienerPer (slowN L1 j) (rhoLate L1 j) (JetC (m + 2) P.lo P.hi)`
* `LateSym P m L1 j := {x | IsRealPer x ∧ IsOddPer x ∧ HasFreqSupportPer (slowN L1 j) (Lambda3 L1 j) x}`
* Periodized initial datum `ZiFun` (`perLineToPer`), projected late ODE RHS `GbFun`, and
  physical-space periodic graph evaluation `evalPerGraph`
* Complete proofs of ALL `(B5.3)` obligations:
  - `Sb_zero`, `Sb_closed`, `Sb_add`, `Sb_smul`,
  - `Rb_pos`, `M0_nn`, `LG_nn`, `Ls_pos`, `Ls_bd`, `hsmall_b0`, `hsmall_bL`,
  - `Zi_bd`, `Zi_sym`, `Zi_tendsto`,
  - `Gb_zero`, `Gb_lip`, `Gb_sym`, `Gb_cont`, `Gb_tendsto`,
  - `evalB_linear`, `evalB_smul`, `evalB_pt_cont`, `evalB_cm`, `evalB_bd`,
  - `evalB_curve_c1`, `late_res_bd`, and `match_bd`.

Compiled via `lake env lean -o .lake/build/lib/lean/Sqg/Strip/Slow/LateInst.olean`
(do NOT run `lake build` per #66).
-/
import Sqg.Strip.Slow.LateAux
import Sqg.Strip.Slow.FieldInst
import Sqg.Strip.Slow.EarlyInst

open MeasureTheory Filter Topology Real Set
open Complex (I)
open scoped ContDiff ENNReal Classical FourierTransform

noncomputable section

namespace SQG.Slow

/-! ### Section 1: Concrete late Banach space, symmetry set, `ZiFun`, and `GbFun` -/

/-- Late periodic Banach space `Xb := WienerPer (slowN L1 j) (rhoLate L1 j) (JetC (m + 2) P.lo P.hi)`. -/
abbrev LateSpace (P : Profile) (m : ℕ) (L1 : ℝ) (j : ℕ) : Type :=
  WienerPer (slowN L1 j) (rhoLate L1 j) (JetC (m + 2) P.lo P.hi)

/-- Closed symmetry & band-limited subspace `Sb_sym ⊆ LateSpace P m L1 j`. -/
def LateSym (P : Profile) (m : ℕ) (L1 : ℝ) (j : ℕ) : Set (LateSpace P m L1 j) :=
  {x | IsRealPer x ∧ IsOddPer x ∧ HasFreqSupportPer (slowN L1 j) (Lambda3 L1 j) x}

lemma slowN_pos (L1 : ℝ) (j : ℕ) : 0 < slowN L1 j :=
  Nat.ceil_pos.2 (rpow_pos_of_pos (exp_pos _) _)

lemma rhoLate_pos (L1 : ℝ) (j : ℕ) : 0 < rhoLate L1 j :=
  div_pos (exp_pos _) (rpow_pos_of_pos (Params.Q_pos L1 j) _)

lemma Lambda0_pos (L1 : ℝ) (j : ℕ) : 0 < Lambda0 L1 j :=
  div_pos (rpow_pos_of_pos (Params.Q_pos L1 j) _) (exp_pos _)

lemma Lambda2_pos (L1 : ℝ) (j : ℕ) : 0 < Lambda2 L1 j :=
  div_pos (rpow_pos_of_pos (Params.Q_pos L1 j) _) (exp_pos _)

lemma Lambda3_pos (L1 : ℝ) (j : ℕ) : 0 < Lambda3 L1 j :=
  div_pos (rpow_pos_of_pos (Params.Q_pos L1 j) _) (exp_pos _)

lemma slowRb_pos (L1 : ℝ) (j : ℕ) : 0 < slowRb L1 j :=
  mul_pos (exp_pos _) (rpow_pos_of_pos (Params.Q_pos L1 j) _)

/-- Periodized initial datum `ZiFun`: maps an early solution `ue` at `τ = 1` (truncated to
`L^2 Λ₁`) into `LateSpace P m L1 j` with `λ(s₀) = Q^{3000}` and cutoff `Λ₂`. -/
def ZiFun (ϱ : GevreyBump) {P : Profile} (m : ℕ) (L1 : ℝ) (j : ℕ)
    (_h : StripInput) (ue : EarlySpace P m) : LateSpace P m L1 j :=
  perLineToPer ϱ (slowRb L1 j) (Params.Q L1 j ^ (3000 : ℝ)) (slowN_pos L1 j)
    (rhoLate L1 j) (Lambda2 L1 j)
    (wienerLineTrunc ((level L1 j).L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩))

/-- Normalized-to-physical late time `s(σ) = s₀ + σ (-s₀) = (1 - σ) s₀ ∈ [s₀, 0]` for `σ ∈ [0, 1]`. -/
def lateS (s0 σ : ℝ) : ℝ := s0 + σ * (-s0)

lemma lateS_mem_Icc {s0 σ : ℝ} (hs0 : s0 ≤ 0) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    lateS s0 σ ∈ Icc s0 0 := by
  unfold lateS
  constructor <;> nlinarith [hσ.1, hσ.2]

lemma lateS_of_div {s0 s : ℝ} (hs0 : s0 < 0) :
    lateS s0 ((s - s0) / (-s0)) = s := by
  unfold lateS
  have hne : -s0 ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ hne]; ring

lemma div_mem_Icc_of_mem {s0 s : ℝ} (hs0 : s0 < 0) (hs : s ∈ Icc s0 0) :
    (s - s0) / (-s0) ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < -s0 := by linarith
  exact ⟨div_nonneg (by linarith [hs.1]) hpos.le, (div_le_one hpos).2 (by linarith [hs.2])⟩

/-- Safe wrapper around `lateRHS` returning `0` if `f1, f2` are not continuous on `sqrSet (2 * Rb)`. -/
def lateRHSSafe {i N : ℕ} {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    (d Λmax Λ₂ lam Bhat nuInv : ℝ) (f1 f2 : ℝ × ℝ → ℝ)
    (u : WienerPer N ρ (JetC i P.lo P.hi)) : WienerPer N ρ (JetC i P.lo P.hi) :=
  if hc : ContinuousOn f1 (sqrSet (2 * Rb)) ∧ ContinuousOn f2 (sqrSet (2 * Rb)) then
    lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hc.1 hc.2 u
  else 0

lemma lateRHSSafe_eq {i N : ℕ} {P : Profile} (hP : P.IsStrip) {ρ Rb Λ₀ : ℝ}
    (hρ : 0 ≤ ρ) (ϱ : GevreyBump) (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N)
    (d Λmax Λ₂ lam Bhat nuInv : ℝ) {f1 f2 : ℝ × ℝ → ℝ}
    (hf1 : ContinuousOn f1 (sqrSet (2 * Rb))) (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (u : WienerPer N ρ (JetC i P.lo P.hi)) :
    lateRHSSafe hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv f1 f2 u =
      lateRHS hP hρ ϱ hRb hΛ₀ hN d Λmax Λ₂ lam Bhat nuInv hf1 hf2 u :=
  dite_eq_left ⟨hf1, hf2⟩

/-- Polymorphic helper for `ContinuousOn` of constant scalar multiplication, avoiding
slow `isDefEq` unification of `Module ℝ` on `WienerPer`. -/
private lemma contOn_const_smul_poly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {s : Set ℝ} (c : ℝ) (hf : ContinuousOn f s) :
    ContinuousOn (fun t => c • f t) s :=
  continuousOn_const.smul hf

/-- Polymorphic ε-δ continuity for `C(Icc 0 1, Y)` composed with `clamp01`, avoiding
`Lp` `TopologicalSpace` unification in the Lean kernel. -/
private lemma contMap_clamp01_eps {Y : Type*} [NormedAddCommGroup Y]
    (Z : C(Icc (0 : ℝ) 1, Y)) (σ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ : ℝ, dist σ σ₀ < δ → ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ < ε := by
  have hclamp : Continuous (fun σ : ℝ => clamp01 σ) :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.1 (Z.continuous.comp hclamp).continuousAt ε hε
  exact ⟨δ, hδ, fun σ hσ => by simpa [dist_eq_norm] using hcl hσ⟩

/-- Polymorphic ε-δ continuity at a point of `ContinuousOn` from `ℝ × ℝ` into a normed space `Y`. -/
private lemma contOn_prod_eps {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ × ℝ → Y} {s : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (hf : ContinuousWithinAt f s p₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ s, dist p p₀ < δ → ‖f p - f p₀‖ < ε := by
  obtain ⟨δ, hδ, hcl⟩ := Metric.continuousWithinAt_iff.1 hf ε hε
  exact ⟨δ, hδ, fun p hp hdist => by simpa [dist_eq_norm] using hcl hp hdist⟩

/-- Polymorphic ε-δ uniform continuity on a compact `s ⊆ ℝ × ℝ` into a normed space `Y`,
avoiding `Lp` `UniformSpace` unification in the Lean kernel. -/
private lemma compact_contOn_prod_unif_eps {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ × ℝ → Y} {s : Set (ℝ × ℝ)} (hs : IsCompact s) (hf : ContinuousOn f s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ s, ∀ q ∈ s, dist p q < δ → ‖f p - f q‖ < ε := by
  obtain ⟨δ, hδ, hcl⟩ := Metric.uniformContinuousOn_iff.1 (hs.uniformContinuousOn_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun p hp q hq hdist => by simpa [dist_eq_norm] using hcl p hp q hq hdist⟩

/-- Polymorphic `Tendsto` from a linear norm bound, avoiding `Metric.tendsto_atTop`
`TopologicalSpace` unification on `Lp` / `ContinuousMap` in the Lean kernel. -/
private lemma tendsto_of_norm_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {un : ℕ → X} {u : X} {fn : ℕ → Y} {f : Y}
    (hu : Tendsto un atTop (𝓝 u)) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ n, ‖fn n - f‖ ≤ C * ‖un n - u‖) :
    Tendsto fn atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / (C + 1)) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hd : ‖un n - u‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN₀ n hn
  calc ‖fn n - f‖ ≤ C * ‖un n - u‖ := hbd n
    _ ≤ (C + 1) * ‖un n - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = ε := by field_simp

/-- Projected late ODE right-hand side `GbFun` on normalized time `σ ∈ [0, 1]`. -/
def GbFun (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (cf : StripInput → Coeffs)
    (h : StripInput) (σ : ℝ) (x : LateSpace P m L1 j) : LateSpace P m L1 j :=
  let lv := level L1 j
  let s := lateS (cf h).s0 σ
  let t := tOfS lv h (t0 h) (cf h) s
  wienerPerTrunc (Lambda3 L1 j)
    (lateRHSSafe hP (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (slowN_pos L1 j)
      (slowD L1 j) (Lambda3 L1 j) (Lambda2 L1 j)
      ((cf h).lam s) ((cf h).Bhat s) (lv.nu h.F t)⁻¹
      (fun p => (h.V0 t p).1) (fun p => (h.V0 t p).2) x)

/-! ### Section 2: Uniform convergence of `(λ, B̂)` on `[0, 1]` and `fieldCompPer` `λ`-continuity -/

/-- From `Coeffs.Tendsto`, obtain uniform convergence of `(cfn n).lam (lateS s0_n σ)` and
`(cfn n).Bhat (lateS s0_n σ)` on `σ ∈ Icc 0 1`! -/
private lemma coeffs_unif_on_01 {lv : Level} {lamf τ cr Cr : ℝ}
    {hn : ℕ → StripInput} {h : StripInput} {t0n : ℕ → ℝ} {t0 : ℝ} {cfn : ℕ → Coeffs} {cf : Coeffs}
    (hJn : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ : Joint lv lamf τ cr Cr h t0 cf)
    (hse_le : lv.se lamf ≤ 0)
    (hct : Coeffs.Tendsto (lv.se lamf) cfn cf) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ ∈ Icc (0 : ℝ) 1,
      |(cfn n).lam (lateS (cfn n).s0 σ) - cf.lam (lateS cf.s0 σ)| ≤ ε ∧
      |(cfn n).Bhat (lateS (cfn n).s0 σ) - cf.Bhat (lateS cf.s0 σ)| ≤ ε := by
  have hs0_lt : cf.s0 < lv.se lamf := by rw [hJ.s0_eq]; exact hJ.s0_lt
  have hs0_neg : cf.s0 < 0 := lt_of_lt_of_le hs0_lt hse_le
  have hlam_uc := isCompact_Icc.uniformContinuousOn_of_continuous (fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt)
  have hBhat_uc := isCompact_Icc.uniformContinuousOn_of_continuous hJ.rates.Bhat_cont
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.1 hlam_uc (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.1 hBhat_uc (ε / 2) (by positivity)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hct.1 (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hct.2 (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn' σ hσ => ?_⟩
  have hsn_lt : (cfn n).s0 < lv.se lamf := by rw [(hJn n).s0_eq]; exact (hJn n).s0_lt
  have hsn_neg : (cfn n).s0 < 0 := lt_of_lt_of_le hsn_lt hse_le
  have hs0_close : |(cfn n).s0 - cf.s0| < δ / 3 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn')
  set sn := lateS (cfn n).s0 σ
  set s := lateS cf.s0 σ
  have hs_mem : s ∈ Icc cf.s0 0 := lateS_mem_Icc hs0_neg.le hσ
  have hsn_mem : sn ∈ Icc (cfn n).s0 0 := lateS_mem_Icc hsn_neg.le hσ
  have hsns_dist : |sn - s| < δ / 3 := by
    have heq : sn - s = (1 - σ) * ((cfn n).s0 - cf.s0) := by unfold sn s lateS; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [hσ.2])]
    calc (1 - σ) * |(cfn n).s0 - cf.s0| ≤ 1 * |(cfn n).s0 - cf.s0| :=
          mul_le_mul_of_nonneg_right (by linarith [hσ.1]) (abs_nonneg _)
      _ = |(cfn n).s0 - cf.s0| := one_mul _
      _ < δ / 3 := hs0_close
  have hct_n := hN₂ n ((le_max_right _ _).trans hn')
  by_cases hcase : lv.se lamf ≤ sn
  · -- Case 1: `sn ∈ [se, 0]`
    have hsn_J : sn ∈ Icc (lv.se lamf) 0 := ⟨hcase, hsn_mem.2⟩
    have hsn_Icc : sn ∈ Icc cf.s0 0 := ⟨hs0_lt.le.trans hcase, hsn_mem.2⟩
    have hJ_n := hct_n.2 sn hsn_J
    have hd1 : |cf.lam sn - cf.lam s| < ε / 2 := by
      simpa [Real.dist_eq] using h1 sn hsn_Icc s hs_mem (by rw [Real.dist_eq]; linarith [min_le_left δ₁ δ₂])
    have hd2 : |cf.Bhat sn - cf.Bhat s| < ε / 2 := by
      simpa [Real.dist_eq] using h2 sn hsn_Icc s hs_mem (by rw [Real.dist_eq]; linarith [min_le_right δ₁ δ₂])
    exact ⟨(abs_sub_le _ (cf.lam sn) _).trans (by linarith [hJ_n.1]),
      (abs_sub_le _ (cf.Bhat sn) _).trans (by linarith [hJ_n.2.2])⟩
  · -- Case 2: `sn ∈ [s0_n, se]`
    push Not at hcase
    have hden_pos : 0 < lv.se lamf - (cfn n).s0 := by linarith
    set u := (sn - (cfn n).s0) / (lv.se lamf - (cfn n).s0)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hsn_mem.1]) hden_pos.le,
      (div_le_one hden_pos).2 (by linarith)⟩
    have htime_n : timeI (cfn n).s0 (lv.se lamf) u = sn := by
      unfold timeI u; field_simp [hden_pos.ne']; ring
    set s' := timeI cf.s0 (lv.se lamf) u
    have hs'_mem : s' ∈ Icc cf.s0 0 := by
      unfold s' timeI; constructor <;> nlinarith [hu.1, hu.2, hs0_lt, hse_le]
    have hs'_dist : |s' - s| < δ := by
      have h1_d : |s' - sn| < δ / 3 := by
        have heq : s' - sn = (1 - u) * (cf.s0 - (cfn n).s0) := by
          rw [← htime_n]; unfold s' timeI; ring
        rw [heq, abs_mul, abs_of_nonneg (by linarith [hu.2]), abs_sub_comm]
        calc (1 - u) * |(cfn n).s0 - cf.s0| ≤ 1 * |(cfn n).s0 - cf.s0| :=
              mul_le_mul_of_nonneg_right (by linarith [hu.1]) (abs_nonneg _)
          _ < δ / 3 := by linarith
      exact (abs_sub_le s' sn s).trans_lt (by linarith)
    have hI_n := hct_n.1 u hu
    rw [htime_n] at hI_n
    have hd1 : |cf.lam s' - cf.lam s| < ε / 2 := by
      simpa [Real.dist_eq] using h1 s' hs'_mem s hs_mem (by rw [Real.dist_eq]; exact lt_of_lt_of_le hs'_dist (min_le_left _ _))
    have hd2 : |cf.Bhat s' - cf.Bhat s| < ε / 2 := by
      simpa [Real.dist_eq] using h2 s' hs'_mem s hs_mem (by rw [Real.dist_eq]; exact lt_of_lt_of_le hs'_dist (min_le_right _ _))
    exact ⟨(abs_sub_le _ (cf.lam s') _).trans (by linarith [hI_n.1]),
      (abs_sub_le _ (cf.Bhat s') _).trans (by linarith [hI_n.2.2])⟩

/-- Fubini identity for the `L¹` norm of `scalarSliceLine` over `[-Λ₀, Λ₀]`. -/
private lemma integral_scalarSliceLine_norm_eq (ϱ : GevreyBump) {Rb Λ₀ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb))) :
    (∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖) =
      ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ := by
  simp_rw [scalarSliceLine_norm_eq]
  let Fhat : E2 → ℂ := 𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ))
  have hFhat_cont : Continuous Fhat :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) (cutField2D_integrable ϱ hRb hf).ofReal
  have hint_prod : IntegrableOn (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
      (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀) volume :=
    (hFhat_cont.comp e2ProdCLE.symm.continuous).norm.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_p : Integrable (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖)
      ((volume.restrict (Set.Icc (-Λ₀) Λ₀)).prod (volume.restrict (Set.Icc (-Λ₀) Λ₀))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint_prod
  have hmp : MeasurePreserving e2ProdEquiv (volume.restrict (freqBox2D Λ₀))
      (volume.restrict (Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀)) := by
    rw [freqBox2D_eq_preimage]
    exact volume_preserving_e2Prod.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc)
  have h1 : (∫ w in freqBox2D Λ₀, ‖Fhat w‖) =
      ∫ q in Set.Icc (-Λ₀) Λ₀ ×ˢ Set.Icc (-Λ₀) Λ₀, ‖Fhat (e2ProdCLE.symm q)‖ := by
    have heq : (fun w : E2 => ‖Fhat w‖) = fun w => ‖Fhat (e2ProdCLE.symm (e2ProdEquiv w))‖ := by
      ext w; rw [e2ProdCLE_symm_eq, e2ProdEquiv.symm_apply_apply]
    rw [heq]; exact hmp.integral_comp e2ProdEquiv.measurableEmbedding (fun q => ‖Fhat (e2ProdCLE.symm q)‖)
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm (fun q : ℝ × ℝ => ‖Fhat (e2ProdCLE.symm q)‖) hint_p]

/-- Direct Lipschitz continuity of `u ↦ perLineToPer ... u` in `u` at fixed `lam > 0`,
avoiding `Prod.topologicalSpace` unification on `ℝ × WienerLine 0 F` in the Lean kernel! -/
private lemma perLineToPer_continuous_u {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] (ϱ : GevreyBump) {Rb lam ρ Λ₂ : ℝ} {N : ℕ}
    (hRb : 0 < Rb) (hlam : 0 < lam) (hN : 0 < N) (hρ : 0 ≤ ρ) (hΛ₂ : 0 ≤ Λ₂) :
    Continuous (fun u : WienerLine 0 F => perLineToPer ϱ Rb lam hN ρ Λ₂ u) := by
  set C : ℝ := exp (ρ * Λ₂) * (lam * Rb / π) * (2 * Λ₂ + 1 / (N : ℝ))
  have hC : 0 ≤ C := by positivity
  refine Metric.continuous_iff.2 fun u₀ ε hε => ⟨ε / (C + 1), by positivity, fun u hu => ?_⟩
  rw [dist_eq_norm] at hu ⊢
  rw [← perLineToPer_sub]
  calc ‖perLineToPer ϱ Rb lam hN ρ Λ₂ (u - u₀)‖
      ≤ C * ‖u - u₀‖ := perLineToPer_norm_le ϱ hRb hlam hN hρ hΛ₂ (u - u₀)
    _ ≤ (C + 1) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hu (by positivity)
    _ = ε := by field_simp

/-- Explicit quantitative Lipschitz bound in `lam` for `fieldCompPer`, via `fieldCompPer_sub_lam_norm_le`
and `perLineCoeff_sub_lam_norm_le`! -/
private lemma fieldCompPer_sub_lam_explicit {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) (ϱ : GevreyBump)
    {Rb Λ₀ Λ₂ : ℝ} (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀) (hN : 0 < N) (hΛ₂ : 0 ≤ Λ₂)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (sqrSet (2 * Rb)))
    {lam₁ lam₂ : ℝ} (hlam1 : 0 < lam₁) (hlam2 : 0 < lam₂)
    (Z : WienerPer N ρ (JetC i lo hi)) :
    ‖fieldCompPer hρ ϱ hRb hΛ₀ hf lam₁ hN Λ₂ Z - fieldCompPer hρ ϱ hRb hΛ₀ hf lam₂ hN Λ₂ Z‖ ≤
      exp (ρ * Λ₂ + 2 * π * Λ₀ * (1 + ‖Z‖)) * (2 * (N : ℝ) * Λ₂ + 1) *
        (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) * |lam₁ - lam₂| *
        (∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine (fieldCompPer_sub_lam_norm_le hρ ϱ hRb hΛ₀ hf hlam1 hlam2 hN hΛ₂ Z).trans ?_
  set K : ℝ := exp (ρ * Λ₂) * (2 * (N : ℝ) * Λ₂ + 1) *
    (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) * |lam₁ - lam₂|
  have hK_nn : 0 ≤ K := by positivity
  let sl : ℝ → WienerLine 0 ℂ := scalarSliceLine ϱ hRb hΛ₀ hf
  have hslice_bd : ∀ η : ℝ,
      ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖ ≤
        K * ‖sl η‖ := fun η => by
    let a₁ : WienerPer N ρ ℂ := perLineToPer ϱ Rb lam₁ hN ρ Λ₂ (sl η)
    let a₂ : WienerPer N ρ ℂ := perLineToPer ϱ Rb lam₂ hN ρ Λ₂ (sl η)
    change ‖a₁ - a₂‖ ≤ K * ‖sl η‖
    rw [wienerPer_norm_eq, perNorm]
    let S : Finset ℤ := (perModeFinset N Λ₂).filter (fun k : ℤ => |(k : ℝ) / N| ≤ Λ₂)
    have hzero : ∀ k : ℤ, k ∉ S →
        exp (ρ * |(k : ℝ) / N|) * ‖((a₁ - a₂ : WienerPer N ρ ℂ) : ℤ → ℂ) k‖ = 0 := by
      intro k hk
      have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub a₁ a₂) k
      rw [hsub, Pi.sub_apply, perLineToPer_apply, perLineToPer_apply]
      have hnot : ¬ |(k : ℝ) / N| ≤ Λ₂ := fun hle => hk (Finset.mem_filter.2 ⟨mem_perModeFinset_of_le hN hle, hle⟩)
      simp [hnot]
    rw [tsum_eq_sum hzero]
    set B : ℝ := exp (ρ * Λ₂) * (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) *
      |lam₁ - lam₂| * ‖sl η‖
    have hterm : ∀ k ∈ S, exp (ρ * |(k : ℝ) / N|) *
        ‖((a₁ - a₂ : WienerPer N ρ ℂ) : ℤ → ℂ) k‖ ≤ B := by
      intro k hk
      have hle := (Finset.mem_filter.1 hk).2
      have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub a₁ a₂) k
      rw [hsub, Pi.sub_apply, perLineToPer_apply, perLineToPer_apply, ite_eq_left hle, ite_eq_left hle]
      have hexp : exp (ρ * |(k : ℝ) / N|) ≤ exp (ρ * Λ₂) := exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hρ)
      have hcoeff := perLineCoeff_sub_lam_norm_le ϱ hRb hlam1 (lam₂ := lam₂) hN (sl η) k
      have hk_le : |(k : ℝ)| / (N : ℝ) ^ 2 ≤ Λ₂ / N := by
        rw [abs_div, Nat.abs_cast] at hle
        rw [sq, ← div_div]
        exact div_le_div_of_nonneg_right hle hN_pos.le
      have hcoeff' : ‖perLineCoeff ϱ Rb lam₁ N (sl η) k - perLineCoeff ϱ Rb lam₂ N (sl η) k‖ ≤
          (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) * |lam₁ - lam₂| * ‖sl η‖ := by
        refine hcoeff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (norm_nonneg _))
        have h1 : lam₁ * Rb ^ 2 * |(k : ℝ)| / (π * (N : ℝ) ^ 2) =
            (lam₁ * Rb ^ 2 / π) * (|(k : ℝ)| / (N : ℝ) ^ 2) := by ring
        have h2 : lam₁ * Rb ^ 2 * Λ₂ / (π * N) = (lam₁ * Rb ^ 2 / π) * (Λ₂ / N) := by ring
        rw [h1, h2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ lam₁ * Rb ^ 2 / π))
      exact (mul_le_mul hexp hcoeff' (norm_nonneg _) (exp_pos _).le).trans_eq (by dsimp only [B]; ring)
    calc ∑ k ∈ S, exp (ρ * |(k : ℝ) / N|) * ‖((a₁ - a₂ : WienerPer N ρ ℂ) : ℤ → ℂ) k‖
        ≤ ∑ _k ∈ S, B := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * B := by simp
      _ ≤ (2 * (N : ℝ) * Λ₂ + 1) * B := mul_le_mul_of_nonneg_right (card_perMode_le hN hΛ₂) (by positivity)
      _ = K * ‖sl η‖ := by dsimp only [K, B]; ring
  -- Integrate over `η ∈ [-Λ₀, Λ₀]` and apply Fubini!
  have hcont_sl : ∀ lam : ℝ, 0 < lam → Continuous (fun η : ℝ => perFieldSlice ϱ hRb hΛ₀ hf lam hN ρ Λ₂ η) :=
    fun lam hlam =>
      (perLineToPer_continuous_u (F := ℂ) ϱ hRb hlam hN hρ hΛ₂).comp (scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf)
  have hmono : (∫ η in Set.Icc (-Λ₀) Λ₀,
        ‖perFieldSlice ϱ hRb hΛ₀ hf lam₁ hN ρ Λ₂ η - perFieldSlice ϱ hRb hΛ₀ hf lam₂ hN ρ Λ₂ η‖) ≤
      K * ∫ η in Set.Icc (-Λ₀) Λ₀, ‖scalarSliceLine ϱ hRb hΛ₀ hf η‖ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (((hcont_sl lam₁ hlam1).sub (hcont_sl lam₂ hlam2)).norm.continuousOn.integrableOn_Icc)
      ((scalarSliceLine_continuous_eta ϱ hRb hΛ₀ hf).norm.continuousOn.integrableOn_Icc.const_mul K)
      measurableSet_Icc fun η _ => hslice_bd η
  have hfub := integral_scalarSliceLine_norm_eq ϱ hRb hΛ₀ hf
  rw [hfub] at hmono
  refine (mul_le_mul_of_nonneg_left hmono (exp_pos _).le).trans_eq ?_
  dsimp only [K]
  rw [show exp (2 * π * Λ₀ * (1 + ‖Z‖)) * (exp (ρ * Λ₂) * (2 * (N : ℝ) * Λ₂ + 1) *
      (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) * |lam₁ - lam₂| *
      ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) =
    (exp (ρ * Λ₂) * exp (2 * π * Λ₀ * (1 + ‖Z‖))) * (2 * (N : ℝ) * Λ₂ + 1) *
      (Rb / (π * N) + lam₁ * Rb ^ 2 * Λ₂ / (π * N)) * |lam₁ - lam₂| *
      ∫ w in freqBox2D Λ₀, ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ by ring, ← exp_add]

/-! ### Section 3: Helper lemmas for `Gb_cont`, `Gb_tendsto`, and `match_bd` -/

set_option maxHeartbeats 800000 in
/-- Continuity of `σ ↦ GbFun ... h σ (Z (clamp01 σ))` on `Icc 0 1`! -/
private lemma lateInst_Gb_cont (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamlo lamf L1 : ℝ} {j m : ℕ}
    {t0 : StripInput → ℝ} {cf : StripInput → Coeffs} {h : StripInput} {Rb d Rb_ball LG_b : ℝ}
    (hL1 : 1 ≤ L1) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamf : lamlo ≤ lamf)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h))
    (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hd_ge1 : 1 ≤ d) (hRb_ball_nn : 0 ≤ Rb_ball) (hLG_nn : 0 ≤ LG_b)
    (hR_pot : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((level L1 j).Q ^ (3000 : ℝ)) * Rb_ball ≤ 1 / 2)
    (hGb_lip : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x y : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → ‖y‖ ≤ Rb_ball →
      ‖GbFun ϱ hP m L1 j t0 cf h σ x - GbFun ϱ hP m L1 j t0 cf h σ y‖ ≤ LG_b * ‖x - y‖)
    (Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j)) (hZ : ‖Z‖ ≤ Rb_ball) :
    ContinuousOn (fun σ => GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ))) (Icc 0 1) := by
  set lv := level L1 j
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hH_pos : 0 < lv.H := lt_of_lt_of_le one_pos level_H_ge_one
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hRb_pos : 0 < Rb := hRb_slow ▸ slowRb_pos L1 j
  have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlamf hadm.old hJ
  have hs0_neg : (cf h).s0 < 0 := by
    have h1 := hJ.rates.s0_lower
    have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
    nlinarith [mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)]
  have hs_cont : Continuous (fun σ : ℝ => lateS (cf h).s0 σ) := by
    unfold lateS; exact continuous_const.add (continuous_id.mul continuous_const)
  have ht_cont : ContinuousOn (fun σ : ℝ => tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ)) (Icc 0 1) :=
    (tOfS_continuousOn hT_nn hH_pos hadm.old hJ).comp hs_cont.continuousOn fun σ hσ => lateS_mem_Icc hs0_neg.le hσ
  have hlam_cont : ContinuousOn (fun σ : ℝ => (cf h).lam (lateS (cf h).s0 σ)) (Icc 0 1) :=
    (show ContinuousOn (cf h).lam (Icc (cf h).s0 0) from fun s hs => (hJ.rates.lam_deriv s hs).continuousWithinAt).comp
      hs_cont.continuousOn fun σ hσ => lateS_mem_Icc hs0_neg.le hσ
  have hBhat_cont : ContinuousOn (fun σ : ℝ => (cf h).Bhat (lateS (cf h).s0 σ)) (Icc 0 1) :=
    hJ.rates.Bhat_cont.comp hs_cont.continuousOn fun σ hσ => lateS_mem_Icc hs0_neg.le hσ
  have hnu_cont_T : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
    have hFc : ContinuousOn h.F (Icc 0 lv.T) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => fun _ ht => (hadm.old.flow.entry ht i k).continuousWithinAt
    exact (continuousOn_const.mul ((((continuousOn_entry hFc 0 0).pow 2).add
      ((continuousOn_entry hFc 1 0).pow 2)).sqrt)).div_const _
  have hnuInv_cont : ContinuousOn (fun σ : ℝ => (lv.nu h.F (tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ)))⁻¹) (Icc 0 1) :=
    (hnu_cont_T.comp ht_cont fun σ hσ =>
      have ht := (tOfS_spec hT_nn hadm.old hJ (lateS_mem_Icc hs0_neg.le hσ)).1
      ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩).inv₀ fun σ hσ => by
        have ht := (tOfS_spec hT_nn hadm.old hJ (lateS_mem_Icc hs0_neg.le hσ)).1
        exact (lt_of_lt_of_le (by positivity) (hjb.2.1 _ ht)).ne'
  have hZ_bd : ∀ σ : Icc (0 : ℝ) 1, ‖Z σ‖ ≤ Rb_ball := fun σ => (ContinuousMap.norm_coe_le_norm Z σ).trans hZ
  have hpot_cont := potOpPer_joint_continuousOn (i := m + 2) (N := slowN L1 j) (by omega) hP
    (rhoLate_pos L1 j).le ϱ (hd_slow ▸ hd_ge1) (Lambda3_pos L1 j).le (by positivity : (0 : ℝ) ≤ lv.Q ^ (3000 : ℝ))
    Z hZ_bd hR_pot
  have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  -- Prove continuity at every `σ₀ ∈ Icc 0 1`!
  intro σ₀ hσ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set s₀ := lateS (cf h).s0 σ₀
  set t₀ := tOfS lv h (t0 h) (cf h) s₀
  set lam₀ := (cf h).lam s₀
  set B₀ := (cf h).Bhat s₀
  set ν₀ := (lv.nu h.F t₀)⁻¹
  have hs₀_mem : s₀ ∈ Icc (cf h).s0 0 := lateS_mem_Icc hs0_neg.le hσ₀
  have ht₀_mem : t₀ ∈ Icc (t0 h) lv.T := (tOfS_spec hT_nn hadm.old hJ hs₀_mem).1
  have ht₀_T : t₀ ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht₀_mem.1, ht₀_mem.2⟩
  have hlam₀_bd := hjb.1 s₀ hs₀_mem
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le hlamlo hlam₀_bd.1
  have hnu₀_pos : 0 < lv.nu h.F t₀ := lt_of_lt_of_le (by positivity) (hjb.2.1 t₀ ht₀_mem)
  have hD_pos : 0 < lv.D := exp_pos _
  have hL0_pos : 0 < Lambda0 L1 j := Lambda0_pos L1 j
  have hL2_pos : 0 < Lambda2 L1 j := Lambda2_pos L1 j
  have hL3_pos : 0 < Lambda3 L1 j := Lambda3_pos L1 j
  have hN_pos : 0 < slowN L1 j := slowN_pos L1 j
  have hlogd_nn : 0 ≤ log d := Real.log_nonneg hd_ge1
  have hdf_pos : 0 < diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ :=
    diffPerFactor_pos _ _ _ _ _
  have hV₀_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht₀_T
  set Fbox : ℝ := 64 * (Lambda0 L1 j * Rb) ^ 2 * (CV / lv.D ^ (9 / 10 : ℝ))
  have hFbox_nn : 0 ≤ Fbox := by positivity
  have hbox0 : ∀ k : Fin 2, (∫ w in freqBox2D (Lambda0 L1 j),
      ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (if k = 0 then (fun p => (h.V0 t₀ p).1) else (fun p => (h.V0 t₀ p).2)) u : ℂ)) w‖) ≤ Fbox := by
    intro k; rw [hRb_slow]
    fin_cases k
    · exact cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV₀_props.2.2.2.1 p hp).trans_eq (div_eq_inv_mul _ _).symm
    · exact cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV₀_props.2.2.2.2 p hp).trans_eq (div_eq_inv_mul _ _).symm
  have hR_pot0 : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * Rb_ball ≤ 1 / 2 := by
    have hMl : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ ≤
        diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) := by
      unfold diffPerFactor
      rw [abs_of_pos hlam₀_pos, abs_of_pos (rpow_pos_of_pos hQ_pos _)]
      have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
      have hΛ := (Lambda3_pos L1 j).le
      gcongr; exact hlam₀_bd.2
    exact (mul_le_mul_of_nonneg_right hMl hRb_ball_nn).trans hR_pot
  -- Constants for each term of `lateRHS_sub_params`
  set L1c : ℝ := ((P.hi + 1) + Rb_ball) * (Lambda3 L1 j * Rb_ball) + 1
  set L2c : ℝ := lv.Q ^ (3000 : ℝ) + 1
  set L3c : ℝ := 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
    diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * (Lambda3 L1 j * Rb_ball) + 1
  set νmax : ℝ := lv.Q ^ (1500 : ℝ) / √lamlo + 1
  set Efac : ℝ := exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
    (lv.Q ^ (3000 : ℝ) * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
  set Lfc : ℝ := exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
    (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
    (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * Fbox + 1
  set LMc : ℝ := νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
    (Efac * (4 * Lambda0 L1 j ^ 2 * (16 * Rb ^ 2))) + 1
  set Lfc_tot : ℝ := νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc + 1
  set Lνc : ℝ := Efac * Fbox + 1
  set LlamNuc : ℝ := Efac * Fbox * (Lambda3 L1 j * Rb_ball) + 1
  have hε16 : 0 < ε / 16 := by positivity
  -- Collect δ's from continuity of `Z`, `lam * Bhat`, `potOpPer`, `lam`, `nuInv`, `lam * nuInv`, `V0 ∘ tOfS`!
  obtain ⟨δZ, hδZ, hZ_cl⟩ := contMap_clamp01_eps Z σ₀ (ε := ε / (2 * (LG_b + 1))) (by positivity)
  have hlamB_cont : ContinuousOn (fun σ => (cf h).lam (lateS (cf h).s0 σ) * (cf h).Bhat (lateS (cf h).s0 σ)) (Icc 0 1) :=
    hlam_cont.mul hBhat_cont
  obtain ⟨δ1, hδ1, h1_cl⟩ := Metric.continuousWithinAt_iff.1 (hlamB_cont σ₀ hσ₀) (ε / (16 * L1c)) (by positivity)
  have hlam₀_mem : lam₀ ∈ Icc (-(lv.Q ^ (3000 : ℝ))) (lv.Q ^ (3000 : ℝ)) :=
    ⟨by linarith [rpow_pos_of_pos hQ_pos (3000 : ℝ)], hlam₀_bd.2⟩
  obtain ⟨δpot, hδpot, hpot_cl⟩ := contOn_prod_eps (hpot_cont (σ₀, lam₀) ⟨hσ₀, hlam₀_mem⟩)
    (ε := ε / (16 * L2c)) (by positivity)
  obtain ⟨δ2, hδ2, h2_cl⟩ := Metric.continuousWithinAt_iff.1 (hlam_cont σ₀ hσ₀) δpot hδpot
  obtain ⟨δ3, hδ3, h3_cl⟩ := Metric.continuousWithinAt_iff.1 (hlam_cont σ₀ hσ₀)
    (min (ε / (16 * L3c)) (ε / (16 * Lfc_tot))) (lt_min (by positivity) (by positivity))
  obtain ⟨δ4, hδ4, h4_cl⟩ := Metric.continuousWithinAt_iff.1 (hnuInv_cont σ₀ hσ₀) (ε / (16 * Lνc)) (by positivity)
  have hlamNu_cont : ContinuousOn (fun σ => (cf h).lam (lateS (cf h).s0 σ) *
      (lv.nu h.F (tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ)))⁻¹) (Icc 0 1) :=
    hlam_cont.mul hnuInv_cont
  obtain ⟨δ5, hδ5, h5_cl⟩ := Metric.continuousWithinAt_iff.1 (hlamNu_cont σ₀ hσ₀) (ε / (16 * LlamNuc)) (by positivity)
  obtain ⟨δV, hδV, hV_cl⟩ := hadm.V0.cont 0 t₀ ht₀_T (ε / (16 * LMc)) (by positivity)
  obtain ⟨δ6, hδ6, h6_cl⟩ := Metric.continuousWithinAt_iff.1 (ht_cont σ₀ hσ₀) δV hδV
  set δ := min (min δZ (min δ1 δ2)) (min (min δ3 δ4) (min δ5 δ6))
  have hδ : 0 < δ := lt_min (lt_min hδZ (lt_min hδ1 hδ2)) (lt_min (lt_min hδ3 hδ4) (lt_min hδ5 hδ6))
  refine ⟨δ, hδ, fun σ hσ hdist => ?_⟩
  rw [dist_eq_norm]
  -- Split `Gb h σ (Z σ) - Gb h σ₀ (Z σ₀)` into `(Gb h σ (Z σ) - Gb h σ (Z σ₀)) + (Gb h σ (Z σ₀) - Gb h σ₀ (Z σ₀))`
  have hp1 : ‖GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ)) - GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ₀))‖ < ε / 2 := by
    have hlip := hGb_lip σ hσ (Z (clamp01 σ)) (Z (clamp01 σ₀)) (hZ_bd _) (hZ_bd _)
    have hzd : ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ < ε / (2 * (LG_b + 1)) :=
      hZ_cl σ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    calc ‖GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ)) - GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ₀))‖
        ≤ LG_b * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := hlip
      _ ≤ (LG_b + 1) * ‖Z (clamp01 σ) - Z (clamp01 σ₀)‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (LG_b + 1) * (ε / (2 * (LG_b + 1))) := mul_lt_mul_of_pos_left hzd (by positivity)
      _ = ε / 2 := by field_simp
  have hp2 : ‖GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ₀)) - GbFun ϱ hP m L1 j t0 cf h σ₀ (Z (clamp01 σ₀))‖ < ε / 2 := by
    set s₁ := lateS (cf h).s0 σ
    set t₁ := tOfS lv h (t0 h) (cf h) s₁
    set lam₁ := (cf h).lam s₁
    set B₁ := (cf h).Bhat s₁
    set ν₁ := (lv.nu h.F t₁)⁻¹
    have hs₁_mem : s₁ ∈ Icc (cf h).s0 0 := lateS_mem_Icc hs0_neg.le hσ
    have ht₁_mem : t₁ ∈ Icc (t0 h) lv.T := (tOfS_spec hT_nn hadm.old hJ hs₁_mem).1
    have ht₁_T : t₁ ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht₁_mem.1, ht₁_mem.2⟩
    have hlam₁_bd := hjb.1 s₁ hs₁_mem
    have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le hlamlo hlam₁_bd.1
    have hnu₁_pos : 0 < lv.nu h.F t₁ := lt_of_lt_of_le (by positivity) (hjb.2.1 t₁ ht₁_mem)
    have hν₁_le : |ν₁| ≤ νmax := by
      rw [abs_of_pos (inv_pos.2 hnu₁_pos)]
      have h1 : (lv.nu h.F t₁)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (hjb.2.1 t₁ ht₁_mem)
      rw [inv_div] at h1
      linarith only [h1]
    have hV₁_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht₁_T
    unfold GbFun
    rw [← wienerPerTrunc_sub]
    refine (wienerPerTrunc_norm_le (Lambda3 L1 j) _).trans_lt ?_
    rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV₁_props.1.1.continuousOn) (hRb_slow ▸ hV₁_props.1.2.continuousOn),
      lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV₀_props.1.1.continuousOn) (hRb_slow ▸ hV₀_props.1.2.continuousOn)]
    set M := ε / (16 * LMc)
    have hM_nn : 0 ≤ M := by positivity
    have hsup12 : ∀ p ∈ sqrSet (2 * slowRb L1 j),
        |(h.V0 t₁ p).1 - (h.V0 t₀ p).1| ≤ M ∧ |(h.V0 t₁ p).2 - (h.V0 t₀ p).2| ≤ M := fun p hp => by
      have hp' : p ∈ sqr (2 * lv.Rb) := hRb_eq ▸ hRb_slow ▸ hp
      have ht_d : |t₁ - t₀| < δV := by
        simpa [Real.dist_eq] using h6_cl hσ (hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have hVd := hV_cl t₁ ht₁_T ht_d p hp'
      have hnorm : ‖h.V0 t₁ p - h.V0 t₀ p‖ ≤ M := by
        have hle : ‖h.V0 t₁ p - h.V0 t₀ p‖ ≤
            ‖iteratedFDerivWithin ℝ 0 (h.V0 t₁) (sqr (2 * lv.Rb)) p -
              iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) p‖ := by
          have h0 : ‖(iteratedFDerivWithin ℝ 0 (h.V0 t₁) (sqr (2 * lv.Rb)) p -
              iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) p) Fin.elim0‖ ≤
              ‖iteratedFDerivWithin ℝ 0 (h.V0 t₁) (sqr (2 * lv.Rb)) p -
                iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) p‖ *
                ∏ _i : Fin 0, ‖(Fin.elim0 : Fin 0 → ℝ × ℝ) _i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
          simpa [iteratedFDerivWithin_zero_apply] using h0
        exact hle.trans hVd
      rw [Prod.norm_def, max_le_iff] at hnorm
      exact ⟨by simpa [Real.norm_eq_abs] using hnorm.1, by simpa [Real.norm_eq_abs] using hnorm.2⟩
    have hsp := lateRHS_sub_params (i := m + 2) (N := slowN L1 j) (by omega) hP (rhoLate_pos L1 j).le ϱ
      (slowRb_pos L1 j) (Lambda0_pos L1 j).le (slowN_pos L1 j) hCp_nn hCp (hd_slow ▸ hd_ge1)
      (Lambda3_pos L1 j).le (Lambda2_pos L1 j).le (B₁ := B₁) (B₂ := B₀) (ν₁ := ν₁) (ν₂ := ν₀)
      hlam₁_pos hlam₀_pos hFbox_nn hM_nn hM_nn
      (hRb_slow ▸ hV₁_props.1.1.continuousOn) (hRb_slow ▸ hV₀_props.1.1.continuousOn)
      (hRb_slow ▸ hV₁_props.1.2.continuousOn) (hRb_slow ▸ hV₀_props.1.2.continuousOn)
      (hbox0 0) (hbox0 1) (fun p hp => (hsup12 p hp).1) (fun p hp => (hsup12 p hp).2)
      hR_pot0 (hZ_bd (clamp01 σ₀))
    dsimp only at hsp
    -- Bound each of the 7 terms on the RHS of `hsp` by `ε / 16`!
    have hlam1_le : lam₁ ≤ lv.Q ^ (3000 : ℝ) := hlam₁_bd.2
    have hlam0_le : lam₀ ≤ lv.Q ^ (3000 : ℝ) := hlam₀_bd.2
    have hE1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) * (lam₁ * slowRb L1 j / π) *
        (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ Efac := by
      rw [hRb_slow]; dsimp only [Efac]; gcongr
    have hE0 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) * (lam₀ * slowRb L1 j / π) *
        (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ Efac := by
      rw [hRb_slow]; dsimp only [Efac]; gcongr
    have hZ_tr : ‖wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))‖ ≤ Rb_ball :=
      (wienerPerTrunc_norm_le _ _).trans (hZ_bd _)
    have hfc_helper : ∀ (f : ℝ × ℝ → ℝ) (hf_c : ContinuousOn f (sqrSet (2 * slowRb L1 j))),
        (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) f u : ℂ)) w‖) ≤ Fbox →
        ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hf_c
            lam₁ (slowN_pos L1 j) (Lambda2 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
          fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hf_c
            lam₀ (slowN_pos L1 j) (Lambda2 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖ ≤
          Lfc * |lam₁ - lam₀| := fun f hf_c hbox => by
      refine (fieldCompPer_sub_lam_explicit (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le
        (slowN_pos L1 j) (Lambda2_pos L1 j).le hf_c hlam₁_pos hlam₀_pos _).trans ?_
      have hexp_le : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))‖)) ≤
          exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) := by
        apply exp_le_exp.2; gcongr
      have hterm_le : Rb / (π * slowN L1 j) + lam₁ * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) ≤
          Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) := by gcongr
      have hint_nn : 0 ≤ ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ :=
        MeasureTheory.integral_nonneg fun _ => norm_nonneg _
      have h1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))‖)) *
          (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
          (slowRb L1 j / (π * slowN L1 j) + lam₁ * slowRb L1 j ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * |lam₁ - lam₀| *
          (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) f u : ℂ)) w‖) ≤
          (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
          (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * Fbox) * |lam₁ - lam₀| := by
        rw [hRb_slow]
        have hp1 := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ 2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1)
        have hp2 := mul_le_mul hp1 hterm_le (by positivity) (by positivity)
        have hp3 := mul_le_mul hp2 (hRb_slow ▸ hbox) hint_nn (by positivity)
        calc _ = (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))‖)) *
              (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
              (Rb / (π * slowN L1 j) + lam₁ * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) *
              (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖)) * |lam₁ - lam₀| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Lfc]; linarith) (abs_nonneg _))
    have hfc0 := hfc_helper (fun p => (h.V0 t₀ p).1) (hRb_slow ▸ hV₀_props.1.1.continuousOn) (by simpa using hbox0 0)
    have hfc1 := hfc_helper (fun p => (h.V0 t₀ p).2) (hRb_slow ▸ hV₀_props.1.2.continuousOn) (by simpa using hbox0 1)
    have ht1 : |lam₁ * B₁ - lam₀ * B₀| * (((P.hi + 1) + Rb_ball) * (Lambda3 L1 j * Rb_ball)) < ε / 16 := by
      have hL1c_pos : 0 < L1c := by positivity
      have hd : |lam₁ * B₁ - lam₀ * B₀| < ε / (16 * L1c) := by
        simpa [Real.dist_eq] using h1_cl hσ (hdist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      calc _ ≤ |lam₁ * B₁ - lam₀ * B₀| * L1c := mul_le_mul_of_nonneg_left (by dsimp only [L1c]; linarith) (abs_nonneg _)
        _ < (ε / (16 * L1c)) * L1c := mul_lt_mul_of_pos_right hd hL1c_pos
        _ = ε / 16 := by field_simp [hL1c_pos.ne']
    have ht2 : lam₁ * ‖potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
        (slowD L1 j) (Lambda3 L1 j) lam₁ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))))
          (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
        potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
        (slowD L1 j) (Lambda3 L1 j) lam₀ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))))
          (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖ < ε / 16 := by
      have hd : ‖potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
          (slowD L1 j) (Lambda3 L1 j) lam₁ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))))
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
          potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
          (slowD L1 j) (Lambda3 L1 j) lam₀ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))))
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖ < ε / (16 * L2c) := by
        have hlam₁_mem : lam₁ ∈ Icc (-(lv.Q ^ (3000 : ℝ))) (lv.Q ^ (3000 : ℝ)) :=
          ⟨by linarith [rpow_pos_of_pos hQ_pos (3000 : ℝ)], hlam₁_bd.2⟩
        have hdist_pot : dist (σ₀, lam₁) (σ₀, lam₀) < δpot := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact h2_cl hσ (hdist.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        exact hpot_cl (σ₀, lam₁) ⟨hσ₀, hlam₁_mem⟩ hdist_pot
      have hL2c_pos : 0 < L2c := by positivity
      calc _ ≤ L2c * _ := mul_le_mul_of_nonneg_right (by dsimp only [L2c]; linarith) (norm_nonneg _)
        _ < L2c * (ε / (16 * L2c)) := mul_lt_mul_of_pos_left hd hL2c_pos
        _ = ε / 16 := by field_simp [hL2c_pos.ne']
    have hlam_d := h3_cl hσ (hdist.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    rw [Real.dist_eq] at hlam_d
    have ht3 : |lam₁ - lam₀| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log (slowD L1 j))) *
        diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * (Lambda3 L1 j * Rb_ball)) < ε / 16 := by
      have hL3c_pos : 0 < L3c := by positivity
      rw [hd_slow]
      have hd : |lam₁ - lam₀| < ε / (16 * L3c) := hlam_d.trans_le (min_le_left _ _)
      calc _ ≤ |lam₁ - lam₀| * L3c := mul_le_mul_of_nonneg_left (by dsimp only [L3c]; linarith) (abs_nonneg _)
        _ < (ε / (16 * L3c)) * L3c := mul_lt_mul_of_pos_right hd hL3c_pos
        _ = ε / 16 := by field_simp [hL3c_pos.ne']
    have ht5 : |ν₁ - ν₀| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) < ε / 16 := by
      have hLνc_pos : 0 < Lνc := by positivity
      have hd : |ν₁ - ν₀| < ε / (16 * Lνc) := by
        simpa [Real.dist_eq] using h4_cl hσ (hdist.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      have hfac5 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox ≤ Lνc := by
        dsimp only [Lνc]; have := mul_le_mul_of_nonneg_right hE0 hFbox_nn; linarith only [this]
      calc _ ≤ |ν₁ - ν₀| * Lνc := mul_le_mul_of_nonneg_left hfac5 (abs_nonneg _)
        _ < (ε / (16 * Lνc)) * Lνc := mul_lt_mul_of_pos_right hd hLνc_pos
        _ = ε / 16 := by field_simp [hLνc_pos.ne']
    have ht7 : |lam₁ * ν₁ - lam₀ * ν₀| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox * (Lambda3 L1 j * Rb_ball)) < ε / 16 := by
      have hLlamNuc_pos : 0 < LlamNuc := by positivity
      have hd : |lam₁ * ν₁ - lam₀ * ν₀| < ε / (16 * LlamNuc) := by
        simpa [Real.dist_eq] using h5_cl hσ (hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hfac : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox * (Lambda3 L1 j * Rb_ball) ≤ LlamNuc := by
        dsimp only [LlamNuc]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE0 hFbox_nn) (mul_nonneg (Lambda3_pos L1 j).le hRb_ball_nn)
        linarith only [this]
      calc _ ≤ |lam₁ * ν₁ - lam₀ * ν₀| * LlamNuc := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
        _ < (ε / (16 * LlamNuc)) * LlamNuc := mul_lt_mul_of_pos_right hd hLlamNuc_pos
        _ = ε / 16 := by field_simp [hLlamNuc_pos.ne']
    have ht46 : |ν₁| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
        ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
          fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖) +
        (lam₁ * |ν₁|) * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
        ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
          fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖) * (Lambda3 L1 j * Rb_ball) < 2 * (ε / 16) := by
      have hLMc_pos : 0 < LMc := by positivity
      have hLfc_tot_pos : 0 < Lfc_tot := by positivity
      have hνmax_pos : 0 < νmax := by positivity
      have hhd : |lam₁ - lam₀| < ε / (16 * Lfc_tot) := hlam_d.trans_le (min_le_right _ _)
      have hM_part : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
          (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2))) * M ≤ ε / 16 := by
        have h1 : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
            (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2))) ≤ LMc := by dsimp only [LMc]; linarith
        calc _ ≤ LMc * M := mul_le_mul_of_nonneg_right h1 hM_nn
          _ = ε / 16 := by dsimp only [M]; field_simp [hLMc_pos.ne']
      have hlam_part : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc * |lam₁ - lam₀| < ε / 16 := by
        have h1 : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc ≤ Lfc_tot := by
          dsimp only [Lfc_tot]; linarith
        calc _ ≤ Lfc_tot * |lam₁ - lam₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ < Lfc_tot * (ε / (16 * Lfc_tot)) := mul_lt_mul_of_pos_left hhd hLfc_tot_pos
          _ = ε / 16 := by field_simp [hLfc_tot_pos.ne']
      have hM_eq : (4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M) = ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M := by
        rw [hRb_slow]; ring
      have hA : |ν₁| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
              ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
          ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
              (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
            fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
              (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖) ≤
          νmax * (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M + Lfc * |lam₁ - lam₀|) := by
        rw [hM_eq]
        refine mul_le_mul hν₁_le (add_le_add ?_ hfc1)
          (add_nonneg (by have := (slowRb_pos L1 j).le; positivity) (norm_nonneg _)) hνmax_pos.le
        have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M by positivity)
        linarith
      have hB : (lam₁ * |ν₁|) * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
              ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
          ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
              (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀))) -
            fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
              (wienerPerTrunc (Lambda3 L1 j) (Z (clamp01 σ₀)))‖) * (Lambda3 L1 j * Rb_ball) ≤
          (lv.Q ^ (3000 : ℝ) * νmax) * (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M + Lfc * |lam₁ - lam₀|) *
            (Lambda3 L1 j * Rb_ball) := by
        rw [hM_eq]
        have hln : lam₁ * |ν₁| ≤ lv.Q ^ (3000 : ℝ) * νmax :=
          mul_le_mul hlam1_le hν₁_le (abs_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul hln (add_le_add ?_ hfc0)
          (add_nonneg (by have := (slowRb_pos L1 j).le; positivity) (norm_nonneg _)) (by positivity))
          (mul_nonneg (Lambda3_pos L1 j).le hRb_ball_nn)
        have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M by positivity)
        linarith
      linarith only [hA, hB, hM_part, hlam_part]
    linarith only [hsp, ht1, ht2, ht3, ht5, ht7, ht46, hε]
  have htri : GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ)) - GbFun ϱ hP m L1 j t0 cf h σ₀ (Z (clamp01 σ₀)) =
      (GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ)) - GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ₀))) +
      (GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ₀)) - GbFun ϱ hP m L1 j t0 cf h σ₀ (Z (clamp01 σ₀))) := by abel
  rw [htri]; exact (norm_add_le _ _).trans_lt (by linarith only [hp1, hp2])

set_option maxHeartbeats 800000 in
/-- Uniform convergence `GbFun (hn n) σ (Z σ) → GbFun h σ (Z σ)` over `σ : Icc 0 1`! -/
private lemma lateInst_Gb_tendsto (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamlo lamf L1 : ℝ} {j m : ℕ}
    {𝒦 : Set StripInput} {t0 : StripInput → ℝ} {cf : StripInput → Coeffs}
    (hL1 : 1 ≤ L1) (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamf : lamlo ≤ lamf)
    (h𝒦 : ∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h))
    {Rb d Rb_ball : ℝ} (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hd_ge1 : 1 ≤ d) (hRb_ball_nn : 0 ≤ Rb_ball)
    (hR_pot : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((level L1 j).Q ^ (3000 : ℝ)) * Rb_ball ≤ 1 / 2)
    (hn : ℕ → StripInput) (h : StripInput) (hhn : ∀ n, hn n ∈ 𝒦) (hh : h ∈ 𝒦)
    (hconv : StripInput.Tendsto (level L1 j) τ hn h)
    (Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j)) (hZ : ‖Z‖ ≤ Rb_ball) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ : Icc (0 : ℝ) 1,
      ‖GbFun ϱ hP m L1 j t0 cf (hn n) σ (Z σ) - GbFun ϱ hP m L1 j t0 cf h σ (Z σ)‖ ≤ ε := by
  set lv := level L1 j
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hH_pos : 0 < lv.H := lt_of_lt_of_le one_pos level_H_ge_one
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hRb_pos : 0 < Rb := hRb_slow ▸ slowRb_pos L1 j
  have hadm := (h𝒦 h hh).1
  have hJ := (h𝒦 h hh).2
  have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlamf hadm.old hJ
  have hse_le : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S
    have hh_pos : 0 < lv.h lamf := by
      unfold Level.h
      exact div_pos (lt_of_lt_of_le hlamlo hlamf) (pow_pos (Params.L_pos L1 j hL1) 12)
    linarith [div_nonneg (sq_nonneg (Real.log lv.Q)) hh_pos.le]
  obtain ⟨_, hct⟩ := joint_continuous lv hH_pos lamf τ cr Cr (lt_of_lt_of_le hlamlo hlamf) hτ K
    hn h (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
    (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv
  have hcoeff_unif := coeffs_unif_on_01 (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hse_le hct
  have hs0_neg_all : ∀ h' ∈ 𝒦, (cf h').s0 < 0 := fun h' hh' => by
    have h1 := (h𝒦 h' hh').2.rates.s0_lower
    have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
    nlinarith [mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)]
  have hs_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1,
      |lateS (cf (hn n)).s0 σ - lateS (cf h).s0 σ| ≤ δ := fun δ hδ => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hct.1 δ hδ
    refine ⟨N, fun n hn' σ hσ => ?_⟩
    have heq : lateS (cf (hn n)).s0 σ - lateS (cf h).s0 σ = (1 - σ) * ((cf (hn n)).s0 - (cf h).s0) := by
      unfold lateS; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [hσ.2])]
    have hd := (Real.dist_eq _ _ ▸ hN n hn').le
    calc (1 - σ) * |(cf (hn n)).s0 - (cf h).s0| ≤ 1 * δ := mul_le_mul (by linarith [hσ.1]) hd (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have ht_unif := tOfS_unif_tendsto hL1 (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old
    (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv
    (I := Icc (0 : ℝ) 1) (σn := fun n σ => lateS (cf (hn n)).s0 σ) (σ := fun σ => lateS (cf h).s0 σ)
    (fun n σ hσ => lateS_mem_Icc (hs0_neg_all _ (hhn n)).le hσ)
    (fun σ hσ => lateS_mem_Icc (hs0_neg_all _ hh).le hσ) hs_unif
  have hV_unif := V0_unif_tendsto_of_time_seq hT_nn hadm hconv
    (I := Icc (0 : ℝ) 1)
    (tn := fun n σ => tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (lateS (cf (hn n)).s0 σ))
    (t := fun σ => tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ))
    (fun n σ hσ =>
      have ht := (tOfS_spec hT_nn (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2
        (lateS_mem_Icc (hs0_neg_all _ (hhn n)).le hσ)).1
      ⟨(h𝒦 (hn n) (hhn n)).2.t0_pos.le.trans ht.1, ht.2⟩)
    (fun σ hσ =>
      have ht := (tOfS_spec hT_nn hadm.old hJ (lateS_mem_Icc (hs0_neg_all _ hh).le hσ)).1
      ⟨hJ.t0_pos.le.trans ht.1, ht.2⟩)
    ht_unif
  obtain ⟨_, _, _, hnu_unif_T, _⟩ := frame_unif_tendsto hL1 (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old hconv
  have hnu_cont_T : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
    have hFc : ContinuousOn h.F (Icc 0 lv.T) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => fun _ ht => (hadm.old.flow.entry ht i k).continuousWithinAt
    exact (continuousOn_const.mul ((((continuousOn_entry hFc 0 0).pow 2).add
      ((continuousOn_entry hFc 1 0).pow 2)).sqrt)).div_const _
  have hnu_uc_T := isCompact_Icc.uniformContinuousOn_of_continuous hnu_cont_T
  have hnuInv_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1,
      |(lv.nu (hn n).F (tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (lateS (cf (hn n)).s0 σ)))⁻¹ -
        (lv.nu h.F (tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ)))⁻¹| ≤ δ := fun δ hδ => by
    set νlo := √lamlo / lv.Q ^ (1500 : ℝ)
    have hνlo_pos : 0 < νlo := by positivity
    obtain ⟨δt, hδt, ht_uc⟩ := Metric.uniformContinuousOn_iff.1 hnu_uc_T (δ * νlo ^ 2 / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hnu_unif_T (δ * νlo ^ 2 / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := ht_unif (δt / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn' σ hσ => ?_⟩
    set tn := tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) (lateS (cf (hn n)).s0 σ)
    set t := tOfS lv h (t0 h) (cf h) (lateS (cf h).s0 σ)
    have htn_mem := (tOfS_spec hT_nn (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2
      (lateS_mem_Icc (hs0_neg_all _ (hhn n)).le hσ)).1
    have ht_mem := (tOfS_spec hT_nn hadm.old hJ (lateS_mem_Icc (hs0_neg_all _ hh).le hσ)).1
    have htn_T : tn ∈ Icc 0 lv.T := ⟨(h𝒦 (hn n) (hhn n)).2.t0_pos.le.trans htn_mem.1, htn_mem.2⟩
    have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
    have hνn_ge : νlo ≤ lv.nu (hn n).F tn :=
      (joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlamf (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2).2.1 tn htn_mem
    have hν_ge : νlo ≤ lv.nu h.F t := hjb.2.1 t ht_mem
    have hνn_pos : 0 < lv.nu (hn n).F tn := lt_of_lt_of_le hνlo_pos hνn_ge
    have hν_pos : 0 < lv.nu h.F t := lt_of_lt_of_le hνlo_pos hν_ge
    have hd1 : |lv.nu (hn n).F tn - lv.nu h.F tn| ≤ δ * νlo ^ 2 / 2 := hN₁ n ((le_max_left _ _).trans hn') tn htn_T
    have hd2 : |lv.nu h.F tn - lv.nu h.F t| ≤ δ * νlo ^ 2 / 2 := by
      have ht_close : dist tn t < δt := by
        rw [Real.dist_eq]; exact (hN₂ n ((le_max_right _ _).trans hn') σ hσ).trans_lt (by linarith)
      exact (Real.dist_eq _ _ ▸ ht_uc tn htn_T t ht_T ht_close).le
    have hdiff : |lv.nu (hn n).F tn - lv.nu h.F t| ≤ δ * νlo ^ 2 :=
      (abs_sub_le _ (lv.nu h.F tn) _).trans (by linarith)
    have hinv_eq : |(lv.nu (hn n).F tn)⁻¹ - (lv.nu h.F t)⁻¹| =
        |lv.nu (hn n).F tn - lv.nu h.F t| / (lv.nu (hn n).F tn * lv.nu h.F t) := by
      rw [inv_sub_inv hνn_pos.ne' hν_pos.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos hνn_pos hν_pos)]
    rw [hinv_eq, div_le_iff₀ (mul_pos hνn_pos hν_pos)]
    calc |lv.nu (hn n).F tn - lv.nu h.F t| ≤ δ * νlo ^ 2 := hdiff
      _ = δ * (νlo * νlo) := by ring
      _ ≤ δ * (lv.nu (hn n).F tn * lv.nu h.F t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hνn_ge hν_ge hνlo_pos.le hνn_pos.le) hδ.le
  -- Uniform continuity of `(σ, lam) ↦ potOpPer ... lam (Zx σ) (Z σ)` on compact `Icc 0 1 ×ˢ Icc (-Q^3000) Q^3000`!
  have hZ_bd : ∀ σ : Icc (0 : ℝ) 1, ‖Z σ‖ ≤ Rb_ball := fun σ => (ContinuousMap.norm_coe_le_norm Z σ).trans hZ
  have hpot_cont := potOpPer_joint_continuousOn (i := m + 2) (N := slowN L1 j) (by omega) hP
    (rhoLate_pos L1 j).le ϱ (hd_slow ▸ hd_ge1) (Lambda3_pos L1 j).le (by positivity : (0 : ℝ) ≤ lv.Q ^ (3000 : ℝ))
    Z hZ_bd hR_pot
  have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  -- Uniform constants across `σ ∈ Icc 0 1`
  have hD_pos : 0 < lv.D := exp_pos _
  have hL0_pos : 0 < Lambda0 L1 j := Lambda0_pos L1 j
  have hL2_pos : 0 < Lambda2 L1 j := Lambda2_pos L1 j
  have hL3_pos : 0 < Lambda3 L1 j := Lambda3_pos L1 j
  have hN_pos : 0 < slowN L1 j := slowN_pos L1 j
  have hlogd_nn : 0 ≤ log d := Real.log_nonneg hd_ge1
  have hdf_pos : 0 < diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) :=
    diffPerFactor_pos _ _ _ _ _
  set Fbox : ℝ := 64 * (Lambda0 L1 j * Rb) ^ 2 * (CV / lv.D ^ (9 / 10 : ℝ))
  have hFbox_nn : 0 ≤ Fbox := by positivity
  set L1c : ℝ := ((P.hi + 1) + Rb_ball) * (Lambda3 L1 j * Rb_ball) + 1
  set L2c : ℝ := lv.Q ^ (3000 : ℝ) + 1
  set L3c : ℝ := 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
    diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) * (Lambda3 L1 j * Rb_ball) + 1
  set νmax : ℝ := lv.Q ^ (1500 : ℝ) / √lamlo + 1
  set Bmax : ℝ := |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q + 2
  set Efac : ℝ := exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
    (lv.Q ^ (3000 : ℝ) * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
  set Lfc : ℝ := exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
    (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
    (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * Fbox + 1
  set LMc : ℝ := νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
    (Efac * (4 * Lambda0 L1 j ^ 2 * (16 * Rb ^ 2))) + 1
  set Lfc_tot : ℝ := νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc + 1
  set Lνc : ℝ := Efac * Fbox + 1
  set LlamNuc : ℝ := Efac * Fbox * (Lambda3 L1 j * Rb_ball) + 1
  intro ε hε
  obtain ⟨δpot, hδpot, hpot_cl⟩ := compact_contOn_prod_unif_eps (isCompact_Icc.prod isCompact_Icc) hpot_cont
    (ε := ε / (8 * L2c)) (by positivity)
  set δlam : ℝ := min (min (δpot / 2) (ε / (8 * L3c)))
    (min (ε / (8 * Lfc_tot)) (min (ε / (16 * L1c * Bmax)) (ε / (16 * LlamNuc * νmax))))
  have hδlam_pos : 0 < δlam :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set δB : ℝ := ε / (16 * L1c * (lv.Q ^ (3000 : ℝ) + 1))
  set δν : ℝ := min (ε / (8 * Lνc)) (ε / (16 * LlamNuc * (lv.Q ^ (3000 : ℝ) + 1)))
  obtain ⟨N₁, hN₁⟩ := hcoeff_unif (min δlam δB) (lt_min hδlam_pos (by positivity))
  obtain ⟨N₂, hN₂⟩ := hnuInv_unif δν (lt_min (by positivity) (by positivity))
  obtain ⟨N₃, hN₃⟩ := hV_unif (ε / (8 * LMc)) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn' σ => ?_⟩
  have hσ : (σ : ℝ) ∈ Icc (0 : ℝ) 1 := σ.2
  have hn1 := hN₁ n ((le_max_left _ _).trans hn') σ hσ
  have hn2 := hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') σ hσ
  have hn3 := hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') σ hσ
  set sn := lateS (cf (hn n)).s0 σ
  set s := lateS (cf h).s0 σ
  set tn := tOfS lv (hn n) (t0 (hn n)) (cf (hn n)) sn
  set t := tOfS lv h (t0 h) (cf h) s
  set lam₁ := (cf (hn n)).lam sn
  set lam₀ := (cf h).lam s
  set B₁ := (cf (hn n)).Bhat sn
  set B₀ := (cf h).Bhat s
  set ν₁ := (lv.nu (hn n).F tn)⁻¹
  set ν₀ := (lv.nu h.F t)⁻¹
  have hsn_mem : sn ∈ Icc (cf (hn n)).s0 0 := lateS_mem_Icc (hs0_neg_all _ (hhn n)).le hσ
  have hs_mem : s ∈ Icc (cf h).s0 0 := lateS_mem_Icc (hs0_neg_all _ hh).le hσ
  have htn_mem := (tOfS_spec hT_nn (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2 hsn_mem).1
  have ht_mem := (tOfS_spec hT_nn hadm.old hJ hs_mem).1
  have htn_T : tn ∈ Icc 0 lv.T := ⟨(h𝒦 (hn n) (hhn n)).2.t0_pos.le.trans htn_mem.1, htn_mem.2⟩
  have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
  have hjbn := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlamf (h𝒦 (hn n) (hhn n)).1.old (h𝒦 (hn n) (hhn n)).2
  have hlam₁_bd := hjbn.1 sn hsn_mem
  have hlam₀_bd := hjb.1 s hs_mem
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le hlamlo hlam₁_bd.1
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le hlamlo hlam₀_bd.1
  have hnu₁_pos : 0 < lv.nu (hn n).F tn := lt_of_lt_of_le (by positivity) (hjbn.2.1 tn htn_mem)
  have hnu₀_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) (hjb.2.1 t ht_mem)
  have hν₁_le : |ν₁| ≤ νmax := by
    rw [abs_of_pos (inv_pos.2 hnu₁_pos)]
    have h1 : (lv.nu (hn n).F tn)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (hjbn.2.1 tn htn_mem)
    rw [inv_div] at h1; linarith only [h1]
  have hν₀_le : |ν₀| ≤ νmax := by
    rw [abs_of_pos (inv_pos.2 hnu₀_pos)]
    have h1 : (lv.nu h.F t)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (hjb.2.1 t ht_mem)
    rw [inv_div] at h1; linarith only [h1]
  have hB₀_le : |B₀| ≤ Bmax := by linarith [hjb.2.2 s hs_mem]
  have hV₁_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ (h𝒦 (hn n) (hhn n)).1.V0) htn_T
  have hV₀_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht_T
  have hbox0 : ∀ k : Fin 2, (∫ w in freqBox2D (Lambda0 L1 j),
      ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (if k = 0 then (fun p => (h.V0 t p).1) else (fun p => (h.V0 t p).2)) u : ℂ)) w‖) ≤ Fbox := by
    intro k; rw [hRb_slow]; fin_cases k
    · exact cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV₀_props.2.2.2.1 p hp).trans_eq (div_eq_inv_mul _ _).symm
    · exact cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV₀_props.2.2.2.2 p hp).trans_eq (div_eq_inv_mul _ _).symm
  have hM0_le : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ ≤
      diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) := by
    unfold diffPerFactor
    rw [abs_of_pos hlam₀_pos, abs_of_pos (rpow_pos_of_pos hQ_pos _)]
    have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
    have hΛ := (Lambda3_pos L1 j).le
    gcongr; exact hlam₀_bd.2
  have hR_pot0 : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * Rb_ball ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hM0_le hRb_ball_nn).trans hR_pot
  unfold GbFun
  rw [← wienerPerTrunc_sub]
  refine (wienerPerTrunc_norm_le (Lambda3 L1 j) _).trans ?_
  rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV₁_props.1.1.continuousOn) (hRb_slow ▸ hV₁_props.1.2.continuousOn),
    lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV₀_props.1.1.continuousOn) (hRb_slow ▸ hV₀_props.1.2.continuousOn)]
  set M := ε / (8 * LMc)
  have hM_nn : 0 ≤ M := by positivity
  have hsup12 : ∀ p ∈ sqrSet (2 * slowRb L1 j),
      |((hn n).V0 tn p).1 - (h.V0 t p).1| ≤ M ∧ |((hn n).V0 tn p).2 - (h.V0 t p).2| ≤ M := fun p hp => by
    have hnorm := hn3 p (hRb_eq ▸ hRb_slow ▸ hp)
    rw [Prod.norm_def, max_le_iff] at hnorm
    exact ⟨by simpa [Real.norm_eq_abs] using hnorm.1, by simpa [Real.norm_eq_abs] using hnorm.2⟩
  have hsp := lateRHS_sub_params (i := m + 2) (N := slowN L1 j) (by omega) hP (rhoLate_pos L1 j).le ϱ
    (slowRb_pos L1 j) (Lambda0_pos L1 j).le (slowN_pos L1 j) hCp_nn hCp (hd_slow ▸ hd_ge1)
    (Lambda3_pos L1 j).le (Lambda2_pos L1 j).le (B₁ := B₁) (B₂ := B₀) (ν₁ := ν₁) (ν₂ := ν₀)
    hlam₁_pos hlam₀_pos hFbox_nn hM_nn hM_nn
    (hRb_slow ▸ hV₁_props.1.1.continuousOn) (hRb_slow ▸ hV₀_props.1.1.continuousOn)
    (hRb_slow ▸ hV₁_props.1.2.continuousOn) (hRb_slow ▸ hV₀_props.1.2.continuousOn)
    (hbox0 0) (hbox0 1) (fun p hp => (hsup12 p hp).1) (fun p hp => (hsup12 p hp).2)
    hR_pot0 (hZ_bd σ)
  dsimp only at hsp
  have hlam_d : |lam₁ - lam₀| ≤ δlam := hn1.1.trans (min_le_left _ _)
  have hB_d : |B₁ - B₀| ≤ δB := hn1.2.trans (min_le_right _ _)
  have hE1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) * (lam₁ * slowRb L1 j / π) *
      (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ Efac := by
    rw [hRb_slow]; dsimp only [Efac]; have := hlam₁_bd.2; gcongr
  have hE0 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) * (lam₀ * slowRb L1 j / π) *
      (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ Efac := by
    rw [hRb_slow]; dsimp only [Efac]; have := hlam₀_bd.2; gcongr
  have hZ_tr : ‖wienerPerTrunc (Lambda3 L1 j) (Z σ)‖ ≤ Rb_ball := (wienerPerTrunc_norm_le _ _).trans (hZ_bd _)
  have hfc_helper : ∀ (f : ℝ × ℝ → ℝ) (hf_c : ContinuousOn f (sqrSet (2 * slowRb L1 j))),
      (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) f u : ℂ)) w‖) ≤ Fbox →
      ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hf_c
          lam₁ (slowN_pos L1 j) (Lambda2 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
        fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hf_c
          lam₀ (slowN_pos L1 j) (Lambda2 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖ ≤
        Lfc * |lam₁ - lam₀| := fun f hf_c hbox => by
    refine (fieldCompPer_sub_lam_explicit (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le
      (slowN_pos L1 j) (Lambda2_pos L1 j).le hf_c hlam₁_pos hlam₀_pos _).trans ?_
    have hexp_le : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z σ)‖)) ≤
        exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) := by
      apply exp_le_exp.2; gcongr
    have hterm_le : Rb / (π * slowN L1 j) + lam₁ * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) ≤
        Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j) := by
      have := hlam₁_bd.2; gcongr
    have hint_nn : 0 ≤ ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖ :=
      MeasureTheory.integral_nonneg fun _ => norm_nonneg _
    have h1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z σ)‖)) *
        (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
        (slowRb L1 j / (π * slowN L1 j) + lam₁ * slowRb L1 j ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * |lam₁ - lam₀| *
        (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) f u : ℂ)) w‖) ≤
        (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
        (Rb / (π * slowN L1 j) + lv.Q ^ (3000 : ℝ) * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) * Fbox) * |lam₁ - lam₀| := by
      rw [hRb_slow]
      have hp1 := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ 2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1)
      have hp2 := mul_le_mul hp1 hterm_le (by positivity) (by positivity)
      have hp3 := mul_le_mul hp2 (hRb_slow ▸ hbox) hint_nn (by positivity)
      calc _ = (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖wienerPerTrunc (Lambda3 L1 j) (Z σ)‖)) *
            (2 * (slowN L1 j : ℝ) * Lambda2 L1 j + 1) *
            (Rb / (π * slowN L1 j) + lam₁ * Rb ^ 2 * Lambda2 L1 j / (π * slowN L1 j)) *
            (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖)) * |lam₁ - lam₀| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Lfc]; linarith) (abs_nonneg _))
  have hfc0 := hfc_helper (fun p => (h.V0 t p).1) (hRb_slow ▸ hV₀_props.1.1.continuousOn) (by simpa using hbox0 0)
  have hfc1 := hfc_helper (fun p => (h.V0 t p).2) (hRb_slow ▸ hV₀_props.1.2.continuousOn) (by simpa using hbox0 1)
  have ht1 : |lam₁ * B₁ - lam₀ * B₀| * (((P.hi + 1) + Rb_ball) * (Lambda3 L1 j * Rb_ball)) ≤ ε / 8 := by
    have hsplit_B : |lam₁ * B₁ - lam₀ * B₀| ≤ lam₁ * |B₁ - B₀| + |lam₁ - lam₀| * |B₀| := by
      have : lam₁ * B₁ - lam₀ * B₀ = lam₁ * (B₁ - B₀) + (lam₁ - lam₀) * B₀ := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hlam₁_pos])
    have hBmax_pos : 0 < Bmax := by positivity
    have hL1c_pos : 0 < L1c := by positivity
    have h1a : lam₁ * |B₁ - B₀| ≤ ε / (16 * L1c) := by
      calc lam₁ * |B₁ - B₀| ≤ (lv.Q ^ (3000 : ℝ) + 1) * δB := mul_le_mul (by linarith [hlam₁_bd.2]) hB_d (abs_nonneg _) (by positivity)
        _ = ε / (16 * L1c) := by dsimp only [δB]; field_simp [hL1c_pos.ne']
    have h1b : |lam₁ - lam₀| * |B₀| ≤ ε / (16 * L1c) := by
      have hdl : |lam₁ - lam₀| ≤ ε / (16 * L1c * Bmax) :=
        hlam_d.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc |lam₁ - lam₀| * |B₀| ≤ (ε / (16 * L1c * Bmax)) * Bmax := mul_le_mul hdl hB₀_le (abs_nonneg _) (by positivity)
        _ = ε / (16 * L1c) := by field_simp [hBmax_pos.ne', hL1c_pos.ne']
    have hsum1 : ε / (16 * L1c) + ε / (16 * L1c) = ε / (8 * L1c) := by ring
    have hbd1 : |lam₁ * B₁ - lam₀ * B₀| ≤ ε / (8 * L1c) := by linarith only [hsplit_B, h1a, h1b, hsum1]
    calc _ ≤ (ε / (8 * L1c)) * L1c := mul_le_mul hbd1 (by dsimp only [L1c]; linarith) (by positivity) (by positivity)
      _ = ε / 8 := by field_simp [hL1c_pos.ne']
  have ht2 : lam₁ * ‖potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
      (slowD L1 j) (Lambda3 L1 j) lam₁ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z σ)))
        (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
      potOpPer hP.lo_pos hP.lo_lt_hi (rhoLate_pos L1 j).le ϱ P.p (profile_p_contDiff hP)
      (slowD L1 j) (Lambda3 L1 j) lam₀ (wienerPerDeriv (slowN L1 j) (Lambda3 L1 j) (wienerPerTrunc (Lambda3 L1 j) (Z σ)))
        (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖ ≤ ε / 8 := by
    have hL2c_pos : 0 < L2c := by positivity
    have hdist_p : dist ((σ : ℝ), lam₁) ((σ : ℝ), lam₀) < δpot := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact (hlam_d.trans ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    have hpd := hpot_cl ((σ : ℝ), lam₁) ⟨hσ, by linarith [hlam₁_bd.1, rpow_pos_of_pos hQ_pos (3000 : ℝ)], hlam₁_bd.2⟩
      ((σ : ℝ), lam₀) ⟨hσ, by linarith [hlam₀_bd.1, rpow_pos_of_pos hQ_pos (3000 : ℝ)], hlam₀_bd.2⟩ hdist_p
    dsimp only at hpd
    rw [clamp01_eq_self hσ] at hpd
    calc _ ≤ L2c * (ε / (8 * L2c)) := mul_le_mul (by dsimp only [L2c]; linarith [hlam₁_bd.2]) hpd.le (norm_nonneg _) hL2c_pos.le
      _ = ε / 8 := by field_simp [hL2c_pos.ne']
  have ht3 : |lam₁ - lam₀| * (16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log (slowD L1 j))) *
      diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * (Lambda3 L1 j * Rb_ball)) ≤ ε / 8 := by
    rw [hd_slow]
    have hdl : |lam₁ - lam₀| ≤ ε / (8 * L3c) := hlam_d.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hfac : 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * (Lambda3 L1 j * Rb_ball) ≤ L3c := by
      have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
      have h1 : 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ * (Lambda3 L1 j * Rb_ball) ≤
          16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
          diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) * (Lambda3 L1 j * Rb_ball) := by
        gcongr
      dsimp only [L3c]; linarith
    have hL3c_pos : 0 < L3c := by positivity
    have hdf0_nn : 0 ≤ diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam₀ :=
      (diffPerFactor_pos _ _ _ _ _).le
    calc _ ≤ (ε / (8 * L3c)) * L3c := mul_le_mul hdl hfac (by positivity) (by positivity)
      _ = ε / 8 := by field_simp [hL3c_pos.ne']
  have ht5 : |ν₁ - ν₀| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
      (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) ≤ ε / 8 := by
    have hLνc_pos : 0 < Lνc := by positivity
    have hd : |ν₁ - ν₀| ≤ ε / (8 * Lνc) := hn2.trans (min_le_left _ _)
    have hfac5 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox ≤ Lνc := by
      dsimp only [Lνc]; have := mul_le_mul_of_nonneg_right hE0 hFbox_nn; linarith only [this]
    calc _ ≤ (ε / (8 * Lνc)) * Lνc := mul_le_mul hd hfac5 (by have := (slowRb_pos L1 j).le; positivity) (by positivity)
      _ = ε / 8 := by field_simp [hLνc_pos.ne']
  have ht7 : |lam₁ * ν₁ - lam₀ * ν₀| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
      (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox * (Lambda3 L1 j * Rb_ball)) ≤ ε / 8 := by
    have hLlamNuc_pos : 0 < LlamNuc := by positivity
    have hνmax_pos : 0 < νmax := by positivity
    have hsplit_ln : |lam₁ * ν₁ - lam₀ * ν₀| ≤ lam₁ * |ν₁ - ν₀| + |lam₁ - lam₀| * |ν₀| := by
      have : lam₁ * ν₁ - lam₀ * ν₀ = lam₁ * (ν₁ - ν₀) + (lam₁ - lam₀) * ν₀ := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hlam₁_pos])
    have h1a : lam₁ * |ν₁ - ν₀| ≤ ε / (16 * LlamNuc) := by
      have hd : |ν₁ - ν₀| ≤ ε / (16 * LlamNuc * (lv.Q ^ (3000 : ℝ) + 1)) := hn2.trans (min_le_right _ _)
      have hQ1_pos : 0 < lv.Q ^ (3000 : ℝ) + 1 := by positivity
      calc lam₁ * |ν₁ - ν₀| ≤ (lv.Q ^ (3000 : ℝ) + 1) * (ε / (16 * LlamNuc * (lv.Q ^ (3000 : ℝ) + 1))) :=
            mul_le_mul (by linarith [hlam₁_bd.2]) hd (abs_nonneg _) hQ1_pos.le
        _ = ε / (16 * LlamNuc) := by field_simp [hLlamNuc_pos.ne', hQ1_pos.ne']
    have h1b : |lam₁ - lam₀| * |ν₀| ≤ ε / (16 * LlamNuc) := by
      have hdl : |lam₁ - lam₀| ≤ ε / (16 * LlamNuc * νmax) :=
        hlam_d.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      calc |lam₁ - lam₀| * |ν₀| ≤ (ε / (16 * LlamNuc * νmax)) * νmax := mul_le_mul hdl hν₀_le (abs_nonneg _) (by positivity)
        _ = ε / (16 * LlamNuc) := by field_simp [hLlamNuc_pos.ne', hνmax_pos.ne']
    have hfac : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₀ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox * (Lambda3 L1 j * Rb_ball) ≤ LlamNuc := by
      dsimp only [LlamNuc]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE0 hFbox_nn) (mul_nonneg (Lambda3_pos L1 j).le hRb_ball_nn)
      linarith only [this]
    have hsum7 : ε / (16 * LlamNuc) + ε / (16 * LlamNuc) = ε / (8 * LlamNuc) := by ring
    have hbd7 : |lam₁ * ν₁ - lam₀ * ν₀| ≤ ε / (8 * LlamNuc) := by linarith only [hsplit_ln, h1a, h1b, hsum7]
    calc _ ≤ (ε / (8 * LlamNuc)) * LlamNuc := mul_le_mul hbd7 hfac (by have := (slowRb_pos L1 j).le; positivity) (by positivity)
      _ = ε / 8 := by field_simp [hLlamNuc_pos.ne']
  have ht46 : |ν₁| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
      ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
          (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
        fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
          (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖) +
      (lam₁ * |ν₁|) * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
      ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
          (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
        fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
          (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖) * (Lambda3 L1 j * Rb_ball) ≤ 2 * (ε / 8) := by
    have hLMc_pos : 0 < LMc := by positivity
    have hLfc_tot_pos : 0 < Lfc_tot := by positivity
    have hνmax_pos : 0 < νmax := by positivity
    have hhd : |lam₁ - lam₀| ≤ ε / (8 * Lfc_tot) := hlam_d.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hM_part : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
        (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2))) * M ≤ ε / 8 := by
      have h1 : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) *
          (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2))) ≤ LMc := by dsimp only [LMc]; linarith
      calc _ ≤ LMc * M := mul_le_mul_of_nonneg_right h1 hM_nn
        _ = ε / 8 := by dsimp only [M]; field_simp [hLMc_pos.ne']
    have hlam_part : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc * |lam₁ - lam₀| ≤ ε / 8 := by
      have h1 : νmax * (1 + lv.Q ^ (3000 : ℝ) * (Lambda3 L1 j * Rb_ball)) * Lfc ≤ Lfc_tot := by
        dsimp only [Lfc_tot]; linarith
      calc _ ≤ Lfc_tot * (ε / (8 * Lfc_tot)) := mul_le_mul h1 hhd (abs_nonneg _) hLfc_tot_pos.le
        _ = ε / 8 := by field_simp [hLfc_tot_pos.ne']
    have hM_eq : (4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M) = ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M := by
      rw [hRb_slow]; ring
    have hA : |ν₁| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
            ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
        ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
          fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.2.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖) ≤
        νmax * (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M + Lfc * |lam₁ - lam₀|) := by
      rw [hM_eq]
      refine mul_le_mul hν₁_le (add_le_add ?_ hfc1)
        (add_nonneg (by have := (slowRb_pos L1 j).le; positivity) (norm_nonneg _)) hνmax_pos.le
      have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M by positivity)
      linarith
    have hB : (lam₁ * |ν₁|) * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
          (lam₁ * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
            ((4 * Lambda0 L1 j ^ 2) * (16 * slowRb L1 j ^ 2 * M)) +
        ‖fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₁ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z σ)) -
          fieldCompPer (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le (hRb_slow ▸ hV₀_props.1.1.continuousOn) lam₀ (slowN_pos L1 j) (Lambda2 L1 j)
            (wienerPerTrunc (Lambda3 L1 j) (Z σ))‖) * (Lambda3 L1 j * Rb_ball) ≤
        (lv.Q ^ (3000 : ℝ) * νmax) * (Efac * ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M + Lfc * |lam₁ - lam₀|) *
          (Lambda3 L1 j * Rb_ball) := by
      rw [hM_eq]
      have hln : lam₁ * |ν₁| ≤ lv.Q ^ (3000 : ℝ) * νmax :=
        mul_le_mul hlam₁_bd.2 hν₁_le (abs_nonneg _) (by positivity)
      refine mul_le_mul_of_nonneg_right (mul_le_mul hln (add_le_add ?_ hfc0)
        (add_nonneg (by have := (slowRb_pos L1 j).le; positivity) (norm_nonneg _)) (by positivity))
        (mul_nonneg (Lambda3_pos L1 j).le hRb_ball_nn)
      have := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ ((4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2)) * M by positivity)
      linarith
    linarith only [hA, hB, hM_part, hlam_part]
  linarith only [hsp, ht1, ht2, ht3, ht5, ht7, ht46, hε]

/-- Periodization matching error `match_bd` on `|X| ≤ Rb / 2, y ∈ P.E` via
`perLineToPer_match_iteratedDeriv` + `jetCurveEval_contDiffOn_le_and_bound`! -/
private lemma lateInst_match_bd (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Cϱ Rb lam₀ ρ Λ_in Λ₂ B_tail : ℝ} {N m : ℕ}
    (hCϱ : 0 < Cϱ)
    (hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (hRb : 0 < Rb) (hlam₀ : 1 ≤ lam₀) (hN : 0 < N) (hρ : 0 < ρ)
    (hfit : lam₀ * Rb < π * N) (hΛ_in : 0 ≤ Λ_in) (hΛ₂ : 0 < Λ₂) (hB : 0 ≤ B_tail)
    {u₁ : WienerLine 0 (JetC (m + 2) P.lo P.hi)} (hsupp : HasFreqSupportLine Λ_in u₁)
    (hsep : 2 * Λ_in ≤ lam₀ * Λ₂ / (2 * π))
    (hbound_r : ∀ r ≤ m,
      ((m + 3 : ℝ) * (lam₀ ^ r * ((8 * Cϱ ^ 2 * exp 4 / π) *
        ((Nat.factorial (2 * r) : ℝ) / (((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) ^ (2 * r)) *
        ‖u₁‖ * exp (-(((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) * √Λ₂)))) ≤ B_tail) :
    ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ Rb / 2 ∧ z.2 ∈ P.E},
      ‖iteratedFDerivWithin ℝ i
          (fun z : ℝ × ℝ => evalPerGraph (perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₁) (lam₀ * z.1, z.2) -
            evalLineGraph u₁ z)
          {z : ℝ × ℝ | |z.1| ≤ Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤
        (2 : ℝ) ^ m * (m.factorial : ℝ) * B_tail := by
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le one_pos hlam₀
  set a := perLineToPer ϱ Rb lam₀ hN ρ Λ₂ u₁
  let G : ℝ → JetC (m + 2) P.lo P.hi := fun X => wienerPerEval a (lam₀ * X) - wienerLineEval u₁ X
  have hS_eq : {z : ℝ × ℝ | |z.1| ≤ Rb / 2 ∧ z.2 ∈ P.E} = Icc (-(Rb / 2)) (Rb / 2) ×ˢ Eset P.lo P.hi := by
    ext ⟨x, y⟩; simp [abs_le, Eset_eq_profile_E]
  have hG_cd : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun X : ℝ => wienerPerEval a (lam₀ * X)) :=
      (wienerPerEval_contDiff_and_bound hN hρ a).1.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ (wienerLineEval u₁) :=
      (wienerLineEval_bandLimited_contDiff_and_deriv (ρ := 0) le_rfl hΛ_in u₁ hsupp).1
    exact h1.sub h2
  have huniq : UniqueDiffOn ℝ (Icc (-(Rb / 2)) (Rb / 2)) := uniqueDiffOn_Icc (by linarith)
  have hG_der : ∀ r ≤ m, ∀ X ∈ Icc (-(Rb / 2)) (Rb / 2),
      ‖iteratedDerivWithin r G (Icc (-(Rb / 2)) (Rb / 2)) X‖ ≤ B_tail := by
    intro r hr X hX
    have hX_abs : |X| ≤ Rb / 2 := abs_le.2 hX
    set v := iteratedDerivWithin r G (Icc (-(Rb / 2)) (Rb / 2)) X
    -- Bound each component `‖v.val k y‖ ≤ k! * (B_tail / (m + 3))` using `perLineToPer_match_iteratedDeriv`!
    have hcomp : ∀ (k : Fin (m + 3)) (y : Eset P.lo P.hi),
        ‖v.val k y‖ ≤ (k.1.factorial : ℝ) * (B_tail / (m + 3 : ℝ)) := by
      intro k y
      let φ : JetC (m + 2) P.lo P.hi →L[ℂ] ℂ := JetC.evalCLM k y
      have hφ_norm : ‖φ‖ ≤ (k.1.factorial : ℝ) :=
        LinearMap.mkContinuous_norm_le _ (by positivity) fun f => JetC.apply_norm_le f k y
      let φR : JetC (m + 2) P.lo P.hi →L[ℝ] ℂ := φ.restrictScalars ℝ
      have hv_eq : φ v = iteratedDerivWithin r (φ ∘ G) (Icc (-(Rb / 2)) (Rb / 2)) X := by
        dsimp only [v]
        have h1 : φR (iteratedDerivWithin r G (Icc (-(Rb / 2)) (Rb / 2)) X) =
            iteratedDerivWithin r (φR ∘ G) (Icc (-(Rb / 2)) (Rb / 2)) X := by
          rw [iteratedDerivWithin_eq_iteratedDeriv huniq ((hG_cd.of_le (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt) hX,
            iteratedDerivWithin_eq_iteratedDeriv huniq (((φR.contDiff.comp hG_cd).of_le (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt) hX]
          have hc := φR.iteratedFDeriv_comp_left (hG_cd.contDiffAt (x := X)) (show (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          have happly := congrFun (congrArg DFunLike.coe hc) (fun _ : Fin r => (1 : ℝ))
          simpa only [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.compContinuousMultilinearMap_coe,
            Function.comp_apply] using happly.symm
        exact h1
      -- Relate `φ ∘ G` to `H(t) = φ (wienerPerEval a t) - φ (wienerLineEval u₁ (t / lam₀))` via `t = lam₀ * X`!
      let H : ℝ → ℂ := fun t => φ (wienerPerEval a t) - φ (wienerLineEval u₁ (t / lam₀))
      have hH_cd : ContDiff ℝ ∞ H := by
        have h1 : ContDiff ℝ ∞ (fun t : ℝ => φ (wienerPerEval a t)) :=
          φR.contDiff.comp (wienerPerEval_contDiff_and_bound hN hρ a).1
        have h2 : ContDiff ℝ ∞ (fun t : ℝ => φ (wienerLineEval u₁ (t / lam₀))) :=
          φR.contDiff.comp ((wienerLineEval_bandLimited_contDiff_and_deriv (ρ := 0) le_rfl hΛ_in u₁ hsupp).1.comp
            (contDiff_id.div_const lam₀))
        exact h1.sub h2
      have hφG_eq : (φ ∘ G) = fun X => H (lam₀ * X) := funext fun X' => by
        simp only [Function.comp_apply, G, H, map_sub, mul_div_cancel_left₀ _ hlam₀_pos.ne']
      have huniq_lam : UniqueDiffOn ℝ (Icc (-(lam₀ * Rb / 2)) (lam₀ * Rb / 2)) :=
        uniqueDiffOn_Icc (by nlinarith [hlam₀_pos, hRb])
      have hlamX_mem : lam₀ * X ∈ Icc (-(lam₀ * Rb / 2)) (lam₀ * Rb / 2) := by
        constructor <;> nlinarith [hX.1, hX.2, hlam₀_pos]
      have hder_scale : iteratedDerivWithin r (φ ∘ G) (Icc (-(Rb / 2)) (Rb / 2)) X =
          (lam₀ ^ r : ℝ) • iteratedDerivWithin r H (Icc (-(lam₀ * Rb / 2)) (lam₀ * Rb / 2)) (lam₀ * X) := by
        change iteratedDerivWithin r (φR ∘ G) (Icc (-(Rb / 2)) (Rb / 2)) X = _
        rw [iteratedDerivWithin_eq_iteratedDeriv huniq (((φR.contDiff.comp hG_cd).of_le (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt) hX,
          iteratedDerivWithin_eq_iteratedDeriv huniq_lam ((hH_cd.of_le (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt) hlamX_mem,
          show (φR ∘ G) = fun X => H (lam₀ * X) from hφG_eq]
        -- Induction on `r` for `iteratedDeriv r (fun X => H (lam₀ * X)) X = lam₀^r • iteratedDeriv r H (lam₀ * X)`
        have hind : ∀ (n : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f → ∀ x : ℝ,
            iteratedDeriv n (fun t => f (lam₀ * t)) x = (lam₀ ^ n : ℝ) • iteratedDeriv n f (lam₀ * x) := by
          intro n
          induction n with
          | zero => intro f _ x; simp
          | succ n ih =>
            intro f hf x
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfn : (fun t => iteratedDeriv n (fun s => f (lam₀ * s)) t) =
                fun t => (lam₀ ^ n : ℝ) • iteratedDeriv n f (lam₀ * t) :=
              funext fun t => ih f hf t
            change deriv (fun t => iteratedDeriv n (fun s => f (lam₀ * s)) t) x = _
            rw [hfn]
            have hd1 : HasDerivAt (fun t : ℝ => iteratedDeriv n f (lam₀ * t))
                (lam₀ • deriv (iteratedDeriv n f) (lam₀ * x)) x := by
              have hf' : ContDiff ℝ (n + 1 : ℕ) f :=
                hf.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
              have hfd : DifferentiableAt ℝ (iteratedDeriv n f) (lam₀ * x) :=
                (hf'.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt
              have hc := hfd.hasDerivAt.scomp x (by simpa using (hasDerivAt_id x).const_mul lam₀)
              exact hc.congr_deriv (by rw [Complex.real_smul])
            have hd2 := hd1.const_smul (lam₀ ^ n : ℝ)
            change deriv (lam₀ ^ n • fun t => iteratedDeriv n f (lam₀ * t)) x = _
            rw [hd2.deriv, smul_smul, ← pow_succ]
        exact hind r H hH_cd X
      have hmatch := (perLineToPer_match_iteratedDeriv ϱ hCϱ hϱ_gev hRb hlam₀_pos hN (ρ := ρ) hfit hΛ₂ hsupp hsep φ).2.2
        r (lam₀ * X) (abs_le.2 hlamX_mem)
      have hval_norm : ‖v.val k y‖ = ‖φ v‖ := rfl
      rw [hval_norm, hv_eq, hder_scale, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hlam₀_pos r)]
      have hmul := mul_le_mul_of_nonneg_left hmatch (pow_nonneg hlam₀_pos.le r)
      have hstep : lam₀ ^ r * (‖φ‖ * (8 * Cϱ ^ 2 * exp 4 / π) *
          ((Nat.factorial (2 * r) : ℝ) / (((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) ^ (2 * r)) *
          ‖u₁‖ * exp (-(((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) * √Λ₂)) ≤
          (k.1.factorial : ℝ) * (B_tail / (m + 3 : ℝ)) := by
        have hbr := hbound_r r hr
        have hpos3 : (0 : ℝ) < (m + 3 : ℝ) := by positivity
        have hdiv : lam₀ ^ r * ((8 * Cϱ ^ 2 * exp 4 / π) *
            ((Nat.factorial (2 * r) : ℝ) / (((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) ^ (2 * r)) *
            ‖u₁‖ * exp (-(((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) * √Λ₂)) ≤
            B_tail / (m + 3 : ℝ) := (le_div_iff₀' hpos3).2 hbr
        calc lam₀ ^ r * (‖φ‖ * (8 * Cϱ ^ 2 * exp 4 / π) *
              ((Nat.factorial (2 * r) : ℝ) / (((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) ^ (2 * r)) *
              ‖u₁‖ * exp (-(((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) * √Λ₂))
            = ‖φ‖ * (lam₀ ^ r * ((8 * Cϱ ^ 2 * exp 4 / π) *
              ((Nat.factorial (2 * r) : ℝ) / (((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) ^ (2 * r)) *
              ‖u₁‖ * exp (-(((2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))) / 4) * √Λ₂))) := by ring
          _ ≤ (k.1.factorial : ℝ) * (B_tail / (m + 3 : ℝ)) :=
              mul_le_mul hφ_norm hdiv (by positivity) (by positivity)
      exact hmul.trans hstep
    -- Assemble `‖v‖ = ∑ k : Fin (m + 3), (1 / k!) * ‖v.val k‖ ≤ (m + 3) * (B_tail / (m + 3)) = B_tail`!
    change ∑ k : Fin (m + 3), (1 / (k.1.factorial : ℝ)) * ‖v.val k‖ ≤ B_tail
    have hterm : ∀ k : Fin (m + 3), (1 / (k.1.factorial : ℝ)) * ‖v.val k‖ ≤ B_tail / (m + 3 : ℝ) := fun k => by
      have hk_le : ‖v.val k‖ ≤ (k.1.factorial : ℝ) * (B_tail / (m + 3 : ℝ)) :=
        (ContinuousMap.norm_le _ (by positivity)).2 fun y => hcomp k y
      have hfac_pos : (0 : ℝ) < (k.1.factorial : ℝ) := by positivity
      calc (1 / (k.1.factorial : ℝ)) * ‖v.val k‖
          ≤ (1 / (k.1.factorial : ℝ)) * ((k.1.factorial : ℝ) * (B_tail / (m + 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = B_tail / (m + 3 : ℝ) := by field_simp [hfac_pos.ne']
    calc ∑ k : Fin (m + 3), (1 / (k.1.factorial : ℝ)) * ‖v.val k‖
        ≤ ∑ _k : Fin (m + 3), (B_tail / (m + 3 : ℝ)) := Finset.sum_le_sum fun k _ => hterm k
      _ = ((m + 3 : ℕ) : ℝ) * (B_tail / (m + 3 : ℝ)) := by simp
      _ = B_tail := by push_cast; field_simp
  have hjet := jetCurveEval_contDiffOn_le_and_bound (k := m) (i := m + 2) (by omega)
    hP.lo_pos hP.lo_lt_hi huniq G B_tail hB (hG_cd.contDiffOn.of_le (by simp)) hG_der
  intro i hi p hp
  rw [hS_eq] at hp ⊢
  have heq : EqOn (fun z : ℝ × ℝ => evalPerGraph a (lam₀ * z.1, z.2) - evalLineGraph u₁ z)
      (jetCurveEval G) (Icc (-(Rb / 2)) (Rb / 2) ×ˢ Eset P.lo P.hi) := fun z hz => by
    dsimp only; unfold evalPerGraph evalLineGraph
    rw [jetCurveEval_of_mem (q := (lam₀ * z.1, z.2)) _ hz.2, jetCurveEval_of_mem _ hz.2, jetCurveEval_of_mem _ hz.2]
    rfl
  rw [iteratedFDerivWithin_congr heq hp]
  refine (hjet.2 i hi p hp).trans ?_
  have h2pow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
  gcongr

/-! ### Section 4: Part 1 of `(B5.3)` — Operator, symmetry, initial datum & convergence -/

set_option maxHeartbeats 800000 in
/-- Part 1 of `(B5.3)`: all Banach-space, symmetry, `Zi`, and `Gb` operator obligations! -/
theorem lateInst_op (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Ls_max : ℝ := (|Cr| + 1) * lv.Q ^ (2 : ℝ)
      let M0_b : ℝ := Rb_ball / (4 * Ls_max)
      let LG_b : ℝ := 1 / (2 * Ls_max)
      let Se := EarlySym P m L1 j
      let Sb := LateSym P m L1 j
      let Zi := ZiFun ϱ (P := P) m L1 j
      let Gb := GbFun ϱ hP m L1 j t0 cf
      ((0 : LateSpace P m L1 j) ∈ Sb) ∧
      IsClosed Sb ∧
      (∀ x y, x ∈ Sb → y ∈ Sb → x + y ∈ Sb) ∧
      (∀ (c : ℝ) (x : LateSpace P m L1 j), x ∈ Sb → c • x ∈ Sb) ∧
      (0 < Rb_ball) ∧ (0 ≤ M0_b) ∧ (0 ≤ LG_b) ∧ (0 < Ls_max) ∧
      (∀ h ∈ 𝒦, -(cf h).s0 ≤ Ls_max) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ‖Zi h ue‖ ≤ Rb_ball / 4) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ue ∈ Se → Zi h ue ∈ Sb) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ‖Gb h σ 0‖ ≤ M0_b) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x y : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → ‖y‖ ≤ Rb_ball →
        ‖Gb h σ x - Gb h σ y‖ ≤ LG_b * ‖x - y‖) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
        Gb h σ x ∈ Sb) ∧
      (∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
        ContinuousOn (fun σ => Gb h σ (Z (clamp01 σ))) (Icc 0 1)) ∧
      (Ls_max * M0_b ≤ Rb_ball / 4) ∧
      (Ls_max * LG_b ≤ 1 / 2) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        Tendsto un atTop (𝓝 u) → Tendsto (fun n => Zi (hn n) (un n)) atTop (𝓝 (Zi h u))) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ : Icc (0 : ℝ) 1,
          ‖Gb (hn n) σ (Z σ) - Gb h σ (Z σ)‖ ≤ ε) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  set Cpot0 : ℝ := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi)
  set M_df : ℝ := jetDiffConst (m + 2) hP.lo_pos hP.lo_lt_hi * 2
  have hCpot0_nn : 0 ≤ Cpot0 := by positivity
  have hMdf_pos : 0 < M_df := mul_pos (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi) two_pos
  obtain ⟨Lm_pp, hLm_pp, hpp⟩ := periodization_params lamlo 1 hlamlo one_pos
  obtain ⟨Lm_lc, hLm_lc, hlc⟩ := late_contraction_params 100
  obtain ⟨Lm_L11, hLm_L11, hL11⟩ := slow_L_pow_le_Q 11 1 zero_lt_one
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 172000 (9 / 10)
    (min (1 / (16 * (M_df + 1))) (1 / (8 * (|Cr| + 1)))) (by norm_num) (by positivity)
  obtain ⟨Lm_D2, hLm_D2, hD2⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨Lm_Q, hLm_Q, hQ_c⟩ := slow_const_le_Q
    (max (exp 1 * (2 / π) + 100)
      (max ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV) * (|Cr| + 1) + 100)
        ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
          (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 4 + 100)))
  set L₀ : ℝ := max 3 (max Lm_pp (max Lm_lc (max Lm_L11 (max Lm_D1 (max Lm_D2 Lm_Q)))))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  have hL_pp : Lm_pp ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_lc : Lm_lc ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_L11 : Lm_L11 ≤ Params.L L1 j := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D2 : Lm_D2 ≤ Params.L L1 j := ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_Q : Lm_Q ≤ Params.L L1 j := ((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Ls_max : ℝ := (|Cr| + 1) * lv.Q ^ (2 : ℝ)
  set M0_b : ℝ := Rb_ball / (4 * Ls_max)
  set LG_b : ℝ := 1 / (2 * Ls_max)
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by rw [← hRb_slow]; rfl
  have hd_val : d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by rw [← hd_slow]; rfl
  have hRb_pos : 0 < Rb := hRb_slow ▸ slowRb_pos L1 j
  have hN_pos : 0 < slowN L1 j := slowN_pos L1 j
  have hQ_big : max (exp 1 * (2 / π) + 100)
      (max ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV) * (|Cr| + 1) + 100)
        ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
          (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 4 + 100)) ≤ lv.Q :=
    hQ_c L1 j hL1 hj hL_Q
  have hQc1 : exp 1 * (2 / π) + 100 ≤ lv.Q := (le_max_left _ _).trans hQ_big
  have hQc2 : (1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV) * (|Cr| + 1) + 100 ≤ lv.Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQc3 : (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
      (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 4 + 100 ≤ lv.Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hQ_big
  have hpp_j := hpp L1 j hL1 hj hL_pp
  have hpp3 : lv.Q ^ (3000 : ℝ) * lv.Rb * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ lv.Q ^ (75000 : ℝ) := hpp_j.2.2
  have hlc_j := hlc L1 j hL1 hj hL_lc
  have hlc21 : lv.Q ^ (3000 : ℝ) * Lambda3 L1 j ≤ 1 := hlc_j.2.1
  have hD_big1 : lv.Q ^ (172000 : ℝ) ≤
      min (1 / (16 * (M_df + 1))) (1 / (8 * (|Cr| + 1))) * lv.D ^ (9 / 10 : ℝ) :=
    hD1 L1 j hL1 hj hL_D1
  have hD_big2 : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) :=
    hD2 L1 j hL1 hj hL_D2
  have hD15_le_D : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
    calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
      _ = lv.D := rpow_one _
  have hD910_le_D : lv.D ^ (9 / 10 : ℝ) ≤ lv.D := by
    calc lv.D ^ (9 / 10 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
      _ = lv.D := rpow_one _
  have hd_ge1 : 1 ≤ d := by
    rw [hd_val, one_le_div (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have hq : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    linarith only [hq, hD_big2, hD15_le_D]
  have hlogd_le_Q : 1 + log d ≤ lv.Q := by
    have h1 : d ≤ lv.D := by
      rw [hd_val]
      have h100 : (1 : ℝ) ≤ 100 * lv.Q ^ (10000 : ℝ) := by
        have := one_le_rpow hQ_ge1 (by norm_num : (0 : ℝ) ≤ 10000)
        linarith only [this]
      exact div_le_self hD_pos.le h100
    have h2 : log d ≤ 0.001 * √lv.l := by
      calc log d ≤ log lv.D := Real.log_le_log (by linarith) h1
        _ = 0.001 * √lv.l := Real.log_exp _
    have hl_le_L : lv.l ≤ lv.L := by
      rw [show lv.L = Params.L L1 j from rfl, Params.L_pred L1 j hL1 hj]
      calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
    have hsqrt_le : √lv.l ≤ lv.L := by
      have hl1 : 1 ≤ lv.l := Params.one_le_L L1 (j - 1) hL1
      have hsq : √lv.l ≤ lv.l :=
        (Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hl1]) hl1)).trans_eq
          (Real.sqrt_sq (by linarith only [hl1]))
      exact hsq.trans hl_le_L
    have hL_le_Q : lv.L ≤ lv.Q := by
      have hL11' : lv.L ^ (11 : ℝ) ≤ 1 * lv.Q := hL11 L1 j hL1 hj hL_L11
      have hL1_le : lv.L ≤ lv.L ^ (11 : ℝ) := by
        calc lv.L = lv.L ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ lv.L ^ (11 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 j hL1) (by norm_num)
      linarith only [hL1_le, hL11']
    have hQ100 : 100 ≤ lv.Q := by
      have : 0 ≤ exp 1 * (2 / π) := by positivity
      linarith only [hQc1, this]
    linarith only [h2, hsqrt_le, hL_le_Q, hQ100]
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := by
    change lv.Q ^ (40000 : ℝ) / lv.D ≤ 1
    rw [div_le_one hD_pos]
    have hq : lv.Q ^ (40000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    linarith only [hq, hD_big2, hD15_le_D, hD_pos]
  have hΛ₂_le_Λ₃ : Lambda2 L1 j ≤ Lambda3 L1 j := by
    unfold Lambda2 Lambda3
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)) hD_pos.le
  have hRb_ball_le1 : Rb_ball ≤ 1 := by
    dsimp only [Rb_ball]; rw [div_le_one (rpow_pos_of_pos hD_pos _)]
    have hq : lv.Q ^ (171000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have h2 : (1 / (8 * (|Cr| + 1))) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [abs_nonneg Cr])
    have h1 : lv.Q ^ (172000 : ℝ) ≤ (1 / 8) * lv.D ^ (9 / 10 : ℝ) :=
      hD_big1.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h2) (by positivity))
    linarith only [hq, h1, rpow_pos_of_pos hD_pos (9 / 10 : ℝ)]
  have hMdf_bound : ∀ lam : ℝ, 0 < lam → lam ≤ lv.Q ^ (3000 : ℝ) →
      diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) lam ≤ M_df := fun lam hlam_pos hlam_le => by
    unfold diffPerFactor
    rw [abs_of_pos hlam_pos]
    have h1 : Lambda3 L1 j * lam ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlam_le (Lambda3_pos L1 j).le).trans
        (by rw [mul_comm]; exact hlc21)
    have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
    have hmax : max 1 (lam * max 0 (Lambda3 L1 j)) ≤ 2 := by
      rw [max_eq_right (Lambda3_pos L1 j).le, mul_comm]
      exact max_le (by norm_num) (by linarith only [h1])
    exact mul_le_mul_of_nonneg_left hmax hC
  have hR_pot : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) * Rb_ball ≤ 1 / 2 := by
    have hM := hMdf_bound (lv.Q ^ (3000 : ℝ)) (rpow_pos_of_pos hQ_pos _) le_rfl
    have hq : lv.Q ^ (171000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have h1 : lv.Q ^ (172000 : ℝ) ≤ (1 / (16 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) :=
      hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hRb_le : Rb_ball ≤ 1 / (4 * (M_df + 1)) := by
      dsimp only [Rb_ball]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
      have heq : 1 / (4 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ) = 4 * (1 / (16 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ)) := by
        field_simp; ring
      linarith only [hq, h1, heq]
    calc diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) * Rb_ball
        ≤ M_df * (1 / (4 * (M_df + 1))) := mul_le_mul hM hRb_le (by positivity) hMdf_pos.le
      _ ≤ (M_df + 1) * (1 / (4 * (M_df + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have hpref_pp : ∀ lam : ℝ, 0 < lam → lam ≤ lv.Q ^ (3000 : ℝ) →
      (lam * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ (2 / π) * lv.Q ^ (75000 : ℝ) := by
    intro lam hlam_pos hlam_le
    have h1 : lam * Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤
        2 * (lv.Q ^ (3000 : ℝ) * lv.Rb * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) := by
      rw [hRb_eq]
      have h2 : 2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ) ≤ 2 * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) := by
        linarith [show (0 : ℝ) ≤ 1 / (slowN L1 j : ℝ) by positivity]
      have h3 : lam * lv.Rb ≤ lv.Q ^ (3000 : ℝ) * lv.Rb := mul_le_mul_of_nonneg_right hlam_le (hRb_eq ▸ hRb_pos).le
      have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
      calc lam * lv.Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
          ≤ (lv.Q ^ (3000 : ℝ) * lv.Rb) * (2 * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) :=
            mul_le_mul h3 h2 (by positivity) (mul_nonneg (by positivity) (hRb_eq ▸ hRb_pos).le)
        _ = 2 * (lv.Q ^ (3000 : ℝ) * lv.Rb * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) := by ring
    have h2 : lam * Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ 2 * lv.Q ^ (75000 : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left hpp3 zero_le_two)
    calc (lam * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
        = (lam * Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) / π := by ring
      _ ≤ (2 * lv.Q ^ (75000 : ℝ)) / π := div_le_div_of_nonneg_right h2 pi_pos.le
      _ = (2 / π) * lv.Q ^ (75000 : ℝ) := by ring
  have hΛ₀Rb_sq : (Lambda0 L1 j * Rb) ^ 2 = lv.Q ^ (82000 : ℝ) := by
    rw [hRb_val]
    change (lv.Q ^ (40000 : ℝ) / lv.D * (lv.D * lv.Q ^ (1000 : ℝ))) ^ 2 = lv.Q ^ (82000 : ℝ)
    have hDne : lv.D ≠ 0 := hD_pos.ne'
    have hmul : lv.Q ^ (40000 : ℝ) / lv.D * (lv.D * lv.Q ^ (1000 : ℝ)) = lv.Q ^ (41000 : ℝ) := by
      field_simp [hDne]; rw [← rpow_add hQ_pos]; norm_num
    rw [hmul, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le]; norm_num
  set Fbox : ℝ := 64 * lv.Q ^ (82000 : ℝ) * (CV / lv.D ^ (9 / 10 : ℝ))
  have hFbox_nn : 0 ≤ Fbox := by positivity
  -- 1. Symmetry set `Sb`
  have hSb_zero : (0 : LateSpace P m L1 j) ∈ LateSym P m L1 j :=
    ⟨isRealPer_zero, isOddPer_zero, hasFreqSupportPer_zero _⟩
  have hSb_closed : IsClosed (LateSym P m L1 j) := by
    have heq : LateSym P m L1 j =
        {x : LateSpace P m L1 j | IsRealPer x ∧ IsOddPer x} ∩
          {x : LateSpace P m L1 j | HasFreqSupportPer (slowN L1 j) (Lambda3 L1 j) x} := by
      ext x; simp [LateSym, and_assoc]
    rw [heq]; exact isClosed_realOddPer.inter (isClosed_hasFreqSupportPer _)
  have hSb_add : ∀ x y, x ∈ LateSym P m L1 j → y ∈ LateSym P m L1 j → x + y ∈ LateSym P m L1 j :=
    fun _ _ hx hy => ⟨isRealPer_add hx.1 hy.1, isOddPer_add hx.2.1 hy.2.1, hasFreqSupportPer_add hx.2.2 hy.2.2⟩
  have hSb_smul : ∀ (c : ℝ) (x : LateSpace P m L1 j), x ∈ LateSym P m L1 j → c • x ∈ LateSym P m L1 j :=
    fun c _ hx => ⟨isRealPer_rsmul c hx.1, isOddPer_rsmul c hx.2.1, hasFreqSupportPer_smul c hx.2.2⟩
  -- 2. `Ls_bd`
  have hLs_bd : ∀ h ∈ 𝒦, -(cf h).s0 ≤ Ls_max := fun h hh => by
    have hup := (h𝒦 h hh).2.rates.s0_upper
    have hl_le_L : lv.l ≤ lv.L := by
      rw [show lv.L = Params.L L1 j from rfl, Params.L_pred L1 j hL1 hj]
      calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
    have hL11' : lv.L ^ 11 ≤ lv.Q := by
      have := hL11 L1 j hL1 hj hL_L11; rwa [rpow_ofNat, one_mul] at this
    have hl11 : lv.l ^ 11 ≤ lv.Q :=
      (pow_le_pow_left₀ (Params.L_pos L1 (j - 1) hL1).le hl_le_L 11).trans hL11'
    calc -(cf h).s0 ≤ Cr * lv.Q * lv.l ^ 11 := hup
      _ ≤ |Cr| * lv.Q * lv.l ^ 11 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cr) hQ_pos.le)
            (pow_nonneg (Params.L_pos L1 (j - 1) hL1).le 11)
      _ ≤ |Cr| * lv.Q * lv.Q := mul_le_mul_of_nonneg_left hl11 (by positivity)
      _ = |Cr| * lv.Q ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]; ring
      _ ≤ (|Cr| + 1) * lv.Q ^ (2 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- 3. `Zi_bd`, `Zi_sym`, `Zi_tendsto`
  have hZi_bd : ∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ‖ZiFun ϱ m L1 j h ue‖ ≤ Rb_ball / 4 := fun h _ ue hue => by
    unfold ZiFun
    have h1 := perLineToPer_norm_le ϱ (slowRb_pos L1 j) (rpow_pos_of_pos hQ_pos (3000 : ℝ)) hN_pos
      (rhoLate_pos L1 j).le (Lambda2_pos L1 j).le
      (wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩))
    have hu1 : ‖wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩)‖ ≤ Re :=
      (wienerLineTrunc_norm_le _ _).trans ((ContinuousMap.norm_coe_le_norm ue _).trans hue)
    have hexp : exp (rhoLate L1 j * Lambda2 L1 j) ≤ exp 1 := exp_le_exp.2 hlc_j.1
    have hpr := hpref_pp (lv.Q ^ (3000 : ℝ)) (rpow_pos_of_pos hQ_pos _) le_rfl
    refine h1.trans ?_
    rw [hRb_slow]
    have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
    calc exp (rhoLate L1 j * Lambda2 L1 j) * (lv.Q ^ (3000 : ℝ) * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
          ‖wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩)‖
        = exp (rhoLate L1 j * Lambda2 L1 j) * ((lv.Q ^ (3000 : ℝ) * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) *
          ‖wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩)‖ := by ring
      _ ≤ exp 1 * ((2 / π) * lv.Q ^ (75000 : ℝ)) * Re := mul_le_mul (mul_le_mul hexp hpr (by positivity) (exp_pos _).le) hu1 (norm_nonneg _) (by positivity)
      _ = (exp 1 * (2 / π)) * (lv.Q ^ (75000 : ℝ) * lv.Q ^ (85000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by dsimp only [Re]; ring
      _ ≤ lv.Q * (lv.Q ^ (75000 : ℝ) * lv.Q ^ (85000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hQc1]) (by positivity)) (by positivity)
      _ = lv.Q ^ (160001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
          rw [show lv.Q * (lv.Q ^ (75000 : ℝ) * lv.Q ^ (85000 : ℝ)) =
            lv.Q ^ (1 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (85000 : ℝ) by rw [rpow_one]; ring,
            ← rpow_add hQ_pos, ← rpow_add hQ_pos]; norm_num
      _ ≤ lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ) :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)) (by positivity)
      _ = Rb_ball / 4 := by dsimp only [Rb_ball]; ring
  have hZi_sym : ∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ue ∈ EarlySym P m L1 j →
      ZiFun ϱ m L1 j h ue ∈ LateSym P m L1 j := fun _ _ ue _ hus => by
    unfold ZiFun
    have hu1_r : IsRealLine (wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩)) :=
      wienerLineTrunc_isReal _ (hus ⟨1, zero_le_one, le_rfl⟩).1
    have hu1_o : IsOddLine (wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (ue ⟨1, zero_le_one, le_rfl⟩)) :=
      wienerLineTrunc_isOdd _ (hus ⟨1, zero_le_one, le_rfl⟩).2.1
    exact ⟨perLineToPer_isReal hN_pos ϱ hu1_r, perLineToPer_isOdd hN_pos ϱ hu1_o,
      hasFreqSupportPer_mono hΛ₂_le_Λ₃ (perLineToPer_hasFreqSupport ϱ _ _ hN_pos _ _ _)⟩
  have hZi_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      Tendsto un atTop (𝓝 u) → Tendsto (fun n => ZiFun ϱ m L1 j (hn n) (un n)) atTop (𝓝 (ZiFun ϱ m L1 j h u)) := by
    intro hn h un u _ _ _ hu_t
    set C : ℝ := exp (rhoLate L1 j * Lambda2 L1 j) * (lv.Q ^ (3000 : ℝ) * slowRb L1 j / π) *
      (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
    have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
    have hRb_nn : 0 ≤ slowRb L1 j := (slowRb_pos L1 j).le
    have hC : 0 ≤ C := by positivity
    refine tendsto_of_norm_le hu_t C hC fun n => ?_
    unfold ZiFun
    rw [← perLineToPer_sub, ← wienerLineTrunc_sub]
    have hstep := perLineToPer_norm_le ϱ (slowRb_pos L1 j) (rpow_pos_of_pos hQ_pos (3000 : ℝ)) hN_pos
      (rhoLate_pos L1 j).le (Lambda2_pos L1 j).le
      (wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j) (un n ⟨1, zero_le_one, le_rfl⟩ - u ⟨1, zero_le_one, le_rfl⟩))
    have htr : ‖wienerLineTrunc (lv.L ^ 2 * Lambda1 L1 j)
        (un n ⟨1, zero_le_one, le_rfl⟩ - u ⟨1, zero_le_one, le_rfl⟩)‖ ≤ ‖un n - u‖ :=
      (wienerLineTrunc_norm_le _ _).trans (ContinuousMap.norm_coe_le_norm (un n - u) ⟨1, zero_le_one, le_rfl⟩)
    exact hstep.trans (mul_le_mul_of_nonneg_left htr hC)
  -- 4. `Gb_zero`, `Gb_lip`, `Gb_sym`
  have hGb_zero : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ‖GbFun ϱ hP m L1 j t0 cf h σ 0‖ ≤ M0_b := fun h hh σ hσ => by
    have hadm := (h𝒦 h hh).1
    have hJ := (h𝒦 h hh).2
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    have hs0_neg : (cf h).s0 < 0 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      have hpos := mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)
      linarith only [hJ.rates.s0_lower, hpos]
    set s := lateS (cf h).s0 σ
    set t := tOfS lv h (t0 h) (cf h) s
    have hs_mem : s ∈ Icc (cf h).s0 0 := lateS_mem_Icc hs0_neg.le hσ
    have ht_mem := (tOfS_spec hT_nn hadm.old hJ hs_mem).1
    have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
    have hlam_bd := hjb.1 s hs_mem
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    have hnu_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) (hjb.2.1 t ht_mem)
    have hνinv_le : |(lv.nu h.F t)⁻¹| ≤ lv.Q ^ (1500 : ℝ) / √lamlo := by
      rw [abs_of_pos (inv_pos.2 hnu_pos)]
      have h1 : (lv.nu h.F t)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ := inv_anti₀ (by positivity) (hjb.2.1 t ht_mem)
      rwa [inv_div] at h1
    have hV_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht_T
    have hbox2 : (∫ w in freqBox2D (Lambda0 L1 j),
        ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤ Fbox := by
      rw [hRb_slow]
      refine (cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV_props.2.2.2.2 p hp).trans_eq (div_eq_inv_mul _ _).symm).trans_eq ?_
      rw [hΛ₀Rb_sq]
    unfold GbFun
    refine (wienerPerTrunc_norm_le (Lambda3 L1 j) _).trans ?_
    rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn)]
    refine (lateRHS_norm_zero (i := m + 2) (by omega) hP (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
      (hd_slow ▸ hd_ge1) (Lambda2_pos L1 j).le hlam_pos _ _ _ _ _).trans ?_
    have hexp : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) ≤ exp (1 + 2 * π) := by
      have h2pi := mul_le_mul_of_nonneg_left hΛ₀_le1 (by positivity : (0 : ℝ) ≤ 2 * π)
      exact exp_le_exp.2 (by linarith only [hlc_j.1, h2pi])
    have hpr := hpref_pp ((cf h).lam s) hlam_pos hlam_bd.2
    rw [hRb_slow]
    have h1 : |(lv.nu h.F t)⁻¹| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
        ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
        ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤
        ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV)) *
          (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by
      have hbox2' : (∫ w in freqBox2D (Lambda0 L1 j),
          ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤ Fbox := hRb_slow ▸ hbox2
      have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
      have hbox_nn : 0 ≤ ∫ w in freqBox2D (Lambda0 L1 j),
          ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖ :=
        MeasureTheory.integral_nonneg fun _ => norm_nonneg _
      have hp1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
            (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) ≤
            exp (1 + 2 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) :=
        mul_le_mul hexp hpr (by positivity) (exp_pos _).le
      have hp2 := mul_le_mul hp1 hbox2' hbox_nn (by positivity)
      calc |(lv.nu h.F t)⁻¹| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
            ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
            ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖)
          = |(lv.nu h.F t)⁻¹| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
            (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) *
            ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) := by ring
        _ ≤ (lv.Q ^ (1500 : ℝ) / √lamlo) * (exp (1 + 2 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) * Fbox) :=
            mul_le_mul hνinv_le hp2 (by positivity) (by positivity)
        _ = ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV)) *
              (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by
            dsimp only [Fbox]; ring
    refine h1.trans ?_
    have hM0_eq : M0_b = lv.Q ^ (171000 : ℝ) / ((|Cr| + 1) * lv.Q ^ (2 : ℝ) * lv.D ^ (9 / 10 : ℝ)) := by
      dsimp only [M0_b, Rb_ball, Ls_max]; field_simp
    rw [hM0_eq, div_le_div_iff₀ (rpow_pos_of_pos hD_pos _) (by positivity)]
    have hconst : (1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV) * (|Cr| + 1) ≤ lv.Q := by linarith only [hQc2]
    calc ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV)) *
          (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) *
          ((|Cr| + 1) * lv.Q ^ (2 : ℝ) * lv.D ^ (9 / 10 : ℝ))
        = ((1 / √lamlo) * exp (1 + 2 * π) * (2 / π) * (64 * CV) * (|Cr| + 1)) *
          (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ) * lv.Q ^ (2 : ℝ)) * lv.D ^ (9 / 10 : ℝ) := by ring
      _ ≤ lv.Q * (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ) * lv.Q ^ (2 : ℝ)) * lv.D ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
      _ = lv.Q ^ (158503 : ℝ) * lv.D ^ (9 / 10 : ℝ) := by
          rw [show lv.Q * (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ) * lv.Q ^ (2 : ℝ)) =
            lv.Q ^ (1 : ℝ) * lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ) * lv.Q ^ (2 : ℝ) by rw [rpow_one]; ring,
            ← rpow_add hQ_pos, ← rpow_add hQ_pos, ← rpow_add hQ_pos, ← rpow_add hQ_pos]; norm_num
      _ ≤ lv.Q ^ (171000 : ℝ) * lv.D ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)) (by positivity)
  have hGb_lip : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x y : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → ‖y‖ ≤ Rb_ball →
      ‖GbFun ϱ hP m L1 j t0 cf h σ x - GbFun ϱ hP m L1 j t0 cf h σ y‖ ≤ LG_b * ‖x - y‖ := by
    intro h hh σ hσ x y hx hy
    have hadm := (h𝒦 h hh).1
    have hJ := (h𝒦 h hh).2
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    have hs0_neg : (cf h).s0 < 0 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      have hpos := mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)
      linarith only [hJ.rates.s0_lower, hpos]
    set s := lateS (cf h).s0 σ
    set t := tOfS lv h (t0 h) (cf h) s
    have hs_mem : s ∈ Icc (cf h).s0 0 := lateS_mem_Icc hs0_neg.le hσ
    have ht_mem := (tOfS_spec hT_nn hadm.old hJ hs_mem).1
    have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
    have hlam_bd := hjb.1 s hs_mem
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    have hnu_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) (hjb.2.1 t ht_mem)
    have hνinv_le : |(lv.nu h.F t)⁻¹| ≤ lv.Q ^ (1500 : ℝ) / √lamlo := by
      rw [abs_of_pos (inv_pos.2 hnu_pos)]
      have h1 : (lv.nu h.F t)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ := inv_anti₀ (by positivity) (hjb.2.1 t ht_mem)
      rwa [inv_div] at h1
    have hB_le : |(cf h).Bhat s| ≤ (|Cr| + 1) * lv.Q ^ (1500 : ℝ) := by
      have h1 := hjb.2.2 s hs_mem
      have h2 : |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q ≤ |Cr| * lv.Q ^ (1500 : ℝ) :=
        div_le_self (by positivity) hQ_ge1
      have h3 : (1 : ℝ) ≤ lv.Q ^ (1500 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
      linarith
    have hV_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht_T
    have hbox1 : (∫ w in freqBox2D (Lambda0 L1 j),
        ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (fun p => (h.V0 t p).1) u : ℂ)) w‖) ≤ Fbox := by
      rw [hRb_slow]
      refine (cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV_props.2.2.2.1 p hp).trans_eq (div_eq_inv_mul _ _).symm).trans_eq ?_
      rw [hΛ₀Rb_sq]
    have hbox2 : (∫ w in freqBox2D (Lambda0 L1 j),
        ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤ Fbox := by
      rw [hRb_slow]
      refine (cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV_props.2.2.2.2 p hp).trans_eq (div_eq_inv_mul _ _).symm).trans_eq ?_
      rw [hΛ₀Rb_sq]
    have hM_le : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ≤ M_df :=
      hMdf_bound _ hlam_pos hlam_bd.2
    have hR_pot_s : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) * Rb_ball ≤ 1 / 2 := by
      have h1 : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ≤
          diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) := by
        unfold diffPerFactor
        rw [abs_of_pos hlam_pos, abs_of_pos (rpow_pos_of_pos hQ_pos _)]
        have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
        have hΛ := (Lambda3_pos L1 j).le
        gcongr; exact hlam_bd.2
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hR_pot
    unfold GbFun
    rw [← wienerPerTrunc_sub]
    refine (wienerPerTrunc_norm_le (Lambda3 L1 j) _).trans ?_
    rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn) x,
      lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn) y]
    refine (lateRHS_lip (i := m + 2) (by omega) hP (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
      hCp_nn hCp (hd_slow ▸ hd_ge1) (Lambda3_pos L1 j).le (Lambda2_pos L1 j).le hlam_pos hFbox_nn
      _ _ hbox1 hbox2 hR_pot_s hx hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    -- Bound the 4 Lipschitz terms by `lv.Q ^ 160000 / lv.D ^ (9 / 10) ≤ LG_b`!
    have hlamΛ₃ : (cf h).lam s * Lambda3 L1 j ≤ 1 :=
      (mul_le_mul_of_nonneg_right hlam_bd.2 (Lambda3_pos L1 j).le).trans hlc21
    have hΛ₃_le : Lambda3 L1 j ≤ lv.Q ^ (90000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      change lv.Q ^ (90000 : ℝ) / lv.D ≤ lv.Q ^ (90000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      exact div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hD_pos _) hD910_le_D
    have hT1 : |(cf h).lam s * (cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) * Lambda3 L1 j ≤
        ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (94500 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      rw [abs_mul, abs_of_pos hlam_pos]
      have h1 : (cf h).lam s * |(cf h).Bhat s| ≤ (|Cr| + 1) * lv.Q ^ (4500 : ℝ) := by
        calc (cf h).lam s * |(cf h).Bhat s| ≤ lv.Q ^ (3000 : ℝ) * ((|Cr| + 1) * lv.Q ^ (1500 : ℝ)) :=
              mul_le_mul hlam_bd.2 hB_le (abs_nonneg _) (by positivity)
          _ = (|Cr| + 1) * (lv.Q ^ (3000 : ℝ) * lv.Q ^ (1500 : ℝ)) := by ring
          _ = (|Cr| + 1) * lv.Q ^ (4500 : ℝ) := by rw [← rpow_add hQ_pos]; norm_num
      have h12 : (cf h).lam s * |(cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) ≤
          ((|Cr| + 1) * lv.Q ^ (4500 : ℝ)) * (P.hi + 3) :=
        mul_le_mul h1 (by linarith only [hRb_ball_le1]) (by positivity) (by positivity)
      calc (cf h).lam s * |(cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) * Lambda3 L1 j
          ≤ ((|Cr| + 1) * lv.Q ^ (4500 : ℝ)) * (P.hi + 3) * (lv.Q ^ (90000 : ℝ) / lv.D ^ (9 / 10 : ℝ)) :=
            mul_le_mul h12 hΛ₃_le (Lambda3_pos L1 j).le (by positivity)
        _ = ((|Cr| + 1) * (P.hi + 3)) * (lv.Q ^ (4500 : ℝ) * lv.Q ^ (90000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by ring
        _ = ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (94500 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
            rw [← rpow_add hQ_pos]; norm_num
    have hT2 : (cf h).lam s * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log (slowD L1 j))) *
        (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
          192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
        Lambda3 L1 j ≤
        (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (93001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      rw [hd_slow]
      have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
      have h1 : 16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
          192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball ≤
          16 * M_df + 192 * M_df ^ 2 := by
        have hM_nn := (diffPerFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)).le
        have hsq : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ^ 2 ≤ M_df ^ 2 :=
          pow_le_pow_left₀ hM_nn hM_le 2
        have hterm2 : 192 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ^ 2 * Rb_ball ≤
            192 * M_df ^ 2 := by
          have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 192)) hRb_ball_le1
            (by positivity) (by positivity)
          linarith only [h]
        linarith only [hM_le, hterm2]
      have hB1 : (cf h).lam s * (Cpot0 * (1 + log d)) ≤ lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) :=
        mul_le_mul hlam_bd.2 (mul_le_mul_of_nonneg_left hlogd_le_Q hCpot0_nn) (by positivity) (by positivity)
      have hB2 : (cf h).lam s * (Cpot0 * (1 + log d)) *
          (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
            192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) ≤
          lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) * (16 * M_df + 192 * M_df ^ 2) :=
        mul_le_mul hB1 h1 (by have := (diffPerFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)).le; positivity) (by positivity)
      calc (cf h).lam s * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
            (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
              192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
            Lambda3 L1 j
          = (cf h).lam s * (Cpot0 * (1 + log d)) *
            (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
              192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
            Lambda3 L1 j := by dsimp only [Cpot0]
        _ ≤ lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) * (16 * M_df + 192 * M_df ^ 2) *
            (lv.Q ^ (90000 : ℝ) / lv.D ^ (9 / 10 : ℝ)) :=
            mul_le_mul hB2 hΛ₃_le (Lambda3_pos L1 j).le (by positivity)
        _ = (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) *
            (lv.Q ^ (3000 : ℝ) * lv.Q ^ (1 : ℝ) * lv.Q ^ (90000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by rw [rpow_one]; ring
        _ = (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (93001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
            rw [← rpow_add hQ_pos, ← rpow_add hQ_pos]; norm_num
    have hPf_le : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
        ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox ≤
        (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      rw [hRb_slow]
      have hexp : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) ≤ exp (1 + 4 * π) := by
        have h1 : Lambda0 L1 j * (1 + Rb_ball) ≤ 1 * 2 :=
          mul_le_mul hΛ₀_le1 (by linarith only [hRb_ball_le1]) (by positivity) zero_le_one
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
        exact exp_le_exp.2 (by linarith only [hlc_j.1, h2])
      have hpr := hpref_pp ((cf h).lam s) hlam_pos hlam_bd.2
      have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
      calc exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox
          = exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) * Fbox := by ring
        _ ≤ exp (1 + 4 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) * Fbox :=
            mul_le_mul_of_nonneg_right (mul_le_mul hexp hpr (by positivity) (exp_pos _).le) hFbox_nn
        _ = (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * (lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by
            dsimp only [Fbox]; ring
        _ = (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
            rw [← rpow_add hQ_pos]; norm_num
    have hT34 : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
          (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox)) +
        ((cf h).lam s * |(lv.nu h.F t)⁻¹|) *
          (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox *
            Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
        ((1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) *
          lv.Q ^ (158500 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      have hfactor : 2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball) ≤
          1 + 4 * π := by
        have h1 : 2 * π * Lambda0 L1 j ≤ 2 * π := by
          have := mul_le_mul_of_nonneg_left hΛ₀_le1 (by positivity : (0 : ℝ) ≤ 2 * π)
          linarith only [this]
        have h2 : 1 + 2 * π * Lambda0 L1 j * Rb_ball ≤ 1 + 2 * π := by
          have h := mul_le_mul h1 hRb_ball_le1 (by positivity) (by positivity)
          linarith only [h]
        have h3 : (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball) ≤ 1 * (1 + 2 * π) :=
          mul_le_mul hlamΛ₃ h2 (by have := (Lambda0_pos L1 j).le; positivity) zero_le_one
        linarith only [h1, h3]
      have hL0_nn : 0 ≤ Lambda0 L1 j := (Lambda0_pos L1 j).le
      have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
      have hL3_nn : 0 ≤ Lambda3 L1 j := (Lambda3_pos L1 j).le
      have hCD1 : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
          (lv.Q ^ (1500 : ℝ) / √lamlo) * (1 + 4 * π) :=
        mul_le_mul hνinv_le hfactor (by positivity) (by positivity)
      calc _ = |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) *
            (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
              ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) := by ring
        _ ≤ (lv.Q ^ (1500 : ℝ) / √lamlo) * (1 + 4 * π) *
            ((exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ) / lv.D ^ (9 / 10 : ℝ)) :=
            mul_le_mul hCD1 hPf_le (by have := (slowRb_pos L1 j).le; positivity) (by positivity)
        _ = ((1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) *
            (lv.Q ^ (1500 : ℝ) * lv.Q ^ (157000 : ℝ)) / lv.D ^ (9 / 10 : ℝ) := by ring
        _ = ((1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) *
            lv.Q ^ (158500 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by rw [← rpow_add hQ_pos]; norm_num
    have hq94 : lv.Q ^ (94500 : ℝ) ≤ lv.Q ^ (158500 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hq93 : lv.Q ^ (93001 : ℝ) ≤ lv.Q ^ (158500 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hsum_le : ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (94500 : ℝ) / lv.D ^ (9 / 10 : ℝ) +
        (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (93001 : ℝ) / lv.D ^ (9 / 10 : ℝ) +
        ((1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (158500 : ℝ) / lv.D ^ (9 / 10 : ℝ) ≤
        lv.Q ^ (158501 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
      have h1a := mul_le_mul_of_nonneg_left hq94 (show 0 ≤ (|Cr| + 1) * (P.hi + 3) by positivity)
      have h1b := mul_le_mul_of_nonneg_left hq93 (show 0 ≤ Cpot0 * (16 * M_df + 192 * M_df ^ 2) by positivity)
      have h1 : ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (94500 : ℝ) +
          (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (93001 : ℝ) +
          ((1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (158500 : ℝ) ≤
          ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
            (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (158500 : ℝ) := by
        linarith only [h1a, h1b]
      have h2 : ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
          (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) ≤ lv.Q := by
        have hpos : 0 ≤ (1 / √lamlo) * (1 + 4 * π) * exp (1 + 4 * π) * (2 / π) * (64 * CV) := by positivity
        linarith only [hQc3, hpos]
      have h3 : lv.Q * lv.Q ^ (158500 : ℝ) = lv.Q ^ (158501 : ℝ) := by
        rw [show lv.Q * lv.Q ^ (158500 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (158500 : ℝ) by rw [rpow_one],
          ← rpow_add hQ_pos]; norm_num
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq h3)) (by positivity)
    have hLG : lv.Q ^ (158501 : ℝ) / lv.D ^ (9 / 10 : ℝ) ≤ LG_b := by
      dsimp only [LG_b, Ls_max]
      rw [div_le_div_iff₀ (rpow_pos_of_pos hD_pos _) (by positivity)]
      have h1 : lv.Q ^ (172000 : ℝ) ≤ (1 / (8 * (|Cr| + 1))) * lv.D ^ (9 / 10 : ℝ) :=
        hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have h2 : lv.Q ^ (158501 : ℝ) * (2 * ((|Cr| + 1) * lv.Q ^ (2 : ℝ))) =
          2 * (|Cr| + 1) * lv.Q ^ (158503 : ℝ) := by
        rw [show lv.Q ^ (158501 : ℝ) * (2 * ((|Cr| + 1) * lv.Q ^ (2 : ℝ))) =
          2 * (|Cr| + 1) * (lv.Q ^ (158501 : ℝ) * lv.Q ^ (2 : ℝ)) by ring, ← rpow_add hQ_pos]; norm_num
      have h3 : lv.Q ^ (158503 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have h4 : 2 * (|Cr| + 1) * (1 / (8 * (|Cr| + 1)) * lv.D ^ (9 / 10 : ℝ)) = (1 / 4) * lv.D ^ (9 / 10 : ℝ) := by
        have : |Cr| + 1 ≠ 0 := by positivity
        field_simp [this]; ring
      rw [h2, one_mul]
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h1) (show 0 ≤ 2 * (|Cr| + 1) by positivity)
      linarith only [h4, h5, rpow_pos_of_pos hD_pos (9 / 10 : ℝ)]
    linarith only [hT1, hT2, hT34, hsum_le, hLG]
  have hGb_sym : ∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball →
      x ∈ LateSym P m L1 j → GbFun ϱ hP m L1 j t0 cf h σ x ∈ LateSym P m L1 j := by
    intro h hh σ hσ x hx hxsym
    have hadm := (h𝒦 h hh).1
    have hJ := (h𝒦 h hh).2
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    have hs0_neg : (cf h).s0 < 0 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      have hpos := mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)
      linarith only [hJ.rates.s0_lower, hpos]
    set s := lateS (cf h).s0 σ
    set t := tOfS lv h (t0 h) (cf h) s
    have hs_mem : s ∈ Icc (cf h).s0 0 := lateS_mem_Icc hs0_neg.le hσ
    have ht_mem := (tOfS_spec hT_nn hadm.old hJ hs_mem).1
    have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
    have hlam_bd := hjb.1 s hs_mem
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    have hV_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht_T
    have hZ_pot : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) *
        ‖wienerPerTrunc (Lambda3 L1 j) x‖ ≤ 1 / 2 := by
      have h1 : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ≤
          diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) (lv.Q ^ (3000 : ℝ)) := by
        unfold diffPerFactor
        rw [abs_of_pos hlam_pos, abs_of_pos (rpow_pos_of_pos hQ_pos _)]
        have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
        have hΛ := (Lambda3_pos L1 j).le
        gcongr; exact hlam_bd.2
      exact (mul_le_mul h1 ((wienerPerTrunc_norm_le _ _).trans hx) (norm_nonneg _)
        (diffPerFactor_pos _ _ _ _ _).le).trans hR_pot
    unfold GbFun; dsimp only
    rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn)]
    exact ⟨wienerPerTrunc_isReal _ (lateRHS_isReal (i := m + 2) (by omega) hP (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j)
        (Lambda0_pos L1 j).le hN_pos (hd_slow ▸ hd_ge1) (Lambda2_pos L1 j).le hlam_pos _ _ _ _ _ hxsym.1 hZ_pot),
      wienerPerTrunc_isOdd _ (lateRHS_isOdd (i := m + 2) (by omega) hP (rhoLate_pos L1 j).le ϱ (slowRb_pos L1 j)
        (Lambda0_pos L1 j).le hN_pos (hd_slow ▸ hd_ge1) (Lambda2_pos L1 j).le hlam_pos _ _ _ _ _
        (hRb_slow ▸ hV_props.2.1.1) (hRb_slow ▸ hV_props.2.1.2) hxsym.2.1 hZ_pot),
      wienerPerTrunc_hasFreqSupport _ _⟩
  -- 5. `Gb_cont` & `Gb_tendsto`
  have hGb_cont : ∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
      ContinuousOn (fun σ => GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ))) (Icc 0 1) := fun h hh Z hZ =>
    lateInst_Gb_cont ϱ hP hL1 hCV hcr hlamlo hlam_lo (h𝒦 h hh).1 (h𝒦 h hh).2 hRb_eq hd_eq hd_ge1
      (by positivity) (by positivity) hR_pot (hGb_lip h hh) Z hZ
  have hGb_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ : Icc (0 : ℝ) 1,
        ‖GbFun ϱ hP m L1 j t0 cf (hn n) σ (Z σ) - GbFun ϱ hP m L1 j t0 cf h σ (Z σ)‖ ≤ ε :=
    fun hn h hhn hh hconv Z hZ =>
      lateInst_Gb_tendsto ϱ hP hL1 hτ hCV hcr hlamlo hlam_lo h𝒦 hRb_eq hd_eq hd_ge1
        (by positivity) hR_pot hn h hhn hh hconv Z hZ
  -- 6. Exact smallness equalities `hsmall_b0`, `hsmall_bL`
  have hLs_pos : 0 < Ls_max := by dsimp only [Ls_max]; positivity
  have hsmall_b0 : Ls_max * M0_b ≤ Rb_ball / 4 := by
    dsimp only [M0_b]; rw [show Ls_max * (Rb_ball / (4 * Ls_max)) = Rb_ball / 4 by field_simp [hLs_pos.ne']]
  have hsmall_bL : Ls_max * LG_b ≤ 1 / 2 := by
    dsimp only [LG_b]; rw [show Ls_max * (1 / (2 * Ls_max)) = 1 / 2 by field_simp [hLs_pos.ne']]
  exact ⟨hSb_zero, hSb_closed, hSb_add, hSb_smul, by positivity, by positivity, by positivity,
    hLs_pos, hLs_bd, hZi_bd, hZi_sym, hGb_zero, hGb_lip, hGb_sym, hGb_cont, hsmall_b0, hsmall_bL,
    hZi_tendsto, hGb_tendsto⟩

/-! ### Section 5: Part 2 of `(B5.3)` — Physical evaluation, `C¹`, residual & periodization matching -/

set_option maxHeartbeats 800000 in
/-- Part 2 of `(B5.3)`: `evalB_linear`, `evalB_smul`, `evalB_pt_cont`, `evalB_cm`, `evalB_bd`,
`evalB_curve_c1`, `late_res_bd`, and `match_bd`! -/
theorem lateInst_eval (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (_hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 172000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Se := EarlySym P m L1 j
      let Sb := LateSym P m L1 j
      let Te := TeFun ϱ hP m L1 j t0
      let Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
      let evalE := evalEFun (P := P) (m := m) L1 j t0
      let Zi := ZiFun ϱ (P := P) m L1 j
      let Gb := GbFun ϱ hP m L1 j t0 cf
      (∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
        ContinuousOn (fun σ => Gb h σ (Z (clamp01 σ))) (Icc 0 1)) →
      (∀ (x y : LateSpace P m L1 j) (p : ℝ × ℝ), evalPerGraph (x + y) p = evalPerGraph x p + evalPerGraph y p) ∧
      (∀ (c : ℝ) (x : LateSpace P m L1 j) (p : ℝ × ℝ), evalPerGraph (c • x) p = c * evalPerGraph x p) ∧
      (∀ p : ℝ × ℝ, ∃ Cp ≥ 0, ∀ x : LateSpace P m L1 j, |evalPerGraph x p| ≤ Cp * ‖x‖) ∧
      (∃ CB > 0, ∀ x : LateSpace P m L1 j, CmLe P m (evalPerGraph x) (CB * ‖x‖)) ∧
      (∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
        PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (evalPerGraph x) ∧
        OddGraph (evalPerGraph x) ∧
        CmLe P m (evalPerGraph x) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ h ∈ 𝒦, ∀ (Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j)), ‖Z‖ ≤ Rb_ball →
        (∀ τ' : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          HasDerivWithinAt (fun t => evalPerGraph (Z (clamp01 t)) p)
            ((-(cf h).s0) * evalPerGraph (Gb h τ' (Z τ')) p) (Icc 0 1) τ') →
        ContDiffOn ℝ 1
          (fun a : ℝ × (ℝ × ℝ) => evalPerGraph (Z (clamp01 ((a.1 - (cf h).s0) / (-(cf h).s0)))) a.2)
          (Icc (cf h).s0 0 ×ˢ (univ ×ˢ P.E))) ∧
      (∀ h ∈ 𝒦, ∀ (s : ℝ), s ∈ Icc (cf h).s0 0 →
        ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
          CmLe P m (fun p => evalPerGraph (Gb h ((s - (cf h).s0) / (-(cf h).s0)) x) p -
            graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s) (Φ h s) (evalPerGraph x) p)
            (exp (-lv.calM'))) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, Te h ue = ue → ‖ue‖ ≤ Re → ue ∈ Se →
        ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E},
          ‖iteratedFDerivWithin ℝ i
              (fun z : ℝ × ℝ => evalPerGraph (Zi h ue) ((cf h).lam (cf h).s0 * z.1, z.2) -
                evalE h ue (t0 h) z)
              {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤
            exp (-lv.calM')) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨ε₁, hε₁_pos, hKd_all⟩ := Kd_graphVel_combo_eq_integral ϱ hP
  obtain ⟨Cϱ₀, hϱ_gev₀⟩ := ϱ.gevrey
  set Cϱ : ℝ := max 1 Cϱ₀
  have hCϱ_pos : 0 < Cϱ := by positivity
  have hϱ_gev : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n ϱ.toFun x| ≤ Cϱ ^ (n + 1) * (n.factorial : ℝ) ^ 2 :=
    fun n x => (hϱ_gev₀ n x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by
        have h0 := hϱ_gev₀ 0 0
        simp only [iteratedDeriv_zero, ϱ.one 0 (by norm_num), abs_one, Nat.factorial_zero, Nat.cast_one,
          one_pow, mul_one, zero_add, pow_one] at h0
        linarith) (le_max_right _ _) _) (sq_nonneg _))
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  set Cpot0 : ℝ := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi)
  set M_df : ℝ := jetDiffConst (m + 2) hP.lo_pos hP.lo_lt_hi * 2
  have hMdf_pos : 0 < M_df := mul_pos (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi) two_pos
  set B_eval : ℝ := (2 : ℝ) ^ (max m 1) * ((max m 1).factorial : ℝ) ^ 2
  have hBeval_pos : 0 < B_eval := by positivity
  set eps_min : ℝ := min (min (P.lo / 2) (1 / 2)) ε₁
  have heps_min_pos : 0 < eps_min := lt_min (lt_min (by linarith [hP.lo_pos]) (by norm_num)) hε₁_pos
  obtain ⟨Lm_sc, hLm_sc, hsc⟩ := slow_basic_scales
  obtain ⟨Lm_pp, hLm_pp, hpp⟩ := periodization_params lamlo 1 hlamlo one_pos
  obtain ⟨Lm_lc, hLm_lc, hlc⟩ := late_contraction_params 100
  obtain ⟨Lm_L2, hLm_L2, hL2⟩ := slow_L_pow_le_Q 2 1 zero_lt_one
  obtain ⟨Lm_L11, hLm_L11, hL11⟩ := slow_L_pow_le_Q 11 1 zero_lt_one
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 172000 (9 / 10)
    (min (eps_min / (8 * (B_eval + 1))) (1 / (16 * (M_df + 1)))) (by norm_num) (by positivity)
  obtain ⟨Lm_D2, hLm_D2, hD2⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5)
    (1 / (400 * (2 * P.hi + P.lo + 1))) (by norm_num) (by have := hP.lo_pos; positivity)
  obtain ⟨Lm_Q, hLm_Q, hQ_c⟩ := slow_const_le_Q
    (max (4 * B_eval + 100)
      (max (20 * exp 1 * √(2 * Cϱ) + 100)
        (max ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
            ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
              (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) * 4 + 100)
          (max ((2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) *
              (8 * Cϱ ^ 2 * exp 4 / π) * (Nat.factorial (2 * m) : ℝ) + 100)
            (max (3000 * (m : ℝ) + 172010) (4 * π + 100))))))
  set L₀ : ℝ := max 3 (max Lm_sc (max Lm_pp (max Lm_lc (max Lm_L2 (max Lm_L11 (max Lm_D1 (max Lm_D2 Lm_Q)))))))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 hGb_cont => ?_⟩
  have hL_sc : Lm_sc ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_pp : Lm_pp ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_lc : Lm_lc ≤ Params.L L1 j := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_L2 : Lm_L2 ≤ Params.L L1 j := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_L11 : Lm_L11 ≤ Params.L L1 j := ((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := (((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D2 : Lm_D2 ≤ Params.L L1 j := ((((((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_Q : Lm_Q ≤ Params.L L1 j := ((((((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨M', hM'_eq⟩ : ∃ M' : ℝ, M' = lv.calM' := ⟨lv.calM', rfl⟩
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by rw [← hRb_slow]; rfl
  have hd_val : d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by rw [← hd_slow]; rfl
  have hM'_c : M' = calM' L1 j := by rw [hM'_eq]; exact (calM'_eq_pow L1 j).symm
  have hM'_val : M' = lv.Q ^ (10001 : ℝ) := by rw [hM'_c]; rfl
  have hRb_pos : 0 < Rb := hRb_slow ▸ slowRb_pos L1 j
  have hN_pos : 0 < slowN L1 j := slowN_pos L1 j
  have hρ_pos : 0 < rhoLate L1 j := rhoLate_pos L1 j
  have hQ_big : max (4 * B_eval + 100)
      (max (20 * exp 1 * √(2 * Cϱ) + 100)
        (max ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
          ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
            (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) * 4 + 100)
          (max ((2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) *
              (8 * Cϱ ^ 2 * exp 4 / π) * (Nat.factorial (2 * m) : ℝ) + 100)
            (max (3000 * (m : ℝ) + 172010) (4 * π + 100))))) ≤ lv.Q :=
    hQ_c L1 j hL1 hj hL_Q
  have hQc1 : 4 * B_eval + 100 ≤ lv.Q := (le_max_left _ _).trans hQ_big
  have hQc2 : 20 * exp 1 * √(2 * Cϱ) + 100 ≤ lv.Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQc3 : (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
      ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
        (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) * 4 + 100 ≤ lv.Q :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQc4 : (2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) *
      (8 * Cϱ ^ 2 * exp 4 / π) * (Nat.factorial (2 * m) : ℝ) + 100 ≤ lv.Q :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQc5 : 3000 * (m : ℝ) + 172010 ≤ lv.Q :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hQc6 : 4 * π + 100 ≤ lv.Q :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hQ_big
  have hsc_j := hsc L1 j hL1 hj hL_sc
  have hpp_j := hpp L1 j hL1 hj hL_pp
  have hpp3 : lv.Q ^ (3000 : ℝ) * lv.Rb * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ lv.Q ^ (75000 : ℝ) := hpp_j.2.2
  have hlc_j := hlc L1 j hL1 hj hL_lc
  have hlc21 : lv.Q ^ (3000 : ℝ) * Lambda3 L1 j ≤ 1 := hlc_j.2.1
  have hD_big1 : lv.Q ^ (172000 : ℝ) ≤
      min (eps_min / (8 * (B_eval + 1))) (1 / (16 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) :=
    hD1 L1 j hL1 hj hL_D1
  have hD_big2 : lv.Q ^ (100000 : ℝ) ≤ (1 / (400 * (2 * P.hi + P.lo + 1))) * lv.D ^ (1 / 5 : ℝ) :=
    hD2 L1 j hL1 hj hL_D2
  have hD15_le_D : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
    calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
      _ = lv.D := rpow_one _
  have hD910_le_D : lv.D ^ (9 / 10 : ℝ) ≤ lv.D := by
    calc lv.D ^ (9 / 10 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
      _ = lv.D := rpow_one _
  have h400_pos : 0 < 400 * (2 * P.hi + P.lo + 1) := by linarith only [hP.lo_pos, hhi_pos]
  have h400_mul : 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) ≤ lv.D ^ (1 / 5 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hD_big2 h400_pos.le
    have heq : 400 * (2 * P.hi + P.lo + 1) * (1 / (400 * (2 * P.hi + P.lo + 1)) * lv.D ^ (1 / 5 : ℝ)) =
        lv.D ^ (1 / 5 : ℝ) := by
      rw [one_div, ← mul_assoc, mul_inv_cancel₀ h400_pos.ne', one_mul]
    linarith only [h1, heq]
  have hrho_ge2 : 2 ≤ rhoLate L1 j := by
    change 2 ≤ lv.D / lv.Q ^ (72000 : ℝ)
    rw [le_div_iff₀ (rpow_pos_of_pos hQ_pos _)]
    have hq : lv.Q ^ (72000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    calc 2 * lv.Q ^ (72000 : ℝ)
        ≤ 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) :=
          mul_le_mul (by linarith only [hP.lo_pos, hhi_pos]) hq (by positivity) (by positivity)
      _ ≤ lv.D ^ (1 / 5 : ℝ) := h400_mul
      _ ≤ lv.D := hD15_le_D
  have hd_big : 4 * (2 * P.hi + P.lo) ≤ d := by
    rw [hd_val, le_div_iff₀ (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have hq : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    calc 4 * (2 * P.hi + P.lo) * (100 * lv.Q ^ (10000 : ℝ))
        = (400 * (2 * P.hi + P.lo)) * lv.Q ^ (10000 : ℝ) := by ring
      _ ≤ 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) :=
          mul_le_mul (by linarith only [hP.lo_pos, hhi_pos]) hq (by positivity) (by positivity)
      _ ≤ lv.D ^ (1 / 5 : ℝ) := h400_mul
      _ ≤ lv.D := hD15_le_D
  have hd_ge1 : 1 ≤ d := by
    rw [hd_val, one_le_div (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have hq : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    calc 100 * lv.Q ^ (10000 : ℝ)
        ≤ 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) :=
          mul_le_mul (by linarith only [hP.lo_pos, hhi_pos]) hq (by positivity) (by positivity)
      _ ≤ lv.D ^ (1 / 5 : ℝ) := h400_mul
      _ ≤ lv.D := hD15_le_D
  have hlogd_le_Q : 1 + log d ≤ lv.Q := by
    have h1 : d ≤ lv.D := by
      rw [hd_val]
      have h100 : (1 : ℝ) ≤ 100 * lv.Q ^ (10000 : ℝ) := by
        have := one_le_rpow hQ_ge1 (by norm_num : (0 : ℝ) ≤ 10000)
        linarith only [this]
      exact div_le_self hD_pos.le h100
    have h2 : log d ≤ 0.001 * √lv.l := (Real.log_le_log (by linarith) h1).trans_eq (Real.log_exp _)
    have hl_le_L : lv.l ≤ lv.L := by
      rw [show lv.L = Params.L L1 j from rfl, Params.L_pred L1 j hL1 hj]
      calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
    have hsqrt_le : √lv.l ≤ lv.L := by
      have hl1 : 1 ≤ lv.l := Params.one_le_L L1 (j - 1) hL1
      exact ((Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hl1]) hl1)).trans_eq
        (Real.sqrt_sq (by linarith only [hl1]))).trans hl_le_L
    have hL_le_Q : lv.L ≤ lv.Q := by
      have hL11' : lv.L ^ (11 : ℝ) ≤ 1 * lv.Q := hL11 L1 j hL1 hj hL_L11
      have hL1_le : lv.L ≤ lv.L ^ (11 : ℝ) := by
        calc lv.L = lv.L ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ lv.L ^ (11 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 j hL1) (by norm_num)
      linarith only [hL1_le, hL11']
    have hQ100 : 100 ≤ lv.Q := by linarith only [hQc1, hBeval_pos]
    linarith only [h2, hsqrt_le, hL_le_Q, hQ100]
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := by
    change lv.Q ^ (40000 : ℝ) / lv.D ≤ 1
    rw [div_le_one hD_pos]
    have hq : lv.Q ^ (40000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    calc lv.Q ^ (40000 : ℝ)
        = 1 * lv.Q ^ (40000 : ℝ) := (one_mul _).symm
      _ ≤ 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) :=
          mul_le_mul (by linarith only [hP.lo_pos, hhi_pos]) hq (by positivity) (by positivity)
      _ ≤ lv.D ^ (1 / 5 : ℝ) := h400_mul
      _ ≤ lv.D := hD15_le_D
  have hQ_rpow_le_exp9 : ∀ K : ℝ, 0 ≤ K → K ≤ lv.Q → lv.Q ^ K ≤ exp (9 * M') := fun K hK hKQ => by
    rw [rpow_def_of_pos hQ_pos]
    apply exp_le_exp.2
    have hlogQ : Real.log lv.Q ≤ lv.Q := (Real.log_le_sub_one_of_pos hQ_pos).trans (by linarith)
    have hprod : Real.log lv.Q * K ≤ lv.Q ^ (2 : ℝ) := by
      calc Real.log lv.Q * K ≤ lv.Q * lv.Q := mul_le_mul hlogQ hKQ hK hQ_pos.le
        _ = lv.Q ^ (2 : ℝ) := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]; ring
    have hq2 : lv.Q ^ (2 : ℝ) ≤ lv.Q ^ (10001 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    rw [hM'_val]; linarith only [hprod, hq2, rpow_pos_of_pos hQ_pos (10001 : ℝ)]
  -- 1. `evalB_linear`, `evalB_smul`, `evalB_pt_cont`, `evalB_cm`, `evalB_bd`
  have hevalB_lin : ∀ (x y : LateSpace P m L1 j) (p : ℝ × ℝ),
      evalPerGraph (x + y) p = evalPerGraph x p + evalPerGraph y p := fun x y p =>
    evalPerGraph_add hρ_pos.le x y p
  have hevalB_smul : ∀ (c : ℝ) (x : LateSpace P m L1 j) (p : ℝ × ℝ),
      evalPerGraph (c • x) p = c * evalPerGraph x p := fun c x p =>
    evalPerGraph_smul hρ_pos.le c x p
  have hevalB_pt : ∀ p : ℝ × ℝ, ∃ Cp ≥ 0, ∀ x : LateSpace P m L1 j, |evalPerGraph x p| ≤ Cp * ‖x‖ := fun p => by
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [one_mul]; unfold evalPerGraph
    by_cases hp : p.2 ∈ Eset P.lo P.hi
    · exact (jetCurveEval_abs_le (wienerPerEval x) hp).trans (wienerPerEval_norm_le hρ_pos.le x p.1)
    · simp [jetCurveEval, hp]
  have h1ρ_le1 : 1 / rhoLate L1 j ≤ 1 := (div_le_one hρ_pos).2 (by linarith only [hrho_ge2])
  have h2ρ_le1 : 2 / rhoLate L1 j ≤ 1 := (div_le_one hρ_pos).2 hrho_ge2
  have hevalB_cm_k : ∀ (k : ℕ) (hk : k ≤ m + 2) (x : LateSpace P m L1 j),
      CmLe P k (evalPerGraph x) ((2 : ℝ) ^ k * (k.factorial : ℝ) ^ 2 * ‖x‖) := fun k hk x => by
    have h1 := evalPerGraph_analytic_cmLe (k := k) (i := m + 2) hk hP hN_pos hρ_pos x
    rw [max_eq_left h1ρ_le1, one_pow, mul_one] at h1
    exact ⟨h1.1, fun r hr q hq => (h1.2 r hr q hq).trans_eq (by ring)⟩
  have hevalB_cm : ∃ CB > 0, ∀ x : LateSpace P m L1 j, CmLe P m (evalPerGraph x) (CB * ‖x‖) :=
    ⟨(2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2, by positivity, fun x => hevalB_cm_k m (by omega) x⟩
  have hevalB_bd : ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ LateSym P m L1 j →
      PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (evalPerGraph x) ∧
      OddGraph (evalPerGraph x) ∧
      CmLe P m (evalPerGraph x) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ)) := fun x hx hxsym => by
    refine ⟨evalPerGraph_per hN_pos x, evalPerGraph_odd hρ_pos.le hxsym.2.1, ?_⟩
    have h1 := hevalB_cm_k m (by omega) x
    refine ⟨h1.1, fun r hr q hq => (h1.2 r hr q hq).trans ?_⟩
    have hBm : (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 ≤ B_eval := by
      dsimp only [B_eval]
      have hle : m ≤ max m 1 := le_max_left _ _
      have hf : (m.factorial : ℝ) ≤ ((max m 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hle
      have hp : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (max m 1) := pow_le_pow_right₀ (by norm_num) hle
      gcongr
    have h4B : 4 * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) ≤ lv.Q := by linarith only [hBm, hQc1]
    calc (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * ‖x‖
        ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * Rb_ball := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = (4 * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
          dsimp only [Rb_ball]; ring
      _ ≤ lv.Q * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by gcongr
      _ = lv.Q ^ (171001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
          rw [show lv.Q * lv.Q ^ (171000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (171000 : ℝ) by rw [rpow_one],
            ← rpow_add hQ_pos]; norm_num
      _ ≤ lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) :=
          div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith)) (by positivity)
  -- 2. `evalB_curve_c1`: reconstruct `Ztilde(t) = Z 0 + ∫ σ in 0..t, (-s₀) • Gb h σ (Z (clamp01 σ))`,
  --    verify `evalPerGraph (Ztilde t) p = evalPerGraph (Z (clamp01 t)) p` by MVT, apply `wienerPer_curve_c1`!
  have hevalB_c1 : ∀ h ∈ 𝒦, ∀ (Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j)), ‖Z‖ ≤ Rb_ball →
      (∀ τ' : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
        HasDerivWithinAt (fun t => evalPerGraph (Z (clamp01 t)) p)
          ((-(cf h).s0) * evalPerGraph (GbFun ϱ hP m L1 j t0 cf h τ' (Z τ')) p) (Icc 0 1) τ') →
      ContDiffOn ℝ 1
        (fun a : ℝ × (ℝ × ℝ) => evalPerGraph (Z (clamp01 ((a.1 - (cf h).s0) / (-(cf h).s0)))) a.2)
        (Icc (cf h).s0 0 ×ˢ (univ ×ˢ P.E)) := by
    intro h hh Z hZ hderiv_pt
    have hJ := (h𝒦 h hh).2
    have hs0_neg : (cf h).s0 < 0 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      have hpos := mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)
      linarith only [hJ.rates.s0_lower, hpos]
    let R_cur : ℝ → LateSpace P m L1 j := fun σ => (-(cf h).s0) • GbFun ϱ hP m L1 j t0 cf h σ (Z (clamp01 σ))
    have hR_cont : ContinuousOn R_cur (Icc 0 1) := contOn_const_smul_poly (-(cf h).s0) (hGb_cont h hh Z hZ)
    let R_ext : ℝ → LateSpace P m L1 j := fun σ => R_cur (clamp01 σ : ℝ)
    have hR_ext_cont : Continuous R_ext := by
      have hclamp : Continuous (fun σ : ℝ => (clamp01 σ : ℝ)) :=
        continuous_const.max (continuous_const.min continuous_id)
      exact hR_cont.comp_continuous hclamp fun σ => (clamp01 σ).2
    let Ztilde : ℝ → LateSpace P m L1 j := fun t => Z ⟨0, le_rfl, zero_le_one⟩ + ∫ σ in (0 : ℝ)..t, R_ext σ
    have hZt_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ztilde (R_cur t) (Icc 0 1) t := fun t ht => by
      have hftc : HasDerivAt (fun x => ∫ σ in (0 : ℝ)..x, R_ext σ) (R_ext t) t :=
        intervalIntegral.integral_hasDerivAt_right (hR_ext_cont.intervalIntegrable 0 t)
          (hR_ext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hR_ext_cont.continuousAt
      have heq : R_ext t = R_cur t := by dsimp only [R_ext]; rw [clamp01_eq_self ht]
      rw [heq] at hftc
      have hadd := ((hasDerivAt_const t (Z ⟨0, le_rfl, zero_le_one⟩)).add hftc).hasDerivWithinAt (s := Icc 0 1)
      rw [zero_add] at hadd
      exact hadd
    have hZt_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
        evalPerGraph (Ztilde t) p = evalPerGraph (Z (clamp01 t)) p := fun t ht p => by
      by_cases hp : p.2 ∈ Eset P.lo P.hi
      · let φ : LateSpace P m L1 j →L[ℝ] ℝ :=
          Complex.reCLM.comp ((JetC.evalCLM 0 ⟨p.2, hp⟩).restrictScalars ℝ |>.comp (wienerPerEvalCLM hρ_pos.le p.1))
        have hφ_eq : ∀ x : LateSpace P m L1 j, φ x = evalPerGraph x p := fun x => by
          unfold evalPerGraph; rw [jetCurveEval_of_mem _ hp]; rfl
        have hdiff_zero : ∀ u ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun s => evalPerGraph (Ztilde s) p - evalPerGraph (Z (clamp01 s)) p) 0 (Icc 0 1) u := by
          intro u hu
          have hd1 : HasDerivWithinAt (fun s => evalPerGraph (Ztilde s) p) (evalPerGraph (R_cur u) p) (Icc 0 1) u := by
            have h1 := φ.hasFDerivAt.comp_hasDerivWithinAt u (hZt_deriv u hu)
            simpa only [Function.comp_def, hφ_eq] using h1
          have hd2 := hderiv_pt ⟨u, hu⟩ p
          have heq_r : evalPerGraph (R_cur u) p = (-(cf h).s0) * evalPerGraph (GbFun ϱ hP m L1 j t0 cf h u (Z ⟨u, hu⟩)) p := by
            dsimp only [R_cur]; rw [evalPerGraph_smul hρ_pos.le, clamp01_eq_self hu]
          rw [heq_r] at hd1
          have hsub := hd1.sub hd2
          rwa [sub_self] at hsub
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
          (fun u hu => (hdiff_zero u hu).differentiableWithinAt)
          (fun u hu => by
            have h1 := (hdiff_zero u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
            rw [h1]; ext; simp)
          (left_mem_Icc.2 zero_le_one) ht
        have h0 : evalPerGraph (Ztilde 0) p - evalPerGraph (Z (clamp01 0)) p = 0 := by
          dsimp only [Ztilde]
          rw [intervalIntegral.integral_same, add_zero, clamp01_eq_self (left_mem_Icc.2 zero_le_one), sub_self]
        linarith only [hconst, h0]
      · unfold evalPerGraph; simp [jetCurveEval, hp]
    have hZt_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalPerGraph (Ztilde a.1) a.2)
        (Icc 0 1 ×ˢ (univ ×ˢ P.E)) :=
      wienerPer_curve_c1 (by omega) hN_pos hP.lo_pos hP.lo_lt_hi hρ_pos zero_lt_one Ztilde R_cur hR_cont hZt_deriv
    let ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a => ((a.1 - (cf h).s0) / (-(cf h).s0), a.2)
    have hψ_c1 : ContDiff ℝ 1 ψ :=
      ((contDiff_fst.sub contDiff_const).div_const (-(cf h).s0)).prodMk contDiff_snd
    have hψ_maps : MapsTo ψ (Icc (cf h).s0 0 ×ˢ (univ ×ˢ P.E)) (Icc 0 1 ×ˢ (univ ×ˢ P.E)) :=
      fun a ha => ⟨div_mem_Icc_of_mem hs0_neg ha.1, ha.2⟩
    refine (hZt_c1.comp hψ_c1.contDiffOn hψ_maps).congr fun a ha => ?_
    exact (hZt_eq _ (div_mem_Icc_of_mem hs0_neg ha.1) a.2).symm
  -- 3. `late_res_bd`: high-frequency projection error `P_{Λ₃} (lateRHS x) - lateRHS x` in `CmLe P m`!
  have hlate_res : ∀ h ∈ 𝒦, ∀ (s : ℝ), s ∈ Icc (cf h).s0 0 →
      ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ LateSym P m L1 j →
        CmLe P m (fun p => evalPerGraph (GbFun ϱ hP m L1 j t0 cf h ((s - (cf h).s0) / (-(cf h).s0)) x) p -
          graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s)
            (PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf h s) (evalPerGraph x) p)
          (exp (-lv.calM')) := by
    intro h hh s hs x hx hxsym
    have hadm := (h𝒦 h hh).1
    have hJ := (h𝒦 h hh).2
    have hjb := joint_lam_nu_Bhat_bounds hL1 hcr hlamlo hlam_lo hadm.old hJ
    have hs0_neg : (cf h).s0 < 0 := by
      have hl_pos : 0 < lv.l := Params.L_pos L1 (j - 1) hL1
      have hpos := mul_pos (mul_pos hcr hQ_pos) (pow_pos hl_pos 11)
      linarith only [hJ.rates.s0_lower, hpos]
    have hs_rec : lateS (cf h).s0 ((s - (cf h).s0) / (-(cf h).s0)) = s := lateS_of_div hs0_neg
    set t := tOfS lv h (t0 h) (cf h) s
    have ht_mem := (tOfS_spec hT_nn hadm.old hJ hs).1
    have ht_T : t ∈ Icc 0 lv.T := ⟨hJ.t0_pos.le.trans ht_mem.1, ht_mem.2⟩
    have hlam_bd := hjb.1 s hs
    have hlam_pos : 0 < (cf h).lam s := lt_of_lt_of_le hlamlo hlam_bd.1
    have hnu_pos : 0 < lv.nu h.F t := lt_of_lt_of_le (by positivity) (hjb.2.1 t ht_mem)
    have hV_props := gevreyField_comp_props (by positivity : 0 < 2 * Rb) (hRb_eq ▸ hadm.V0) ht_T
    have hM_le : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) ≤ M_df := by
      unfold diffPerFactor; rw [abs_of_pos hlam_pos]
      have h1 : Lambda3 L1 j * (cf h).lam s ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlam_bd.2 (Lambda3_pos L1 j).le).trans (by rw [mul_comm]; exact hlc21)
      have hC := (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
      have hmax : max 1 ((cf h).lam s * max 0 (Lambda3 L1 j)) ≤ 2 := by
        rw [max_eq_right (Lambda3_pos L1 j).le, mul_comm]
        exact max_le (by norm_num) (by linarith only [h1])
      exact mul_le_mul_of_nonneg_left hmax hC
    have hR_pot_s : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) * Rb_ball ≤ 1 / 2 := by
      have hq : lv.Q ^ (171000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have h1 : lv.Q ^ (172000 : ℝ) ≤ (1 / (16 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) :=
        hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have hRb_le : Rb_ball ≤ 1 / (4 * (M_df + 1)) := by
        dsimp only [Rb_ball]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
        have heq : 1 / (4 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ) = 4 * (1 / (16 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ)) := by
          field_simp; ring
        linarith only [hq, h1, heq]
      calc _ ≤ M_df * (1 / (4 * (M_df + 1))) := mul_le_mul hM_le hRb_le (by positivity) hMdf_pos.le
        _ ≤ (M_df + 1) * (1 / (4 * (M_df + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 4 := by field_simp
        _ ≤ 1 / 2 := by norm_num
    have hx_pot : diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) * ‖x‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hx (diffPerFactor_pos _ _ _ _ _).le).trans hR_pot_s
    -- Show `evalPerGraph x` satisfies `GraphOK P` and `CmLe P 1 ... ε₁` so `hKd_all` applies!
    have hx_cm1 : CmLe P 1 (evalPerGraph x) eps_min := by
      have h1 := hevalB_cm_k 1 (by omega) x
      refine ⟨h1.1, fun r hr q hq => (h1.2 r hr q hq).trans ?_⟩
      have hB1 : (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) ^ 2 ≤ B_eval := by
        dsimp only [B_eval]
        have hle : 1 ≤ max m 1 := le_max_right _ _
        have hf : ((1 : ℕ).factorial : ℝ) ≤ ((max m 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hle
        have hp : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (max m 1) := pow_le_pow_right₀ (by norm_num) hle
        gcongr
      have hq : lv.Q ^ (171000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hd1 : lv.Q ^ (172000 : ℝ) ≤ (eps_min / (8 * (B_eval + 1))) * lv.D ^ (9 / 10 : ℝ) :=
        hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
      have hRb_le : Rb_ball ≤ eps_min / (2 * (B_eval + 1)) := by
        dsimp only [Rb_ball]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
        have heq : eps_min / (2 * (B_eval + 1)) * lv.D ^ (9 / 10 : ℝ) =
            4 * ((eps_min / (8 * (B_eval + 1))) * lv.D ^ (9 / 10 : ℝ)) := by
          field_simp; ring
        linarith only [hq, hd1, heq]
      calc (2 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ) ^ 2 * ‖x‖
          ≤ B_eval * Rb_ball := mul_le_mul hB1 hx (norm_nonneg _) hBeval_pos.le
        _ ≤ (B_eval + 1) * (eps_min / (2 * (B_eval + 1))) :=
            mul_le_mul (by linarith) hRb_le (by positivity) (by positivity)
        _ = eps_min / 2 := by field_simp
        _ ≤ eps_min := by linarith
    have hx_ok : GraphOK P (evalPerGraph x) :=
      graphOK_of_cmLe hP hx_cm1 ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _))
    have hx_cm_e1 : CmLe P 1 (evalPerGraph x) ε₁ :=
      ⟨hx_cm1.1, fun r hr q hq => (hx_cm1.2 r hr q hq).trans (min_le_right _ _)⟩
    set Rfull := lateRHS hP hρ_pos.le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
      (slowD L1 j) (Lambda3 L1 j) (Lambda2 L1 j) ((cf h).lam s) ((cf h).Bhat s) (lv.nu h.F t)⁻¹
      (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn) x
    have hPhi_eq : ∀ p : ℝ × ℝ, PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf h s p =
        ((lv.nu h.F t)⁻¹ * perField2D ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le
            (hRb_slow ▸ hV_props.1.1.continuousOn) ((cf h).lam s) hN_pos (Lambda2 L1 j) p,
         (lv.nu h.F t)⁻¹ * perField2D ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le
            (hRb_slow ▸ hV_props.1.2.continuousOn) ((cf h).lam s) hN_pos (Lambda2 L1 j) p) := fun p => by
      rw [PhiFun_eq hL1 hh hs hadm hJ p]
      change (lv.nu h.F t)⁻¹ •
        (perField2DSafe ϱ lv.Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).1) p,
         perField2DSafe ϱ lv.Rb (Lambda0 L1 j) ((cf h).lam s) (slowN L1 j) (Lambda2 L1 j) (fun q => (h.V0 t q).2) p) = _
      have hRb_eq' : lv.Rb = slowRb L1 j := (slowRb_eq L1 j).symm
      simp_rw [hRb_eq']
      rw [perField2DSafe_eq ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos (hRb_slow ▸ hV_props.1.1.continuousOn) p,
        perField2DSafe_eq ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos (hRb_slow ▸ hV_props.1.2.continuousOn) p]
      rfl
    have heq_on : EqOn
        (fun p => evalPerGraph (GbFun ϱ hP m L1 j t0 cf h ((s - (cf h).s0) / (-(cf h).s0)) x) p -
          graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s)
            (PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf h s) (evalPerGraph x) p)
        (fun p => evalPerGraph (wienerPerTrunc (Lambda3 L1 j) Rfull) p - evalPerGraph Rfull p)
        (univ ×ˢ P.E) := fun p hp => by
      have hgb : GbFun ϱ hP m L1 j t0 cf h ((s - (cf h).s0) / (-(cf h).s0)) x = wienerPerTrunc (Lambda3 L1 j) Rfull := by
        unfold GbFun
        rw [hs_rec]
        change wienerPerTrunc (Lambda3 L1 j) (lateRHSSafe _ _ _ _ _ _ _ _ _ _ _ _ _ _ x) = _
        rw [lateRHSSafe_eq _ _ _ _ _ _ _ _ _ _ _ _ (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn)]
      rw [hgb]
      have hev := lateRHS_eval (by omega) hP hρ_pos.le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
        (hd_slow ▸ hd_ge1) (Lambda3_pos L1 j).le (Lambda2_pos L1 j).le hlam_pos ((cf h).Bhat s) (lv.nu h.F t)⁻¹
        (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn)
        hxsym.1 hxsym.2.2 hx_pot
        (fun q hq => hKd_all (slowD L1 j) ((cf h).lam s) (evalPerGraph x) (hd_slow ▸ hd_big) hlam_pos hx_ok hx_cm_e1 q hq)
        (PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf h s) hPhi_eq p hp.2
      have hd_eq' : lv.d = slowD L1 j := (slowD_eq L1 j).symm
      dsimp only; rw [hd_eq', ← hev]
    -- Bound `‖Rfull‖` using `lateRHS_norm_zero` + `lateRHS_lip` (`‖Rfull‖ ≤ ‖Rfull(0)‖ + ‖Rfull(x) - Rfull(0)‖ ≤ lv.Q ^ 160000`)!
    have hΛ₀Rb_sq : (Lambda0 L1 j * Rb) ^ 2 = lv.Q ^ (82000 : ℝ) := by
      rw [hRb_val]
      change (lv.Q ^ (40000 : ℝ) / lv.D * (lv.D * lv.Q ^ (1000 : ℝ))) ^ 2 = lv.Q ^ (82000 : ℝ)
      have hDne : lv.D ≠ 0 := hD_pos.ne'
      have hmul : lv.Q ^ (40000 : ℝ) / lv.D * (lv.D * lv.Q ^ (1000 : ℝ)) = lv.Q ^ (41000 : ℝ) := by
        field_simp [hDne]; rw [← rpow_add hQ_pos]; norm_num
      rw [hmul, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le]; norm_num
    set Fbox : ℝ := 64 * lv.Q ^ (82000 : ℝ) * (CV / lv.D ^ (9 / 10 : ℝ))
    have hFbox_nn : 0 ≤ Fbox := by positivity
    have hbox1 : (∫ w in freqBox2D (Lambda0 L1 j),
        ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (fun p => (h.V0 t p).1) u : ℂ)) w‖) ≤ Fbox := by
      rw [hRb_slow]
      refine (cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV_props.2.2.2.1 p hp).trans_eq (div_eq_inv_mul _ _).symm).trans_eq ?_
      rw [hΛ₀Rb_sq]
    have hbox2 : (∫ w in freqBox2D (Lambda0 L1 j),
        ‖𝓕 (fun u : E2 => (cutField2D ϱ (slowRb L1 j) (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤ Fbox := by
      rw [hRb_slow]
      refine (cutField2D_fourier_box_integral_le ϱ hRb_pos (Lambda0_pos L1 j).le (M := CV / lv.D ^ (9 / 10 : ℝ)) (by positivity)
        fun p hp => (hV_props.2.2.2.2 p hp).trans_eq (div_eq_inv_mul _ _).symm).trans_eq ?_
      rw [hΛ₀Rb_sq]
    have hpref_s : ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤ (2 / π) * lv.Q ^ (75000 : ℝ) := by
      have h1 : (cf h).lam s * Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) ≤
          2 * (lv.Q ^ (3000 : ℝ) * lv.Rb * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) := by
        rw [hRb_eq]
        have h2 : 2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ) ≤ 2 * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) := by
          linarith [show (0 : ℝ) ≤ 1 / (slowN L1 j : ℝ) by positivity]
        have h3 : (cf h).lam s * lv.Rb ≤ lv.Q ^ (3000 : ℝ) * lv.Rb :=
          mul_le_mul_of_nonneg_right hlam_bd.2 (hRb_eq ▸ hRb_pos).le
        have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
        calc _ ≤ (lv.Q ^ (3000 : ℝ) * lv.Rb) * (2 * (Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) :=
              mul_le_mul h3 h2 (by positivity) (mul_nonneg (by positivity) (hRb_eq ▸ hRb_pos).le)
          _ = _ := by ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hpp3 zero_le_two)
      calc ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))
          = ((cf h).lam s * Rb * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) / π := by ring
        _ ≤ (2 * lv.Q ^ (75000 : ℝ)) / π := div_le_div_of_nonneg_right h2 pi_pos.le
        _ = (2 / π) * lv.Q ^ (75000 : ℝ) := by ring
    have hνinv_le : |(lv.nu h.F t)⁻¹| ≤ lv.Q ^ (1500 : ℝ) / √lamlo := by
      rw [abs_of_pos (inv_pos.2 hnu_pos)]
      have h1 : (lv.nu h.F t)⁻¹ ≤ (√lamlo / lv.Q ^ (1500 : ℝ))⁻¹ := inv_anti₀ (by positivity) (hjb.2.1 t ht_mem)
      rwa [inv_div] at h1
    have hB_le : |(cf h).Bhat s| ≤ (|Cr| + 1) * lv.Q ^ (1500 : ℝ) := by
      have h1 := hjb.2.2 s hs
      have h2 : |Cr| * lv.Q ^ (1500 : ℝ) / lv.Q ≤ |Cr| * lv.Q ^ (1500 : ℝ) := div_le_self (by positivity) hQ_ge1
      have h3 : (1 : ℝ) ≤ lv.Q ^ (1500 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
      linarith
    have hRb_ball_le1 : Rb_ball ≤ 1 := by
      dsimp only [Rb_ball]; rw [div_le_one (rpow_pos_of_pos hD_pos _)]
      have hq : lv.Q ^ (171000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have h1 : lv.Q ^ (172000 : ℝ) ≤ (1 / (16 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) :=
        hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      have h2 : 1 / (16 * (M_df + 1)) ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have h1' : lv.Q ^ (172000 : ℝ) ≤ (1 / 16) * lv.D ^ (9 / 10 : ℝ) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      linarith only [hq, h1', rpow_pos_of_pos hD_pos (9 / 10 : ℝ)]
    have hRfull_norm : ‖Rfull‖ ≤
        ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
          (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) *
          (4 * lv.Q ^ (160000 : ℝ)) := by
      set R0 := lateRHS hP hρ_pos.le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
        (slowD L1 j) (Lambda3 L1 j) (Lambda2 L1 j) ((cf h).lam s) ((cf h).Bhat s) (lv.nu h.F t)⁻¹
        (hRb_slow ▸ hV_props.1.1.continuousOn) (hRb_slow ▸ hV_props.1.2.continuousOn) 0
      have h0 : ‖R0‖ ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (160000 : ℝ) := by
        refine (lateRHS_norm_zero (i := m + 2) (by omega) hP hρ_pos.le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
          (hd_slow ▸ hd_ge1) (Lambda2_pos L1 j).le hlam_pos _ _ _ _ _).trans ?_
        rw [hRb_slow]
        have hexp : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) ≤ exp (1 + 4 * π) := by
          have h2pi := mul_le_mul_of_nonneg_left hΛ₀_le1 (by positivity : (0 : ℝ) ≤ 2 * π)
          exact exp_le_exp.2 (by linarith only [hlc_j.1, h2pi, pi_pos])
        have hDinv : (lv.D ^ (9 / 10 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow hD_ge1 (by norm_num))
        have hbox2' : (∫ w in freqBox2D (Lambda0 L1 j),
            ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤ 64 * lv.Q ^ (82000 : ℝ) * CV := by
          refine (hRb_slow ▸ hbox2).trans ?_
          dsimp only [Fbox]; rw [div_eq_mul_inv]
          have h1 := mul_le_mul_of_nonneg_left hDinv (show 0 ≤ 64 * lv.Q ^ (82000 : ℝ) * CV by positivity)
          linarith only [h1]
        have hq : lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ) ≤ lv.Q ^ (160000 : ℝ) := by
          rw [← rpow_add hQ_pos, ← rpow_add hQ_pos]; exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
        have hbox_nn : 0 ≤ ∫ w in freqBox2D (Lambda0 L1 j),
            ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖ :=
          MeasureTheory.integral_nonneg fun _ => norm_nonneg _
        have hprod1 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
              (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) ≤
              exp (1 + 4 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) :=
          mul_le_mul hexp hpref_s (by positivity) (exp_pos _).le
        have hprod2 : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
              (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) *
              (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) ≤
              exp (1 + 4 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) * (64 * lv.Q ^ (82000 : ℝ) * CV) :=
          mul_le_mul hprod1 hbox2' hbox_nn (by positivity)
        calc |(lv.nu h.F t)⁻¹| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
              ((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) *
              ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖)
            = |(lv.nu h.F t)⁻¹| * (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j) *
              (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) *
              ∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb (fun p => (h.V0 t p).2) u : ℂ)) w‖) := by ring
          _ ≤ (lv.Q ^ (1500 : ℝ) / √lamlo) * (exp (1 + 4 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) * (64 * lv.Q ^ (82000 : ℝ) * CV)) :=
              mul_le_mul hνinv_le hprod2 (by positivity) (by positivity)
          _ = ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) *
              (lv.Q ^ (1500 : ℝ) * lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) := by ring
          _ ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (160000 : ℝ) :=
              mul_le_mul_of_nonneg_left hq (by positivity)
      have hdiff : ‖Rfull - R0‖ ≤
          ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
            (1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ) := by
        refine (lateRHS_lip (by omega) hP hρ_pos.le ϱ (slowRb_pos L1 j) (Lambda0_pos L1 j).le hN_pos
          hCp_nn hCp (hd_slow ▸ hd_ge1) (Lambda3_pos L1 j).le (Lambda2_pos L1 j).le hlam_pos hFbox_nn
          _ _ hbox1 hbox2 hR_pot_s hx (by simp; positivity)).trans ?_
        rw [sub_zero]
        have hx1 : ‖x‖ ≤ 1 := hx.trans hRb_ball_le1
        have hlamΛ₃ : (cf h).lam s * Lambda3 L1 j ≤ 1 :=
          (mul_le_mul_of_nonneg_right hlam_bd.2 (Lambda3_pos L1 j).le).trans hlc21
        have hΛ₃_le : Lambda3 L1 j ≤ lv.Q ^ (90000 : ℝ) := by
          change lv.Q ^ (90000 : ℝ) / lv.D ≤ lv.Q ^ (90000 : ℝ)
          exact div_le_self (by positivity) hD_ge1
        have hDinv : (lv.D ^ (9 / 10 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow hD_ge1 (by norm_num))
        have hFbox_le : Fbox ≤ 64 * lv.Q ^ (82000 : ℝ) * CV := by
          dsimp only [Fbox]; rw [div_eq_mul_inv]
          have h1 := mul_le_mul_of_nonneg_left hDinv (show 0 ≤ 64 * lv.Q ^ (82000 : ℝ) * CV by positivity)
          linarith only [h1]
        have hPf : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
            ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox ≤
            (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ) := by
          rw [hRb_slow]
          have hexp : exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) ≤ exp (1 + 4 * π) := by
            have h1 : Lambda0 L1 j * (1 + Rb_ball) ≤ 1 * 2 :=
              mul_le_mul hΛ₀_le1 (by linarith only [hRb_ball_le1]) (by positivity) zero_le_one
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
            exact exp_le_exp.2 (by linarith only [hlc_j.1, h2])
          have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
          calc _ = exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                (((cf h).lam s * Rb / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ))) * Fbox := by ring
            _ ≤ exp (1 + 4 * π) * ((2 / π) * lv.Q ^ (75000 : ℝ)) * (64 * lv.Q ^ (82000 : ℝ) * CV) :=
                mul_le_mul (mul_le_mul hexp hpref_s (by positivity) (exp_pos _).le) hFbox_le hFbox_nn (by positivity)
            _ = (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * (lv.Q ^ (75000 : ℝ) * lv.Q ^ (82000 : ℝ)) := by ring
            _ = (exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ) := by rw [← rpow_add hQ_pos]; norm_num
        have hA : |(cf h).lam s * (cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) * Lambda3 L1 j ≤
            ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (160000 : ℝ) := by
          rw [abs_mul, abs_of_pos hlam_pos]
          have hq : lv.Q ^ (3000 : ℝ) * lv.Q ^ (1500 : ℝ) * lv.Q ^ (90000 : ℝ) ≤ lv.Q ^ (160000 : ℝ) := by
            rw [← rpow_add hQ_pos, ← rpow_add hQ_pos]; exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          have h12 : (cf h).lam s * |(cf h).Bhat s| ≤ lv.Q ^ (3000 : ℝ) * ((|Cr| + 1) * lv.Q ^ (1500 : ℝ)) :=
            mul_le_mul hlam_bd.2 hB_le (abs_nonneg _) (by positivity)
          have h123 : (cf h).lam s * |(cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) ≤
              lv.Q ^ (3000 : ℝ) * ((|Cr| + 1) * lv.Q ^ (1500 : ℝ)) * (P.hi + 3) :=
            mul_le_mul h12 (by linarith only [hRb_ball_le1]) (by positivity) (by positivity)
          calc (cf h).lam s * |(cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) * Lambda3 L1 j
              ≤ lv.Q ^ (3000 : ℝ) * ((|Cr| + 1) * lv.Q ^ (1500 : ℝ)) * (P.hi + 3) * lv.Q ^ (90000 : ℝ) :=
                mul_le_mul h123 hΛ₃_le (Lambda3_pos L1 j).le (by positivity)
            _ = ((|Cr| + 1) * (P.hi + 3)) * (lv.Q ^ (3000 : ℝ) * lv.Q ^ (1500 : ℝ) * lv.Q ^ (90000 : ℝ)) := by ring
            _ ≤ ((|Cr| + 1) * (P.hi + 3)) * lv.Q ^ (160000 : ℝ) := mul_le_mul_of_nonneg_left hq (by positivity)
        have hB : (cf h).lam s * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log (slowD L1 j))) *
            (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
              192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
            Lambda3 L1 j ≤ (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (160000 : ℝ) := by
          rw [hd_slow]
          have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
          have h1 : 16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
              192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball ≤
              16 * M_df + 192 * M_df ^ 2 := by
            have hM_nn := (diffPerFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)).le
            have hsq := pow_le_pow_left₀ hM_nn hM_le 2
            have hterm2 : 192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball ≤
                192 * M_df ^ 2 := by
              have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 192)) hRb_ball_le1
                (by positivity) (by positivity)
              linarith only [h]
            linarith only [hM_le, hterm2]
          have hq : lv.Q ^ (3000 : ℝ) * lv.Q * lv.Q ^ (90000 : ℝ) ≤ lv.Q ^ (160000 : ℝ) := by
            rw [show lv.Q ^ (3000 : ℝ) * lv.Q * lv.Q ^ (90000 : ℝ) =
              lv.Q ^ (3000 : ℝ) * lv.Q ^ (1 : ℝ) * lv.Q ^ (90000 : ℝ) by rw [rpow_one],
              ← rpow_add hQ_pos, ← rpow_add hQ_pos]
            exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          have hB1 : (cf h).lam s * (Cpot0 * (1 + log d)) ≤ lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) :=
            mul_le_mul hlam_bd.2 (mul_le_mul_of_nonneg_left hlogd_le_Q (by positivity)) (by positivity) (by positivity)
          have hB2 : (cf h).lam s * (Cpot0 * (1 + log d)) *
              (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
                192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) ≤
              lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) * (16 * M_df + 192 * M_df ^ 2) :=
            mul_le_mul hB1 h1 (by have := diffPerFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s); positivity) (by positivity)
          calc _ = (cf h).lam s * (Cpot0 * (1 + log d)) *
                (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
                  192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
                Lambda3 L1 j := by dsimp only [Cpot0]
            _ ≤ lv.Q ^ (3000 : ℝ) * (Cpot0 * lv.Q) * (16 * M_df + 192 * M_df ^ 2) * lv.Q ^ (90000 : ℝ) :=
                mul_le_mul hB2 hΛ₃_le (Lambda3_pos L1 j).le (by positivity)
            _ = (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * (lv.Q ^ (3000 : ℝ) * lv.Q * lv.Q ^ (90000 : ℝ)) := by ring
            _ ≤ (Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (160000 : ℝ) :=
                mul_le_mul_of_nonneg_left hq (by positivity)
        have hCD : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
              (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox)) +
            ((cf h).lam s * |(lv.nu h.F t)⁻¹|) *
              (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox *
                Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
            ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ) := by
          have hfac : 2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball) ≤ lv.Q := by
            have h1 : 2 * π * Lambda0 L1 j ≤ 2 * π := by
              have := mul_le_mul_of_nonneg_left hΛ₀_le1 (by positivity : (0 : ℝ) ≤ 2 * π)
              linarith only [this]
            have h2 : 1 + 2 * π * Lambda0 L1 j * Rb_ball ≤ 1 + 2 * π := by
              have h := mul_le_mul h1 hRb_ball_le1 (by positivity) (by positivity)
              linarith only [h]
            have h3 : (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball) ≤ 1 * (1 + 2 * π) :=
              mul_le_mul hlamΛ₃ h2 (by have := (Lambda0_pos L1 j).le; positivity) zero_le_one
            linarith only [h1, h3, hQc6]
          have hq : lv.Q ^ (1500 : ℝ) * lv.Q * lv.Q ^ (157000 : ℝ) ≤ lv.Q ^ (160000 : ℝ) := by
            rw [show lv.Q ^ (1500 : ℝ) * lv.Q * lv.Q ^ (157000 : ℝ) =
              lv.Q ^ (1500 : ℝ) * lv.Q ^ (1 : ℝ) * lv.Q ^ (157000 : ℝ) by rw [rpow_one],
              ← rpow_add hQ_pos, ← rpow_add hQ_pos]
            exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          have hL0_nn : 0 ≤ Lambda0 L1 j := (Lambda0_pos L1 j).le
          have hL2_nn : 0 ≤ Lambda2 L1 j := (Lambda2_pos L1 j).le
          have hL3_nn : 0 ≤ Lambda3 L1 j := (Lambda3_pos L1 j).le
          have hCD1 : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
              (lv.Q ^ (1500 : ℝ) / √lamlo) * lv.Q :=
            mul_le_mul hνinv_le hfac (by positivity) (by positivity)
          calc _ = |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j + (cf h).lam s * Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) *
                (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                  ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) := by ring
            _ ≤ (lv.Q ^ (1500 : ℝ) / √lamlo) * lv.Q * ((exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (157000 : ℝ)) :=
                mul_le_mul hCD1 hPf (by have := (slowRb_pos L1 j).le; positivity) (by positivity)
            _ = ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * (lv.Q ^ (1500 : ℝ) * lv.Q * lv.Q ^ (157000 : ℝ)) := by ring
            _ ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (160000 : ℝ) :=
                mul_le_mul_of_nonneg_left hq (by positivity)
            _ ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ) := by
                have : 0 ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (160000 : ℝ) := by positivity
                linarith
        have hsum_le : |(cf h).lam s * (cf h).Bhat s| * ((P.hi + 1) + 2 * Rb_ball) * Lambda3 L1 j +
            (cf h).lam s * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log (slowD L1 j))) *
              (16 * diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s) +
                192 * (diffPerFactor (m + 2) hP.lo_pos hP.lo_lt_hi (Lambda3 L1 j) ((cf h).lam s)) ^ 2 * Rb_ball) *
              Lambda3 L1 j +
            |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
              exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) +
            ((cf h).lam s * |(lv.nu h.F t)⁻¹|) *
              (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox *
                Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
            ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
              (1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ) := by
          have hCD' : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
                exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                  ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) +
              ((cf h).lam s * |(lv.nu h.F t)⁻¹|) *
                (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                  ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox *
                  Lambda3 L1 j * (1 + 2 * π * Lambda0 L1 j * Rb_ball)) ≤
              ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ) := by
            have heq : |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
                  exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                    ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox) =
                |(lv.nu h.F t)⁻¹| * (2 * π * Lambda0 L1 j *
                  (exp (rhoLate L1 j * Lambda2 L1 j + 2 * π * Lambda0 L1 j * (1 + Rb_ball)) *
                    ((cf h).lam s * slowRb L1 j / π) * (2 * Lambda2 L1 j + 1 / (slowN L1 j : ℝ)) * Fbox)) := by ring
            rw [heq]; exact hCD
          linarith only [hA, hB, hCD']
        calc _ ≤ (((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) +
              (1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) * 3) * lv.Q ^ (160000 : ℝ)) * 1 :=
            mul_le_mul hsum_le hx1 (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      have htri : ‖Rfull‖ ≤ ‖Rfull - R0‖ + ‖R0‖ := by
        have := norm_add_le (Rfull - R0) R0; rwa [sub_add_cancel] at this
      have hpos_C : 0 ≤ ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV)) * lv.Q ^ (160000 : ℝ) := by positivity
      have hpos_A : 0 ≤ ((|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2)) * lv.Q ^ (160000 : ℝ) := by positivity
      linarith only [htri, h0, hdiff, hpos_C, hpos_A, rpow_pos_of_pos hQ_pos (160000 : ℝ)]
    have htail := evalPerGraph_trunc_tail_cmLe (k := m) (i := m + 2) (by omega) hP hN_pos hρ_pos (Λ := Lambda3 L1 j) Rfull
    rw [max_eq_left h2ρ_le1, one_pow, mul_one] at htail
    have hexp_tail : exp (-(rhoLate L1 j / 2) * Lambda3 L1 j) ≤ exp (-10 * M') := by
      rw [show -(rhoLate L1 j / 2) * Lambda3 L1 j = -(rhoLate L1 j * Lambda3 L1 j / 2) by ring,
        hlc_j.2.2.2.1, hM'_c]
      exact hlc_j.2.2.2.2
    have htail_bd : (2 : ℝ) ^ m * (m.factorial : ℝ) * ((m.factorial : ℝ) * exp (-(rhoLate L1 j / 2) * Lambda3 L1 j)) *
        ‖Rfull‖ ≤ exp (-M') := by
      have hconst : (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
          ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
            (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) * 4 ≤ lv.Q := by
        linarith only [hQc3]
      have hq160 : lv.Q ^ (160001 : ℝ) ≤ exp (9 * M') := hQ_rpow_le_exp9 160001 (by norm_num) (by linarith only [hQc5])
      calc (2 : ℝ) ^ m * (m.factorial : ℝ) * ((m.factorial : ℝ) * exp (-(rhoLate L1 j / 2) * Lambda3 L1 j)) * ‖Rfull‖
          = ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * ‖Rfull‖) * exp (-(rhoLate L1 j / 2) * Lambda3 L1 j) := by ring
        _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
            (((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
              (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) *
              (4 * lv.Q ^ (160000 : ℝ)))) * exp (-10 * M') := by gcongr
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 *
            ((1 / √lamlo) * exp (1 + 4 * π) * (2 / π) * (64 * CV) +
              (|Cr| + 1) * (P.hi + 3) + Cpot0 * (16 * M_df + 192 * M_df ^ 2) + 10) * 4) *
            lv.Q ^ (160000 : ℝ) * exp (-10 * M') := by ring
        _ ≤ lv.Q * lv.Q ^ (160000 : ℝ) * exp (-10 * M') := by gcongr
        _ = lv.Q ^ (160001 : ℝ) * exp (-10 * M') := by
            rw [show lv.Q * lv.Q ^ (160000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (160000 : ℝ) by rw [rpow_one],
              ← rpow_add hQ_pos]; norm_num
        _ ≤ exp (9 * M') * exp (-10 * M') := mul_le_mul_of_nonneg_right hq160 (exp_pos _).le
        _ = exp (-M') := by rw [← exp_add]; congr 1; ring
    rw [← hM'_eq]
    refine ⟨htail.1.congr heq_on, fun r hr q hq => ?_⟩
    rw [iteratedFDerivWithin_congr heq_on hq]
    exact (htail.2 r hr q hq).trans htail_bd
  -- 4. `match_bd`: periodization matching error at `s₀`!
  have hmatch_bd : ∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, TeFun ϱ hP m L1 j t0 h ue = ue →
      ‖ue‖ ≤ Re → ue ∈ EarlySym P m L1 j →
      ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E},
        ‖iteratedFDerivWithin ℝ i
            (fun z : ℝ × ℝ => evalPerGraph (ZiFun ϱ m L1 j h ue) ((cf h).lam (cf h).s0 * z.1, z.2) -
              evalEFun L1 j t0 h ue (t0 h) z)
            {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤
          exp (-lv.calM') := by
    intro h hh ue _ hue _ i hi p hp
    have hJ := (h𝒦 h hh).2
    set lam₀ : ℝ := lv.Q ^ (3000 : ℝ)
    have hlam₀_eq : (cf h).lam (cf h).s0 = lam₀ := by
      rw [hJ.rates.lam_s0]; dsimp only [lam₀]; rw [← rpow_natCast]; norm_num
    have hlam₀_ge1 : 1 ≤ lam₀ := one_le_rpow hQ_ge1 (by norm_num)
    have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le one_pos hlam₀_ge1
    set Λ_in : ℝ := lv.L ^ 2 * Lambda1 L1 j
    have hΛ_in_nn : 0 ≤ Λ_in := mul_nonneg (sq_nonneg _) (div_nonneg (rpow_nonneg hQ_pos.le _) hD_pos.le)
    set u₁ := wienerLineTrunc Λ_in (ue ⟨1, zero_le_one, le_rfl⟩)
    have hu₁_supp : HasFreqSupportLine Λ_in u₁ := wienerLineTrunc_hasFreqSupport _ _
    have hu₁_norm : ‖u₁‖ ≤ 1 := by
      have h1 : ‖u₁‖ ≤ Re := (wienerLineTrunc_norm_le _ _).trans ((ContinuousMap.norm_coe_le_norm ue _).trans hue)
      have hRe1 : Re ≤ 1 := by
        dsimp only [Re]; rw [div_le_one (rpow_pos_of_pos hD_pos _)]
        have hq : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (172000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have h3 : 1 / (16 * (M_df + 1)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have h2 : lv.Q ^ (172000 : ℝ) ≤ 1 * lv.D ^ (9 / 10 : ℝ) :=
          hD_big1.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h3) (by positivity))
        linarith only [hq, h2]
      exact h1.trans hRe1
    have hfit : lam₀ * Rb < π * (slowN L1 j : ℝ) := by
      have h1 : 10 * lv.Rb ≤ 2 * π * (slowN L1 j : ℝ) / lam₀ := hsc_j.2.1 lam₀ hlam₀_pos le_rfl
      rw [le_div_iff₀ hlam₀_pos, ← hRb_eq] at h1
      nlinarith only [h1, hRb_pos, hlam₀_pos]
    have hsep : 2 * Λ_in ≤ lam₀ * Lambda2 L1 j / (2 * π) := by
      have hL2' : lv.L ^ 2 ≤ lv.Q := by
        have := hL2 L1 j hL1 hj hL_L2; rwa [rpow_ofNat, one_mul] at this
      have h4π : 4 * π ≤ lv.Q := by linarith only [hQc6]
      unfold Λ_in Lambda1 Lambda2
      rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
      have hDne : lv.D ≠ 0 := hD_pos.ne'
      have hnum : 4 * π * lv.L ^ 2 * lv.Q ^ (60000 : ℝ) ≤ lam₀ * lv.Q ^ (70000 : ℝ) := by
        calc 4 * π * lv.L ^ 2 * lv.Q ^ (60000 : ℝ)
            ≤ lv.Q * lv.Q * lv.Q ^ (60000 : ℝ) := by gcongr
          _ = lv.Q ^ (60002 : ℝ) := by
              rw [show lv.Q * lv.Q * lv.Q ^ (60000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (1 : ℝ) * lv.Q ^ (60000 : ℝ) by rw [rpow_one],
                ← rpow_add hQ_pos, ← rpow_add hQ_pos]; norm_num
          _ ≤ lv.Q ^ (73000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          _ = lam₀ * lv.Q ^ (70000 : ℝ) := by dsimp only [lam₀]; rw [← rpow_add hQ_pos]; norm_num
      calc 2 * (lv.L ^ 2 * (lv.Q ^ (60000 : ℝ) / lv.D)) * (2 * π)
          = (4 * π * lv.L ^ 2 * lv.Q ^ (60000 : ℝ)) / lv.D := by ring
        _ ≤ (lam₀ * lv.Q ^ (70000 : ℝ)) / lv.D := div_le_div_of_nonneg_right hnum hD_pos.le
        _ = lam₀ * (lv.Q ^ (70000 : ℝ) / lv.D) := by ring
    -- Exponential decay `exp (-(α/4) * √Λ₂) ≤ exp (-10 * M')` with `α / 4 ≥ 1`!
    set α : ℝ := (2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ))
    have hα4_ge1 : 1 ≤ α / 4 := by
      dsimp only [α]
      have hRb_ge : Rb * lam₀ ≥ lv.Q ^ (4000 : ℝ) := by
        rw [hRb_val]; dsimp only [lam₀]
        calc lv.Q ^ (4000 : ℝ) = 1 * (lv.Q ^ (1000 : ℝ) * lv.Q ^ (3000 : ℝ)) := by rw [← rpow_add hQ_pos, one_mul]; norm_num
          _ ≤ lv.D * (lv.Q ^ (1000 : ℝ) * lv.Q ^ (3000 : ℝ)) := mul_le_mul_of_nonneg_right hD_ge1 (by positivity)
          _ = lv.D * lv.Q ^ (1000 : ℝ) * lv.Q ^ (3000 : ℝ) := by ring
      have hsq : (2 * exp 1) ^ 2 ≤ Rb * lam₀ / (2 * Cϱ) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 2 * exp 1 * √(2 * Cϱ) ≤ lv.Q := by
          have : 0 ≤ exp 1 * √(2 * Cϱ) := by positivity
          linarith only [hQc2, this]
        have h2 : (2 * exp 1) ^ 2 * (2 * Cϱ) ≤ lv.Q ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h1 2
          rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
        have hq : lv.Q ^ 2 ≤ lv.Q ^ (4000 : ℝ) := by
          rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        linarith only [h2, hq, hRb_ge]
      have hrt : 2 * exp 1 ≤ √(Rb * lam₀ / (2 * Cϱ)) := by
        calc 2 * exp 1 = √((2 * exp 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √(Rb * lam₀ / (2 * Cϱ)) := Real.sqrt_le_sqrt hsq
      have hene : exp 1 ≠ 0 := (exp_pos 1).ne'
      have hmul := mul_le_mul_of_nonneg_left hrt (show 0 ≤ 2 / exp 1 / 4 by positivity)
      have heq : 2 / exp 1 / 4 * (2 * exp 1) = 1 := by field_simp [hene]; ring
      linarith only [hmul, heq]
    have hexp_match : exp (-(α / 4) * √(Lambda2 L1 j)) ≤ exp (-10 * M') := by
      apply exp_le_exp.2
      have hprod : Rb * lam₀ * Lambda2 L1 j = lv.Q ^ (74000 : ℝ) := by
        have hRbL2 : lv.Rb * Lambda2 L1 j = lv.Q ^ (71000 : ℝ) := Rb_mul_Lambda2_eq L1 j
        rw [hRb_eq, show lv.Rb * lam₀ * Lambda2 L1 j = lam₀ * (lv.Rb * Lambda2 L1 j) by ring, hRbL2]
        dsimp only [lam₀]; rw [← rpow_add hQ_pos]; norm_num
      have hα_sqrt : (α / 4) * √(Lambda2 L1 j) = (1 / (2 * exp 1 * √(2 * Cϱ))) * lv.Q ^ (37000 : ℝ) := by
        dsimp only [α]
        rw [show (2 / exp 1) * √(Rb * lam₀ / (2 * Cϱ)) / 4 * √(Lambda2 L1 j) =
          (1 / (2 * exp 1)) * (√(Rb * lam₀ / (2 * Cϱ)) * √(Lambda2 L1 j)) by ring,
          ← Real.sqrt_mul (by positivity),
          show Rb * lam₀ / (2 * Cϱ) * Lambda2 L1 j = (Rb * lam₀ * Lambda2 L1 j) / (2 * Cϱ) by ring,
          hprod, Real.sqrt_div (by positivity)]
        have hrtQ : √(lv.Q ^ (74000 : ℝ)) = lv.Q ^ (37000 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← rpow_mul hQ_pos.le]; norm_num
        rw [hrtQ]; ring
      rw [neg_mul, hα_sqrt, hM'_val]
      have h10 : 10 * (2 * exp 1 * √(2 * Cϱ)) ≤ lv.Q := by linarith only [hQc2]
      have hq : lv.Q ≤ lv.Q ^ (26999 : ℝ) := by
        calc lv.Q = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ lv.Q ^ (26999 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hsplit : lv.Q ^ (37000 : ℝ) = lv.Q ^ (10001 : ℝ) * lv.Q ^ (26999 : ℝ) := by
        rw [← rpow_add hQ_pos]; norm_num
      have hden : 0 < 2 * exp 1 * √(2 * Cϱ) := by positivity
      rw [show -10 * lv.Q ^ (10001 : ℝ) = -(10 * lv.Q ^ (10001 : ℝ)) by ring,
        neg_le_neg_iff, one_div, inv_mul_eq_div, le_div_iff₀ hden, hsplit]
      have hmul := mul_le_mul_of_nonneg_left (h10.trans hq) (rpow_pos_of_pos hQ_pos (10001 : ℝ)).le
      linarith only [hmul]
    set B_tail : ℝ := exp (-M') / ((2 : ℝ) ^ m * (m.factorial : ℝ))
    have hB_nn : 0 ≤ B_tail := by positivity
    have hbound_r : ∀ r ≤ m,
        ((m + 3 : ℝ) * (lam₀ ^ r * ((8 * Cϱ ^ 2 * exp 4 / π) *
          ((Nat.factorial (2 * r) : ℝ) / (α / 4) ^ (2 * r)) *
          ‖u₁‖ * exp (-(α / 4) * √(Lambda2 L1 j))))) ≤ B_tail := fun r hr => by
      dsimp only [B_tail]; rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ m * (m.factorial : ℝ))]
      have hlam_r : lam₀ ^ r ≤ lv.Q ^ (3000 * (m : ℝ)) := by
        calc lam₀ ^ r ≤ lam₀ ^ m := pow_le_pow_right₀ hlam₀_ge1 hr
          _ = lv.Q ^ (3000 * (m : ℝ)) := by dsimp only [lam₀]; rw [← rpow_natCast, ← rpow_mul hQ_pos.le]
      have hfac_r : (Nat.factorial (2 * r) : ℝ) / (α / 4) ^ (2 * r) ≤ (Nat.factorial (2 * m) : ℝ) := by
        refine (div_le_self (by positivity) (one_le_pow₀ hα4_ge1)).trans ?_
        exact_mod_cast Nat.factorial_le (by omega)
      have hconst : (2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) *
          (8 * Cϱ ^ 2 * exp 4 / π) * (Nat.factorial (2 * m) : ℝ) ≤ lv.Q := by linarith only [hQc4]
      have hq_exp : lv.Q ^ (3000 * (m : ℝ) + 1) ≤ exp (9 * M') :=
        hQ_rpow_le_exp9 (3000 * (m : ℝ) + 1) (by positivity) (by linarith only [hQc5])
      calc (m + 3 : ℝ) * (lam₀ ^ r * ((8 * Cϱ ^ 2 * exp 4 / π) *
            ((Nat.factorial (2 * r) : ℝ) / (α / 4) ^ (2 * r)) * ‖u₁‖ * exp (-(α / 4) * √(Lambda2 L1 j)))) *
            ((2 : ℝ) ^ m * (m.factorial : ℝ))
          = ((2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) * (8 * Cϱ ^ 2 * exp 4 / π)) *
            ((Nat.factorial (2 * r) : ℝ) / (α / 4) ^ (2 * r)) * ‖u₁‖ * lam₀ ^ r * exp (-(α / 4) * √(Lambda2 L1 j)) := by ring
        _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) * (8 * Cϱ ^ 2 * exp 4 / π)) *
            (Nat.factorial (2 * m) : ℝ) * 1 * lv.Q ^ (3000 * (m : ℝ)) * exp (-10 * M') := by gcongr
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) * (m + 3 : ℝ) * (8 * Cϱ ^ 2 * exp 4 / π) * (Nat.factorial (2 * m) : ℝ)) *
            lv.Q ^ (3000 * (m : ℝ)) * exp (-10 * M') := by ring
        _ ≤ lv.Q * lv.Q ^ (3000 * (m : ℝ)) * exp (-10 * M') := by gcongr
        _ = lv.Q ^ (3000 * (m : ℝ) + 1) * exp (-10 * M') := by
            rw [show lv.Q * lv.Q ^ (3000 * (m : ℝ)) = lv.Q ^ (3000 * (m : ℝ)) * lv.Q ^ (1 : ℝ) by rw [rpow_one]; ring,
              ← rpow_add hQ_pos]
        _ ≤ exp (9 * M') * exp (-10 * M') := mul_le_mul_of_nonneg_right hq_exp (exp_pos _).le
        _ = exp (-M') := by rw [← exp_add]; congr 1; ring
    have hmb := lateInst_match_bd ϱ hP hCϱ_pos hϱ_gev hRb_pos hlam₀_ge1 hN_pos hρ_pos hfit hΛ_in_nn
      (Lambda2_pos L1 j) hB_nn hu₁_supp hsep hbound_r i hi p (hRb_eq ▸ hp)
    have hfun_eq : (fun z : ℝ × ℝ => evalPerGraph (ZiFun ϱ m L1 j h ue) ((cf h).lam (cf h).s0 * z.1, z.2) -
        evalEFun L1 j t0 h ue (t0 h) z) =
        fun z : ℝ × ℝ => evalPerGraph (perLineToPer ϱ Rb lam₀ hN_pos (rhoLate L1 j) (Lambda2 L1 j) u₁) (lam₀ * z.1, z.2) -
          evalLineGraph u₁ z := funext fun z => by
      rw [hlam₀_eq]
      unfold ZiFun evalEFun
      rw [hRb_slow, div_self hJ.t0_pos.ne', clamp01_eq_self (right_mem_Icc.2 zero_le_one)]
      rfl
    rw [hfun_eq, ← hRb_eq, ← hM'_eq]
    refine hmb.trans_eq ?_
    dsimp only [B_tail]
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ m * (m.factorial : ℝ) ≠ 0)]
  exact ⟨hevalB_lin, hevalB_smul, hevalB_pt, hevalB_cm, hevalB_bd, hevalB_c1, hlate_res, hmatch_bd⟩

/-! ### Section 6: Master `(B5.3)` theorem -/

/-- Master `(B5.3)` theorem: combines `lateInst_op` and `lateInst_eval` into a single threshold
`L₀ ≥ 3`, discharging ALL `(B5.3)` obligations of `SlowB5` for `Cm ≥ 172000`! -/
theorem lateInst_all (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 172000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Rb_ball : ℝ := 4 * lv.Q ^ (171000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Ls_max : ℝ := (|Cr| + 1) * lv.Q ^ (2 : ℝ)
      let M0_b : ℝ := Rb_ball / (4 * Ls_max)
      let LG_b : ℝ := 1 / (2 * Ls_max)
      let Se := EarlySym P m L1 j
      let Sb := LateSym P m L1 j
      let Te := TeFun ϱ hP m L1 j t0
      let Φ := PhiFun ϱ K τ c₁ CV cr Cr lamf L1 j 𝒦 t0 cf
      let evalE := evalEFun (P := P) (m := m) L1 j t0
      let Zi := ZiFun ϱ (P := P) m L1 j
      let Gb := GbFun ϱ hP m L1 j t0 cf
      ((0 : LateSpace P m L1 j) ∈ Sb) ∧
      IsClosed Sb ∧
      (∀ x y, x ∈ Sb → y ∈ Sb → x + y ∈ Sb) ∧
      (∀ (c : ℝ) (x : LateSpace P m L1 j), x ∈ Sb → c • x ∈ Sb) ∧
      (0 < Rb_ball) ∧ (0 ≤ M0_b) ∧ (0 ≤ LG_b) ∧ (0 < Ls_max) ∧
      (∀ h ∈ 𝒦, -(cf h).s0 ≤ Ls_max) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ‖Zi h ue‖ ≤ Rb_ball / 4) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, ‖ue‖ ≤ Re → ue ∈ Se → Zi h ue ∈ Sb) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ‖Gb h σ 0‖ ≤ M0_b) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x y : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → ‖y‖ ≤ Rb_ball →
        ‖Gb h σ x - Gb h σ y‖ ≤ LG_b * ‖x - y‖) ∧
      (∀ h ∈ 𝒦, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
        Gb h σ x ∈ Sb) ∧
      (∀ h ∈ 𝒦, ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
        ContinuousOn (fun σ => Gb h σ (Z (clamp01 σ))) (Icc 0 1)) ∧
      (Ls_max * M0_b ≤ Rb_ball / 4) ∧
      (Ls_max * LG_b ≤ 1 / 2) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        Tendsto un atTop (𝓝 u) → Tendsto (fun n => Zi (hn n) (un n)) atTop (𝓝 (Zi h u))) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j), ‖Z‖ ≤ Rb_ball →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ σ : Icc (0 : ℝ) 1,
          ‖Gb (hn n) σ (Z σ) - Gb h σ (Z σ)‖ ≤ ε) ∧
      (∀ (x y : LateSpace P m L1 j) (p : ℝ × ℝ), evalPerGraph (x + y) p = evalPerGraph x p + evalPerGraph y p) ∧
      (∀ (c : ℝ) (x : LateSpace P m L1 j) (p : ℝ × ℝ), evalPerGraph (c • x) p = c * evalPerGraph x p) ∧
      (∀ p : ℝ × ℝ, ∃ Cp ≥ 0, ∀ x : LateSpace P m L1 j, |evalPerGraph x p| ≤ Cp * ‖x‖) ∧
      (∃ CB > 0, ∀ x : LateSpace P m L1 j, CmLe P m (evalPerGraph x) (CB * ‖x‖)) ∧
      (∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
        PerX (⌈lv.D ^ (6 / 5 : ℝ)⌉₊ : ℝ) (evalPerGraph x) ∧
        OddGraph (evalPerGraph x) ∧
        CmLe P m (evalPerGraph x) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (∀ h ∈ 𝒦, ∀ (Z : C(Icc (0 : ℝ) 1, LateSpace P m L1 j)), ‖Z‖ ≤ Rb_ball →
        (∀ τ' : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
          HasDerivWithinAt (fun t => evalPerGraph (Z (clamp01 t)) p)
            ((-(cf h).s0) * evalPerGraph (Gb h τ' (Z τ')) p) (Icc 0 1) τ') →
        ContDiffOn ℝ 1
          (fun a : ℝ × (ℝ × ℝ) => evalPerGraph (Z (clamp01 ((a.1 - (cf h).s0) / (-(cf h).s0)))) a.2)
          (Icc (cf h).s0 0 ×ˢ (univ ×ˢ P.E))) ∧
      (∀ h ∈ 𝒦, ∀ (s : ℝ), s ∈ Icc (cf h).s0 0 →
        ∀ x : LateSpace P m L1 j, ‖x‖ ≤ Rb_ball → x ∈ Sb →
          CmLe P m (fun p => evalPerGraph (Gb h ((s - (cf h).s0) / (-(cf h).s0)) x) p -
            graphF ϱ (some lv.d) P ((cf h).lam s) ((cf h).Bhat s) (Φ h s) (evalPerGraph x) p)
            (exp (-lv.calM'))) ∧
      (∀ h ∈ 𝒦, ∀ ue : EarlySpace P m, Te h ue = ue → ‖ue‖ ≤ Re → ue ∈ Se →
        ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E},
          ‖iteratedFDerivWithin ℝ i
              (fun z : ℝ × ℝ => evalPerGraph (Zi h ue) ((cf h).lam (cf h).s0 * z.1, z.2) -
                evalE h ue (t0 h) z)
              {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤
            exp (-lv.calM')) := by
  obtain ⟨L1₀, hL1₀, hOp⟩ := lateInst_op ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m
  obtain ⟨L2₀, hL2₀, hEv⟩ := lateInst_eval ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m Cm hCm
  refine ⟨max L1₀ L2₀, hL1₀.trans (le_max_left _ _),
    fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    hOp L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_left _ _).trans hL_ge) hlam_lo hlam_hi h𝒦
  obtain ⟨h20, h21, h22, h23, h24, h25, h26, h27⟩ :=
    hEv L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_right _ _).trans hL_ge) hlam_lo hlam_hi h𝒦 h15
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27⟩

end SQG.Slow
