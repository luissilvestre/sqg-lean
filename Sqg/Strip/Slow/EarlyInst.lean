/-
`sqg.tex`, Section 12 (`s:slow`, lines 2317–2342): concrete instantiation of ALL `(B5.2)`
early-problem obligations of `SlowB5`, plus the weighted-strip regularity theorem
`early_fixed_point_weight` needed by `LateInst.lean` (`match_bd`).

* `EarlySpace P m := C(Icc (0 : ℝ) 1, WienerLine 0 (JetC (m + 2) P.lo P.hi))`
* `EarlySym P m L1 j`: pointwise `IsRealLine ∧ IsOddLine ∧ HasFreqSupportLine (L² Λ₁)`
* `TeFun`: projected Duhamel / Volterra operator `(e:slowintegral)` via `wienerLineDilate0`
* `evalEFun`: physical graph evaluation `evalLineGraph (wienerLineTrunc (L² Λ₁) (u (clamp01 (t / t₀))))`
* `resGraphEFun`: high-frequency projection error `P_{Λ₁} F - F`
* `earlyInst_op`: proves `Se_zero`, `Se_closed`, `Te_zero`, `Te_lip` (`θe = 1/2`), `Te_sym`,
  `Te_cont`, and `W_h` weighted-strip invariance (`early_fixed_point_weight`).
* `earlyInst_eval`: proves `evalE_init`, `evalE_c1` & `evalE_pde` (via the fixed-characteristic
  curve `Ztilde` + `jetCurveParam_c1` + `earlyRHS_eval` + `Kd_graphVel_combo_eq_integral`),
  `evalE_bd`, `small_Q_D`, `resE_cm_bound`, and `evalE_tendsto`.

All results proved with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Slow.EarlyAux
import Sqg.Strip.Slow.FieldInst
import Sqg.Strip.Slow.Contraction

open Real Set MeasureTheory Filter
open Complex (I)
open scoped ContDiff Topology ENNReal FourierTransform

noncomputable section

namespace SQG.Slow

/-! ### 1. Concrete early Banach space, Volterra operator `TeFun`, and physical evaluation -/

/-- Early Banach space `C([0, 1], WienerLine 0 (JetC (m + 2) P.lo P.hi))`. -/
abbrev EarlySpace (P : Profile) (m : ℕ) : Type :=
  C(Icc (0 : ℝ) 1, WienerLine 0 (JetC (m + 2) P.lo P.hi))

/-- Symmetry & frequency-support closed subset `Se_sym` of `EarlySpace P m`. -/
def EarlySym (P : Profile) (m : ℕ) (L1 : ℝ) (j : ℕ) : Set (EarlySpace P m) :=
  {u | ∀ τ : Icc (0 : ℝ) 1,
    IsRealLine (u τ) ∧ IsOddLine (u τ) ∧
      HasFreqSupportLine ((level L1 j).L ^ 2 * Lambda1 L1 j) (u τ)}

open Classical in
/-- Opaque-`Rb`/`d` wrapper around `earlyRHS` at `ρ = 0` to avoid `npowRec` `maxRecDepth` on
`(level L1 j).Rb` and `(level L1 j).d`. -/
def earlyRHSSafe {i : ℕ} {P : Profile} (hP : P.IsStrip) (ϱ : GevreyBump)
    (Rb Λ₀ d Λmax bStar nu : ℝ) (f1 f2 : ℝ × ℝ → ℝ)
    (u : WienerLine 0 (JetC i P.lo P.hi)) : WienerLine 0 (JetC i P.lo P.hi) :=
  if h : 0 < Rb ∧ 0 ≤ Λ₀ ∧ ContinuousOn f1 (sqrSet (2 * Rb)) ∧ ContinuousOn f2 (sqrSet (2 * Rb)) then
    earlyRHS hP le_rfl ϱ h.1 h.2.1 d Λmax bStar nu h.2.2.1 h.2.2.2 u
  else 0

lemma earlyRHSSafe_eq {i : ℕ} {P : Profile} (hP : P.IsStrip) (ϱ : GevreyBump)
    {Rb Λ₀ d Λmax bStar nu : ℝ} {f1 f2 : ℝ × ℝ → ℝ}
    (hRb : 0 < Rb) (hΛ₀ : 0 ≤ Λ₀)
    (hf1 : ContinuousOn f1 (sqrSet (2 * Rb))) (hf2 : ContinuousOn f2 (sqrSet (2 * Rb)))
    (u : WienerLine 0 (JetC i P.lo P.hi)) :
    earlyRHSSafe hP ϱ Rb Λ₀ d Λmax bStar nu f1 f2 u =
      earlyRHS hP le_rfl ϱ hRb hΛ₀ d Λmax bStar nu hf1 hf2 u := by
  classical
  unfold earlyRHSSafe
  have hcond : 0 < Rb ∧ 0 ≤ Λ₀ ∧ ContinuousOn f1 (sqrSet (2 * Rb)) ∧ ContinuousOn f2 (sqrSet (2 * Rb)) :=
    ⟨hRb, hΛ₀, hf1, hf2⟩
  exact dite_eq_left hcond

/-- Real-`rpow` copy of `(level L1 j).Rb` so `whnf`/`isDefEq` never unfolds `Nat.pow 1000`. -/
def slowRb (L1 : ℝ) (j : ℕ) : ℝ := Params.D L1 j * Params.Q L1 j ^ (1000 : ℝ)

/-- Real-`rpow` copy of `(level L1 j).d` so `whnf`/`isDefEq` never unfolds `Nat.pow 10000`. -/
def slowD (L1 : ℝ) (j : ℕ) : ℝ := Params.D L1 j / (100 * Params.Q L1 j ^ (10000 : ℝ))

lemma slowRb_eq (L1 : ℝ) (j : ℕ) : slowRb L1 j = (level L1 j).Rb := by
  unfold slowRb Level.Rb Level.D Params.D level
  dsimp only
  rw [← rpow_natCast]; norm_num

lemma slowD_eq (L1 : ℝ) (j : ℕ) : slowD L1 j = (level L1 j).d := by
  unfold slowD Level.d Level.calM Level.D Params.D level
  dsimp only
  rw [← rpow_natCast]; norm_num

/-- Projected early RHS at normalized time `σ ∈ [0, 1]`, before dilation. -/
def earlyProjRHS (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (σ : ℝ) :
    WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
  let lv := level L1 j
  let t := σ * t0 h
  wienerLineTrunc (Lambda1 L1 j)
    (earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) (lv.L ^ 2 * Lambda1 L1 j)
      (Frame.bStar h.M h.F t) (lv.nu h.F t)
      (fun q => (h.V0 t q).1) (fun q => (h.V0 t q).2) (u (clamp01 σ)))

/-- Dilated Duhamel integrand `t₀ • D_{g(τ t₀)² / g(σ t₀)²} (P_{Λ₁} RHS(σ t₀, u σ))`. -/
def earlyIntegrand (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (τ σ : ℝ) :
    WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
  (t0 h) • wienerLineDilate0 (Frame.g h.F (τ * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
    (earlyProjRHS ϱ hP m L1 j t0 h u σ)

/-- Raw Volterra map `τ ↦ ∫ σ in 0..τ, earlyIntegrand ... τ σ`. -/
def TeRaw (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (τ : Icc (0 : ℝ) 1) :
    WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
  ∫ σ in (0 : ℝ)..(τ : ℝ), earlyIntegrand ϱ hP m L1 j t0 h u τ σ

open Classical in
/-- Concrete Volterra operator `TeFun : StripInput → EarlySpace P m → EarlySpace P m`. -/
def TeFun (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) : EarlySpace P m :=
  if hc : Continuous (TeRaw ϱ hP m L1 j t0 h u) then ⟨TeRaw ϱ hP m L1 j t0 h u, hc⟩ else 0

lemma TeFun_apply {ϱ : GevreyBump} {P : Profile} {hP : P.IsStrip} {m : ℕ} {L1 : ℝ} {j : ℕ}
    {t0 : StripInput → ℝ} {h : StripInput} {u : EarlySpace P m}
    (hc : Continuous (TeRaw ϱ hP m L1 j t0 h u)) (τ : Icc (0 : ℝ) 1) :
    TeFun ϱ hP m L1 j t0 h u τ = TeRaw ϱ hP m L1 j t0 h u τ := by
  classical
  unfold TeFun; rw [dite_eq_left hc]; rfl

/-- Physical graph evaluation for `EarlySpace P m`, band-limited to `L² Λ₁` so `evalEFun` is
unconditionally `C^m`-bounded on all of `EarlySpace P m` (and coincides with `evalLineGraph (u τ)`
on `EarlySym`). -/
def evalEFun {P : Profile} {m : ℕ} (L1 : ℝ) (j : ℕ) (t0 : StripInput → ℝ)
    (h : StripInput) (u : EarlySpace P m) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  evalLineGraph (wienerLineTrunc ((level L1 j).L ^ 2 * Lambda1 L1 j) (u (clamp01 (t / t0 h)))) p

/-- High-frequency graph projection error `P_{Λ₁} F - F` evaluated in physical space. -/
def resGraphEFun (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  let lv := level L1 j
  let rhs := earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) (lv.L ^ 2 * Lambda1 L1 j)
    (Frame.bStar h.M h.F t) (lv.nu h.F t)
    (fun q => (h.V0 t q).1) (fun q => (h.V0 t q).2) (u (clamp01 (t / t0 h)))
  evalLineGraph (wienerLineTrunc (Lambda1 L1 j) rhs) p - evalLineGraph rhs p

/-! ### 2. Continuity & elementary bounds for `earlyProjRHS`, `earlyIntegrand`, and `TeRaw` -/

private lemma contOn_comp_pair {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ]
    {F : β × γ → δ} {g : α → β} {h : α → γ} {s : Set α} {t : Set (β × γ)}
    (hF : ContinuousOn F t) (hg : ContinuousOn g s) (hh : ContinuousOn h s)
    (hm : ∀ x ∈ s, (g x, h x) ∈ t) :
    ContinuousOn (fun x => F (g x, h x)) s :=
  hF.comp (hg.prodMk hh) hm

private lemma contOn_slice_snd {X : Type*} [TopologicalSpace X]
    {K : ℝ × ℝ → X} (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    ContinuousOn (fun σ => K (τ, σ)) s :=
  hK.comp (continuousOn_const.prodMk continuousOn_id) fun _σ hσ => ⟨hτ, hs hσ⟩

private lemma continuous_volterra_of_continuousOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {K : ℝ × ℝ → X} (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)) :
    Continuous (fun τ : Icc (0 : ℝ) 1 => ∫ σ in (0 : ℝ)..(τ : ℝ), K (τ, σ)) := by
  have hK_uc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK
  obtain ⟨p₀, _, hK_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)) hK.norm
  set M : ℝ := ‖K p₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hK_bd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖K p‖ ≤ M := fun p hp =>
    (hK_max hp).trans (by linarith only [])
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1 hK_uc (ε / 2) (by positivity)
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (by positivity), fun τ hdist => ?_⟩
  have hτ_dist : |(τ : ℝ) - (τ₀ : ℝ)| < min δ₁ (ε / (2 * M)) := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  have hInt_τ0 : IntervalIntegrable (fun σ => K (τ, σ)) volume 0 τ₀ :=
    (contOn_slice_snd hK τ.2 (Icc_subset_Icc_right τ₀.2.2)).intervalIntegrable_of_Icc τ₀.2.1
  have hInt_00 : IntervalIntegrable (fun σ => K (τ₀, σ)) volume 0 τ₀ :=
    (contOn_slice_snd hK τ₀.2 (Icc_subset_Icc_right τ₀.2.2)).intervalIntegrable_of_Icc τ₀.2.1
  have hInt_tail : IntervalIntegrable (fun σ => K (τ, σ)) volume τ₀ τ :=
    (contOn_slice_snd hK τ.2 (uIcc_subset_Icc τ₀.2 τ.2)).intervalIntegrable
  have hsplit : (∫ σ in (0 : ℝ)..(τ : ℝ), K (τ, σ)) - (∫ σ in (0 : ℝ)..(τ₀ : ℝ), K (τ₀, σ)) =
      (∫ σ in (0 : ℝ)..(τ₀ : ℝ), (K (τ, σ) - K (τ₀, σ))) + ∫ σ in (τ₀ : ℝ)..(τ : ℝ), K (τ, σ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt_τ0 hInt_tail,
      intervalIntegral.integral_sub hInt_τ0 hInt_00]
    abel
  rw [dist_eq_norm, hsplit]
  have hpart1 : ‖∫ σ in (0 : ℝ)..(τ₀ : ℝ), (K (τ, σ) - K (τ₀, σ))‖ ≤ (ε / 2) * (τ₀ : ℝ) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ₀ : ℝ)) (C := ε / 2)
      (f := fun σ => K (τ, σ) - K (τ₀, σ)) (fun σ hσ => by
        rw [Set.uIoc_of_le τ₀.2.1] at hσ
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans τ₀.2.2⟩
        have hd_p : dist ((τ : ℝ), σ) ((τ₀ : ℝ), σ) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
          simpa [Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)
        simpa [dist_eq_norm] using (huc _ ⟨τ.2, hσ1⟩ _ ⟨τ₀.2, hσ1⟩ hd_p).le)
    simpa [sub_zero, abs_of_nonneg τ₀.2.1] using hb
  have hpart1' : ‖∫ σ in (0 : ℝ)..(τ₀ : ℝ), (K (τ, σ) - K (τ₀, σ))‖ ≤ ε / 2 :=
    hpart1.trans (mul_le_of_le_one_right (by positivity) τ₀.2.2)
  have hpart2 : ‖∫ σ in (τ₀ : ℝ)..(τ : ℝ), K (τ, σ)‖ < ε / 2 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (τ₀ : ℝ)) (b := (τ : ℝ)) (C := M)
      (f := fun σ => K (τ, σ)) (fun _σ hσ =>
        hK_bd _ ⟨τ.2, uIcc_subset_Icc τ₀.2 τ.2 (Set.uIoc_subset_uIcc hσ)⟩)
    have hlt : M * |(τ : ℝ) - (τ₀ : ℝ)| < M * (ε / (2 * M)) :=
      mul_lt_mul_of_pos_left (hτ_dist.trans_le (min_le_right _ _)) hM_pos
    have heq : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    exact hb.trans_lt (heq ▸ hlt)
  exact (norm_add_le _ _).trans_lt (by linarith only [hpart1', hpart2])

private lemma clamp01_continuous : Continuous clamp01 := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma continuousOn_entry' {F : ℝ → Mat2} {s : Set ℝ}
    (hF : ContinuousOn F s) (a b : Fin 2) : ContinuousOn (fun t => F t a b) s :=
  (continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hF)

private lemma frame_early_cont {K : OldConsts} {τ : ℝ} {lv : Level} {h : StripInput}
    (hold : OldHyp K τ lv h.M h.F h.b0) :
    ContinuousOn (Frame.g h.F) (Icc 0 lv.T) ∧
    ContinuousOn (Frame.chi h.M h.F) (Icc 0 lv.T) ∧
    ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T) ∧
    ContinuousOn (lv.nu h.F) (Icc 0 lv.T) := by
  have hF : ContinuousOn h.F (Icc 0 lv.T) :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => fun _ ht => (hold.flow.entry ht a b).continuousWithinAt
  have hg : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) :=
    (((continuousOn_entry' hF 0 0).pow 2).add ((continuousOn_entry' hF 1 0).pow 2)).sqrt
  have hg_ne : ∀ t ∈ Icc 0 lv.T, Frame.g h.F t ≠ 0 := fun t ht => (hold.flow.g_pos hold.trace ht).ne'
  have he0 : ContinuousOn (fun t => Frame.e h.F t 0) (Icc 0 lv.T) :=
    (continuousOn_entry' hF 0 0).div hg hg_ne
  have he1 : ContinuousOn (fun t => Frame.e h.F t 1) (Icc 0 lv.T) :=
    (continuousOn_entry' hF 1 0).div hg hg_ne
  have hM00 := continuousOn_entry' hold.cont 0 0
  have hM01 := continuousOn_entry' hold.cont 0 1
  have hM10 := continuousOn_entry' hold.cont 1 0
  have hM11 := continuousOn_entry' hold.cont 1 1
  have hchi : ContinuousOn (Frame.chi h.M h.F) (Icc 0 lv.T) := by
    have heq : Frame.chi h.M h.F = fun t =>
        Frame.e h.F t 0 * (h.M t 0 0 * Frame.e h.F t 0 + h.M t 0 1 * Frame.e h.F t 1) +
        Frame.e h.F t 1 * (h.M t 1 0 * Frame.e h.F t 0 + h.M t 1 1 * Frame.e h.F t 1) := by
      ext t; simp [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [heq]
    exact (he0.mul ((hM00.mul he0).add (hM01.mul he1))).add (he1.mul ((hM10.mul he0).add (hM11.mul he1)))
  have hbStar : ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T) := by
    have heq : Frame.bStar h.M h.F = fun t =>
        (Frame.e h.F t 0 * (h.M t 0 0 * (-Frame.e h.F t 1) + h.M t 0 1 * Frame.e h.F t 0) +
         Frame.e h.F t 1 * (h.M t 1 0 * (-Frame.e h.F t 1) + h.M t 1 1 * Frame.e h.F t 0)) +
        ((-Frame.e h.F t 1) * (h.M t 0 0 * Frame.e h.F t 0 + h.M t 0 1 * Frame.e h.F t 1) +
         Frame.e h.F t 0 * (h.M t 1 0 * Frame.e h.F t 0 + h.M t 1 1 * Frame.e h.F t 1)) := by
      ext t; simp [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [heq]
    exact ((he0.mul ((hM00.mul he1.neg).add (hM01.mul he0))).add (he1.mul ((hM10.mul he1.neg).add (hM11.mul he0)))).add
      ((he1.neg.mul ((hM00.mul he0).add (hM01.mul he1))).add (he0.mul ((hM10.mul he0).add (hM11.mul he1))))
  have hnu : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
    (continuousOn_const.mul hg).div_const (lv.R h.F)
  exact ⟨hg, hchi, hbStar, hnu⟩

/-- Continuity of `σ ↦ earlyProjRHS ... h u σ` on `Icc 0 1`, and joint continuity of
`earlyIntegrand` on `Icc 0 1 ×ˢ Icc 0 1`, hence continuity of `TeRaw ... h u` on `Icc (0 : ℝ) 1`! -/
private lemma earlyIntegrand_and_TeRaw_continuous
    (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j m : ℕ}
    {t0 : StripInput → ℝ} {cf : Coeffs} {h : StripInput} {u : EarlySpace P m} {R : ℝ}
    (_hL1 : 1 ≤ L1) (hCV : 0 < CV)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) cf)
    {Rb d : ℝ} (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hRb_pos : 0 < Rb) (hd1 : 1 ≤ d)
    (hR_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi ((level L1 j).L ^ 2 * Lambda1 L1 j) 1 * R ≤ 1 / 2)
    (hu : ‖u‖ ≤ R) :
    ContinuousOn (earlyProjRHS ϱ hP m L1 j t0 h u) (Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ => earlyIntegrand ϱ hP m L1 j t0 h u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) ∧
    Continuous (TeRaw ϱ hP m L1 j t0 h u) := by
  set lv := level L1 j
  set Λmax := lv.L ^ 2 * Lambda1 L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛmax_nn : 0 ≤ Λmax := by
    have : 0 ≤ Lambda1 L1 j := div_nonneg (rpow_nonneg hQ_pos.le _) hD_pos.le
    positivity
  have hR_nn : 0 ≤ R := (norm_nonneg u).trans hu
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  obtain ⟨hg_cont, _, hb_cont, hnu_cont⟩ := frame_early_cont hadm.old
  have hmapT : MapsTo (fun σ : ℝ => σ * t0 h) (Icc 0 1) (Icc 0 lv.T) := fun σ hσ =>
    ⟨mul_nonneg hσ.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hσ.2).trans hJ.t0_lt.le⟩
  have hmul_cont : Continuous (fun σ : ℝ => σ * t0 h) := continuous_id.mul continuous_const
  -- Continuity of `σ ↦ earlyRHSSafe ... (u (clamp01 σ))` on `Icc 0 1`
  have hrhs_cont : ContinuousOn (fun σ : ℝ =>
      earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
        (fun q => (h.V0 (σ * t0 h) q).1) (fun q => (h.V0 (σ * t0 h) q).2) (u (clamp01 σ))) (Icc 0 1) := by
    intro σ₀ hσ₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set t₀ := σ₀ * t0 h
    have ht₀T : t₀ ∈ Icc 0 lv.T := hmapT hσ₀
    have hc₀ := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) ht₀T
    -- Uniform `L_u` bound for `earlyRHS_lip` at `σ₀`
    set Fbox := 64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV)
    have hFbox_nn : 0 ≤ Fbox := by positivity
    have hf1_box := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hc₀.2.2.2.1
    have hf2_box := cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hc₀.2.2.2.2
    set Lu : ℝ := |Frame.bStar h.M h.F t₀| * ((P.hi + 1) + 2 * R) * (2 * π * Λmax) +
      |lv.nu h.F t₀| * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
        (16 * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 +
          192 * (diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * R) * (2 * π * Λmax) +
      (2 * π * Lambda0 L1 j) * exp (0 * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + R)) * Fbox +
      exp (0 * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + R)) * Fbox * (2 * π * Λmax) * (1 + 2 * π * Lambda0 L1 j * R)
    have hLu_nn : 0 ≤ Lu := by
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      have hM := (diffLineFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1).le
      positivity
    set Kb : ℝ := ((P.hi + 1) + R) * (2 * π * Λmax * R)
    set Knu : ℝ := 16 * ((1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi) * (1 + log d)) *
      diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * (2 * π * Λmax * R)
    set KV : ℝ := exp (2 * π * Lambda0 L1 j * (1 + R)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) *
      (1 + 2 * π * Λmax * R)
    have hKb_nn : 0 ≤ Kb := by positivity
    have hKnu_nn : 0 ≤ Knu := by
      have hlog : 0 ≤ log d := Real.log_nonneg hd1
      have hM := (diffLineFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1).le
      positivity
    have hKV_nn : 0 ≤ KV := by positivity
    -- Continuity moduli for `u ∘ clamp01`, `bStar`, `nu`, `V0`
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 (u.continuous.comp clamp01_continuous).continuousAt
      (ε / (4 * (Lu + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hb_cont.comp hmul_cont.continuousOn hmapT σ₀ hσ₀)
      (ε / (4 * (Kb + 1))) (by positivity)
    obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.1 (hnu_cont.comp hmul_cont.continuousOn hmapT σ₀ hσ₀)
      (ε / (4 * (Knu + 1))) (by positivity)
    obtain ⟨δV, hδV, hV⟩ := hadm.V0.cont 0 t₀ ht₀T (ε / (4 * (KV + 1))) (by positivity)
    refine ⟨min δ₁ (min δ₂ (min δ₃ (δV / t0 h))), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (div_pos hδV hJ.t0_pos))),
      fun σ hσ hd => ?_⟩
    set t := σ * t0 h
    have htT : t ∈ Icc 0 lv.T := hmapT hσ
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    have hu_le : ‖u (clamp01 σ)‖ ≤ R := (ContinuousMap.norm_coe_le_norm u _).trans hu
    have hu₀_le : ‖u (clamp01 σ₀)‖ ≤ R := (ContinuousMap.norm_coe_le_norm u _).trans hu
    have hdist1 : dist σ σ₀ < δ₁ := hd.trans_le (min_le_left _ _)
    have hd2 : dist σ σ₀ < δ₂ := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd3 : dist σ σ₀ < δ₃ := hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd4 : |t - t₀| < δV := by
      have h4 : |σ - σ₀| < δV / t0 h := by
        simpa [Real.dist_eq] using hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      calc |t - t₀| = |σ - σ₀| * t0 h := by rw [show t - t₀ = (σ - σ₀) * t0 h by ring, abs_mul, abs_of_pos hJ.t0_pos]
        _ < (δV / t0 h) * t0 h := mul_lt_mul_of_pos_right h4 hJ.t0_pos
        _ = δV := div_mul_cancel₀ _ hJ.t0_pos.ne'
    have hVsup : ∀ q ∈ sqrSet (2 * Rb), |(h.V0 t q).1 - (h.V0 t₀ q).1| ≤ ε / (4 * (KV + 1)) ∧
        |(h.V0 t q).2 - (h.V0 t₀ q).2| ≤ ε / (4 * (KV + 1)) := fun q hq => by
      have hb := hV t htT hd4 q (hRb_eq ▸ hq)
      have hv := ContinuousMultilinearMap.le_opNorm
        (iteratedFDerivWithin ℝ 0 (h.V0 t) (sqr (2 * lv.Rb)) q -
          iteratedFDerivWithin ℝ 0 (h.V0 t₀) (sqr (2 * lv.Rb)) q) Fin.elim0
      simp only [Fin.prod_univ_zero, mul_one, sub_apply, iteratedFDerivWithin_zero_apply] at hv
      have hmax := hv.trans hb
      rw [Prod.norm_def, max_le_iff] at hmax
      exact ⟨by simpa [Real.norm_eq_abs] using hmax.1, by simpa [Real.norm_eq_abs] using hmax.2⟩
    have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
    have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
    rw [dist_eq_norm, hRb_slow, hd_slow,
      earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn,
      earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc₀.1.1.continuousOn hc₀.1.2.continuousOn]
    -- Triangle inequality via `(t, u σ) → (t₀, u σ) → (t₀, u σ₀)`
    set R1 := earlyRHS hP le_rfl ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F t) (lv.nu h.F t)
      hc.1.1.continuousOn hc.1.2.continuousOn (u (clamp01 σ))
    set Rmid := earlyRHS hP le_rfl ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F t₀) (lv.nu h.F t₀)
      hc₀.1.1.continuousOn hc₀.1.2.continuousOn (u (clamp01 σ))
    set R2 := earlyRHS hP le_rfl ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F t₀) (lv.nu h.F t₀)
      hc₀.1.1.continuousOn hc₀.1.2.continuousOn (u (clamp01 σ₀))
    have htri : R1 - R2 = (R1 - Rmid) + (Rmid - R2) := by abel
    rw [htri]
    have hpart1 : ‖R1 - Rmid‖ ≤ (3 / 4) * ε := by
      have hp := earlyRHS_sub_params (by omega) hP ϱ hRb_pos hΛ₀_pos.le hCp_nn hCp
        (b₁ := Frame.bStar h.M h.F t) (b₂ := Frame.bStar h.M h.F t₀)
        (ν₁ := lv.nu h.F t) (ν₂ := lv.nu h.F t₀) hd1 hΛmax_nn
        (by positivity) (by positivity) hc.1.1.continuousOn hc₀.1.1.continuousOn
        hc.1.2.continuousOn hc₀.1.2.continuousOn
        (fun q hq => (hVsup q hq).1) (fun q hq => (hVsup q hq).2) hR_pot hu_le
      have hb_d : |Frame.bStar h.M h.F t - Frame.bStar h.M h.F t₀| ≤ ε / (4 * (Kb + 1)) := by
        simpa [Real.dist_eq] using (h2 hσ hd2).le
      have hnu_d : |lv.nu h.F t - lv.nu h.F t₀| ≤ ε / (4 * (Knu + 1)) := by
        simpa [Real.dist_eq] using (h3 hσ hd3).le
      have ht1 : |Frame.bStar h.M h.F t - Frame.bStar h.M h.F t₀| * Kb ≤ ε / 4 := by
        calc _ ≤ (ε / (4 * (Kb + 1))) * (Kb + 1) := mul_le_mul hb_d (by linarith only []) hKb_nn (by positivity)
          _ = ε / 4 := by field_simp [show Kb + 1 ≠ 0 by positivity]
      have ht2 : |lv.nu h.F t - lv.nu h.F t₀| * Knu ≤ ε / 4 := by
        calc _ ≤ (ε / (4 * (Knu + 1))) * (Knu + 1) := mul_le_mul hnu_d (by linarith only []) hKnu_nn (by positivity)
          _ = ε / 4 := by field_simp [show Knu + 1 ≠ 0 by positivity]
      have ht3 : exp (2 * π * Lambda0 L1 j * (1 + R)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) *
          (ε / (4 * (KV + 1)) + ε / (4 * (KV + 1)) * (2 * π * Λmax * R)) ≤ ε / 4 := by
        have heq : exp (2 * π * Lambda0 L1 j * (1 + R)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) *
            (ε / (4 * (KV + 1)) + ε / (4 * (KV + 1)) * (2 * π * Λmax * R)) = KV * (ε / (4 * (KV + 1))) := by
          dsimp only [KV]; ring
        rw [heq]
        calc KV * (ε / (4 * (KV + 1))) ≤ (KV + 1) * (ε / (4 * (KV + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
          _ = ε / 4 := by field_simp [show KV + 1 ≠ 0 by positivity]
      refine hp.trans ?_
      change |Frame.bStar h.M h.F t - Frame.bStar h.M h.F t₀| * Kb + |lv.nu h.F t - lv.nu h.F t₀| * Knu + _ ≤ _
      linarith only [ht1, ht2, ht3]
    have hpart2 : ‖Rmid - R2‖ < ε / 4 := by
      have hl := earlyRHS_lip (by omega) hP le_rfl ϱ hRb_pos hΛ₀_pos.le hCp_nn hCp
        (bStar := Frame.bStar h.M h.F t₀) (nu := lv.nu h.F t₀) hd1 hΛmax_nn hFbox_nn
        hc₀.1.1.continuousOn hc₀.1.2.continuousOn hf1_box hf2_box hR_pot hu_le hu₀_le
      have hu_d : ‖u (clamp01 σ) - u (clamp01 σ₀)‖ < ε / (4 * (Lu + 1)) := by
        simpa [dist_eq_norm] using h1 hdist1
      refine hl.trans_lt ?_
      calc Lu * ‖u (clamp01 σ) - u (clamp01 σ₀)‖
          ≤ (Lu + 1) * ‖u (clamp01 σ) - u (clamp01 σ₀)‖ := mul_le_mul_of_nonneg_right (by linarith only []) (norm_nonneg _)
        _ < (Lu + 1) * (ε / (4 * (Lu + 1))) := mul_lt_mul_of_pos_left hu_d (by positivity)
        _ = ε / 4 := by field_simp [show Lu + 1 ≠ 0 by positivity]
    exact (norm_add_le _ _).trans_lt (by linarith only [hpart1, hpart2])
  have hproj_cont : ContinuousOn (earlyProjRHS ϱ hP m L1 j t0 h u) (Icc 0 1) :=
    (wienerLineTrunc_continuous (Lambda1 L1 j)).comp_continuousOn hrhs_cont
  -- Joint continuity of `earlyIntegrand` on `Icc 0 1 ×ˢ Icc 0 1`
  have hint_cont : ContinuousOn (fun p : ℝ × ℝ => earlyIntegrand ϱ hP m L1 j t0 h u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hg1 : ContinuousOn (fun p : ℝ × ℝ => Frame.g h.F (p.1 * t0 h) ^ 2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hg_cont.comp (continuous_fst.mul continuous_const).continuousOn fun p (hp : p ∈ Icc 0 1 ×ˢ Icc 0 1) => hmapT hp.1).pow 2
    have hg2 : ContinuousOn (fun p : ℝ × ℝ => Frame.g h.F (p.2 * t0 h) ^ 2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hg_cont.comp (continuous_snd.mul continuous_const).continuousOn fun p (hp : p ∈ Icc 0 1 ×ˢ Icc 0 1) => hmapT hp.2).pow 2
    have hγ_cont : ContinuousOn (fun p : ℝ × ℝ => Frame.g h.F (p.1 * t0 h) ^ 2 / Frame.g h.F (p.2 * t0 h) ^ 2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      hg1.div hg2 fun p hp => (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace (hmapT hp.2))).ne'
    have hpair_maps : MapsTo (fun p : ℝ × ℝ =>
        (Frame.g h.F (p.1 * t0 h) ^ 2 / Frame.g h.F (p.2 * t0 h) ^ 2, earlyProjRHS ϱ hP m L1 j t0 h u p.2))
        (Icc 0 1 ×ˢ Icc 0 1) (Ioi 0 ×ˢ univ) := fun p hp =>
      ⟨div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace (hmapT hp.1)))
        (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace (hmapT hp.2))), trivial⟩
    have hproj_snd : ContinuousOn (fun p : ℝ × ℝ => earlyProjRHS ϱ hP m L1 j t0 h u p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      hproj_cont.comp continuousOn_snd fun p hp => hp.2
    have hdil_cont : ContinuousOn (fun p : ℝ × ℝ =>
        wienerLineDilate0 (Frame.g h.F (p.1 * t0 h) ^ 2 / Frame.g h.F (p.2 * t0 h) ^ 2)
          (earlyProjRHS ϱ hP m L1 j t0 h u p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      contOn_comp_pair wienerLineDilate0_continuousOn hγ_cont hproj_snd hpair_maps
    exact (continuousOn_const (c := t0 h)).smul hdil_cont
  -- Continuity of `TeRaw` on `Icc (0 : ℝ) 1` via uniform continuity of `earlyIntegrand` on `[0,1]²`
  have hTe_cont : Continuous (TeRaw ϱ hP m L1 j t0 h u) :=
    continuous_volterra_of_continuousOn hint_cont
  exact ⟨hproj_cont, hint_cont, hTe_cont⟩

/-! ### 3. Part 1 of `(B5.2)`: Operator contraction, continuity & `W_h` weighted-strip invariance -/

/-- Continuity of `TeFun` in `h ∈ 𝒦` along convergent sequences `hn → h`. -/
private lemma earlyInst_Te_cont (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j m : ℕ}
    {𝒦 : Set StripInput} {t0 : StripInput → ℝ} {cf : StripInput → Coeffs}
    {Rb d C_p : ℝ}
    (hτ : 0 < τ) (hCV : 0 < CV) (hL1 : 1 ≤ L1) (hlamf_pos : 0 < lamf)
    (h𝒦 : ∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h))
    (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hRb_pos : 0 < Rb) (hd_ge1 : 1 ≤ d)
    (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Icc (-2 * P.hi) (2 * P.hi), ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C_p)
    (hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi ((level L1 j).L ^ 2 * Lambda1 L1 j) 1 *
      ((level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ)) ≤ 1 / 2)
    (hn : ℕ → StripInput) (h : StripInput)
    (hhn : ∀ n, hn n ∈ 𝒦) (hh : h ∈ 𝒦) (hconv : StripInput.Tendsto (level L1 j) τ hn h)
    (u : EarlySpace P m) (hu : ‖u‖ ≤ (level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ)) :
    Tendsto (fun n => TeFun ϱ hP m L1 j t0 (hn n) u) atTop (𝓝 (TeFun ϱ hP m L1 j t0 h u)) := by
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Λmax : ℝ := lv.L ^ 2 * Lambda1 L1 j
  set Cpot0 : ℝ := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi)
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hRe_pos : 0 < Re := by positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₁_pos : 0 < Lambda1 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛmax_nn : 0 ≤ Λmax := by positivity
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hCpot0_nn : 0 ≤ Cpot0 := by positivity
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  obtain ⟨hadm, hJ⟩ := h𝒦 h hh
  obtain ⟨ht0_tend, _, _⟩ := joint_continuous lv (lt_of_lt_of_le zero_lt_one level_H_ge_one)
    lamf τ cr Cr hlamf_pos hτ K hn h (fun n => t0 (hn n)) (t0 h) (fun n => cf (hn n)) (cf h)
    (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old
    (fun n => (h𝒦 (hn n) (hhn n)).2) hJ hconv
  obtain ⟨hg_unif, hb_unif, _, hnu_unif, _⟩ :=
    frame_unif_tendsto hL1 (fun n => (h𝒦 (hn n) (hhn n)).1.old) hadm.old hconv
  obtain ⟨hg_cont, _, hb_cont, hnu_cont⟩ := frame_early_cont hadm.old
  have hcu := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
  -- Uniform convergence of `σ * t0 (hn n) → σ * t0 h` on `Icc 0 1`
  have ht_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1, |σ * t0 (hn n) - σ * t0 h| ≤ δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht0_tend δ hδ
    refine ⟨N, fun n hn' σ hσ => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ.2).trans (by simpa [Real.dist_eq] using (hN n hn').le)
  -- Uniform convergence of `earlyProjRHS ... (hn n) u σ → earlyProjRHS ... h u σ` on `Icc 0 1`
  have hproj_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖earlyProjRHS ϱ hP m L1 j t0 (hn n) u σ - earlyProjRHS ϱ hP m L1 j t0 h u σ‖ ≤ δ := by
    intro δ hδ
    set Kb : ℝ := ((P.hi + 1) + Re) * (2 * π * Λmax * Re)
    set Knu : ℝ := 16 * (Cpot0 * (1 + log d)) * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * (2 * π * Λmax * Re)
    set KV : ℝ := exp (2 * π * Lambda0 L1 j * (1 + Re)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) * (1 + 2 * π * Λmax * Re)
    have hKb_nn : 0 ≤ Kb := by positivity
    have hKnu_nn : 0 ≤ Knu := by
      have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
      have hM := (diffLineFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1).le
      positivity
    have hKV_nn : 0 ≤ KV := by positivity
    have hmap_n : ∀ n, ∀ σ ∈ Icc (0 : ℝ) 1, σ * t0 (hn n) ∈ Icc 0 lv.T := fun n σ hσ =>
      ⟨mul_nonneg hσ.1 (h𝒦 (hn n) (hhn n)).2.t0_pos.le,
        (mul_le_of_le_one_left (h𝒦 (hn n) (hhn n)).2.t0_pos.le hσ.2).trans (h𝒦 (hn n) (hhn n)).2.t0_lt.le⟩
    have hmap_h : ∀ σ ∈ Icc (0 : ℝ) 1, σ * t0 h ∈ Icc 0 lv.T := fun σ hσ =>
      ⟨mul_nonneg hσ.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hσ.2).trans hJ.t0_lt.le⟩
    -- Uniform `bStar`, `nu`, `V0` convergence along `σ * t0 (hn n) → σ * t0 h`
    have hcomp_unif : ∀ {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}, ContinuousOn f (Icc 0 lv.T) →
        (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |fn n t - f t| ≤ ε) →
        ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1, |fn n (σ * t0 (hn n)) - f (σ * t0 h)| ≤ ε := by
      intro fn f hf hfn ε hε
      obtain ⟨δt, hδt, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf)
        (ε / 2) (by positivity)
      obtain ⟨N1, hN1⟩ := hfn (ε / 2) (by positivity)
      obtain ⟨N2, hN2⟩ := ht_unif (δt / 2) (by positivity)
      refine ⟨max N1 N2, fun n hn' σ hσ => ?_⟩
      have h1 := hN1 n ((le_max_left _ _).trans hn') _ (hmap_n n σ hσ)
      have h2 : |f (σ * t0 (hn n)) - f (σ * t0 h)| < ε / 2 := by
        have hd := hN2 n ((le_max_right _ _).trans hn') σ hσ
        simpa [Real.dist_eq] using huc _ (hmap_n n σ hσ) _ (hmap_h σ hσ) (by rw [Real.dist_eq]; linarith only [hd, hδt])
      calc |fn n (σ * t0 (hn n)) - f (σ * t0 h)|
          = |(fn n (σ * t0 (hn n)) - f (σ * t0 (hn n))) + (f (σ * t0 (hn n)) - f (σ * t0 h))| := by ring_nf
        _ ≤ |fn n (σ * t0 (hn n)) - f (σ * t0 (hn n))| + |f (σ * t0 (hn n)) - f (σ * t0 h)| := abs_add_le _ _
        _ ≤ ε := by linarith only [h1, h2]
    obtain ⟨Nb, hNb⟩ := hcomp_unif (fn := fun n t => Frame.bStar (hn n).M (hn n).F t)
      hb_cont hb_unif (δ / (3 * (Kb + 1))) (div_pos hδ (by linarith only [hKb_nn]))
    obtain ⟨Nnu, hNnu⟩ := hcomp_unif (fn := fun n t => lv.nu (hn n).F t)
      hnu_cont hnu_unif (δ / (3 * (Knu + 1))) (div_pos hδ (by linarith only [hKnu_nn]))
    obtain ⟨NV, hNV⟩ := V0_unif_tendsto_of_time_seq hT_nn hadm hconv hmap_n hmap_h ht_unif
      (δ / (3 * (KV + 1))) (div_pos hδ (by linarith only [hKV_nn]))
    refine ⟨max Nb (max Nnu NV), fun n hn' σ hσ => ?_⟩
    have hc_n := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 (hn n) (hhn n)).1.V0) (hmap_n n σ hσ)
    have hc_h := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) (hmap_h σ hσ)
    unfold earlyProjRHS
    dsimp only
    rw [← wienerLineTrunc_sub]
    refine (wienerLineTrunc_norm_le _ _).trans ?_
    rw [hRb_slow, hd_slow,
      earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc_n.1.1.continuousOn hc_n.1.2.continuousOn,
      earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc_h.1.1.continuousOn hc_h.1.2.continuousOn]
    have hVsup : ∀ q ∈ sqrSet (2 * Rb),
        |((hn n).V0 (σ * t0 (hn n)) q).1 - (h.V0 (σ * t0 h) q).1| ≤ δ / (3 * (KV + 1)) ∧
        |((hn n).V0 (σ * t0 (hn n)) q).2 - (h.V0 (σ * t0 h) q).2| ≤ δ / (3 * (KV + 1)) := fun q hq => by
      have hbd := hNV n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') σ hσ q (hRb_eq ▸ hq)
      rw [Prod.norm_def, max_le_iff] at hbd
      exact ⟨by simpa [Real.norm_eq_abs] using hbd.1, by simpa [Real.norm_eq_abs] using hbd.2⟩
    have hp := earlyRHS_sub_params (by omega) hP ϱ hRb_pos hΛ₀_pos.le hCp_nn hCp
      (b₁ := Frame.bStar (hn n).M (hn n).F (σ * t0 (hn n))) (b₂ := Frame.bStar h.M h.F (σ * t0 h))
      (ν₁ := lv.nu (hn n).F (σ * t0 (hn n))) (ν₂ := lv.nu h.F (σ * t0 h)) hd_ge1 hΛmax_nn
      (by positivity) (by positivity) hc_n.1.1.continuousOn hc_h.1.1.continuousOn
      hc_n.1.2.continuousOn hc_h.1.2.continuousOn
      (fun q hq => (hVsup q hq).1) (fun q hq => (hVsup q hq).2) hRe_pot
      (u := u (clamp01 σ)) ((ContinuousMap.norm_coe_le_norm u (clamp01 σ)).trans hu)
    refine hp.trans ?_
    have h1 : |Frame.bStar (hn n).M (hn n).F (σ * t0 (hn n)) - Frame.bStar h.M h.F (σ * t0 h)| * Kb ≤ δ / 3 := by
      calc _ ≤ (δ / (3 * (Kb + 1))) * (Kb + 1) :=
            mul_le_mul (hNb n ((le_max_left _ _).trans hn') σ hσ) (by linarith only []) hKb_nn (by positivity)
        _ = δ / 3 := by field_simp [show Kb + 1 ≠ 0 by positivity]
    have h2 : |lv.nu (hn n).F (σ * t0 (hn n)) - lv.nu h.F (σ * t0 h)| * Knu ≤ δ / 3 := by
      calc _ ≤ (δ / (3 * (Knu + 1))) * (Knu + 1) :=
            mul_le_mul (hNnu n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') σ hσ)
              (by linarith only []) hKnu_nn (by positivity)
        _ = δ / 3 := by field_simp [show Knu + 1 ≠ 0 by positivity]
    have h3 : exp (2 * π * Lambda0 L1 j * (1 + Re)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) *
        (δ / (3 * (KV + 1)) + δ / (3 * (KV + 1)) * (2 * π * Λmax * Re)) ≤ δ / 3 := by
      have heq : exp (2 * π * Lambda0 L1 j * (1 + Re)) * (4 * Lambda0 L1 j ^ 2) * (16 * Rb ^ 2) *
          (δ / (3 * (KV + 1)) + δ / (3 * (KV + 1)) * (2 * π * Λmax * Re)) = KV * (δ / (3 * (KV + 1))) := by
        dsimp only [KV]; ring
      rw [heq]
      calc KV * (δ / (3 * (KV + 1))) ≤ (KV + 1) * (δ / (3 * (KV + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
        _ = δ / 3 := by field_simp [show KV + 1 ≠ 0 by positivity]
    change |Frame.bStar (hn n).M (hn n).F (σ * t0 (hn n)) - Frame.bStar h.M h.F (σ * t0 h)| * Kb +
      |lv.nu (hn n).F (σ * t0 (hn n)) - lv.nu h.F (σ * t0 h)| * Knu + _ ≤ δ
    linarith only [h1, h2, h3]
  -- Uniform convergence of `γ_n(τ, σ) → γ(τ, σ)` on `[0, 1]²`
  have hγ_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |Frame.g (hn n).F (p.1 * t0 (hn n)) ^ 2 / Frame.g (hn n).F (p.2 * t0 (hn n)) ^ 2 -
        Frame.g h.F (p.1 * t0 h) ^ 2 / Frame.g h.F (p.2 * t0 h) ^ 2| ≤ δ := by
    -- First `g_n(σ t0_n) → g(σ t0)` uniformly on `[0, 1]`
    have hg_s : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ σ ∈ Icc (0 : ℝ) 1,
        |Frame.g (hn n).F (σ * t0 (hn n)) - Frame.g h.F (σ * t0 h)| ≤ δ := by
      intro δ hδ
      obtain ⟨δt, hδt, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont)
        (δ / 2) (by positivity)
      obtain ⟨N1, hN1⟩ := hg_unif (δ / 2) (by positivity)
      obtain ⟨N2, hN2⟩ := ht_unif (δt / 2) (by positivity)
      refine ⟨max N1 N2, fun n hn' σ hσ => ?_⟩
      have hmn : σ * t0 (hn n) ∈ Icc 0 lv.T := ⟨mul_nonneg hσ.1 (h𝒦 (hn n) (hhn n)).2.t0_pos.le,
        (mul_le_of_le_one_left (h𝒦 (hn n) (hhn n)).2.t0_pos.le hσ.2).trans (h𝒦 (hn n) (hhn n)).2.t0_lt.le⟩
      have hmh : σ * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hσ.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hσ.2).trans hJ.t0_lt.le⟩
      have h1 := hN1 n ((le_max_left _ _).trans hn') _ hmn
      have h2 : |Frame.g h.F (σ * t0 (hn n)) - Frame.g h.F (σ * t0 h)| < δ / 2 := by
        have hd := hN2 n ((le_max_right _ _).trans hn') σ hσ
        simpa [Real.dist_eq] using huc _ hmn _ hmh (by rw [Real.dist_eq]; linarith only [hd, hδt])
      calc _ = |(Frame.g (hn n).F (σ * t0 (hn n)) - Frame.g h.F (σ * t0 (hn n))) +
            (Frame.g h.F (σ * t0 (hn n)) - Frame.g h.F (σ * t0 h))| := by ring_nf
        _ ≤ _ + _ := abs_add_le _ _
        _ ≤ δ := by linarith only [h1, h2]
    -- Bound `g` from below and above on `[0, T]`
    obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT_nn) hg_cont
    obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT_nn) hg_cont
    set gmin := Frame.g h.F t_min
    set gmax := Frame.g h.F t_max
    have hgmin_pos : 0 < gmin := hadm.old.flow.g_pos hadm.old.trace ht_min
    have hgmax_pos : 0 < gmax := lt_of_lt_of_le hgmin_pos (hmax ht_min)
    intro δ hδ
    set M_rat : ℝ := (2 * (3 * gmax + 1) / (gmin / 2) ^ 2 + (gmax ^ 2) * (2 * (3 * gmax + 1)) / (gmin / 2) ^ 4) + 1
    have hMrat_pos : 0 < M_rat := by positivity
    obtain ⟨N, hN⟩ := hg_s (min (gmin / 2) (δ / M_rat)) (lt_min (by positivity) (by positivity))
    refine ⟨N, fun n hn' p hp => ?_⟩
    have hm1 : p.1 * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hp.1.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hp.1.2).trans hJ.t0_lt.le⟩
    have hm2 : p.2 * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hp.2.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hp.2.2).trans hJ.t0_lt.le⟩
    set a1 := Frame.g (hn n).F (p.1 * t0 (hn n))
    set a0 := Frame.g h.F (p.1 * t0 h)
    set b1 := Frame.g (hn n).F (p.2 * t0 (hn n))
    set b0 := Frame.g h.F (p.2 * t0 h)
    have ha_d : |a1 - a0| ≤ min (gmin / 2) (δ / M_rat) := hN n hn' p.1 hp.1
    have hb_d : |b1 - b0| ≤ min (gmin / 2) (δ / M_rat) := hN n hn' p.2 hp.2
    have ha0_hi : a0 ≤ gmax := hmax hm1
    have ha0_lo : gmin ≤ a0 := hmin hm1
    have hb0_hi : b0 ≤ gmax := hmax hm2
    have hb0_lo : gmin ≤ b0 := hmin hm2
    have ha1_hi : |a1 + a0| ≤ 3 * gmax + 1 := by
      have h1 : |a1 - a0| ≤ gmin / 2 := ha_d.trans (min_le_left _ _)
      have h2 : gmin ≤ gmax := hmax ht_min
      have h3 := (abs_le.1 h1).1; have h4 := (abs_le.1 h1).2
      exact abs_le.2 ⟨by nlinarith only [ha0_lo, h3, hgmin_pos, hgmax_pos],
        by nlinarith only [ha0_hi, h4, h2, hgmin_pos]⟩
    have hb1_hi : |b1 + b0| ≤ 3 * gmax + 1 := by
      have h1 : |b1 - b0| ≤ gmin / 2 := hb_d.trans (min_le_left _ _)
      have h2 : gmin ≤ gmax := hmax ht_min
      have h3 := (abs_le.1 h1).1; have h4 := (abs_le.1 h1).2
      exact abs_le.2 ⟨by nlinarith only [hb0_lo, h3, hgmin_pos, hgmax_pos],
        by nlinarith only [hb0_hi, h4, h2, hgmin_pos]⟩
    have hb1_lo : gmin / 2 ≤ b1 := by
      have := (abs_le.1 (hb_d.trans (min_le_left _ _))).1; linarith only [hb0_lo, this]
    have hb1_pos : 0 < b1 := by linarith only [hb1_lo, hgmin_pos]
    have hb0_pos : 0 < b0 := by linarith only [hb0_lo, hgmin_pos]
    have hdiff_eq : a1 ^ 2 / b1 ^ 2 - a0 ^ 2 / b0 ^ 2 =
        (a1 ^ 2 - a0 ^ 2) / b1 ^ 2 + a0 ^ 2 * (b0 ^ 2 - b1 ^ 2) / (b1 ^ 2 * b0 ^ 2) := by
      field_simp [hb1_pos.ne', hb0_pos.ne']; ring
    rw [hdiff_eq]
    have ht1 : |(a1 ^ 2 - a0 ^ 2) / b1 ^ 2| ≤ ((3 * gmax + 1) / (gmin / 2) ^ 2) * (δ / M_rat) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hb1_pos), show a1 ^ 2 - a0 ^ 2 = (a1 + a0) * (a1 - a0) by ring, abs_mul]
      have hnum : |a1 + a0| * |a1 - a0| ≤ (3 * gmax + 1) * (δ / M_rat) :=
        mul_le_mul ha1_hi (ha_d.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
      have hden : (gmin / 2) ^ 2 ≤ b1 ^ 2 := pow_le_pow_left₀ (by positivity) hb1_lo 2
      calc _ ≤ ((3 * gmax + 1) * (δ / M_rat)) / (gmin / 2) ^ 2 :=
            div_le_div₀ (by positivity) hnum (sq_pos_of_pos (by positivity)) hden
        _ = ((3 * gmax + 1) / (gmin / 2) ^ 2) * (δ / M_rat) := by ring
    have ht2 : |a0 ^ 2 * (b0 ^ 2 - b1 ^ 2) / (b1 ^ 2 * b0 ^ 2)| ≤
        (gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4) * (δ / M_rat) := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hgmin_pos ha0_lo)),
        abs_of_pos (mul_pos (sq_pos_of_pos hb1_pos) (sq_pos_of_pos hb0_pos)),
        show b0 ^ 2 - b1 ^ 2 = -(b1 + b0) * (b1 - b0) by ring, abs_mul, abs_neg]
      have hnum : a0 ^ 2 * (|b1 + b0| * |b1 - b0|) ≤ gmax ^ 2 * ((3 * gmax + 1) * (δ / M_rat)) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith only [ha0_lo, hgmin_pos]) ha0_hi 2)
          (mul_le_mul hb1_hi (hb_d.trans (min_le_right _ _)) (abs_nonneg _) (by positivity))
          (by positivity) (sq_nonneg _)
      have hden : (gmin / 2) ^ 4 ≤ b1 ^ 2 * b0 ^ 2 := by
        have hb0' : gmin / 2 ≤ b0 := by linarith only [hb0_lo, hgmin_pos]
        have h1 : (gmin / 2) ^ 2 ≤ b1 ^ 2 := pow_le_pow_left₀ (by positivity) hb1_lo 2
        have h2 : (gmin / 2) ^ 2 ≤ b0 ^ 2 := pow_le_pow_left₀ (by positivity) hb0' 2
        calc (gmin / 2) ^ 4 = (gmin / 2) ^ 2 * (gmin / 2) ^ 2 := by ring
          _ ≤ b1 ^ 2 * b0 ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      calc _ ≤ (gmax ^ 2 * ((3 * gmax + 1) * (δ / M_rat))) / (gmin / 2) ^ 4 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4) * (δ / M_rat) := by ring
    refine (abs_add_le _ _).trans ?_
    have hcoef : (3 * gmax + 1) / (gmin / 2) ^ 2 + gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4 ≤ M_rat := by
      dsimp only [M_rat]
      have h1 : (3 * gmax + 1) / (gmin / 2) ^ 2 ≤ 2 * (3 * gmax + 1) / (gmin / 2) ^ 2 := by
        have : 0 ≤ (3 * gmax + 1) / (gmin / 2) ^ 2 := by positivity
        linarith only [this, show 2 * (3 * gmax + 1) / (gmin / 2) ^ 2 = 2 * ((3 * gmax + 1) / (gmin / 2) ^ 2) by ring]
      have h2 : gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4 ≤ gmax ^ 2 * (2 * (3 * gmax + 1)) / (gmin / 2) ^ 4 := by
        have : 0 ≤ gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4 := by positivity
        linarith only [this, show gmax ^ 2 * (2 * (3 * gmax + 1)) / (gmin / 2) ^ 4 = 2 * (gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4) by ring]
      linarith only [h1, h2]
    calc _ ≤ ((3 * gmax + 1) / (gmin / 2) ^ 2 + gmax ^ 2 * (3 * gmax + 1) / (gmin / 2) ^ 4) * (δ / M_rat) := by
          linarith only [ht1, ht2]
      _ ≤ M_rat * (δ / M_rat) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = δ := mul_div_cancel₀ _ hMrat_pos.ne'
  -- Now prove `Tendsto (fun n => Te (hn n) u) atTop (𝓝 (Te h u))` via uniform convergence of `earlyIntegrand`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Compactness of the image `γ([0,1]²) × earlyProjRHS([0,1])` gives uniform continuity of `wienerLineDilate0`!
  let γ_h : ℝ × ℝ → ℝ := fun p => Frame.g h.F (p.1 * t0 h) ^ 2 / Frame.g h.F (p.2 * t0 h) ^ 2
  let f_h : ℝ → WienerLine 0 (JetC (m + 2) P.lo P.hi) := earlyProjRHS ϱ hP m L1 j t0 h u
  have hγh_cont : ContinuousOn γ_h (Icc 0 1 ×ˢ Icc 0 1) := by
    have hmap : MapsTo (fun σ : ℝ => σ * t0 h) (Icc 0 1) (Icc 0 lv.T) := fun σ hσ =>
      ⟨mul_nonneg hσ.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hσ.2).trans hJ.t0_lt.le⟩
    have h1 := ((hg_cont.comp (continuous_id.mul continuous_const).continuousOn hmap).comp
      continuousOn_fst fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.1).pow 2
    have h2 := ((hg_cont.comp (continuous_id.mul continuous_const).continuousOn hmap).comp
      continuousOn_snd fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => hp.2).pow 2
    exact h1.div h2 fun p hp => (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace (hmap hp.2))).ne'
  obtain ⟨p_min, hp_min, hγ_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)) hγh_cont
  have hγmin_pos : 0 < γ_h p_min := by
    have hm1 : p_min.1 * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hp_min.1.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hp_min.1.2).trans hJ.t0_lt.le⟩
    have hm2 : p_min.2 * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hp_min.2.1 hJ.t0_pos.le, (mul_le_of_le_one_left hJ.t0_pos.le hp_min.2.2).trans hJ.t0_lt.le⟩
    exact div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hm1)) (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hm2))
  obtain ⟨p_max, _, hγ_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.2 zero_le_one).prod (nonempty_Icc.2 zero_le_one)) hγh_cont
  obtain ⟨σ_max, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcu.1.norm
  set Mf : ℝ := ‖f_h σ_max‖ + 1
  have hMf_pos : 0 < Mf := by positivity
  -- Compact set `K_dil := Icc (γ_min / 2) (γ_max + 1) ×ˢ f_h '' Icc 0 1 ⊆ Ioi 0 ×ˢ univ`
  have hKdil_comp : IsCompact (Icc (γ_h p_min / 2) (γ_h p_max + 1) ×ˢ (f_h '' Icc 0 1)) :=
    isCompact_Icc.prod (isCompact_Icc.image_of_continuousOn hcu.1)
  have hKdil_sub : Icc (γ_h p_min / 2) (γ_h p_max + 1) ×ˢ (f_h '' Icc 0 1) ⊆ Ioi 0 ×ˢ univ :=
    fun x hx => ⟨lt_of_lt_of_le (half_pos hγmin_pos) hx.1.1, trivial⟩
  have hdil_uc := hKdil_comp.uniformContinuousOn_of_continuous (wienerLineDilate0_continuousOn.mono hKdil_sub)
  set t0M : ℝ := t0 h + 1
  have ht0M_pos : 0 < t0M := by linarith only [hJ.t0_pos]
  obtain ⟨δ_dil, hδ_dil, huc_dil⟩ := Metric.uniformContinuousOn_iff.1 hdil_uc (ε / (4 * t0M)) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 ht0_tend (min 1 (ε / (4 * Mf))) (lt_min zero_lt_one (by positivity))
  obtain ⟨N2, hN2⟩ := hγ_unif (min (γ_h p_min / 2) (min 1 (δ_dil / 2)))
    (lt_min (by positivity) (lt_min zero_lt_one (by positivity)))
  obtain ⟨N3, hN3⟩ := hproj_unif (ε / (4 * t0M)) (by positivity)
  refine ⟨max N1 (max N2 N3), fun n hn' => ?_⟩
  have hcn := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV (h𝒦 (hn n) (hhn n)).1 (h𝒦 (hn n) (hhn n)).2
    hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
  rw [dist_eq_norm]
  have hnorm_le : ‖TeFun ϱ hP m L1 j t0 (hn n) u - TeFun ϱ hP m L1 j t0 h u‖ ≤ (3 / 4) * ε := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro τ'
    change ‖TeFun ϱ hP m L1 j t0 (hn n) u τ' - TeFun ϱ hP m L1 j t0 h u τ'‖ ≤ _
    rw [TeFun_apply hcn.2.2 τ', TeFun_apply hcu.2.2 τ']
    unfold TeRaw
    have hIn : IntervalIntegrable (fun σ => earlyIntegrand ϱ hP m L1 j t0 (hn n) u τ' σ) volume 0 τ' :=
      (contOn_slice_snd hcn.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)).intervalIntegrable_of_Icc τ'.2.1
    have hIh : IntervalIntegrable (fun σ => earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) volume 0 τ' :=
      (contOn_slice_snd hcu.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)).intervalIntegrable_of_Icc τ'.2.1
    rw [← intervalIntegral.integral_sub hIn hIh]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ' : ℝ))
      (C := (3 / 4) * ε)
      (f := fun σ => earlyIntegrand ϱ hP m L1 j t0 (hn n) u τ' σ - earlyIntegrand ϱ hP m L1 j t0 h u τ' σ)
      (fun σ hσ => by
        rw [Set.uIoc_of_le τ'.2.1] at hσ
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.trans τ'.2.2⟩
        set γn := Frame.g (hn n).F (τ' * t0 (hn n)) ^ 2 / Frame.g (hn n).F (σ * t0 (hn n)) ^ 2
        set γ0 := γ_h (τ', σ)
        set fn := earlyProjRHS ϱ hP m L1 j t0 (hn n) u σ
        set f0 := f_h σ
        have hγ_d := hN2 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') (τ', σ) ⟨τ'.2, hσ1⟩
        have hγn_lo : γ_h p_min / 2 ≤ γn := by
          have h1 : -(γ_h p_min / 2) ≤ γn - γ0 := (abs_le.1 (hγ_d.trans (min_le_left _ _))).1
          have h2 : γ_h p_min ≤ γ0 := hγ_min (show ((τ' : ℝ), σ) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨τ'.2, hσ1⟩)
          linarith only [h1, h2]
        have hγn_hi : γn ≤ γ_h p_max + 1 := by
          have h1 : γn - γ0 ≤ 1 := (abs_le.1 (hγ_d.trans ((min_le_right _ _).trans (min_le_left _ _)))).2
          have h2 : γ0 ≤ γ_h p_max := hγ_max (show ((τ' : ℝ), σ) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨τ'.2, hσ1⟩)
          linarith only [h1, h2]
        have hγn_pos : 0 < γn := by linarith only [hγn_lo, hγmin_pos]
        have hγ0_lo : γ_h p_min / 2 ≤ γ0 := by
          have hle : γ_h p_min ≤ γ0 := hγ_min (show ((τ' : ℝ), σ) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨τ'.2, hσ1⟩)
          linarith only [hle, hγmin_pos]
        have hγ0_hi : γ0 ≤ γ_h p_max + 1 := by
          have hle : γ0 ≤ γ_h p_max := hγ_max (show ((τ' : ℝ), σ) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨τ'.2, hσ1⟩)
          linarith only [hle]
        have hγ0_pos : 0 < γ0 := by linarith only [hγ0_lo, hγmin_pos]
        have ht0_d : |t0 (hn n) - t0 h| < min 1 (ε / (4 * Mf)) := by
          simpa [Real.dist_eq] using hN1 n ((le_max_left _ _).trans hn')
        have ht0n_le : t0 (hn n) ≤ t0M := by
          have := (abs_lt.1 (ht0_d.trans_le (min_le_left _ _))).2; linarith only [this]
        have hfn_d : ‖fn - f0‖ ≤ ε / (4 * t0M) :=
          hN3 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') σ hσ1
        have hsplit : earlyIntegrand ϱ hP m L1 j t0 (hn n) u τ' σ - earlyIntegrand ϱ hP m L1 j t0 h u τ' σ =
            t0 (hn n) • (wienerLineDilate0 γn fn - wienerLineDilate0 γn f0) +
            (t0 (hn n) • (wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0) +
             (t0 (hn n) - t0 h) • wienerLineDilate0 γ0 f0) := by
          unfold earlyIntegrand
          change t0 (hn n) • wienerLineDilate0 γn fn - t0 h • wienerLineDilate0 γ0 f0 = _
          rw [smul_sub, smul_sub, sub_smul]; abel
        rw [hsplit]
        have hp1 : ‖t0 (hn n) • (wienerLineDilate0 γn fn - wienerLineDilate0 γn f0)‖ ≤ ε / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h𝒦 (hn n) (hhn n)).2.t0_pos,
            ← wienerLineDilate0_sub hγn_pos, wienerLineDilate0_norm_eq hγn_pos]
          calc t0 (hn n) * ‖fn - f0‖ ≤ t0M * (ε / (4 * t0M)) :=
                mul_le_mul ht0n_le hfn_d (norm_nonneg _) ht0M_pos.le
            _ = ε / 4 := by field_simp [ht0M_pos.ne']
        have hp2 : ‖t0 (hn n) • (wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0)‖ ≤ ε / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h𝒦 (hn n) (hhn n)).2.t0_pos]
          have hdist_p : dist (γn, f0) (γ0, f0) < δ_dil := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            have h1 := hγ_d.trans ((min_le_right _ _).trans (min_le_right _ _))
            linarith only [h1, hδ_dil]
          have hd_bd : ‖wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0‖ ≤ ε / (4 * t0M) := by
            simpa [dist_eq_norm] using (huc_dil (γn, f0) ⟨⟨hγn_lo, hγn_hi⟩, σ, hσ1, rfl⟩
              (γ0, f0) ⟨⟨hγ0_lo, hγ0_hi⟩, σ, hσ1, rfl⟩ hdist_p).le
          calc t0 (hn n) * ‖wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0‖
              ≤ t0M * (ε / (4 * t0M)) := mul_le_mul ht0n_le hd_bd (norm_nonneg _) ht0M_pos.le
            _ = ε / 4 := by field_simp [ht0M_pos.ne']
        have hp3 : ‖(t0 (hn n) - t0 h) • wienerLineDilate0 γ0 f0‖ ≤ ε / 4 := by
          rw [norm_smul, Real.norm_eq_abs, wienerLineDilate0_norm_eq hγ0_pos]
          have hf0_le : ‖f0‖ ≤ Mf := (hf_max hσ1).trans (by linarith only [])
          calc |t0 (hn n) - t0 h| * ‖f0‖ ≤ (ε / (4 * Mf)) * Mf :=
                mul_le_mul (ht0_d.le.trans (min_le_right _ _)) hf0_le (norm_nonneg _) (by positivity)
            _ = ε / 4 := by field_simp [hMf_pos.ne']
        have h1 := norm_add_le (t0 (hn n) • (wienerLineDilate0 γn fn - wienerLineDilate0 γn f0))
          (t0 (hn n) • (wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0) + (t0 (hn n) - t0 h) • wienerLineDilate0 γ0 f0)
        have h2 := norm_add_le (t0 (hn n) • (wienerLineDilate0 γn f0 - wienerLineDilate0 γ0 f0))
          ((t0 (hn n) - t0 h) • wienerLineDilate0 γ0 f0)
        linarith only [h1, h2, hp1, hp2, hp3])
    refine hbd.trans ?_
    rw [sub_zero, abs_of_nonneg τ'.2.1]
    exact mul_le_of_le_one_right (by positivity) τ'.2.2
  linarith only [hnorm_le, hε]

private lemma H_le_Q_cube_one {L1 : ℝ} (hL1 : 1 ≤ L1) {k : ℕ} (hk : 1 ≤ k) :
    Params.H L1 k ≤ Params.Q L1 k ^ 3 := by
  induction k, hk using Nat.le_induction with
  | base => rw [Params.H_one]; exact one_le_pow₀ (Params.one_le_Q L1 1)
  | succ k hk ih =>
    rw [Params.H_succ L1 k hk]
    have hQ : Params.Q L1 k ^ 3 ≤ Params.Q L1 (k + 1) ^ 2 := by
      unfold Params.Q
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      apply exp_le_exp.mpr
      rw [Params.log_L_succ L1 k hL1]
      push_cast; nlinarith [sq_nonneg (Real.log (Params.L L1 k))]
    calc Params.Q L1 (k + 1) * Params.H L1 k
        ≤ Params.Q L1 (k + 1) * Params.Q L1 k ^ 3 :=
          mul_le_mul_of_nonneg_left ih (Params.Q_pos L1 (k + 1)).le
      _ ≤ Params.Q L1 (k + 1) * Params.Q L1 (k + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hQ (Params.Q_pos L1 (k + 1)).le
      _ = Params.Q L1 (k + 1) ^ 3 := by ring

/-- Part 1 of `(B5.2)`: `Se_zero`, `Se_closed`, `Te_zero`, `Te_lip` (`θe = 1/2`), `Te_sym`,
`Te_cont`, AND the weighted-strip regularity theorem for every fixed point of `TeFun`! -/
theorem earlyInst_op (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (_hcr : 0 < cr) (hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Se := EarlySym P m L1 j
      let Te := TeFun ϱ hP m L1 j t0
      ((0 : EarlySpace P m) ∈ Se) ∧
      IsClosed Se ∧
      (0 ≤ Re) ∧
      (∀ h ∈ 𝒦, ‖Te h 0‖ ≤ (1 - (1 / 2 : ℝ)) * Re) ∧
      (∀ h ∈ 𝒦, ∀ u v : EarlySpace P m, ‖u‖ ≤ Re → ‖v‖ ≤ Re → ‖Te h u - Te h v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ Se → Te h u ∈ Se) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ u : EarlySpace P m, ‖u‖ ≤ Re → Tendsto (fun n => Te (hn n) u) atTop (𝓝 (Te h u))) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        u ∈ Se ∧ ∀ τ' : Icc (0 : ℝ) 1,
          lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (u τ') ≤ ENNReal.ofReal Re) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  set Cpot0 : ℝ := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi)
  set M_df : ℝ := jetDiffConst (m + 2) hP.lo_pos hP.lo_lt_hi * (2 * π)
  have hCpot0_nn : 0 ≤ Cpot0 := by positivity
  have hMdf_pos : 0 < M_df := mul_pos (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi) (by positivity)
  obtain ⟨Lm_ec, hLm_ec, hec⟩ := early_contraction_params 83500
  obtain ⟨Lm_L12, hLm_L12, hL12⟩ := slow_L_pow_le_Q 12 1 zero_lt_one
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow 100000 (9 / 10) (1 / (4 * (M_df + 1))) (by norm_num) (by positivity)
  obtain ⟨Lm_D2, hLm_D2, hD2⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨Lm_Q, hLm_Q, hQ_c⟩ := slow_const_le_Q
    (max (exp 17 * (64 * CV) + 100)
      (max (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π) * 2 + 100)
        ((2 * π) * exp 17 * (64 * CV) * (1 + 2 * π) * 4 + 100)))
  set L₀ : ℝ := max 3 (max Lm_ec (max Lm_L12 (max Lm_D1 (max Lm_D2 Lm_Q))))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  have hL_ec : Lm_ec ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_L12 : Lm_L12 ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D2 : Lm_D2 ≤ Params.L L1 j := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_Q : Lm_Q ≤ Params.L L1 j := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Λmax : ℝ := lv.L ^ 2 * Lambda1 L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hRe_pos : 0 < Re := by positivity
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hQ_pow_nat : ∀ k : ℕ, lv.Q ^ k = lv.Q ^ (k : ℝ) := fun k => (rpow_natCast lv.Q k).symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by rw [← hRb_slow]; rfl
  have hd_val : d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by rw [← hd_slow]; rfl
  have hRb_pos : 0 < Rb := by rw [hRb_val]; positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₁_pos : 0 < Lambda1 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛmax_nn : 0 ≤ Λmax := by positivity
  have hQ_big := hQ_c L1 j hL1 hj hL_Q
  have hQc1 : exp 17 * (64 * CV) + 100 ≤ lv.Q := (le_max_left _ _).trans hQ_big
  have hQc2 : 2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π) * 2 + 100 ≤ lv.Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQc3 : (2 * π) * exp 17 * (64 * CV) * (1 + 2 * π) * 4 + 100 ≤ lv.Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hQ_big
  -- Scale bounds from `hec`, `hL12`, `hD1`, `hD2`
  have hL_ge1 : 1 ≤ lv.L := Params.one_le_L L1 j hL1
  have hT_le_Q : lv.T ≤ lv.Q := by
    have h1 : lv.T ≤ lv.L ^ 12 := pow_le_pow_left₀ (by linarith) (Params.L1_le_L L1 j hL1 (by omega)) 12
    have h2 : lv.L ^ (12 : ℝ) ≤ 1 * lv.Q := hL12 L1 j hL1 hj hL_L12
    rw [one_mul, rpow_ofNat] at h2
    exact h1.trans h2
  have hHp_le_Q3 : lv.Hp ≤ lv.Q ^ (3 : ℝ) := by
    have h1 : Params.H L1 (j - 1) ≤ Params.Q L1 (j - 1) ^ 3 := H_le_Q_cube_one hL1 (by omega)
    have hLmono : Params.L L1 (j - 1) ≤ Params.L L1 j := by
      have hsucc := Params.L_pred L1 j hL1 hj
      rw [hsucc]
      calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
    have hQmono : Params.Q L1 (j - 1) ≤ Params.Q L1 j := by
      unfold Params.Q
      exact exp_le_exp.2 (pow_le_pow_left₀ (Real.log_nonneg (Params.one_le_L L1 (j - 1) hL1))
        (Real.log_le_log (Params.L_pos L1 (j - 1) hL1) hLmono) 2)
    have h2 : Params.Q L1 (j - 1) ^ 3 ≤ Params.Q L1 j ^ 3 := pow_le_pow_left₀ (Params.Q_pos _ _).le hQmono 3
    have h3 : lv.Hp ≤ lv.Q ^ 3 := h1.trans h2
    rwa [hQ_pow_nat 3] at h3
  have hd_ge1 : 1 ≤ d := by
    rw [hd_val, one_le_div (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have h1 : lv.Q ^ (100000 : ℝ) ≤ (1 / 100) * lv.D ^ (1 / 5 : ℝ) := hD2 L1 j hL1 hj hL_D2
    have h2 : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have h3 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    linarith only [h1, h2, h3]
  have hlogd_le_Q : 1 + log d ≤ lv.Q := by
    have hd_le_D : d ≤ lv.D := by
      rw [hd_val]
      exact div_le_self hD_pos.le (by have := one_le_rpow hQ_ge1 (show (0 : ℝ) ≤ 10000 by norm_num); linarith only [this])
    have hlogD : log lv.D = 0.001 * √(Params.L L1 (j - 1)) := Real.log_exp _
    have hrt : √(Params.L L1 (j - 1)) ≤ lv.L := by
      have hlp : Params.L L1 (j - 1) ≤ lv.L := by
        rw [show lv.L = Params.L L1 j from rfl, Params.L_pred L1 j hL1 hj]
        calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
          _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
      calc √(Params.L L1 (j - 1)) ≤ Params.L L1 (j - 1) := by
            have h1 := Params.one_le_L L1 (j - 1) hL1
            rw [Real.sqrt_le_left (by linarith only [h1])]; nlinarith only [h1]
        _ ≤ lv.L := hlp
    have hL_le_Q : lv.L ≤ lv.Q := by
      have h1 : lv.L ^ (12 : ℝ) ≤ 1 * lv.Q := hL12 L1 j hL1 hj hL_L12
      calc lv.L = lv.L ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ lv.L ^ (12 : ℝ) := rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        _ ≤ lv.Q := by linarith only [h1]
    have hlogd : log d ≤ 0.001 * lv.L := by
      calc log d ≤ log lv.D := Real.log_le_log (by linarith only [hd_ge1]) hd_le_D
        _ = 0.001 * √(Params.L L1 (j - 1)) := hlogD
        _ ≤ 0.001 * lv.L := mul_le_mul_of_nonneg_left hrt (by norm_num)
    have hQ100 : (100 : ℝ) ≤ lv.Q := by linarith only [hQc1, show (0 : ℝ) ≤ exp 17 * (64 * CV) by positivity]
    linarith only [hlogd, hL_le_Q, hQ100]
  have hΛ₀Rb : Lambda0 L1 j * Rb = lv.Q ^ (41000 : ℝ) := by
    rw [hRb_val]; unfold Lambda0
    change (lv.Q ^ (40000 : ℝ) / lv.D) * (lv.D * lv.Q ^ (1000 : ℝ)) = _
    field_simp [hD_pos.ne']
    rw [← rpow_add hQ_pos]; norm_num
  have hRe_le1 : Re ≤ 1 := by
    dsimp only [Re]
    rw [div_le_one (rpow_pos_of_pos hD_pos _)]
    have h1 : lv.Q ^ (100000 : ℝ) ≤ 1 / (4 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ) := hD1 L1 j hL1 hj hL_D1
    have h2 : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have h3 : (1 / (4 * (M_df + 1))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hMdf_pos]
    have h4 : (1 / (4 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) ≤ lv.D ^ (9 / 10 : ℝ) :=
      mul_le_of_le_one_left (rpow_pos_of_pos hD_pos _).le h3
    linarith only [h1, h2, h4]
  have hec_std := hec L1 j hL1 hj hL_ec (lv.D / lv.Q ^ (42000 : ℝ))
    (div_le_self (div_nonneg hD_pos.le (rpow_pos_of_pos hQ_pos _).le) (by change 1 ≤ lv.L ^ 2; nlinarith only [hL_ge1])) le_rfl
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := hec_std.2.1.le
  have hΛmax_le1 : Λmax ≤ 1 := hec_std.2.2.1
  have hdf_le : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 ≤ M_df := by
    unfold diffLineFactor M_df
    refine mul_le_mul_of_nonneg_left ?_ (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
    rw [max_le_iff]
    exact ⟨by linarith only [Real.pi_gt_three], by
      rw [abs_one, mul_one, max_eq_right hΛmax_nn]
      nlinarith only [pi_pos, hΛmax_le1]⟩
  have hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * Re ≤ 1 / 2 := by
    have h1 : lv.Q ^ (100000 : ℝ) ≤ 1 / (4 * (M_df + 1)) * lv.D ^ (9 / 10 : ℝ) := hD1 L1 j hL1 hj hL_D1
    have h2 : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hRe_bd : Re ≤ 1 / (4 * (M_df + 1)) := by
      dsimp only [Re]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]; linarith only [h1, h2]
    calc diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * Re
        ≤ M_df * (1 / (4 * (M_df + 1))) := mul_le_mul hdf_le hRe_bd hRe_pos.le hMdf_pos.le
      _ ≤ (M_df + 1) * (1 / (4 * (M_df + 1))) := mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      _ = 1 / 4 := by field_simp [show M_df + 1 ≠ 0 by positivity]
      _ ≤ 1 / 2 := by norm_num
  -- Master `earlyRHS` norm-at-0 and Lipschitz bounds uniform for ALL `ρ ∈ [0, D / Q^{42000}]`!
  have hrhs_bounds : ∀ {h : StripInput} (hh : h ∈ 𝒦) {t ρ : ℝ}
      (ht : t ∈ Icc 0 (t0 h)) (hρ : 0 ≤ ρ), ρ * Lambda0 L1 j ≤ 1 →
      let hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ (h𝒦 h hh).1.V0) ⟨ht.1, ht.2.trans (h𝒦 h hh).2.t0_lt.le⟩
      ‖earlyRHS (i := m + 2) hP hρ ϱ hRb_pos hΛ₀_pos.le d Λmax
          (Frame.bStar h.M h.F t) (lv.nu h.F t) hc.1.1.continuousOn hc.1.2.continuousOn 0‖ ≤
        (1 / (2 * lv.Q)) * Re ∧
      ∀ u₁ u₂ : WienerLine ρ (JetC (m + 2) P.lo P.hi), ‖u₁‖ ≤ Re → ‖u₂‖ ≤ Re →
        ‖earlyRHS hP hρ ϱ hRb_pos hΛ₀_pos.le d Λmax
            (Frame.bStar h.M h.F t) (lv.nu h.F t) hc.1.1.continuousOn hc.1.2.continuousOn u₁ -
          earlyRHS hP hρ ϱ hRb_pos hΛ₀_pos.le d Λmax
            (Frame.bStar h.M h.F t) (lv.nu h.F t) hc.1.1.continuousOn hc.1.2.continuousOn u₂‖ ≤
        (1 / (2 * lv.Q)) * ‖u₁ - u₂‖ := by
    intro h hh t ρ ht hρ hρΛ₀
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1, ht.2.trans hJ.t0_lt.le⟩
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    set Fbox : ℝ := 64 * CV * lv.Q ^ (82000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
    have hFbox_nn : 0 ≤ Fbox := by positivity
    have hbox_eq : 64 * (Lambda0 L1 j * Rb) ^ 2 * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) = Fbox := by
      dsimp only [Fbox]; rw [hΛ₀Rb, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le, div_eq_mul_inv]
      norm_num; ring
    have hf1_box := (cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hc.2.2.2.1).trans_eq hbox_eq
    have hf2_box := (cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hc.2.2.2.2).trans_eq hbox_eq
    have hexp_17 : exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + Re)) ≤ exp 17 := by
      apply exp_le_exp.2
      have hpi4 : 2 * π ≤ 8 := by linarith only [Real.pi_lt_four]
      have h1 : 2 * π * Lambda0 L1 j ≤ 8 := by nlinarith only [hpi4, hΛ₀_le1, hΛ₀_pos]
      have h2 : 2 * π * Lambda0 L1 j * (1 + Re) ≤ 16 := by nlinarith only [h1, hRe_le1, hRe_pos, hΛ₀_pos, pi_pos]
      linarith only [hρΛ₀, h2]
    have hQ100 : (100 : ℝ) ≤ lv.Q := by linarith only [hQc1, show (0 : ℝ) ≤ exp 17 * (64 * CV) by positivity]
    constructor
    · -- `‖earlyRHS 0‖ ≤ (1 / (2 * Q)) * Re`
      have h0 := earlyRHS_norm_zero (i := m + 2) (by omega) hP hρ ϱ hRb_pos hΛ₀_pos.le hd_ge1
        Λmax (Frame.bStar h.M h.F t) (lv.nu h.F t) hc.1.1.continuousOn hc.1.2.continuousOn
      have hexp0 : exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j) ≤ exp 17 := by
        have h2p : 0 < 2 * π * Lambda0 L1 j := by positivity
        have h1 : 2 * π * Lambda0 L1 j ≤ 2 * π * Lambda0 L1 j * (1 + Re) := by nlinarith only [h2p, hRe_pos]
        exact (exp_le_exp.2 (by linarith only [h1])).trans hexp_17
      have hbd1 : exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j) * Fbox ≤
          lv.Q ^ (82001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
        have hconst : exp 17 * (64 * CV) ≤ lv.Q := by linarith only [hQc1]
        calc exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j) * Fbox
            ≤ exp 17 * Fbox := mul_le_mul_of_nonneg_right hexp0 hFbox_nn
          _ = (exp 17 * (64 * CV)) * lv.Q ^ (82000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by dsimp only [Fbox]; ring
          _ ≤ lv.Q * lv.Q ^ (82000 : ℝ) / lv.D ^ (9 / 10 : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
          _ = lv.Q ^ (82001 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by
              rw [show lv.Q * lv.Q ^ (82000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (82000 : ℝ) by rw [rpow_one],
                ← rpow_add hQ_pos]; norm_num
      have hbd2 : lv.Q ^ (82001 : ℝ) / lv.D ^ (9 / 10 : ℝ) ≤ (1 / (2 * lv.Q)) * Re := by
        dsimp only [Re]
        have hq : 2 * lv.Q ^ (82002 : ℝ) ≤ lv.Q ^ (85000 : ℝ) := by
          have h2 : (2 : ℝ) ≤ lv.Q ^ (2998 : ℝ) := by
            calc (2 : ℝ) ≤ lv.Q := by linarith only [hQ100]
              _ = lv.Q ^ (1 : ℝ) := (rpow_one _).symm
              _ ≤ lv.Q ^ (2998 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
          calc 2 * lv.Q ^ (82002 : ℝ) ≤ lv.Q ^ (2998 : ℝ) * lv.Q ^ (82002 : ℝ) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = lv.Q ^ (85000 : ℝ) := by rw [← rpow_add hQ_pos]; norm_num
        have heq : (1 / (2 * lv.Q)) * (lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)) =
            lv.Q ^ (85000 : ℝ) / (2 * lv.Q * lv.D ^ (9 / 10 : ℝ)) := by ring
        rw [heq, div_le_div_iff₀ (rpow_pos_of_pos hD_pos _) (by positivity)]
        have hmul : lv.Q ^ (82001 : ℝ) * (2 * lv.Q) = 2 * lv.Q ^ (82002 : ℝ) := by
          rw [show lv.Q ^ (82001 : ℝ) * (2 * lv.Q) = 2 * (lv.Q ^ (82001 : ℝ) * lv.Q ^ (1 : ℝ)) by rw [rpow_one]; ring,
            ← rpow_add hQ_pos]; norm_num
        calc lv.Q ^ (82001 : ℝ) * (2 * lv.Q * lv.D ^ (9 / 10 : ℝ))
            = (2 * lv.Q ^ (82002 : ℝ)) * lv.D ^ (9 / 10 : ℝ) := by rw [← mul_assoc, hmul]
          _ ≤ lv.Q ^ (85000 : ℝ) * lv.D ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_right hq (by positivity)
      exact (h0.trans (mul_le_mul_of_nonneg_left hf2_box (exp_pos _).le)).trans (hbd1.trans hbd2)
    · -- Lipschitz `≤ (1 / (2 * Q))`
      intro u₁ u₂ hu₁ hu₂
      have hl := earlyRHS_lip (by omega) hP hρ ϱ hRb_pos hΛ₀_pos.le hCp_nn hCp
        (bStar := Frame.bStar h.M h.F t) (nu := lv.nu h.F t) hd_ge1 hΛmax_nn hFbox_nn
        hc.1.1.continuousOn hc.1.2.continuousOn hf1_box hf2_box hRe_pot hu₁ hu₂
      refine hl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      -- Bound `|bStar| ≤ 2 * |K.C| * Q^3` and `|nu| ≤ |Cr| * Q^3`
      have hb_le : |Frame.bStar h.M h.F t| ≤ 2 * |K.C| * lv.Q ^ (3 : ℝ) := by
        have h1 : |Frame.bStar h.M h.F t| ≤ 2 * frob (h.M t) :=
          Frame.abs_bStar_le h.M (Real.sqrt_pos.1 (hadm.old.flow.g_pos hadm.old.trace htT))
        have h2 : frob (h.M t) ≤ K.C * lv.Hp := hadm.old.bound t htT
        have hHp_pos : 0 < lv.Hp := by
          change 0 < ∏ i ∈ Finset.Icc 2 (j - 1), Params.Q L1 i
          exact Finset.prod_pos fun i _ => Params.Q_pos L1 i
        have h3 : K.C * lv.Hp ≤ |K.C| * lv.Q ^ (3 : ℝ) :=
          mul_le_mul (le_abs_self _) hHp_le_Q3 hHp_pos.le (abs_nonneg _)
        linarith only [h1, h2, h3]
      have hnu_le : |lv.nu h.F t| ≤ |Cr| * lv.Q ^ (3 : ℝ) := by
        have h1 : lv.nu h.F t ≤ Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := by
          have hraw := hJ.tiny t ht
          rwa [hQ_pow_nat 3, hQ_pow_nat 1500] at hraw
        have hH_pos : 0 < lv.H := by
          change 0 < ∏ i ∈ Finset.Icc 2 j, Params.Q L1 i
          exact Finset.prod_pos fun i _ => Params.Q_pos L1 i
        have hnu_nn : 0 ≤ lv.nu h.F t := by
          unfold Level.nu
          exact div_nonneg (mul_nonneg hH_pos.le (hadm.old.flow.g_pos hadm.old.trace htT).le)
            (hadm.old.flow.g_pos hadm.old.trace (right_mem_Icc.2 hT_nn)).le
        rw [abs_of_nonneg hnu_nn]
        have hQ1500 : (1 : ℝ) ≤ lv.Q ^ (1500 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
        have hCr_nn : 0 ≤ Cr := by
          have : 0 ≤ Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := hnu_nn.trans h1
          have hq : 0 < lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := by positivity
          have heq : Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) = Cr * (lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ)) := mul_div_assoc _ _ _
          nlinarith only [this, hq, heq]
        calc lv.nu h.F t ≤ (Cr * lv.Q ^ (3 : ℝ)) / lv.Q ^ (1500 : ℝ) := h1
          _ ≤ Cr * lv.Q ^ (3 : ℝ) := div_le_self (by positivity) hQ1500
          _ ≤ |Cr| * lv.Q ^ (3 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      -- Term 1 + Term 2 `≤ lv.Q ^ 5 * Λmax`
      have ht1 : |Frame.bStar h.M h.F t| * ((P.hi + 1) + 2 * Re) * (2 * π * Λmax) ≤
          (2 * |K.C| * (P.hi + 3) * (2 * π)) * lv.Q ^ (3 : ℝ) * Λmax := by
        have h1 : (P.hi + 1) + 2 * Re ≤ P.hi + 3 := by linarith only [hRe_le1]
        have h2 := mul_le_mul hb_le h1 (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * π * Λmax)
        refine h3.trans_eq (by ring)
      have ht2 : |lv.nu h.F t| * (Cpot0 * (1 + log d)) *
          (16 * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 +
            192 * (diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * Re) * (2 * π * Λmax) ≤
          (|Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π)) * lv.Q ^ (4 : ℝ) * Λmax := by
        have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
        have hM_nn : 0 ≤ diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 :=
          (diffLineFactor_pos (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1).le
        have h1 : 16 * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 +
            192 * (diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * Re ≤ 16 * M_df + 192 * M_df ^ 2 := by
          have hsq : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 ^ 2 ≤ M_df ^ 2 :=
            pow_le_pow_left₀ hM_nn hdf_le 2
          have h2 : 192 * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 ^ 2 * Re ≤ 192 * M_df ^ 2 :=
            (mul_le_of_le_one_right (by positivity) hRe_le1).trans (by linarith only [hsq])
          linarith only [hdf_le, h2]
        have h2 := mul_le_mul hnu_le (mul_le_mul_of_nonneg_left hlogd_le_Q hCpot0_nn) (by positivity) (by positivity)
        have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
        have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * π * Λmax)
        have hq4 : lv.Q ^ (3 : ℝ) * lv.Q = lv.Q ^ (4 : ℝ) := by
          rw [show lv.Q ^ (3 : ℝ) * lv.Q = lv.Q ^ (3 : ℝ) * lv.Q ^ (1 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]; norm_num
        refine h4.trans_eq ?_
        calc _ = (|Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π)) * (lv.Q ^ (3 : ℝ) * lv.Q) * Λmax := by ring
          _ = _ := by rw [hq4]
      have ht12 : |Frame.bStar h.M h.F t| * ((P.hi + 1) + 2 * Re) * (2 * π * Λmax) +
          |lv.nu h.F t| * (Cpot0 * (1 + log d)) *
            (16 * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 +
              192 * (diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1) ^ 2 * Re) * (2 * π * Λmax) ≤
          lv.Q ^ (5 : ℝ) * Λmax := by
        have hq34 : lv.Q ^ (3 : ℝ) ≤ lv.Q ^ (4 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have hc_le : 2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π) ≤ lv.Q := by
          linarith only [hQc2, show (0 : ℝ) ≤ |Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π) by positivity]
        have hq5 : lv.Q * lv.Q ^ (4 : ℝ) = lv.Q ^ (5 : ℝ) := by
          rw [show lv.Q * lv.Q ^ (4 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (4 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]; norm_num
        calc _ ≤ (2 * |K.C| * (P.hi + 3) * (2 * π)) * lv.Q ^ (4 : ℝ) * Λmax +
              (|Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π)) * lv.Q ^ (4 : ℝ) * Λmax := by
              refine add_le_add (ht1.trans ?_) ht2
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq34 (by positivity)) hΛmax_nn
          _ = (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * Cpot0 * (16 * M_df + 192 * M_df ^ 2) * (2 * π)) *
                lv.Q ^ (4 : ℝ) * Λmax := by ring
          _ ≤ lv.Q * lv.Q ^ (4 : ℝ) * Λmax :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le (by positivity)) hΛmax_nn
          _ = lv.Q ^ (5 : ℝ) * Λmax := by rw [hq5]
      -- Term 3 + Term 4 `≤ lv.Q ^ 82001 * (D^{-9/10} + Λmax)`
      have ht34 : (2 * π * Lambda0 L1 j) * exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + Re)) * Fbox +
          exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + Re)) * Fbox * (2 * π * Λmax) *
            (1 + 2 * π * Lambda0 L1 j * Re) ≤
          lv.Q ^ (82001 : ℝ) * lv.D ^ (-9 / 10 : ℝ) := by
        have hDneg : (lv.D ^ (9 / 10 : ℝ))⁻¹ = lv.D ^ (-9 / 10 : ℝ) := by
          rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by norm_num, rpow_neg hD_pos.le]
        have h1 : (2 * π * Lambda0 L1 j) * exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + Re)) * Fbox ≤
            ((2 * π) * exp 17 * (64 * CV)) * lv.Q ^ (82000 : ℝ) * lv.D ^ (-9 / 10 : ℝ) := by
          have ha : 2 * π * Lambda0 L1 j ≤ 2 * π := by nlinarith only [pi_pos, hΛ₀_le1]
          have hb := mul_le_mul ha hexp_17 (exp_pos _).le (by positivity)
          have hc' := mul_le_mul_of_nonneg_right hb hFbox_nn
          refine hc'.trans_eq ?_
          dsimp only [Fbox]; rw [div_eq_mul_inv, hDneg]; ring
        have h2 : exp (ρ * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + Re)) * Fbox * (2 * π * Λmax) *
            (1 + 2 * π * Lambda0 L1 j * Re) ≤
            ((2 * π) * exp 17 * (64 * CV) * (1 + 2 * π)) * lv.Q ^ (82000 : ℝ) * lv.D ^ (-9 / 10 : ℝ) := by
          have ha : 2 * π * Λmax ≤ 2 * π := by nlinarith only [pi_pos, hΛmax_le1]
          have hb : 1 + 2 * π * Lambda0 L1 j * Re ≤ 1 + 2 * π := by
            have : Lambda0 L1 j * Re ≤ 1 := by nlinarith only [hΛ₀_le1, hΛ₀_pos, hRe_le1, hRe_pos]
            nlinarith only [pi_pos, this]
          have hc' := mul_le_mul (mul_le_mul_of_nonneg_right hexp_17 hFbox_nn) ha (by positivity) (by positivity)
          have hd' := mul_le_mul hc' hb (by positivity) (by positivity)
          refine hd'.trans_eq ?_
          dsimp only [Fbox]; rw [div_eq_mul_inv, hDneg]; ring
        have hconst : (2 * π) * exp 17 * (64 * CV) + (2 * π) * exp 17 * (64 * CV) * (1 + 2 * π) ≤ lv.Q := by
          have hnn : 0 ≤ (2 * π) * exp 17 * (64 * CV) := by positivity
          have hge1 : 1 ≤ 1 + 2 * π := by linarith only [pi_pos]
          nlinarith only [hQc3, hnn, hge1]
        have hq82 : lv.Q * lv.Q ^ (82000 : ℝ) = lv.Q ^ (82001 : ℝ) := by
          rw [show lv.Q * lv.Q ^ (82000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (82000 : ℝ) by rw [rpow_one],
            ← rpow_add hQ_pos]; norm_num
        calc _ ≤ ((2 * π) * exp 17 * (64 * CV) + (2 * π) * exp 17 * (64 * CV) * (1 + 2 * π)) *
              lv.Q ^ (82000 : ℝ) * lv.D ^ (-9 / 10 : ℝ) := by linarith only [h1, h2]
          _ ≤ lv.Q * lv.Q ^ (82000 : ℝ) * lv.D ^ (-9 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
          _ = lv.Q ^ (82001 : ℝ) * lv.D ^ (-9 / 10 : ℝ) := by rw [hq82]
      -- Combine via `hec_std.2.2.2.1` (`Q ^ 83500 * (L^2 * Λ₁ + D^{-9/10}) ≤ 1 / 2`)!
      have htot_le : lv.Q ^ (5 : ℝ) * Λmax + lv.Q ^ (82001 : ℝ) * lv.D ^ (-9 / 10 : ℝ) ≤
          lv.Q ^ (83499 : ℝ) * (Λmax + lv.D ^ (-9 / 10 : ℝ)) := by
        have hq1 : lv.Q ^ (5 : ℝ) ≤ lv.Q ^ (83499 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have hq2 : lv.Q ^ (82001 : ℝ) ≤ lv.Q ^ (83499 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hq1 hΛmax_nn) (mul_le_mul_of_nonneg_right hq2 (by positivity))
      have hec_bd : lv.Q ^ (83500 : ℝ) * (Λmax + lv.D ^ (-9 / 10 : ℝ)) ≤ 1 / 2 := hec_std.2.2.2.1
      have hfinal : lv.Q ^ (83499 : ℝ) * (Λmax + lv.D ^ (-9 / 10 : ℝ)) ≤ 1 / (2 * lv.Q) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * lv.Q)]
        have hq : lv.Q ^ (83499 : ℝ) * lv.Q = lv.Q ^ (83500 : ℝ) := by
          rw [show lv.Q ^ (83499 : ℝ) * lv.Q = lv.Q ^ (83499 : ℝ) * lv.Q ^ (1 : ℝ) by rw [rpow_one],
            ← rpow_add hQ_pos]; norm_num
        calc lv.Q ^ (83499 : ℝ) * (Λmax + lv.D ^ (-9 / 10 : ℝ)) * (2 * lv.Q)
            = 2 * ((lv.Q ^ (83499 : ℝ) * lv.Q) * (Λmax + lv.D ^ (-9 / 10 : ℝ))) := by ring
          _ = 2 * (lv.Q ^ (83500 : ℝ) * (Λmax + lv.D ^ (-9 / 10 : ℝ))) := by rw [hq]
          _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hec_bd zero_le_two
          _ = 1 := by norm_num
      change _ + _ + _ + _ ≤ _
      rw [add_assoc]
      exact (add_le_add ht12 ht34).trans (htot_le.trans hfinal)
  -- (1) `Se_zero` & `Se_closed`
  have hSe_zero : (0 : EarlySpace P m) ∈ EarlySym P m L1 j := fun τ' =>
    ⟨isRealLine_zero, isOddLine_zero, hasFreqSupportLine_zero _⟩
  have hSe_closed : IsClosed (EarlySym P m L1 j) := by
    have heq : EarlySym P m L1 j =
        ⋂ τ' : Icc (0 : ℝ) 1,
          ((fun u : EarlySpace P m => u τ') ⁻¹' {f | IsRealLine f}) ∩
          (((fun u : EarlySpace P m => u τ') ⁻¹' {f | IsOddLine f}) ∩
           ((fun u : EarlySpace P m => u τ') ⁻¹' {f | HasFreqSupportLine Λmax f})) := by
      ext u; simp [EarlySym, Λmax, lv]
    rw [heq]
    exact isClosed_iInter fun τ' =>
      have hev : Continuous (fun u : EarlySpace P m => u τ') :=
        (continuous_eval_const τ' : Continuous (fun u : EarlySpace P m => u τ'))
      (isClosed_isRealLine.preimage hev).inter
        ((isClosed_isOddLine.preimage hev).inter
          ((isClosed_hasFreqSupportLine Λmax).preimage hev))
  -- (2) `Te_zero`
  have hTe_zero : ∀ h ∈ 𝒦, ‖TeFun ϱ hP m L1 j t0 h 0‖ ≤ (1 - (1 / 2 : ℝ)) * Re := by
    intro h hh
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hcont := (earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1
      hRe_pot (by simpa using hRe_pos.le : ‖(0 : EarlySpace P m)‖ ≤ Re)).2.2
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro τ'
    rw [TeFun_apply hcont τ']
    unfold TeRaw
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ' : ℝ))
      (C := (1 / 2) * Re) (f := fun σ => earlyIntegrand ϱ hP m L1 j t0 h 0 τ' σ) (fun σ hσ => by
        rw [Set.uIoc_of_le τ'.2.1] at hσ
        have hσt : σ * t0 h ∈ Icc 0 (t0 h) := ⟨mul_nonneg hσ.1.le hJ.t0_pos.le,
          mul_le_of_le_one_left hJ.t0_pos.le (hσ.2.trans τ'.2.2)⟩
        have hσT : σ * t0 h ∈ Icc 0 lv.T := ⟨hσt.1, hσt.2.trans hJ.t0_lt.le⟩
        have hτT : (τ' : ℝ) * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg τ'.2.1 hJ.t0_pos.le,
          (mul_le_of_le_one_left hJ.t0_pos.le τ'.2.2).trans hJ.t0_lt.le⟩
        have hγ_pos : 0 < Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 :=
          div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hτT))
            (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hσT))
        unfold earlyIntegrand earlyProjRHS
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hJ.t0_pos, wienerLineDilate0_norm_eq hγ_pos]
        have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) hσT
        have h0 := (hrhs_bounds hh hσt le_rfl (by simp)).1
        have htr : ‖wienerLineTrunc (Lambda1 L1 j)
            (earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax
              (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
              (fun q => (h.V0 (σ * t0 h) q).1) (fun q => (h.V0 (σ * t0 h) q).2) 0)‖ ≤ (1 / (2 * lv.Q)) * Re :=
          (wienerLineTrunc_norm_le _ _).trans <| by
            rw [hRb_slow, hd_slow, earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn]
            exact h0
        have ht0_le_Q : t0 h ≤ lv.Q := hJ.t0_lt.le.trans hT_le_Q
        calc t0 h * ‖wienerLineTrunc (Lambda1 L1 j) _‖
            ≤ lv.Q * ((1 / (2 * lv.Q)) * Re) := mul_le_mul ht0_le_Q htr (norm_nonneg _) hQ_pos.le
          _ = (1 / 2) * Re := by field_simp [hQ_pos.ne'])
    refine hbd.trans ?_
    rw [sub_zero, abs_of_nonneg τ'.2.1]
    calc (1 / 2) * Re * (τ' : ℝ) ≤ (1 / 2) * Re * 1 := mul_le_mul_of_nonneg_left τ'.2.2 (by positivity)
      _ = (1 - (1 / 2 : ℝ)) * Re := by ring
  -- (3) `Te_lip`
  have hTe_lip : ∀ h ∈ 𝒦, ∀ u v : EarlySpace P m, ‖u‖ ≤ Re → ‖v‖ ≤ Re →
      ‖TeFun ϱ hP m L1 j t0 h u - TeFun ϱ hP m L1 j t0 h v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro h hh u v hu hv
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hcu := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
    have hcv := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hv
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro τ'
    change ‖TeFun ϱ hP m L1 j t0 h u τ' - TeFun ϱ hP m L1 j t0 h v τ'‖ ≤ _
    rw [TeFun_apply hcu.2.2 τ', TeFun_apply hcv.2.2 τ']
    unfold TeRaw
    have hInt_u : IntervalIntegrable (fun σ => earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) volume 0 τ' :=
      (contOn_slice_snd hcu.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)).intervalIntegrable_of_Icc τ'.2.1
    have hInt_v : IntervalIntegrable (fun σ => earlyIntegrand ϱ hP m L1 j t0 h v τ' σ) volume 0 τ' :=
      (contOn_slice_snd hcv.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)).intervalIntegrable_of_Icc τ'.2.1
    rw [← intervalIntegral.integral_sub hInt_u hInt_v]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τ' : ℝ))
      (C := (1 / 2) * ‖u - v‖)
      (f := fun σ => earlyIntegrand ϱ hP m L1 j t0 h u τ' σ - earlyIntegrand ϱ hP m L1 j t0 h v τ' σ) (fun σ hσ => by
        rw [Set.uIoc_of_le τ'.2.1] at hσ
        have hσt : σ * t0 h ∈ Icc 0 (t0 h) := ⟨mul_nonneg hσ.1.le hJ.t0_pos.le,
          mul_le_of_le_one_left hJ.t0_pos.le (hσ.2.trans τ'.2.2)⟩
        have hσT : σ * t0 h ∈ Icc 0 lv.T := ⟨hσt.1, hσt.2.trans hJ.t0_lt.le⟩
        have hτT : (τ' : ℝ) * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg τ'.2.1 hJ.t0_pos.le,
          (mul_le_of_le_one_left hJ.t0_pos.le τ'.2.2).trans hJ.t0_lt.le⟩
        have hγ_pos : 0 < Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 :=
          div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hτT))
            (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hσT))
        unfold earlyIntegrand earlyProjRHS
        rw [← smul_sub, ← wienerLineDilate0_sub hγ_pos, ← wienerLineTrunc_sub, norm_smul,
          Real.norm_eq_abs, abs_of_pos hJ.t0_pos, wienerLineDilate0_norm_eq hγ_pos]
        have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) hσT
        have hlip := (hrhs_bounds hh hσt le_rfl (by simp)).2 (u (clamp01 σ)) (v (clamp01 σ))
          ((ContinuousMap.norm_coe_le_norm u _).trans hu) ((ContinuousMap.norm_coe_le_norm v _).trans hv)
        have htr : ‖wienerLineTrunc (Lambda1 L1 j)
            (earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax
              (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
              (fun q => (h.V0 (σ * t0 h) q).1) (fun q => (h.V0 (σ * t0 h) q).2) (u (clamp01 σ)) -
            earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax
              (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
              (fun q => (h.V0 (σ * t0 h) q).1) (fun q => (h.V0 (σ * t0 h) q).2) (v (clamp01 σ)))‖ ≤ (1 / (2 * lv.Q)) * ‖u - v‖ :=
          (wienerLineTrunc_norm_le _ _).trans <| by
            rw [hRb_slow, hd_slow,
              earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn,
              earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn]
            exact hlip.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u - v) (clamp01 σ)) (by positivity))
        have ht0_le_Q : t0 h ≤ lv.Q := hJ.t0_lt.le.trans hT_le_Q
        calc t0 h * ‖wienerLineTrunc (Lambda1 L1 j) _‖
            ≤ lv.Q * ((1 / (2 * lv.Q)) * ‖u - v‖) := mul_le_mul ht0_le_Q htr (norm_nonneg _) hQ_pos.le
          _ = (1 / 2) * ‖u - v‖ := by field_simp [hQ_pos.ne'])
    refine hbd.trans ?_
    rw [sub_zero, abs_of_nonneg τ'.2.1]
    exact mul_le_of_le_one_right (by positivity) τ'.2.2
  -- (4) `Te_sym`
  have hTe_sym : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ EarlySym P m L1 j →
      TeFun ϱ hP m L1 j t0 h u ∈ EarlySym P m L1 j := by
    intro h hh u hu husym τ'
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hcu := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
    rw [TeFun_apply hcu.2.2 τ']
    unfold TeRaw
    have hcurve_cont : ContinuousOn (fun σ => earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) (Icc 0 τ') :=
      contOn_slice_snd hcu.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)
    have hpt : ∀ σ ∈ Icc (0 : ℝ) τ',
        IsRealLine (earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) ∧
        IsOddLine (earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) ∧
        HasFreqSupportLine Λmax (earlyIntegrand ϱ hP m L1 j t0 h u τ' σ) := fun σ hσ => by
      have hσT : σ * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hσ.1 hJ.t0_pos.le,
        (mul_le_of_le_one_left hJ.t0_pos.le (hσ.2.trans τ'.2.2)).trans hJ.t0_lt.le⟩
      have hτT : (τ' : ℝ) * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg τ'.2.1 hJ.t0_pos.le,
        (mul_le_of_le_one_left hJ.t0_pos.le τ'.2.2).trans hJ.t0_lt.le⟩
      have hγ_pos : 0 < Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 :=
        div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hτT))
          (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hσT))
      have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) hσT
      have hu_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax (u (clamp01 σ))‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left ((wienerLineTrunc_norm_le _ _).trans ((ContinuousMap.norm_coe_le_norm u _).trans hu))
          (diffLineFactor_pos _ _ _ _ _).le).trans hRe_pot
      have hsym_σ := husym (clamp01 σ)
      unfold earlyIntegrand earlyProjRHS
      dsimp only
      rw [hRb_slow, hd_slow, earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn]
      have hR_real := earlyRHS_isReal (by omega) hP le_rfl ϱ hRb_pos hΛ₀_pos.le hd_ge1 Λmax
        (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
        hc.1.1.continuousOn hc.1.2.continuousOn hsym_σ.1 hu_pot
      have hR_odd := earlyRHS_isOdd (by omega) hP le_rfl ϱ hRb_pos hΛ₀_pos.le hd_ge1 Λmax
        (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
        hc.1.1.continuousOn hc.1.2.continuousOn hc.2.1.1 hc.2.1.2 hsym_σ.2.1 hu_pot
      refine ⟨isRealLine_smul _ (wienerLineDilate0_isReal hγ_pos (wienerLineTrunc_isReal _ hR_real)),
        isOddLine_smul _ (wienerLineDilate0_isOdd hγ_pos (wienerLineTrunc_isOdd _ hR_odd)), ?_⟩
      -- Frequency support: `Λ₁ / (g(τ t₀)² / g(σ t₀)²) = (g(σ t₀) / g(τ t₀))² * Λ₁ ≤ L² * Λ₁ = Λmax`!
      have hrat : Frame.g h.F (σ * t0 h) / Frame.g h.F (τ' * t0 h) ≤ lv.L :=
        hadm.old.ratio (σ * t0 h) (τ' * t0 h) hσT.1 (mul_le_mul_of_nonneg_right hσ.2 hJ.t0_pos.le) hτT.2
      have hΛ_le : Lambda1 L1 j / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) ≤ Λmax := by
        have heq : Lambda1 L1 j / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) =
            (Frame.g h.F (σ * t0 h) / Frame.g h.F (τ' * t0 h)) ^ 2 * Lambda1 L1 j := by
          have hg1 : Frame.g h.F (τ' * t0 h) ≠ 0 := (hadm.old.flow.g_pos hadm.old.trace hτT).ne'
          have hg2 : Frame.g h.F (σ * t0 h) ≠ 0 := (hadm.old.flow.g_pos hadm.old.trace hσT).ne'
          field_simp [hg1, hg2]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by
          exact div_nonneg (hadm.old.flow.g_pos hadm.old.trace hσT).le (hadm.old.flow.g_pos hadm.old.trace hτT).le) hrat 2)
          hΛ₁_pos.le
      set rhs_el : WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
        earlyRHS hP le_rfl ϱ hRb_pos hΛ₀_pos.le d Λmax
          (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h))
          hc.1.1.continuousOn hc.1.2.continuousOn (u (clamp01 σ))
      have hsupp1 := hasFreqSupportLine_mono hΛ_le
        (wienerLineDilate0_hasFreqSupport hγ_pos (wienerLineTrunc_hasFreqSupport (Lambda1 L1 j) rhs_el))
      filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_smul (t0 h)
        (wienerLineDilate0 (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
          (wienerLineTrunc (Lambda1 L1 j) rhs_el))), hsupp1] with ξ h1 h2 hgt
      rw [h1, Pi.smul_apply, h2 hgt, smul_zero]
    exact ⟨isRealLine_intervalIntegral τ'.2.1 hcurve_cont fun σ hσ => (hpt σ hσ).1,
      isOddLine_intervalIntegral τ'.2.1 hcurve_cont fun σ hσ => (hpt σ hσ).2.1,
      hasFreqSupportLine_intervalIntegral τ'.2.1 hcurve_cont fun σ hσ => (hpt σ hσ).2.2⟩
  -- (5) `Te_cont`
  have hTe_cont : ∀ (hn : ℕ → StripInput) (h : StripInput),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      ∀ u : EarlySpace P m, ‖u‖ ≤ Re →
        Tendsto (fun n => TeFun ϱ hP m L1 j t0 (hn n) u) atTop (𝓝 (TeFun ϱ hP m L1 j t0 h u)) :=
    fun hn h hhn hh hconv u hu =>
      earlyInst_Te_cont ϱ hP hτ hCV hL1 (lt_of_lt_of_le hlamlo hlam_lo) h𝒦 hRb_eq hd_eq
        hRb_pos hd_ge1 hCp_nn hCp hRe_pot hn h hhn hh hconv u hu
  -- (6) Weighted-strip invariance `early_fixed_point_weight`: ANY fixed point `u = Te h u` with `‖u‖ ≤ Re`
  -- lies in `EarlySym` AND satisfies `lineWeightENorm (rhoEarly L1 j g (τ * t0 h)) (u τ) ≤ ofReal Re`!
  have hweight : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, TeFun ϱ hP m L1 j t0 h u = u → ‖u‖ ≤ Re →
      u ∈ EarlySym P m L1 j ∧ ∀ τ' : Icc (0 : ℝ) 1,
        lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (u τ') ≤ ENNReal.ofReal Re := by
    intro h hh u hfix hu
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    obtain ⟨hg_cont, _, _, _⟩ := frame_early_cont hadm.old
    have hsw := early_strip_width_props L1 j hg_cont (fun t ht => hadm.old.flow.g_pos hadm.old.trace ht) hadm.old.ratio
    let W : Set (EarlySpace P m) :=
      EarlySym P m L1 j ∩ {v : EarlySpace P m | ∀ τ' : Icc (0 : ℝ) 1,
        lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (v τ') ≤ ENNReal.ofReal Re}
    have h0W : (0 : EarlySpace P m) ∈ W := ⟨hSe_zero, fun τ' => by
      change lineWeightENorm _ (0 : WienerLine 0 (JetC (m + 2) P.lo P.hi)) ≤ _
      unfold lineWeightENorm
      have h0 : ∀ᵐ ξ ∂volume, ENNReal.ofReal (exp (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h) * |ξ|)) *
          ‖((0 : WienerLine 0 (JetC (m + 2) P.lo P.hi)) : ℝ → JetC (m + 2) P.lo P.hi) ξ‖ₑ = 0 := by
        filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_zero (JetC (m + 2) P.lo P.hi) 1 (lineWeightMeasure 0))]
          with ξ hξ
        rw [hξ, Pi.zero_apply, eNorm_zero, mul_zero]
      exact (lintegral_congr_ae h0).trans_le (by simp)⟩
    have hW_closed : IsClosed W := by
      refine hSe_closed.inter ?_
      have heq : {v : EarlySpace P m | ∀ τ' : Icc (0 : ℝ) 1,
            lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (v τ') ≤ ENNReal.ofReal Re} =
          ⋂ τ' : Icc (0 : ℝ) 1, (fun v : EarlySpace P m => v τ') ⁻¹'
            {f | lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) f ≤ ENNReal.ofReal Re} := by
        ext v; simp
      rw [heq]
      exact isClosed_iInter fun τ' =>
        (isClosed_lineWeightENorm_le _ _).preimage
          (continuous_eval_const τ' : Continuous (fun v : EarlySpace P m => v τ'))
    have hW_inv : ∀ v : EarlySpace P m, ‖v‖ ≤ Re → v ∈ W → TeFun ϱ hP m L1 j t0 h v ∈ W := by
      intro v hv hvW
      refine ⟨hTe_sym h hh v hv hvW.1, fun τ' => ?_⟩
      have hcv := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hv
      rw [TeFun_apply hcv.2.2 τ']
      unfold TeRaw
      set ρ_τ := rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)
      have hτT : (τ' : ℝ) * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg τ'.2.1 hJ.t0_pos.le,
        (mul_le_of_le_one_left hJ.t0_pos.le τ'.2.2).trans hJ.t0_lt.le⟩
      have hρτ_nn : 0 ≤ ρ_τ := le_trans (div_nonneg (div_nonneg hD_pos.le (rpow_nonneg hQ_pos.le _)) (sq_nonneg _)) (hsw.2 _ hτT).1
      have hcurve_cont : ContinuousOn (fun σ => earlyIntegrand ϱ hP m L1 j t0 h v τ' σ) (Icc 0 τ') :=
        contOn_slice_snd hcv.2.1 τ'.2 (Icc_subset_Icc_right τ'.2.2)
      have hcurve_supp : ∀ σ ∈ Icc (0 : ℝ) τ', HasFreqSupportLine Λmax (earlyIntegrand ϱ hP m L1 j t0 h v τ' σ) := by
        intro σ hσ
        have hσT : σ * t0 h ∈ Icc 0 lv.T := ⟨mul_nonneg hσ.1 hJ.t0_pos.le,
          (mul_le_of_le_one_left hJ.t0_pos.le (hσ.2.trans τ'.2.2)).trans hJ.t0_lt.le⟩
        have hγ_pos : 0 < Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 :=
          div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hτT))
            (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hσT))
        have hrat : Frame.g h.F (σ * t0 h) / Frame.g h.F (τ' * t0 h) ≤ lv.L :=
          hadm.old.ratio (σ * t0 h) (τ' * t0 h) hσT.1 (mul_le_mul_of_nonneg_right hσ.2 hJ.t0_pos.le) hτT.2
        have hΛ_le : Lambda1 L1 j / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) ≤ Λmax := by
          have heq : Lambda1 L1 j / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) =
              (Frame.g h.F (σ * t0 h) / Frame.g h.F (τ' * t0 h)) ^ 2 * Lambda1 L1 j := by
            have hg1 : Frame.g h.F (τ' * t0 h) ≠ 0 := (hadm.old.flow.g_pos hadm.old.trace hτT).ne'
            have hg2 : Frame.g h.F (σ * t0 h) ≠ 0 := (hadm.old.flow.g_pos hadm.old.trace hσT).ne'
            field_simp [hg1, hg2]
          rw [heq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by
            exact div_nonneg (hadm.old.flow.g_pos hadm.old.trace hσT).le (hadm.old.flow.g_pos hadm.old.trace hτT).le) hrat 2)
            hΛ₁_pos.le
        unfold earlyIntegrand
        have hsupp_proj : HasFreqSupportLine (Lambda1 L1 j) (earlyProjRHS ϱ hP m L1 j t0 h v σ) := by
          unfold earlyProjRHS; exact wienerLineTrunc_hasFreqSupport (Lambda1 L1 j) _
        have hsupp1 := hasFreqSupportLine_mono hΛ_le (wienerLineDilate0_hasFreqSupport hγ_pos hsupp_proj)
        filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_smul (t0 h)
          (wienerLineDilate0 (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
            (earlyProjRHS ϱ hP m L1 j t0 h v σ))), hsupp1] with ξ h1 h2 hgt
        rw [h1, Pi.smul_apply, h2 hgt, smul_zero]
      have hcurve_wt : ∀ σ ∈ Icc (0 : ℝ) τ',
          lineWeightENorm ρ_τ (earlyIntegrand ϱ hP m L1 j t0 h v τ' σ) ≤ ENNReal.ofReal Re := by
        intro σ hσ
        have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ'.2.2⟩
        have hσt : σ * t0 h ∈ Icc 0 (t0 h) := ⟨mul_nonneg hσ.1 hJ.t0_pos.le, mul_le_of_le_one_left hJ.t0_pos.le hσ1.2⟩
        have hσT : σ * t0 h ∈ Icc 0 lv.T := ⟨hσt.1, hσt.2.trans hJ.t0_lt.le⟩
        have hγ_pos : 0 < Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 :=
          div_pos (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hτT))
            (sq_pos_of_pos (hadm.old.flow.g_pos hadm.old.trace hσT))
        set ρ_σ := rhoEarly L1 j (Frame.g h.F) (σ * t0 h)
        have hρσ_lo : lv.D / lv.Q ^ (42000 : ℝ) / lv.L ^ 2 ≤ ρ_σ := (hsw.2 _ hσT).1
        have hρσ_hi : ρ_σ ≤ lv.D / lv.Q ^ (42000 : ℝ) := (hsw.2 _ hσT).2
        have hρσ_nn : 0 ≤ ρ_σ := le_trans (div_nonneg (div_nonneg hD_pos.le (rpow_nonneg hQ_pos.le _)) (sq_nonneg _)) hρσ_lo
        have hρ_mono : ρ_τ / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) ≤ ρ_σ := by
          have heq : ρ_τ / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2) =
              ρ_τ * (Frame.g h.F (σ * t0 h) ^ 2 / Frame.g h.F (τ' * t0 h) ^ 2) := by
            rw [div_div_eq_mul_div, mul_div_assoc]
          rw [heq]
          exact hsw.1 (σ * t0 h) (τ' * t0 h) hσT.1 (mul_le_mul_of_nonneg_right hσ.2 hJ.t0_pos.le) hτT.2
        -- Lift `v (clamp01 σ)` into `WienerLine ρ_σ` with norm `≤ Re`!
        have hv_wt : lineWeightENorm ρ_σ (v (clamp01 σ)) ≤ ENNReal.ofReal Re := by
          simpa only [clamp01_eq_self hσ1] using hvW.2 ⟨σ, hσ1⟩
        obtain ⟨z_σ, hz_norm, hz_ae, _⟩ := wienerLine_lift_of_weightENorm_le hRe_pos.le (v (clamp01 σ)) hv_wt
        have hz_forget : wienerLineForget hρσ_nn z_σ = v (clamp01 σ) := by
          apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
          filter_upwards [wienerLineForget_ae_eq hρσ_nn z_σ, hz_ae] with ξ h1 h2; rw [h1, h2]
        have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) hσT
        have hρσΛ₀ : ρ_σ * Lambda0 L1 j ≤ 1 := (hec L1 j hL1 hj hL_ec ρ_σ hρσ_lo hρσ_hi).1
        have hz_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax z_σ‖ ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left ((wienerLineTrunc_norm_le _ _).trans hz_norm)
            (diffLineFactor_pos _ _ _ _ _).le).trans hRe_pot
        set G_ρ : WienerLine ρ_σ (JetC (m + 2) P.lo P.hi) :=
          wienerLineTrunc (Lambda1 L1 j) (earlyRHS hP hρσ_nn ϱ hRb_pos hΛ₀_pos.le d Λmax
            (Frame.bStar h.M h.F (σ * t0 h)) (lv.nu h.F (σ * t0 h)) hc.1.1.continuousOn hc.1.2.continuousOn z_σ)
        have hG_forget : wienerLineForget hρσ_nn G_ρ = earlyProjRHS ϱ hP m L1 j t0 h v σ := by
          dsimp only [G_ρ]; unfold earlyProjRHS; dsimp only
          rw [wienerLineForget_trunc,
            earlyRHS_forget (by omega) hP hρσ_nn ϱ hRb_pos hΛ₀_pos.le hd_ge1 Λmax _ _ _ _ z_σ hz_pot,
            hz_forget, hRb_slow, hd_slow,
            earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn]
        have hG_norm : ‖G_ρ‖ ≤ Re / lv.Q := by
          have hb := hrhs_bounds hh hσt hρσ_nn hρσΛ₀
          have h1 := hb.1
          have h2 := hb.2 z_σ 0 hz_norm (by simpa using hRe_pos.le)
          rw [sub_zero] at h2
          have h3 : ‖earlyRHS hP hρσ_nn ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F (σ * t0 h))
              (lv.nu h.F (σ * t0 h)) hc.1.1.continuousOn hc.1.2.continuousOn z_σ‖ ≤
              (1 / (2 * lv.Q)) * Re + (1 / (2 * lv.Q)) * Re := by
            have htri := norm_le_insert' (earlyRHS hP hρσ_nn ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F (σ * t0 h))
              (lv.nu h.F (σ * t0 h)) hc.1.1.continuousOn hc.1.2.continuousOn z_σ)
              (earlyRHS hP hρσ_nn ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F (σ * t0 h))
              (lv.nu h.F (σ * t0 h)) hc.1.1.continuousOn hc.1.2.continuousOn 0)
            have h4 : (1 / (2 * lv.Q)) * ‖z_σ‖ ≤ (1 / (2 * lv.Q)) * Re :=
              mul_le_mul_of_nonneg_left hz_norm (by positivity)
            linarith only [htri, h1, h2, h4]
          refine (wienerLineTrunc_norm_le _ _).trans (h3.trans_eq ?_)
          field_simp [hQ_pos.ne']; ring
        -- Scale by `t0 h ≤ lv.Q` and dilate by `γ`!
        unfold earlyIntegrand
        have hsmul_wt : lineWeightENorm ρ_τ (t0 h • wienerLineDilate0 (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
            (earlyProjRHS ϱ hP m L1 j t0 h v σ)) =
            ENNReal.ofReal (t0 h) * lineWeightENorm ρ_τ (wienerLineDilate0 (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
              (earlyProjRHS ϱ hP m L1 j t0 h v σ)) := by
          unfold lineWeightENorm
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae ?_
          filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_smul (t0 h)
            (wienerLineDilate0 (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
              (earlyProjRHS ϱ hP m L1 j t0 h v σ)))] with ξ hξ
          rw [hξ, Pi.smul_apply, eNorm_smul, Real.eNorm_eq_ofReal hJ.t0_pos.le, mul_left_comm]
        rw [hsmul_wt, wienerLineDilate0_lineWeightENorm_eq hγ_pos]
        calc ENNReal.ofReal (t0 h) * lineWeightENorm (ρ_τ / (Frame.g h.F (τ' * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2))
                (earlyProjRHS ϱ hP m L1 j t0 h v σ)
            ≤ ENNReal.ofReal (t0 h) * lineWeightENorm ρ_σ (earlyProjRHS ϱ hP m L1 j t0 h v σ) := by
              gcongr; exact lineWeightENorm_mono_rho hρ_mono _
          _ = ENNReal.ofReal (t0 h) * ENNReal.ofReal ‖G_ρ‖ := by rw [← hG_forget, lineWeightENorm_forget hρσ_nn]
          _ = ENNReal.ofReal (t0 h * ‖G_ρ‖) := (ENNReal.ofReal_mul hJ.t0_pos.le).symm
          _ ≤ ENNReal.ofReal Re := ENNReal.ofReal_le_ofReal <| by
              calc t0 h * ‖G_ρ‖ ≤ lv.Q * (Re / lv.Q) := mul_le_mul (hJ.t0_lt.le.trans hT_le_Q) hG_norm (norm_nonneg _) hQ_pos.le
                _ = Re := mul_div_cancel₀ _ hQ_pos.ne'
      refine (lineWeightENorm_intervalIntegral_le hρτ_nn τ'.2.1 hRe_pos.le hcurve_cont hcurve_supp hcurve_wt).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hRe_pos.le τ'.2.2)
    -- Apply `slow_picard_contraction` on `{h}` with `S_sym := W`!
    obtain ⟨sol, hsol, _, _⟩ := slow_picard_contraction (ι := StripInput) (X := EarlySpace P m)
      (𝒦 := {h}) (S_sym := W) (T := TeFun ϱ hP m L1 j t0) (R := Re) (θ := 1 / 2)
      hRe_pos.le (by norm_num) (by norm_num) h0W hW_closed
      (fun h' hh' => hh' ▸ hTe_zero h hh)
      (fun h' hh' => hh' ▸ hTe_lip h hh)
      (fun h' hh' => hh' ▸ hW_inv)
    have hspec := hsol h (Set.mem_singleton h)
    have hu_eq : u = sol h := hspec.2.2.2.2 u hu hfix
    rw [hu_eq]; exact hspec.2.2.2.1
  exact ⟨hSe_zero, hSe_closed, hRe_pos.le, hTe_zero, hTe_lip, hTe_sym, hTe_cont, hweight⟩

/-! ### 4. Part 2 of `(B5.2)`: Physical graph evaluation, `C¹`, PDE, residual & convergence -/

/-- Joint continuity of `(t, x) ↦ wienerLineEval (G t) x` for a continuous band-limited curve
`G : Icc a b → WienerLine 0 F`. -/
private lemma contOn_wienerLineEval_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {a b Λ : ℝ} (hab : a ≤ b) (hΛ : 0 ≤ Λ) {G : ℝ → WienerLine 0 F}
    (hG : ContinuousOn G (Icc a b)) (hGs : ∀ t ∈ Icc a b, HasFreqSupportLine Λ (G t)) :
    ContinuousOn (fun p : ℝ × ℝ => wienerLineEval (G p.1) p.2) (Icc a b ×ˢ univ) := by
  obtain ⟨t_m, _, hG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hG.norm
  set MG : ℝ := ‖G t_m‖ + 1
  have hMG_nn : 0 ≤ MG := by positivity
  intro ⟨t₁, x₁⟩ ⟨ht₁, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hG t₁ ht₁) (ε / 2) (by positivity)
  set δ₂ : ℝ := ε / (2 * (2 * π * Λ * MG + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun ⟨t₂, x₂⟩ ⟨ht₂, _⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hG2_le : ‖G t₂‖ ≤ MG := (hG_max ht₂).trans (by linarith only [])
  have heval_le : ∀ (f : WienerLine 0 F) (x : ℝ), ‖wienerLineEval f x‖ ≤ ‖f‖ := fun f x => by
    have h1 := (wienerLineEvalCLM (F := F) le_rfl x).le_opNorm f
    have h2 : ‖wienerLineEvalCLM (F := F) le_rfl x‖ ≤ 1 :=
      LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  have hp1 : ‖wienerLineEval (G t₂) x₂ - wienerLineEval (G t₂) x₁‖ ≤ ε / 2 := by
    have hcd := wienerLineEval_bandLimited_contDiff_and_deriv le_rfl hΛ (G t₂) (hGs t₂ ht₂)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := wienerLineEval (G t₂)) (s := univ)
      (C := 2 * π * Λ * ‖G t₂‖)
      (fun x _ => (hcd.2.2 x).differentiableAt)
      (fun x _ => by
        rw [(hcd.2.2 x).deriv]
        exact (heval_le _ x).trans (wienerLineDeriv_norm_le hΛ _))
      convex_univ (mem_univ x₁) (mem_univ x₂)
    refine hmvt.trans ?_
    have hdx : |x₂ - x₁| < δ₂ := by simpa [Real.dist_eq] using hdist.2.trans_le (min_le_right _ _)
    have h2piL : 0 ≤ 2 * π * Λ := by positivity
    calc 2 * π * Λ * ‖G t₂‖ * ‖x₂ - x₁‖
        ≤ (2 * π * Λ * MG + 1) * δ₂ := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul (by nlinarith only [h2piL, hG2_le]) hdx.le (abs_nonneg _) (by positivity)
      _ = ε / 2 := by dsimp only [δ₂]; field_simp [show 2 * π * Λ * MG + 1 ≠ 0 by positivity]
  have hp2 : ‖wienerLineEval (G t₂) x₁ - wienerLineEval (G t₁) x₁‖ < ε / 2 := by
    have hsub : wienerLineEval (G t₂) x₁ - wienerLineEval (G t₁) x₁ = wienerLineEval (G t₂ - G t₁) x₁ :=
      ((wienerLineEvalCLM le_rfl x₁).map_sub (G t₂) (G t₁)).symm
    rw [hsub]
    exact (heval_le _ x₁).trans_lt (by
      simpa [dist_eq_norm] using h1 ht₂ (hdist.1.trans_le (min_le_left _ _)))
  rw [dist_eq_norm]
  have htri : wienerLineEval (G t₂) x₂ - wienerLineEval (G t₁) x₁ =
      (wienerLineEval (G t₂) x₂ - wienerLineEval (G t₂) x₁) +
      (wienerLineEval (G t₂) x₁ - wienerLineEval (G t₁) x₁) := by abel
  rw [htri]; exact (norm_add_le _ _).trans_lt (by linarith only [hp1, hp2])

/-- Fixed-characteristic dilated RHS `s ↦ D_{1 / g(s)^2} (earlyProjRHS ... (s / t0 h))`. -/
private def earlyRhsT (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (s : ℝ) :
    WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
  wienerLineDilate0 (Frame.g h.F s ^ 2)⁻¹ (earlyProjRHS ϱ hP m L1 j t0 h u (s / t0 h))

/-- Fixed-characteristic curve `t ↦ ∫ s in 0..t, earlyRhsT ... s`. -/
private def earlyZtilde (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) (L1 : ℝ) (j : ℕ)
    (t0 : StripInput → ℝ) (h : StripInput) (u : EarlySpace P m) (t : ℝ) :
    WienerLine 0 (JetC (m + 2) P.lo P.hi) :=
  ∫ s in (0 : ℝ)..t, earlyRhsT ϱ hP m L1 j t0 h u s

/-- Basic regularity, frequency support, derivative, and pullback identity for `earlyZtilde`. -/
private lemma earlyInst_Ztilde_basic (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j m : ℕ}
    {t0 : StripInput → ℝ} {cf : Coeffs} {h : StripInput} {Rb d : ℝ}
    (hL1 : 1 ≤ L1) (hCV : 0 < CV)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) cf)
    (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hRb_pos : 0 < Rb) (hd_ge1 : 1 ≤ d)
    (hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi ((level L1 j).L ^ 2 * Lambda1 L1 j) 1 *
      ((level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ)) ≤ 1 / 2)
    (u : EarlySpace P m) (hfix : TeFun ϱ hP m L1 j t0 h u = u)
    (hu : ‖u‖ ≤ (level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ))
    (husym : u ∈ EarlySym P m L1 j) :
    ∃ Λtilde ≥ 0,
      ContinuousOn (earlyRhsT ϱ hP m L1 j t0 h u) (Icc 0 (t0 h)) ∧
      (∀ s ∈ Icc 0 (t0 h), HasFreqSupportLine Λtilde (earlyRhsT ϱ hP m L1 j t0 h u s)) ∧
      (∀ t ∈ Icc 0 (t0 h), HasFreqSupportLine Λtilde (earlyZtilde ϱ hP m L1 j t0 h u t)) ∧
      (∀ t ∈ Icc 0 (t0 h), HasDerivWithinAt (earlyZtilde ϱ hP m L1 j t0 h u) (earlyRhsT ϱ hP m L1 j t0 h u t) (Icc 0 (t0 h)) t) ∧
      (∀ t ∈ Icc 0 (t0 h), ∀ X : ℝ,
        wienerLineEval (wienerLineTrunc ((level L1 j).L ^ 2 * Lambda1 L1 j) (u (clamp01 (t / t0 h)))) X =
          wienerLineEval (earlyZtilde ϱ hP m L1 j t0 h u t) (X / Frame.g h.F t ^ 2)) := by
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Λmax : ℝ := lv.L ^ 2 * Lambda1 L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hΛ₁_pos : 0 < Lambda1 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hcu := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
  obtain ⟨hg_cont, _, _, _⟩ := frame_early_cont hadm.old
  have hsubT : Icc 0 (t0 h) ⊆ Icc 0 lv.T := Icc_subset_Icc_right hJ.t0_lt.le
  have hg_pos_0 : ∀ t ∈ Icc 0 (t0 h), 0 < Frame.g h.F t := fun t ht => hadm.old.flow.g_pos hadm.old.trace (hsubT ht)
  obtain ⟨t_max, _, hg_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hJ.t0_pos.le) (hg_cont.mono hsubT)
  set Mg : ℝ := Frame.g h.F t_max
  have hMg_pos : 0 < Mg := lt_of_lt_of_le (hg_pos_0 0 (left_mem_Icc.2 hJ.t0_pos.le)) (hg_max (left_mem_Icc.2 hJ.t0_pos.le))
  set Λtilde : ℝ := Mg ^ 2 * Lambda1 L1 j
  have hΛtilde_nn : 0 ≤ Λtilde := by positivity
  let g_inv2 : ℝ → ℝ := fun s => (Frame.g h.F s ^ 2)⁻¹
  have hginv2_cont : ContinuousOn g_inv2 (Icc 0 (t0 h)) :=
    ((hg_cont.mono hsubT).pow 2).inv₀ fun s hs => (sq_pos_of_pos (hg_pos_0 s hs)).ne'
  let rhs_t : ℝ → WienerLine 0 (JetC (m + 2) P.lo P.hi) := fun s =>
    wienerLineDilate0 (g_inv2 s) (earlyProjRHS ϱ hP m L1 j t0 h u (s / t0 h))
  have hmap01 : MapsTo (fun s : ℝ => s / t0 h) (Icc 0 (t0 h)) (Icc 0 1) := fun s hs =>
    ⟨div_nonneg hs.1 hJ.t0_pos.le, (div_le_one hJ.t0_pos).2 hs.2⟩
  have hrhs_t_cont : ContinuousOn rhs_t (Icc 0 (t0 h)) := by
    have h1 := hcu.1.comp (continuous_id.div_const (t0 h)).continuousOn hmap01
    exact contOn_comp_pair wienerLineDilate0_continuousOn hginv2_cont h1
      fun s hs => ⟨inv_pos.2 (sq_pos_of_pos (hg_pos_0 s hs)), trivial⟩
  have hrhs_t_supp : ∀ s ∈ Icc 0 (t0 h), HasFreqSupportLine Λtilde (rhs_t s) := fun s hs => by
    have hpos : 0 < g_inv2 s := inv_pos.2 (sq_pos_of_pos (hg_pos_0 s hs))
    have h1 : HasFreqSupportLine (Lambda1 L1 j / g_inv2 s) (rhs_t s) :=
      wienerLineDilate0_hasFreqSupport hpos (wienerLineTrunc_hasFreqSupport (Lambda1 L1 j) _)
    refine hasFreqSupportLine_mono ?_ h1
    dsimp only [g_inv2, Λtilde]
    rw [div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg_pos_0 s hs).le (hg_max hs) 2) hΛ₁_pos.le
  let Ztilde : ℝ → WienerLine 0 (JetC (m + 2) P.lo P.hi) := fun t => ∫ s in (0 : ℝ)..t, rhs_t s
  have hZtilde_supp : ∀ t ∈ Icc 0 (t0 h), HasFreqSupportLine Λtilde (Ztilde t) := fun t ht =>
    hasFreqSupportLine_intervalIntegral ht.1 (hrhs_t_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => hrhs_t_supp s ⟨hs.1, hs.2.trans ht.2⟩)
  have hZtilde_deriv : ∀ t ∈ Icc 0 (t0 h), HasDerivWithinAt Ztilde (rhs_t t) (Icc 0 (t0 h)) t := fun t ht => by
    let rhs_ext : ℝ → WienerLine 0 (JetC (m + 2) P.lo P.hi) := fun s => rhs_t ((clamp01 (s / t0 h) : ℝ) * t0 h)
    have hclamp_map : ∀ s : ℝ, (clamp01 (s / t0 h) : ℝ) * t0 h ∈ Icc 0 (t0 h) := fun s =>
      ⟨mul_nonneg (clamp01 _).2.1 hJ.t0_pos.le, mul_le_of_le_one_left hJ.t0_pos.le (clamp01 _).2.2⟩
    have hcont_ext : Continuous rhs_ext :=
      hrhs_t_cont.comp_continuous ((continuous_subtypeVal.comp (clamp01_continuous.comp (continuous_id.div_const _))).mul continuous_const) hclamp_map
    have heq_on : ∀ s ∈ Icc 0 (t0 h), rhs_ext s = rhs_t s := fun s hs => by
      dsimp only [rhs_ext]; rw [clamp01_eq_self (hmap01 hs), div_mul_cancel₀ _ hJ.t0_pos.ne']
    have hderiv_ext : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, rhs_ext s) (rhs_ext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont_ext.intervalIntegrable 0 t)
        (hcont_ext.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_ext.continuousAt
    have hZ_eq : ∀ x ∈ Icc 0 (t0 h), (∫ s in (0 : ℝ)..x, rhs_ext s) = Ztilde x := fun x hx =>
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le hx.1] at hs; exact heq_on s ⟨hs.1, hs.2.trans hx.2⟩
    rw [heq_on t ht] at hderiv_ext
    exact hderiv_ext.hasDerivWithinAt.congr (fun x hx => (hZ_eq x hx).symm) (hZ_eq t ht).symm
  have hZtilde_pullback : ∀ t ∈ Icc 0 (t0 h), ∀ X : ℝ,
      wienerLineEval (wienerLineTrunc Λmax (u (clamp01 (t / t0 h)))) X =
        wienerLineEval (Ztilde t) (X / Frame.g h.F t ^ 2) := by
    intro t ht X
    have hτ_mem : t / t0 h ∈ Icc (0 : ℝ) 1 := hmap01 ht
    rw [wienerLineTrunc_eq_self_of_hasFreqSupport (husym _).2.2,
      clamp01_eq_self hτ_mem, ← hfix, TeFun_apply hcu.2.2]
    unfold TeRaw
    have hInt1 : IntervalIntegrable (fun σ => earlyIntegrand ϱ hP m L1 j t0 h u (t / t0 h) σ) volume 0 (t / t0 h) :=
      (contOn_slice_snd hcu.2.1 hτ_mem (Icc_subset_Icc_right hτ_mem.2)).intervalIntegrable_of_Icc hτ_mem.1
    have hInt2 : IntervalIntegrable rhs_t volume 0 t :=
      (hrhs_t_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [wienerLineEval_intervalIntegral le_rfl hInt1 X, wienerLineEval_intervalIntegral le_rfl hInt2]
    have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := t / t0 h) (c := t0 h)
      (f := fun s => wienerLineEval (rhs_t s) (X / Frame.g h.F t ^ 2)) hJ.t0_pos.ne'
    rw [zero_mul, div_mul_cancel₀ _ hJ.t0_pos.ne'] at hsub
    have hsub' : ∫ s in (0 : ℝ)..t, wienerLineEval (rhs_t s) (X / Frame.g h.F t ^ 2) =
        (t0 h) • ∫ σ in (0 : ℝ)..(t / t0 h), wienerLineEval (rhs_t (σ * t0 h)) (X / Frame.g h.F t ^ 2) := by
      have h1 := congrArg (fun z => (t0 h) • z) hsub.symm
      simpa [smul_smul, mul_inv_cancel₀ hJ.t0_pos.ne'] using h1
    rw [hsub', ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [Set.uIcc_of_le hτ_mem.1] at hσ
    have hσt : σ * t0 h ∈ Icc 0 (t0 h) := ⟨mul_nonneg hσ.1 hJ.t0_pos.le,
      ((mul_le_mul_of_nonneg_right hσ.2 hJ.t0_pos.le).trans_eq (div_mul_cancel₀ _ hJ.t0_pos.ne')).trans ht.2⟩
    have hγ1 : 0 < Frame.g h.F (t / t0 h * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2 := by
      rw [div_mul_cancel₀ _ hJ.t0_pos.ne']
      exact div_pos (sq_pos_of_pos (hg_pos_0 t ht)) (sq_pos_of_pos (hg_pos_0 _ hσt))
    have hγ2 : 0 < g_inv2 (σ * t0 h) := inv_pos.2 (sq_pos_of_pos (hg_pos_0 _ hσt))
    unfold earlyIntegrand
    dsimp only [rhs_t, g_inv2]
    have hsm : wienerLineEval ((t0 h) • wienerLineDilate0 (Frame.g h.F (t / t0 h * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
        (earlyProjRHS ϱ hP m L1 j t0 h u σ)) X =
        (t0 h) • wienerLineEval (wienerLineDilate0 (Frame.g h.F (t / t0 h * t0 h) ^ 2 / Frame.g h.F (σ * t0 h) ^ 2)
        (earlyProjRHS ϱ hP m L1 j t0 h u σ)) X :=
      (wienerLineEvalCLM le_rfl X).map_smul (t0 h) _
    rw [hsm, wienerLineDilate0_eval hγ1, wienerLineDilate0_eval hγ2,
      div_mul_cancel₀ _ hJ.t0_pos.ne', mul_div_cancel_right₀ _ hJ.t0_pos.ne']
    congr 2
    dsimp only [g_inv2]
    have hgt0 : Frame.g h.F t ≠ 0 := (hg_pos_0 t ht).ne'
    have hgs0 : Frame.g h.F (σ * t0 h) ≠ 0 := (hg_pos_0 _ hσt).ne'
    field_simp [hgt0, hgs0]
  exact ⟨Λtilde, hΛtilde_nn, hrhs_t_cont, hrhs_t_supp, hZtilde_supp, hZtilde_deriv, hZtilde_pullback⟩

/-- Continuity of `wienerLineDeriv Λ` composed with a continuous curve (polymorphic in `F` to avoid
expensive `TopologicalSpace` unification on `WienerLine 0 (JetC ...)`). -/
private lemma wienerLineDeriv_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] {ρ Λ : ℝ} (hΛ : 0 ≤ Λ) {s : Set ℝ} {G : ℝ → WienerLine ρ F}
    (hG : ContinuousOn G s) :
    ContinuousOn (fun t => wienerLineDeriv Λ (G t)) s := by
  have hlip : LipschitzWith ⟨2 * π * Λ, by positivity⟩ (wienerLineDeriv Λ : WienerLine ρ F → WienerLine ρ F) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, ← wienerLineDeriv_sub]
      exact wienerLineDeriv_norm_le hΛ _
  exact hlip.continuous.comp_continuousOn hG

private lemma contOn_of_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set ℝ} {Z R : ℝ → X} (h : ∀ t ∈ s, HasDerivWithinAt Z (R t) s t) :
    ContinuousOn Z s :=
  fun t ht => (h t ht).continuousWithinAt

private lemma wienerLineDeriv_hasFreqSupportLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] {ρ Λ : ℝ} (a : WienerLine ρ F) :
    HasFreqSupportLine Λ (wienerLineDeriv Λ a) := by
  filter_upwards [wienerLineDeriv_ae_eq Λ a] with ξ hξ hgt; rw [hξ]; simp [not_le.2 hgt]

private lemma wienerLineEval_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {ρ : ℝ} (hρ : 0 ≤ ρ) {s : Set ℝ} {t X₀ : ℝ}
    {Z : ℝ → WienerLine ρ F} {R : WienerLine ρ F}
    (hZ : HasDerivWithinAt Z R s t) :
    HasDerivWithinAt (fun σ => wienerLineEval (Z σ) X₀) (wienerLineEval R X₀) s t := by
  have h1 := (wienerLineEvalCLM hρ X₀).hasFDerivAt.comp_hasDerivWithinAt t hZ
  exact h1

/-- Generic `C¹` regularity of `(t, (x, y)) ↦ jetCurveEval (wienerLineEval (Z t)) (x, y)` for any
`C¹` band-limited curve `Z : [0, b] → WienerLine 0 (JetC i lo hi)` with derivative `R`. -/
private lemma wienerLine_curve_c1 {i : ℕ} (hi1 : 1 ≤ i) {lo hi b Λ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hb : 0 < b) (hΛ : 0 ≤ Λ)
    (Z R : ℝ → WienerLine 0 (JetC i lo hi))
    (hR_cont : ContinuousOn R (Icc 0 b))
    (hR_supp : ∀ t ∈ Icc 0 b, HasFreqSupportLine Λ (R t))
    (hZ_supp : ∀ t ∈ Icc 0 b, HasFreqSupportLine Λ (Z t))
    (hZ_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt Z (R t) (Icc 0 b) t) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => jetCurveEval (wienerLineEval (Z a.1)) a.2)
      (Icc 0 b ×ˢ (univ ×ˢ Eset lo hi)) := by
  have hZ_cont : ContinuousOn Z (Icc 0 b) := contOn_of_hasDerivWithinAt hZ_deriv
  have hZx_cont : ContinuousOn (fun t => wienerLineDeriv Λ (Z t)) (Icc 0 b) :=
    wienerLineDeriv_continuousOn (F := JetC i lo hi) (ρ := 0) hΛ hZ_cont
  have hZx_supp : ∀ t ∈ Icc 0 b, HasFreqSupportLine Λ (wienerLineDeriv Λ (Z t)) :=
    fun t _ => wienerLineDeriv_hasFreqSupportLine (F := JetC i lo hi) (ρ := 0) (Z t)
  have h1 := contOn_wienerLineEval_curve (F := JetC i lo hi) hb.le hΛ hZ_cont hZ_supp
  have h2 := contOn_wienerLineEval_curve (F := JetC i lo hi) hb.le hΛ hR_cont hR_supp
  have h3 := contOn_wienerLineEval_curve (F := JetC i lo hi) hb.le hΛ hZx_cont hZx_supp
  have h4 : ∀ t ∈ Icc 0 b, ∀ X₀ : ℝ,
      HasDerivWithinAt (fun σ => wienerLineEval (Z σ) X₀) (wienerLineEval (R t) X₀) (Icc 0 b) t := by
    intro t ht X₀
    have hd := (wienerLineEvalCLM (F := JetC i lo hi) (ρ := 0) le_rfl X₀).hasFDerivAt.comp_hasDerivWithinAt t
      (hZ_deriv t ht)
    exact hd
  have h5 : ∀ t ∈ Icc 0 b, ∀ X₀ : ℝ,
      HasDerivAt (wienerLineEval (Z t)) (wienerLineEval (wienerLineDeriv Λ (Z t)) X₀) X₀ :=
    fun t ht X₀ => (wienerLineEval_bandLimited_contDiff_and_deriv (F := JetC i lo hi) (ρ := 0) le_rfl hΛ (Z t)
      (hZ_supp t ht)).2.2 X₀
  exact jetCurveParam_c1 hi1 hlo hlt hb
    (fun t X₀ => wienerLineEval (Z t) X₀)
    (fun t X₀ => wienerLineEval (R t) X₀)
    (fun t X₀ => wienerLineEval (wienerLineDeriv Λ (Z t)) X₀)
    h1 h2 h3 h4 h5

/-- Fixed-characteristic curve `earlyZtilde` and `C¹` regularity for a fixed point `u = TeFun ... h u`. -/
private lemma earlyInst_Ztilde_c1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j m : ℕ}
    {t0 : StripInput → ℝ} {cf : Coeffs} {h : StripInput} {Rb d : ℝ}
    (hL1 : 1 ≤ L1) (hCV : 0 < CV)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) cf)
    (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hRb_pos : 0 < Rb) (hd_ge1 : 1 ≤ d)
    (hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi ((level L1 j).L ^ 2 * Lambda1 L1 j) 1 *
      ((level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ)) ≤ 1 / 2)
    (u : EarlySpace P m) (hfix : TeFun ϱ hP m L1 j t0 h u = u)
    (hu : ‖u‖ ≤ (level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ))
    (husym : u ∈ EarlySym P m L1 j) :
    (∀ t ∈ Icc 0 (t0 h), HasDerivWithinAt (earlyZtilde ϱ hP m L1 j t0 h u) (earlyRhsT ϱ hP m L1 j t0 h u t) (Icc 0 (t0 h)) t) ∧
    (∀ t ∈ Icc 0 (t0 h), ∀ X : ℝ,
      wienerLineEval (wienerLineTrunc ((level L1 j).L ^ 2 * Lambda1 L1 j) (u (clamp01 (t / t0 h)))) X =
        wienerLineEval (earlyZtilde ϱ hP m L1 j t0 h u t) (X / Frame.g h.F t ^ 2)) ∧
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => jetCurveEval (wienerLineEval (earlyZtilde ϱ hP m L1 j t0 h u a.1)) a.2)
      (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) ∧
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalEFun L1 j t0 h u a.1 a.2)
      (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) := by
  set lv := level L1 j
  obtain ⟨hg_cont, hchi_cont, _, _⟩ := frame_early_cont hadm.old
  have hsubT : Icc 0 (t0 h) ⊆ Icc 0 lv.T := Icc_subset_Icc_right hJ.t0_lt.le
  have hg_pos_0 : ∀ t ∈ Icc 0 (t0 h), 0 < Frame.g h.F t := fun t ht => hadm.old.flow.g_pos hadm.old.trace (hsubT ht)
  obtain ⟨Λtilde, hΛtilde_nn, hrhs_t_cont, hrhs_t_supp, hZtilde_supp, hZtilde_deriv, hZtilde_pullback⟩ :=
    earlyInst_Ztilde_basic ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot u hfix hu husym
  have hF_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) =>
      jetCurveEval (wienerLineEval (earlyZtilde ϱ hP m L1 j t0 h u a.1)) a.2)
      (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) :=
    wienerLine_curve_c1 (by omega) hP.lo_pos hP.lo_lt_hi hJ.t0_pos hΛtilde_nn
      (earlyZtilde ϱ hP m L1 j t0 h u) (earlyRhsT ϱ hP m L1 j t0 h u)
      hrhs_t_cont hrhs_t_supp hZtilde_supp hZtilde_deriv
  have hg_c1 : ContDiffOn ℝ 1 (Frame.g h.F) (Icc 0 (t0 h)) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hJ.t0_pos)]
    refine ⟨fun t ht => ((hadm.old.flow.g_hasDeriv hadm.old.trace (hsubT ht)).mono hsubT).differentiableWithinAt, ?_⟩
    have hder_eq : EqOn (derivWithin (Frame.g h.F) (Icc 0 (t0 h))) (fun t => Frame.chi h.M h.F t * Frame.g h.F t)
        (Icc 0 (t0 h)) := fun t ht =>
      ((hadm.old.flow.g_hasDeriv hadm.old.trace (hsubT ht)).mono hsubT).derivWithin (uniqueDiffOn_Icc hJ.t0_pos t ht)
    exact ((hchi_cont.mono hsubT).mul (hg_cont.mono hsubT)).congr hder_eq
  let φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a => (a.1, (a.2.1 / Frame.g h.F a.1 ^ 2, a.2.2))
  have hφ_c1 : ContDiffOn ℝ 1 φ (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) := by
    set S : Set (ℝ × (ℝ × ℝ)) := Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)
    have h1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.1) S := contDiffOn_fst
    have h21 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.2.1) S :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h22 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Frame.g h.F a.1 ^ 2) S :=
      (hg_c1.comp (contDiffOn_fst (s := S)) fun a ha => ha.1).pow 2
    have h2 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.2.1 / Frame.g h.F a.1 ^ 2) S :=
      h21.div h22 fun a ha => (sq_pos_of_pos (hg_pos_0 a.1 ha.1)).ne'
    have h3 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => a.2.2) S :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    exact h1.prodMk (h2.prodMk h3)
  have hφ_maps : MapsTo φ (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) :=
    fun a ha => ⟨ha.1, trivial, ha.2.2⟩
  have hZe_eq_comp : EqOn (fun a : ℝ × (ℝ × ℝ) => evalEFun L1 j t0 h u a.1 a.2)
      (fun a => jetCurveEval (wienerLineEval (earlyZtilde ϱ hP m L1 j t0 h u (φ a).1)) (φ a).2)
      (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) := fun a ha => by
    have haE : a.2.2 ∈ Eset P.lo P.hi := ha.2.2
    unfold evalEFun evalLineGraph
    dsimp only [φ]
    rw [jetCurveEval_of_mem _ haE, jetCurveEval_of_mem (q := (a.2.1 / Frame.g h.F a.1 ^ 2, a.2.2)) _ haE,
      hZtilde_pullback a.1 ha.1 a.2.1]
  exact ⟨hZtilde_deriv, hZtilde_pullback, hF_c1, (hF_c1.comp hφ_c1 hφ_maps).congr hZe_eq_comp⟩

/-- `C¹` regularity and exact graph PDE for any fixed point `u = TeFun ... h u` via fixed-characteristic
pullback `Ztilde`. -/
private lemma earlyInst_c1_pde (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {K : OldConsts} {τ c₁ CV cr Cr lamf L1 : ℝ} {j m : ℕ}
    {t0 : StripInput → ℝ} {cf : Coeffs} {h : StripInput}
    {Rb d ε₁ eps_min : ℝ}
    (hL1 : 1 ≤ L1) (hCV : 0 < CV)
    (hadm : h.Admissible K τ c₁ CV (level L1 j))
    (hJ : Joint (level L1 j) lamf τ cr Cr h (t0 h) cf)
    (hRb_eq : Rb = (level L1 j).Rb) (hd_eq : d = (level L1 j).d)
    (hRb_pos : 0 < Rb) (hd_ge1 : 1 ≤ d) (hd_big : 4 * (2 * P.hi + P.lo) ≤ d)
    (hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi ((level L1 j).L ^ 2 * Lambda1 L1 j) 1 *
      ((level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ)) ≤ 1 / 2)
    (heps_lo : eps_min ≤ min (P.lo / 2) (1 / 2))
    (heps_1 : eps_min ≤ ε₁)
    (hKd_all : ∀ (d lam : ℝ) (Z : ℝ × ℝ → ℝ),
      4 * (2 * P.hi + P.lo) ≤ d → 0 < lam → GraphOK P Z → CmLe P 1 Z ε₁ →
      ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        let u := Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)
        let Zx := fun p : ℝ × ℝ => deriv (fun x => Z (x, p.2)) p.1
        u.2 - lam * u.1 * Zx q =
          lam * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
            (ϱ.toFun (r / d) / (2 * π *
              √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) *
              P.p y' * (Zx (q.1 - lam * r, y') - Zx q))
    (u : EarlySpace P m) (hfix : TeFun ϱ hP m L1 j t0 h u = u)
    (hu : ‖u‖ ≤ (level L1 j).Q ^ (85000 : ℝ) / (level L1 j).D ^ (9 / 10 : ℝ))
    (husym : u ∈ EarlySym P m L1 j)
    (hevalE_eps_min : ∀ t : ℝ, CmLe P (m + 1) (evalEFun L1 j t0 h u t) eps_min) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalEFun L1 j t0 h u a.1 a.2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) ∧
    ∀ t ∈ Icc 0 (t0 h), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let Ze := evalEFun L1 j t0 h u
      let W : ℝ → ℝ × ℝ → ℝ := fun σ => graphScalar P (Ze σ)
      let vel : ℝ × ℝ := stripVelocity ϱ (level L1 j) ⟨h.M, h.F, h.b0, VeFun ϱ L1 j h, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t (q.1, q.2 + Ze t q)
      HasDerivWithinAt (fun σ => Ze σ q)
        (vel.2 - (2 * Frame.chi h.M h.F t * q.1 +
          Frame.bStar h.M h.F t * (q.2 + Ze t q) + vel.1) *
          deriv (fun x => Ze t (x, q.2)) q.1 + resGraphEFun ϱ hP m L1 j t0 h u t q) (Icc 0 (t0 h)) t := by
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Λmax : ℝ := lv.L ^ 2 * Lambda1 L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₁_pos : 0 < Lambda1 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛmax_nn : 0 ≤ Λmax := by positivity
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hsubT : Icc 0 (t0 h) ⊆ Icc 0 lv.T := Icc_subset_Icc_right hJ.t0_lt.le
  have hg_pos_0 : ∀ t ∈ Icc 0 (t0 h), 0 < Frame.g h.F t := fun t ht => hadm.old.flow.g_pos hadm.old.trace (hsubT ht)
  set rhs_t := earlyRhsT ϱ hP m L1 j t0 h u
  set Ztilde := earlyZtilde ϱ hP m L1 j t0 h u
  let H : ℝ → ℝ → JetC (m + 2) P.lo P.hi := fun t X₀ => wienerLineEval (Ztilde t) X₀
  let Hs : ℝ → ℝ → JetC (m + 2) P.lo P.hi := fun t X₀ => wienerLineEval (rhs_t t) X₀
  obtain ⟨hZtilde_deriv, hZtilde_pullback, hF_c1, hevalE_c1⟩ :=
    earlyInst_Ztilde_c1 ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot u hfix hu husym
  let φ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun a => (a.1, (a.2.1 / Frame.g h.F a.1 ^ 2, a.2.2))
  have hZe_eq_comp : EqOn (fun a : ℝ × (ℝ × ℝ) => evalEFun L1 j t0 h u a.1 a.2)
      (fun a => jetCurveEval (H (φ a).1) (φ a).2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) := fun a ha => by
    have haE : a.2.2 ∈ Eset P.lo P.hi := ha.2.2
    unfold evalEFun evalLineGraph
    dsimp only [H, φ]
    rw [jetCurveEval_of_mem _ haE, jetCurveEval_of_mem (q := (a.2.1 / Frame.g h.F a.1 ^ 2, a.2.2)) _ haE,
      hZtilde_pullback a.1 ha.1 a.2.1]
  refine ⟨hevalE_c1, fun t ht q hq => ?_⟩
  have hqE : q.2 ∈ Eset P.lo P.hi := hq
  -- PDE derivation by differentiating `σ ↦ jetCurveEval (H σ) (q.1 / g(σ)^2, q.2)`!
  let F2 : ℝ × ℝ → ℝ := fun p => jetCurveEval (H p.1) (p.2, q.2)
  have hF2_c1 : ContDiffOn ℝ 1 F2 (Icc 0 (t0 h) ×ˢ univ) :=
    hF_c1.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
      (fun p hp => ⟨hp.1, trivial, hq⟩)
  set X₀ : ℝ := q.1 / Frame.g h.F t ^ 2
  have hF2_diff : DifferentiableWithinAt ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) :=
    hF2_c1.differentiableOn one_ne_zero (t, X₀) ⟨ht, trivial⟩
  -- Partial derivative in `t` of `F2`: `jetCurveEval (Hs t) (X₀, q.2)`
  have hF2_dt : fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (1, 0) = jetCurveEval (Hs t) (X₀, q.2) := by
    have hpath : HasDerivWithinAt (fun σ : ℝ => (σ, X₀)) (1, 0) (Icc 0 (t0 h)) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ X₀)
    have h1 : HasDerivWithinAt (fun σ : ℝ => F2 (σ, X₀))
        (fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (1, 0)) (Icc 0 (t0 h)) t :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (l := F2) t hF2_diff.hasFDerivWithinAt hpath
        (fun σ hσ => ⟨hσ, trivial⟩)
    have h2 : HasDerivWithinAt (fun σ => F2 (σ, X₀)) (jetCurveEval (Hs t) (X₀, q.2)) (Icc 0 (t0 h)) t := by
      have hcomp : (fun σ => F2 (σ, X₀)) = fun σ => ((H σ X₀).val 0 ⟨q.2, hqE⟩).re := by
        ext σ; dsimp only [F2]; exact jetCurveEval_of_mem (q := (X₀, q.2)) _ hqE
      rw [hcomp, jetCurveEval_of_mem (q := (X₀, q.2)) _ hqE]
      let evR : JetC (m + 2) P.lo P.hi →L[ℝ] ℝ :=
        Complex.reCLM.comp ((JetC.evalCLM 0 ⟨q.2, hqE⟩).restrictScalars ℝ)
      have hd1 : HasDerivWithinAt (fun σ => wienerLineEval (Ztilde σ) X₀)
          (wienerLineEval (rhs_t t) X₀) (Icc 0 (t0 h)) t :=
        wienerLineEval_hasDerivWithinAt le_rfl (hZtilde_deriv t ht)
      exact evR.hasFDerivAt.comp_hasDerivWithinAt t hd1
    rw [← h1.derivWithin (uniqueDiffOn_Icc hJ.t0_pos t ht), h2.derivWithin (uniqueDiffOn_Icc hJ.t0_pos t ht)]
  -- Partial derivative in `X₀` of `F2`: `g(t)^2 * deriv (fun x => evalEFun ... t (x, q.2)) q.1`
  have hF2_dx : fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (0, 1) =
      Frame.g h.F t ^ 2 * deriv (fun x => evalEFun L1 j t0 h u t (x, q.2)) q.1 := by
    have hpath : HasDerivAt (fun x : ℝ => (t, x / Frame.g h.F t ^ 2)) (0, (Frame.g h.F t ^ 2)⁻¹) q.1 :=
      (hasDerivAt_const q.1 t).prodMk (((hasDerivAt_id q.1).div_const (Frame.g h.F t ^ 2)).congr_deriv (one_div _))
    have h1 : HasDerivAt (fun x => F2 (t, x / Frame.g h.F t ^ 2))
        (fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (0, (Frame.g h.F t ^ 2)⁻¹)) q.1 :=
      HasFDerivWithinAt.comp_hasDerivAt (l := F2) q.1 hF2_diff.hasFDerivWithinAt hpath
        (Eventually.of_forall fun _ => ⟨ht, trivial⟩)
    have heq_x : (fun x => F2 (t, x / Frame.g h.F t ^ 2)) = fun x => evalEFun L1 j t0 h u t (x, q.2) := by
      ext x; exact (hZe_eq_comp (x := (t, (x, q.2))) ⟨ht, trivial, hq⟩).symm
    rw [heq_x] at h1
    have hsm : fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (0, (Frame.g h.F t ^ 2)⁻¹) =
        (Frame.g h.F t ^ 2)⁻¹ * fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (0, 1) := by
      have hv : ((0 : ℝ), (Frame.g h.F t ^ 2)⁻¹) = (Frame.g h.F t ^ 2)⁻¹ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hv, map_smul, smul_eq_mul]
    rw [h1.deriv, hsm]
    have hgt0 : Frame.g h.F t ≠ 0 := (hg_pos_0 t ht).ne'
    field_simp [hgt0]
  -- Differentiate `σ ↦ q.1 / g(σ)^2` at `t`: derivative is `-2 * χ(t) * q.1 / g(t)^2`!
  have hX_deriv : HasDerivWithinAt (fun σ => q.1 / Frame.g h.F σ ^ 2)
      (-2 * Frame.chi h.M h.F t * q.1 / Frame.g h.F t ^ 2) (Icc 0 (t0 h)) t := by
    have hg_d := (hadm.old.flow.g_hasDeriv hadm.old.trace (hsubT ht)).mono hsubT
    have hg2_d : HasDerivWithinAt (fun σ => Frame.g h.F σ ^ 2)
        (2 * Frame.g h.F t * (Frame.chi h.M h.F t * Frame.g h.F t)) (Icc 0 (t0 h)) t := by
      have hm := hg_d.mul hg_d
      refine (hm.congr (fun σ _ => sq (Frame.g h.F σ)) (sq (Frame.g h.F t))).congr_deriv (by ring)
    have hdiv := (hasDerivWithinAt_const t (Icc 0 (t0 h)) q.1).div hg2_d (sq_pos_of_pos (hg_pos_0 t ht)).ne'
    convert hdiv using 1
    have hgt0 : Frame.g h.F t ≠ 0 := (hg_pos_0 t ht).ne'
    field_simp [hgt0]; ring
  have hcomp_t : HasDerivWithinAt (fun σ => F2 (σ, q.1 / Frame.g h.F σ ^ 2))
      (fderivWithin ℝ F2 (Icc 0 (t0 h) ×ˢ univ) (t, X₀) (1, -2 * Frame.chi h.M h.F t * q.1 / Frame.g h.F t ^ 2))
      (Icc 0 (t0 h)) t :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (l := F2) t hF2_diff.hasFDerivWithinAt
      ((hasDerivWithinAt_id t (Icc 0 (t0 h))).prodMk hX_deriv) (fun σ hσ => ⟨hσ, trivial⟩)
  have hcongr_t : EqOn (fun σ => evalEFun L1 j t0 h u σ q) (fun σ => F2 (σ, q.1 / Frame.g h.F σ ^ 2)) (Icc 0 (t0 h)) :=
    fun σ hσ => hZe_eq_comp (x := (σ, q)) ⟨hσ, trivial, hq⟩
  have hderiv_raw := hcomp_t.congr hcongr_t (hcongr_t ht)
  -- Evaluate `fderivWithin F2 (1, -2χ q.1 / g²)` and match `evalE_pde` RHS!
  have hvec : ((1 : ℝ), -2 * Frame.chi h.M h.F t * q.1 / Frame.g h.F t ^ 2) =
      ((1 : ℝ), (0 : ℝ)) + (-2 * Frame.chi h.M h.F t * q.1 / Frame.g h.F t ^ 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hdt_val : jetCurveEval (Hs t) (X₀, q.2) =
      evalLineGraph (earlyProjRHS ϱ hP m L1 j t0 h u (t / t0 h)) q := by
    unfold evalLineGraph; rw [jetCurveEval_of_mem (q := (X₀, q.2)) _ hqE, jetCurveEval_of_mem _ hqE]
    dsimp only [Hs, rhs_t, earlyRhsT, X₀]
    rw [wienerLineDilate0_eval (inv_pos.2 (sq_pos_of_pos (hg_pos_0 t ht)))]
    have harg : q.1 / Frame.g h.F t ^ 2 / (Frame.g h.F t ^ 2)⁻¹ = q.1 := by
      have hgt0 : Frame.g h.F t ≠ 0 := (hg_pos_0 t ht).ne'
      field_simp [hgt0]
    rw [harg]
  -- Expand `evalLineGraph (earlyProjRHS ...)` = `evalLineGraph (earlyRHS ...) + resGraphEFun ...`!
  have hproj_split : evalLineGraph (earlyProjRHS ϱ hP m L1 j t0 h u (t / t0 h)) q =
      evalLineGraph (earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax (Frame.bStar h.M h.F t) (lv.nu h.F t)
        (fun p => (h.V0 t p).1) (fun p => (h.V0 t p).2) (u (clamp01 (t / t0 h)))) q +
        resGraphEFun ϱ hP m L1 j t0 h u t q := by
    unfold earlyProjRHS resGraphEFun
    rw [div_mul_cancel₀ _ hJ.t0_pos.ne']
    ring
  -- Evaluate `earlyRHS` via `earlyRHS_eval` + `Kd_graphVel_combo_eq_integral`!
  have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) (hsubT ht)
  set u_t := u (clamp01 (t / t0 h))
  have hu_sym := husym (clamp01 (t / t0 h))
  have hu_norm : ‖u_t‖ ≤ Re := (ContinuousMap.norm_coe_le_norm u _).trans hu
  have hu_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖u_t‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hu_norm (diffLineFactor_pos _ _ _ _ _).le).trans hRe_pot
  have hZe_eq_u : evalEFun L1 j t0 h u t = evalLineGraph u_t := by
    ext p; unfold evalEFun; rw [wienerLineTrunc_eq_self_of_hasFreqSupport hu_sym.2.2]
  have hZ_cm1 : CmLe P 1 (evalLineGraph u_t) ε₁ := by
    rw [← hZe_eq_u]
    have h1 := hevalE_eps_min t
    exact ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)), fun r hr p hp =>
      (h1.2 r (by omega) p hp).trans heps_1⟩
  have hZ_ok : GraphOK P (evalLineGraph u_t) := by
    rw [← hZe_eq_u]
    have h1 := hevalE_eps_min t
    have hcm1 : CmLe P 1 (evalEFun L1 j t0 h u t) (min (P.lo / 2) (1 / 2)) :=
      ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)), fun r hr p hp =>
        (h1.2 r (by omega) p hp).trans heps_lo⟩
    exact graphOK_of_cmLe hP hcm1 (min_le_left _ _) (min_le_right _ _)
  have hKd_eq := hKd_all d 1 (evalLineGraph u_t) hd_big zero_lt_one hZ_ok hZ_cm1
  have hrhs_ev := earlyRHS_eval (by omega) hP le_rfl ϱ hRb_pos hΛ₀_pos.le hd_ge1 hΛmax_nn
    (Frame.bStar h.M h.F t) (lv.nu h.F t) hc.1.1.continuousOn hc.1.2.continuousOn
    hu_sym.1 hu_sym.2.2 hu_pot hKd_eq q hq
  refine hderiv_raw.congr_deriv ?_
  rw [hvec, map_add, map_smul, smul_eq_mul, hF2_dt, hF2_dx, hdt_val, hproj_split,
    hRb_slow, hd_slow, earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn,
    hrhs_ev]
  -- Simplify `stripVelocity` and `VeFun`!
  dsimp only [stripVelocity, VeFun]
  rw [← hRb_eq, ← hd_eq, hZe_eq_u]
  dsimp only [u_t]
  have hgt1 : Frame.g h.F t ≠ 0 := (hg_pos_0 t ht).ne'
  have hgt0 : Frame.g h.F t ^ 2 ≠ 0 := (sq_pos_of_pos (hg_pos_0 t ht)).ne'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_zero]
  field_simp [hgt0, hgt1]; ring

/-- Part 2 of `(B5.2)`: `evalE_init`, `evalE_c1`, `evalE_bd`, `small_Q_D`, `evalE_pde`,
`resE_cm_bound`, and `evalE_tendsto`, given `early_fixed_point_weight`! -/
theorem earlyInst_eval (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (_hτ : 0 < τ) (hCV : 0 < CV) (_hcr : 0 < cr) (_hlamlo : 0 < lamlo) (_hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 86000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Se := EarlySym P m L1 j
      let Te := TeFun ϱ hP m L1 j t0
      let Ve := VeFun ϱ L1 j
      let evalE := evalEFun (P := P) (m := m) L1 j t0
      let resGraphE := resGraphEFun ϱ hP m L1 j t0
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        u ∈ Se ∧ ∀ τ' : Icc (0 : ℝ) 1,
          lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (u τ') ≤ ENNReal.ofReal Re) →
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E → evalE h u 0 p = 0) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalE h u a.1 a.2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E))) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ Se →
        ∀ t ∈ Icc 0 (t0 h), OddGraph (evalE h u t) ∧
          CmLe P (max m 1) (evalE h u t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) ≤ min (P.lo / 2) (1 / 2)) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ t ∈ Icc 0 (t0 h), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          let Ze := evalE h u
          let W : ℝ → ℝ × ℝ → ℝ := fun σ => graphScalar P (Ze σ)
          let vel : ℝ × ℝ := stripVelocity ϱ lv ⟨h.M, h.F, h.b0, Ve h, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t (q.1, q.2 + Ze t q)
          HasDerivWithinAt (fun σ => Ze σ q)
            (vel.2 - (2 * Frame.chi h.M h.F t * q.1 +
              Frame.bStar h.M h.F t * (q.2 + Ze t q) + vel.1) *
              deriv (fun x => Ze t (x, q.2)) q.1 + resGraphE h u t q) (Icc 0 (t0 h)) t) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ t ∈ Ioo 0 (t0 h), ∀ k ≤ m, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ k
              (fun q : ℝ × ℝ => -resGraphE h u t (q.1, invLabel P (evalE h u t) q) *
                fderiv ℝ (graphScalar P (evalE h u t)) q (0, 1)) p‖ ≤ exp (-lv.calM')) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        Tendsto un atTop (𝓝 u) →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ' ∈ Icc (0 : ℝ) 1,
          CmLe P m (fun p => evalE (hn n) (un n) (τ' * t0 (hn n)) p -
            evalE h u (τ' * t0 h) p) ε) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨ε₁, hε₁_pos, hKd_all⟩ := Kd_graphVel_combo_eq_integral ϱ hP
  obtain ⟨ε₀, hε₀_pos, C_res, hCres_nn, hRes_bd⟩ := resGraph_scalar_cm_bound hP m
  obtain ⟨C_p, hCp_nn, hCp⟩ : ∃ C ≥ 0, ∀ s ∈ Set.Icc (-2 * P.hi) (2 * P.hi),
      ‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s‖ ≤ C := by
    obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by linarith : -2 * P.hi ≤ 2 * P.hi))
      (profJet_continuous (i := m + 2) (lo := P.lo) (hi := P.hi) P.p (profile_p_contDiff hP)).norm.continuousOn
    exact ⟨‖profJet (m + 2) P.lo P.hi P.p (profile_p_contDiff hP) s₀‖, norm_nonneg _, fun s hs => hmax hs⟩
  set Cpot0 : ℝ := (1 / (2 * π)) * C_p * (16 * √(2 * P.hi) + 8 * P.hi)
  set M_df : ℝ := jetDiffConst (m + 2) hP.lo_pos hP.lo_lt_hi * (2 * π)
  have hMdf_pos : 0 < M_df := mul_pos (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi) (by positivity)
  set B_eval : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * (2 * π) ^ (m + 1)
  have hBeval_pos : 0 < B_eval := by positivity
  set eps_min : ℝ := min (min (P.lo / 2) (1 / 2)) (min ε₁ ε₀)
  have heps_min_pos : 0 < eps_min := lt_min (lt_min (by linarith [hP.lo_pos]) (by norm_num)) (lt_min hε₁_pos hε₀_pos)
  obtain ⟨Lm_ec, hLm_ec, hec⟩ := early_contraction_params 83500
  obtain ⟨Lm_L12, hLm_L12, hL12⟩ := slow_L_pow_le_Q 12 1 zero_lt_one
  obtain ⟨Lm_D1, hLm_D1, hD1⟩ := slow_Q_pow_le_D_pow (max Cm 100000) (9 / 10)
    (min (eps_min / (2 * (B_eval + 1))) (1 / (4 * (M_df + 1)))) (by norm_num) (by positivity)
  obtain ⟨Lm_D2, hLm_D2, hD2⟩ := slow_Q_pow_le_D_pow 100000 (1 / 5) (1 / (400 * (2 * P.hi + P.lo + 1)))
    (by norm_num) (by have := hP.lo_pos; positivity)
  obtain ⟨Lm_Q, hLm_Q, hQ_c⟩ := slow_const_le_Q
    (max (B_eval + 100)
      (max ((C_res + 1) * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
          (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
            exp 17 * (64 * CV) * (1 + 2 * π) + 100) * 2 + 100)
        (86010 : ℝ)))
  set L₀ : ℝ := max 3 (max Lm_ec (max Lm_L12 (max Lm_D1 (max Lm_D2 Lm_Q))))
  refine ⟨L₀, le_max_left _ _, fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 hweight => ?_⟩
  have hL_ec : Lm_ec ≤ Params.L L1 j := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_L12 : Lm_L12 ≤ Params.L L1 j := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D1 : Lm_D1 ≤ Params.L L1 j := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_D2 : Lm_D2 ≤ Params.L L1 j := (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  have hL_Q : Lm_Q ≤ Params.L L1 j := (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
  set lv := level L1 j
  set Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
  set Λmax : ℝ := lv.L ^ 2 * Lambda1 L1 j
  have hQ_pos : 0 < lv.Q := Params.Q_pos L1 j
  have hQ_ge1 : 1 ≤ lv.Q := Params.one_le_Q L1 j
  have hD_pos : 0 < lv.D := exp_pos _
  have hD_ge1 : 1 ≤ lv.D := one_le_exp (by positivity)
  have hL_ge1 : 1 ≤ lv.L := Params.one_le_L L1 j hL1
  have hRe_pos : 0 < Re := by positivity
  obtain ⟨Rb, hRb_eq⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨M', hM'_eq⟩ : ∃ M' : ℝ, M' = lv.calM' := ⟨lv.calM', rfl⟩
  have hRb_slow : slowRb L1 j = Rb := (slowRb_eq L1 j).trans hRb_eq.symm
  have hd_slow : slowD L1 j = d := (slowD_eq L1 j).trans hd_eq.symm
  have hQ_pow_nat : ∀ k : ℕ, lv.Q ^ k = lv.Q ^ (k : ℝ) := fun k => (rpow_natCast lv.Q k).symm
  have hRb_val : Rb = lv.D * lv.Q ^ (1000 : ℝ) := by rw [← hRb_slow]; rfl
  have hd_val : d = lv.D / (100 * lv.Q ^ (10000 : ℝ)) := by rw [← hd_slow]; rfl
  have hM'_val : M' = lv.Q ^ (10001 : ℝ) := by rw [hM'_eq]; unfold Level.calM'; rw [hQ_pow_nat 10001]; norm_num
  have hM'_c : M' = calM' L1 j := by rw [hM'_eq]; exact (calM'_eq_pow L1 j).symm
  have hRb_pos : 0 < Rb := by rw [hRb_val]; positivity
  have hT_nn : 0 ≤ lv.T := by change 0 ≤ L1 ^ 12; positivity
  have hΛ₀_pos : 0 < Lambda0 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛ₁_pos : 0 < Lambda1 L1 j := div_pos (rpow_pos_of_pos hQ_pos _) hD_pos
  have hΛmax_nn : 0 ≤ Λmax := by positivity
  have hQ_big := hQ_c L1 j hL1 hj hL_Q
  have hQc1 : B_eval + 100 ≤ lv.Q := (le_max_left _ _).trans hQ_big
  have hQc2 : (C_res + 1) * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
      (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
        exp 17 * (64 * CV) * (1 + 2 * π) + 100) * 2 + 100 ≤ lv.Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hQ_big
  have hQc3 : (86010 : ℝ) ≤ lv.Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ_big
  have hD_big1 : lv.Q ^ (max Cm 100000) ≤
      min (eps_min / (2 * (B_eval + 1))) (1 / (4 * (M_df + 1))) * lv.D ^ (9 / 10 : ℝ) := hD1 L1 j hL1 hj hL_D1
  have hD_big2 : lv.Q ^ (100000 : ℝ) ≤ (1 / (400 * (2 * P.hi + P.lo + 1))) * lv.D ^ (1 / 5 : ℝ) := hD2 L1 j hL1 hj hL_D2
  have hec_std := hec L1 j hL1 hj hL_ec (lv.D / lv.Q ^ (42000 : ℝ))
    (div_le_self (div_nonneg hD_pos.le (rpow_pos_of_pos hQ_pos _).le) (by change 1 ≤ lv.L ^ 2; nlinarith only [hL_ge1])) le_rfl
  have hΛ₀_le1 : Lambda0 L1 j ≤ 1 := hec_std.2.1.le
  have hΛmax_le1 : Λmax ≤ 1 := hec_std.2.2.1
  have hd_big : 4 * (2 * P.hi + P.lo) ≤ d := by
    rw [hd_val, le_div_iff₀ (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have hq : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hD15 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    have hmul : 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) ≤ lv.D ^ (1 / 5 : ℝ) := by
      have hpos : 0 < 400 * (2 * P.hi + P.lo + 1) := by linarith only [hP.lo_pos, hhi_pos]
      have := mul_le_mul_of_nonneg_left hD_big2 hpos.le
      have heq : 400 * (2 * P.hi + P.lo + 1) * (1 / (400 * (2 * P.hi + P.lo + 1)) * lv.D ^ (1 / 5 : ℝ)) = lv.D ^ (1 / 5 : ℝ) := by
        rw [one_div, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      linarith only [this, heq]
    nlinarith only [hq, hD15, hmul, rpow_pos_of_pos hQ_pos (10000 : ℝ), hP.lo_pos, hhi_pos]
  have hd_ge1 : 1 ≤ d := by
    have hpos : 1 ≤ 4 * (2 * P.hi + P.lo) ∨ 4 * (2 * P.hi + P.lo) < 1 := le_or_gt 1 _
    rw [hd_val, one_le_div (by positivity : 0 < 100 * lv.Q ^ (10000 : ℝ))]
    have hq : lv.Q ^ (10000 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hD15 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
      calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
        _ = lv.D := rpow_one _
    have hmul : 400 * (2 * P.hi + P.lo + 1) * lv.Q ^ (100000 : ℝ) ≤ lv.D ^ (1 / 5 : ℝ) := by
      have hpos' : 0 < 400 * (2 * P.hi + P.lo + 1) := by linarith only [hP.lo_pos, hhi_pos]
      have := mul_le_mul_of_nonneg_left hD_big2 hpos'.le
      have heq : 400 * (2 * P.hi + P.lo + 1) * (1 / (400 * (2 * P.hi + P.lo + 1)) * lv.D ^ (1 / 5 : ℝ)) = lv.D ^ (1 / 5 : ℝ) := by
        rw [one_div, ← mul_assoc, mul_inv_cancel₀ hpos'.ne', one_mul]
      linarith only [this, heq]
    nlinarith only [hq, hD15, hmul, rpow_pos_of_pos hQ_pos (10000 : ℝ), hP.lo_pos, hhi_pos]
  have hdf_le : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 ≤ M_df := by
    unfold diffLineFactor M_df
    refine mul_le_mul_of_nonneg_left ?_ (jetDiffConst_pos (m + 2) hP.lo_pos hP.lo_lt_hi).le
    rw [max_le_iff]
    exact ⟨by linarith only [Real.pi_gt_three], by rw [abs_one, mul_one, max_eq_right hΛmax_nn]; nlinarith only [pi_pos, hΛmax_le1]⟩
  have hRe_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * Re ≤ 1 / 2 := by
    have hq : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (max Cm 100000) := rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Cm 100000])
    have hRe_bd : Re ≤ 1 / (4 * (M_df + 1)) := by
      dsimp only [Re]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
      exact hq.trans (hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
    calc diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * Re
        ≤ M_df * (1 / (4 * (M_df + 1))) := mul_le_mul hdf_le hRe_bd hRe_pos.le hMdf_pos.le
      _ ≤ (M_df + 1) * (1 / (4 * (M_df + 1))) := mul_le_mul_of_nonneg_right (by linarith only []) (by positivity)
      _ = 1 / 4 := by field_simp [show M_df + 1 ≠ 0 by positivity]
      _ ≤ 1 / 2 := by norm_num
  have hRe_le1 : Re ≤ 1 := by
    have hq : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (max Cm 100000) := rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Cm 100000])
    have hRe_bd : Re ≤ 1 / (4 * (M_df + 1)) := by
      dsimp only [Re]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
      exact hq.trans (hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
    exact hRe_bd.trans (by rw [div_le_one (by positivity)]; linarith only [hMdf_pos])
  -- (4) `small_Q_D`: `Q^Cm / D^{9/10} ≤ min (P.lo / 2) (1 / 2)`
  have hsmall_Q_D : lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) ≤ min (P.lo / 2) (1 / 2) := by
    have hq : lv.Q ^ Cm ≤ lv.Q ^ (max Cm 100000) := rpow_le_rpow_of_exponent_le hQ_ge1 (le_max_left _ _)
    have h1 : lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) ≤ eps_min / (2 * (B_eval + 1)) := by
      rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
      exact hq.trans (hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    have h2 : eps_min / (2 * (B_eval + 1)) ≤ eps_min :=
      div_le_self heps_min_pos.le (by linarith only [hBeval_pos])
    exact h1.trans (h2.trans (min_le_left _ _))
  -- Helper: `CmLe P k (evalEFun L1 j t0 h u t) (B_eval * ‖u (clamp01 (t / t0 h))‖)` for any `k ≤ m + 1`!
  have hevalE_cm_k : ∀ {k : ℕ} (hk : k ≤ m + 1) (h : StripInput) (u : EarlySpace P m) (t : ℝ),
      CmLe P k (evalEFun L1 j t0 h u t) (B_eval * ‖u (clamp01 (t / t0 h))‖) := fun {k} hk h u t => by
    have hbl := evalLineGraph_bandLimited_cmLe (k := k) (i := m + 2) (by omega) hP le_rfl hΛmax_nn
      (wienerLineTrunc Λmax (u (clamp01 (t / t0 h)))) (wienerLineTrunc_hasFreqSupport Λmax _)
    refine ⟨hbl.1, fun r hr q hq => (hbl.2 r hr q hq).trans ?_⟩
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) hk
    have hfk : (k.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
    have hpi : max 1 (2 * π * Λmax) ^ k ≤ (2 * π) ^ (m + 1) := by
      have h1 : max 1 (2 * π * Λmax) ≤ 2 * π := max_le (by linarith only [Real.pi_gt_three]) (by nlinarith only [pi_pos, hΛmax_le1])
      exact (pow_le_pow_left₀ (by positivity) h1 k).trans (pow_le_pow_right₀ (by linarith only [Real.pi_gt_three]) hk)
    have h1 := mul_le_mul (mul_le_mul h2k hfk (by positivity) (by positivity)) hpi (by positivity) (by positivity)
    exact mul_le_mul h1 (wienerLineTrunc_norm_le _ _) (norm_nonneg _) (by positivity)
  -- Helper: `CmLe P (m + 1) (evalEFun L1 j t0 h u t) eps_min` whenever `‖u‖ ≤ Re`!
  have hevalE_eps_min : ∀ (h : StripInput) (u : EarlySpace P m) (_hu : ‖u‖ ≤ Re) (t : ℝ),
      CmLe P (m + 1) (evalEFun L1 j t0 h u t) eps_min := fun h u hu t => by
    have hcm := hevalE_cm_k le_rfl h u t
    refine ⟨hcm.1, fun r hr q hq => (hcm.2 r hr q hq).trans ?_⟩
    have hq : lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ (max Cm 100000) := rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Cm 100000])
    have hRe_bd : Re ≤ eps_min / (2 * (B_eval + 1)) := by
      dsimp only [Re]; rw [div_le_iff₀ (rpow_pos_of_pos hD_pos _)]
      exact hq.trans (hD_big1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
    calc B_eval * ‖u (clamp01 (t / t0 h))‖
        ≤ (B_eval + 1) * Re := mul_le_mul (by linarith only []) ((ContinuousMap.norm_coe_le_norm u _).trans hu)
          (norm_nonneg _) (by positivity)
      _ ≤ (B_eval + 1) * (eps_min / (2 * (B_eval + 1))) := mul_le_mul_of_nonneg_left hRe_bd (by positivity)
      _ = eps_min / 2 := by field_simp [show B_eval + 1 ≠ 0 by positivity]
      _ ≤ eps_min := by linarith only [heps_min_pos]
  -- (1) `evalE_init`
  have hevalE_init : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, TeFun ϱ hP m L1 j t0 h u = u → ‖u‖ ≤ Re →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E → evalEFun L1 j t0 h u 0 p = 0 := by
    intro h hh u hfix hu p hp
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    have hcu := earlyIntegrand_and_TeRaw_continuous ϱ hP hL1 hCV hadm hJ hRb_eq hd_eq hRb_pos hd_ge1 hRe_pot hu
    have hu0 : u (clamp01 (0 / t0 h)) = 0 := by
      rw [zero_div, clamp01_eq_self (left_mem_Icc.2 zero_le_one), ← hfix, TeFun_apply hcu.2.2]
      unfold TeRaw; exact intervalIntegral.integral_same
    unfold evalEFun; rw [hu0, wienerLineTrunc_zero]
    unfold evalLineGraph; rw [jetCurveEval_of_mem _ hp]
    have hzero : wienerLineEval (0 : WienerLine 0 (JetC (m + 2) P.lo P.hi)) p.1 = 0 :=
      (wienerLineEvalCLM le_rfl p.1).map_zero
    rw [hzero]; simp
  -- (3) `evalE_bd`
  have hevalE_bd : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ EarlySym P m L1 j →
      ∀ t ∈ Icc 0 (t0 h), OddGraph (evalEFun L1 j t0 h u t) ∧
        CmLe P (max m 1) (evalEFun L1 j t0 h u t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ)) := by
    intro h hh u hu husym t _
    have hcm := hevalE_cm_k (k := max m 1) (by omega) h u t
    have htr : wienerLineTrunc Λmax (u (clamp01 (t / t0 h))) = u (clamp01 (t / t0 h)) :=
      wienerLineTrunc_eq_self_of_hasFreqSupport (husym (clamp01 (t / t0 h))).2.2
    refine ⟨?_, ⟨hcm.1, fun r hr q hq => (hcm.2 r hr q hq).trans ?_⟩⟩
    · intro p; unfold evalEFun; rw [htr]
      exact evalLineGraph_odd le_rfl (husym _).2.1 p
    · have hBeval_Q : B_eval ≤ lv.Q := by linarith only [hQc1]
      have hq : lv.Q * lv.Q ^ (85000 : ℝ) ≤ lv.Q ^ Cm := by
        rw [show lv.Q * lv.Q ^ (85000 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (85000 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]
        exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num; linarith only [hCm])
      calc B_eval * ‖u (clamp01 (t / t0 h))‖
          ≤ lv.Q * Re := mul_le_mul hBeval_Q ((ContinuousMap.norm_coe_le_norm u _).trans hu) (norm_nonneg _) hQ_pos.le
        _ = lv.Q * lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ) := by dsimp only [Re]; ring
        _ ≤ lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) := div_le_div_of_nonneg_right hq (by positivity)
  -- Helper for (2) `evalE_c1` & (5) `evalE_pde`: fixed-characteristic curve `Ztilde`!
  have hchar_c1_pde : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, TeFun ϱ hP m L1 j t0 h u = u → ‖u‖ ≤ Re →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalEFun L1 j t0 h u a.1 a.2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E)) ∧
      ∀ t ∈ Icc 0 (t0 h), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        let Ze := evalEFun L1 j t0 h u
        let W : ℝ → ℝ × ℝ → ℝ := fun σ => graphScalar P (Ze σ)
        let vel : ℝ × ℝ := stripVelocity ϱ lv ⟨h.M, h.F, h.b0, VeFun ϱ L1 j h, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t (q.1, q.2 + Ze t q)
        HasDerivWithinAt (fun σ => Ze σ q)
          (vel.2 - (2 * Frame.chi h.M h.F t * q.1 +
            Frame.bStar h.M h.F t * (q.2 + Ze t q) + vel.1) *
            deriv (fun x => Ze t (x, q.2)) q.1 + resGraphEFun ϱ hP m L1 j t0 h u t q) (Icc 0 (t0 h)) t :=
    fun h hh u hfix hu =>
      earlyInst_c1_pde ϱ hP hL1 hCV (h𝒦 h hh).1 (h𝒦 h hh).2 hRb_eq hd_eq hRb_pos hd_ge1 hd_big
        hRe_pot (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hKd_all
        u hfix hu (hweight h hh u hfix hu).1 (hevalE_eps_min h u hu)
  -- (6) `resE_cm_bound`
  have hresE_cm : ∀ h ∈ 𝒦, ∀ u : EarlySpace P m, TeFun ϱ hP m L1 j t0 h u = u → ‖u‖ ≤ Re →
      ∀ t ∈ Ioo 0 (t0 h), ∀ k ≤ m, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k
            (fun q : ℝ × ℝ => -resGraphEFun ϱ hP m L1 j t0 h u t (q.1, invLabel P (evalEFun L1 j t0 h u t) q) *
              fderiv ℝ (graphScalar P (evalEFun L1 j t0 h u t)) q (0, 1)) p‖ ≤ exp (-lv.calM') := by
    intro h hh u hfix hu t ht k hk p
    rw [← hM'_eq]
    obtain ⟨hadm, hJ⟩ := h𝒦 h hh
    obtain ⟨hg_cont, _, _, _⟩ := frame_early_cont hadm.old
    have hsw := early_strip_width_props L1 j hg_cont (fun s hs => hadm.old.flow.g_pos hadm.old.trace hs) hadm.old.ratio
    have htIcc : t ∈ Icc 0 (t0 h) := ⟨ht.1.le, ht.2.le⟩
    have htT : t ∈ Icc 0 lv.T := ⟨ht.1.le, ht.2.le.trans hJ.t0_lt.le⟩
    have hτ_mem : t / t0 h ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le hJ.t0_pos.le, (div_le_one hJ.t0_pos).2 ht.2.le⟩
    set ρ_t := rhoEarly L1 j (Frame.g h.F) t
    have hρt_lo : lv.D / lv.Q ^ (42000 : ℝ) / lv.L ^ 2 ≤ ρ_t := (hsw.2 t htT).1
    have hρt_hi : ρ_t ≤ lv.D / lv.Q ^ (42000 : ℝ) := (hsw.2 t htT).2
    have hρt_pos : 0 < ρ_t := lt_of_lt_of_le (by positivity) hρt_lo
    have hec_t := hec L1 j hL1 hj hL_ec ρ_t hρt_lo hρt_hi
    -- Lift `u (clamp01 (t / t0 h))` into `WienerLine ρ_t` via `hweight`!
    have hu_wt : lineWeightENorm ρ_t (u (clamp01 (t / t0 h))) ≤ ENNReal.ofReal Re := by
      have h1 := (hweight h hh u hfix hu).2 ⟨t / t0 h, hτ_mem⟩
      simpa only [clamp01_eq_self hτ_mem, div_mul_cancel₀ _ hJ.t0_pos.ne'] using h1
    obtain ⟨z_t, hz_norm, hz_ae, _⟩ := wienerLine_lift_of_weightENorm_le hRe_pos.le (u (clamp01 (t / t0 h))) hu_wt
    have hz_forget : wienerLineForget hρt_pos.le z_t = u (clamp01 (t / t0 h)) := by
      apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
      filter_upwards [wienerLineForget_ae_eq hρt_pos.le z_t, hz_ae] with ξ h1 h2; rw [h1, h2]
    have hc := gevreyField_comp_props (by positivity) (hRb_eq ▸ hadm.V0) htT
    have hz_pot : diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖wienerLineTrunc Λmax z_t‖ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left ((wienerLineTrunc_norm_le _ _).trans hz_norm)
        (diffLineFactor_pos _ _ _ _ _).le).trans hRe_pot
    set R_ρ : WienerLine ρ_t (JetC (m + 2) P.lo P.hi) :=
      earlyRHS hP hρt_pos.le ϱ hRb_pos hΛ₀_pos.le d Λmax (Frame.bStar h.M h.F t) (lv.nu h.F t)
        hc.1.1.continuousOn hc.1.2.continuousOn z_t
    have hR_forget : wienerLineForget hρt_pos.le R_ρ =
        earlyRHSSafe hP ϱ (slowRb L1 j) (Lambda0 L1 j) (slowD L1 j) Λmax (Frame.bStar h.M h.F t) (lv.nu h.F t)
          (fun q => (h.V0 t q).1) (fun q => (h.V0 t q).2) (u (clamp01 (t / t0 h))) := by
      dsimp only [R_ρ]
      rw [earlyRHS_forget (by omega) hP hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hd_ge1 Λmax _ _ _ _ z_t hz_pot,
        hz_forget, hRb_slow, hd_slow,
        earlyRHSSafe_eq hP ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn hc.1.2.continuousOn]
    have hres_eq : resGraphEFun ϱ hP m L1 j t0 h u t =
        fun q => evalLineGraph (wienerLineTrunc (Lambda1 L1 j) R_ρ) q - evalLineGraph R_ρ q := by
      ext q; unfold resGraphEFun; dsimp only
      rw [← hR_forget, ← wienerLineForget_trunc hρt_pos.le]
      unfold evalLineGraph jetCurveEval
      simp only [wienerLineForget_eval hρt_pos.le]
    -- Bound `‖R_ρ‖ ≤ lv.Q ^ 86000` (very crude & easy!)
    have hR_norm : ‖R_ρ‖ ≤ (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
        exp 17 * (64 * CV) * (1 + 2 * π)) * lv.Q ^ (82005 : ℝ) := by
      set Z := wienerLineTrunc Λmax z_t
      set Zx := wienerLineDeriv Λmax Z
      have hZ_le : ‖Z‖ ≤ 1 := (wienerLineTrunc_norm_le _ _).trans (hz_norm.trans hRe_le1)
      have hZx_le : ‖Zx‖ ≤ 2 * π := by
        have h1 : 2 * π * Λmax ≤ 2 * π := by nlinarith only [pi_pos, hΛmax_le1]
        have h2 : 0 ≤ 2 * π * Λmax := by positivity
        exact (wienerLineDeriv_norm_le hΛmax_nn Z).trans (by nlinarith only [h1, h2, hZ_le, norm_nonneg Z, pi_pos])
      have hΛ₀Rb : Lambda0 L1 j * Rb = lv.Q ^ (41000 : ℝ) := by
        rw [hRb_val]; unfold Lambda0
        change (lv.Q ^ (40000 : ℝ) / lv.D) * (lv.D * lv.Q ^ (1000 : ℝ)) = _
        field_simp [hD_pos.ne']; rw [← rpow_add hQ_pos]; norm_num
      have hbox_le : ∀ {f : ℝ × ℝ → ℝ}, (∀ q ∈ sqrSet (2 * Rb), |f q| ≤ (lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) →
          (∫ w in freqBox2D (Lambda0 L1 j), ‖𝓕 (fun u : E2 => (cutField2D ϱ Rb f u : ℂ)) w‖) ≤
            64 * CV * lv.Q ^ (82000 : ℝ) := fun hf => by
        refine (cutField2D_fourier_box_integral_le ϱ hRb_pos hΛ₀_pos.le (by positivity) hf).trans ?_
        rw [hΛ₀Rb, ← rpow_natCast (lv.Q ^ (41000 : ℝ)) 2, ← rpow_mul hQ_pos.le]
        have hDinv : (lv.D ^ (9 / 10 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow hD_ge1 (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hDinv (show 0 ≤ 64 * lv.Q ^ (82000 : ℝ) * CV by positivity)
        have heq : 64 * lv.Q ^ ((41000 : ℝ) * (2 : ℕ)) * ((lv.D ^ (9 / 10 : ℝ))⁻¹ * CV) =
            (64 * lv.Q ^ (82000 : ℝ) * CV) * (lv.D ^ (9 / 10 : ℝ))⁻¹ := by norm_num; ring
        rw [heq]; linarith only [hmul]
      have hexp_17 : exp (ρ_t * Lambda0 L1 j + 2 * π * Lambda0 L1 j * (1 + ‖Z‖)) ≤ exp 17 := by
        apply exp_le_exp.2
        have hpi4 : 2 * π ≤ 8 := by linarith only [Real.pi_lt_four]
        have h1 : 2 * π * Lambda0 L1 j ≤ 8 := by nlinarith only [hpi4, hΛ₀_le1, hΛ₀_pos]
        have h2 : 2 * π * Lambda0 L1 j * (1 + ‖Z‖) ≤ 16 := by nlinarith only [h1, hZ_le, norm_nonneg Z, hΛ₀_pos, pi_pos]
        linarith only [hec_t.1, h2]
      have hHp_le_Q3 : lv.Hp ≤ lv.Q ^ (3 : ℝ) := by
        have h1 : Params.H L1 (j - 1) ≤ Params.Q L1 (j - 1) ^ 3 := H_le_Q_cube_one hL1 (by omega)
        have hLmono : Params.L L1 (j - 1) ≤ Params.L L1 j := by
          rw [Params.L_pred L1 j hL1 hj]
          calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
            _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
        have hQmono : Params.Q L1 (j - 1) ≤ Params.Q L1 j := by
          unfold Params.Q
          exact exp_le_exp.2 (pow_le_pow_left₀ (Real.log_nonneg (Params.one_le_L L1 (j - 1) hL1))
            (Real.log_le_log (Params.L_pos L1 (j - 1) hL1) hLmono) 2)
        have h3 : lv.Hp ≤ lv.Q ^ 3 := h1.trans (pow_le_pow_left₀ (Params.Q_pos _ _).le hQmono 3)
        rwa [hQ_pow_nat 3] at h3
      have hb_le : |Frame.bStar h.M h.F t| ≤ 2 * |K.C| * lv.Q ^ (3 : ℝ) := by
        have h1 := Frame.abs_bStar_le h.M (Real.sqrt_pos.1 (hadm.old.flow.g_pos hadm.old.trace htT))
        have h2 := hadm.old.bound t htT
        have hHp_pos : 0 < lv.Hp := by
          change 0 < ∏ i ∈ Finset.Icc 2 (j - 1), Params.Q L1 i
          exact Finset.prod_pos fun i _ => Params.Q_pos L1 i
        have h3 := mul_le_mul (le_abs_self K.C) hHp_le_Q3 hHp_pos.le (abs_nonneg _)
        linarith only [h1, h2, h3]
      have hnu_le : |lv.nu h.F t| ≤ |Cr| * lv.Q ^ (3 : ℝ) := by
        have h1 : lv.nu h.F t ≤ Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := by
          have hraw := hJ.tiny t htIcc
          rwa [hQ_pow_nat 3, hQ_pow_nat 1500] at hraw
        have hH_pos : 0 < lv.H := by
          change 0 < ∏ i ∈ Finset.Icc 2 j, Params.Q L1 i
          exact Finset.prod_pos fun i _ => Params.Q_pos L1 i
        have hnu_nn : 0 ≤ lv.nu h.F t := by
          unfold Level.nu
          exact div_nonneg (mul_nonneg hH_pos.le (hadm.old.flow.g_pos hadm.old.trace htT).le)
            (hadm.old.flow.g_pos hadm.old.trace (right_mem_Icc.2 hT_nn)).le
        rw [abs_of_nonneg hnu_nn]
        have hQ1500 : (1 : ℝ) ≤ lv.Q ^ (1500 : ℝ) := one_le_rpow hQ_ge1 (by norm_num)
        have hCr_nn : 0 ≤ Cr := by
          have : 0 ≤ Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := hnu_nn.trans h1
          have hq : 0 < lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) := by positivity
          have heq : Cr * lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ) = Cr * (lv.Q ^ (3 : ℝ) / lv.Q ^ (1500 : ℝ)) := mul_div_assoc _ _ _
          nlinarith only [this, hq, heq]
        calc lv.nu h.F t ≤ (Cr * lv.Q ^ (3 : ℝ)) / lv.Q ^ (1500 : ℝ) := h1
          _ ≤ Cr * lv.Q ^ (3 : ℝ) := div_le_self (by positivity) hQ1500
          _ ≤ |Cr| * lv.Q ^ (3 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have hlogd_le_Q : 1 + log d ≤ lv.Q := by
        have hd_le_D : d ≤ lv.D := by
          rw [hd_val]; exact div_le_self hD_pos.le (by have := one_le_rpow hQ_ge1 (show (0 : ℝ) ≤ 10000 by norm_num); linarith only [this])
        have hrt : √(Params.L L1 (j - 1)) ≤ lv.L := by
          have hlp : Params.L L1 (j - 1) ≤ lv.L := by
            rw [show lv.L = Params.L L1 j from rfl, Params.L_pred L1 j hL1 hj]
            calc Params.L L1 (j - 1) = Params.L L1 (j - 1) ^ (1 : ℝ) := (rpow_one _).symm
              _ ≤ Params.L L1 (j - 1) ^ (5 / 4 : ℝ) := rpow_le_rpow_of_exponent_le (Params.one_le_L L1 (j - 1) hL1) (by norm_num)
          calc √(Params.L L1 (j - 1)) ≤ Params.L L1 (j - 1) := by
                have h1 := Params.one_le_L L1 (j - 1) hL1
                rw [Real.sqrt_le_left (by linarith only [h1])]; nlinarith only [h1]
            _ ≤ lv.L := hlp
        have hL_le_Q : lv.L ≤ lv.Q := by
          have h1 : lv.L ^ (12 : ℝ) ≤ 1 * lv.Q := hL12 L1 j hL1 hj hL_L12
          calc lv.L = lv.L ^ (1 : ℝ) := (rpow_one _).symm
            _ ≤ lv.L ^ (12 : ℝ) := rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
            _ ≤ lv.Q := by linarith only [h1]
        have hlogd : log d ≤ 0.001 * lv.L := by
          calc log d ≤ log lv.D := Real.log_le_log (by linarith only [hd_ge1]) hd_le_D
            _ = 0.001 * √(Params.L L1 (j - 1)) := Real.log_exp _
            _ ≤ 0.001 * lv.L := mul_le_mul_of_nonneg_left hrt (by norm_num)
        linarith only [hlogd, hL_le_Q, hQc3]
      have hq3 : lv.Q ^ (3 : ℝ) ≤ lv.Q ^ (82005 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hq4 : lv.Q ^ (3 : ℝ) * lv.Q ≤ lv.Q ^ (82005 : ℝ) := by
        rw [show lv.Q ^ (3 : ℝ) * lv.Q = lv.Q ^ (3 : ℝ) * lv.Q ^ (1 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]
        exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hq82 : lv.Q ^ (82000 : ℝ) ≤ lv.Q ^ (82005 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have ht1 : ‖(-Frame.bStar h.M h.F t) • (mulJetConstLine JetC.coordY Zx + wienerLineConv hρt_pos.le Z Zx)‖ ≤
          (2 * |K.C| * (P.hi + 3) * (2 * π)) * lv.Q ^ (82005 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        have h1 : ‖mulJetConstLine (JetC.coordY : JetC (m + 2) P.lo P.hi) Zx‖ ≤ (P.hi + 1) * (2 * π) :=
          (mulJetConstLine_norm_le _ _).trans (mul_le_mul (JetC.coordY_norm_le (hhi := hhi_pos.le)) hZx_le (norm_nonneg _) (by positivity))
        have h2 : ‖wienerLineConv hρt_pos.le Z Zx‖ ≤ 1 * (2 * π) :=
          (wienerLineConv_norm_le hρt_pos.le _ _).trans (mul_le_mul hZ_le hZx_le (norm_nonneg _) zero_le_one)
        have h3 : ‖mulJetConstLine (JetC.coordY : JetC (m + 2) P.lo P.hi) Zx + wienerLineConv hρt_pos.le Z Zx‖ ≤ (P.hi + 3) * (2 * π) :=
          (norm_add_le _ _).trans (by nlinarith only [h1, h2, pi_pos])
        calc _ ≤ (2 * |K.C| * lv.Q ^ (3 : ℝ)) * ((P.hi + 3) * (2 * π)) := mul_le_mul hb_le h3 (norm_nonneg _) (by positivity)
          _ = (2 * |K.C| * (P.hi + 3) * (2 * π)) * lv.Q ^ (3 : ℝ) := by ring
          _ ≤ (2 * |K.C| * (P.hi + 3) * (2 * π)) * lv.Q ^ (82005 : ℝ) := mul_le_mul_of_nonneg_left hq3 (by positivity)
      have ht2 : ‖lv.nu h.F t • potOpLine hP.lo_pos hP.lo_lt_hi hρt_pos.le ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx Z‖ ≤
          (|Cr| * 16 * Cpot0 * M_df * (2 * π)) * lv.Q ^ (82005 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hlog : 0 ≤ log d := Real.log_nonneg hd_ge1
        have hp := (potOpLine_summable_and_norm_le (by omega) hP.lo_pos hP.lo_lt_hi hρt_pos.le ϱ P.p
          (profile_p_contDiff hP) hCp_nn hCp hd_ge1 Λmax 1 Zx Z hz_pot).2
        have h1 : 16 * (Cpot0 * (1 + log d)) * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖Zx‖ ≤
            (16 * Cpot0 * M_df * (2 * π)) * lv.Q := by
          have ha := mul_le_mul_of_nonneg_left hlogd_le_Q (by positivity : 0 ≤ 16 * Cpot0)
          have hb := mul_le_mul ha hdf_le (diffLineFactor_pos _ _ _ _ _).le (by positivity)
          have hc' := mul_le_mul hb hZx_le (norm_nonneg _) (by positivity)
          have hrew : 16 * (Cpot0 * (1 + log d)) * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖Zx‖ =
              16 * Cpot0 * (1 + log d) * diffLineFactor (m + 2) hP.lo_pos hP.lo_lt_hi Λmax 1 * ‖Zx‖ := by ring
          rw [hrew]; exact hc'.trans_eq (by ring)
        calc |lv.nu h.F t| * ‖potOpLine _ _ _ _ _ _ _ _ _ _ _‖
            ≤ (|Cr| * lv.Q ^ (3 : ℝ)) * ((16 * Cpot0 * M_df * (2 * π)) * lv.Q) :=
              mul_le_mul hnu_le (hp.trans h1) (norm_nonneg _) (by positivity)
          _ = (|Cr| * 16 * Cpot0 * M_df * (2 * π)) * (lv.Q ^ (3 : ℝ) * lv.Q) := by ring
          _ ≤ (|Cr| * 16 * Cpot0 * M_df * (2 * π)) * lv.Q ^ (82005 : ℝ) := mul_le_mul_of_nonneg_left hq4 (by positivity)
      have ht3 : ‖fieldCompLine hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn Z‖ ≤
          (exp 17 * (64 * CV)) * lv.Q ^ (82005 : ℝ) := by
        have h1 := fieldCompLine_norm_le hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn Z
        have h2 := mul_le_mul hexp_17 (hbox_le hc.2.2.2.2) (integral_nonneg fun _ => norm_nonneg _) (exp_pos _).le
        calc _ ≤ (exp 17 * (64 * CV)) * lv.Q ^ (82000 : ℝ) := (h1.trans h2).trans_eq (by ring)
          _ ≤ (exp 17 * (64 * CV)) * lv.Q ^ (82005 : ℝ) := mul_le_mul_of_nonneg_left hq82 (by positivity)
      have ht4 : ‖wienerLineConv hρt_pos.le (fieldCompLine hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn Z) Zx‖ ≤
          (exp 17 * (64 * CV) * (2 * π)) * lv.Q ^ (82005 : ℝ) := by
        have h1 := fieldCompLine_norm_le hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn Z
        have h2 := mul_le_mul hexp_17 (hbox_le hc.2.2.2.1) (integral_nonneg fun _ => norm_nonneg _) (exp_pos _).le
        have h3 := (wienerLineConv_norm_le hρt_pos.le _ _).trans (mul_le_mul (h1.trans h2) hZx_le (norm_nonneg _) (by positivity))
        calc _ ≤ (exp 17 * (64 * CV) * (2 * π)) * lv.Q ^ (82000 : ℝ) := h3.trans_eq (by ring)
          _ ≤ (exp 17 * (64 * CV) * (2 * π)) * lv.Q ^ (82005 : ℝ) := mul_le_mul_of_nonneg_left hq82 (by positivity)
      set T1 := (-Frame.bStar h.M h.F t) • (mulJetConstLine JetC.coordY Zx + wienerLineConv hρt_pos.le Z Zx)
      set T2 := lv.nu h.F t • potOpLine hP.lo_pos hP.lo_lt_hi hρt_pos.le ϱ P.p (profile_p_contDiff hP) d Λmax 1 Zx Z
      set T3 := fieldCompLine hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.2.continuousOn Z
      set T4 := wienerLineConv hρt_pos.le (fieldCompLine hρt_pos.le ϱ hRb_pos hΛ₀_pos.le hc.1.1.continuousOn Z) Zx
      have hR_eq : R_ρ = T1 + T2 + T3 - T4 := rfl
      rw [hR_eq]
      linarith only [norm_sub_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2, ht1, ht2, ht3, ht4]
    -- Apply `evalLineGraph_trunc_tail_cmLe` on `R_ρ` and then `hRes_bd` (`resGraph_scalar_cm_bound`)!
    have hρt_ge1 : 1 ≤ ρ_t := by
      have h1 : lv.L ^ 2 ≤ lv.Q := by
        have h2 : lv.L ^ (12 : ℝ) ≤ 1 * lv.Q := hL12 L1 j hL1 hj hL_L12
        calc lv.L ^ 2 = lv.L ^ (2 : ℝ) := (rpow_ofNat _ 2).symm
          _ ≤ lv.L ^ (12 : ℝ) := rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          _ ≤ lv.Q := by linarith only [h2]
      have h2 : lv.Q ^ (42000 : ℝ) * lv.L ^ 2 ≤ lv.D := by
        have hq : lv.Q ^ (42000 : ℝ) * lv.Q = lv.Q ^ (42001 : ℝ) := by
          rw [show lv.Q ^ (42000 : ℝ) * lv.Q = lv.Q ^ (42000 : ℝ) * lv.Q ^ (1 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]; norm_num
        have hq2 : lv.Q ^ (42001 : ℝ) ≤ lv.Q ^ (100000 : ℝ) := rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
        have hD15 : lv.D ^ (1 / 5 : ℝ) ≤ lv.D := by
          calc lv.D ^ (1 / 5 : ℝ) ≤ lv.D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD_ge1 (by norm_num)
            _ = lv.D := rpow_one _
        have hcoef : 1 / (400 * (2 * P.hi + P.lo + 1)) ≤ 1 := by
          rw [div_le_one (by have := hP.lo_pos; positivity)]; linarith only [hP.lo_pos, hhi_pos]
        calc lv.Q ^ (42000 : ℝ) * lv.L ^ 2 ≤ lv.Q ^ (42000 : ℝ) * lv.Q := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = lv.Q ^ (42001 : ℝ) := hq
          _ ≤ lv.Q ^ (100000 : ℝ) := hq2
          _ ≤ 1 / (400 * (2 * P.hi + P.lo + 1)) * lv.D ^ (1 / 5 : ℝ) := hD_big2
          _ ≤ 1 * lv.D := mul_le_mul hcoef hD15 (by positivity) zero_le_one
          _ = lv.D := one_mul _
      refine le_trans ?_ hρt_lo
      rw [div_div, one_le_div (by positivity)]
      exact h2
    have htail := evalLineGraph_trunc_tail_cmLe (k := m) (i := m + 2) (by omega) hP hρt_pos hΛ₁_pos.le R_ρ
    rw [← hres_eq] at htail
    have hZ_eps := hevalE_eps_min h u hu t
    have hZ_ok : GraphOK P (evalEFun L1 j t0 h u t) :=
      graphOK_of_cmLe hP ⟨hZ_eps.1.of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)),
        fun r hr q hq => (hZ_eps.2 r (by omega) q hq).trans (min_le_left _ _)⟩ (min_le_left _ _) (min_le_right _ _)
    have hZ_cm : CmLe P (m + 1) (evalEFun L1 j t0 h u t) ε₀ :=
      ⟨hZ_eps.1, fun r hr q hq => (hZ_eps.2 r hr q hq).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hres_scalar := hRes_bd (evalEFun L1 j t0 h u t) (resGraphEFun ϱ hP m L1 j t0 h u t) _ (by positivity)
      hZ_ok hZ_cm htail k hk p
    refine hres_scalar.trans ?_
    -- Show `C_res * (2^m * m!^2 * max 1 (4π / ρ_t)^m * exp(-(ρ_t/2) Λ₁) * ‖R_ρ‖) ≤ exp (-M')`!
    have hmax4pi : max 1 (4 * π / ρ_t) ≤ 4 * π := max_le (by linarith only [Real.pi_gt_three])
      (div_le_self (by positivity) hρt_ge1)
    have hexp_tail : exp (-(ρ_t / 2) * Lambda1 L1 j) ≤ exp (-10 * M') := by
      rw [show -(ρ_t / 2) * Lambda1 L1 j = -(ρ_t * Lambda1 L1 j / 2) by ring, hM'_c]
      exact hec_t.2.2.2.2.1.trans hec_t.2.2.2.2.2
    have hQ_rpow_le_exp9 : lv.Q ^ (82006 : ℝ) ≤ exp (9 * M') := by
      have hlogQ : log lv.Q ≤ lv.Q := by linarith [Real.log_le_sub_one_of_pos hQ_pos]
      have hQ2 : lv.Q ^ 2 ≤ M' := by
        rw [hM'_val, hQ_pow_nat 2]; exact rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
      have hexp_le : (82006 : ℝ) * log lv.Q ≤ 9 * M' := by
        have hM'_pos : 0 < M' := by rw [hM'_val]; positivity
        have h1 : (82006 : ℝ) * log lv.Q ≤ (82006 : ℝ) * lv.Q := mul_le_mul_of_nonneg_left hlogQ (by norm_num)
        have h2 : (82006 : ℝ) * lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hQc3, hQ_pos]
        linarith only [h1, h2, hQ2, hM'_pos]
      calc lv.Q ^ (82006 : ℝ) = exp ((82006 : ℝ) * log lv.Q) := by rw [rpow_def_of_pos hQ_pos, mul_comm]
        _ ≤ exp (9 * M') := exp_le_exp.2 hexp_le
    have hconst_Q : C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
        (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
          exp 17 * (64 * CV) * (1 + 2 * π)) ≤ lv.Q := by
      have h1 : C_res ≤ C_res + 1 := by linarith only []
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m)
      have h3 := mul_le_mul h2 (show 2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
          exp 17 * (64 * CV) * (1 + 2 * π) ≤
          2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
            exp 17 * (64 * CV) * (1 + 2 * π) + 100 by linarith only []) (by positivity) (by positivity)
      nlinarith only [h3, hQc2, show (0 : ℝ) ≤ (C_res + 1) * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
        (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
          exp 17 * (64 * CV) * (1 + 2 * π) + 100) by positivity]
    have hpow_le : max 1 (4 * π / ρ_t) ^ m ≤ (4 * π) ^ m := pow_le_pow_left₀ (by positivity) hmax4pi m
    calc C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((m.factorial : ℝ) * max 1 (4 * π / ρ_t) ^ m *
            exp (-(ρ_t / 2) * Lambda1 L1 j)) * ‖R_ρ‖)
        = C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * max 1 (4 * π / ρ_t) ^ m) *
            ‖R_ρ‖ * exp (-(ρ_t / 2) * Lambda1 L1 j) := by ring
      _ ≤ C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
            ((2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
              exp 17 * (64 * CV) * (1 + 2 * π)) * lv.Q ^ (82005 : ℝ)) * exp (-10 * M') := by
          have ha := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2))
          have ha' : C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * max 1 (4 * π / ρ_t) ^ m) ≤
              C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) := by
            have he1 : C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * max 1 (4 * π / ρ_t) ^ m =
                C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * max 1 (4 * π / ρ_t) ^ m) := by ring
            have he2 : C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) * (4 * π) ^ m =
                C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) := by ring
            linarith only [ha, he1, he2]
          exact mul_le_mul (mul_le_mul ha' hR_norm (norm_nonneg _) (by positivity)) hexp_tail (exp_pos _).le (by positivity)
      _ = (C_res * ((2 : ℝ) ^ m * (m.factorial : ℝ) ^ 2 * (4 * π) ^ m) *
            (2 * |K.C| * (P.hi + 3) * (2 * π) + |Cr| * 16 * Cpot0 * M_df * (2 * π) +
              exp 17 * (64 * CV) * (1 + 2 * π))) * lv.Q ^ (82005 : ℝ) * exp (-10 * M') := by ring
      _ ≤ lv.Q * lv.Q ^ (82005 : ℝ) * exp (-10 * M') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_Q (by positivity)) (exp_pos _).le
      _ = lv.Q ^ (82006 : ℝ) * exp (-10 * M') := by
          rw [show lv.Q * lv.Q ^ (82005 : ℝ) = lv.Q ^ (1 : ℝ) * lv.Q ^ (82005 : ℝ) by rw [rpow_one], ← rpow_add hQ_pos]
          norm_num
      _ ≤ exp (9 * M') * exp (-10 * M') := mul_le_mul_of_nonneg_right hQ_rpow_le_exp9 (exp_pos _).le
      _ = exp (-M') := by rw [← exp_add]; exact congrArg exp (by ring)
  -- (7) `evalE_tendsto` (5 lines thanks to `wienerLineTrunc Λmax` in `evalEFun`!)
  have hevalE_tendsto : ∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
      (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
      Tendsto un atTop (𝓝 u) →
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ' ∈ Icc (0 : ℝ) 1,
        CmLe P m (fun p => evalEFun L1 j t0 (hn n) (un n) (τ' * t0 (hn n)) p -
          evalEFun L1 j t0 h u (τ' * t0 h) p) ε := by
    intro hn h un u hhn hh _ hun_tend ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hun_tend (ε / B_eval) (by positivity)
    refine ⟨N, fun n hn' τ' hτ' => ?_⟩
    have hdiff_eq : (fun p => evalEFun L1 j t0 (hn n) (un n) (τ' * t0 (hn n)) p -
          evalEFun L1 j t0 h u (τ' * t0 h) p) =
        evalEFun L1 j t0 h (un n - u) (τ' * t0 h) := by
      ext p
      unfold evalEFun
      rw [mul_div_cancel_right₀ _ (h𝒦 (hn n) (hhn n)).2.t0_pos.ne',
        mul_div_cancel_right₀ _ (h𝒦 h hh).2.t0_pos.ne',
        ← evalLineGraph_sub le_rfl, ← wienerLineTrunc_sub]
      rfl
    rw [hdiff_eq]
    have hcm := hevalE_cm_k (k := m) (by omega) h (un n - u) (τ' * t0 h)
    refine ⟨hcm.1, fun r hr q hq => (hcm.2 r hr q hq).trans ?_⟩
    have hd : ‖un n - u‖ < ε / B_eval := by simpa [dist_eq_norm] using hN n hn'
    calc B_eval * ‖(un n - u) (clamp01 (τ' * t0 h / t0 h))‖
        ≤ B_eval * ‖un n - u‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) hBeval_pos.le
      _ ≤ B_eval * (ε / B_eval) := mul_le_mul_of_nonneg_left hd.le hBeval_pos.le
      _ = ε := mul_div_cancel₀ _ hBeval_pos.ne'
  exact ⟨hevalE_init, fun h hh u hfix hu => (hchar_c1_pde h hh u hfix hu).1,
    hevalE_bd, hsmall_Q_D, fun h hh u hfix hu => (hchar_c1_pde h hh u hfix hu).2,
    hresE_cm, hevalE_tendsto⟩

/-- Master `(B5.2)` theorem: combines `earlyInst_op` and `earlyInst_eval` into a single threshold
`L₀ ≥ 3`, discharging ALL `(B5.2)` obligations plus `early_fixed_point_weight` for `LateInst.lean`! -/
theorem earlyInst_all (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (K : OldConsts) (τ c₁ CV cr Cr lamlo lamhi : ℝ)
    (hτ : 0 < τ) (hCV : 0 < CV) (hcr : 0 < cr) (hlamlo : 0 < lamlo) (hlamhi : lamlo ≤ lamhi)
    (m : ℕ) (Cm : ℝ) (hCm : 86000 ≤ Cm) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      1 ≤ L1 → 2 ≤ j → L₀ ≤ Params.L L1 j → lamlo ≤ lamf → lamf ≤ lamhi →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV (level L1 j) ∧ Joint (level L1 j) lamf τ cr Cr h (t0 h) (cf h)) →
      let lv := level L1 j
      let Re : ℝ := lv.Q ^ (85000 : ℝ) / lv.D ^ (9 / 10 : ℝ)
      let Se := EarlySym P m L1 j
      let Te := TeFun ϱ hP m L1 j t0
      let Ve := VeFun ϱ L1 j
      let evalE := evalEFun (P := P) (m := m) L1 j t0
      let resGraphE := resGraphEFun ϱ hP m L1 j t0
      ((0 : EarlySpace P m) ∈ Se) ∧
      IsClosed Se ∧
      (0 ≤ Re) ∧
      (∀ h ∈ 𝒦, ‖Te h 0‖ ≤ (1 - (1 / 2 : ℝ)) * Re) ∧
      (∀ h ∈ 𝒦, ∀ u v : EarlySpace P m, ‖u‖ ≤ Re → ‖v‖ ≤ Re → ‖Te h u - Te h v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ Se → Te h u ∈ Se) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        ∀ u : EarlySpace P m, ‖u‖ ≤ Re → Tendsto (fun n => Te (hn n) u) atTop (𝓝 (Te h u))) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        u ∈ Se ∧ ∀ τ' : Icc (0 : ℝ) 1,
          lineWeightENorm (rhoEarly L1 j (Frame.g h.F) (τ' * t0 h)) (u τ') ≤ ENNReal.ofReal Re) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E → evalE h u 0 p = 0) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => evalE h u a.1 a.2) (Icc 0 (t0 h) ×ˢ (univ ×ˢ P.E))) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, ‖u‖ ≤ Re → u ∈ Se →
        ∀ t ∈ Icc 0 (t0 h), OddGraph (evalE h u t) ∧
          CmLe P (max m 1) (evalE h u t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))) ∧
      (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ) ≤ min (P.lo / 2) (1 / 2)) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ t ∈ Icc 0 (t0 h), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          let Ze := evalE h u
          let W : ℝ → ℝ × ℝ → ℝ := fun σ => graphScalar P (Ze σ)
          let vel : ℝ × ℝ := stripVelocity ϱ lv ⟨h.M, h.F, h.b0, Ve h, fun _ _ => 0⟩ ⟨W, fun _ => 0⟩ t (q.1, q.2 + Ze t q)
          HasDerivWithinAt (fun σ => Ze σ q)
            (vel.2 - (2 * Frame.chi h.M h.F t * q.1 +
              Frame.bStar h.M h.F t * (q.2 + Ze t q) + vel.1) *
              deriv (fun x => Ze t (x, q.2)) q.1 + resGraphE h u t q) (Icc 0 (t0 h)) t) ∧
      (∀ h ∈ 𝒦, ∀ u : EarlySpace P m, Te h u = u → ‖u‖ ≤ Re →
        ∀ t ∈ Ioo 0 (t0 h), ∀ k ≤ m, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ k
              (fun q : ℝ × ℝ => -resGraphE h u t (q.1, invLabel P (evalE h u t) q) *
                fderiv ℝ (graphScalar P (evalE h u t)) q (0, 1)) p‖ ≤ exp (-lv.calM')) ∧
      (∀ (hn : ℕ → StripInput) (h : StripInput) (un : ℕ → EarlySpace P m) (u : EarlySpace P m),
        (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 → StripInput.Tendsto lv τ hn h →
        Tendsto un atTop (𝓝 u) →
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ' ∈ Icc (0 : ℝ) 1,
          CmLe P m (fun p => evalE (hn n) (un n) (τ' * t0 (hn n)) p -
            evalE h u (τ' * t0 h) p) ε) := by
  obtain ⟨L1₀, hL1₀, hOp⟩ := earlyInst_op ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m
  obtain ⟨L2₀, hL2₀, hEv⟩ := earlyInst_eval ϱ hP K τ c₁ CV cr Cr lamlo lamhi hτ hCV hcr hlamlo hlamhi m Cm hCm
  refine ⟨max L1₀ L2₀, hL1₀.trans (le_max_left _ _),
    fun L1 j lamf 𝒦 t0 cf hL1 hj hL_ge hlam_lo hlam_hi h𝒦 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hOp L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_left _ _).trans hL_ge) hlam_lo hlam_hi h𝒦
  obtain ⟨h9, h10, h11, h12, h13, h14, h15⟩ :=
    hEv L1 j lamf 𝒦 t0 cf hL1 hj ((le_max_right _ _).trans hL_ge) hlam_lo hlam_hi h𝒦 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end SQG.Slow
