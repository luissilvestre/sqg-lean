/-
Helper module for `SQG.saddle_sign` (`sqg.tex` (e:saddlesign), lines 1523–1527):
entries of the velocity Jacobian at the origin for the graph perturbation `r Z₁`.

Architecture (completely self-contained, zero singular integrals):
1. Strip profile `b` and `graphScalar P Z` elementary continuity, support, and exact
   Fubini–FTC formula:
     `∫ Y in (-M)..M, F Y * (graphScalar P Z (x, Y) - P.b Y)
        = ∫ y in P.E, P.p y * ∫ s in y..(y + Z (x, y)), F s`.
2. For any bounded continuous `ψ` supported in `P.lo / 2 ≤ |w.2| ≤ P.hi + P.lo / 2`,
   `fullVel ϱ (fun w => P.b w.2 + ψ w) z = (stripU P z.2, 0) + Vψ ψ z` on `osqr (P.lo / 4)`,
   and `jac (Vψ ψ) 0` is given by explicit absolutely convergent integrals against `∇ bsK (-w)`.
3. One-step IBP from `WaveCosine.integral_sin_mul_id_div_rpow_three_halves`:
     `∫ X, d1K2 (-X, -y) * (-cos (lam * X)) = lam ^ 2 * gker lam y`.
4. Combining (1)–(3) with `Z1_bounds_strip_core hS 2` yields `saddle_sign_core`.
-/
import Sqg.Strip.Wave.Z1Bounds

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.WaveSaddle

/-! ### Part 1: Strip profile `b`, `graphScalar`, and Fubini–FTC formula -/

lemma strip_p_odd {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.p (-y) = -P.p y := by
  unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring

lemma strip_p_zero_of_abs_le {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.p y = 0 := by
  have hnot : |y| ∉ Ioo P.lo P.hi := fun h => not_lt.mpr hy h.1
  have hφ0 : P.φ y = 0 := by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hnot
    rcases le_or_gt 0 y with h | h
    · rwa [abs_of_nonneg h] at h1
    · rwa [abs_of_neg h, hP.φ_even] at h1
  simp [Profile.p, hφ0]

lemma strip_p_zero_of_abs_ge {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.p y = 0 := by
  have hnot : |y| ∉ Ioo P.lo P.hi := fun h => not_lt.mpr hy h.2
  have hφ0 : P.φ y = 0 := by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hnot
    rcases le_or_gt 0 y with h | h
    · rwa [abs_of_nonneg h] at h1
    · rwa [abs_of_neg h, hP.φ_even] at h1
  simp [Profile.p, hφ0]

lemma strip_b_even {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.b (-y) = P.b y := by
  have hd : ∀ t : ℝ, deriv (fun s => P.b (-s) - P.b s) t = 0 := fun t => by
    have h1 : HasDerivAt (fun s => P.b (-s)) (-deriv P.b (-t)) t := by
      have h := (hP.b_smooth.differentiable (by simp) (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
      have heq : (fun s => P.b (-s)) = P.b ∘ Neg.neg := rfl
      rw [heq]; convert h using 1; ring
    have h2 : HasDerivAt P.b (deriv P.b t) t :=
      (hP.b_smooth.differentiable (by simp) t).hasDerivAt
    have hsub : HasDerivAt (fun s => P.b (-s) - P.b s) (-deriv P.b (-t) - deriv P.b t) t := h1.sub h2
    rw [hsub.deriv, hP.b_deriv (-t), hP.b_deriv t, strip_p_odd hP t]; ring
  have hdiff : Differentiable ℝ (fun s => P.b (-s) - P.b s) :=
    (hP.b_smooth.differentiable (by simp)).comp differentiable_neg |>.sub
      (hP.b_smooth.differentiable (by simp))
  have hconst := is_const_of_deriv_eq_zero hdiff hd y 0
  simp only [neg_zero, sub_self] at hconst
  linarith

lemma strip_b_eq_one_of_abs_le {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.b y = 1 := by
  have hftc : P.b y - P.b 0 = ∫ t in (0 : ℝ)..y, deriv P.b t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
      ((hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable 0 y)
  have hzero : ∫ t in (0 : ℝ)..y, deriv P.b t = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..y, deriv P.b t = ∫ _ in (0 : ℝ)..y, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hP.b_deriv]
      have ht_le : |t| ≤ P.lo := by
        rcases le_or_gt 0 y with h | h
        · rw [uIcc_of_le h] at ht
          rw [abs_of_nonneg ht.1]
          exact ht.2.trans ((le_abs_self y).trans hy)
        · rw [uIcc_of_ge h.le] at ht
          rw [abs_of_nonpos ht.2]
          have : -t ≤ -y := by linarith [ht.1]
          exact this.trans (by rwa [abs_of_neg h] at hy)
      simp [strip_p_zero_of_abs_le hP ht_le]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, hP.b_zero] at hftc
  linarith

lemma strip_b_eq_zero_of_abs_ge {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.b y = 0 := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact hP.b_top y hy
  · rw [abs_of_neg h] at hy; rw [← strip_b_even hP]; exact hP.b_top (-y) hy

lemma strip_b_antitone_nonneg {P : Profile} (hP : P.IsStrip) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    P.b b ≤ P.b a := by
  have hftc : P.b b - P.b a = ∫ t in a..b, (-P.p t) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
      ((hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable a b)).symm.trans ?_
    exact intervalIntegral.integral_congr fun t _ => hP.b_deriv t
  have hnonpos : ∫ t in a..b, (-P.p t) ≤ 0 := by
    have h1 : 0 ≤ ∫ t in a..b, P.p t := intervalIntegral.integral_nonneg hab fun t ht => by
      unfold Profile.p
      have ht0 : 0 ≤ t := ha.trans ht.1
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · rw [Real.sign_of_pos ht_pos]; positivity
    rw [intervalIntegral.integral_neg]; linarith
  linarith

lemma strip_b_range {P : Profile} (hP : P.IsStrip) (y : ℝ) : 0 ≤ P.b y ∧ P.b y ≤ 1 := by
  have h1 : P.b |y| = P.b y := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, strip_b_even hP]
  rw [← h1]
  constructor
  · by_cases h : |y| ≤ P.hi
    · rw [← hP.b_top P.hi le_rfl]
      exact strip_b_antitone_nonneg hP (abs_nonneg y) h
    · rw [hP.b_top |y| (le_of_not_ge h)]
  · rw [← hP.b_zero]
    exact strip_b_antitone_nonneg hP le_rfl (abs_nonneg y)

lemma strip_p_continuous {P : Profile} (hP : P.IsStrip) : Continuous P.p := by
  have heq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
  rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg

lemma strip_p_bounded {P : Profile} (hP : P.IsStrip) :
    ∃ Mp : ℝ, 1 ≤ Mp ∧ ∀ y : ℝ, |P.p y| ≤ Mp := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((strip_p_continuous hP).continuousOn (s := Icc (-P.hi) P.hi))
  refine ⟨max M0 1, le_max_right _ _, fun y => ?_⟩
  by_cases hy : |y| ≤ P.hi
  · exact ((Real.norm_eq_abs (P.p y)) ▸ hM0 y (abs_le.mp hy)).trans (le_max_left _ _)
  · rw [strip_p_zero_of_abs_ge hP (le_of_not_ge hy), abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

lemma strip_b_eq_integral_pos {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (_hy1 : P.lo ≤ y) (_hy2 : y ≤ P.hi) :
    P.b y = ∫ t in y..P.hi, P.p t := by
  have hftc : P.b P.hi - P.b y = ∫ t in y..P.hi, (-P.p t) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
      ((hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable y P.hi)
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => hP.b_deriv t
  rw [hP.b_top P.hi le_rfl, zero_sub, intervalIntegral.integral_neg] at hftc
  linarith

lemma strip_b_eq_integral_neg {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (_hy1 : -P.hi ≤ y) (_hy2 : y ≤ -P.lo) :
    P.b y = ∫ t in (-P.hi)..y, (-P.p t) := by
  have hftc : P.b y - P.b (-P.hi) = ∫ t in (-P.hi)..y, (-P.p t) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
      ((hP.b_smooth.continuous_deriv (by simp)).intervalIntegrable (-P.hi) y)
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => hP.b_deriv t
  have hb_neg : P.b (-P.hi) = 0 := by rw [strip_b_even hP, hP.b_top P.hi le_rfl]
  rw [hb_neg, sub_zero] at hftc
  exact hftc

/-- Admissibility hypotheses on a graph displacement `Z` (stronger room `≤ lo / 4`,
`1/4`-Lipschitz in `y` on each component of `E`, and jointly continuous on `ℝ × E`). -/
structure TightGraph (P : Profile) (Z : ℝ × ℝ → ℝ) : Prop where
  small : ∀ x, ∀ y ∈ P.E, |Z (x, y)| ≤ P.lo / 4
  lip_y : ∀ x, ∀ y ∈ P.E, ∀ y' ∈ P.E, 0 < y * y' → |Z (x, y) - Z (x, y')| ≤ |y - y'| / 4
  cont : ContinuousOn Z (univ ×ˢ P.E)

lemma TightGraph.toGraphOK {P : Profile} {Z : ℝ × ℝ → ℝ} (hZ : TightGraph P Z) (hP : P.IsStrip) :
    GraphOK P Z :=
  ⟨fun x y hy => (hZ.small x y hy).trans (by linarith [hP.lo_pos]),
   fun x y hy y' hy' hpos => (hZ.lip_y x y hy y' hy' hpos).trans (by linarith [abs_nonneg (y - y')])⟩

/-- Strict monotonicity (with slope `≥ 3/4`) of `y ↦ y + Z(x, y)` on each component of `P.E`. -/
lemma TightGraph.g_step_ge {P : Profile} {Z : ℝ × ℝ → ℝ} (hZ : TightGraph P Z) (x : ℝ)
    {y₁ y₂ : ℝ} (h1 : y₁ ∈ P.E) (h2 : y₂ ∈ P.E) (hsign : 0 < y₁ * y₂) (hle : y₁ ≤ y₂) :
    3 / 4 * (y₂ - y₁) ≤ (y₂ + Z (x, y₂)) - (y₁ + Z (x, y₁)) := by
  have hlip := hZ.lip_y x y₂ h2 y₁ h1 (by rwa [mul_comm])
  rw [abs_of_nonneg (by linarith : 0 ≤ y₂ - y₁)] at hlip
  have := (abs_le.mp hlip).1
  linarith

/-- On `Y ≤ P.lo / 2`, `graphScalar P Z (x, Y)` equals `P.b c₋` for the clamped inverse `c₋` on `[-hi, -lo]`,
and vanishes for `Y ≤ -(hi + lo / 2)` while equaling `1` on `|Y| ≤ lo / 2`. -/
lemma graphScalar_eq_one_of_abs_le {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) (x : ℝ) {Y : ℝ} (hY : |Y| ≤ P.lo / 2) :
    graphScalar P Z (x, Y) = 1 := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hS_eq : {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = Icc (-P.hi) (-P.lo) := by
    ext y
    simp only [Set.mem_ofPred_eq, hE_eq, mem_union, mem_Icc]
    constructor
    · rintro ⟨hy | hy, hle⟩
      · exact hy
      · have hsm := (abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inr hy))).1
        have hY_le := (abs_le.mp hY).2
        linarith [hy.1]
    · intro hy
      refine ⟨Or.inl hy, ?_⟩
      have hsm := (abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inl hy))).2
      have hY_ge := (abs_le.mp hY).1
      linarith [hy.2]
  have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
    refine ⟨-P.lo, by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩, ?_⟩
    have hsm := (abs_le.mp (hZ.small x (-P.lo) (by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩))).2
    have hY_ge := (abs_le.mp hY).1
    linarith
  unfold graphScalar
  dsimp only
  simp only [hne, ↓reduceIte, hS_eq, csSup_Icc (by linarith : -P.hi ≤ -P.lo)]
  exact strip_b_eq_one_of_abs_le hP (by rw [abs_neg, abs_of_pos hlo])

lemma graphScalar_eq_zero_of_abs_ge {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) (x : ℝ) {Y : ℝ} (hY : P.hi + P.lo / 2 ≤ |Y|) :
    graphScalar P Z (x, Y) = 0 := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  rcases le_or_gt 0 Y with hY0 | hY0
  · rw [abs_of_nonneg hY0] at hY
    have hS_eq : {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = P.E := by
      ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hy
      have hsm := (abs_le.mp (hZ.small x y hy)).2
      have hy_le : y ≤ P.hi := (le_abs_self y).trans hy.2
      linarith
    have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
      refine ⟨P.hi, by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩, ?_⟩
      have hsm := (abs_le.mp (hZ.small x P.hi (by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩))).2
      linarith
    unfold graphScalar; dsimp only
    simp only [hne, ↓reduceIte, hS_eq]
    have hsup : sSup P.E = P.hi := by
      refine le_antisymm ?_ ?_
      · exact csSup_le ⟨P.hi, by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩⟩ fun y hy => (le_abs_self y).trans hy.2
      · exact le_csSup ⟨P.hi, fun y hy => (le_abs_self y).trans hy.2⟩ (by rw [hE_eq]; right; exact ⟨hlt.le, le_rfl⟩)
    rw [hsup, hP.b_top P.hi le_rfl]
  · rw [abs_of_neg hY0] at hY
    have hnot : ¬ ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
      rintro ⟨y, hy, hle⟩
      have hsm := (abs_le.mp (hZ.small x y hy)).1
      have hy_ge : -P.hi ≤ y := by linarith [(abs_le.mp hy.2).1]
      linarith
    unfold graphScalar; dsimp only
    simp only [hnot, ↓reduceIte]
    exact hP.b_top P.hi le_rfl

/-- Exact indicator-integral representation of `graphScalar P Z (x, Y)` on `Y ≤ 0` and `Y ≥ 0`. -/
lemma graphScalar_eq_indicator_pos {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) (x : ℝ) {Y : ℝ} (hY0 : 0 ≤ Y) :
    graphScalar P Z (x, Y) =
      ∫ y in Icc P.lo P.hi, (if Y ≤ y + Z (x, y) then P.p y else 0) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
    refine ⟨-P.lo, by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩, ?_⟩
    have hsm := (abs_le.mp (hZ.small x (-P.lo) (by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩))).2
    linarith
  have hbdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
    ⟨P.hi, fun y hy => (le_abs_self y).trans hy.1.2⟩
  set ystar : ℝ := sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}
  have hgs : graphScalar P Z (x, Y) = P.b ystar := by
    unfold graphScalar; dsimp only [ystar]; simp only [hne, ↓reduceIte]
  rw [hgs]
  -- Let `c = max P.lo ystar ∈ [P.lo, P.hi]`.
  have hystar_le : ystar ≤ P.hi := csSup_le (by rcases hne with ⟨y, h1, h2⟩; exact ⟨y, h1, h2⟩)
    fun y hy => (le_abs_self y).trans hy.1.2
  have hcont_g : ContinuousOn (fun y => y + Z (x, y)) (Icc P.lo P.hi) :=
    continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩)
  -- Case split: `Y < P.lo + Z(x, P.lo)` vs `P.lo + Z(x, P.lo) ≤ Y`
  by_cases hlow : Y < P.lo + Z (x, P.lo)
  · -- Then every `y ∈ [P.lo, P.hi]` has `Y < y + Z(x, y)`, so `ystar = -P.lo` and `P.b ystar = 1`.
    have hystar_eq : ystar = -P.lo := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (by rcases hne with ⟨y, h1, h2⟩; exact ⟨y, h1, h2⟩) fun y ⟨hyE, hyle⟩ => ?_
        rw [hE_eq] at hyE
        rcases hyE with hyE | hyE
        · exact hyE.2
        · have hstep := hZ.g_step_ge x (by rw [hE_eq]; exact Or.inr ⟨le_rfl, hlt.le⟩)
            (by rw [hE_eq]; exact Or.inr hyE) (mul_pos hlo (lt_of_lt_of_le hlo hyE.1)) hyE.1
          linarith [hyE.1]
      · refine le_csSup hbdd ⟨by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩, ?_⟩
        have hsm := (abs_le.mp (hZ.small x (-P.lo) (by rw [hE_eq]; left; exact ⟨by linarith, le_rfl⟩))).2
        linarith
    rw [hystar_eq, strip_b_eq_one_of_abs_le hP (by rw [abs_neg, abs_of_pos hlo])]
    have h1 : P.b P.lo = 1 := strip_b_eq_one_of_abs_le hP (by rw [abs_of_pos hlo])
    rw [← h1, strip_b_eq_integral_pos hP le_rfl hlt.le,
      intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hstep := hZ.g_step_ge x (by rw [hE_eq]; exact Or.inr ⟨le_rfl, hlt.le⟩)
      (by rw [hE_eq]; exact Or.inr hy) (mul_pos hlo (lt_of_lt_of_le hlo hy.1)) hy.1
    have hcond : Y ≤ y + Z (x, y) := by linarith [hlow, hstep, hy.1]
    simp [hcond]
  · push Not at hlow
    have hystar_ge : P.lo ≤ ystar :=
      le_csSup hbdd ⟨by rw [hE_eq]; right; exact ⟨le_rfl, hlt.le⟩, hlow⟩
    rw [strip_b_eq_integral_pos hP hystar_ge hystar_le,
      intervalIntegral.integral_of_le hystar_le, setIntegral_congr_set Ioc_ae_eq_Icc]
    -- Show `y + Z(x, y) ≤ Y` for `y < ystar` and `Y < y + Z(x, y)` for `y > ystar` on `[P.lo, P.hi]`.
    have hgt : ∀ y ∈ Icc P.lo P.hi, ystar < y → Y < y + Z (x, y) := by
      intro y hy hgt
      by_contra hle; push Not at hle
      have : y ≤ ystar := le_csSup hbdd ⟨by rw [hE_eq]; exact Or.inr hy, hle⟩
      linarith
    have hlt_y : ∀ y ∈ Icc P.lo P.hi, y < ystar → y + Z (x, y) < Y := by
      intro y hy hylt
      -- Since `y < ystar = sSup S`, there is `y' ∈ S` with `y < y'`
      obtain ⟨y', ⟨hy'E, hy'le⟩, hy_lt_y'⟩ :=
        exists_lt_of_lt_csSup (by rcases hne with ⟨z, h1, h2⟩; exact ⟨z, h1, h2⟩) hylt
      have hy'pos : 0 < y' := lt_trans (lt_of_lt_of_le hlo hy.1) hy_lt_y'
      have hstep := hZ.g_step_ge x (by rw [hE_eq]; exact Or.inr hy) hy'E
        (mul_pos (lt_of_lt_of_le hlo hy.1) hy'pos) hy_lt_y'.le
      linarith
    have hset : ∫ y in Icc P.lo P.hi, (if Y ≤ y + Z (x, y) then P.p y else 0) =
        ∫ y in Icc P.lo P.hi, Set.indicator (Ioi ystar) P.p y := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hne_pt : ∀ᵐ y ∂volume, y ≠ ystar := by
        rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton, volume_singleton]
      filter_upwards [hne_pt] with y hne_y hy
      rcases lt_or_gt_of_ne hne_y with h | h
      · have hcond : ¬ (Y ≤ y + Z (x, y)) := not_le.mpr (hlt_y y hy h)
        have hnot : y ∉ Ioi ystar := not_lt.mpr h.le
        simp [hcond, hnot]
      · have hcond : Y ≤ y + Z (x, y) := (hgt y hy h).le
        have hmem : y ∈ Ioi ystar := h
        simp [hcond, hmem]
    rw [hset, setIntegral_indicator measurableSet_Ioi]
    have hinter : Icc P.lo P.hi ∩ Ioi ystar = Ioc ystar P.hi := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      constructor <;> intro h
      · exact ⟨h.2, h.1.2⟩
      · exact ⟨⟨hystar_ge.trans h.1.le, h.2⟩, h.1⟩
    rw [hinter, setIntegral_congr_set Ioc_ae_eq_Icc]

lemma graphScalar_eq_indicator_neg {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) (x : ℝ) {Y : ℝ} (hY0 : Y ≤ 0) :
    graphScalar P Z (x, Y) =
      ∫ y in Icc (-P.hi) (-P.lo), (if y + Z (x, y) ≤ Y then -P.p y else 0) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  by_cases hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y
  · have hbdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
      ⟨P.hi, fun y hy => (le_abs_self y).trans hy.1.2⟩
    set ystar : ℝ := sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}
    have hgs : graphScalar P Z (x, Y) = P.b ystar := by
      unfold graphScalar; dsimp only [ystar]; simp only [hne, ↓reduceIte]
    rw [hgs]
    have hystar_ge : -P.hi ≤ ystar := by
      rcases hne with ⟨y, hyE, hyle⟩
      have : -P.hi ≤ y := by linarith [(abs_le.mp hyE.2).1]
      exact this.trans (le_csSup hbdd ⟨hyE, hyle⟩)
    have hystar_le : ystar ≤ -P.lo := by
      refine csSup_le (by rcases hne with ⟨y, h1, h2⟩; exact ⟨y, h1, h2⟩) fun y ⟨hyE, hyle⟩ => ?_
      rw [hE_eq] at hyE
      rcases hyE with hyE | hyE
      · exact hyE.2
      · have hsm := (abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inr hyE))).1
        linarith [hyE.1]
    rw [strip_b_eq_integral_neg hP hystar_ge hystar_le,
      intervalIntegral.integral_of_le hystar_ge, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hgt : ∀ y ∈ Icc (-P.hi) (-P.lo), ystar < y → Y < y + Z (x, y) := by
      intro y hy hgt
      by_contra hle; push Not at hle
      have : y ≤ ystar := le_csSup hbdd ⟨by rw [hE_eq]; exact Or.inl hy, hle⟩
      linarith
    have hlt_y : ∀ y ∈ Icc (-P.hi) (-P.lo), y < ystar → y + Z (x, y) < Y := by
      intro y hy hylt
      obtain ⟨y', ⟨hy'E, hy'le⟩, hy_lt_y'⟩ :=
        exists_lt_of_lt_csSup (by rcases hne with ⟨z, h1, h2⟩; exact ⟨z, h1, h2⟩) hylt
      have hy'le_neg : y' ≤ -P.lo := by
        rw [hE_eq] at hy'E
        rcases hy'E with h | h
        · exact h.2
        · have hsm := (abs_le.mp (hZ.small x y' (by rw [hE_eq]; exact Or.inr h))).1
          linarith [h.1]
      have hsign : 0 < y * y' := mul_pos_of_neg_of_neg
        (lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hlo))
        (lt_of_le_of_lt hy'le_neg (neg_lt_zero.mpr hlo))
      have hstep := hZ.g_step_ge x (by rw [hE_eq]; exact Or.inl hy) hy'E hsign hy_lt_y'.le
      linarith
    have hset : ∫ y in Icc (-P.hi) (-P.lo), (if y + Z (x, y) ≤ Y then -P.p y else 0) =
        ∫ y in Icc (-P.hi) (-P.lo), Set.indicator (Iio ystar) (fun t => -P.p t) y := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hne_pt : ∀ᵐ y ∂volume, y ≠ ystar := by
        rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton, volume_singleton]
      filter_upwards [hne_pt] with y hne_y hy
      rcases lt_or_gt_of_ne hne_y with h | h
      · have hcond : y + Z (x, y) ≤ Y := (hlt_y y hy h).le
        have hmem : y ∈ Iio ystar := h
        simp [hcond, hmem]
      · have hcond : ¬ (y + Z (x, y) ≤ Y) := not_le.mpr (hgt y hy h)
        have hnot : y ∉ Iio ystar := not_lt.mpr h.le
        simp [hcond, hnot]
    rw [hset, setIntegral_indicator measurableSet_Iio]
    have hinter : Icc (-P.hi) (-P.lo) ∩ Iio ystar = Ico (-P.hi) ystar := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      constructor <;> intro h
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨⟨h.1, h.2.le.trans hystar_le⟩, h.2⟩
    rw [hinter, setIntegral_congr_set Ico_ae_eq_Icc]
  · unfold graphScalar; dsimp only; simp only [hne, ↓reduceIte, hP.b_top P.hi le_rfl]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hnot : ¬ (y + Z (x, y) ≤ Y) := fun hle =>
      hne ⟨y, by rw [hE_eq]; exact Or.inl hy, hle⟩
    simp [hnot]

/-- Continuity of `graphScalar P Z` on `ℝ × ℝ` when `TightGraph P Z`. -/
lemma graphScalar_continuous {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) : Continuous (graphScalar P Z) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  -- Continuous on `{q | q.2 ≥ 0}` and on `{q | q.2 ≤ 0}` via dominated convergence on the indicator integral
  have hp_cont : Continuous P.p := strip_p_continuous hP
  have hcont_pos : ContinuousOn (graphScalar P Z) {q : ℝ × ℝ | 0 ≤ q.2} := by
    intro q₀ hq₀
    have hlim : Tendsto (fun q : ℝ × ℝ =>
          ∫ y in Icc P.lo P.hi, (if q.2 ≤ y + Z (q.1, y) then P.p y else 0))
        (𝓝[ {q : ℝ × ℝ | 0 ≤ q.2} ] q₀)
        (𝓝 (∫ y in Icc P.lo P.hi, (if q₀.2 ≤ y + Z (q₀.1, y) then P.p y else 0))) := by
      -- Bound integrand by `|P.p y|` and prove pointwise convergence for all `y` except at most 1 root!
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hp_cont.continuousOn (s := Icc P.lo P.hi))
      refine tendsto_integral_filter_of_dominated_convergence (fun y => max Mp 0) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun q => ?_
        have hmeas_g : ContinuousOn (fun y => y + Z (q.1, y)) (Icc P.lo P.hi) :=
          continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩)
        have hset_meas : MeasurableSet {y ∈ Icc P.lo P.hi | q.2 ≤ y + Z (q.1, y)} :=
          (hmeas_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
        refine ((hp_cont.aestronglyMeasurable).indicator hset_meas).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hc : q.2 ≤ y + Z (q.1, y)
        · have hm : y ∈ {y ∈ Icc P.lo P.hi | q.2 ≤ y + Z (q.1, y)} := ⟨hy, hc⟩
          simp only [Set.indicator_of_mem hm, hc, ↓reduceIte]
        · have hm : y ∉ {y ∈ Icc P.lo P.hi | q.2 ≤ y + Z (q.1, y)} := fun h => hc h.2
          simp only [Set.indicator_of_notMem hm, hc, ↓reduceIte]
      · refine Eventually.of_forall fun q => ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        split_ifs
        · exact (hMp y hy).trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _
      · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      · -- At most one `y ∈ [P.lo, P.hi]` has `y + Z(q₀.1, y) = q₀.2` by strict monotonicity!
        have hsub : {y ∈ Icc P.lo P.hi | y + Z (q₀.1, y) = q₀.2}.Subsingleton := by
          intro y₁ ⟨h1, he1⟩ y₂ ⟨h2, he2⟩
          rcases lt_trichotomy y₁ y₂ with h | rfl | h
          · have hstep := hZ.g_step_ge q₀.1 (by rw [hE_eq]; exact Or.inr h1)
              (by rw [hE_eq]; exact Or.inr h2) (mul_pos (lt_of_lt_of_le hlo h1.1) (lt_of_lt_of_le hlo h2.1)) h.le
            linarith
          · rfl
          · have hstep := hZ.g_step_ge q₀.1 (by rw [hE_eq]; exact Or.inr h2)
              (by rw [hE_eq]; exact Or.inr h1) (mul_pos (lt_of_lt_of_le hlo h2.1) (lt_of_lt_of_le hlo h1.1)) h.le
            linarith
        have hnull : volume {y ∈ Icc P.lo P.hi | y + Z (q₀.1, y) = q₀.2} = 0 :=
          hsub.countable.measure_zero volume
        have hae : ∀ᵐ y ∂(volume.restrict (Icc P.lo P.hi)), y ∈ Icc P.lo P.hi ∧ y + Z (q₀.1, y) ≠ q₀.2 := by
          have h1 : ∀ᵐ y ∂volume, y ∉ {y ∈ Icc P.lo P.hi | y + Z (q₀.1, y) = q₀.2} := by
            rw [ae_iff]; convert hnull using 1; congr 1; ext y; simp [and_assoc]
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with y hy hnot
          exact ⟨hy, fun heq => hnot ⟨hy, heq⟩⟩
        filter_upwards [hae] with y ⟨hy, hne⟩
        have hZ_cont : ContinuousAt (fun q : ℝ × ℝ => y + Z (q.1, y)) q₀ := by
          have hmem : (q₀.1, y) ∈ univ ×ˢ P.E := ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩
          have hcw : ContinuousWithinAt Z (univ ×ˢ P.E) (q₀.1, y) := hZ.cont (q₀.1, y) hmem
          have h1 : ContinuousAt (fun q : ℝ × ℝ => Z (q.1, y)) q₀ := by
            have := hcw.comp (s := univ) (f := fun q : ℝ × ℝ => (q.1, y))
              (continuous_fst.prodMk continuous_const).continuousAt.continuousWithinAt
              (fun q _ => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩)
            rwa [continuousWithinAt_univ] at this
          exact continuousAt_const.add h1
        have hdiff_cont : ContinuousAt (fun q : ℝ × ℝ => y + Z (q.1, y) - q.2) q₀ :=
          hZ_cont.sub continuous_snd.continuousAt
        rcases lt_or_gt_of_ne hne with hlt_g | hgt_g
        · have hev : ∀ᶠ q in 𝓝 q₀, y + Z (q.1, y) - q.2 < 0 :=
            hdiff_cont.eventually (Iio_mem_nhds (by linarith))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hev] with q hq
          have hc1 : ¬ (q₀.2 ≤ y + Z (q₀.1, y)) := not_le.mpr hlt_g
          have hc2 : ¬ (q.2 ≤ y + Z (q.1, y)) := not_le.mpr (by linarith)
          simp [hc1, hc2]
        · have hev : ∀ᶠ q in 𝓝 q₀, 0 < y + Z (q.1, y) - q.2 :=
            hdiff_cont.eventually (Ioi_mem_nhds (by linarith))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hev] with q hq
          have hc1 : q₀.2 ≤ y + Z (q₀.1, y) := hgt_g.le
          have hc2 : q.2 ≤ y + Z (q.1, y) := by linarith
          simp [hc1, hc2]
    rw [ContinuousWithinAt, graphScalar_eq_indicator_pos hP hZ q₀.1 hq₀]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (graphScalar_eq_indicator_pos hP hZ q.1 hq).symm
  have hcont_neg : ContinuousOn (graphScalar P Z) {q : ℝ × ℝ | q.2 ≤ 0} := by
    intro q₀ hq₀
    have hlim : Tendsto (fun q : ℝ × ℝ =>
          ∫ y in Icc (-P.hi) (-P.lo), (if y + Z (q.1, y) ≤ q.2 then -P.p y else 0))
        (𝓝[ {q : ℝ × ℝ | q.2 ≤ 0} ] q₀)
        (𝓝 (∫ y in Icc (-P.hi) (-P.lo), (if y + Z (q₀.1, y) ≤ q₀.2 then -P.p y else 0))) := by
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hp_cont.neg.continuousOn (s := Icc (-P.hi) (-P.lo)))
      refine tendsto_integral_filter_of_dominated_convergence (fun y => max Mp 0) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun q => ?_
        have hmeas_g : ContinuousOn (fun y => y + Z (q.1, y)) (Icc (-P.hi) (-P.lo)) :=
          continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hy⟩)
        have hset_meas : MeasurableSet {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q.1, y) ≤ q.2} :=
          (hmeas_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
        refine ((hp_cont.neg.aestronglyMeasurable).indicator hset_meas).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hc : y + Z (q.1, y) ≤ q.2
        · have hm : y ∈ {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q.1, y) ≤ q.2} := ⟨hy, hc⟩
          simp only [Set.indicator_of_mem hm, hc, ↓reduceIte]; rfl
        · have hm : y ∉ {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q.1, y) ≤ q.2} := fun h => hc h.2
          simp only [Set.indicator_of_notMem hm, hc, ↓reduceIte]
      · refine Eventually.of_forall fun q => ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        split_ifs
        · exact (hMp y hy).trans (le_max_left _ _)
        · rw [norm_zero]; exact le_max_right _ _
      · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
      · have hsub : {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q₀.1, y) = q₀.2}.Subsingleton := by
          intro y₁ ⟨h1, he1⟩ y₂ ⟨h2, he2⟩
          have hneg1 : y₁ < 0 := lt_of_le_of_lt h1.2 (neg_lt_zero.mpr hlo)
          have hneg2 : y₂ < 0 := lt_of_le_of_lt h2.2 (neg_lt_zero.mpr hlo)
          rcases lt_trichotomy y₁ y₂ with h | rfl | h
          · have hstep := hZ.g_step_ge q₀.1 (by rw [hE_eq]; exact Or.inl h1)
              (by rw [hE_eq]; exact Or.inl h2) (mul_pos_of_neg_of_neg hneg1 hneg2) h.le
            linarith
          · rfl
          · have hstep := hZ.g_step_ge q₀.1 (by rw [hE_eq]; exact Or.inl h2)
              (by rw [hE_eq]; exact Or.inl h1) (mul_pos_of_neg_of_neg hneg2 hneg1) h.le
            linarith
        have hnull : volume {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q₀.1, y) = q₀.2} = 0 :=
          hsub.countable.measure_zero volume
        have hae : ∀ᵐ y ∂(volume.restrict (Icc (-P.hi) (-P.lo))),
            y ∈ Icc (-P.hi) (-P.lo) ∧ y + Z (q₀.1, y) ≠ q₀.2 := by
          have h1 : ∀ᵐ y ∂volume, y ∉ {y ∈ Icc (-P.hi) (-P.lo) | y + Z (q₀.1, y) = q₀.2} := by
            rw [ae_iff]; convert hnull using 1; congr 1; ext y; simp [and_assoc]
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h1] with y hy hnot
          exact ⟨hy, fun heq => hnot ⟨hy, heq⟩⟩
        filter_upwards [hae] with y ⟨hy, hne⟩
        have hZ_cont : ContinuousAt (fun q : ℝ × ℝ => y + Z (q.1, y)) q₀ := by
          have hmem : (q₀.1, y) ∈ univ ×ˢ P.E := ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hy⟩
          have hcw : ContinuousWithinAt Z (univ ×ˢ P.E) (q₀.1, y) := hZ.cont (q₀.1, y) hmem
          have h1 : ContinuousAt (fun q : ℝ × ℝ => Z (q.1, y)) q₀ := by
            have := hcw.comp (s := univ) (f := fun q : ℝ × ℝ => (q.1, y))
              (continuous_fst.prodMk continuous_const).continuousAt.continuousWithinAt
              (fun q _ => ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hy⟩)
            rwa [continuousWithinAt_univ] at this
          exact continuousAt_const.add h1
        have hdiff_cont : ContinuousAt (fun q : ℝ × ℝ => y + Z (q.1, y) - q.2) q₀ :=
          hZ_cont.sub continuous_snd.continuousAt
        rcases lt_or_gt_of_ne hne with hlt_g | hgt_g
        · have hev : ∀ᶠ q in 𝓝 q₀, y + Z (q.1, y) - q.2 < 0 :=
            hdiff_cont.eventually (Iio_mem_nhds (by linarith))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hev] with q hq
          have hc1 : y + Z (q₀.1, y) ≤ q₀.2 := hlt_g.le
          have hc2 : y + Z (q.1, y) ≤ q.2 := by linarith
          simp [hc1, hc2]
        · have hev : ∀ᶠ q in 𝓝 q₀, 0 < y + Z (q.1, y) - q.2 :=
            hdiff_cont.eventually (Ioi_mem_nhds (by linarith))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hev] with q hq
          have hc1 : ¬ (y + Z (q₀.1, y) ≤ q₀.2) := not_le.mpr hgt_g
          have hc2 : ¬ (y + Z (q.1, y) ≤ q.2) := not_le.mpr (by linarith)
          simp [hc1, hc2]
    rw [ContinuousWithinAt, graphScalar_eq_indicator_neg hP hZ q₀.1 hq₀]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (graphScalar_eq_indicator_neg hP hZ q.1 hq).symm
  -- Glue the two closed half-planes `{q.2 ≤ 0}` and `{0 ≤ q.2}`
  rw [← continuousOn_univ]
  have hunion : (univ : Set (ℝ × ℝ)) = {q : ℝ × ℝ | q.2 ≤ 0} ∪ {q : ℝ × ℝ | 0 ≤ q.2} := by
    ext q; simp [le_total]
  rw [hunion]
  exact hcont_neg.union_of_isClosed hcont_pos
    (isClosed_le continuous_snd continuous_const)
    (isClosed_le continuous_const continuous_snd)

/-- Exact Fubini–FTC formula for integrating `F(Y) * (graphScalar P Z (x, Y) - P.b Y)` over `[-M, M]`. -/
lemma integral_mul_graphScalar_sub_b {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : TightGraph P Z) (x : ℝ) {M : ℝ} (hM : P.hi + P.lo ≤ M)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-M) M)) :
    ∫ Y in (-M)..M, F Y * (graphScalar P Z (x, Y) - P.b Y) =
      ∫ y in P.E, P.p y * ∫ s in y..(y + Z (x, y)), F s := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hM0 : 0 < M := by linarith
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hlo
  have hp_cont : Continuous P.p := strip_p_continuous hP
  have hZ0 : TightGraph P (fun _ => 0) :=
    ⟨fun _ _ _ => by simp; positivity, fun _ _ _ _ _ _ => by simp; positivity, continuousOn_const⟩
  have hflat : ∀ Y : ℝ, graphScalar P (fun _ => 0) (x, Y) = P.b Y :=
    fun Y => graphScalar_flat P hP (x, Y)
  -- Split `∫_{-M}^M = ∫_{-M}^0 + ∫_0^M`
  have hcont_gs : Continuous (fun Y => graphScalar P Z (x, Y)) :=
    (graphScalar_continuous hP hZ).comp (continuous_const.prodMk continuous_id)
  have hcont_diff : ContinuousOn (fun Y => F Y * (graphScalar P Z (x, Y) - P.b Y)) (Icc (-M) M) :=
    hF.mul (hcont_gs.sub hP.b_smooth.continuous).continuousOn
  have hi_neg : IntervalIntegrable (fun Y => F Y * (graphScalar P Z (x, Y) - P.b Y)) volume (-M) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      ((hcont_diff.mono (Icc_subset_Icc le_rfl hM0.le)).integrableOn_Icc)
  have hi_pos : IntervalIntegrable (fun Y => F Y * (graphScalar P Z (x, Y) - P.b Y)) volume 0 M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hM0.le).mpr
      ((hcont_diff.mono (Icc_subset_Icc (by linarith) le_rfl)).integrableOn_Icc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
  -- Positive half: `∫_0^M F Y * (graphScalar P Z (x, Y) - P.b Y) = ∫_{y ∈ [lo, hi]} P.p y * ∫_y^{y+Z} F`
  have hpos_half : ∫ Y in (0 : ℝ)..M, F Y * (graphScalar P Z (x, Y) - P.b Y) =
      ∫ y in Icc P.lo P.hi, P.p y * ∫ s in y..(y + Z (x, y)), F s := by
    rw [intervalIntegral.integral_of_le hM0.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    -- Represent integrand as `∫ y in [lo, hi], F Y * P.p y * (1_{Y ≤ y+Z} - 1_{Y ≤ y})`
    let K : ℝ × ℝ → ℝ := fun q =>
      F q.1 * ((if q.1 ≤ q.2 + Z (x, q.2) then P.p q.2 else 0) - (if q.1 ≤ q.2 then P.p q.2 else 0))
    have hK_eq : ∀ Y ∈ Icc (0 : ℝ) M,
        F Y * (graphScalar P Z (x, Y) - P.b Y) = ∫ y in Icc P.lo P.hi, K (Y, y) := by
      intro Y hY
      rw [graphScalar_eq_indicator_pos hP hZ x hY.1, ← hflat Y,
        graphScalar_eq_indicator_pos hP hZ0 x hY.1]
      simp only [add_zero]
      have hint1 : IntegrableOn (fun y => if Y ≤ y + Z (x, y) then P.p y else 0) (Icc P.lo P.hi) := by
        have hmeas_g : ContinuousOn (fun y => y + Z (x, y)) (Icc P.lo P.hi) :=
          continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩)
        have hset_m : MeasurableSet {y ∈ Icc P.lo P.hi | Y ≤ y + Z (x, y)} :=
          (hmeas_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).measurableSet
        refine (hp_cont.integrableOn_Icc.indicator hset_m).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hc : Y ≤ y + Z (x, y)
        · have hm : y ∈ {y ∈ Icc P.lo P.hi | Y ≤ y + Z (x, y)} := ⟨hy, hc⟩
          simp only [Set.indicator_of_mem hm, hc, ↓reduceIte]
        · have hm : y ∉ {y ∈ Icc P.lo P.hi | Y ≤ y + Z (x, y)} := fun h => hc h.2
          simp only [Set.indicator_of_notMem hm, hc, ↓reduceIte]
      have hint2 : IntegrableOn (fun y => if Y ≤ y then P.p y else 0) (Icc P.lo P.hi) := by
        have hset_m : MeasurableSet (Ici Y) := measurableSet_Ici
        refine (hp_cont.integrableOn_Icc.indicator hset_m).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
        by_cases hc : Y ≤ y
        · simp only [Set.indicator_of_mem (show y ∈ Ici Y from hc), hc, ↓reduceIte]
        · simp only [Set.indicator_of_notMem (show y ∉ Ici Y from hc), hc, ↓reduceIte]
      rw [← integral_sub hint1 hint2, ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Icc hK_eq]
    -- Apply Fubini (`integral_integral_swap`) on `Icc 0 M ×ˢ Icc P.lo P.hi`
    have hK_int : Integrable K ((volume.restrict (Icc 0 M)).prod (volume.restrict (Icc P.lo P.hi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hp_cont.continuousOn (s := Icc P.lo P.hi))
      have hdom : IntegrableOn (fun _ : ℝ × ℝ => 2 * max MF 0 * max Mp 0)
          (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi) :=
        integrableOn_const (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
      -- Measurability of `K` on the product rectangle
      have hF_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => F q.1)
          (volume.restrict (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi)) := by
        have hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1) (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi) :=
          (hF.mono (Icc_subset_Icc (by linarith) le_rfl)).comp continuousOn_fst (fun q hq => hq.1)
        exact hFc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      have hp_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => P.p q.2)
          (volume.restrict (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi)) :=
        (hp_cont.comp continuous_snd).aestronglyMeasurable
      have hS1_meas : MeasurableSet {q ∈ Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi | q.1 ≤ q.2 + Z (x, q.2)} := by
        have hc : ContinuousOn (fun q : ℝ × ℝ => q.2 + Z (x, q.2) - q.1) (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi) :=
          (continuousOn_snd.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_snd)
            fun q hq => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hq.2⟩)).sub continuousOn_fst
        have hcl : IsClosed {q ∈ Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi | 0 ≤ q.2 + Z (x, q.2) - q.1} :=
          hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici
        convert hcl.measurableSet using 1
        ext q; simp only [Set.mem_ofPred_eq, sub_nonneg]
      have hS2_meas : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
        (isClosed_le continuous_fst continuous_snd).measurableSet
      have hK_meas : AEStronglyMeasurable K (volume.restrict (Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi)) := by
        refine (hF_meas.mul ((hp_meas.indicator hS1_meas).sub (hp_meas.indicator hS2_meas))).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
        dsimp only [K, Pi.mul_apply, Pi.sub_apply]
        apply congrArg (F q.1 * ·); apply congrArg₂ (· - ·)
        · by_cases h1 : q.1 ≤ q.2 + Z (x, q.2)
          · have hm : q ∈ {q ∈ Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi | q.1 ≤ q.2 + Z (x, q.2)} := ⟨hq, h1⟩
            simp only [Set.indicator_of_mem hm, h1, ↓reduceIte]
          · have hm : q ∉ {q ∈ Icc (0 : ℝ) M ×ˢ Icc P.lo P.hi | q.1 ≤ q.2 + Z (x, q.2)} := fun h => h1 h.2
            simp only [Set.indicator_of_notMem hm, h1, ↓reduceIte]
        · by_cases h2 : q.1 ≤ q.2
          · simp only [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.1 ≤ q.2} from h2), h2, ↓reduceIte]
          · simp only [Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from h2), h2, ↓reduceIte]
      refine hdom.mono' hK_meas ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
      dsimp only [K]
      rw [Real.norm_eq_abs, abs_mul]
      have hF_le : |F q.1| ≤ max MF 0 :=
        ((Real.norm_eq_abs (F q.1)) ▸ hMF q.1 ⟨by linarith [hq.1.1], hq.1.2⟩).trans (le_max_left _ _)
      have hp_le : |P.p q.2| ≤ max Mp 0 :=
        ((Real.norm_eq_abs (P.p q.2)) ▸ hMp q.2 hq.2).trans (le_max_left _ _)
      have hdiff_le : |(if q.1 ≤ q.2 + Z (x, q.2) then P.p q.2 else 0) -
          (if q.1 ≤ q.2 then P.p q.2 else 0)| ≤ 2 * max Mp 0 := by
        split_ifs
        · rw [sub_self, abs_zero]; positivity
        · rw [sub_zero]; linarith [le_max_right Mp 0]
        · rw [zero_sub, abs_neg]; linarith [le_max_right Mp 0]
        · rw [sub_self, abs_zero]; positivity
      calc |F q.1| * |(if q.1 ≤ q.2 + Z (x, q.2) then P.p q.2 else 0) -
              (if q.1 ≤ q.2 then P.p q.2 else 0)|
          ≤ max MF 0 * (2 * max Mp 0) :=
            mul_le_mul hF_le hdiff_le (abs_nonneg _) (le_max_right _ _)
        _ = 2 * max MF 0 * max Mp 0 := by ring
    rw [MeasureTheory.integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inr hy
    have hsm := abs_le.mp (hZ.small x y hyE)
    have hg_pos : 0 ≤ y + Z (x, y) := by linarith [hy.1]
    have hg_le : y + Z (x, y) ≤ M := by linarith [hy.2]
    have hy_pos : 0 ≤ y := hlo.le.trans hy.1
    have hy_le : y ≤ M := by linarith [hy.2]
    -- Compute inner integral over `Y ∈ [0, M]`
    have hinner1 : ∫ Y in Icc (0 : ℝ) M, (if Y ≤ y + Z (x, y) then F Y else 0) =
        ∫ s in (0 : ℝ)..(y + Z (x, y)), F s := by
      rw [intervalIntegral.integral_of_le hg_pos, setIntegral_congr_set Ioc_ae_eq_Icc]
      have : ∫ Y in Icc (0 : ℝ) M, (if Y ≤ y + Z (x, y) then F Y else 0) =
          ∫ Y in Icc (0 : ℝ) M, Set.indicator (Iic (y + Z (x, y))) F Y :=
        setIntegral_congr_fun measurableSet_Icc fun Y _ => by
          by_cases h : Y ≤ y + Z (x, y)
          · simp only [h, ↓reduceIte, Set.indicator_of_mem (show Y ∈ Iic _ from h)]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show Y ∉ Iic _ from h)]
      rw [this, setIntegral_indicator measurableSet_Iic]
      congr 1; congr 1; ext Y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hg_le⟩, h2⟩⟩
    have hinner2 : ∫ Y in Icc (0 : ℝ) M, (if Y ≤ y then F Y else 0) =
        ∫ s in (0 : ℝ)..y, F s := by
      rw [intervalIntegral.integral_of_le hy_pos, setIntegral_congr_set Ioc_ae_eq_Icc]
      have : ∫ Y in Icc (0 : ℝ) M, (if Y ≤ y then F Y else 0) =
          ∫ Y in Icc (0 : ℝ) M, Set.indicator (Iic y) F Y :=
        setIntegral_congr_fun measurableSet_Icc fun Y _ => by
          by_cases h : Y ≤ y
          · simp only [h, ↓reduceIte, Set.indicator_of_mem (show Y ∈ Iic _ from h)]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show Y ∉ Iic _ from h)]
      rw [this, setIntegral_indicator measurableSet_Iic]
      congr 1; congr 1; ext Y; simp only [mem_inter_iff, mem_Icc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hy_le⟩, h2⟩⟩
    have hK_simp : ∀ Y : ℝ, K (Y, y) =
        P.p y * ((if Y ≤ y + Z (x, y) then F Y else 0) - (if Y ≤ y then F Y else 0)) := fun Y => by
      dsimp only [K]; split_ifs <;> ring
    simp_rw [hK_simp, integral_const_mul]
    have hiF1 : IntegrableOn (fun Y => if Y ≤ y + Z (x, y) then F Y else 0) (Icc (0 : ℝ) M) := by
      have : (fun Y => if Y ≤ y + Z (x, y) then F Y else 0) = Set.indicator (Iic (y + Z (x, y))) F :=
        funext fun Y => by
          by_cases h : Y ≤ y + Z (x, y)
          · rw [Set.indicator_of_mem (show Y ∈ Iic _ from h)]; simp only [h, ↓reduceIte]
          · rw [Set.indicator_of_notMem (show Y ∉ Iic _ from h)]; simp only [h, ↓reduceIte]
      rw [this]
      exact ((hF.mono (Icc_subset_Icc (by linarith) le_rfl)).integrableOn_Icc).indicator measurableSet_Iic
    have hiF2 : IntegrableOn (fun Y => if Y ≤ y then F Y else 0) (Icc (0 : ℝ) M) := by
      have : (fun Y => if Y ≤ y then F Y else 0) = Set.indicator (Iic y) F :=
        funext fun Y => by
          by_cases h : Y ≤ y
          · rw [Set.indicator_of_mem (show Y ∈ Iic _ from h)]; simp only [h, ↓reduceIte]
          · rw [Set.indicator_of_notMem (show Y ∉ Iic _ from h)]; simp only [h, ↓reduceIte]
      rw [this]
      exact ((hF.mono (Icc_subset_Icc (by linarith) le_rfl)).integrableOn_Icc).indicator measurableSet_Iic
    rw [integral_sub hiF1 hiF2, hinner1, hinner2]
    have hF_int_0y : IntervalIntegrable F volume 0 y :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hy_pos).mpr
        ((hF.mono (Icc_subset_Icc (by linarith) hy_le)).integrableOn_Icc)
    have hF_int_yg : IntervalIntegrable F volume y (y + Z (x, y)) :=
      (hF.mono (uIcc_subset_Icc ⟨by linarith, hy_le⟩ ⟨by linarith, hg_le⟩)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hF_int_0y hF_int_yg
    congr 1; linarith
  -- Negative half: `∫_{-M}^0 F Y * (graphScalar P Z (x, Y) - P.b Y) = ∫_{y ∈ [-hi, -lo]} P.p y * ∫_y^{y+Z} F`
  have hneg_half : ∫ Y in (-M)..0, F Y * (graphScalar P Z (x, Y) - P.b Y) =
      ∫ y in Icc (-P.hi) (-P.lo), P.p y * ∫ s in y..(y + Z (x, y)), F s := by
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
    let K : ℝ × ℝ → ℝ := fun q =>
      F q.1 * ((if q.2 + Z (x, q.2) ≤ q.1 then -P.p q.2 else 0) - (if q.2 ≤ q.1 then -P.p q.2 else 0))
    have hK_eq : ∀ Y ∈ Icc (-M) 0,
        F Y * (graphScalar P Z (x, Y) - P.b Y) = ∫ y in Icc (-P.hi) (-P.lo), K (Y, y) := by
      intro Y hY
      rw [graphScalar_eq_indicator_neg hP hZ x hY.2, ← hflat Y,
        graphScalar_eq_indicator_neg hP hZ0 x hY.2]
      simp only [add_zero]
      have hint1 : IntegrableOn (fun y => if y + Z (x, y) ≤ Y then -P.p y else 0) (Icc (-P.hi) (-P.lo)) := by
        have hmeas_g : ContinuousOn (fun y => y + Z (x, y)) (Icc (-P.hi) (-P.lo)) :=
          continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hy⟩)
        have hset_m : MeasurableSet {y ∈ Icc (-P.hi) (-P.lo) | y + Z (x, y) ≤ Y} :=
          (hmeas_g.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).measurableSet
        refine (hp_cont.neg.integrableOn_Icc.indicator hset_m).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        by_cases hc : y + Z (x, y) ≤ Y
        · have hm : y ∈ {y ∈ Icc (-P.hi) (-P.lo) | y + Z (x, y) ≤ Y} := ⟨hy, hc⟩
          simp only [Set.indicator_of_mem hm, hc, ↓reduceIte]; rfl
        · have hm : y ∉ {y ∈ Icc (-P.hi) (-P.lo) | y + Z (x, y) ≤ Y} := fun h => hc h.2
          simp only [Set.indicator_of_notMem hm, hc, ↓reduceIte]
      have hint2 : IntegrableOn (fun y => if y ≤ Y then -P.p y else 0) (Icc (-P.hi) (-P.lo)) := by
        refine (hp_cont.neg.integrableOn_Icc.indicator (measurableSet_Iic (a := Y))).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
        by_cases hc : y ≤ Y
        · simp only [Set.indicator_of_mem (show y ∈ Iic Y from hc), hc, ↓reduceIte]; rfl
        · simp only [Set.indicator_of_notMem (show y ∉ Iic Y from hc), hc, ↓reduceIte]
      rw [← integral_sub hint1 hint2, ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Icc hK_eq]
    have hK_int : Integrable K ((volume.restrict (Icc (-M) 0)).prod (volume.restrict (Icc (-P.hi) (-P.lo)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
      obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hp_cont.continuousOn (s := Icc (-P.hi) (-P.lo)))
      have hdom : IntegrableOn (fun _ : ℝ × ℝ => 2 * max MF 0 * max Mp 0)
          (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo)) :=
        integrableOn_const (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)
      have hF_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => F q.1)
          (volume.restrict (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo))) := by
        have hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1) (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo)) :=
          (hF.mono (Icc_subset_Icc le_rfl hM0.le)).comp continuousOn_fst (fun q hq => hq.1)
        exact hFc.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
      have hp_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => -P.p q.2)
          (volume.restrict (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo))) :=
        (hp_cont.neg.comp continuous_snd).aestronglyMeasurable
      have hS1_meas : MeasurableSet {q ∈ Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo) | q.2 + Z (x, q.2) ≤ q.1} := by
        have hc : ContinuousOn (fun q : ℝ × ℝ => q.1 - (q.2 + Z (x, q.2))) (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo)) :=
          continuousOn_fst.sub (continuousOn_snd.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_snd)
            fun q hq => ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hq.2⟩))
        have hcl : IsClosed {q ∈ Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo) | 0 ≤ q.1 - (q.2 + Z (x, q.2))} :=
          hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_Ici
        convert hcl.measurableSet using 1
        ext q; simp only [Set.mem_ofPred_eq, sub_nonneg]
      have hS2_meas : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
        (isClosed_le continuous_snd continuous_fst).measurableSet
      have hK_meas : AEStronglyMeasurable K (volume.restrict (Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo))) := by
        refine (hF_meas.mul ((hp_meas.indicator hS1_meas).sub (hp_meas.indicator hS2_meas))).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
        dsimp only [K, Pi.mul_apply, Pi.sub_apply]
        apply congrArg (F q.1 * ·); apply congrArg₂ (· - ·)
        · by_cases h1 : q.2 + Z (x, q.2) ≤ q.1
          · have hm : q ∈ {q ∈ Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo) | q.2 + Z (x, q.2) ≤ q.1} := ⟨hq, h1⟩
            simp only [Set.indicator_of_mem hm, h1, ↓reduceIte]
          · have hm : q ∉ {q ∈ Icc (-M) 0 ×ˢ Icc (-P.hi) (-P.lo) | q.2 + Z (x, q.2) ≤ q.1} := fun h => h1 h.2
            simp only [Set.indicator_of_notMem hm, h1, ↓reduceIte]
        · by_cases h2 : q.2 ≤ q.1
          · simp only [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ≤ q.1} from h2), h2, ↓reduceIte]
          · simp only [Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 ≤ q.1} from h2), h2, ↓reduceIte]
      refine hdom.mono' hK_meas ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
      dsimp only [K]
      rw [Real.norm_eq_abs, abs_mul]
      have hF_le : |F q.1| ≤ max MF 0 :=
        ((Real.norm_eq_abs (F q.1)) ▸ hMF q.1 ⟨hq.1.1, by linarith [hq.1.2]⟩).trans (le_max_left _ _)
      have hp_le : |P.p q.2| ≤ max Mp 0 :=
        ((Real.norm_eq_abs (P.p q.2)) ▸ hMp q.2 hq.2).trans (le_max_left _ _)
      have hdiff_le : |(if q.2 + Z (x, q.2) ≤ q.1 then -P.p q.2 else 0) -
          (if q.2 ≤ q.1 then -P.p q.2 else 0)| ≤ 2 * max Mp 0 := by
        split_ifs
        · rw [sub_self, abs_zero]; positivity
        · rw [sub_zero, abs_neg]; linarith [le_max_right Mp 0]
        · rw [zero_sub, neg_neg]; linarith [le_max_right Mp 0]
        · rw [sub_self, abs_zero]; positivity
      calc |F q.1| * |(if q.2 + Z (x, q.2) ≤ q.1 then -P.p q.2 else 0) -
              (if q.2 ≤ q.1 then -P.p q.2 else 0)|
          ≤ max MF 0 * (2 * max Mp 0) :=
            mul_le_mul hF_le hdiff_le (abs_nonneg _) (le_max_right _ _)
        _ = 2 * max MF 0 * max Mp 0 := by ring
    rw [MeasureTheory.integral_integral_swap hK_int]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hyE : y ∈ P.E := by rw [hE_eq]; exact Or.inl hy
    have hsm := abs_le.mp (hZ.small x y hyE)
    have hg_ge : -M ≤ y + Z (x, y) := by linarith [hy.1]
    have hg_neg : y + Z (x, y) ≤ 0 := by linarith [hy.2]
    have hy_ge : -M ≤ y := by linarith [hy.1]
    have hy_neg : y ≤ 0 := by linarith [hy.2]
    have hinner1 : ∫ Y in Icc (-M) 0, (if y + Z (x, y) ≤ Y then F Y else 0) =
        ∫ s in (y + Z (x, y))..0, F s := by
      rw [intervalIntegral.integral_of_le hg_neg, setIntegral_congr_set Ioc_ae_eq_Icc]
      have : ∫ Y in Icc (-M) 0, (if y + Z (x, y) ≤ Y then F Y else 0) =
          ∫ Y in Icc (-M) 0, Set.indicator (Ici (y + Z (x, y))) F Y :=
        setIntegral_congr_fun measurableSet_Icc fun Y _ => by
          by_cases h : y + Z (x, y) ≤ Y
          · simp only [h, ↓reduceIte, Set.indicator_of_mem (show Y ∈ Ici _ from h)]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show Y ∉ Ici _ from h)]
      rw [this, setIntegral_indicator measurableSet_Ici]
      congr 1; congr 1; ext Y; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hg_ge.trans h1, h2⟩, h1⟩⟩
    have hinner2 : ∫ Y in Icc (-M) 0, (if y ≤ Y then F Y else 0) =
        ∫ s in y..0, F s := by
      rw [intervalIntegral.integral_of_le hy_neg, setIntegral_congr_set Ioc_ae_eq_Icc]
      have : ∫ Y in Icc (-M) 0, (if y ≤ Y then F Y else 0) =
          ∫ Y in Icc (-M) 0, Set.indicator (Ici y) F Y :=
        setIntegral_congr_fun measurableSet_Icc fun Y _ => by
          by_cases h : y ≤ Y
          · simp only [h, ↓reduceIte, Set.indicator_of_mem (show Y ∈ Ici _ from h)]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem (show Y ∉ Ici _ from h)]
      rw [this, setIntegral_indicator measurableSet_Ici]
      congr 1; congr 1; ext Y; simp only [mem_inter_iff, mem_Icc, mem_Ici]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hy_ge.trans h1, h2⟩, h1⟩⟩
    have hK_simp : ∀ Y : ℝ, K (Y, y) =
        (-P.p y) * ((if y + Z (x, y) ≤ Y then F Y else 0) - (if y ≤ Y then F Y else 0)) := fun Y => by
      dsimp only [K]; split_ifs <;> ring
    simp_rw [hK_simp, integral_const_mul]
    have hiF1 : IntegrableOn (fun Y => if y + Z (x, y) ≤ Y then F Y else 0) (Icc (-M) 0) := by
      have : (fun Y => if y + Z (x, y) ≤ Y then F Y else 0) = Set.indicator (Ici (y + Z (x, y))) F :=
        funext fun Y => by
          by_cases h : y + Z (x, y) ≤ Y
          · rw [Set.indicator_of_mem (show Y ∈ Ici _ from h)]; simp only [h, ↓reduceIte]
          · rw [Set.indicator_of_notMem (show Y ∉ Ici _ from h)]; simp only [h, ↓reduceIte]
      rw [this]
      exact ((hF.mono (Icc_subset_Icc le_rfl hM0.le)).integrableOn_Icc).indicator measurableSet_Ici
    have hiF2 : IntegrableOn (fun Y => if y ≤ Y then F Y else 0) (Icc (-M) 0) := by
      have : (fun Y => if y ≤ Y then F Y else 0) = Set.indicator (Ici y) F :=
        funext fun Y => by
          by_cases h : y ≤ Y
          · rw [Set.indicator_of_mem (show Y ∈ Ici _ from h)]; simp only [h, ↓reduceIte]
          · rw [Set.indicator_of_notMem (show Y ∉ Ici _ from h)]; simp only [h, ↓reduceIte]
      rw [this]
      exact ((hF.mono (Icc_subset_Icc le_rfl hM0.le)).integrableOn_Icc).indicator measurableSet_Ici
    rw [integral_sub hiF1 hiF2, hinner1, hinner2]
    have hF_int_yg : IntervalIntegrable F volume y (y + Z (x, y)) :=
      (hF.mono (uIcc_subset_Icc ⟨hy_ge, by linarith⟩ ⟨hg_ge, by linarith⟩)).intervalIntegrable
    have hF_int_g0 : IntervalIntegrable F volume (y + Z (x, y)) 0 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hg_neg).mpr
        ((hF.mono (Icc_subset_Icc hg_ge hM0.le)).integrableOn_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hF_int_yg hF_int_g0
    have hsub : (∫ s in (y + Z (x, y))..0, F s) - (∫ s in y..0, F s) =
        -(∫ s in y..(y + Z (x, y)), F s) := by linarith
    rw [hsub]; ring
  -- Combine the two halves over `P.E = [-hi, -lo] ∪ [lo, hi]`
  rw [hneg_half, hpos_half, hE_eq]
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) :=
    Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
  have hint_neg : IntegrableOn (fun y => P.p y * ∫ s in y..(y + Z (x, y)), F s) (Icc (-P.hi) (-P.lo)) := by
    have hcont_g : ContinuousOn (fun y => y + Z (x, y)) (Icc (-P.hi) (-P.lo)) :=
      continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inl hy⟩)
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    have hcont_int : ContinuousOn (fun y => ∫ s in y..(y + Z (x, y)), F s) (Icc (-P.hi) (-P.lo)) := by
      -- `∫_y^{g(y)} F = Φ(g(y)) - Φ(y)` where `Φ(t) = ∫_0^t F` is continuous on `[-M, M]`
      let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, F s
      have hΦ_cont : ContinuousOn Φ (Icc (-M) M) := by
        intro t ht
        refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
        refine ⟨ε / (max MF 0 + 1), by positivity, fun t' ht' hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have h1 : IntervalIntegrable F volume 0 t :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith, hM0.le⟩ ht)).intervalIntegrable
        have h2 : IntervalIntegrable F volume t t' :=
          (hF.mono (uIcc_subset_Icc ht ht')).intervalIntegrable
        have hsub : Φ t' - Φ t = ∫ s in t..t', F s := by
          dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        rw [hsub]
        have hle : |∫ s in t..t', F s| ≤ max MF 0 * |t' - t| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (C := max MF 0) fun s hs => (hMF s (uIcc_subset_Icc ht ht' (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
        calc |∫ s in t..t', F s| ≤ max MF 0 * |t' - t| := hle
          _ < (max MF 0 + 1) * (ε / (max MF 0 + 1)) := by
            have h1' : max MF 0 * |t' - t| ≤ (max MF 0 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
            have h2' : (max MF 0 + 1) * |t' - t| < (max MF 0 + 1) * (ε / (max MF 0 + 1)) :=
              mul_lt_mul_of_pos_left hdist (by linarith [le_max_right MF 0])
            linarith
          _ = ε := mul_div_cancel₀ ε (by linarith [le_max_right MF 0])
      have heq_Φ : EqOn (fun y => ∫ s in y..(y + Z (x, y)), F s) (fun y => Φ (y + Z (x, y)) - Φ y)
          (Icc (-P.hi) (-P.lo)) := fun y hy => by
        have hsm := abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inl hy))
        have h1 : IntervalIntegrable F volume 0 y :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith, hM0.le⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
        have h2 : IntervalIntegrable F volume y (y + Z (x, y)) :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
            ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
        dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      refine ((hΦ_cont.comp hcont_g fun y hy => ?_).sub (hΦ_cont.mono fun y hy => ?_)).congr heq_Φ
      · have hsm := abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inl hy))
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hp_cont.continuousOn.mul hcont_int).integrableOn_Icc
  have hint_pos : IntegrableOn (fun y => P.p y * ∫ s in y..(y + Z (x, y)), F s) (Icc P.lo P.hi) := by
    have hcont_g : ContinuousOn (fun y => y + Z (x, y)) (Icc P.lo P.hi) :=
      continuousOn_id.add (hZ.cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => ⟨mem_univ _, by rw [hE_eq]; exact Or.inr hy⟩)
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
    have hcont_int : ContinuousOn (fun y => ∫ s in y..(y + Z (x, y)), F s) (Icc P.lo P.hi) := by
      let Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, F s
      have hΦ_cont : ContinuousOn Φ (Icc (-M) M) := by
        intro t ht
        refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
        refine ⟨ε / (max MF 0 + 1), by positivity, fun t' ht' hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have h1 : IntervalIntegrable F volume 0 t :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith, hM0.le⟩ ht)).intervalIntegrable
        have h2 : IntervalIntegrable F volume t t' :=
          (hF.mono (uIcc_subset_Icc ht ht')).intervalIntegrable
        have hsub : Φ t' - Φ t = ∫ s in t..t', F s := by
          dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        rw [hsub]
        have hle : |∫ s in t..t', F s| ≤ max MF 0 * |t' - t| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
            (C := max MF 0) fun s hs => (hMF s (uIcc_subset_Icc ht ht' (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
        calc |∫ s in t..t', F s| ≤ max MF 0 * |t' - t| := hle
          _ < (max MF 0 + 1) * (ε / (max MF 0 + 1)) := by
            have h1' : max MF 0 * |t' - t| ≤ (max MF 0 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
            have h2' : (max MF 0 + 1) * |t' - t| < (max MF 0 + 1) * (ε / (max MF 0 + 1)) :=
              mul_lt_mul_of_pos_left hdist (by linarith [le_max_right MF 0])
            linarith
          _ = ε := mul_div_cancel₀ ε (by linarith [le_max_right MF 0])
      have heq_Φ : EqOn (fun y => ∫ s in y..(y + Z (x, y)), F s) (fun y => Φ (y + Z (x, y)) - Φ y)
          (Icc P.lo P.hi) := fun y hy => by
        have hsm := abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inr hy))
        have h1 : IntervalIntegrable F volume 0 y :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith, hM0.le⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
        have h2 : IntervalIntegrable F volume y (y + Z (x, y)) :=
          (hF.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
            ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
        dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      refine ((hΦ_cont.comp hcont_g fun y hy => ?_).sub (hΦ_cont.mono fun y hy => ?_)).congr heq_Φ
      · have hsm := abs_le.mp (hZ.small x y (by rw [hE_eq]; exact Or.inr hy))
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hp_cont.continuousOn.mul hcont_int).integrableOn_Icc
  exact (setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos).symm

/-! ### Part 2: Biot–Savart kernel away from `0`, `fullVel`, and `jac` at `0` -/

def bsK1 (u : ℝ × ℝ) : ℝ := u.2 / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ))
def bsK2 (u : ℝ × ℝ) : ℝ := -(u.1 / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ)))
def bsK (u : ℝ × ℝ) : ℝ × ℝ := (bsK1 u, bsK2 u)

def d1K1 (u : ℝ × ℝ) : ℝ := -(3 * u.1 * u.2 / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ)))
def d2K1 (u : ℝ × ℝ) : ℝ := (u.1 ^ 2 - 2 * u.2 ^ 2) / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))
def d1K2 (u : ℝ × ℝ) : ℝ := (2 * u.1 ^ 2 - u.2 ^ 2) / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))
def d2K2 (u : ℝ × ℝ) : ℝ := 3 * u.1 * u.2 / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))

def Vψ (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ := ∫ w : ℝ × ℝ, ψ w • bsK (z - w)

private lemma integrable_inv_rpow_three_halves {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ => (x ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) := by
  have h1 : Integrable (fun x : ℝ => (x ^ 2 + δ ^ 2)⁻¹) := by
    have hcomp := (integrable_inv_one_add_sq.comp_div hδ.ne').const_mul (δ ^ 2)⁻¹
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    have hne : x ^ 2 + δ ^ 2 ≠ 0 := by positivity
    field_simp; ring
  refine (h1.const_mul δ⁻¹).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (((continuous_pow 2).add continuous_const).rpow_const
      fun x => Or.inl (show x ^ 2 + δ ^ 2 ≠ 0 by positivity)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
    have hpos : 0 < x ^ 2 + δ ^ 2 := by positivity
    have hsq : δ ≤ (x ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
        _ ≤ √(x ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
    have hsplit : (x ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) =
        ((x ^ 2 + δ ^ 2) ^ (1 / 2 : ℝ))⁻¹ * (x ^ 2 + δ ^ 2)⁻¹ := by
      rw [← rpow_neg hpos.le, ← rpow_neg_one, ← rpow_add hpos]
      norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hsq) (by positivity)

private lemma integrable_abs_div_rpow_three_halves {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ => |x| / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ => x / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) (Ioi 0) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(√(t ^ 2 + δ ^ 2))⁻¹)
        (x / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) x := fun x => by
      have hp : 0 < x ^ 2 + δ ^ 2 := by positivity
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + δ ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (δ ^ 2)
      have hrt : HasDerivAt (fun t : ℝ => (t ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)))
          (-(1 / 2 : ℝ) * (x ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ) - 1) * (2 * x)) x := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using hsq.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hp.ne')
      have heq_f : (fun t : ℝ => -(√(t ^ 2 + δ ^ 2))⁻¹) =
          fun t => -((t ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ))) := funext fun t => by
        rw [Real.sqrt_eq_rpow, ← rpow_neg (by positivity)]
      rw [heq_f]
      convert hrt.neg using 1
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, rpow_neg hp.le]
      ring
    have hlim : Tendsto (fun t : ℝ => -(√(t ^ 2 + δ ^ 2))⁻¹) atTop (𝓝 0) := by
      rw [← neg_zero]
      refine Tendsto.neg (tendsto_inv_atTop_zero.comp ?_)
      exact tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_right _ _
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    exact integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun x _ => hderiv x) (fun x hx => div_nonneg (le_of_lt hx) (rpow_nonneg (by positivity) _)) hlim
  have hpos : IntegrableOn (fun x : ℝ => |x| / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) (Ioi 0) :=
    h1.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => |x| / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) (Iic 0) := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      refine ⟨measurable_neg, ?_⟩
      have h := (Measure.measurePreserving_neg volume).restrict_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at h; exact h.map_eq
    have hIio : IntegrableOn (fun x : ℝ => |x| / (x ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) (Iio 0) := by
      have hc := (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
      exact hc.congr (Eventually.of_forall fun x => by simp [abs_neg])
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  rw [← integrableOn_univ, hunion]
  exact hneg.union hpos

private lemma hasFDerivAt_inv_rpow {p : ℝ} {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    HasFDerivAt (fun v : ℝ × ℝ => (v.1 ^ 2 + v.2 ^ 2) ^ p)
      ((2 * p * u.1 * (u.1 ^ 2 + u.2 ^ 2) ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (2 * p * u.2 * (u.1 ^ 2 + u.2 ^ 2) ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => v.1 ^ 2)
      ((2 * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
    have h := (hasDerivAt_pow 2 u.1).comp_hasFDerivAt u (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp)
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => v.2 ^ 2)
      ((2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have h := (hasDerivAt_pow 2 u.2).comp_hasFDerivAt u (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp)
  have hsum := h1.add h2
  have hrpow := (hasDerivAt_rpow_const (p := p) (Or.inl hu)).comp_hasFDerivAt u hsum
  refine hrpow.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp; ring)

private lemma hasFDerivAt_Gcut_away (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) (hu2 : |u.2| < d / 2) :
    HasFDerivAt (Gcut ϱ d)
      ((deriv ϱ.toFun (u.1 / d) / (2 * π * d * √(u.1 ^ 2 + u.2 ^ 2)) + ϱ.toFun (u.1 / d) * bsK2 u) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(ϱ.toFun (u.1 / d) * bsK1 u)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have hpos : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_le_of_ne (by positivity) hu.symm
  have hρ1 : HasFDerivAt (fun v : ℝ × ℝ => ϱ.toFun (v.1 / d))
      ((deriv ϱ.toFun (u.1 / d) / d) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
    have h1 := ((ϱ.smooth.differentiable (by simp) (u.1 / d)).hasDerivAt.comp u.1
      ((hasDerivAt_id u.1).div_const d)).comp_hasFDerivAt u (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp [div_eq_mul_inv])
  have hρ2 : HasFDerivAt (fun v : ℝ × ℝ => ϱ.toFun (v.2 / d))
      ((deriv ϱ.toFun (u.2 / d) / d) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have h2 := ((ϱ.smooth.differentiable (by simp) (u.2 / d)).hasDerivAt.comp u.2
      ((hasDerivAt_id u.2).div_const d)).comp_hasFDerivAt u (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp [div_eq_mul_inv])
  have hlt_half : |u.2 / d| < 1 / 2 := by
    rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd]; linarith
  have hρ2_val : ϱ.toFun (u.2 / d) = 1 := ϱ.one _ hlt_half.le
  have hρ2_deriv : deriv ϱ.toFun (u.2 / d) = 0 := by
    have hev : ϱ.toFun =ᶠ[𝓝 (u.2 / d)] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds hlt_half] with t ht
      exact ϱ.one t (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hinv_rt : HasFDerivAt (fun v : ℝ × ℝ => (v.1 ^ 2 + v.2 ^ 2) ^ (-(1 / 2 : ℝ)))
      ((-(u.1 * (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-(u.2 * (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    refine (hasFDerivAt_inv_rpow (p := -(1 / 2 : ℝ)) hu).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
  have hG_eq : Gcut ϱ d = fun v : ℝ × ℝ =>
      (2 * π)⁻¹ * ((ϱ.toFun (v.1 / d) * ϱ.toFun (v.2 / d)) * (v.1 ^ 2 + v.2 ^ 2) ^ (-(1 / 2 : ℝ))) := by
    funext v; unfold Gcut
    rw [Real.sqrt_eq_rpow, rpow_neg (by positivity)]; ring
  rw [hG_eq]
  have hprod := ((hρ1.mul hρ2).mul hinv_rt).const_mul (2 * π)⁻¹
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.mul_apply, smul_eq_mul, hρ2_val, hρ2_deriv, zero_div, zero_mul, mul_one, bsK1, bsK2]
  rw [Real.sqrt_eq_rpow, rpow_neg hpos.le, rpow_neg hpos.le]
  ring

private lemma hasFDerivAt_bsK {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    HasFDerivAt bsK
      (ContinuousLinearMap.prod
        ((d1K1 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((d1K2 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 u) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u := by
  have hpos : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_le_of_ne (by positivity) hu.symm
  have hr := hasFDerivAt_inv_rpow (p := -(3 / 2 : ℝ)) hu
  have hK1 : HasFDerivAt bsK1
      ((d1K1 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 u) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have heq : bsK1 = fun v : ℝ × ℝ => (2 * π)⁻¹ * (v.2 * (v.1 ^ 2 + v.2 ^ 2) ^ (-(3 / 2 : ℝ))) := by
      funext v; unfold bsK1; rw [rpow_neg (by positivity)]; ring
    rw [heq]
    refine (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul hr).const_mul (2 * π)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, d1K1, d2K1]
    have hsplit : (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) =
        (u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num]
      rw [rpow_add hpos, rpow_one]
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hsplit, rpow_neg hpos.le]; ring
  have hK2 : HasFDerivAt bsK2
      ((d1K2 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 u) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have heq : bsK2 = fun v : ℝ × ℝ => -(2 * π)⁻¹ * (v.1 * (v.1 ^ 2 + v.2 ^ 2) ^ (-(3 / 2 : ℝ))) := by
      funext v; unfold bsK2; rw [rpow_neg (by positivity)]; ring
    rw [heq]
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).mul hr).const_mul (-(2 * π)⁻¹)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, d1K2, d2K2]
    have hsplit : (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) =
        (u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num]
      rw [rpow_add hpos, rpow_one]
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hsplit, rpow_neg hpos.le]; ring
  exact hK1.prodMk hK2

private lemma bump_eq_zero_of_one_le (ϱ : GevreyBump) {t : ℝ} (ht : 1 ≤ |t|) :
    ϱ.toFun t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  exact hsupp t (hr.le.trans ht)

private lemma deriv_bump_eq_zero_of_one_le (ϱ : GevreyBump) {t : ℝ} (ht : 1 ≤ |t|) :
    deriv ϱ.toFun t = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_Ioi.preimage continuous_abs).mem_nhds (lt_of_lt_of_le hr ht)] with s hs
    exact hsupp s (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_bump_eq_zero_of_lt_half (ϱ : GevreyBump) {t : ℝ} (ht : |t| < 1 / 2) :
    deriv ϱ.toFun t = 0 := by
  have hev : ϱ.toFun =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_Iio.preimage continuous_abs).mem_nhds ht] with s hs
    exact ϱ.one s (le_of_lt hs)
  rw [hev.deriv_eq, deriv_const]

set_option maxHeartbeats 600000 in
/-- For bounded continuous `ψ` supported in `P.lo / 2 ≤ |w.2| ≤ P.hi + P.lo / 2`,
`fullVel ϱ (fun w => P.b w.2 + ψ w) z = (stripU P z.2, 0) + Vψ ψ z` on `osqr (P.lo / 4)`. -/
lemma fullVel_eq_flat_add_Vψ (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ) {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hψ_bdd : ∀ w, |ψ w| ≤ Mψ)
    (hψ_supp : ∀ w, |w.2| ≤ P.lo / 2 ∨ P.hi + P.lo / 2 ≤ |w.2| → ψ w = 0)
    {z : ℝ × ℝ} (hz : z ∈ osqr (P.lo / 4)) :
    fullVel ϱ (fun w => P.b w.2 + ψ w) z = (stripU P z.2, 0) + Vψ ψ z := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  set δ : ℝ := P.lo / 4
  have hδ : 0 < δ := by positivity
  set Rband : ℝ := P.hi + P.lo / 2
  have hRband : 0 < Rband := by dsimp only [Rband]; linarith
  set Sband : Set (ℝ × ℝ) := {w : ℝ × ℝ | P.lo / 2 ≤ |w.2| ∧ |w.2| ≤ Rband}
  have hψ_zero_off : ∀ w, w ∉ Sband → ψ w = 0 := fun w hw => by
    apply hψ_supp w
    by_contra h; push Not at h
    exact hw ⟨h.1.le, h.2.le⟩
  obtain ⟨Cϱ, hCϱ⟩ := ϱ.gevrey
  set M1 : ℝ := max (Cϱ ^ 2) 1
  have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hϱ'_bdd : ∀ t : ℝ, |deriv ϱ.toFun t| ≤ M1 := fun t => by
    have h1 := hCϱ 1 t
    rw [iteratedDeriv_one] at h1
    simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1
    exact h1.trans (le_max_left _ _)
  have hϱ_bdd : ∀ t : ℝ, |ϱ.toFun t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (ϱ.range t).1]; exact (ϱ.range t).2
  -- Show `Kd ϱ d (fun w => P.b w.2 + ψ w) z → (stripU P z.2, 0) + Vψ ψ z` as `d → ∞`
  have hlim_tot : Tendsto (fun d : ℝ => Kd ϱ d (fun w => P.b w.2 + ψ w) z) atTop
      (𝓝 ((stripU P z.2, 0) + Vψ ψ z)) := by
    have hlim_flat := fullVel_flat ϱ P hP z
    -- For `d ≥ d₀ := 4 * (P.hi + P.lo)`, compute `Kd ϱ d (b + ψ) z = Kd ϱ d b z + Kd ϱ d ψ z`
    -- and show `Kd ϱ d ψ z → Vψ ψ z`.
    set d₀ : ℝ := 8 * (P.hi + P.lo)
    have hd₀ : 0 < d₀ := by dsimp only [d₀]; linarith
    -- First, compute `Kd ϱ d ψ z` explicitly for `d ≥ d₀`
    have hKd_split : ∀ d : ℝ, d₀ ≤ d →
        Kd ϱ d (fun w => P.b w.2 + ψ w) z =
          Kd ϱ d (fun w => P.b w.2) z +
            ∫ w : ℝ × ℝ, ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w) +
              (0, deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) := by
      intro d hd
      have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd
      -- Linearity of `nearPotential ϱ d` on all of `ℝ²`
      have hGint : ∀ z' : ℝ × ℝ, Integrable (fun w => Gcut ϱ d (z' - w)) := fun z' =>
        (NearPot.Gcut_integrable ϱ hd_pos).comp_sub_left z'
      have hb_int : ∀ z' : ℝ × ℝ, Integrable (fun w => Gcut ϱ d (z' - w) * P.b w.2) := fun z' =>
        (hGint z').mono'
          (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            (hP.b_smooth.continuous.comp continuous_snd).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
            have hr := strip_b_range hP w.2
            rw [abs_of_nonneg hr.1]; nlinarith [NearPot.Gcut_nonneg ϱ d (z' - w)])
      have hψ_int : ∀ z' : ℝ × ℝ, Integrable (fun w => Gcut ϱ d (z' - w) * ψ w) := fun z' =>
        ((hGint z').mul_const Mψ).mono'
          (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hψ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
            exact mul_le_mul_of_nonneg_left (hψ_bdd w) (NearPot.Gcut_nonneg ϱ d _))
      have hpot_add : nearPotential ϱ d (fun w => P.b w.2 + ψ w) =
          nearPotential ϱ d (fun w => P.b w.2) + nearPotential ϱ d ψ := by
        funext z'; unfold nearPotential; simp only [Pi.add_apply, mul_add]
        exact integral_add (hb_int z') (hψ_int z')
      -- Differentiability of `nearPotential ϱ d (fun w => P.b w.2)` at `z`
      obtain ⟨Mp, hMp1, hMp⟩ := strip_p_bounded hP
      have hdiff_b : DifferentiableAt ℝ (nearPotential ϱ d (fun w => P.b w.2)) z := by
        have hf_diff : ∀ w : ℝ × ℝ, HasFDerivAt (fun w' : ℝ × ℝ => P.b w'.2)
            ((-P.p w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := fun w => by
          have hbd : HasDerivAt P.b (-P.p w.2) w.2 := by
            rw [← hP.b_deriv]; exact (hP.b_smooth.differentiable (by simp) w.2).hasDerivAt
          exact hbd.comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        exact (NearPot.hasFDerivAt_nearPotential ϱ hd_pos Mp
          (hP.b_smooth.continuous.comp continuous_snd)
          ((strip_p_continuous hP).comp continuous_snd |>.neg.smul continuous_const)
          (fun w => by
            dsimp only [Function.comp_def]
            have hr := strip_b_range hP w.2; rw [abs_of_nonneg hr.1]; exact hr.2.trans hMp1)
          (fun w => by
            change ‖(-P.p w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ Mp
            rw [norm_smul, Real.norm_eq_abs, abs_neg]
            calc |P.p w.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ Mp * 1 :=
                mul_le_mul (hMp w.2) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _) (by positivity)
              _ = Mp := mul_one Mp)
          hf_diff z).differentiableAt
      -- Differentiability of `nearPotential ϱ d ψ` at `z` via `hasFDerivAt_integral_of_dominated_of_fderiv_le`
      set ε : ℝ := min (δ - |z.1|) (δ - |z.2|) / 2
      have hε : 0 < ε := by
        have h1 : 0 < δ - |z.1| := by linarith [hz.1]
        have h2 : 0 < δ - |z.2| := by linarith [hz.2]
        positivity
      let F' : ℝ × ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z' w =>
        if w ∈ Sband then
          ψ w • ((deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2)) +
              ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(ϱ.toFun ((z'.1 - w.1) / d) * bsK1 (z' - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        else 0
      -- Compact support bound: on `ball z ε`, `Gcut ϱ d (z' - w) = 0` when `|w.1| ≥ d + δ`
      set Rbox : ℝ := d + δ
      have hbox_meas : MeasurableSet (Icc (-Rbox) Rbox ×ˢ Icc (-Rband) Rband) :=
        measurableSet_Icc.prod measurableSet_Icc
      set Cbound : ℝ := Mψ * (M1 / (2 * π * d * δ) + 1 / (2 * π * δ ^ 2) + 1 / (2 * π * δ ^ 2))
      have hbound_int : Integrable (fun w : ℝ × ℝ => Set.indicator (Icc (-Rbox) Rbox ×ˢ Icc (-Rband) Rband) (fun _ => Cbound) w) :=
        integrable_indicator_iff hbox_meas |>.mpr (integrableOn_const (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne))
      have hball_osqr : ∀ z' ∈ Metric.ball z ε, z' ∈ osqr δ := fun z' hz' => by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz'
        have hε_eq : ε = min (δ - |z.1|) (δ - |z.2|) / 2 := rfl
        have h1 : |z'.1 - z.1| < δ - |z.1| := lt_of_lt_of_le (by simpa [Real.dist_eq] using hz'.1)
          (by have := min_le_left (δ - |z.1|) (δ - |z.2|); linarith [hε, hε_eq])
        have h2 : |z'.2 - z.2| < δ - |z.2| := lt_of_lt_of_le (by simpa [Real.dist_eq] using hz'.2)
          (by have := min_le_right (δ - |z.1|) (δ - |z.2|); linarith [hε, hε_eq])
        exact ⟨by linarith [abs_sub_abs_le_abs_sub z'.1 z.1], by linarith [abs_sub_abs_le_abs_sub z'.2 z.2]⟩
      have hderiv_ψ : HasFDerivAt (nearPotential ϱ d ψ) (∫ w : ℝ × ℝ, F' z w) z := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z hε)
          (Eventually.of_forall fun z' => (hψ_int z').aestronglyMeasurable) (hψ_int z) ?_ ?_ hbound_int ?_
        · -- AEStronglyMeasurable of `F' z`
          have hSband_meas : MeasurableSet Sband :=
            (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
          have hcont_on : ContinuousOn (fun w : ℝ × ℝ =>
              ψ w • ((deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                  ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) Sband := by
            have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
              have hsep : δ ≤ |z.2 - w.2| := by
                have := abs_sub_abs_le_abs_sub w.2 z.2
                rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
              have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by
                simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
              nlinarith [sq_nonneg (z.1 - w.1)]
            have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
              ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
            have h1 : ContinuousOn (fun w : ℝ × ℝ => deriv ϱ.toFun ((z.1 - w.1) / d) /
                (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) Sband :=
              ((ϱ.smooth.continuous_deriv (by simp)).comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.div
                (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hnorm_c))
                fun w hw => mul_ne_zero (by positivity) (sqrt_pos.mpr (hpos_on w hw)).ne'
            have h2 : ContinuousOn (fun w : ℝ × ℝ => ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) Sband :=
              (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.mul
                (((continuous_const.sub continuous_fst).continuousOn.div
                  (continuousOn_const.mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
                  fun w hw => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on w hw) _).ne').neg)
            have h3 : ContinuousOn (fun w : ℝ × ℝ => -(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) Sband :=
              ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.mul
                ((continuous_const.sub continuous_snd).continuousOn.div
                  (continuousOn_const.mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
                  fun w hw => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on w hw) _).ne')).neg
            exact hψ_cont.continuousOn.smul (((h1.add h2).smul continuousOn_const).add (h3.smul continuousOn_const))
          have heq : F' z = Set.indicator Sband (fun w : ℝ × ℝ =>
              ψ w • ((deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                  ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
            funext w; dsimp only [F']; by_cases h : w ∈ Sband <;> simp [h]
          rw [heq]
          exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hcont_on.aestronglyMeasurable hSband_meas)
        · -- Dominated bound `‖F' z' w‖ ≤ indicator ... Cbound`
          refine Eventually.of_forall fun w z' hz' => ?_
          have hz'_osqr := hball_osqr z' hz'
          by_cases hw : w ∈ Sband
          · by_cases hw1 : |w.1| ≤ Rbox
            · have hmem : w ∈ Icc (-Rbox) Rbox ×ˢ Icc (-Rband) Rband :=
                ⟨abs_le.mp hw1, abs_le.mp hw.2⟩
              simp only [F', hw, ↓reduceIte, Set.indicator_of_mem hmem]
              have hsep : δ ≤ |z'.2 - w.2| := by
                have := abs_sub_abs_le_abs_sub w.2 z'.2
                rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz'_osqr.2]
              have hr2_ge : δ ^ 2 ≤ (z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2 := by
                have : δ ^ 2 ≤ (z'.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
                nlinarith [sq_nonneg (z'.1 - w.1)]
              have hr2_pos : 0 < (z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2 :=
                lt_of_lt_of_le (by positivity) hr2_ge
              have hr_ge : δ ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := by
                calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
                  _ ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := Real.sqrt_le_sqrt hr2_ge
              have hr3_ge : δ ^ 2 * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) ≤
                  ((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) ^ (3 / 2 : ℝ) := by
                rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hr2_pos, rpow_one,
                  ← Real.sqrt_eq_rpow]
                exact mul_le_mul_of_nonneg_right hr2_ge (sqrt_nonneg _)
              have hK2_le : |bsK2 (z' - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                simp only [bsK2, Prod.fst_sub, Prod.snd_sub]
                rw [abs_neg, abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
                have hnum : |z'.1 - w.1| ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z'.2 - w.2)])
                have hrt_pos : 0 < √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := lt_of_lt_of_le hδ hr_ge
                calc |z'.1 - w.1| / (2 * π * ((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) ^ (3 / 2 : ℝ))
                    ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) /
                        (2 * π * (δ ^ 2 * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2))) := by
                      exact div_le_div₀ (sqrt_nonneg _) hnum (by positivity)
                        (mul_le_mul_of_nonneg_left hr3_ge (by positivity))
                  _ = 1 / (2 * π * δ ^ 2) := by field_simp
              have hK1_le : |bsK1 (z' - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                simp only [bsK1, Prod.fst_sub, Prod.snd_sub]
                rw [abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
                have hnum : |z'.2 - w.2| ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z'.1 - w.1)])
                have hrt_pos : 0 < √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) := lt_of_lt_of_le hδ hr_ge
                calc |z'.2 - w.2| / (2 * π * ((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) ^ (3 / 2 : ℝ))
                    ≤ √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2) /
                        (2 * π * (δ ^ 2 * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2))) := by
                      exact div_le_div₀ (sqrt_nonneg _) hnum (by positivity)
                        (mul_le_mul_of_nonneg_left hr3_ge (by positivity))
                  _ = 1 / (2 * π * δ ^ 2) := by field_simp
              have hterm1 : |deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2))| ≤
                  M1 / (2 * π * d * δ) := by
                rw [abs_div, abs_of_pos (mul_pos (by positivity) (lt_of_lt_of_le hδ hr_ge))]
                exact div_le_div₀ hM1.le (hϱ'_bdd _) (by positivity)
                  (mul_le_mul_of_nonneg_left hr_ge (by positivity))
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul (hψ_bdd w) ?_ (norm_nonneg _) hMψ
              calc ‖(deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2)) +
                      ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                    (-(ϱ.toFun ((z'.1 - w.1) / d) * bsK1 (z' - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
                  ≤ ‖(deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2)) +
                      ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
                    ‖(-(ϱ.toFun ((z'.1 - w.1) / d) * bsK1 (z' - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
                      norm_add_le _ _
                _ ≤ |deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2)) +
                      ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w)| * 1 +
                    |-(ϱ.toFun ((z'.1 - w.1) / d) * bsK1 (z' - w))| * 1 := by
                      simp only [norm_smul, Real.norm_eq_abs]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg _))
                        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_nonneg _))
                _ ≤ M1 / (2 * π * d * δ) + 1 / (2 * π * δ ^ 2) + 1 / (2 * π * δ ^ 2) := by
                      rw [mul_one, mul_one, abs_neg]
                      have h2 : |ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                        rw [abs_mul]
                        exact (mul_le_mul (hϱ_bdd _) hK2_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
                      have h3 : |ϱ.toFun ((z'.1 - w.1) / d) * bsK1 (z' - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                        rw [abs_mul]
                        exact (mul_le_mul (hϱ_bdd _) hK1_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
                      linarith [abs_add_le
                        (deriv ϱ.toFun ((z'.1 - w.1) / d) / (2 * π * d * √((z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2)))
                        (ϱ.toFun ((z'.1 - w.1) / d) * bsK2 (z' - w))]
            · -- `|w.1| > d + δ`, so `|(z'.1 - w.1) / d| > 1`, hence `ϱ = 0` and `ϱ' = 0`!
              push Not at hw1
              have hfar : 1 < |(z'.1 - w.1) / d| := by
                rw [abs_div, abs_of_pos hd_pos, one_lt_div hd_pos]
                have := abs_sub_abs_le_abs_sub w.1 z'.1
                rw [abs_sub_comm] at this; linarith [hz'_osqr.1]
              have hρ0 : ϱ.toFun ((z'.1 - w.1) / d) = 0 := bump_eq_zero_of_one_le ϱ hfar.le
              have hρ'0 : deriv ϱ.toFun ((z'.1 - w.1) / d) = 0 := deriv_bump_eq_zero_of_one_le ϱ hfar.le
              have hF0 : F' z' w = 0 := by simp [F', hw, hρ0, hρ'0]
              rw [hF0, norm_zero]
              exact Set.indicator_nonneg (fun _ _ => by positivity) _
          · simp only [F', hw, ↓reduceIte, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · -- Pointwise `HasFDerivAt` for every `w` and `z' ∈ ball z ε`
          refine Eventually.of_forall fun w z' hz' => ?_
          by_cases hw : w ∈ Sband
          · have hz'_osqr := hball_osqr z' hz'
            have hsep : δ ≤ |z'.2 - w.2| := by
              have := abs_sub_abs_le_abs_sub w.2 z'.2
              rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz'_osqr.2]
            have hne : (z'.1 - w.1) ^ 2 + (z'.2 - w.2) ^ 2 ≠ 0 := by
              have : δ ^ 2 ≤ (z'.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
              nlinarith [sq_nonneg (z'.1 - w.1)]
            have hu2 : |z'.2 - w.2| < d / 2 := by
              have h1 := abs_sub_le z'.2 0 w.2
              simp only [sub_zero, zero_sub, abs_neg] at h1
              have hz'2 : |z'.2| < P.lo / 4 := hz'_osqr.2
              have hw2 : |w.2| ≤ P.hi + P.lo / 2 := hw.2
              dsimp only [d₀] at hd
              linarith
            have h1 := (hasFDerivAt_Gcut_away ϱ hd_pos hne hu2).comp z'
              ((hasFDerivAt_id z').sub_const w)
            have h2 := h1.mul_const (ψ w)
            simp only [F', hw, ↓reduceIte]
            refine h2.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by simp)
          · have h0 : ψ w = 0 := hψ_zero_off w hw
            simp only [F', hw, ↓reduceIte, h0, mul_zero]
            exact hasFDerivAt_const (0 : ℝ) z'
      -- Now evaluate `Kd ϱ d (b + ψ) z` via `fderiv_add` and `ContinuousLinearMap.integral_apply`
      have hInt_F' : Integrable (F' z) := by
        refine hbound_int.mono' ?_ (Eventually.of_forall fun w => ?_)
        · -- Reuse the same AEStronglyMeasurable as above
          have hSband_meas : MeasurableSet Sband :=
            (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
          have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
            have hsep : δ ≤ |z.2 - w.2| := by
              have := abs_sub_abs_le_abs_sub w.2 z.2
              rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
            have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
            nlinarith [sq_nonneg (z.1 - w.1)]
          have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
            ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
          have h1 : ContinuousOn (fun w : ℝ × ℝ => deriv ϱ.toFun ((z.1 - w.1) / d) /
              (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) Sband :=
            ((ϱ.smooth.continuous_deriv (by simp)).comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.div
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hnorm_c))
              fun w hw => mul_ne_zero (by positivity) (sqrt_pos.mpr (hpos_on w hw)).ne'
          have h2 : ContinuousOn (fun w : ℝ × ℝ => ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) Sband :=
            (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.mul
              (((continuous_const.sub continuous_fst).continuousOn.div
                (continuousOn_const.mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
                fun w hw => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on w hw) _).ne').neg)
          have h3 : ContinuousOn (fun w : ℝ × ℝ => -(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) Sband :=
            ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.mul
              ((continuous_const.sub continuous_snd).continuousOn.div
                (continuousOn_const.mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
                fun w hw => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on w hw) _).ne')).neg
          have hcont_on : ContinuousOn (fun w : ℝ × ℝ =>
              ψ w • ((deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                  ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) Sband :=
            hψ_cont.continuousOn.smul (((h1.add h2).smul continuousOn_const).add (h3.smul continuousOn_const))
          have heq : F' z = Set.indicator Sband (fun w : ℝ × ℝ =>
              ψ w • ((deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                  ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
            funext w; dsimp only [F']; by_cases h : w ∈ Sband <;> simp [h]
          rw [heq]
          exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hcont_on.aestronglyMeasurable hSband_meas)
        · -- Same pointwise norm bound at `z ∈ ball z ε`
          by_cases hw : w ∈ Sband
          · by_cases hw1 : |w.1| ≤ Rbox
            · have hmem : w ∈ Icc (-Rbox) Rbox ×ˢ Icc (-Rband) Rband := ⟨abs_le.mp hw1, abs_le.mp hw.2⟩
              simp only [F', hw, ↓reduceIte, Set.indicator_of_mem hmem]
              have hsep : δ ≤ |z.2 - w.2| := by
                have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
              have hr2_ge : δ ^ 2 ≤ (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
                have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
                nlinarith [sq_nonneg (z.1 - w.1)]
              have hr2_pos : 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 :=
                lt_of_lt_of_le (by positivity) hr2_ge
              have hr_ge : δ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
                calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
                  _ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := Real.sqrt_le_sqrt hr2_ge
              have hr3_ge : δ ^ 2 * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤
                  ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ) := by
                rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hr2_pos, rpow_one,
                  ← Real.sqrt_eq_rpow]
                exact mul_le_mul_of_nonneg_right hr2_ge (sqrt_nonneg _)
              have hK2_le : |bsK2 (z - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                simp only [bsK2, Prod.fst_sub, Prod.snd_sub]
                rw [abs_neg, abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
                have hnum : |z.1 - w.1| ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.2 - w.2)])
                have hrt_pos : 0 < √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := lt_of_lt_of_le hδ hr_ge
                calc |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ))
                    ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) /
                        (2 * π * (δ ^ 2 * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) :=
                      div_le_div₀ (sqrt_nonneg _) hnum (by positivity)
                        (mul_le_mul_of_nonneg_left hr3_ge (by positivity))
                  _ = 1 / (2 * π * δ ^ 2) := by field_simp
              have hK1_le : |bsK1 (z - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                simp only [bsK1, Prod.fst_sub, Prod.snd_sub]
                rw [abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
                have hnum : |z.2 - w.2| ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.1 - w.1)])
                have hrt_pos : 0 < √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := lt_of_lt_of_le hδ hr_ge
                calc |z.2 - w.2| / (2 * π * ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ))
                    ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) /
                        (2 * π * (δ ^ 2 * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) :=
                      div_le_div₀ (sqrt_nonneg _) hnum (by positivity)
                        (mul_le_mul_of_nonneg_left hr3_ge (by positivity))
                  _ = 1 / (2 * π * δ ^ 2) := by field_simp
              have hterm1 : |deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))| ≤
                  M1 / (2 * π * d * δ) := by
                rw [abs_div, abs_of_pos (mul_pos (by positivity) (lt_of_lt_of_le hδ hr_ge))]
                exact div_le_div₀ hM1.le (hϱ'_bdd _) (by positivity)
                  (mul_le_mul_of_nonneg_left hr_ge (by positivity))
              rw [norm_smul, Real.norm_eq_abs]
              refine mul_le_mul (hψ_bdd w) ?_ (norm_nonneg _) hMψ
              calc ‖(deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                      ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                    (-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
                  ≤ |deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) +
                      ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)| * 1 +
                    |-(ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w))| * 1 := by
                      refine (norm_add_le _ _).trans ?_
                      simp only [norm_smul, Real.norm_eq_abs]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (abs_nonneg _))
                        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (abs_nonneg _))
                _ ≤ M1 / (2 * π * d * δ) + 1 / (2 * π * δ ^ 2) + 1 / (2 * π * δ ^ 2) := by
                      rw [mul_one, mul_one, abs_neg]
                      have h2 : |ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                        rw [abs_mul]
                        exact (mul_le_mul (hϱ_bdd _) hK2_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
                      have h3 : |ϱ.toFun ((z.1 - w.1) / d) * bsK1 (z - w)| ≤ 1 / (2 * π * δ ^ 2) := by
                        rw [abs_mul]
                        exact (mul_le_mul (hϱ_bdd _) hK1_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
                      linarith [abs_add_le
                        (deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))
                        (ϱ.toFun ((z.1 - w.1) / d) * bsK2 (z - w))]
            · push Not at hw1
              have hfar : 1 < |(z.1 - w.1) / d| := by
                rw [abs_div, abs_of_pos hd_pos, one_lt_div hd_pos]
                have := abs_sub_abs_le_abs_sub w.1 z.1; rw [abs_sub_comm] at this; linarith [hz.1]
              have hρ0 : ϱ.toFun ((z.1 - w.1) / d) = 0 := bump_eq_zero_of_one_le ϱ hfar.le
              have hρ'0 : deriv ϱ.toFun ((z.1 - w.1) / d) = 0 := deriv_bump_eq_zero_of_one_le ϱ hfar.le
              have hF0 : F' z w = 0 := by simp [F', hw, hρ0, hρ'0]
              rw [hF0, norm_zero]
              exact Set.indicator_nonneg (fun _ _ => by positivity) _
          · simp only [F', hw, ↓reduceIte, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
      unfold Kd
      rw [hpot_add, fderiv_add hdiff_b hderiv_ψ.differentiableAt, hderiv_ψ.fderiv]
      have hev1 : (∫ w : ℝ × ℝ, F' z w) (0, 1) = ∫ w : ℝ × ℝ, F' z w (0, 1) :=
        ContinuousLinearMap.integral_apply hInt_F' (0, 1)
      have hev2 : (∫ w : ℝ × ℝ, F' z w) (1, 0) = ∫ w : ℝ × ℝ, F' z w (1, 0) :=
        ContinuousLinearMap.integral_apply hInt_F' (1, 0)
      have hpair_int : Integrable (fun w : ℝ × ℝ => (-(F' z w (0, 1)), F' z w (1, 0))) := by
        have h1 : Integrable (fun w : ℝ × ℝ => F' z w (0, 1)) :=
          (ContinuousLinearMap.apply ℝ ℝ (0, 1)).integrable_comp hInt_F'
        have h2 : Integrable (fun w : ℝ × ℝ => F' z w (1, 0)) :=
          (ContinuousLinearMap.apply ℝ ℝ (1, 0)).integrable_comp hInt_F'
        exact h1.neg.prodMk h2
      have hcongr_F : (fun w : ℝ × ℝ => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w) +
            (0, deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))))) =
          fun w => (-(F' z w (0, 1)), F' z w (1, 0)) := funext fun w => by
        ext
        · by_cases hw : w ∈ Sband
          · simp only [F', hw, ↓reduceIte, bsK, Prod.smul_fst, Prod.fst_add, smul_apply, add_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
              mul_zero, zero_add, mul_one]
            ring
          · simp [F', hw, hψ_zero_off w hw]
        · by_cases hw : w ∈ Sband
          · simp only [F', hw, ↓reduceIte, bsK, Prod.smul_snd, Prod.snd_add, smul_apply, add_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
              mul_zero, add_zero, mul_one]
            ring
          · simp [F', hw, hψ_zero_off w hw]
      have hfst_eq : (∫ w : ℝ × ℝ, ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w) +
            (0, deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))))).1 =
          -(∫ w : ℝ × ℝ, F' z w (0, 1)) := by
        rw [hcongr_F]
        change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ w : ℝ × ℝ, (-(F' z w (0, 1)), F' z w (1, 0))) = _
        rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hpair_int]
        simp only [ContinuousLinearMap.coe_fst', integral_neg]
      have hsnd_eq : (∫ w : ℝ × ℝ, ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w) +
            (0, deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))))).2 =
          ∫ w : ℝ × ℝ, F' z w (1, 0) := by
        rw [hcongr_F]
        change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ w : ℝ × ℝ, (-(F' z w (0, 1)), F' z w (1, 0))) = _
        rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hpair_int]
        rfl
      ext
      · simp only [Prod.fst_add, add_apply, neg_add, hev1, hfst_eq]
      · simp only [Prod.snd_add, add_apply, hev2, hsnd_eq]
    -- Now prove the `ψ`-integral converges to `Vψ ψ z` as `d → ∞`!
    have hdom_1d : Integrable (fun x : ℝ =>
        Mψ * ((Rband + δ) / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
          |z.1 - x| / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)))) := by
      have ha : Integrable (fun x : ℝ => ((z.1 - x) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
        (integrable_inv_rpow_three_halves hδ).comp_sub_left z.1
      have hb : Integrable (fun x : ℝ => |z.1 - x| / ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) :=
        (integrable_abs_div_rpow_three_halves hδ).comp_sub_left z.1
      have ha' : Integrable (fun x : ℝ => (Rband + δ) / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))) :=
        (ha.const_mul ((Rband + δ) / (2 * π))).congr (Eventually.of_forall fun x => by
          dsimp only; rw [rpow_neg (by positivity)]; ring)
      have hb' : Integrable (fun x : ℝ => |z.1 - x| / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))) :=
        (hb.const_mul (2 * π)⁻¹).congr (Eventually.of_forall fun x => by ring)
      exact (ha'.add hb').const_mul Mψ
    have hdom_2d : Integrable (fun w : ℝ × ℝ =>
        Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) w.2 *
          (Mψ * ((Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
            |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))))) := by
      have h2 : Integrable (fun y : ℝ => Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) y) :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
      rw [Measure.volume_eq_prod]
      exact (hdom_1d.mul_prod h2).congr (Eventually.of_forall fun w => mul_comm _ _)
    -- Main term converges to `Vψ ψ z` by DCT
    have hmain_lim : Tendsto (fun d : ℝ => ∫ w : ℝ × ℝ, ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w)))
        atTop (𝓝 (Vψ ψ z)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_2d ?_
      · refine Eventually.of_forall fun d => ?_
        have hSband_meas : MeasurableSet Sband :=
          (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
        have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
          have hsep : δ ≤ |z.2 - w.2| := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
          have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
          nlinarith [sq_nonneg (z.1 - w.1)]
        have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
          ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
        have hK_c : ContinuousOn (fun w : ℝ × ℝ => bsK (z - w)) Sband := by
          dsimp only [bsK, bsK1, bsK2, Prod.fst_sub, Prod.snd_sub]
          refine ContinuousOn.prodMk ?_ ?_
          · exact (continuous_const.sub continuous_snd).continuousOn.div
              ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne'
          · exact ((continuous_const.sub continuous_fst).continuousOn.div
              ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne').neg
        have hc : ContinuousOn (fun w : ℝ × ℝ => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) Sband :=
          hψ_cont.continuousOn.smul
            ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.smul hK_c)
        have heq : (fun w => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) =
            Set.indicator Sband (fun w => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) := by
          funext w; by_cases hw : w ∈ Sband
          · simp [hw]
          · simp [hw, hψ_zero_off w hw]
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
      · refine Eventually.of_forall fun d => Eventually.of_forall fun w => ?_
        by_cases hw : w ∈ Sband
        · have hw2_mem : w.2 ∈ Icc (-Rband) Rband := abs_le.mp hw.2
          rw [Set.indicator_of_mem hw2_mem, one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hsep : δ ≤ |z.2 - w.2| := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
          have hden_le : (z.1 - w.1) ^ 2 + δ ^ 2 ≤ (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
            have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
            linarith
          have hden3 : ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) ≤
              ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ) :=
            rpow_le_rpow (by positivity) hden_le (by norm_num)
          have hz2w2 : |z.2 - w.2| ≤ Rband + δ := by
            have := abs_sub_le z.2 0 w.2; simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hz.2, hw.2]
          have hK1_le : |bsK1 (z - w)| ≤ (Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            simp only [bsK1, Prod.fst_sub, Prod.snd_sub]
            rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
            exact div_le_div₀ (by positivity) hz2w2
              (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
              (mul_le_mul_of_nonneg_left hden3 (by positivity))
          have hK2_le : |bsK2 (z - w)| ≤ |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            simp only [bsK2, Prod.fst_sub, Prod.snd_sub]
            rw [abs_neg, abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
            exact div_le_div₀ (abs_nonneg _) le_rfl
              (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
              (mul_le_mul_of_nonneg_left hden3 (by positivity))
          have hK_le : ‖bsK (z - w)‖ ≤ (Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
              |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            rw [Prod.norm_def]; simp only [bsK, Real.norm_eq_abs]
            exact max_le (hK1_le.trans (le_add_of_nonneg_right (by positivity)))
              (hK2_le.trans (le_add_of_nonneg_left (by positivity)))
          calc |ψ w| * (|ϱ.toFun ((z.1 - w.1) / d)| * ‖bsK (z - w)‖)
              ≤ Mψ * (1 * ((Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
                  |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)))) :=
                mul_le_mul (hψ_bdd w) (mul_le_mul (hϱ_bdd _) hK_le (norm_nonneg _) zero_le_one)
                  (by positivity) hMψ
            _ = _ := by rw [one_mul]
        · rw [hψ_zero_off w hw, zero_smul, norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
      · refine Eventually.of_forall fun w => ?_
        have hev : ∀ᶠ d in atTop, ϱ.toFun ((z.1 - w.1) / d) = 1 := by
          filter_upwards [eventually_ge_atTop (max 1 (2 * |z.1 - w.1|))] with d hd
          have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hd)
          have hd_ge : 2 * |z.1 - w.1| ≤ d := (le_max_right _ _).trans hd
          exact ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with d hd
        simp [hd]
    -- Cutoff-derivative error term `→ 0` as `d → ∞` (norm `≤ C / d`)
    have herr_lim : Tendsto (fun d : ℝ => ∫ w : ℝ × ℝ,
          ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))))
        atTop (𝓝 (0 : ℝ × ℝ)) := by
      refine squeeze_zero_norm' (a := fun d : ℝ => 8 * Rband * Mψ * M1 / (π * d)) ?_ ?_
      · filter_upwards [eventually_ge_atTop d₀] with d hd
        have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd
        -- Pointwise bound: supported on `|z.1 - w.1| ∈ (d/4, d)` and `|w.2| ≤ Rband`!
        let Bset : Set (ℝ × ℝ) := Icc (z.1 - d) (z.1 + d) ×ˢ Icc (-Rband) Rband
        have hB_meas : MeasurableSet Bset := measurableSet_Icc.prod measurableSet_Icc
        set C_err : ℝ := 2 * Mψ * M1 / (π * d ^ 2)
        have hdom_err : Integrable (Set.indicator Bset (fun _ : ℝ × ℝ => C_err)) :=
          (integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne))
        have hpw : ∀ w : ℝ × ℝ,
            ‖ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))‖ ≤
              Set.indicator Bset (fun _ => C_err) w := fun w => by
          by_cases hw : w ∈ Sband
          · by_cases hmid : d / 4 < |z.1 - w.1| ∧ |z.1 - w.1| < d
            · have hmem : w ∈ Bset := by
                refine ⟨?_, abs_le.mp hw.2⟩
                have := abs_le.mp hmid.2.le
                exact ⟨by linarith, by linarith⟩
              rw [Set.indicator_of_mem hmem, norm_smul, Real.norm_eq_abs, Prod.norm_def, norm_zero,
                Real.norm_eq_abs, max_eq_right (abs_nonneg _), abs_div,
                abs_of_nonneg (mul_nonneg (by positivity) (sqrt_nonneg _))]
              have hrt_ge : d / 4 ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
                calc d / 4 ≤ |z.1 - w.1| := hmid.1.le
                  _ = √((z.1 - w.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                  _ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.2 - w.2)])
              have hdiv : |deriv ϱ.toFun ((z.1 - w.1) / d)| / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)) ≤
                  2 * M1 / (π * d ^ 2) := by
                calc |deriv ϱ.toFun ((z.1 - w.1) / d)| / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))
                    ≤ M1 / (2 * π * d * (d / 4)) :=
                      div_le_div₀ hM1.le (hϱ'_bdd _) (by positivity)
                        (mul_le_mul_of_nonneg_left hrt_ge (by positivity))
                  _ = 2 * M1 / (π * d ^ 2) := by ring
              calc |ψ w| * (|deriv ϱ.toFun ((z.1 - w.1) / d)| / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))
                  ≤ Mψ * (2 * M1 / (π * d ^ 2)) := mul_le_mul (hψ_bdd w) hdiv (by positivity) hMψ
                _ = C_err := by ring
            · -- Outside `(d/4, d)`, `deriv ϱ.toFun ((z.1 - w.1) / d) = 0`!
              have hρ'0 : deriv ϱ.toFun ((z.1 - w.1) / d) = 0 := by
                have hcases : |z.1 - w.1| ≤ d / 4 ∨ d ≤ |z.1 - w.1| := by
                  by_contra h; push Not at h; exact hmid h
                rcases hcases with hle | hge
                · exact deriv_bump_eq_zero_of_lt_half ϱ
                    (by rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith)
                · exact deriv_bump_eq_zero_of_one_le ϱ
                    (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; linarith)
              have h0_mk : ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) = 0 := by
                rw [hρ'0, zero_div]; rfl
              rw [h0_mk, smul_zero, norm_zero]
              exact Set.indicator_nonneg (fun _ _ => by positivity) _
          · simp only [hψ_zero_off w hw, zero_smul, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
        have hint_err : Integrable (fun w : ℝ × ℝ =>
            ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) := by
          refine hdom_err.mono' ?_ (Eventually.of_forall hpw)
          have hSband_meas : MeasurableSet Sband :=
            (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
          have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
            have hsep : δ ≤ |z.2 - w.2| := by
              have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
            have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
            nlinarith [sq_nonneg (z.1 - w.1)]
          have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
            ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
          have hc : ContinuousOn (fun w : ℝ × ℝ =>
              ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) Sband :=
            hψ_cont.continuousOn.smul (continuousOn_const.prodMk
              (((ϱ.smooth.continuous_deriv (by simp)).comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.div
                (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hnorm_c))
                fun w hw => mul_ne_zero (by positivity) (sqrt_pos.mpr (hpos_on w hw)).ne'))
          have heq : (fun w : ℝ × ℝ =>
              ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) =
              Set.indicator Sband (fun w : ℝ × ℝ =>
                ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) := by
            funext w; by_cases hw : w ∈ Sband
            · simp [hw]
            · simp [hw, hψ_zero_off w hw]
          rw [heq]
          exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
        calc ‖∫ w : ℝ × ℝ, ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) /
                (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))‖
            ≤ ∫ w : ℝ × ℝ, Set.indicator Bset (fun _ => C_err) w :=
              norm_integral_le_of_norm_le hdom_err (Eventually.of_forall hpw)
          _ = (volume Bset).toReal * C_err := by
              rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
          _ = (2 * d) * (2 * Rband) * C_err := by
              congr 1
              rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
                Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
                ENNReal.toReal_ofReal (by linarith)]
              ring
          _ = 8 * Rband * Mψ * M1 / (π * d) := by dsimp only [C_err]; field_simp; ring
      · have h1 : Tendsto (fun d : ℝ => (8 * Rband * Mψ * M1 / π) * d⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul (8 * Rband * Mψ * M1 / π)
        exact h1.congr fun d => by ring
    -- Combine `hlim_flat`, `hmain_lim`, and `herr_lim`!
    have hcomb := hlim_flat.add (by simpa using hmain_lim.add herr_lim)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [hKd_split d hd]
    congr 1
    -- Split the `w`-integral into main + error
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀ hd
    have hint_main : Integrable (fun w : ℝ × ℝ => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) := by
      refine hdom_2d.mono' ?_ (Eventually.of_forall fun w => ?_)
      · have hSband_meas : MeasurableSet Sband :=
          (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
        have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
          have hsep : δ ≤ |z.2 - w.2| := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
          have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
          nlinarith [sq_nonneg (z.1 - w.1)]
        have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
          ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
        have hK_c : ContinuousOn (fun w : ℝ × ℝ => bsK (z - w)) Sband := by
          dsimp only [bsK, bsK1, bsK2, Prod.fst_sub, Prod.snd_sub]
          refine ContinuousOn.prodMk ?_ ?_
          · exact (continuous_const.sub continuous_snd).continuousOn.div
              ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne'
          · exact ((continuous_const.sub continuous_fst).continuousOn.div
              ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
              fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne').neg
        have hc : ContinuousOn (fun w : ℝ × ℝ => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) Sband :=
          hψ_cont.continuousOn.smul
            ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.smul hK_c)
        have heq : (fun w => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) =
            Set.indicator Sband (fun w => ψ w • (ϱ.toFun ((z.1 - w.1) / d) • bsK (z - w))) := by
          funext w; by_cases hw : w ∈ Sband
          · simp [hw]
          · simp [hw, hψ_zero_off w hw]
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
      · by_cases hw : w ∈ Sband
        · have hw2_mem : w.2 ∈ Icc (-Rband) Rband := abs_le.mp hw.2
          rw [Set.indicator_of_mem hw2_mem, one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hsep : δ ≤ |z.2 - w.2| := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
          have hden_le : (z.1 - w.1) ^ 2 + δ ^ 2 ≤ (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := by
            have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
            linarith
          have hden3 : ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) ≤
              ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ) :=
            rpow_le_rpow (by positivity) hden_le (by norm_num)
          have hz2w2 : |z.2 - w.2| ≤ Rband + δ := by
            have := abs_sub_le z.2 0 w.2; simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hz.2, hw.2]
          have hK1_le : |bsK1 (z - w)| ≤ (Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            simp only [bsK1, Prod.fst_sub, Prod.snd_sub]
            rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
            exact div_le_div₀ (by positivity) hz2w2
              (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
              (mul_le_mul_of_nonneg_left hden3 (by positivity))
          have hK2_le : |bsK2 (z - w)| ≤ |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            simp only [bsK2, Prod.fst_sub, Prod.snd_sub]
            rw [abs_neg, abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
            exact div_le_div₀ (abs_nonneg _) le_rfl
              (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
              (mul_le_mul_of_nonneg_left hden3 (by positivity))
          have hK_le : ‖bsK (z - w)‖ ≤ (Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
              |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
            rw [Prod.norm_def]; simp only [bsK, Real.norm_eq_abs]
            exact max_le (hK1_le.trans (le_add_of_nonneg_right (by positivity)))
              (hK2_le.trans (le_add_of_nonneg_left (by positivity)))
          calc |ψ w| * (|ϱ.toFun ((z.1 - w.1) / d)| * ‖bsK (z - w)‖)
              ≤ Mψ * (1 * ((Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
                  |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)))) :=
                mul_le_mul (hψ_bdd w) (mul_le_mul (hϱ_bdd _) hK_le (norm_nonneg _) zero_le_one)
                  (by positivity) hMψ
            _ = _ := by rw [one_mul]
        · rw [hψ_zero_off w hw, zero_smul, norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
    have hint_err : Integrable (fun w : ℝ × ℝ =>
        ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) := by
      let Bset : Set (ℝ × ℝ) := Icc (z.1 - d) (z.1 + d) ×ˢ Icc (-Rband) Rband
      have hB_meas : MeasurableSet Bset := measurableSet_Icc.prod measurableSet_Icc
      set C_err : ℝ := Mψ * M1 / (2 * π * d * δ)
      have hdom : Integrable (Set.indicator Bset (fun _ : ℝ × ℝ => C_err)) :=
        (integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne))
      refine hdom.mono' ?_ (Eventually.of_forall fun w => ?_)
      · have hSband_meas : MeasurableSet Sband :=
          (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
        have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
          have hsep : δ ≤ |z.2 - w.2| := by
            have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
          have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
          nlinarith [sq_nonneg (z.1 - w.1)]
        have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
          ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
        have hc : ContinuousOn (fun w : ℝ × ℝ =>
            ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) Sband :=
          hψ_cont.continuousOn.smul (continuousOn_const.prodMk
            (((ϱ.smooth.continuous_deriv (by simp)).comp ((continuous_const.sub continuous_fst).div_const d)).continuousOn.div
              (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hnorm_c))
              fun w hw => mul_ne_zero (by positivity) (sqrt_pos.mpr (hpos_on w hw)).ne'))
        have heq : (fun w : ℝ × ℝ =>
            ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) =
            Set.indicator Sband (fun w : ℝ × ℝ =>
              ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))) := by
          funext w; by_cases hw : w ∈ Sband
          · simp [hw]
          · simp [hw, hψ_zero_off w hw]
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
      · by_cases hw : w ∈ Sband
        · by_cases h1 : |z.1 - w.1| ≤ d
          · have hmem : w ∈ Bset := ⟨⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩, abs_le.mp hw.2⟩
            rw [Set.indicator_of_mem hmem, norm_smul, Real.norm_eq_abs, Prod.norm_def, norm_zero,
              Real.norm_eq_abs, max_eq_right (abs_nonneg _), abs_div,
              abs_of_nonneg (mul_nonneg (by positivity) (sqrt_nonneg _))]
            have hsep : δ ≤ |z.2 - w.2| := by
              have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1, hz.2]
            have hrt_ge : δ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := by
              calc δ ≤ |z.2 - w.2| := hsep
                _ = √((z.2 - w.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (z.1 - w.1)])
            have hdiv := div_le_div₀ hM1.le (hϱ'_bdd ((z.1 - w.1) / d)) (by positivity)
              (mul_le_mul_of_nonneg_left hrt_ge (by positivity : 0 ≤ 2 * π * d))
            calc |ψ w| * (|deriv ϱ.toFun ((z.1 - w.1) / d)| / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2)))
                ≤ Mψ * (M1 / (2 * π * d * δ)) := mul_le_mul (hψ_bdd w) hdiv (by positivity) hMψ
              _ = C_err := by ring
          · push Not at h1
            have hfar : 1 < |(z.1 - w.1) / d| := by
              rw [abs_div, abs_of_pos hd_pos, one_lt_div hd_pos]; exact h1
            have hρ'0 : deriv ϱ.toFun ((z.1 - w.1) / d) = 0 := deriv_bump_eq_zero_of_one_le ϱ hfar.le
            have h0_mk : ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) / (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) = 0 := by
              rw [hρ'0, zero_div]; rfl
            rw [h0_mk, smul_zero, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
        · simp only [hψ_zero_off w hw, zero_smul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have herr_eq : (fun w : ℝ × ℝ => ((0 : ℝ), ψ w * (deriv ϱ.toFun ((z.1 - w.1) / d) /
          (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))))) =
        fun w => ψ w • ((0 : ℝ), deriv ϱ.toFun ((z.1 - w.1) / d) /
          (2 * π * d * √((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2))) :=
      funext fun w => by simp
    rw [herr_eq, ← integral_add hint_main hint_err]
    exact integral_congr_ae (Eventually.of_forall fun w => (smul_add _ _ _).symm)
  unfold fullVel
  exact hlim_tot.limUnder_eq

/-- Explicit Fréchet derivative of `Vψ ψ` at `0` for `ψ` supported in `P.lo / 2 ≤ |w.2| ≤ P.hi + P.lo / 2`. -/
lemma hasFDerivAt_Vψ_zero {P : Profile} (hP : P.IsStrip)
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ) {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hψ_bdd : ∀ w, |ψ w| ≤ Mψ)
    (hψ_supp : ∀ w, |w.2| ≤ P.lo / 2 ∨ P.hi + P.lo / 2 ≤ |w.2| → ψ w = 0) :
    HasFDerivAt (Vψ ψ)
      (ContinuousLinearMap.prod
        ((∫ w : ℝ × ℝ, ψ w * d1K1 (-w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (∫ w : ℝ × ℝ, ψ w * d2K1 (-w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((∫ w : ℝ × ℝ, ψ w * d1K2 (-w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (∫ w : ℝ × ℝ, ψ w * d2K2 (-w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  set δ : ℝ := P.lo / 4
  have hδ : 0 < δ := by positivity
  set Rband : ℝ := P.hi + P.lo / 2
  have hRband : 0 < Rband := by dsimp only [Rband]; linarith
  set Sband : Set (ℝ × ℝ) := {w : ℝ × ℝ | P.lo / 2 ≤ |w.2| ∧ |w.2| ≤ Rband}
  have hψ_zero_off : ∀ w, w ∉ Sband → ψ w = 0 := fun w hw => by
    apply hψ_supp w; by_contra h; push Not at h; exact hw ⟨h.1.le, h.2.le⟩
  let L : ℝ × ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun z w =>
    if w ∈ Sband then
      ψ w • ContinuousLinearMap.prod
        ((d1K1 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 (z - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((d1K2 (z - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 (z - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    else 0
  -- Dominator `O((|w.1|² + δ²)^{-3/2})` on `ball 0 (δ / 2)`
  have hdom_1d : Integrable (fun x : ℝ => Mψ * (6 / (2 * π)) * ((max (|x| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) := by
    have h1 : Integrable (fun x : ℝ => (x ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) := integrable_inv_rpow_three_halves hδ
    have hshift_pos : Integrable (fun x : ℝ => ((x - δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
      h1.comp_sub_right (δ / 2)
    have hshift_neg : Integrable (fun x : ℝ => ((x + δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
      h1.comp_add_right (δ / 2)
    have hbox : Integrable (Set.indicator (Icc (-δ) δ) (fun _ : ℝ => (δ ^ 2) ^ (-(3 / 2 : ℝ)))) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine ((hshift_pos.add hshift_neg).add hbox |>.const_mul (Mψ * (6 / (2 * π)))).mono' ?_ ?_
    · exact (continuous_const.mul
        (((((continuous_abs.sub continuous_const).max continuous_const).pow 2).add continuous_const).rpow_const
          fun x => Or.inl (show (max (|x| - δ / 2) 0) ^ 2 + δ ^ 2 ≠ 0 by positivity))).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      dsimp only [Pi.add_apply]
      by_cases hx : |x| ≤ δ
      · have h1' : ((max (|x| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg (max (|x| - δ / 2) 0)]) (by norm_num)
        have hmem : x ∈ Icc (-δ) δ := abs_le.mp hx
        rw [Set.indicator_of_mem hmem]
        have hnn1 : 0 ≤ ((x - δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := rpow_nonneg (by positivity) _
        have hnn2 : 0 ≤ ((x + δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := rpow_nonneg (by positivity) _
        linarith
      · push Not at hx
        have hnn_ind : 0 ≤ Set.indicator (Icc (-δ) δ) (fun _ : ℝ => (δ ^ 2) ^ (-(3 / 2 : ℝ))) x :=
          Set.indicator_nonneg (fun _ _ => rpow_nonneg (by positivity) _) _
        rcases le_or_gt 0 x with h0 | h0
        · rw [abs_of_nonneg h0] at hx ⊢
          rw [max_eq_left (by linarith)]
          have hnn2 : 0 ≤ ((x + δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := rpow_nonneg (by positivity) _
          linarith
        · rw [abs_of_neg h0] at hx ⊢
          rw [max_eq_left (by linarith), show (-x - δ / 2) ^ 2 = (x + δ / 2) ^ 2 by ring]
          have hnn1 : 0 ≤ ((x - δ / 2) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := rpow_nonneg (by positivity) _
          linarith
  have hdom_2d : Integrable (fun w : ℝ × ℝ =>
      Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) w.2 *
        (Mψ * (6 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)))) := by
    have h2 : Integrable (fun y : ℝ => Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) y) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
    rw [Measure.volume_eq_prod]
    exact (hdom_1d.mul_prod h2).congr (Eventually.of_forall fun w => mul_comm _ _)
  -- Helper: integrability of `w ↦ ψ w • bsK (z - w)` for `z ∈ ball 0 (δ / 2)`
  have hV_int : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (δ / 2), Integrable (fun w : ℝ × ℝ => ψ w • bsK (z - w)) := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    have hz1 : |z.1| < δ / 2 := by simpa [Real.dist_eq] using hz.1
    have hz2 : |z.2| < δ / 2 := by simpa [Real.dist_eq] using hz.2
    have hd1 : Integrable (fun x : ℝ =>
        Mψ * ((Rband + δ) / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
          |z.1 - x| / (2 * π * ((z.1 - x) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)))) := by
      have ha := ((integrable_inv_rpow_three_halves hδ).comp_sub_left z.1).const_mul ((Rband + δ) / (2 * π))
      have hb := ((integrable_abs_div_rpow_three_halves hδ).comp_sub_left z.1).const_mul (2 * π)⁻¹
      exact ((ha.congr (Eventually.of_forall fun x => by dsimp only; rw [rpow_neg (by positivity)]; ring)).add
        (hb.congr (Eventually.of_forall fun x => by dsimp only; ring))).const_mul Mψ
    have hd2 : Integrable (fun w : ℝ × ℝ =>
        Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) w.2 *
          (Mψ * ((Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) +
            |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))))) := by
      have h2 : Integrable (fun y : ℝ => Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) y) :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
      rw [Measure.volume_eq_prod]
      exact (hd1.mul_prod h2).congr (Eventually.of_forall fun w => mul_comm _ _)
    refine hd2.mono' ?_ (Eventually.of_forall fun w => ?_)
    · have hSband_meas : MeasurableSet Sband :=
        (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
      have hpos_on : ∀ w ∈ Sband, 0 < (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 := fun w hw => by
        have hsep : δ ≤ |z.2 - w.2| := by
          have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1]
        have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
        nlinarith [sq_nonneg (z.1 - w.1)]
      have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) Sband :=
        ((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2) |>.continuousOn
      have hK_c : ContinuousOn (fun w : ℝ × ℝ => bsK (z - w)) Sband := by
        dsimp only [bsK, bsK1, bsK2, Prod.fst_sub, Prod.snd_sub]
        exact ContinuousOn.prodMk
          ((continuous_const.sub continuous_snd).continuousOn.div
            ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
            fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne')
          (((continuous_const.sub continuous_fst).continuousOn.div
            ((continuousOn_const (c := 2 * π)).mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne'))
            fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) (rpow_pos_of_pos (hpos_on w hw) _).ne').neg)
      have heq : (fun w => ψ w • bsK (z - w)) = Set.indicator Sband (fun w => ψ w • bsK (z - w)) := by
        funext w; by_cases hw : w ∈ Sband
        · simp [hw]
        · simp [hw, hψ_zero_off w hw]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr ((hψ_cont.continuousOn.smul hK_c).aestronglyMeasurable hSband_meas)
    · by_cases hw : w ∈ Sband
      · rw [Set.indicator_of_mem (abs_le.mp hw.2), one_mul, norm_smul, Real.norm_eq_abs]
        have hsep : δ ≤ |z.2 - w.2| := by
          have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1]
        have hden3 : ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) ≤
            ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ^ (3 / 2 : ℝ) :=
          rpow_le_rpow (by positivity) (by
            have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
            linarith) (by norm_num)
        have hz2w2 : |z.2 - w.2| ≤ Rband + δ := by
          have := abs_sub_le z.2 0 w.2; simp only [sub_zero, zero_sub, abs_neg] at this; linarith [hw.2]
        have hK1_le : |bsK1 (z - w)| ≤ (Rband + δ) / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
          simp only [bsK1, Prod.fst_sub, Prod.snd_sub]
          rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
          exact div_le_div₀ (by positivity) hz2w2
            (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
            (mul_le_mul_of_nonneg_left hden3 (by positivity))
        have hK2_le : |bsK2 (z - w)| ≤ |z.1 - w.1| / (2 * π * ((z.1 - w.1) ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
          simp only [bsK2, Prod.fst_sub, Prod.snd_sub]
          rw [abs_neg, abs_div, abs_of_nonneg (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _))]
          exact div_le_div₀ (abs_nonneg _) le_rfl
            (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
            (mul_le_mul_of_nonneg_left hden3 (by positivity))
        refine mul_le_mul (hψ_bdd w) ?_ (norm_nonneg _) hMψ
        rw [Prod.norm_def]; simp only [bsK, Real.norm_eq_abs]
        exact max_le (hK1_le.trans (le_add_of_nonneg_right (by positivity)))
          (hK2_le.trans (le_add_of_nonneg_left (by positivity)))
      · rw [hψ_zero_off w hw, zero_smul, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
  -- Pointwise norm bound on `L z w` for `z ∈ ball 0 (δ / 2)`
  have hL_bound : ∀ (w : ℝ × ℝ), ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (δ / 2),
      ‖L z w‖ ≤ Set.indicator (Icc (-Rband) Rband) (fun _ => (1 : ℝ)) w.2 *
        (Mψ * (6 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) := by
    intro w z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    have hz1 : |z.1| < δ / 2 := by simpa [Real.dist_eq] using hz.1
    have hz2 : |z.2| < δ / 2 := by simpa [Real.dist_eq] using hz.2
    by_cases hw : w ∈ Sband
    · rw [Set.indicator_of_mem (abs_le.mp hw.2), one_mul]
      simp only [L, hw, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      set u : ℝ × ℝ := z - w
      have hsep2 : δ ≤ |u.2| := by
        have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this
        dsimp only [u, δ, Prod.snd_sub] at *; linarith [hw.1, hz2]
      have hsep1 : max (|w.1| - δ / 2) 0 ≤ |u.1| := by
        apply max_le _ (abs_nonneg _)
        have := abs_sub_abs_le_abs_sub w.1 z.1; rw [abs_sub_comm] at this
        dsimp only [u, Prod.fst_sub] at *; linarith [hz1]
      have hr2_ge : (max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
        have h1 : (max (|w.1| - δ / 2) 0) ^ 2 ≤ u.1 ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (le_max_right _ _) hsep1 2
        have h2 : δ ^ 2 ≤ u.2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep2 2
        linarith
      have hr2_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_lt_of_le (by positivity) hr2_ge
      have hentry : ∀ a : ℝ, |a| ≤ 3 * (u.1 ^ 2 + u.2 ^ 2) →
          |a / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))| ≤
            (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
        intro a ha
        rw [abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
        have h5 : (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ) = (u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ) := by
          conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num]
          rw [rpow_add hr2_pos, rpow_one]
        have h3 : (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) ≤
            ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
          rpow_le_rpow_of_nonpos (by positivity) hr2_ge (by norm_num)
        calc |a| / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))
            ≤ (3 * (u.1 ^ 2 + u.2 ^ 2)) / (2 * π * ((u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ))) := by
              rw [h5]; exact div_le_div₀ (by positivity) ha (by positivity) le_rfl
          _ = (3 / (2 * π)) * (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) := by
              rw [rpow_neg hr2_pos.le]; field_simp
          _ ≤ (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      have h11 : |d1K1 u| ≤ (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
        unfold d1K1; rw [abs_neg]
        exact hentry (3 * u.1 * u.2) (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          nlinarith [sq_nonneg (|u.1| - |u.2|), sq_abs u.1, sq_abs u.2])
      have h21 : |d2K1 u| ≤ (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
        hentry (u.1 ^ 2 - 2 * u.2 ^ 2) (by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      have h12 : |d1K2 u| ≤ (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
        hentry (2 * u.1 ^ 2 - u.2 ^ 2) (by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      have h22 : |d2K2 u| ≤ (3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
        hentry (3 * u.1 * u.2) (by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          nlinarith [sq_nonneg (|u.1| - |u.2|), sq_abs u.1, sq_abs u.2])
      have hprod_le : ‖ContinuousLinearMap.prod
            ((d1K1 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 u) • ContinuousLinearMap.snd ℝ ℝ ℝ)
            ((d1K2 u) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 u) • ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤
          (6 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
        have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
        rw [Prod.norm_def]
        simp only [ContinuousLinearMap.prod_apply, add_apply,
          smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
        apply max_le
        · calc |d1K1 u * v.1 + d2K1 u * v.2| ≤ |d1K1 u| * |v.1| + |d2K1 u| * |v.2| := by
                simpa [abs_mul] using abs_add_le (d1K1 u * v.1) (d2K1 u * v.2)
            _ ≤ ((3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * ‖v‖ +
                ((3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * ‖v‖ :=
              add_le_add (mul_le_mul h11 hv1 (abs_nonneg _) (by positivity))
                (mul_le_mul h21 hv2 (abs_nonneg _) (by positivity))
            _ = _ := by ring
        · calc |d1K2 u * v.1 + d2K2 u * v.2| ≤ |d1K2 u| * |v.1| + |d2K2 u| * |v.2| := by
                simpa [abs_mul] using abs_add_le (d1K2 u * v.1) (d2K2 u * v.2)
            _ ≤ ((3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * ‖v‖ +
                ((3 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * ‖v‖ :=
              add_le_add (mul_le_mul h12 hv1 (abs_nonneg _) (by positivity))
                (mul_le_mul h22 hv2 (abs_nonneg _) (by positivity))
            _ = _ := by ring
      calc |ψ w| * ‖ContinuousLinearMap.prod _ _‖
          ≤ Mψ * ((6 / (2 * π)) * ((max (|w.1| - δ / 2) 0) ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul (hψ_bdd w) hprod_le (norm_nonneg _) hMψ
        _ = _ := by ring
    · simp only [L, hw, ↓reduceIte, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
  have hL0_meas : AEStronglyMeasurable (L 0) := by
    have hSband_meas : MeasurableSet Sband :=
      (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
    have hpos_on : ∀ w ∈ Sband, 0 < (-w.1) ^ 2 + (-w.2) ^ 2 := fun w hw => by
      have : (P.lo / 2) ^ 2 ≤ (-w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hw.1 2
      nlinarith [sq_nonneg (-w.1)]
    have hnorm_c : ContinuousOn (fun w : ℝ × ℝ => (-w.1) ^ 2 + (-w.2) ^ 2) Sband :=
      ((continuous_fst.neg.pow 2).add (continuous_snd.neg.pow 2)).continuousOn
    have hden_c : ContinuousOn (fun w : ℝ × ℝ => 2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ)) Sband :=
      continuousOn_const.mul (hnorm_c.rpow_const fun w hw => Or.inl (hpos_on w hw).ne')
    have hden_ne : ∀ w ∈ Sband, 2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ) ≠ 0 :=
      fun w hw => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on w hw) _).ne'
    have hc11 : ContinuousOn (fun w : ℝ × ℝ => d1K1 (0 - w)) Sband := by
      have heq : (fun w : ℝ × ℝ => d1K1 (0 - w)) = fun w => -(3 * (-w.1) * (-w.2) / (2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ))) := by
        funext w; simp [d1K1]
      rw [heq]
      exact (((continuous_const.mul continuous_fst.neg).mul continuous_snd.neg).continuousOn.div hden_c hden_ne).neg
    have hc21 : ContinuousOn (fun w : ℝ × ℝ => d2K1 (0 - w)) Sband := by
      have heq : (fun w : ℝ × ℝ => d2K1 (0 - w)) = fun w => ((-w.1) ^ 2 - 2 * (-w.2) ^ 2) / (2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ)) := by
        funext w; simp [d2K1]
      rw [heq]
      exact ((continuous_fst.neg.pow 2).sub (continuous_const.mul (continuous_snd.neg.pow 2))).continuousOn.div hden_c hden_ne
    have hc12 : ContinuousOn (fun w : ℝ × ℝ => d1K2 (0 - w)) Sband := by
      have heq : (fun w : ℝ × ℝ => d1K2 (0 - w)) = fun w => (2 * (-w.1) ^ 2 - (-w.2) ^ 2) / (2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ)) := by
        funext w; simp [d1K2]
      rw [heq]
      exact ((continuous_const.mul (continuous_fst.neg.pow 2)).sub (continuous_snd.neg.pow 2)).continuousOn.div hden_c hden_ne
    have hc22 : ContinuousOn (fun w : ℝ × ℝ => d2K2 (0 - w)) Sband := by
      have heq : (fun w : ℝ × ℝ => d2K2 (0 - w)) = fun w => 3 * (-w.1) * (-w.2) / (2 * π * ((-w.1) ^ 2 + (-w.2) ^ 2) ^ (5 / 2 : ℝ)) := by
        funext w; simp [d2K2]
      rw [heq]
      exact ((continuous_const.mul continuous_fst.neg).mul continuous_snd.neg).continuousOn.div hden_c hden_ne
    let e11 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let e12 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let e21 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let e22 : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hprod_eq : (fun w : ℝ × ℝ =>
        ψ w • ContinuousLinearMap.prod
          ((d1K1 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((d1K2 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        fun w => ψ w • (d1K1 (0 - w) • e11 + d2K1 (0 - w) • e12 + (d1K2 (0 - w) • e21 + d2K2 (0 - w) • e22)) := by
      funext w; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [e11, e12, e21, e22] <;> ring
    have hprod_c : ContinuousOn (fun w : ℝ × ℝ =>
        ψ w • ContinuousLinearMap.prod
          ((d1K1 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((d1K2 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) Sband := by
      rw [hprod_eq]
      exact hψ_cont.continuousOn.smul
        (((hc11.smul continuousOn_const).add (hc21.smul continuousOn_const)).add
          ((hc12.smul continuousOn_const).add (hc22.smul continuousOn_const)))
    have heq : L 0 = Set.indicator Sband (fun w : ℝ × ℝ =>
        ψ w • ContinuousLinearMap.prod
          ((d1K1 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K1 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((d1K2 (0 - w)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (d2K2 (0 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      funext w; dsimp only [L]; by_cases h : w ∈ Sband <;> simp [h]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hprod_c.aestronglyMeasurable hSband_meas)
  have hL0_int : Integrable (L 0) :=
    hdom_2d.mono' hL0_meas (Eventually.of_forall fun w => hL_bound w 0 (Metric.mem_ball_self (by positivity)))
  have hmain : HasFDerivAt (Vψ ψ) (∫ w : ℝ × ℝ, L 0 w) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds (0 : ℝ × ℝ) (by positivity : 0 < δ / 2))
      ?_ (hV_int 0 (Metric.mem_ball_self (by positivity))) hL0_meas (Eventually.of_forall hL_bound) hdom_2d ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (by positivity : 0 < δ / 2)] with z hz
      exact (hV_int z hz).aestronglyMeasurable
    · refine Eventually.of_forall fun w z hz => ?_
      by_cases hw : w ∈ Sband
      · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
        have hz2 : |z.2| < δ / 2 := by simpa [Real.dist_eq] using hz.2
        have hsep : δ ≤ |z.2 - w.2| := by
          have := abs_sub_abs_le_abs_sub w.2 z.2; rw [abs_sub_comm] at this; dsimp only [δ] at *; linarith [hw.1]
        have hne : (z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2 ≠ 0 := by
          have : δ ^ 2 ≤ (z.2 - w.2) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hsep 2
          nlinarith [sq_nonneg (z.1 - w.1)]
        have h1 := (hasFDerivAt_bsK hne).comp z ((hasFDerivAt_id z).sub_const w)
        have h2 := h1.const_smul (ψ w)
        simp only [L, hw, ↓reduceIte]
        refine h2.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => by ext <;> simp)
      · simp only [L, hw, ↓reduceIte, hψ_zero_off w hw, zero_smul]
        exact hasFDerivAt_const (0 : ℝ × ℝ) z
  -- Identify `∫ w, L 0 w` with the explicit matrix CLM
  convert hmain using 1
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; ext
  · simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hL0_int (a, b)]
    have hf_int : Integrable (fun w : ℝ × ℝ => L 0 w (a, b)) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (a, b)).integrable_comp hL0_int
    rw [show (∫ w : ℝ × ℝ, L 0 w (a, b)).1 = ∫ w : ℝ × ℝ, (L 0 w (a, b)).1 from
      (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hf_int |>.symm]
    have h1_int : Integrable (fun w : ℝ × ℝ => ψ w * d1K1 (-w)) := by
      have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).integrable_comp hL0_int)
      refine h.congr (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Sband
      · simp [L, hw]
      · simp [L, hw, hψ_zero_off w hw]
    have h2_int : Integrable (fun w : ℝ × ℝ => ψ w * d2K1 (-w)) := by
      have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).integrable_comp hL0_int)
      refine h.congr (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Sband
      · simp [L, hw]
      · simp [L, hw, hψ_zero_off w hw]
    rw [← integral_mul_const a, ← integral_mul_const b,
      ← integral_add (h1_int.mul_const a) (h2_int.mul_const b)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Sband
    · simp [L, hw]; ring
    · simp [L, hw, hψ_zero_off w hw]
  · simp only [ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hL0_int (a, b)]
    have hf_int : Integrable (fun w : ℝ × ℝ => L 0 w (a, b)) :=
      (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (a, b)).integrable_comp hL0_int
    rw [show (∫ w : ℝ × ℝ, L 0 w (a, b)).2 = ∫ w : ℝ × ℝ, (L 0 w (a, b)).2 from
      (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hf_int |>.symm]
    have h1_int : Integrable (fun w : ℝ × ℝ => ψ w * d1K2 (-w)) := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0)).integrable_comp hL0_int)
      refine h.congr (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Sband
      · simp [L, hw]
      · simp [L, hw, hψ_zero_off w hw]
    have h2_int : Integrable (fun w : ℝ × ℝ => ψ w * d2K2 (-w)) := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1)).integrable_comp hL0_int)
      refine h.congr (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Sband
      · simp [L, hw]
      · simp [L, hw, hψ_zero_off w hw]
    rw [← integral_mul_const a, ← integral_mul_const b,
      ← integral_add (h1_int.mul_const a) (h2_int.mul_const b)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Sband
    · simp [L, hw]; ring
    · simp [L, hw, hψ_zero_off w hw]

/-! ### Part 3: Exact `X`-integrals of `d1K2 (-X, -y)` against `cos(lam X)` and `sin(lam X)` -/

lemma integral_d1K2_mul_neg_cos {lam y : ℝ} (hlam : 0 < lam) (hy : y ≠ 0) :
    ∫ X : ℝ, d1K2 (-X, -y) * (-cos (lam * X)) = lam ^ 2 * gker lam y := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  -- Rewrite RHS via `WaveCosine.integral_sin_mul_id_div_rpow_three_halves`
  have hbase := WaveCosine.integral_sin_mul_id_div_rpow_three_halves hlam hy
  -- Integrate by parts on `ℝ`: `u(X) = -cos(lam X) / lam`, `v(X) = X / (X² + y²)^{3/2}`
  let u : ℝ → ℝ := fun X => -cos (lam * X) / lam
  let u' : ℝ → ℝ := fun X => sin (lam * X)
  let v : ℝ → ℝ := fun X => X / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)
  let v' : ℝ → ℝ := fun X => -(2 * X ^ 2 - y ^ 2) / (X ^ 2 + y ^ 2) ^ (5 / 2 : ℝ)
  have hu_deriv : ∀ X : ℝ, HasDerivAt u (u' X) X := fun X => by
    have h1 : HasDerivAt (fun t => cos (lam * t)) (-sin (lam * X) * lam) X := by
      have h := (Real.hasDerivAt_cos (lam * X)).comp X ((hasDerivAt_id X).const_mul lam)
      simpa [Function.comp_def] using h
    have h2 := (h1.neg).div_const lam
    convert h2 using 1; dsimp only [u']; field_simp
  have hv_deriv : ∀ X : ℝ, HasDerivAt v (v' X) X := fun X => by
    have hp : 0 < X ^ 2 + y ^ 2 := by positivity
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * X) X := by
      simpa using (hasDerivAt_pow 2 X).add_const (y ^ 2)
    have hr : HasDerivAt (fun t : ℝ => (t ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ) - 1) * (2 * X)) X := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using hsq.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hp.ne')
    have hv_eq : v = fun t : ℝ => t * (t ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := funext fun t => by
      dsimp only [v]; rw [rpow_neg (by positivity)]; ring
    rw [hv_eq]
    refine ((hasDerivAt_id X).mul hr).congr_deriv ?_
    dsimp only [v', id_eq]
    have hsplit : (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) =
        (X ^ 2 + y ^ 2) * (X ^ 2 + y ^ 2) ^ (-(5 / 2 : ℝ)) := by
      conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num]
      rw [rpow_add hp, rpow_one]
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hsplit, rpow_neg hp.le, div_eq_mul_inv]
    ring
  have hdom_v : Integrable (fun X : ℝ => |X| / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) := by
    simpa [sq_abs] using integrable_abs_div_rpow_three_halves (abs_pos.mpr hy)
  have hdom_v' : Integrable (fun X : ℝ => (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) := by
    simpa [sq_abs] using integrable_inv_rpow_three_halves (abs_pos.mpr hy)
  have hu'v_int : Integrable (fun X : ℝ => u' X * v X) := by
    refine hdom_v.mono' ?_ (Eventually.of_forall fun X => ?_)
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (continuous_id.div (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
          fun X => (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg X) hy2) _).ne')).aestronglyMeasurable
    · dsimp only [u', v]
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg X) hy2) _)]
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans (by rw [one_mul])
  have huv'_int : Integrable (fun X : ℝ => u X * v' X) := by
    refine (hdom_v'.const_mul (2 / lam)).mono' ?_ (Eventually.of_forall fun X => ?_)
    · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const lam).mul
        (((continuous_const.mul (continuous_pow 2)).sub continuous_const).neg.div
          (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
          fun X => (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg X) hy2) _).ne')).aestronglyMeasurable
    · dsimp only [u, v']
      have hp : 0 < X ^ 2 + y ^ 2 := by positivity
      have h5 : (X ^ 2 + y ^ 2) ^ (5 / 2 : ℝ) = (X ^ 2 + y ^ 2) * (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
        conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num]; rw [rpow_add hp, rpow_one]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hlam, abs_div, abs_neg,
        abs_of_pos (rpow_pos_of_pos hp _)]
      have hnum : |2 * X ^ 2 - y ^ 2| ≤ 2 * (X ^ 2 + y ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg X, sq_nonneg y]
      have hu_le : |cos (lam * X)| / lam ≤ 1 / lam := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hlam.le
      have hv'_le : |2 * X ^ 2 - y ^ 2| / (X ^ 2 + y ^ 2) ^ (5 / 2 : ℝ) ≤ 2 * (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [h5, rpow_neg hp.le]
        calc |2 * X ^ 2 - y ^ 2| / ((X ^ 2 + y ^ 2) * (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ))
            ≤ (2 * (X ^ 2 + y ^ 2)) / ((X ^ 2 + y ^ 2) * (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 2 * ((X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by field_simp
      calc |cos (lam * X)| / lam * (|2 * X ^ 2 - y ^ 2| / (X ^ 2 + y ^ 2) ^ (5 / 2 : ℝ))
          ≤ (1 / lam) * (2 * (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul hu_le hv'_le (by positivity) (by positivity)
        _ = (2 / lam) * (X ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
  have huv_int : Integrable (fun X : ℝ => u X * v X) := by
    refine (hdom_v.const_mul lam⁻¹).mono' ?_ (Eventually.of_forall fun X => ?_)
    · exact (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const lam).mul
        (continuous_id.div (((continuous_pow 2).add continuous_const).rpow_const fun _ => Or.inr (by norm_num))
          fun X => (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg X) hy2) _).ne')).aestronglyMeasurable
    · dsimp only [u, v]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hlam, abs_div,
        abs_of_pos (rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg X) hy2) _),
        div_eq_inv_mul]
      calc lam⁻¹ * |cos (lam * X)| * (|X| / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ))
          ≤ lam⁻¹ * 1 * (|X| / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) (by positivity)
        _ = lam⁻¹ * (|X| / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) := by rw [mul_one]
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun X _ => hu_deriv X) (fun X _ => hv_deriv X) huv'_int hu'v_int huv_int
  -- `hIBP : ∫ u * v' = - ∫ u' * v`
  have h1 : ∫ X : ℝ, sin (lam * X) * X / (X ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) =
      ∫ X : ℝ, u' X * v X := integral_congr_ae (Eventually.of_forall fun X => by dsimp only [u', v]; ring)
  have h2 : ∫ X : ℝ, d1K2 (-X, -y) * (-cos (lam * X)) =
      -(lam / (2 * π)) * ∫ X : ℝ, u X * v' X := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    dsimp only [d1K2, u, v']
    rw [neg_sq, neg_sq]
    field_simp
  rw [h2, hIBP, ← h1, ← hbase]
  field_simp

lemma integral_d1K2_mul_sin {lam y : ℝ} :
    ∫ X : ℝ, d1K2 (-X, -y) * sin (lam * X) = 0 := by
  have hodd : ∀ X : ℝ, d1K2 (-(-X), -y) * sin (lam * (-X)) = -(d1K2 (-X, -y) * sin (lam * X)) := fun X => by
    dsimp only [d1K2]; rw [neg_neg, neg_sq, mul_neg, Real.sin_neg]; ring
  have hneg := MeasureTheory.integral_neg_eq_self (fun X : ℝ => d1K2 (-X, -y) * sin (lam * X)) volume
  have heq : ∫ X : ℝ, d1K2 (-(-X), -y) * sin (lam * (-X)) =
      -(∫ X : ℝ, d1K2 (-X, -y) * sin (lam * X)) := by
    simp_rw [hodd]; exact integral_neg _
  linarith

/-! ### Part 4: Main theorem `saddle_sign_core` -/

private lemma abs_dK_le_three_div {u : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hu2 : δ ≤ |u.2|) :
    |d1K1 u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) ∧
    |d2K1 u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) ∧
    |d1K2 u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) ∧
    |d2K2 u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  have hr2_ge : u.1 ^ 2 + δ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
    have : δ ^ 2 ≤ u.2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hu2 2
    linarith
  have hr2_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_lt_of_le (by positivity) hr2_ge
  have hentry : ∀ a : ℝ, |a| ≤ 3 * (u.1 ^ 2 + u.2 ^ 2) →
      |a / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))| ≤
        (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := fun a ha => by
    rw [abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hr2_pos _))]
    have h5 : (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ) = (u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num]; rw [rpow_add hr2_pos, rpow_one]
    have h3 : (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hr2_ge (by norm_num)
    calc |a| / (2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ))
        ≤ (3 * (u.1 ^ 2 + u.2 ^ 2)) / (2 * π * ((u.1 ^ 2 + u.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) ^ (3 / 2 : ℝ))) := by
          rw [h5]; exact div_le_div₀ (by positivity) ha (by positivity) le_rfl
      _ = (3 / (2 * π)) * (u.1 ^ 2 + u.2 ^ 2) ^ (-(3 / 2 : ℝ)) := by rw [rpow_neg hr2_pos.le]; field_simp
      _ ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold d1K1; rw [abs_neg]
    exact hentry (3 * u.1 * u.2) (by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [sq_nonneg (|u.1| - |u.2|), sq_abs u.1, sq_abs u.2])
  · exact hentry (u.1 ^ 2 - 2 * u.2 ^ 2) (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  · exact hentry (2 * u.1 ^ 2 - u.2 ^ 2) (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2])
  · exact hentry (3 * u.1 * u.2) (by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [sq_nonneg (|u.1| - |u.2|), sq_abs u.1, sq_abs u.2])

private lemma abs_d1K2_sub_le {X y s δ : ℝ} (hδ : 0 < δ) (hseg : ∀ t ∈ uIcc y s, δ ≤ |t|) :
    |d1K2 (-X, -s) - d1K2 (-X, -y)| ≤
      (12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * |s - y| := by
  -- MVT on `t ↦ d1K2 (-X, -t) = (2 X² - t²) / (2π (X² + t²)^{5/2})`
  let g : ℝ → ℝ := fun t => (2 * X ^ 2 - t ^ 2) / (2 * π * (X ^ 2 + t ^ 2) ^ (5 / 2 : ℝ))
  let g' : ℝ → ℝ := fun t => (t * (3 * t ^ 2 - 12 * X ^ 2)) / (2 * π * (X ^ 2 + t ^ 2) ^ (7 / 2 : ℝ))
  have hdg : ∀ t ∈ uIcc y s, HasDerivAt g (g' t) t := fun t ht => by
    have ht_ge : δ ≤ |t| := hseg t ht
    have hp : 0 < X ^ 2 + t ^ 2 := by
      have : δ ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le ht_ge 2
      nlinarith [sq_nonneg X]
    have hnum : HasDerivAt (fun r : ℝ => 2 * X ^ 2 - r ^ 2) (-(2 * t)) t := by
      have h := (hasDerivAt_const t (2 * X ^ 2)).sub (hasDerivAt_pow 2 t)
      have heq : (fun r : ℝ => 2 * X ^ 2 - r ^ 2) = (fun _ => 2 * X ^ 2) - fun r => r ^ 2 := rfl
      rw [heq]; convert h using 1; ring
    have hsq : HasDerivAt (fun r : ℝ => X ^ 2 + r ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (X ^ 2)).add (hasDerivAt_pow 2 t)
      have heq : (fun r : ℝ => X ^ 2 + r ^ 2) = (fun _ => X ^ 2) + fun r => r ^ 2 := rfl
      rw [heq]; convert h using 1; ring
    have hr : HasDerivAt (fun r : ℝ => (X ^ 2 + r ^ 2) ^ (-(5 / 2 : ℝ)))
        (-(5 / 2 : ℝ) * (X ^ 2 + t ^ 2) ^ (-(5 / 2 : ℝ) - 1) * (2 * t)) t := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using hsq.rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hp.ne')
    have hg_eq : g = fun r : ℝ => (2 * π)⁻¹ * ((2 * X ^ 2 - r ^ 2) * (X ^ 2 + r ^ 2) ^ (-(5 / 2 : ℝ))) := by
      funext r; dsimp only [g]; rw [rpow_neg (by positivity)]; ring
    rw [hg_eq]
    convert (hnum.mul hr).const_mul (2 * π)⁻¹ using 1
    dsimp only [g']
    have hsplit : (X ^ 2 + t ^ 2) ^ (-(5 / 2 : ℝ)) =
        (X ^ 2 + t ^ 2) * (X ^ 2 + t ^ 2) ^ (-(7 / 2 : ℝ)) := by
      conv_lhs => rw [show -(5 / 2 : ℝ) = 1 + -(7 / 2 : ℝ) by norm_num]; rw [rpow_add hp, rpow_one]
    rw [show -(5 / 2 : ℝ) - 1 = -(7 / 2 : ℝ) by norm_num, hsplit, rpow_neg hp.le]
    ring
  have hg'_bdd : ∀ t ∈ uIcc y s, ‖g' t‖ ≤ (12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) := fun t ht => by
    have ht_ge : δ ≤ |t| := hseg t ht
    have hr2_ge : X ^ 2 + δ ^ 2 ≤ X ^ 2 + t ^ 2 := by
      have : δ ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le ht_ge 2
      linarith
    have hp : 0 < X ^ 2 + t ^ 2 := lt_of_lt_of_le (by positivity) hr2_ge
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by positivity) (rpow_pos_of_pos hp _))]
    have hnum1 : |t| ≤ (X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg X])
    have hnum2 : |3 * t ^ 2 - 12 * X ^ 2| ≤ 12 * (X ^ 2 + t ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg X, sq_nonneg t]
    have h7 : (X ^ 2 + t ^ 2) ^ (7 / 2 : ℝ) =
        (X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * (X ^ 2 + t ^ 2) * (X ^ 2 + t ^ 2) ^ (2 : ℝ) := by
      have h1 : (X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * (X ^ 2 + t ^ 2) = (X ^ 2 + t ^ 2) ^ (3 / 2 : ℝ) := by
        conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]; rw [rpow_add hp, rpow_one]
      rw [h1, ← rpow_add hp]; norm_num
    have hpow2 : (X ^ 2 + t ^ 2) ^ (-(2 : ℝ)) ≤ (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hr2_ge (by norm_num)
    calc |t * (3 * t ^ 2 - 12 * X ^ 2)| / (2 * π * (X ^ 2 + t ^ 2) ^ (7 / 2 : ℝ))
        = (|t| * |3 * t ^ 2 - 12 * X ^ 2|) / (2 * π * ((X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * (X ^ 2 + t ^ 2) * (X ^ 2 + t ^ 2) ^ (2 : ℝ))) := by
          rw [abs_mul, h7]
      _ ≤ ((X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * (12 * (X ^ 2 + t ^ 2))) /
            (2 * π * ((X ^ 2 + t ^ 2) ^ (1 / 2 : ℝ) * (X ^ 2 + t ^ 2) * (X ^ 2 + t ^ 2) ^ (2 : ℝ))) :=
          div_le_div_of_nonneg_right (mul_le_mul hnum1 hnum2 (abs_nonneg _) (by positivity)) (by positivity)
      _ = (12 / (2 * π)) * (X ^ 2 + t ^ 2) ^ (-(2 : ℝ)) := by
          rw [rpow_neg hp.le]; field_simp
      _ ≤ (12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdg t ht).hasDerivWithinAt) hg'_bdd (convex_uIcc y s) left_mem_uIcc right_mem_uIcc
  have hg_eq : ∀ t : ℝ, g t = d1K2 (-X, -t) := fun t => by dsimp only [g, d1K2]; rw [neg_sq, neg_sq]
  simpa only [hg_eq, Real.norm_eq_abs] using hmv

private lemma integrable_inv_sq_sq {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun X : ℝ => (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ))) := by
  have h1 : Integrable (fun X : ℝ => (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
    integrable_inv_rpow_three_halves hδ
  refine (h1.const_mul δ⁻¹).mono' ?_ (Eventually.of_forall fun X => ?_)
  · exact (((continuous_pow 2).add continuous_const).rpow_const
      fun X => Or.inl (show X ^ 2 + δ ^ 2 ≠ 0 by positivity)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _)]
    have hp : 0 < X ^ 2 + δ ^ 2 := by positivity
    have hsplit : (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) =
        (X ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← rpow_add hp]; norm_num
    have hhalf : (X ^ 2 + δ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ δ⁻¹ := by
      rw [rpow_neg hp.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ hδ (by
        calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
          _ ≤ √(X ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg X]))
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hhalf (rpow_nonneg hp.le _)

set_option maxHeartbeats 800000 in
/-- Core proof of **`SQG.saddle_sign`** (`(e:saddlesign)`, `sqg.tex` lines 1523–1527). -/
theorem saddle_sign_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C' r₁ L₀ : ℝ, 0 < r₁ ∧ ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv → S.lamC / 2 ≤ lamf → lamf < S.lamC →
      ∀ r : ℝ, 0 ≤ r → r ≤ r₁ →
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r *
            (-(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
                (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
              Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
                (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2)))))) 0 1 0 -
            r * lamf ^ 2 * ((L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) 0)| ≤ C' * r ^ 2 ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r *
            (-(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
                (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
              Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
                (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2)))))) 0 0 1 -
            deriv S.U 0| ≤ C' * r ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r *
            (-(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
                (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
              Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
                (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2)))))) 0 0 0| ≤ C' * r ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r *
            (-(Real.cos a.1 * ((L ^ 12)⁻¹ * (S.Gev lamf (fun t => S.P.φ t * q t) |a.2| * S.U a.2 -
                (L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|)) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2))) +
              Real.sin a.1 * ((L ^ 12)⁻¹ * (Real.sign a.2 * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| * S.U a.2 +
                (L ^ 12)⁻¹ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|) /
                (S.U a.2 ^ 2 + ((L ^ 12)⁻¹) ^ 2)))))) 0 1 1| ≤ C' * r := by
  have hP : S.P.IsStrip := hS.strip
  have hlo : 0 < S.P.lo := hP.lo_pos
  have hlt : S.P.lo < S.P.hi := hP.lo_lt_hi
  have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := WaveCosine.profile_E_eq_union hlo
  -- Uniform `C²` bound on `Z₁` from `Z1_bounds_strip_core hS 2`
  obtain ⟨C2_0, L₀, hZ1_bdd⟩ := WaveZ1.Z1_bounds_strip_core hS 2
  set C2 : ℝ := max C2_0 1
  have hC2 : 0 < C2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Uniform bound on `|P.p|`
  obtain ⟨Mp0, _, hMp0⟩ := strip_p_bounded hP
  set Mp : ℝ := max Mp0 1
  have hMp : 0 < Mp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Smoothness of `stripU S.P` near `0` (hence `HasDerivAt (stripU S.P) (deriv S.U 0) 0`)
  obtain ⟨U_ext, _, _, _, _, _, _, hU_cd, _, hU_eq_ext⟩ := WaveZ1.stripP_and_U_smooth hP 2
  have hstripU_diff0 : DifferentiableAt ℝ (stripU S.P) 0 := by
    have hev : stripU S.P =ᶠ[𝓝 (0 : ℝ)] U_ext := by
      filter_upwards [Icc_mem_nhds (show -(S.P.hi + 1) < (0 : ℝ) by linarith) (show (0 : ℝ) < S.P.hi + 1 by linarith)] with y hy
      exact (hU_eq_ext y hy).symm
    exact (hU_cd.differentiable (by norm_num) 0).congr_of_eventuallyEq hev
  -- Uniform constants for `r₁` and `C'`
  set δ : ℝ := S.P.lo / 4
  have hδ_eq : δ = S.P.lo / 4 := rfl
  have hδ : 0 < δ := by positivity
  set M : ℝ := S.P.hi + S.P.lo
  have hM : S.P.hi + S.P.lo ≤ M := le_rfl
  set r₁ : ℝ := min (S.P.lo / (4 * C2)) (1 / (4 * C2))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  set I3 : ℝ := ∫ X : ℝ, (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))
  set I4 : ℝ := ∫ X : ℝ, (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ))
  have hI3_nn : 0 ≤ I3 := integral_nonneg fun _ => rpow_nonneg (by positivity) _
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ => rpow_nonneg (by positivity) _
  set volE : ℝ := 2 * (S.P.hi - S.P.lo)
  have hvolE : 0 < volE := by dsimp only [volE]; linarith
  set C_lin : ℝ := volE * Mp * C2 * (3 / (2 * π)) * I3
  set C_quad : ℝ := volE * Mp * C2 ^ 2 * (12 / (2 * π)) * I4
  set C' : ℝ := max C_lin C_quad
  refine ⟨C', r₁, L₀, hr₁, fun L lamf q Pv hL hcrit hnear hlt_lam r hr0 hrr₁ => ?_⟩
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ0 : 0 < μ := hcrit.z_pos
  have hlam0 : 0 < lamf := by
    by_cases hlc : 0 < S.lamC
    · linarith
    · exfalso; linarith
  let Fre : ℝ → ℝ := fun y =>
    μ * (S.Gev lamf (fun t => S.P.φ t * q t) |y| * S.U y -
      μ * (Real.sign y * S.God lamf (fun t => S.P.φ t * Pv t) |y|)) / (S.U y ^ 2 + μ ^ 2)
  let Fim : ℝ → ℝ := fun y =>
    μ * (Real.sign y * S.God lamf (fun t => S.P.φ t * Pv t) |y| * S.U y +
      μ * S.Gev lamf (fun t => S.P.φ t * q t) |y|) / (S.U y ^ 2 + μ ^ 2)
  let Z₁ : ℝ × ℝ → ℝ := fun a => -(Real.cos a.1 * Fre a.2) + Real.sin a.1 * Fim a.2
  let Z : ℝ × ℝ → ℝ := fun a => r * Z₁ a
  have hCm : CmLe S.P 2 Z₁ C2_0 := hZ1_bdd L lamf q Pv hL hcrit hnear hlt_lam
  -- Bounds on `Z₁` and its `y`-Lipschitz constant on `ℝ × P.E`
  have hZ1_abs : ∀ a : ℝ × ℝ, a.2 ∈ S.P.E → |Z₁ a| ≤ C2 := fun a ha => by
    have h0 := hCm.2 0 (Nat.zero_le 2) a ⟨mem_univ _, ha⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans (le_max_left _ _)
  have hZ1_lip_y : ∀ x : ℝ, ∀ y ∈ S.P.E, ∀ y' ∈ S.P.E, 0 < y * y' →
      |Z₁ (x, y) - Z₁ (x, y')| ≤ C2 * |y - y'| := by
    intro x y hy y' hy' hsign
    have hsub_comp : (y ∈ Icc S.P.lo S.P.hi ∧ y' ∈ Icc S.P.lo S.P.hi) ∨
        (y ∈ Icc (-S.P.hi) (-S.P.lo) ∧ y' ∈ Icc (-S.P.hi) (-S.P.lo)) := by
      rw [hE_eq] at hy hy'
      rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      · exact Or.inr ⟨hy, hy'⟩
      · exfalso
        have h1 : y < 0 := lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hlo)
        have h2 : 0 < y' := lt_of_lt_of_le hlo hy'.1
        nlinarith
      · exfalso
        have h1 : 0 < y := lt_of_lt_of_le hlo hy.1
        have h2 : y' < 0 := lt_of_le_of_lt hy'.2 (neg_lt_zero.mpr hlo)
        nlinarith
      · exact Or.inl ⟨hy, hy'⟩
    have hdiff_on : ∀ (I : Set ℝ), I ⊆ S.P.E → Convex ℝ I → y ∈ I → y' ∈ I →
        |Z₁ (x, y) - Z₁ (x, y')| ≤ C2 * |y - y'| := fun I hIE hIconv hyI hy'I => by
      have hsub : (univ : Set ℝ) ×ˢ I ⊆ (univ : Set ℝ) ×ˢ S.P.E := Set.prod_mono subset_rfl hIE
      have hcd1 : ContDiffOn ℝ 1 Z₁ ((univ : Set ℝ) ×ˢ S.P.E) := hCm.1.of_le (by norm_num)
      have hfd : ∀ p ∈ (univ : Set ℝ) ×ˢ I,
          HasFDerivWithinAt Z₁ (fderivWithin ℝ Z₁ ((univ : Set ℝ) ×ˢ S.P.E) p) ((univ : Set ℝ) ×ˢ I) p := fun p hp =>
        ((hcd1.differentiableOn one_ne_zero p (hsub hp)).hasFDerivWithinAt).mono hsub
      have hUD : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ S.P.E) :=
        uniqueDiffOn_univ.prod fun y hy => by
          rw [hE_eq] at hy
          rcases hy with hy | hy
          · exact (uniqueDiffOn_Icc (show -S.P.hi < -S.P.lo by linarith) y hy).mono
              (subset_union_left.trans_eq hE_eq.symm)
          · exact (uniqueDiffOn_Icc hlt y hy).mono
              (subset_union_right.trans_eq hE_eq.symm)
      have hnorm_fd : ∀ p ∈ (univ : Set ℝ) ×ˢ I,
          ‖fderivWithin ℝ Z₁ ((univ : Set ℝ) ×ˢ S.P.E) p‖ ≤ C2 := fun p hp => by
        have h1 := hCm.2 1 (by norm_num) p (hsub hp)
        rw [norm_iteratedFDerivWithin_one Z₁ (hUD p (hsub hp))] at h1
        exact h1.trans (le_max_left _ _)
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnorm_fd
        (convex_univ.prod hIconv) (Set.mk_mem_prod (mem_univ x) hy'I) (Set.mk_mem_prod (mem_univ x) hyI)
      simpa [Real.norm_eq_abs, Prod.norm_def] using hmv
    rcases hsub_comp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdiff_on (Icc S.P.lo S.P.hi) (fun t ht => by rw [hE_eq]; exact Or.inr ht) (convex_Icc _ _) h1 h2
    · exact hdiff_on (Icc (-S.P.hi) (-S.P.lo)) (fun t ht => by rw [hE_eq]; exact Or.inl ht) (convex_Icc _ _) h1 h2
  have hZ_tight : TightGraph S.P Z := by
    refine ⟨fun x y hy => ?_, fun x y hy y' hy' hsign => ?_, ?_⟩
    · dsimp only [Z]
      rw [abs_mul, abs_of_nonneg hr0]
      have hr_le : r ≤ S.P.lo / (4 * C2) := hrr₁.trans (min_le_left _ _)
      calc r * |Z₁ (x, y)| ≤ (S.P.lo / (4 * C2)) * C2 := mul_le_mul hr_le (hZ1_abs _ hy) (abs_nonneg _) (by positivity)
        _ = S.P.lo / 4 := by field_simp
    · dsimp only [Z]
      rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
      have hr_le : r ≤ 1 / (4 * C2) := hrr₁.trans (min_le_right _ _)
      calc r * |Z₁ (x, y) - Z₁ (x, y')| ≤ (1 / (4 * C2)) * (C2 * |y - y'|) :=
            mul_le_mul hr_le (hZ1_lip_y x y hy y' hy' hsign) (abs_nonneg _) (by positivity)
        _ = |y - y'| / 4 := by field_simp
    · exact continuousOn_const.mul hCm.1.continuousOn
  -- Define `ψ(X, Y) := physScalar S.P lamf Z (X, Y) - S.P.b Y`
  let ψ : ℝ × ℝ → ℝ := fun w => physScalar S.P lamf Z w - S.P.b w.2
  have hψ_cont : Continuous ψ :=
    ((graphScalar_continuous hP hZ_tight).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).sub
      (hP.b_smooth.continuous.comp continuous_snd)
  have hψ_bdd : ∀ w : ℝ × ℝ, |ψ w| ≤ 2 := fun w => by
    have h1 := graphScalar_range S.P hP Z (hZ_tight.toGraphOK hP) (lamf * w.1, w.2)
    have h2 := strip_b_range hP w.2
    dsimp only [ψ, physScalar]
    rw [abs_le]; constructor <;> linarith
  have hψ_supp : ∀ w : ℝ × ℝ, |w.2| ≤ S.P.lo / 2 ∨ S.P.hi + S.P.lo / 2 ≤ |w.2| → ψ w = 0 := by
    intro w hw
    dsimp only [ψ, physScalar]
    rcases hw with hle | hge
    · rw [graphScalar_eq_one_of_abs_le hP hZ_tight (lamf * w.1) hle,
        strip_b_eq_one_of_abs_le hP (hle.trans (by linarith)), sub_self]
    · rw [graphScalar_eq_zero_of_abs_ge hP hZ_tight (lamf * w.1) hge,
        strip_b_eq_zero_of_abs_ge hP (by linarith), sub_self]
  -- Identify `fullVel ϱ (physScalar S.P lamf Z)` near `0` as `(stripU S.P z.2, 0) + Vψ ψ z`
  have hfull_eq : fullVel ϱ (physScalar S.P lamf Z) =ᶠ[𝓝 (0 : ℝ × ℝ)]
      fun z => (stripU S.P z.2, 0) + Vψ ψ z := by
    have hopen : IsOpen (osqr δ) :=
      (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
    have hmem0 : (0 : ℝ × ℝ) ∈ osqr δ := ⟨by simp [hδ], by simp [hδ]⟩
    filter_upwards [hopen.mem_nhds hmem0] with z hz
    have hθ_eq : physScalar S.P lamf Z = fun w => S.P.b w.2 + ψ w := funext fun w => by dsimp only [ψ]; ring
    rw [hθ_eq]
    exact fullVel_eq_flat_add_Vψ ϱ hP hψ_cont (by norm_num) hψ_bdd hψ_supp hz
  -- Compute `HasFDerivAt` of `fullVel ϱ (physScalar S.P lamf Z)` at `0`!
  have hfd_flat : HasFDerivAt (fun z : ℝ × ℝ => (stripU S.P z.2, (0 : ℝ)))
      (ContinuousLinearMap.prod
        ((deriv S.U 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0 : ℝ × ℝ →L[ℝ] ℝ)) 0 := by
    have h1 : HasDerivAt (stripU S.P) (deriv S.U 0) 0 := by
      rw [hS.hU]; exact hstripU_diff0.hasDerivAt
    have h2 : HasFDerivAt (fun z : ℝ × ℝ => stripU S.P z.2)
        ((deriv S.U 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have hcomp : HasFDerivAt (stripU S.P ∘ Prod.snd)
          ((deriv S.U 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ) :=
        h1.comp_hasFDerivAt (0 : ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      exact hcomp
    exact h2.prodMk (hasFDerivAt_const (0 : ℝ) 0)
  have hfd_V := hasFDerivAt_Vψ_zero hP hψ_cont (by norm_num) hψ_bdd hψ_supp
  have hfd_tot : HasFDerivAt (fullVel ϱ (physScalar S.P lamf Z))
      (ContinuousLinearMap.prod
          ((deriv S.U 0) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ × ℝ →L[ℝ] ℝ) +
        ContinuousLinearMap.prod
          ((∫ w : ℝ × ℝ, ψ w * d1K1 (-w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (∫ w : ℝ × ℝ, ψ w * d2K1 (-w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((∫ w : ℝ × ℝ, ψ w * d1K2 (-w)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
           (∫ w : ℝ × ℝ, ψ w * d2K2 (-w)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
    (hfd_flat.add hfd_V).congr_of_eventuallyEq hfull_eq
  -- Extract all 4 Jacobian entries from `hfd_tot.fderiv`
  have hJ00 : jac (fullVel ϱ (physScalar S.P lamf Z)) 0 0 0 = ∫ w : ℝ × ℝ, ψ w * d1K1 (-w) := by
    unfold jac; rw [hfd_tot.fderiv]; simp
  have hJ01 : jac (fullVel ϱ (physScalar S.P lamf Z)) 0 0 1 = deriv S.U 0 + ∫ w : ℝ × ℝ, ψ w * d2K1 (-w) := by
    unfold jac; rw [hfd_tot.fderiv]; simp
  have hJ10 : jac (fullVel ϱ (physScalar S.P lamf Z)) 0 1 0 = ∫ w : ℝ × ℝ, ψ w * d1K2 (-w) := by
    unfold jac; rw [hfd_tot.fderiv]; simp
  have hJ11 : jac (fullVel ϱ (physScalar S.P lamf Z)) 0 1 1 = ∫ w : ℝ × ℝ, ψ w * d2K2 (-w) := by
    unfold jac; rw [hfd_tot.fderiv]; simp
  -- Generic Fubini rewrite of `∫ w : ℝ × ℝ, ψ w * G (-w)` into `∫ X, ∫ y in P.E, P.p y * ∫ s in y..y+Z, G(-X, -s)`
  have hFubini_G : ∀ (G : ℝ × ℝ → ℝ),
      ContinuousOn G {u : ℝ × ℝ | δ ≤ |u.2|} →
      (∀ u : ℝ × ℝ, δ ≤ |u.2| → |G u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) →
      ∫ w : ℝ × ℝ, ψ w * G (-w) =
        ∫ X : ℝ, ∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), G (-X, -s) := by
    intro G hG_cont hG_bdd
    set Sband : Set (ℝ × ℝ) := {w : ℝ × ℝ | S.P.lo / 2 ≤ |w.2| ∧ |w.2| ≤ S.P.hi + S.P.lo / 2}
    have hψ_off : ∀ w, w ∉ Sband → ψ w = 0 := fun w hw => by
      apply hψ_supp w; by_contra h; push Not at h; exact hw ⟨h.1.le, h.2.le⟩
    have hG_int : Integrable (fun w : ℝ × ℝ => ψ w * G (-w)) (volume.prod volume) := by
      have hdom1 : Integrable (fun X : ℝ => 2 * (3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
        (integrable_inv_rpow_three_halves hδ).const_mul (2 * (3 / (2 * π)))
      have hdom2 : Integrable (fun Y : ℝ => Set.indicator (Icc (-M) M) (fun _ => (1 : ℝ)) Y) :=
        (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hdom := (hdom1.mul_prod hdom2).congr (Eventually.of_forall fun w : ℝ × ℝ => mul_comm _ _)
      refine hdom.mono' ?_ (Eventually.of_forall fun w => ?_)
      · have hSband_meas : MeasurableSet Sband :=
          (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
        have hc : ContinuousOn (fun w : ℝ × ℝ => ψ w * G (-w)) Sband :=
          hψ_cont.continuousOn.mul (hG_cont.comp continuousOn_neg fun w hw => by
            change δ ≤ |-w.2|; rw [abs_neg]; linarith [hw.1, hδ_eq])
        have heq : (fun w : ℝ × ℝ => ψ w * G (-w)) = Set.indicator Sband (fun w => ψ w * G (-w)) := by
          funext w; by_cases hw : w ∈ Sband
          · simp [hw]
          · simp [hw, hψ_off w hw]
        rw [heq, ← Measure.volume_eq_prod]
        exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
      · by_cases hw : w ∈ Sband
        · have hwM : w.2 ∈ Icc (-M) M := abs_le.mp (hw.2.trans (by dsimp only [M]; linarith))
          rw [Set.indicator_of_mem hwM, one_mul, Real.norm_eq_abs, abs_mul]
          have hG_le := hG_bdd (-w) (by change δ ≤ |-w.2|; rw [abs_neg]; linarith [hw.1, hδ_eq])
          simp only [Prod.fst_neg, neg_sq] at hG_le
          calc |ψ w| * |G (-w)| ≤ 2 * ((3 / (2 * π)) * (w.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul (hψ_bdd w) hG_le (abs_nonneg _) (by norm_num)
            _ = _ := by ring
        · rw [hψ_off w hw, zero_mul, norm_zero]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hG_int]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    -- Replace `∫ Y : ℝ, ψ (X, Y) * G (-X, -Y)` by `∫ Y in (-M)..M, G (-X, -Y) * ψ (X, Y)`
    have hsupp_Y : ∀ Y : ℝ, Y ∉ Icc (-M) M → ψ (X, Y) * G (-X, -Y) = 0 := fun Y hY => by
      have hge : S.P.hi + S.P.lo / 2 ≤ |Y| := by
        have hgt : M < |Y| := by
          by_contra hle; push Not at hle; exact hY (abs_le.mp hle)
        dsimp only [M] at hgt; linarith
      rw [hψ_supp (X, Y) (Or.inr hge), zero_mul]
    -- Use `G_cut(Y)` continuous on `[-M, M]` agreeing with `G (-X, -Y)` on `|Y| ≥ S.P.lo / 2`!
    -- Even simpler: let `Gtilde Y := G (-X, -(if |Y| ≤ δ then δ else Y))`? Wait: `Gtilde` must be continuous on `[-M, M]`,
    -- and we only need `Gtilde Y = G (-X, -Y)` on `|Y| ≥ S.P.lo / 2` (since `ψ(X, Y) = 0` on `|Y| ≤ S.P.lo / 2` AND
    -- for `y ∈ P.E` and `s ∈ uIcc y (y + Z)`, `|s| ≥ S.P.lo - S.P.lo/4 = 3*S.P.lo/4 ≥ S.P.lo/2`!).
    -- Construct continuous `Gtilde`: linearly interpolate `G (-X, -Y)` across `[-δ, δ]` using `max |Y| δ`!
    let φclamp : ℝ → ℝ := fun Y =>
      if Y ≤ -δ then Y else if δ ≤ Y then Y else ((Y + δ) / (2 * δ)) * δ + ((δ - Y) / (2 * δ)) * (-δ)
    -- Wait: `φclamp` is literally `Y`, which hits `0`! Instead, interpolate `G (-X, -Y)` itself linearly on `[-δ, δ]`!
    let Gtilde : ℝ → ℝ := fun Y =>
      if |Y| < δ then ((Y + δ) / (2 * δ)) * G (-X, -δ) + ((δ - Y) / (2 * δ)) * G (-X, δ)
      else G (-X, -Y)
    have hGtilde_eq : ∀ Y : ℝ, δ ≤ |Y| → Gtilde Y = G (-X, -Y) := fun Y hY => by
      dsimp only [Gtilde]; simp only [not_lt.mpr hY, ↓reduceIte]
    have hGtilde_cont : Continuous Gtilde := by
      have hlin : Continuous (fun Y : ℝ => ((Y + δ) / (2 * δ)) * G (-X, -δ) + ((δ - Y) / (2 * δ)) * G (-X, δ)) :=
        (((continuous_id.add continuous_const).div_const _).mul continuous_const).add
          (((continuous_const.sub continuous_id).div_const _).mul continuous_const)
      have hG_out : ContinuousOn (fun Y : ℝ => G (-X, -Y)) {Y : ℝ | δ ≤ |Y|} :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_neg) fun Y hY => by
          change δ ≤ |-Y|; rwa [abs_neg]
      have h1 : ContinuousOn Gtilde (Icc (-δ) δ) := by
        refine hlin.continuousOn.congr fun Y hY => ?_
        by_cases hlt' : |Y| < δ
        · simp [Gtilde, hlt']
        · have heq : |Y| = δ := le_antisymm (abs_le.mpr hY) (le_of_not_gt hlt')
          dsimp only [Gtilde]; simp only [hlt', ↓reduceIte]
          rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
          · field_simp; ring
          · rw [neg_neg]; field_simp; ring
      have h2 : ContinuousOn Gtilde {Y : ℝ | δ ≤ |Y|} :=
        hG_out.congr fun Y hY => hGtilde_eq Y hY
      rw [← continuousOn_univ]
      have hu : (univ : Set ℝ) = Icc (-δ) δ ∪ {Y : ℝ | δ ≤ |Y|} := by
        ext Y; simp only [mem_univ, mem_union, mem_Icc, Set.mem_ofPred_eq, true_iff]
        rcases le_or_gt |Y| δ with h | h
        · exact Or.inl (abs_le.mp h)
        · exact Or.inr h.le
      rw [hu]
      exact h1.union_of_isClosed h2 isClosed_Icc (isClosed_le continuous_const continuous_abs)
    have hstep1 : ∫ Y : ℝ, ψ (X, Y) * G (-X, -Y) = ∫ Y in (-M)..M, Gtilde Y * ψ (X, Y) := by
      have hset : ∫ Y : ℝ, ψ (X, Y) * G (-X, -Y) = ∫ Y in Icc (-M) M, ψ (X, Y) * G (-X, -Y) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => hsupp_Y Y hY
      rw [hset, intervalIntegral.integral_of_le (by dsimp only [M]; linarith),
        setIntegral_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun Y _ => ?_
      by_cases hY : δ ≤ |Y|
      · rw [hGtilde_eq Y hY, mul_comm]
      · push Not at hY
        have hψ0 : ψ (X, Y) = 0 := hψ_supp (X, Y) (Or.inl (by linarith [hδ_eq]))
        simp [hψ0]
    dsimp only
    rw [show (∫ Y : ℝ, ψ (X, Y) * G (-(X, Y))) = ∫ Y : ℝ, ψ (X, Y) * G (-X, -Y) from rfl, hstep1]
    dsimp only [ψ, physScalar]
    rw [integral_mul_graphScalar_sub_b hP hZ_tight (lamf * X) hM hGtilde_cont.continuousOn]
    refine setIntegral_congr_fun (WaveCosine.measurableSet_profile_E hlo) fun y hy => ?_
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
    have hs_ge : δ ≤ |s| := by
      rw [hE_eq] at hy
      rcases hy with hy | hy
      · have hs_le : s ≤ -3 * δ := by
          have := (mem_uIcc.mp hs)
          rcases this with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
        rw [abs_of_neg (by linarith)]; linarith
      · have hs_ge' : 3 * δ ≤ s := by
          have := (mem_uIcc.mp hs)
          rcases this with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
        rw [abs_of_pos (by linarith)]; linarith
    exact hGtilde_eq s hs_ge
  -- Continuity of `d1K1, d2K1, d1K2, d2K2` on `{u | δ ≤ |u.2|}`
  have hpos_on : ∀ u : ℝ × ℝ, δ ≤ |u.2| → 0 < u.1 ^ 2 + u.2 ^ 2 := fun u hu => by
    have : δ ^ 2 ≤ u.2 ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hu 2
    nlinarith [sq_nonneg u.1]
  have hden_c : ContinuousOn (fun u : ℝ × ℝ => 2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ)) {u : ℝ × ℝ | δ ≤ |u.2|} :=
    continuousOn_const.mul
      ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn).rpow_const
        fun u hu => Or.inl (hpos_on u hu).ne')
  have hden_ne : ∀ u ∈ {u : ℝ × ℝ | δ ≤ |u.2|}, 2 * π * (u.1 ^ 2 + u.2 ^ 2) ^ (5 / 2 : ℝ) ≠ 0 :=
    fun u hu => mul_ne_zero (by positivity) (rpow_pos_of_pos (hpos_on u hu) _).ne'
  have hc_d1K1 : ContinuousOn d1K1 {u : ℝ × ℝ | δ ≤ |u.2|} :=
    (((continuous_const.mul continuous_fst).mul continuous_snd).continuousOn.div hden_c hden_ne).neg
  have hc_d2K1 : ContinuousOn d2K1 {u : ℝ × ℝ | δ ≤ |u.2|} :=
    ((continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2))).continuousOn.div hden_c hden_ne
  have hc_d1K2 : ContinuousOn d1K2 {u : ℝ × ℝ | δ ≤ |u.2|} :=
    ((continuous_const.mul (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).continuousOn.div hden_c hden_ne
  have hc_d2K2 : ContinuousOn d2K2 {u : ℝ × ℝ | δ ≤ |u.2|} :=
    ((continuous_const.mul continuous_fst).mul continuous_snd).continuousOn.div hden_c hden_ne
  -- Helper: uniform `O(r)` bound for any `G` satisfying `|G u| ≤ (3/(2π)) (u.1² + δ²)^{-3/2}` on `|u.2| ≥ δ`
  have hO_r : ∀ (G : ℝ × ℝ → ℝ),
      ContinuousOn G {u : ℝ × ℝ | δ ≤ |u.2|} →
      (∀ u : ℝ × ℝ, δ ≤ |u.2| → |G u| ≤ (3 / (2 * π)) * (u.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) →
      |∫ w : ℝ × ℝ, ψ w * G (-w)| ≤ C_lin * r := by
    intro G hG_cont hG_bdd
    rw [hFubini_G G hG_cont hG_bdd]
    have hdom_X : Integrable (fun X : ℝ => (volE * Mp * C2 * (3 / (2 * π)) * r) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
      (integrable_inv_rpow_three_halves hδ).const_mul _
    have hpw_X : ∀ X : ℝ,
        ‖∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)‖ ≤
          (volE * Mp * C2 * (3 / (2 * π)) * r) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      intro X
      rw [Real.norm_eq_abs]
      set Kx : ℝ := Mp * (C2 * r) * ((3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)))
      have hE_meas : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
      have hE_vol : (volume S.P.E).toReal = volE := by
        rw [hE_eq, measure_union (Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc,
          ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
          Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        dsimp only [volE]; ring
      have hvol_lt : volume S.P.E ≠ ⊤ := by
        rw [hE_eq]; exact measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top |>.ne
      have hdom_y : IntegrableOn (fun _ : ℝ => Kx) S.P.E := integrableOn_const (hs := hvol_lt)
      have hpw_y : ∀ y ∈ S.P.E,
          ‖S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)‖ ≤ Kx := fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        have hp_le : |S.P.p y| ≤ Mp := (hMp0 y).trans (le_max_left _ _)
        have hint_le : |∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)| ≤
            ((3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * |Z (lamf * X, y)| := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := y) (b := y + Z (lamf * X, y))
            (C := (3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) fun s hs => by
              rw [Real.norm_eq_abs]
              have hs_u : s ∈ uIcc y (y + Z (lamf * X, y)) := Ioc_subset_Icc_self hs
              have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
              have hs_ge : δ ≤ |s| := by
                rw [hE_eq] at hy
                rcases hy with hy | hy
                · have hs_le : s ≤ -3 * δ := by
                    rcases mem_uIcc.mp hs_u with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
                  rw [abs_of_neg (by linarith)]; linarith
                · have hs_ge' : 3 * δ ≤ s := by
                    rcases mem_uIcc.mp hs_u with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
                  rw [abs_of_pos (by linarith)]; linarith
              have hb := hG_bdd (-X, -s) (by change δ ≤ |-s|; rwa [abs_neg])
              simpa [neg_sq] using hb
          simpa [Real.norm_eq_abs, add_sub_cancel_left] using h1
        have hZ_le : |Z (lamf * X, y)| ≤ C2 * r := by
          dsimp only [Z]; rw [abs_mul, abs_of_nonneg hr0, mul_comm]
          exact mul_le_mul_of_nonneg_right (hZ1_abs _ hy) hr0
        calc |S.P.p y| * |∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)|
            ≤ Mp * (((3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) * (C2 * r)) :=
              mul_le_mul hp_le (hint_le.trans (mul_le_mul_of_nonneg_left hZ_le (by positivity)))
                (abs_nonneg _) hMp.le
          _ = Kx := by dsimp only [Kx]; ring
      calc |∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)|
          ≤ ∫ y in S.P.E, Kx :=
            norm_integral_le_of_norm_le hdom_y (by filter_upwards [ae_restrict_mem hE_meas] with y hy; exact hpw_y y hy)
        _ = volE * Kx := by rw [setIntegral_const, smul_eq_mul, Measure.real, hE_vol]
        _ = (volE * Mp * C2 * (3 / (2 * π)) * r) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by dsimp only [Kx]; ring
    calc |∫ X : ℝ, ∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), G (-X, -s)|
        ≤ ∫ X : ℝ, (volE * Mp * C2 * (3 / (2 * π)) * r) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) :=
          norm_integral_le_of_norm_le hdom_X (Eventually.of_forall hpw_X)
      _ = C_lin * r := by rw [integral_const_mul]; dsimp only [C_lin, I3]; ring
  -- Now prove the `O(r²)` formula for `A₂₁` (`hJ10`)!
  have hA21 : |jac (fullVel ϱ (physScalar S.P lamf Z)) 0 1 0 -
      r * lamf ^ 2 * (μ * S.Gev lamf (fun t => S.P.φ t * q t) 0)| ≤ C_quad * r ^ 2 := by
    rw [hJ10, hFubini_G d1K2 hc_d1K2 (fun u hu => (abs_dK_le_three_div hδ hu).2.2.1)]
    -- Leading term: `∫ X, ∫ y in P.E, P.p y * (r * Z₁(lamf X, y) * d1K2 (-X, -y))`
    let lead : ℝ → ℝ := fun X => ∫ y in S.P.E, S.P.p y * (r * Z₁ (lamf * X, y) * d1K2 (-X, -y))
    let rem : ℝ → ℝ := fun X => ∫ y in S.P.E, S.P.p y *
      ∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))
    have hsplit_X : ∀ X : ℝ,
        (∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), d1K2 (-X, -s)) =
          lead X + rem X := by
      intro X
      have hE_meas : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
      have hvol_lt : volume S.P.E ≠ ⊤ := by
        rw [hE_eq]; exact (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
      have hlead_int : IntegrableOn (fun y => S.P.p y * (r * Z₁ (lamf * X, y) * d1K2 (-X, -y))) S.P.E := by
        have hdom : IntegrableOn (fun _ : ℝ => Mp * (r * C2 * ((3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))))) S.P.E :=
          integrableOn_const (hs := hvol_lt)
        refine hdom.mono' ?_ ?_
        · have hc : ContinuousOn (fun y => S.P.p y * (r * Z₁ (lamf * X, y) * d1K2 (-X, -y))) S.P.E :=
            (strip_p_continuous hP).continuousOn.mul
              ((continuousOn_const.mul (hCm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
                fun y hy => ⟨mem_univ _, hy⟩)).mul
                (hc_d1K2.comp (continuousOn_const.prodMk continuousOn_neg) fun y hy => by
                  change δ ≤ |-y|; rw [abs_neg]; linarith [hy.1, hδ_eq]))
          exact hc.aestronglyMeasurable hE_meas
        · filter_upwards [ae_restrict_mem hE_meas] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
          have h1 : |S.P.p y| ≤ Mp := (hMp0 y).trans (le_max_left _ _)
          have h2 : |Z₁ (lamf * X, y)| ≤ C2 := hZ1_abs _ hy
          have h3 : |d1K2 (-X, -y)| ≤ (3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
            have := (abs_dK_le_three_div hδ (u := (-X, -y)) (by change δ ≤ |-y|; rw [abs_neg]; linarith [hy.1, hδ_eq])).2.2.1
            simpa [neg_sq] using this
          exact mul_le_mul h1 (mul_le_mul (mul_le_mul_of_nonneg_left h2 hr0) h3 (abs_nonneg _) (by positivity))
            (by positivity) hMp.le
      have hrem_int : IntegrableOn (fun y => S.P.p y * ∫ s in y..(y + Z (lamf * X, y)),
          (d1K2 (-X, -s) - d1K2 (-X, -y))) S.P.E := by
        have hdom : IntegrableOn (fun _ : ℝ => Mp * (C2 ^ 2 * r ^ 2 * ((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ))))) S.P.E :=
          integrableOn_const (hs := hvol_lt)
        refine hdom.mono' ?_ ?_
        · -- Measurability via `F(y) = (∫_y^{y+Z} d1K2) - r * Z₁ * d1K2`, both continuous on `P.E`
          have hcont_d1 : ContinuousOn (fun s => d1K2 (-X, -s)) (Icc (-M) (-δ) ∪ Icc δ M) :=
            hc_d1K2.comp (continuousOn_const.prodMk continuousOn_neg) fun s hs => by
              change δ ≤ |-s|; rw [abs_neg]
              rcases hs with hs | hs
              · rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
              · rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
          -- Even simpler: continuity on `[-hi, -lo]` and `[lo, hi]` separately via `Φ_±`
          have hc_comp : ∀ (I : Set ℝ), I ⊆ S.P.E →
              (∀ y ∈ I, ∀ s ∈ uIcc y (y + Z (lamf * X, y)), δ ≤ |s|) →
              (I = Icc S.P.lo S.P.hi ∨ I = Icc (-S.P.hi) (-S.P.lo)) →
              ContinuousOn (fun y => ∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))) I := by
            intro I hIE hseg hI
            -- On `I = [lo, hi]`, `s ∈ [δ, M]`; on `I = [-hi, -lo]`, `s ∈ [-M, -δ]`
            let J : Set ℝ := if I = Icc S.P.lo S.P.hi then Icc δ M else Icc (-M) (-δ)
            have hJ_sub : ∀ s ∈ J, δ ≤ |s| := fun s hs => by
              dsimp only [J] at hs; split_ifs at hs
              · rw [abs_of_pos (by linarith [hs.1])]; exact hs.1
              · rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
            have hG_J : ContinuousOn (fun s => d1K2 (-X, -s)) J :=
              hc_d1K2.comp (continuousOn_const.prodMk continuousOn_neg) fun s hs => by
                change δ ≤ |-s|; rw [abs_neg]; exact hJ_sub s hs
            have hI_in_J : ∀ y ∈ I, y ∈ J ∧ y + Z (lamf * X, y) ∈ J := fun y hy => by
              have hsm := abs_le.mp (hZ_tight.small (lamf * X) y (hIE hy))
              rcases hI with rfl | rfl
              · simp only [J, ↓reduceIte, mem_Icc]
                exact ⟨⟨by linarith [hy.1, hδ_eq], by dsimp only [M]; linarith [hy.2]⟩,
                  ⟨by linarith [hy.1, hδ_eq], by dsimp only [M]; linarith [hy.2]⟩⟩
              · have hne : Icc (-S.P.hi) (-S.P.lo) ≠ Icc S.P.lo S.P.hi := fun h => by
                  have : S.P.lo ∈ Icc (-S.P.hi) (-S.P.lo) := h ▸ ⟨le_rfl, hlt.le⟩
                  linarith [this.2]
                simp only [J, hne, ↓reduceIte, mem_Icc]
                exact ⟨⟨by dsimp only [M]; linarith [hy.1], by linarith [hy.2, hδ_eq]⟩,
                  ⟨by dsimp only [M]; linarith [hy.1], by linarith [hy.2, hδ_eq]⟩⟩
            let a0 : ℝ := if I = Icc S.P.lo S.P.hi then δ else -M
            have ha0 : a0 ∈ J := by
              dsimp only [a0, J]; split_ifs <;> exact ⟨le_rfl, by dsimp only [M]; linarith [hδ_eq]⟩
            have hJ_conv : Convex ℝ J := by dsimp only [J]; split_ifs <;> exact convex_Icc _ _
            have hJ_comp : IsCompact J := by dsimp only [J]; split_ifs <;> exact isCompact_Icc
            obtain ⟨MG, hMG⟩ := hJ_comp.exists_bound_of_continuousOn hG_J
            let Φ : ℝ → ℝ := fun t => ∫ s in a0..t, d1K2 (-X, -s)
            have hΦ_cont : ContinuousOn Φ J := by
              intro t ht
              refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / (max MG 0 + 1), by positivity, fun t' ht' hd => ?_⟩
              rw [Real.dist_eq] at hd ⊢
              have h1 : IntervalIntegrable (fun s => d1K2 (-X, -s)) volume a0 t :=
                (hG_J.mono (hJ_conv.ordConnected.uIcc_subset ha0 ht)).intervalIntegrable
              have h2 : IntervalIntegrable (fun s => d1K2 (-X, -s)) volume t t' :=
                (hG_J.mono (hJ_conv.ordConnected.uIcc_subset ht ht')).intervalIntegrable
              have hsub : Φ t' - Φ t = ∫ s in t..t', d1K2 (-X, -s) := by
                dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
              rw [hsub]
              have hle : |∫ s in t..t', d1K2 (-X, -s)| ≤ max MG 0 * |t' - t| := by
                simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (C := max MG 0)
                  fun s hs => (hMG s (hJ_conv.ordConnected.uIcc_subset ht ht' (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
              calc |∫ s in t..t', d1K2 (-X, -s)| ≤ max MG 0 * |t' - t| := hle
                _ < (max MG 0 + 1) * (ε / (max MG 0 + 1)) := by
                  have h1' : max MG 0 * |t' - t| ≤ (max MG 0 + 1) * |t' - t| := by nlinarith [abs_nonneg (t' - t)]
                  have h2' : (max MG 0 + 1) * |t' - t| < (max MG 0 + 1) * (ε / (max MG 0 + 1)) :=
                    mul_lt_mul_of_pos_left hd (by linarith [le_max_right MG 0])
                  linarith
                _ = ε := mul_div_cancel₀ ε (by linarith [le_max_right MG 0])
            have hg_cont : ContinuousOn (fun y => y + Z (lamf * X, y)) I :=
              continuousOn_id.add (hZ_tight.cont.comp (continuousOn_const.prodMk continuousOn_id)
                fun y hy => ⟨mem_univ _, hIE hy⟩)
            have heq_f : EqOn (fun y => ∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y)))
                (fun y => (Φ (y + Z (lamf * X, y)) - Φ y) - Z (lamf * X, y) * d1K2 (-X, -y)) I := fun y hy => by
              have h1 : IntervalIntegrable (fun s => d1K2 (-X, -s)) volume a0 y :=
                (hG_J.mono (hJ_conv.ordConnected.uIcc_subset ha0 (hI_in_J y hy).1)).intervalIntegrable
              have h2 : IntervalIntegrable (fun s => d1K2 (-X, -s)) volume y (y + Z (lamf * X, y)) :=
                (hG_J.mono (hJ_conv.ordConnected.uIcc_subset (hI_in_J y hy).1 (hI_in_J y hy).2)).intervalIntegrable
              dsimp only
              rw [intervalIntegral.integral_sub h2 (intervalIntegrable_const (c := d1K2 (-X, -y))),
                intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
              dsimp only [Φ]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
            exact (((hΦ_cont.comp hg_cont fun y hy => (hI_in_J y hy).2).sub
              (hΦ_cont.mono fun y hy => (hI_in_J y hy).1)).sub
              ((hZ_tight.cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨mem_univ _, hIE hy⟩).mul
                (hG_J.mono fun y hy => (hI_in_J y hy).1))).congr heq_f
          rw [hE_eq, aestronglyMeasurable_union_iff]
          constructor
          · exact ((strip_p_continuous hP).continuousOn.mul (hc_comp (Icc (-S.P.hi) (-S.P.lo))
              (fun y hy => by rw [hE_eq]; exact Or.inl hy) (fun y hy s hs => by
                have hsm := abs_le.mp (hZ_tight.small (lamf * X) y (by rw [hE_eq]; exact Or.inl hy))
                have hs_le : s ≤ -3 * δ := by rcases mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
                rw [abs_of_neg (by linarith)]; linarith) (Or.inr rfl))).aestronglyMeasurable measurableSet_Icc
          · exact ((strip_p_continuous hP).continuousOn.mul (hc_comp (Icc S.P.lo S.P.hi)
              (fun y hy => by rw [hE_eq]; exact Or.inr hy) (fun y hy s hs => by
                have hsm := abs_le.mp (hZ_tight.small (lamf * X) y (by rw [hE_eq]; exact Or.inr hy))
                have hs_ge : 3 * δ ≤ s := by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
                rw [abs_of_pos (by linarith)]; linarith) (Or.inl rfl))).aestronglyMeasurable measurableSet_Icc
        · filter_upwards [ae_restrict_mem hE_meas] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          have hp_le : |S.P.p y| ≤ Mp := (hMp0 y).trans (le_max_left _ _)
          have hZ_le : |Z (lamf * X, y)| ≤ C2 * r := by
            dsimp only [Z]; rw [abs_mul, abs_of_nonneg hr0, mul_comm]
            exact mul_le_mul_of_nonneg_right (hZ1_abs _ hy) hr0
          have hseg_y : ∀ s ∈ uIcc y (y + Z (lamf * X, y)), δ ≤ |s| := fun s hs => by
            have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
            rw [hE_eq] at hy
            rcases hy with hy | hy
            · have hs_le : s ≤ -3 * δ := by rcases mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
              rw [abs_of_neg (by linarith)]; linarith
            · have hs_ge : 3 * δ ≤ s := by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
              rw [abs_of_pos (by linarith)]; linarith
          have hint_le : |∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))| ≤
              ((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) * |Z (lamf * X, y)| := by
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := y) (b := y + Z (lamf * X, y))
              (C := (12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) fun s hs => by
                rw [Real.norm_eq_abs]
                have hs_u : s ∈ uIcc y (y + Z (lamf * X, y)) := Ioc_subset_Icc_self hs
                have hsub : uIcc y s ⊆ uIcc y (y + Z (lamf * X, y)) := uIcc_subset_uIcc left_mem_uIcc hs_u
                have hdiff := abs_d1K2_sub_le (X := X) hδ (fun t ht => hseg_y t (hsub ht))
                have hsy : |s - y| ≤ |Z (lamf * X, y)| := by
                  rcases mem_uIcc.mp hs_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
                  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
                exact hdiff.trans (mul_le_mul_of_nonneg_left (hsy.trans hZ_le)
                  (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _)))
            simpa [Real.norm_eq_abs, add_sub_cancel_left] using h1
          calc |S.P.p y| * |∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))|
              ≤ Mp * (((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) * (C2 * r)) :=
                mul_le_mul hp_le (hint_le.trans (mul_le_mul_of_nonneg_left hZ_le (by positivity)))
                  (abs_nonneg _) hMp.le
            _ = Mp * (C2 ^ 2 * r ^ 2 * ((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)))) := by ring
      dsimp only [lead, rem]
      rw [← integral_add hlead_int hrem_int]
      refine setIntegral_congr_fun hE_meas fun y hy => ?_
      have hseg_y : ∀ s ∈ uIcc y (y + Z (lamf * X, y)), δ ≤ |s| := fun s hs => by
        have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
        rw [hE_eq] at hy
        rcases hy with hy | hy
        · have hs_le : s ≤ -3 * δ := by rcases mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
          rw [abs_of_neg (by linarith)]; linarith
        · have hs_ge : 3 * δ ≤ s := by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
          rw [abs_of_pos (by linarith)]; linarith
      have hint_d : IntervalIntegrable (fun s => d1K2 (-X, -s)) volume y (y + Z (lamf * X, y)) :=
        (hc_d1K2.comp (continuousOn_const.prodMk continuousOn_neg) fun s hs => by
          change δ ≤ |-s|; rw [abs_neg]; exact hseg_y s hs).intervalIntegrable
      have hsub := intervalIntegral.integral_sub hint_d (intervalIntegrable_const (c := d1K2 (-X, -y)))
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hsub
      dsimp only [Z] at hsub ⊢
      rw [hsub]; ring
    -- Compute `∫ X, lead X = r * lamf ^ 2 * (μ * S.Gev lamf (φ * q) 0)` by Fubini + Part 3!
    have hprod_lead_int : Integrable (fun q : ℝ × ℝ => S.P.p q.2 * (r * Z₁ (lamf * q.1, q.2) * d1K2 (-q.1, -q.2)))
        (volume.prod (volume.restrict S.P.E)) := by
      have hE_meas : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
      have hvol_lt : volume S.P.E ≠ ⊤ := by
        rw [hE_eq]; exact (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
      have hdom1 : Integrable (fun X : ℝ => (Mp * r * C2 * (3 / (2 * π))) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
        (integrable_inv_rpow_three_halves hδ).const_mul _
      have hdom2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict S.P.E) :=
        integrableOn_const (hs := hvol_lt)
      have hmeas_eq : (volume : Measure ℝ).prod (volume.restrict S.P.E) =
          (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ S.P.E) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      refine (hdom1.mul_prod hdom2).mono' ?_ ?_
      · have hc : ContinuousOn (fun q : ℝ × ℝ => S.P.p q.2 * (r * Z₁ (lamf * q.1, q.2) * d1K2 (-q.1, -q.2)))
            (univ ×ˢ S.P.E) :=
          ((strip_p_continuous hP).comp continuous_snd).continuousOn.mul
            ((continuousOn_const.mul (hCm.1.continuousOn.comp
              (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn (s := univ ×ˢ S.P.E))
              fun q (hq : q ∈ (univ : Set ℝ) ×ˢ S.P.E) => ⟨mem_univ _, hq.2⟩)).mul
              (hc_d1K2.comp continuousOn_neg fun q (hq : q ∈ (univ : Set ℝ) ×ˢ S.P.E) => by
                change δ ≤ |-q.2|; rw [abs_neg]; linarith [hq.2.1, hδ_eq]))
        rw [hmeas_eq]
        exact hc.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      · rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE_meas)] with q hq
        rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
        have h1 : |S.P.p q.2| ≤ Mp := (hMp0 q.2).trans (le_max_left _ _)
        have h2 : |Z₁ (lamf * q.1, q.2)| ≤ C2 := hZ1_abs _ hq.2
        have h3 : |d1K2 (-q.1, -q.2)| ≤ (3 / (2 * π)) * (q.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)) := by
          have := (abs_dK_le_three_div hδ (u := (-q.1, -q.2)) (by change δ ≤ |-q.2|; rw [abs_neg]; linarith [hq.2.1, hδ_eq])).2.2.1
          simpa [neg_sq] using this
        calc |S.P.p q.2| * (r * |Z₁ (lamf * q.1, q.2)| * |d1K2 (-q.1, -q.2)|)
            ≤ Mp * (r * C2 * ((3 / (2 * π)) * (q.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ)))) :=
              mul_le_mul h1 (mul_le_mul (mul_le_mul_of_nonneg_left h2 hr0) h3 (abs_nonneg _) (by positivity))
                (by positivity) hMp.le
          _ = _ := by ring
    have hlead_int_X : Integrable lead := hprod_lead_int.integral_prod_left
    have hrem_int_X : Integrable rem := by
      -- Since `lead + rem = X ↦ ∫ y in E, ...` which is integrable (`hFubini_G` proof) and `lead` is integrable!
      have htot_int : Integrable (fun X : ℝ => ∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), d1K2 (-X, -s)) := by
        have hdom_X : Integrable (fun X : ℝ => (volE * Mp * C2 * (3 / (2 * π)) * r) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
          (integrable_inv_rpow_three_halves hδ).const_mul _
        -- `tot X = ∫ Y, ψ(X, Y) * d1K2 (-X, -Y)` which is integrable by `hG_int.integral_prod_left`!
        have hG_int : Integrable (fun w : ℝ × ℝ => ψ w * d1K2 (-w)) (volume.prod volume) := by
          set Sband : Set (ℝ × ℝ) := {w : ℝ × ℝ | S.P.lo / 2 ≤ |w.2| ∧ |w.2| ≤ S.P.hi + S.P.lo / 2}
          have hψ_off : ∀ w, w ∉ Sband → ψ w = 0 := fun w hw => by
            apply hψ_supp w; by_contra h; push Not at h; exact hw ⟨h.1.le, h.2.le⟩
          have hdom1 : Integrable (fun X : ℝ => 2 * (3 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
            (integrable_inv_rpow_three_halves hδ).const_mul (2 * (3 / (2 * π)))
          have hdom2 : Integrable (fun Y : ℝ => Set.indicator (Icc (-M) M) (fun _ => (1 : ℝ)) Y) :=
            (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
          refine ((hdom1.mul_prod hdom2).congr (Eventually.of_forall fun w : ℝ × ℝ => mul_comm _ _)).mono' ?_ (Eventually.of_forall fun w => ?_)
          · have hSband_meas : MeasurableSet Sband :=
              (measurableSet_Ici.preimage measurable_snd.abs).inter (measurableSet_Iic.preimage measurable_snd.abs)
            have hc : ContinuousOn (fun w : ℝ × ℝ => ψ w * d1K2 (-w)) Sband :=
              hψ_cont.continuousOn.mul (hc_d1K2.comp continuousOn_neg fun w hw => by
                change δ ≤ |-w.2|; rw [abs_neg]; linarith [hw.1, hδ_eq])
            have heq : (fun w : ℝ × ℝ => ψ w * d1K2 (-w)) = Set.indicator Sband (fun w => ψ w * d1K2 (-w)) := by
              funext w; by_cases hw : w ∈ Sband
              · simp [hw]
              · simp [hw, hψ_off w hw]
            rw [heq, ← Measure.volume_eq_prod]
            exact (aestronglyMeasurable_indicator_iff hSband_meas).mpr (hc.aestronglyMeasurable hSband_meas)
          · by_cases hw : w ∈ Sband
            · rw [Set.indicator_of_mem (abs_le.mp (hw.2.trans (by dsimp only [M]; linarith))), one_mul, Real.norm_eq_abs, abs_mul]
              have hG_le := (abs_dK_le_three_div hδ (u := -w) (by change δ ≤ |-w.2|; rw [abs_neg]; linarith [hw.1, hδ_eq])).2.2.1
              simp only [Prod.fst_neg, neg_sq] at hG_le
              calc |ψ w| * |d1K2 (-w)| ≤ 2 * ((3 / (2 * π)) * (w.1 ^ 2 + δ ^ 2) ^ (-(3 / 2 : ℝ))) :=
                    mul_le_mul (hψ_bdd w) hG_le (abs_nonneg _) (by norm_num)
                _ = _ := by ring
            · rw [hψ_off w hw, zero_mul, norm_zero]
              exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)
        have htot_eq : ∀ X : ℝ, ∫ Y : ℝ, ψ (X, Y) * d1K2 (-X, -Y) =
            ∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), d1K2 (-X, -s) := by
          intro X
          -- Exact same 10 lines as inside `hFubini_G`
          let Gtilde : ℝ → ℝ := fun Y =>
            if |Y| < δ then ((Y + δ) / (2 * δ)) * d1K2 (-X, -δ) + ((δ - Y) / (2 * δ)) * d1K2 (-X, δ)
            else d1K2 (-X, -Y)
          have hGtilde_eq : ∀ Y : ℝ, δ ≤ |Y| → Gtilde Y = d1K2 (-X, -Y) := fun Y hY => by
            dsimp only [Gtilde]; simp only [not_lt.mpr hY, ↓reduceIte]
          have hGtilde_cont : Continuous Gtilde := by
            have hlin : Continuous (fun Y : ℝ => ((Y + δ) / (2 * δ)) * d1K2 (-X, -δ) + ((δ - Y) / (2 * δ)) * d1K2 (-X, δ)) :=
              (((continuous_id.add continuous_const).div_const _).mul continuous_const).add
                (((continuous_const.sub continuous_id).div_const _).mul continuous_const)
            have hG_out : ContinuousOn (fun Y : ℝ => d1K2 (-X, -Y)) {Y : ℝ | δ ≤ |Y|} :=
              hc_d1K2.comp (continuousOn_const.prodMk continuousOn_neg) fun Y hY => by
                change δ ≤ |-Y|; rwa [abs_neg]
            have h1 : ContinuousOn Gtilde (Icc (-δ) δ) := hlin.continuousOn.congr fun Y hY => by
              by_cases hlt' : |Y| < δ
              · simp [Gtilde, hlt']
              · have heq : |Y| = δ := le_antisymm (abs_le.mpr hY) (le_of_not_gt hlt')
                dsimp only [Gtilde]; simp only [hlt', ↓reduceIte]
                rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl
                · field_simp; ring
                · rw [neg_neg]; field_simp; ring
            rw [← continuousOn_univ, show (univ : Set ℝ) = Icc (-δ) δ ∪ {Y : ℝ | δ ≤ |Y|} by
              ext Y; simp only [mem_univ, mem_union, mem_Icc, Set.mem_ofPred_eq, true_iff]
              rcases le_or_gt |Y| δ with h | h; exact Or.inl (abs_le.mp h); exact Or.inr h.le]
            exact h1.union_of_isClosed (hG_out.congr fun Y hY => hGtilde_eq Y hY) isClosed_Icc
              (isClosed_le continuous_const continuous_abs)
          have hstep1 : ∫ Y : ℝ, ψ (X, Y) * d1K2 (-X, -Y) = ∫ Y in (-M)..M, Gtilde Y * ψ (X, Y) := by
            have hset : ∫ Y : ℝ, ψ (X, Y) * d1K2 (-X, -Y) = ∫ Y in Icc (-M) M, ψ (X, Y) * d1K2 (-X, -Y) := by
              symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => ?_
              have hgt : M < |Y| := by by_contra hle; push Not at hle; exact hY (abs_le.mp hle)
              rw [hψ_supp (X, Y) (Or.inr (by dsimp only [M] at hgt; linarith)), zero_mul]
            rw [hset, intervalIntegral.integral_of_le (by dsimp only [M]; linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
            refine setIntegral_congr_fun measurableSet_Icc fun Y _ => ?_
            by_cases hY : δ ≤ |Y|
            · rw [hGtilde_eq Y hY, mul_comm]
            · push Not at hY; simp [hψ_supp (X, Y) (Or.inl (by linarith [hδ_eq]))]
          rw [hstep1]
          dsimp only [ψ, physScalar]
          rw [integral_mul_graphScalar_sub_b hP hZ_tight (lamf * X) hM hGtilde_cont.continuousOn]
          refine setIntegral_congr_fun (WaveCosine.measurableSet_profile_E hlo) fun y hy => ?_
          congr 1; refine intervalIntegral.integral_congr fun s hs => ?_
          have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
          have hs_ge : δ ≤ |s| := by
            rw [hE_eq] at hy
            rcases hy with hy | hy
            · have hs_le : s ≤ -3 * δ := by rcases mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
              rw [abs_of_neg (by linarith)]; linarith
            · have hs_ge' : 3 * δ ≤ s := by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
              rw [abs_of_pos (by linarith)]; linarith
          exact hGtilde_eq s hs_ge
        exact hG_int.integral_prod_left.congr (Eventually.of_forall htot_eq)
      refine (htot_int.sub hlead_int_X).congr (Eventually.of_forall fun X => ?_)
      dsimp only [Pi.sub_apply]
      linarith [hsplit_X X]
    -- Evaluate `∫ X, lead X`!
    have hlead_val : ∫ X : ℝ, lead X = r * lamf ^ 2 * (μ * S.Gev lamf (fun t => S.P.φ t * q t) 0) := by
      have hE_meas : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
      dsimp only [lead]
      rw [MeasureTheory.integral_integral_swap hprod_lead_int]
      have hinner : ∀ y ∈ S.P.E,
          ∫ X : ℝ, S.P.p y * (r * Z₁ (lamf * X, y) * d1K2 (-X, -y)) =
            r * lamf ^ 2 * (S.P.p y * Fre y * gker lamf y) := by
        intro y hy
        have hy_ne : y ≠ 0 := fun h0 => by
          have h1 : S.P.lo ≤ |y| := hy.1
          rw [h0, abs_zero] at h1; linarith
        have hd_int : Integrable (fun X : ℝ => d1K2 (-X, -y)) := by
          refine ((integrable_inv_rpow_three_halves hδ).const_mul (3 / (2 * π))).mono' ?_ (Eventually.of_forall fun X => ?_)
          · exact (continuousOn_univ.mp (hc_d1K2.comp (continuousOn_neg.prodMk continuousOn_const) fun X _ => by
              change δ ≤ |-y|; rw [abs_neg]; linarith [hy.1, hδ_eq])).aestronglyMeasurable
          · rw [Real.norm_eq_abs]
            have := (abs_dK_le_three_div hδ (u := (-X, -y)) (by change δ ≤ |-y|; rw [abs_neg]; linarith [hy.1, hδ_eq])).2.2.1
            simpa [neg_sq] using this
        have hc_int : Integrable (fun X : ℝ => d1K2 (-X, -y) * (-cos (lamf * X))) :=
          hd_int.abs.mono'
            (hd_int.aestronglyMeasurable.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.aestronglyMeasurable)
            (Eventually.of_forall fun X => by
              rw [Real.norm_eq_abs, abs_mul, abs_neg]
              exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by rw [mul_one]))
        have hs_int : Integrable (fun X : ℝ => d1K2 (-X, -y) * sin (lamf * X)) :=
          hd_int.abs.mono'
            (hd_int.aestronglyMeasurable.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun X => by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by rw [mul_one]))
        have hrew : (fun X : ℝ => S.P.p y * (r * Z₁ (lamf * X, y) * d1K2 (-X, -y))) =
            fun X : ℝ => (r * S.P.p y * Fre y) * (d1K2 (-X, -y) * (-cos (lamf * X))) +
              (r * S.P.p y * Fim y) * (d1K2 (-X, -y) * sin (lamf * X)) := funext fun X => by
          dsimp only [Z₁]; ring
        rw [hrew, integral_add (hc_int.const_mul _) (hs_int.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_d1K2_mul_neg_cos hlam0 hy_ne, integral_d1K2_mul_sin]
        ring
      rw [setIntegral_congr_fun hE_meas hinner, integral_const_mul]
      congr 1
      -- Show `∫ y in P.E, P.p y * Fre y * gker lamf y = μ * S.Gev lamf (φ * q) 0`!
      have hpFre_even : ∀ y : ℝ, S.P.p (-y) * Fre (-y) * gker lamf (-y) =
          S.P.p y * Fre y * gker lamf y := fun y => by
        have hU_odd : S.U (-y) = -S.U y := by
          rw [hS.hU]; unfold stripU
          have hneg := MeasureTheory.integral_neg_eq_self (fun z : ℝ => Real.log |-y - z| * S.P.p z) volume
          have hrew : (fun z : ℝ => Real.log |-y - -z| * S.P.p (-z)) =
              fun z => -(Real.log |y - z| * S.P.p z) := funext fun z => by
            rw [strip_p_odd hP z, show |-y - -z| = |y - z| by
              rw [show -y - -z = -(y - z) by ring, abs_neg]]; ring
          rw [← hneg, hrew, integral_neg]; ring
        have hFre_odd : Fre (-y) = -Fre y := by
          dsimp only [Fre]; rw [hU_odd, abs_neg, Real.sign_neg, neg_sq]; ring
        rw [strip_p_odd hP y, hFre_odd, WaveKernel.gker_even lamf y]; ring
      have hpFre_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
          S.P.p y * Fre y * gker lamf y = μ * (S.P.φ y * q y) * gker lamf y := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcrit.eqD, hcrit.eqK] with y hy hD hK
        have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
        have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
        have hUB : |S.UB 0 y| = S.U y := by simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hU_pos]
        simp only [Shear.opD, Shear.opK, hUB] at hD hK
        have hp_y : S.P.p y = S.P.φ y ^ 2 := by simp [Profile.p, Real.sign_of_pos hy_pos]
        have hden : S.U y ^ 2 + μ ^ 2 ≠ 0 := by positivity
        have halg : S.P.p y * Fre y = μ * (S.P.φ y * q y) := by
          dsimp only [Fre]
          rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, hp_y, mul_div_assoc', div_eq_iff hden]
          linear_combination -(μ * S.P.φ y * S.U y) * hD + (μ ^ 2 * S.P.φ y) * hK
        rw [halg]
      have hint_pos : IntegrableOn (fun y => S.P.p y * Fre y * gker lamf y) S.P.Eplus := by
        have h1 : IntegrableOn (fun y => μ * (S.P.φ y * q y) * gker lamf y) S.P.Eplus := by
          have hφ_L2 : MemLp (fun y => S.P.φ y * q y) 2 (volume.restrict S.P.Eplus) := by
            obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
              (hP.φ_smooth.continuous.continuousOn (s := S.P.Eplus))
            refine (hcrit.q_L2.const_mul (max Cφ0 0)).mono
              (hP.φ_smooth.continuous.aestronglyMeasurable.mul hcrit.q_L2.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            have hφy : |S.P.φ y| ≤ Cφ0 := by simpa [Real.norm_eq_abs] using hCφ0 y hy
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right Cφ0 0)]
            exact mul_le_mul_of_nonneg_right (hφy.trans (le_max_left _ _)) (abs_nonneg _)
          have hg_mem : MemLp (fun y => gker lamf y) 2 (volume.restrict S.P.Eplus) := by
            have h0 := WaveKernel.gker_sub_memLp hlam0 le_rfl (show -S.P.hi ≤ S.P.hi by linarith)
              (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (-S.P.hi) S.P.hi)
            have h0_sub : MemLp (fun y' : ℝ => gker lamf (0 - y')) 2 (volume.restrict S.P.Eplus) :=
              h0.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc (show -S.P.hi ≤ S.P.lo by linarith) le_rfl) le_rfl)
            exact h0_sub.ae_eq (Eventually.of_forall fun y => by simp [WaveKernel.gker_even])
          exact (hφ_L2.const_mul μ).integrable_mul hg_mem
        exact h1.congr_fun_ae (hpFre_ae.mono fun _ h => h.symm)
      have hint_neg : IntegrableOn (fun y => S.P.p y * Fre y * gker lamf y) (Icc (-S.P.hi) (-S.P.lo)) := by
        have hmp : MeasurePreserving Neg.neg (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) (volume.restrict S.P.Eplus) := by
          refine ⟨measurable_neg, ?_⟩
          have h1 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (s := S.P.Eplus)
          have hpre : Neg.neg ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by
            ext x; simp only [mem_preimage, Profile.Eplus, mem_Icc]; constructor <;> intro ⟨a1, a2⟩ <;> constructor <;> linarith
          rw [hpre] at h1; exact h1.map_eq
        exact ((hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_pos).congr
          (Eventually.of_forall fun y => hpFre_even y)
      rw [hE_eq, setIntegral_union (Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1])
        measurableSet_Icc hint_neg hint_pos]
      have hneg_eq : ∫ y in Icc (-S.P.hi) (-S.P.lo), S.P.p y * Fre y * gker lamf y =
          ∫ y in S.P.Eplus, S.P.p y * Fre y * gker lamf y := by
        unfold Profile.Eplus
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
        have hcomp := intervalIntegral.integral_comp_neg (f := fun y => S.P.p y * Fre y * gker lamf y)
          (a := S.P.lo) (b := S.P.hi)
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun y _ => hpFre_even y
      rw [hneg_eq, show (∫ x in Icc S.P.lo S.P.hi, S.P.p x * Fre x * gker lamf x) =
          ∫ x in S.P.Eplus, S.P.p x * Fre x * gker lamf x from rfl, integral_congr_ae hpFre_ae]
      unfold Shear.Gev
      rw [hS.hg, intervalIntegral.integral_of_le hlt.le, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_const_mul, ← two_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [zero_sub, zero_add, WaveKernel.gker_even lamf y]; ring
    -- Combine `∫ (lead + rem) - ∫ lead = ∫ rem` and bound `|∫ rem| ≤ C_quad * r²`!
    have hdiff_eq : (∫ X : ℝ, ∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), d1K2 (-X, -s)) -
        r * lamf ^ 2 * (μ * S.Gev lamf (fun t => S.P.φ t * q t) 0) = ∫ X : ℝ, rem X := by
      have h1 : ∫ X : ℝ, (∫ y in S.P.E, S.P.p y * ∫ s in y..(y + Z (lamf * X, y)), d1K2 (-X, -s)) =
          (∫ X : ℝ, lead X) + ∫ X : ℝ, rem X := by
        rw [← integral_add hlead_int_X hrem_int_X]
        exact integral_congr_ae (Eventually.of_forall hsplit_X)
      linarith [h1, hlead_val]
    rw [hdiff_eq]
    have hdom_X : Integrable (fun X : ℝ => (volE * Mp * C2 ^ 2 * (12 / (2 * π)) * r ^ 2) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ))) :=
      (integrable_inv_sq_sq hδ).const_mul _
    have hpw_rem : ∀ X : ℝ, ‖rem X‖ ≤ (volE * Mp * C2 ^ 2 * (12 / (2 * π)) * r ^ 2) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) := by
      intro X
      rw [Real.norm_eq_abs]
      set Kx : ℝ := Mp * (C2 ^ 2 * r ^ 2 * ((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ))))
      have hE_meas : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
      have hE_vol : (volume S.P.E).toReal = volE := by
        rw [hE_eq, measure_union (Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc,
          ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
          Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by linarith)]
        dsimp only [volE]; ring
      have hvol_lt : volume S.P.E ≠ ⊤ := by
        rw [hE_eq]; exact (measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne
      have hdom_y : IntegrableOn (fun _ : ℝ => Kx) S.P.E := integrableOn_const (hs := hvol_lt)
      calc |rem X| ≤ ∫ y in S.P.E, Kx := by
            dsimp only [rem]; rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le hdom_y ?_
            filter_upwards [ae_restrict_mem hE_meas] with y hy
            rw [Real.norm_eq_abs, abs_mul]
            have hp_le : |S.P.p y| ≤ Mp := (hMp0 y).trans (le_max_left _ _)
            have hZ_le : |Z (lamf * X, y)| ≤ C2 * r := by
              dsimp only [Z]; rw [abs_mul, abs_of_nonneg hr0, mul_comm]
              exact mul_le_mul_of_nonneg_right (hZ1_abs _ hy) hr0
            have hseg_y : ∀ s ∈ uIcc y (y + Z (lamf * X, y)), δ ≤ |s| := fun s hs => by
              have hsm := abs_le.mp (hZ_tight.small (lamf * X) y hy)
              rw [hE_eq] at hy
              rcases hy with hy | hy
              · have hs_le : s ≤ -3 * δ := by rcases mem_uIcc.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hy.2, hδ_eq]
                rw [abs_of_neg (by linarith)]; linarith
              · have hs_ge : 3 * δ ≤ s := by rcases mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hy.1, hδ_eq]
                rw [abs_of_pos (by linarith)]; linarith
            have hint_le : |∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))| ≤
                ((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) * |Z (lamf * X, y)| := by
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := y) (b := y + Z (lamf * X, y))
                (C := (12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) fun s hs => by
                  rw [Real.norm_eq_abs]
                  have hs_u : s ∈ uIcc y (y + Z (lamf * X, y)) := Ioc_subset_Icc_self hs
                  have hsub : uIcc y s ⊆ uIcc y (y + Z (lamf * X, y)) := uIcc_subset_uIcc left_mem_uIcc hs_u
                  have hdiff := abs_d1K2_sub_le (X := X) hδ (fun t ht => hseg_y t (hsub ht))
                  have hsy : |s - y| ≤ |Z (lamf * X, y)| := by
                    rcases mem_uIcc.mp hs_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
                    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
                  exact hdiff.trans (mul_le_mul_of_nonneg_left (hsy.trans hZ_le)
                  (mul_nonneg (by positivity) (rpow_nonneg (by positivity) _)))
              simpa [Real.norm_eq_abs, add_sub_cancel_left] using h1
            calc |S.P.p y| * |∫ s in y..(y + Z (lamf * X, y)), (d1K2 (-X, -s) - d1K2 (-X, -y))|
                ≤ Mp * (((12 / (2 * π)) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) * (C2 * r)) * (C2 * r)) :=
                  mul_le_mul hp_le (hint_le.trans (mul_le_mul_of_nonneg_left hZ_le (by positivity)))
                    (abs_nonneg _) hMp.le
              _ = Kx := by dsimp only [Kx]; ring
        _ = volE * Kx := by rw [setIntegral_const, smul_eq_mul, Measure.real, hE_vol]
        _ = (volE * Mp * C2 ^ 2 * (12 / (2 * π)) * r ^ 2) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) := by dsimp only [Kx]; ring
    calc |∫ X : ℝ, rem X|
        ≤ ∫ X : ℝ, (volE * Mp * C2 ^ 2 * (12 / (2 * π)) * r ^ 2) * (X ^ 2 + δ ^ 2) ^ (-(2 : ℝ)) :=
          norm_integral_le_of_norm_le hdom_X (Eventually.of_forall hpw_rem)
      _ = C_quad * r ^ 2 := by rw [integral_const_mul]; dsimp only [C_quad, I4]; ring
  -- Conclude all 4 bounds!
  refine ⟨hA21.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)), ?_, ?_, ?_⟩
  · rw [hJ01, add_sub_cancel_left]
    exact (hO_r d2K1 hc_d2K1 (fun u hu => (abs_dK_le_three_div hδ hu).2.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)
  · rw [hJ00]
    exact (hO_r d1K1 hc_d1K1 (fun u hu => (abs_dK_le_three_div hδ hu).1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)
  · rw [hJ11]
    exact (hO_r d2K2 hc_d2K2 (fun u hu => (abs_dK_le_three_div hδ hu).2.2.2)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)

end SQG.WaveSaddle
