/-
Self-contained proof of **`gap_est`** (`(e:gapest)`, `sqg.tex` lines 2516–2521):
if `θ_Z` is the scalar of a small graph `Z` (`GraphOK P Z`, `ContinuousOn Z (univ ×ˢ P.E)`,
`|Z| ≤ δ`), then on the gap `|Y| ≤ 3γ` (with `3γ ≤ P.lo / 4`),
`‖K_d(θ_Z - b)(z)‖ ≤ C₁ δ` and `‖D K_d(θ_Z - b)(z)‖ ≤ C₁ δ`,
uniformly in `d ≥ 1` and `λ > 0`.

Strategy:
1. Establish elementary properties of a strip profile `P.IsStrip`: `b` is even, `b = 1` on
   `[-lo, lo]`, `b = 0` outside `(-hi, hi)`, and `b` is globally `M_b`-Lipschitz.
2. Using `GraphOK P Z` and `ContinuousOn Z (univ ×ˢ P.E)`, prove that
   `g w = physScalar P lam Z w - P.b w.2` is continuous on `ℝ²`, supported in the vertical
   band `B = {w | lo / 2 ≤ |w.2| ≤ hi + lo / 2}`, and satisfies `|g w| ≤ M_b * δ` everywhere.
3. Prove the 2D band integral bound `∫_{w ∈ B} 1 / ((x₀ - w.1)² + c₀²) dw ≤ 2 * H * π / c₀`
   (uniform in `x₀`), and the ball domination inequality for `x ∈ Metric.ball z₀ (c₀ / 4)`.
4. Differentiate `nearPotential ϱ d g z = ∫ w, Gcut ϱ d (z - w) * g w` twice under the
   integral sign using `norm_fderiv_Gcut_le` and `norm_fderiv2_Gcut_le` from `GapAndKd.lean`,
   yielding both `‖Kd ϱ d g z‖ ≤ C₁ * δ` and `‖fderiv ℝ (Kd ϱ d g) z‖ ≤ C₁ * δ`.
-/
import Sqg.Strip.Finish.GapAndKd

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

/-! ### Part 1: Elementary properties of a strip profile `P.IsStrip` -/

lemma strip_b_hasDerivAt {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    HasDerivAt P.b (-P.p y) y := by
  rw [← hP.b_deriv y]
  exact (hP.b_smooth.differentiable (by simp) y).hasDerivAt

lemma strip_b_even {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.b (-y) = P.b y := by
  let g : ℝ → ℝ := fun t => P.b (-t) - P.b t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => P.b (-s)) (-P.p (-t) * (-1)) t :=
      (strip_b_hasDerivAt hP (-t)).comp t (hasDerivAt_neg t)
    have h2 := strip_b_hasDerivAt hP t
    have h0 : -P.p (-t) * (-1) - (-P.p t) = 0 := by
      simp [Profile.p, Real.sign_neg, hP.φ_even]
    convert h1.sub h2 using 1
    exact h0.symm
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) y 0
  have h0 : g 0 = 0 := by simp [g]
  linarith [hconst, h0]

lemma strip_p_eq_zero_of_abs {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (hy : |y| ∉ Ioo P.lo P.hi) : P.p y = 0 := by
  have hφ : P.φ y = 0 := by
    have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rwa [abs_of_nonneg h] at h1
    · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1
  simp [Profile.p, hφ]

lemma strip_b_eq_one {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.b y = 1 := by
  have hcont : Continuous (fun t => -P.p t) := by
    have : (fun t => -P.p t) = deriv P.b := funext fun t => (hP.b_deriv t).symm
    rw [this]; exact hP.b_smooth.continuous_deriv (by simp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P.b) (f' := fun t => -P.p t) (a := 0) (b := y)
    (fun t _ => strip_b_hasDerivAt hP t) (hcont.intervalIntegrable 0 y)
  have hzero : ∫ t in (0 : ℝ)..y, -P.p t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    have htabs : |t| ≤ P.lo := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; linarith [(abs_le.1 hy).2]
      · rw [abs_of_nonpos h2]; linarith [(abs_le.1 hy).1]
    simp [strip_p_eq_zero_of_abs hP (fun h => not_lt.2 htabs h.1)]
  rw [hzero, hP.b_zero] at hint
  linarith

lemma strip_b_eq_zero {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.b y = 0 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact hP.b_top y hy
  · rw [abs_of_nonpos h] at hy; rw [← strip_b_even hP, hP.b_top (-y) hy]

lemma strip_b_lip {P : Profile} (hP : P.IsStrip) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ y₁ y₂ : ℝ, |P.b y₁ - P.b y₂| ≤ Mb * |y₁ - y₂| := by
  have hcont : Continuous (deriv P.b) := hP.b_smooth.continuous_deriv (by simp)
  have hne : (Icc (-P.hi) P.hi).Nonempty := ⟨0, by linarith [hP.lo_pos, hP.lo_lt_hi], by linarith [hP.lo_pos, hP.lo_lt_hi]⟩
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont.norm.continuousOn
  refine ⟨‖deriv P.b y₀‖, norm_nonneg _, fun y₁ y₂ => ?_⟩
  have hbd : ∀ y : ℝ, ‖deriv P.b y‖ ≤ ‖deriv P.b y₀‖ := fun y => by
    by_cases hy : y ∈ Icc (-P.hi) P.hi
    · exact hy₀ hy
    · have hgt : P.hi < |y| := by
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h | h
        · rw [abs_of_neg (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
        · rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]; linarith
      have h0 : deriv P.b y = 0 := by
        rw [hP.b_deriv, strip_p_eq_zero_of_abs hP (fun h => not_lt.2 hgt.le h.2), neg_zero]
      rw [h0, norm_zero]; exact norm_nonneg _
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hP.b_smooth.differentiable (by simp) y))
    (fun y _ => hbd y) convex_univ (mem_univ y₂) (mem_univ y₁)
  simpa [Real.norm_eq_abs, abs_sub_comm] using hlip

/-! ### Part 2: Continuity, vertical band support, and uniform bound for `physScalar - b` -/

lemma Icc_pos_sub_E (P : Profile) (hP : P.IsStrip) : Icc P.lo P.hi ⊆ P.E := by
  intro y hy
  have hpos : 0 ≤ y := by linarith [hP.lo_pos, hy.1]
  simpa [Profile.E, abs_of_nonneg hpos] using hy

lemma Icc_neg_sub_E (P : Profile) (hP : P.IsStrip) : Icc (-P.hi) (-P.lo) ⊆ P.E := by
  intro y hy
  have hneg : y ≤ 0 := by linarith [hP.lo_pos, hy.2]
  refine ⟨?_, ?_⟩ <;> rw [abs_of_nonpos hneg] <;> linarith [hy.1, hy.2]

lemma mem_E_iff_union (P : Profile) (hP : P.IsStrip) (y : ℝ) :
    y ∈ P.E ↔ y ∈ Icc (-P.hi) (-P.lo) ∨ y ∈ Icc P.lo P.hi := by
  constructor
  · intro hy
    rcases le_total 0 y with h | h
    · right; rw [Profile.E, mem_ofPred_eq, abs_of_nonneg h] at hy; exact hy
    · left; rw [Profile.E, mem_ofPred_eq, abs_of_nonpos h] at hy; exact ⟨by linarith, by linarith⟩
  · rintro (h | h)
    · exact Icc_neg_sub_E P hP h
    · exact Icc_pos_sub_E P hP h

/-- Strict monotonicity `(y' - y) / 2 ≤ (y' + Z(x, y')) - (y + Z(x, y))` on each component of `E`. -/
lemma graphOK_mono_pos {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z)
    (x : ℝ) {y y' : ℝ} (hy : y ∈ Icc P.lo P.hi) (hy' : y' ∈ Icc P.lo P.hi) (hle : y ≤ y') :
    (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y)) := by
  have hprod : 0 < y * y' := mul_pos (by linarith [hP.lo_pos, hy.1]) (by linarith [hP.lo_pos, hy'.1])
  have hlip := hZ.lip x y (Icc_pos_sub_E P hP hy) y' (Icc_pos_sub_E P hP hy') hprod
  rw [abs_of_nonpos (by linarith : y - y' ≤ 0)] at hlip
  have habs := abs_le.mp hlip
  linarith

lemma graphOK_mono_neg {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z)
    (x : ℝ) {y y' : ℝ} (hy : y ∈ Icc (-P.hi) (-P.lo)) (hy' : y' ∈ Icc (-P.hi) (-P.lo)) (hle : y ≤ y') :
    (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y)) := by
  have hprod : 0 < y * y' := mul_pos_of_neg_of_neg (by linarith [hP.lo_pos, hy.2]) (by linarith [hP.lo_pos, hy'.2])
  have hlip := hZ.lip x y (Icc_neg_sub_E P hP hy) y' (Icc_neg_sub_E P hP hy') hprod
  rw [abs_of_nonpos (by linarith : y - y' ≤ 0)] at hlip
  have habs := abs_le.mp hlip
  linarith

/-- Clamped inverse `c` of a continuous monotone family `G(x, y)` on `[α, β]` is continuous on `ℝ²`. -/
lemma continuous_clamped_inv {α β : ℝ} (hαβ : α ≤ β) {G : ℝ × ℝ → ℝ}
    (hG_cont : ContinuousOn G (univ ×ˢ Icc α β))
    (hG_mono : ∀ x, ∀ y ∈ Icc α β, ∀ y' ∈ Icc α β, y ≤ y' → (y' - y) / 2 ≤ G (x, y') - G (x, y))
    {c : ℝ × ℝ → ℝ}
    (hc : ∀ p : ℝ × ℝ, ClampInv.IsClampInv G α β p.1 p.2 (c p)) :
    Continuous c := by
  -- Helper: `2`-Lipschitz estimate for any `c(p')` vs any `y ∈ [α, β]`
  have hlip : ∀ (p' : ℝ × ℝ) {y : ℝ}, y ∈ Icc α β →
      |c p' - y| ≤ 2 * |p'.2 - G (p'.1, y)| := by
    intro p' y hy
    obtain ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩ := hc p'
    · rw [hEq]
      rcases le_total (c p') y with h | h
      · have := hG_mono p'.1 (c p') hcI y hy h
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have := hG_mono p'.1 y hy (c p') hcI h
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [hα]
      have := hG_mono p'.1 α (left_mem_Icc.mpr hαβ) y hy hy.1
      rw [abs_of_nonpos (by linarith [hy.1]), abs_of_nonpos (by linarith [hy.1, this])]; linarith
    · rw [hβ]
      have := hG_mono p'.1 y hy β (right_mem_Icc.mpr hαβ) hy.2
      rw [abs_of_nonneg (by linarith [hy.2]), abs_of_nonneg (by linarith [hy.2, this])]; linarith
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩ := hc p
  · -- Interior / exact match case: `p.2 = G (p.1, c p)`
    have hcont_at : ContinuousAt (fun x : ℝ => G (x, c p)) p.1 := by
      have h1 : ContinuousWithinAt G (univ ×ˢ Icc α β) (p.1, c p) := hG_cont _ ⟨mem_univ _, hcI⟩
      have h2 : Continuous (fun x : ℝ => (x, c p)) := continuous_id.prodMk continuous_const
      have h3 : MapsTo (fun x : ℝ => (x, c p)) univ (univ ×ˢ Icc α β) := fun x _ => ⟨mem_univ _, hcI⟩
      exact (ContinuousWithinAt.comp (g := G) (f := fun x : ℝ => (x, c p)) h1 h2.continuousWithinAt h3).continuousAt univ_mem
    obtain ⟨δ₁, hδ₁, hGclose⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 4) (by linarith)
    refine ⟨min δ₁ (ε / 4), lt_min hδ₁ (by linarith), fun p' hp' => ?_⟩
    rw [Real.dist_eq]
    have hdist1 : dist p'.1 p.1 < δ₁ := (le_max_left _ _).trans_lt (hp'.trans_le (min_le_left _ _))
    have hdist2 : |p'.2 - p.2| < ε / 4 := by
      simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hp'.trans_le (min_le_right _ _))
    have hGlt : |G (p'.1, c p) - G (p.1, c p)| < ε / 4 := by
      simpa [Real.dist_eq] using hGclose hdist1
    calc |c p' - c p|
        ≤ 2 * |p'.2 - G (p'.1, c p)| := hlip p' hcI
      _ = 2 * |(p'.2 - p.2) - (G (p'.1, c p) - G (p.1, c p))| := by rw [← hEq]; ring_nf
      _ ≤ 2 * (|p'.2 - p.2| + |G (p'.1, c p) - G (p.1, c p)|) := by
          gcongr; exact abs_sub _ _
      _ < 2 * (ε / 4 + ε / 4) := by linarith
      _ = ε := by ring
  · -- Lower clamped case: `c p = α` and `p.2 < G (p.1, α)`
    have hcont_at : ContinuousAt (fun x : ℝ => G (x, α)) p.1 := by
      have h1 : ContinuousWithinAt G (univ ×ˢ Icc α β) (p.1, α) :=
        hG_cont _ ⟨mem_univ _, left_mem_Icc.mpr hαβ⟩
      have h2 : Continuous (fun x : ℝ => (x, α)) := continuous_id.prodMk continuous_const
      have h3 : MapsTo (fun x : ℝ => (x, α)) univ (univ ×ˢ Icc α β) :=
        fun x _ => ⟨mem_univ _, left_mem_Icc.mpr hαβ⟩
      exact (ContinuousWithinAt.comp (g := G) (f := fun x : ℝ => (x, α)) h1 h2.continuousWithinAt h3).continuousAt univ_mem
    let gap := G (p.1, α) - p.2
    have hgap : 0 < gap := by linarith
    obtain ⟨δ₁, hδ₁, hGclose⟩ := Metric.continuousAt_iff.mp hcont_at (gap / 2) (by linarith)
    refine ⟨min δ₁ (gap / 2), lt_min hδ₁ (by linarith), fun p' hp' => ?_⟩
    have hdist1 : dist p'.1 p.1 < δ₁ := (le_max_left _ _).trans_lt (hp'.trans_le (min_le_left _ _))
    have hdist2 : |p'.2 - p.2| < gap / 2 := by
      simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hp'.trans_le (min_le_right _ _))
    have hGlt : |G (p'.1, α) - G (p.1, α)| < gap / 2 := by
      simpa [Real.dist_eq] using hGclose hdist1
    have hlt' : p'.2 < G (p'.1, α) := by
      have h1 := (abs_lt.mp hdist2).2
      have h2 := (abs_lt.mp hGlt).1
      linarith
    -- Since `p'.2 < G (p'.1, α)` and `G` is increasing on `[α, β]`, `c p' = α`!
    have hcp' : c p' = α := by
      obtain ⟨hcI', hEq' | ⟨hα', _⟩ | ⟨hβ', hgt'⟩⟩ := hc p'
      · have hmono := hG_mono p'.1 α (left_mem_Icc.mpr hαβ) (c p') hcI' hcI'.1
        linarith [hcI'.1]
      · exact hα'
      · have hmono := hG_mono p'.1 α (left_mem_Icc.mpr hαβ) β (right_mem_Icc.mpr hαβ) hαβ
        linarith
    rw [hcp', hα, dist_self]; exact hε
  · -- Upper clamped case: `c p = β` and `G (p.1, β) < p.2`
    have hcont_at : ContinuousAt (fun x : ℝ => G (x, β)) p.1 := by
      have h1 : ContinuousWithinAt G (univ ×ˢ Icc α β) (p.1, β) :=
        hG_cont _ ⟨mem_univ _, right_mem_Icc.mpr hαβ⟩
      have h2 : Continuous (fun x : ℝ => (x, β)) := continuous_id.prodMk continuous_const
      have h3 : MapsTo (fun x : ℝ => (x, β)) univ (univ ×ˢ Icc α β) :=
        fun x _ => ⟨mem_univ _, right_mem_Icc.mpr hαβ⟩
      exact (ContinuousWithinAt.comp (g := G) (f := fun x : ℝ => (x, β)) h1 h2.continuousWithinAt h3).continuousAt univ_mem
    let gap := p.2 - G (p.1, β)
    have hgap : 0 < gap := by linarith
    obtain ⟨δ₁, hδ₁, hGclose⟩ := Metric.continuousAt_iff.mp hcont_at (gap / 2) (by linarith)
    refine ⟨min δ₁ (gap / 2), lt_min hδ₁ (by linarith), fun p' hp' => ?_⟩
    have hdist1 : dist p'.1 p.1 < δ₁ := (le_max_left _ _).trans_lt (hp'.trans_le (min_le_left _ _))
    have hdist2 : |p'.2 - p.2| < gap / 2 := by
      simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (hp'.trans_le (min_le_right _ _))
    have hGlt : |G (p'.1, β) - G (p.1, β)| < gap / 2 := by
      simpa [Real.dist_eq] using hGclose hdist1
    have hgt' : G (p'.1, β) < p'.2 := by
      have h1 := (abs_lt.mp hdist2).1
      have h2 := (abs_lt.mp hGlt).2
      linarith
    have hcp' : c p' = β := by
      obtain ⟨hcI', hEq' | ⟨hα', hlt'⟩ | ⟨hβ', _⟩⟩ := hc p'
      · have hmono := hG_mono p'.1 (c p') hcI' β (right_mem_Icc.mpr hαβ) hcI'.2
        linarith [hcI'.2]
      · have hmono := hG_mono p'.1 α (left_mem_Icc.mpr hαβ) β (right_mem_Icc.mpr hαβ) hαβ
        linarith
      · exact hβ'
    rw [hcp', hβ, dist_self]; exact hε

/-- Evaluation of `graphScalar P Z (x, Y)` in terms of the positive/negative clamped inverses. -/
lemma graphScalar_eq_clamped {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hZ : GraphOK P Z) (x Y : ℝ) :
    (0 ≤ Y → ∀ c, ClampInv.IsClampInv (fun q => q.2 + Z q) P.lo P.hi x Y c →
      graphScalar P Z (x, Y) = P.b c) ∧
    (Y ≤ 0 → ∀ c, ClampInv.IsClampInv (fun q => q.2 + Z q) (-P.hi) (-P.lo) x Y c →
      graphScalar P Z (x, Y) = P.b c) := by
  have hE_bdd : BddAbove {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} :=
    ⟨P.hi, fun y hy => (abs_le.mp hy.1.2).2⟩
  constructor
  · intro hY c hc
    -- For every `y ∈ [-hi, -lo]`, `y + Z (x, y) ≤ -lo/2 < 0 ≤ Y`
    have hneg_mem : ∀ y ∈ Icc (-P.hi) (-P.lo), y ∈ P.E ∧ y + Z (x, y) ≤ Y := fun y hy => by
      have hE := Icc_neg_sub_E P hP hy
      have hsm := (abs_le.mp (hZ.small x y hE)).2
      exact ⟨hE, by linarith [hy.2, hP.lo_pos]⟩
    have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y :=
      ⟨-P.lo, hneg_mem (-P.lo) (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))⟩
    rcases hc with ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩
    · unfold graphScalar
      dsimp only
      split_ifs
      -- `Y = c + Z (x, c)` with `c ∈ [lo, hi]`
      have hsSup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = c := by
        apply le_antisymm
        · refine csSup_le ⟨-P.lo, hneg_mem (-P.lo) (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))⟩ ?_
          intro y hy
          rcases (mem_E_iff_union P hP y).mp hy.1 with hneg | hpos
          · linarith [hneg.2, hcI.1, hP.lo_pos]
          · by_contra hgt_c
            push Not at hgt_c
            have := graphOK_mono_pos hP hZ x hcI hpos hgt_c.le
            linarith [hy.2]
        · exact le_csSup hE_bdd ⟨Icc_pos_sub_E P hP hcI, by linarith⟩
      rw [hsSup]
    · unfold graphScalar
      dsimp only
      split_ifs
      -- `c = lo` and `Y < lo + Z (x, lo)`
      have hsSup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = -P.lo := by
        apply le_antisymm
        · refine csSup_le ⟨-P.lo, hneg_mem (-P.lo) (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))⟩ ?_
          intro y hy
          rcases (mem_E_iff_union P hP y).mp hy.1 with hneg | hpos
          · exact hneg.2
          · have := graphOK_mono_pos hP hZ x (left_mem_Icc.mpr hP.lo_lt_hi.le) hpos hpos.1
            linarith [hy.2, hpos.1]
        · exact le_csSup hE_bdd (hneg_mem (-P.lo) (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi])))
      rw [hsSup, hα, strip_b_even hP]
    · unfold graphScalar
      dsimp only
      split_ifs
      -- `c = hi` and `hi + Z (x, hi) < Y`
      have hsSup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = P.hi := by
        apply le_antisymm
        · refine csSup_le ⟨P.hi, Icc_pos_sub_E P hP (right_mem_Icc.mpr hP.lo_lt_hi.le), hgt.le⟩ ?_
          intro y hy; exact (abs_le.mp hy.1.2).2
        · exact le_csSup hE_bdd ⟨Icc_pos_sub_E P hP (right_mem_Icc.mpr hP.lo_lt_hi.le), hgt.le⟩
      rw [hsSup, hβ]
  · intro hY c hc
    -- For every `y ∈ [lo, hi]`, `y + Z (x, y) ≥ lo/2 > 0 ≥ Y`
    have hpos_not : ∀ y ∈ Icc P.lo P.hi, ¬(y + Z (x, y) ≤ Y) := fun y hy => by
      have hE := Icc_pos_sub_E P hP hy
      have hsm := (abs_le.mp (hZ.small x y hE)).1
      linarith [hy.1, hP.lo_pos]
    rcases hc with ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩
    · -- `Y = c + Z (x, c)` with `c ∈ [-hi, -lo]`
      have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨c, Icc_neg_sub_E P hP hcI, by linarith⟩
      unfold graphScalar
      dsimp only
      split_ifs
      have hsSup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = c := by
        apply le_antisymm
        · refine csSup_le ⟨c, Icc_neg_sub_E P hP hcI, by linarith⟩ ?_
          intro y hy
          rcases (mem_E_iff_union P hP y).mp hy.1 with hneg | hpos
          · by_contra hgt_c
            push Not at hgt_c
            have := graphOK_mono_neg hP hZ x hcI hneg hgt_c.le
            linarith [hy.2]
          · exact absurd hy.2 (hpos_not y hpos)
        · exact le_csSup hE_bdd ⟨Icc_neg_sub_E P hP hcI, by linarith⟩
      rw [hsSup]
    · -- `c = -hi` and `Y < -hi + Z (x, -hi)`
      have hnot : ¬(∃ y ∈ P.E, y + Z (x, y) ≤ Y) := by
        rintro ⟨y, hyE, hyY⟩
        rcases (mem_E_iff_union P hP y).mp hyE with hneg | hpos
        · have := graphOK_mono_neg hP hZ x (left_mem_Icc.mpr (by linarith [hP.lo_lt_hi])) hneg hneg.1
          linarith [hneg.1]
        · exact hpos_not y hpos hyY
      unfold graphScalar
      dsimp only
      split_ifs
      rw [hα, strip_b_even hP]
    · -- `c = -lo` and `-lo + Z (x, -lo) < Y`
      have hmem : (-P.lo) ∈ P.E ∧ (-P.lo) + Z (x, -P.lo) ≤ Y :=
        ⟨Icc_neg_sub_E P hP (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi])), hgt.le⟩
      have hne : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨-P.lo, hmem⟩
      unfold graphScalar
      dsimp only
      split_ifs
      have hsSup : sSup {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = -P.lo := by
        apply le_antisymm
        · refine csSup_le ⟨-P.lo, hmem⟩ ?_
          intro y hy
          rcases (mem_E_iff_union P hP y).mp hy.1 with hneg | hpos
          · exact hneg.2
          · exact absurd hy.2 (hpos_not y hpos)
        · exact le_csSup hE_bdd hmem
      rw [hsSup, hβ]

/-- All three key properties of `g w = physScalar P lam Z w - P.b w.2`:
1. `Continuous g`
2. Support in `P.lo / 2 ≤ |w.2| ≤ P.hi + P.lo / 2`
3. Uniform bound `|g w| ≤ Mb * δ`. -/
lemma physScalar_sub_b_props {P : Profile} (hP : P.IsStrip) {Mb : ℝ} (hMb_nn : 0 ≤ Mb)
    (hMb : ∀ y₁ y₂, |P.b y₁ - P.b y₂| ≤ Mb * |y₁ - y₂|)
    {lam δ : ℝ} {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z)
    (hZcont : ContinuousOn Z (univ ×ˢ P.E))
    (hZbd : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |Z p| ≤ δ) :
    let g : ℝ × ℝ → ℝ := fun w => physScalar P lam Z w - P.b w.2
    Continuous g ∧
    (∀ w : ℝ × ℝ, |w.2| < P.lo / 2 ∨ P.hi + P.lo / 2 < |w.2| → g w = 0) ∧
    (∀ w : ℝ × ℝ, |g w| ≤ Mb * δ) := by
  intro g
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _)
    (hZbd (0, P.lo) (Icc_pos_sub_E P hP (left_mem_Icc.mpr hP.lo_lt_hi.le)))
  -- Construct continuous clamped inverses `c₊` on `[lo, hi]` and `c₋` on `[-hi, -lo]`
  let G : ℝ × ℝ → ℝ := fun q => q.2 + Z q
  have hG_pos_cont : ContinuousOn G (univ ×ˢ Icc P.lo P.hi) :=
    continuous_snd.continuousOn.add (hZcont.mono (Set.prod_mono Subset.rfl (Icc_pos_sub_E P hP)))
  have hG_neg_cont : ContinuousOn G (univ ×ˢ Icc (-P.hi) (-P.lo)) :=
    continuous_snd.continuousOn.add (hZcont.mono (Set.prod_mono Subset.rfl (Icc_neg_sub_E P hP)))
  have hex_pos : ∀ p : ℝ × ℝ, ∃ c, ClampInv.IsClampInv G P.lo P.hi p.1 p.2 c := fun p =>
    ClampInv.exists_isClampInv hP.lo_lt_hi.le
      (hG_pos_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨mem_univ _, hy⟩)) p.2
  have hex_neg : ∀ p : ℝ × ℝ, ∃ c, ClampInv.IsClampInv G (-P.hi) (-P.lo) p.1 p.2 c := fun p =>
    ClampInv.exists_isClampInv (by linarith [hP.lo_lt_hi])
      (hG_neg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨mem_univ _, hy⟩)) p.2
  let cpos : ℝ × ℝ → ℝ := fun p => Classical.choose (hex_pos p)
  let cneg : ℝ × ℝ → ℝ := fun p => Classical.choose (hex_neg p)
  have hcpos : ∀ p, ClampInv.IsClampInv G P.lo P.hi p.1 p.2 (cpos p) :=
    fun p => Classical.choose_spec (hex_pos p)
  have hcneg : ∀ p, ClampInv.IsClampInv G (-P.hi) (-P.lo) p.1 p.2 (cneg p) :=
    fun p => Classical.choose_spec (hex_neg p)
  have hcpos_cont : Continuous cpos :=
    continuous_clamped_inv hP.lo_lt_hi.le hG_pos_cont (fun x _ hy _ hy' hle => graphOK_mono_pos hP hZ x hy hy' hle) hcpos
  have hcneg_cont : Continuous cneg :=
    continuous_clamped_inv (by linarith [hP.lo_lt_hi]) hG_neg_cont (fun x _ hy _ hy' hle => graphOK_mono_neg hP hZ x hy hy' hle) hcneg
  -- Continuity of `graphScalar P Z` via gluing along `Y = 0`
  have hgs_cont : Continuous (graphScalar P Z) := by
    have hclosed_pos : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have hclosed_neg : IsClosed {p : ℝ × ℝ | p.2 ≤ 0} :=
      isClosed_le continuous_snd continuous_const
    have hcov : {p : ℝ × ℝ | 0 ≤ p.2} ∪ {p : ℝ × ℝ | p.2 ≤ 0} = univ := by
      ext p; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed_pos hclosed_neg
    · exact (hP.b_smooth.continuous.comp hcpos_cont).continuousOn.congr fun p hp =>
        (graphScalar_eq_clamped hP hZ p.1 p.2).1 hp (cpos p) (hcpos p)
    · exact (hP.b_smooth.continuous.comp hcneg_cont).continuousOn.congr fun p hp =>
        (graphScalar_eq_clamped hP hZ p.1 p.2).2 hp (cneg p) (hcneg p)
  have hg_cont : Continuous g :=
    (hgs_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)).sub
      (hP.b_smooth.continuous.comp continuous_snd)
  -- Support outside `P.lo / 2 ≤ |w.2| ≤ P.hi + P.lo / 2`
  have hg_supp : ∀ w : ℝ × ℝ, |w.2| < P.lo / 2 ∨ P.hi + P.lo / 2 < |w.2| → g w = 0 := by
    intro w hw
    rcases hw with hlt | hgt
    · -- `|w.2| < P.lo / 2`: `graphScalar = 1 = P.b w.2`
      have hb1 : P.b w.2 = 1 := strip_b_eq_one hP (by linarith [hP.lo_pos])
      have hgs1 : physScalar P lam Z w = 1 := by
        unfold physScalar
        rcases le_total 0 w.2 with h0 | h0
        · rw [(graphScalar_eq_clamped hP hZ (lam * w.1) w.2).1 h0 P.lo
              ⟨left_mem_Icc.mpr hP.lo_lt_hi.le, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩]
          · exact strip_b_eq_one hP (by rw [abs_of_pos hP.lo_pos])
          · have hsm := (abs_le.mp (hZ.small (lam * w.1) P.lo (Icc_pos_sub_E P hP (left_mem_Icc.mpr hP.lo_lt_hi.le)))).1
            have hw2 : w.2 < P.lo / 2 := by rw [abs_of_nonneg h0] at hlt; exact hlt
            linarith
        · rw [(graphScalar_eq_clamped hP hZ (lam * w.1) w.2).2 h0 (-P.lo)
              ⟨right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]), Or.inr (Or.inr ⟨rfl, ?_⟩)⟩]
          · exact strip_b_eq_one hP (by rw [abs_neg, abs_of_pos hP.lo_pos])
          · have hsm := (abs_le.mp (hZ.small (lam * w.1) (-P.lo) (Icc_neg_sub_E P hP (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))))).2
            have hw2 : -(P.lo / 2) < w.2 := by rw [abs_of_nonpos h0] at hlt; linarith
            linarith
      simp [g, hgs1, hb1]
    · -- `P.hi + P.lo / 2 < |w.2|`: `graphScalar = 0 = P.b w.2`
      have hb0 : P.b w.2 = 0 := strip_b_eq_zero hP (by linarith [hP.lo_pos])
      have hgs0 : physScalar P lam Z w = 0 := by
        unfold physScalar
        rcases le_total 0 w.2 with h0 | h0
        · rw [(graphScalar_eq_clamped hP hZ (lam * w.1) w.2).1 h0 P.hi
              ⟨right_mem_Icc.mpr hP.lo_lt_hi.le, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩]
          · exact strip_b_eq_zero hP (by rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])])
          · have hsm := (abs_le.mp (hZ.small (lam * w.1) P.hi (Icc_pos_sub_E P hP (right_mem_Icc.mpr hP.lo_lt_hi.le)))).2
            have hw2 : P.hi + P.lo / 2 < w.2 := by rw [abs_of_nonneg h0] at hgt; exact hgt
            linarith
        · rw [(graphScalar_eq_clamped hP hZ (lam * w.1) w.2).2 h0 (-P.hi)
              ⟨left_mem_Icc.mpr (by linarith [hP.lo_lt_hi]), Or.inr (Or.inl ⟨rfl, ?_⟩)⟩]
          · exact strip_b_eq_zero hP (by rw [abs_neg, abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])])
          · have hsm := (abs_le.mp (hZ.small (lam * w.1) (-P.hi) (Icc_neg_sub_E P hP (left_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))))).1
            have hw2 : w.2 < -(P.hi + P.lo / 2) := by rw [abs_of_nonpos h0] at hgt; linarith
            linarith
      simp [g, hgs0, hb0]
  -- Pointwise bound `|g w| ≤ Mb * δ`
  have hg_bd : ∀ w : ℝ × ℝ, |g w| ≤ Mb * δ := by
    intro w
    let x := lam * w.1
    rcases le_total 0 w.2 with h0 | h0
    · -- `w.2 ≥ 0`
      rw [show g w = P.b (cpos (x, w.2)) - P.b w.2 by
        simp only [g, physScalar]
        rw [(graphScalar_eq_clamped hP hZ x w.2).1 h0 (cpos (x, w.2)) (hcpos (x, w.2))]]
      obtain ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩ := hcpos (x, w.2)
      · -- `w.2 = c + Z(x, c)`
        have hdiff : |cpos (x, w.2) - w.2| ≤ δ := by
          have : cpos (x, w.2) - w.2 = -Z (x, cpos (x, w.2)) := by dsimp [G] at hEq; linarith
          rw [this, abs_neg]
          exact hZbd (x, cpos (x, w.2)) (Icc_pos_sub_E P hP hcI)
        exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
      · -- `c = lo` and `w.2 < lo + Z(x, lo)`
        rw [hα]
        rcases le_total w.2 P.lo with hwlo | hwlo
        · rw [strip_b_eq_one hP (by rw [abs_of_pos hP.lo_pos]),
            strip_b_eq_one hP (by rw [abs_of_nonneg h0]; exact hwlo), sub_self, abs_zero]
          exact mul_nonneg hMb_nn hδ
        · have hZlo := (abs_le.mp (hZbd (x, P.lo) (Icc_pos_sub_E P hP (left_mem_Icc.mpr hP.lo_lt_hi.le)))).2
          have hdiff : |P.lo - w.2| ≤ δ := by
            dsimp [G] at hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
      · -- `c = hi` and `hi + Z(x, hi) < w.2`
        rw [hβ]
        rcases le_total P.hi w.2 with hwhi | hwhi
        · rw [strip_b_eq_zero hP (by rw [abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]),
            strip_b_eq_zero hP (by rw [abs_of_nonneg h0]; exact hwhi), sub_self, abs_zero]
          exact mul_nonneg hMb_nn hδ
        · have hZhi := (abs_le.mp (hZbd (x, P.hi) (Icc_pos_sub_E P hP (right_mem_Icc.mpr hP.lo_lt_hi.le)))).1
          have hdiff : |P.hi - w.2| ≤ δ := by
            dsimp [G] at hgt
            rw [abs_of_nonneg (by linarith)]; linarith
          exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
    · -- `w.2 ≤ 0`
      rw [show g w = P.b (cneg (x, w.2)) - P.b w.2 by
        simp only [g, physScalar]
        rw [(graphScalar_eq_clamped hP hZ x w.2).2 h0 (cneg (x, w.2)) (hcneg (x, w.2))]]
      obtain ⟨hcI, hEq | ⟨hα, hlt⟩ | ⟨hβ, hgt⟩⟩ := hcneg (x, w.2)
      · have hdiff : |cneg (x, w.2) - w.2| ≤ δ := by
          have : cneg (x, w.2) - w.2 = -Z (x, cneg (x, w.2)) := by dsimp [G] at hEq; linarith
          rw [this, abs_neg]
          exact hZbd (x, cneg (x, w.2)) (Icc_neg_sub_E P hP hcI)
        exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
      · -- `c = -hi` and `w.2 < -hi + Z(x, -hi)`
        rw [hα]
        rcases le_total w.2 (-P.hi) with hwhi | hwhi
        · rw [strip_b_eq_zero hP (by rw [abs_neg, abs_of_pos (by linarith [hP.lo_pos, hP.lo_lt_hi])]),
            strip_b_eq_zero hP (by rw [abs_of_nonpos h0]; linarith), sub_self, abs_zero]
          exact mul_nonneg hMb_nn hδ
        · have hZhi := (abs_le.mp (hZbd (x, -P.hi) (Icc_neg_sub_E P hP (left_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))))).2
          have hdiff : |-P.hi - w.2| ≤ δ := by
            dsimp [G] at hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
      · -- `c = -lo` and `-lo + Z(x, -lo) < w.2`
        rw [hβ]
        rcases le_total (-P.lo) w.2 with hwlo | hwlo
        · rw [strip_b_eq_one hP (by rw [abs_neg, abs_of_pos hP.lo_pos]),
            strip_b_eq_one hP (by rw [abs_of_nonpos h0]; linarith), sub_self, abs_zero]
          exact mul_nonneg hMb_nn hδ
        · have hZlo := (abs_le.mp (hZbd (x, -P.lo) (Icc_neg_sub_E P hP (right_mem_Icc.mpr (by linarith [hP.lo_lt_hi]))))).1
          have hdiff : |-P.lo - w.2| ≤ δ := by
            dsimp [G] at hgt
            rw [abs_of_nonneg (by linarith)]; linarith
          exact (hMb _ _).trans (mul_le_mul_of_nonneg_left hdiff hMb_nn)
  exact ⟨hg_cont, hg_supp, hg_bd⟩

/-! ### Part 3: 2D band integral `∫_{|w₂| ≤ H} 1 / ((x₀ - w₁)² + c₀²) dw = 2 H π / c₀` -/

lemma integral_inv_sq_add_sq {c₀ : ℝ} (hc₀ : 0 < c₀) (x₀ : ℝ) :
    Integrable (fun t : ℝ => 1 / ((x₀ - t) ^ 2 + c₀ ^ 2)) volume ∧
    ∫ t : ℝ, 1 / ((x₀ - t) ^ 2 + c₀ ^ 2) = π / c₀ := by
  have hbase : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  -- Change of variables `t = x₀ - c₀ * u`, i.e., `u = (x₀ - t) / c₀`
  have h1 : Integrable (fun t : ℝ => (1 + ((x₀ - t) / c₀) ^ 2)⁻¹) volume := by
    have hcomp : Integrable (fun t : ℝ => (1 + (c₀⁻¹ * (x₀ - t)) ^ 2)⁻¹) volume := by
      have hmul := hbase.comp_mul_left' (inv_ne_zero hc₀.ne')
      have hsub := hmul.comp_sub_left x₀
      exact hsub
    convert hcomp using 1
    funext t; rw [div_eq_inv_mul]
  have heq : (fun t : ℝ => 1 / ((x₀ - t) ^ 2 + c₀ ^ 2)) =
      fun t => c₀ ^ (-2 : ℤ) * (1 + ((x₀ - t) / c₀) ^ 2)⁻¹ := by
    funext t
    have hc2 : c₀ ^ 2 ≠ 0 := pow_ne_zero 2 hc₀.ne'
    rw [zpow_neg, zpow_two, one_div]
    field_simp [hc₀.ne']
    ring
  rw [heq]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hint : ∫ t : ℝ, (1 + ((x₀ - t) / c₀) ^ 2)⁻¹ = c₀ * π := by
    have hsub := MeasureTheory.integral_sub_left_eq_self
      (fun s : ℝ => (1 + (s / c₀) ^ 2)⁻¹) volume x₀
    rw [hsub]
    have hdiv : (fun s : ℝ => (1 + (s / c₀) ^ 2)⁻¹) = fun s => (1 + (c₀⁻¹ * s) ^ 2)⁻¹ := by
      funext s; rw [div_eq_inv_mul]
    have harctan : ∫ u : ℝ, (1 + u ^ 2)⁻¹ = π := by
      have h := integral_of_hasDerivAt_of_tendsto (fun u => Real.hasDerivAt_arctan u)
        (by simpa only [one_div] using hbase)
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
      simpa only [one_div] using (show ∫ u : ℝ, 1 / (1 + u ^ 2) = π by linarith)
    rw [hdiv, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹) c₀⁻¹,
      harctan, smul_eq_mul, inv_inv, abs_of_pos hc₀]
  rw [hint, zpow_neg, zpow_two]
  field_simp [hc₀.ne']

/-- Integrability and exact value of `w ↦ 1_{|w.2| ≤ H} / ((x₀ - w.1)² + c₀²)` on `ℝ²`. -/
lemma integral_band_lorentzian {H c₀ : ℝ} (hH : 0 < H) (hc₀ : 0 < c₀) (x₀ : ℝ) :
    let B : Set (ℝ × ℝ) := {w | |w.2| ≤ H}
    Integrable (B.indicator (fun w : ℝ × ℝ => 1 / ((x₀ - w.1) ^ 2 + c₀ ^ 2))) volume ∧
    ∫ w : ℝ × ℝ, B.indicator (fun w : ℝ × ℝ => 1 / ((x₀ - w.1) ^ 2 + c₀ ^ 2)) w =
      2 * H * π / c₀ := by
  intro B
  obtain ⟨h1_int, h1_val⟩ := integral_inv_sq_add_sq hc₀ x₀
  have h2_int : Integrable ((Icc (-H) H).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hprod_eq : B.indicator (fun w : ℝ × ℝ => 1 / ((x₀ - w.1) ^ 2 + c₀ ^ 2)) =
      fun w : ℝ × ℝ => (1 / ((x₀ - w.1) ^ 2 + c₀ ^ 2)) *
        (Icc (-H) H).indicator (fun _ : ℝ => (1 : ℝ)) w.2 := by
    funext w
    by_cases hw : |w.2| ≤ H
    · have hm1 : w ∈ B := hw
      have hm2 : w.2 ∈ Icc (-H) H := abs_le.mp hw
      rw [indicator_of_mem hm1, indicator_of_mem hm2, mul_one]
    · have hm1 : w ∉ B := hw
      have hm2 : w.2 ∉ Icc (-H) H := fun h => hw (abs_le.mpr h)
      rw [indicator_of_notMem hm1, indicator_of_notMem hm2, mul_zero]
  rw [hprod_eq]
  have hint : Integrable (fun w : ℝ × ℝ => (1 / ((x₀ - w.1) ^ 2 + c₀ ^ 2)) *
      (Icc (-H) H).indicator (fun _ : ℝ => (1 : ℝ)) w.2) volume := by
    rw [Measure.volume_eq_prod]
    exact h1_int.mul_prod h2_int
  refine ⟨hint, ?_⟩
  rw [Measure.volume_eq_prod]
  dsimp only
  rw [MeasureTheory.integral_prod_mul (f := fun t => 1 / ((x₀ - t) ^ 2 + c₀ ^ 2))
    (g := (Icc (-H) H).indicator (fun _ : ℝ => (1 : ℝ)))]
  have h2_val : ∫ y : ℝ, (Icc (-H) H).indicator (fun _ : ℝ => (1 : ℝ)) y = 2 * H := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [h1_val, h2_val]; ring

/-! ### Part 4: Differentiating `nearPotential` twice in the gap & `gap_est_core` -/

/-- Geometric separation inequality on `Metric.ball z₀ (c₀ / 4)`. -/
lemma ball_gap_sep {γ lo c₀ : ℝ} (hc₀ : c₀ = lo / 8) (hlo : 0 < lo) (hγ' : 3 * γ ≤ lo / 4)
    {z₀ x w : ℝ × ℝ} (hz₀ : |z₀.2| ≤ 3 * γ + c₀ / 4) (hx : x ∈ Metric.ball z₀ (c₀ / 4))
    (hw : lo / 2 ≤ |w.2|) :
    c₀ ≤ |x.2 - w.2| ∧
    x - w ≠ 0 ∧
    1 / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ≤ 2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2) ∧
    1 / √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ^ 3 ≤ (2 / c₀) / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2) := by
  have hc₀_pos : 0 < c₀ := by linarith
  have hdx1 : |x.1 - z₀.1| < c₀ / 4 := by
    simpa [Real.dist_eq] using (le_max_left _ _).trans_lt (Metric.mem_ball.mp hx)
  have hdx2 : |x.2 - z₀.2| < c₀ / 4 := by
    simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (Metric.mem_ball.mp hx)
  have hx2 : |x.2| ≤ 3 * γ + c₀ / 2 := by
    calc |x.2| = |(x.2 - z₀.2) + z₀.2| := by ring_nf
      _ ≤ |x.2 - z₀.2| + |z₀.2| := abs_add_le _ _
      _ ≤ c₀ / 4 + (3 * γ + c₀ / 4) := by linarith
      _ = 3 * γ + c₀ / 2 := by ring
  have hsep : c₀ ≤ |x.2 - w.2| := by
    have htri : |w.2| - |x.2| ≤ |x.2 - w.2| := by
      have := abs_sub_abs_le_abs_sub w.2 x.2
      rwa [abs_sub_comm] at this
    linarith
  have hne : x - w ≠ 0 := by
    intro h0
    have h2 : x.2 - w.2 = 0 := congrArg Prod.snd h0
    rw [h2, abs_zero] at hsep; linarith
  have hsq2 : c₀ ^ 2 ≤ (x.2 - w.2) ^ 2 := by
    rw [← sq_abs (x.2 - w.2)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hc₀_pos, abs_abs]; exact hsep)
  have hsq1 : (z₀.1 - w.1) ^ 2 ≤ 2 * (x.1 - w.1) ^ 2 + 2 * (c₀ / 4) ^ 2 := by
    have heq : z₀.1 - w.1 = (x.1 - w.1) - (x.1 - z₀.1) := by ring
    rw [heq]
    have hsq_dx : (x.1 - z₀.1) ^ 2 ≤ (c₀ / 4) ^ 2 := by
      have habs := abs_le.mp hdx1.le
      nlinarith
    nlinarith [sq_nonneg ((x.1 - w.1) + (x.1 - z₀.1))]
  have hden_pos : 0 < (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 := by nlinarith
  have hden_le : (z₀.1 - w.1) ^ 2 + c₀ ^ 2 ≤ 2 * ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
    nlinarith
  have hinv1 : 1 / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ≤ 2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    linarith
  have hsqrt_ge : c₀ ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
    calc c₀ = √(c₀ ^ 2) := (Real.sqrt_sq hc₀_pos.le).symm
      _ ≤ √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.1 - w.1)])
  have hinv3 : 1 / √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ^ 3 ≤
      (2 / c₀) / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2) := by
    have hcube : √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ^ 3 =
        √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) * ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) := by
      rw [pow_succ, pow_two, mul_assoc, Real.mul_self_sqrt hden_pos.le]
    rw [hcube]
    calc 1 / (√((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) * ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2))
        ≤ 1 / (c₀ * ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2)) :=
          one_div_le_one_div_of_le (mul_pos hc₀_pos hden_pos) (mul_le_mul_of_nonneg_right hsqrt_ge hden_pos.le)
      _ = (1 / c₀) * (1 / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2)) := by rw [one_div_mul_one_div]
      _ ≤ (1 / c₀) * (2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv1 (by positivity)
      _ = (2 / c₀) / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2) := by ring
  exact ⟨hsep, hne, hinv1, hinv3⟩

/-- **Complete proof of `gap_est`** (`(e:gapest)`, `sqg.tex` lines 2516–2521). -/
theorem gap_est_core (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (γ : ℝ) (_hγ : 0 < γ)
    (hγ' : 3 * γ ≤ P.lo / 4) :
    ∃ C₁ d₀ : ℝ, ∀ (d lam δ : ℝ) (Z : ℝ × ℝ → ℝ), d₀ ≤ d → 0 < lam → GraphOK P Z →
      ContinuousOn Z (univ ×ˢ P.E) → (∀ p : ℝ × ℝ, p.2 ∈ P.E → |Z p| ≤ δ) →
      ∀ z : ℝ × ℝ, |z.2| ≤ 3 * γ →
        ‖Kd ϱ d (fun w => physScalar P lam Z w - P.b w.2) z‖ ≤ C₁ * δ ∧
        ‖fderiv ℝ (Kd ϱ d (fun w => physScalar P lam Z w - P.b w.2)) z‖ ≤ C₁ * δ := by
  obtain ⟨Mb, hMb_nn, hMb⟩ := strip_b_lip hP
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := norm_fderiv_Gcut_le ϱ
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := norm_fderiv2_Gcut_le ϱ
  let c₀ : ℝ := P.lo / 8
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith [hP.lo_pos]
  let H : ℝ := P.hi + P.lo / 2
  have hH : 0 < H := by dsimp [H]; linarith [hP.lo_pos, hP.lo_lt_hi]
  let C₁ : ℝ := max (4 * H * π * K₁ * Mb / c₀) (4 * H * π * K₂ * Mb / c₀ ^ 2)
  refine ⟨C₁, 1, fun d lam δ Z hd _hlam hZ hZcont hZbd => ?_⟩
  have hd0 : 0 < d := by linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _)
    (hZbd (0, P.lo) (Icc_pos_sub_E P hP (left_mem_Icc.mpr hP.lo_lt_hi.le)))
  let g : ℝ × ℝ → ℝ := fun w => physScalar P lam Z w - P.b w.2
  obtain ⟨hg_cont, hg_supp, hg_bd⟩ := physScalar_sub_b_props hP hMb_nn hMb hZ hZcont hZbd
  let Bband : Set (ℝ × ℝ) := {w | P.lo / 2 ≤ |w.2| ∧ |w.2| ≤ H}
  let BH : Set (ℝ × ℝ) := {w | |w.2| ≤ H}
  have hBband_meas : MeasurableSet Bband :=
    (measurableSet_le measurable_const (continuous_abs.comp continuous_snd).measurable).inter
      (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
  have hBband_sub : Bband ⊆ BH := fun w hw => hw.2
  have hg_zero_not : ∀ w, w ∉ Bband → g w = 0 := fun w hw => by
    apply hg_supp w
    simp only [Bband, mem_ofPred_eq, not_and_or, not_le] at hw
    exact hw
  -- Step 1: First Fréchet derivative of `nearPotential ϱ d g` at every `z₀` with `|z₀.2| ≤ 3 * γ + c₀ / 4`
  have hNP_fderiv : ∀ z₀ : ℝ × ℝ, |z₀.2| ≤ 3 * γ + c₀ / 4 →
      HasFDerivAt (nearPotential ϱ d g)
        (∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w) z₀ := by
    intro z₀ hz₀
    obtain ⟨hlor_int, _⟩ := integral_band_lorentzian hH hc₀ z₀.1
    let bound : ℝ × ℝ → ℝ := fun w =>
      (2 * K₁ * Mb * δ) * BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w
    have hbound_int : Integrable bound volume := hlor_int.const_mul _
    -- Integrability of `w ↦ Gcut ϱ d (x - w) * g w` for any `x`
    have hF_int : ∀ x : ℝ × ℝ, Integrable (fun w : ℝ × ℝ => Gcut ϱ d (x - w) * g w) volume := by
      intro x
      have hGint : Integrable (fun w : ℝ × ℝ => Gcut ϱ d (x - w)) volume :=
        (NearPot.Gcut_integrable ϱ hd0).comp_sub_left x
      refine (hGint.norm.mul_const (Mb * δ)).mono'
        (hGint.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hg_bd w) (abs_nonneg _)
    -- Continuity / measurability of the derivative integrand on `Bband`
    have hF'_meas : ∀ x ∈ Metric.ball z₀ (c₀ / 4),
        AEStronglyMeasurable
          (Bband.indicator (fun w : ℝ × ℝ => g w • fderiv ℝ (Gcut ϱ d) (x - w))) volume := by
      intro x hx
      have hcont_on : ContinuousOn (fun w : ℝ × ℝ => g w • fderiv ℝ (Gcut ϱ d) (x - w)) Bband := by
        intro w hw
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀ hx hw.1
        have hcd := contDiffAt_Gcut ϱ d hsep.2.1
        have hfd_cont : ContinuousAt (fderiv ℝ (Gcut ϱ d)) (x - w) :=
          (hcd.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
        have hsub_cont : ContinuousAt (fun q : ℝ × ℝ => x - q) w :=
          (continuous_const.sub continuous_id).continuousAt
        exact (hg_cont.continuousAt.smul (hfd_cont.comp hsub_cont)).continuousWithinAt
      exact (aestronglyMeasurable_indicator_iff hBband_meas).mpr (hcont_on.aestronglyMeasurable hBband_meas)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
      (F := fun x w => Gcut ϱ d (x - w) * g w)
      (F' := fun x w => Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w)
      (bound := bound) (s := Metric.ball z₀ (c₀ / 4))
      (Metric.ball_mem_nhds z₀ (show (0 : ℝ) < c₀ / 4 by positivity))
      (Filter.Eventually.of_forall fun x => (hF_int x).aestronglyMeasurable)
      (hF_int z₀) (hF'_meas z₀ (Metric.mem_ball_self (show (0 : ℝ) < c₀ / 4 by positivity))) ?_ hbound_int ?_
    · -- Domination `‖F' x w‖ ≤ bound w` for all `w` and `x ∈ ball z₀ (c₀ / 4)`
      refine Filter.Eventually.of_forall fun w x hx => ?_
      by_cases hw : w ∈ Bband
      · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀ hx hw.1
        have h1 := hK₁ d hd0 (x - w) hsep.2.1
        have h2 := hsep.2.2.1
        have h3 := hg_bd w
        dsimp only [bound]
        rw [indicator_of_mem (hBband_sub hw)]
        calc |g w| * ‖fderiv ℝ (Gcut ϱ d) (x - w)‖
            ≤ (Mb * δ) * (K₁ / ((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2)) :=
              mul_le_mul h3 h1 (norm_nonneg _) (mul_nonneg hMb_nn hδ)
          _ ≤ (Mb * δ) * (K₁ * (2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2))) := by
              gcongr
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left h2 hK₁_nn
          _ = (2 * K₁ * Mb * δ) * (1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) := by ring
      · rw [indicator_of_notMem hw, norm_zero]
        dsimp only [bound]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    · -- Pointwise `HasFDerivAt` for every `w` and `x ∈ ball z₀ (c₀ / 4)`
      refine Filter.Eventually.of_forall fun w x hx => ?_
      by_cases hw : w ∈ Bband
      · rw [indicator_of_mem hw]
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀ hx hw.1
        have hGdiff : HasFDerivAt (Gcut ϱ d) (fderiv ℝ (Gcut ϱ d) (x - w)) (x - w) :=
          ((contDiffAt_Gcut ϱ d hsep.2.1).differentiableAt (by simp)).hasFDerivAt
        have hsub : HasFDerivAt (fun q : ℝ × ℝ => q - w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
          (hasFDerivAt_id x).sub_const w
        have hcomp : HasFDerivAt (fun q : ℝ × ℝ => Gcut ϱ d (q - w)) (fderiv ℝ (Gcut ϱ d) (x - w)) x := by
          have h := hGdiff.comp x hsub
          rw [ContinuousLinearMap.comp_id] at h
          exact h
        have hsm := hcomp.const_smul (g w)
        convert hsm using 1
        funext q; simp [mul_comm]
      · rw [indicator_of_notMem hw]
        have hzero : (fun q : ℝ × ℝ => Gcut ϱ d (q - w) * g w) = fun _ => (0 : ℝ) := by
          funext q; rw [hg_zero_not w hw, mul_zero]
        rw [hzero]
        exact hasFDerivAt_const (0 : ℝ) x
  -- Step 2: Explicit formula for `Kd ϱ d g` on `|z.2| ≤ 3 * γ + c₀ / 4` and its `C⁰` bound
  let L_Kd : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).prod
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
  have hL_Kd_norm : ‖L_Kd‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      rw [one_mul, Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖-(φ (0, 1))‖ ≤ ‖φ‖
        rw [norm_neg]
        simpa [Prod.norm_def] using φ.le_opNorm ((0 : ℝ), (1 : ℝ))
      · change ‖φ (1, 0)‖ ≤ ‖φ‖
        simpa [Prod.norm_def] using φ.le_opNorm ((1 : ℝ), (0 : ℝ))
  have hKd_eq : ∀ z₀ : ℝ × ℝ, |z₀.2| ≤ 3 * γ + c₀ / 4 →
      Kd ϱ d g z₀ = L_Kd (∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w) := by
    intro z₀ hz₀
    unfold Kd
    rw [(hNP_fderiv z₀ hz₀).fderiv]
    rfl
  -- Step 3: Second Fréchet derivative of `z ↦ ∫ w, Bband.indicator (g w • fderiv (Gcut ϱ d) (z - w)) w` at `|z₀.2| ≤ 3 * γ`
  intro z₀ hz₀
  have hz₀' : |z₀.2| ≤ 3 * γ + c₀ / 4 := by linarith
  obtain ⟨hlor_int, hlor_val⟩ := integral_band_lorentzian hH hc₀ z₀.1
  -- First, bound `‖Kd ϱ d g z₀‖ ≤ C₁ * δ`
  have hKd_val_bd : ‖Kd ϱ d g z₀‖ ≤ C₁ * δ := by
    rw [hKd_eq z₀ hz₀']
    have hstep1 : ‖L_Kd (∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w)‖ ≤
        ‖∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w‖ := by
      calc ‖L_Kd _‖ ≤ ‖L_Kd‖ * ‖_‖ := L_Kd.le_opNorm _
        _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hL_Kd_norm (norm_nonneg _)
        _ = ‖_‖ := one_mul _
    have hstep2 : ‖∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w‖ ≤
        (2 * K₁ * Mb * δ) * (2 * H * π / c₀) := by
      calc ‖∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w‖
          ≤ ∫ w : ℝ × ℝ, ‖Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w)) w‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w : ℝ × ℝ, (2 * K₁ * Mb * δ) *
              BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hlor_int.const_mul _) (Filter.Eventually.of_forall fun w => ?_)
            dsimp only
            by_cases hw : w ∈ Bband
            · rw [indicator_of_mem hw, indicator_of_mem (hBband_sub hw), norm_smul, Real.norm_eq_abs]
              have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' (Metric.mem_ball_self (by positivity)) hw.1
              have h1 := hK₁ d hd0 (z₀ - w) hsep.2.1
              have h2 := hsep.2.2.1
              calc |g w| * ‖fderiv ℝ (Gcut ϱ d) (z₀ - w)‖
                  ≤ (Mb * δ) * (K₁ / ((z₀.1 - w.1) ^ 2 + (z₀.2 - w.2) ^ 2)) :=
                    mul_le_mul (hg_bd w) h1 (norm_nonneg _) (mul_nonneg hMb_nn hδ)
                _ ≤ (Mb * δ) * (K₁ * (2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2))) := by
                    gcongr; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 hK₁_nn
                _ = (2 * K₁ * Mb * δ) * (1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) := by ring
            · rw [indicator_of_notMem hw, norm_zero]
              exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
        _ = (2 * K₁ * Mb * δ) * ∫ w : ℝ × ℝ,
              BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w := integral_const_mul _ _
        _ = (2 * K₁ * Mb * δ) * (2 * H * π / c₀) := by rw [hlor_val]
    have hC1 : 4 * H * π * K₁ * Mb / c₀ ≤ C₁ := le_max_left _ _
    calc ‖L_Kd _‖ ≤ (2 * K₁ * Mb * δ) * (2 * H * π / c₀) := hstep1.trans hstep2
      _ = (4 * H * π * K₁ * Mb / c₀) * δ := by ring
      _ ≤ C₁ * δ := mul_le_mul_of_nonneg_right hC1 hδ
  -- Second, differentiate `z ↦ ∫ w, Bband.indicator (g w • fderiv (Gcut ϱ d) (z - w)) w` at `z₀`
  let I1 : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    ∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w
  let I2 : ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) :=
    ∫ w : ℝ × ℝ, Bband.indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)) w
  have hI1_fderiv : HasFDerivAt I1 I2 z₀ := by
    let bound2 : ℝ × ℝ → ℝ := fun w =>
      (2 * K₂ * Mb * δ / c₀) * BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w
    have hbound2_int : Integrable bound2 volume := hlor_int.const_mul _
    have hF1_meas : ∀ x ∈ Metric.ball z₀ (c₀ / 4),
        AEStronglyMeasurable
          (Bband.indicator (fun w : ℝ × ℝ => g w • fderiv ℝ (Gcut ϱ d) (x - w))) volume := by
      intro x hx
      have hcont_on : ContinuousOn (fun w : ℝ × ℝ => g w • fderiv ℝ (Gcut ϱ d) (x - w)) Bband := by
        intro w hw
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' hx hw.1
        have hfd_cont : ContinuousAt (fderiv ℝ (Gcut ϱ d)) (x - w) :=
          ((contDiffAt_Gcut ϱ d hsep.2.1).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
        exact (hg_cont.continuousAt.smul (hfd_cont.comp (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
      exact (aestronglyMeasurable_indicator_iff hBband_meas).mpr (hcont_on.aestronglyMeasurable hBband_meas)
    have hF1_int : Integrable (Bband.indicator (fun w : ℝ × ℝ => g w • fderiv ℝ (Gcut ϱ d) (z₀ - w))) volume := by
      refine (hlor_int.const_mul (2 * K₁ * Mb * δ)).mono'
        (hF1_meas z₀ (Metric.mem_ball_self (show (0 : ℝ) < c₀ / 4 by positivity)))
        (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Bband
      · rw [indicator_of_mem hw, indicator_of_mem (hBband_sub hw), norm_smul, Real.norm_eq_abs]
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' (Metric.mem_ball_self (show (0 : ℝ) < c₀ / 4 by positivity)) hw.1
        have h1 := hK₁ d hd0 (z₀ - w) hsep.2.1
        have h2 := hsep.2.2.1
        calc |g w| * ‖fderiv ℝ (Gcut ϱ d) (z₀ - w)‖
            ≤ (Mb * δ) * (K₁ / ((z₀.1 - w.1) ^ 2 + (z₀.2 - w.2) ^ 2)) :=
              mul_le_mul (hg_bd w) h1 (norm_nonneg _) (mul_nonneg hMb_nn hδ)
          _ ≤ (Mb * δ) * (K₁ * (2 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2))) := by
              gcongr; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 hK₁_nn
          _ = (2 * K₁ * Mb * δ) * (1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) := by ring
      · rw [indicator_of_notMem hw, norm_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    have hF2_meas : AEStronglyMeasurable
        (Bband.indicator (fun w : ℝ × ℝ => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w))) volume := by
      have hcont_on : ContinuousOn
          (fun w : ℝ × ℝ => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)) Bband := by
        intro w hw
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' (Metric.mem_ball_self (show (0 : ℝ) < c₀ / 4 by positivity)) hw.1
        have hcd := contDiffAt_Gcut ϱ d hsep.2.1
        have hfd1 : ContDiffAt ℝ 2 (fderiv ℝ (Gcut ϱ d)) (z₀ - w) :=
          hcd.fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ∞)
        have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (Gcut ϱ d))) (z₀ - w) :=
          (hfd1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : ℕ))).continuousAt
        exact (hg_cont.continuousAt.smul (hfd2_cont.comp (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
      exact (aestronglyMeasurable_indicator_iff hBband_meas).mpr (hcont_on.aestronglyMeasurable hBband_meas)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := (ℝ × ℝ) →L[ℝ] ℝ)
      (F := fun x w => Bband.indicator (fun w => g w • fderiv ℝ (Gcut ϱ d) (x - w)) w)
      (F' := fun x w => Bband.indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (x - w)) w)
      (bound := bound2) (s := Metric.ball z₀ (c₀ / 4))
      (Metric.ball_mem_nhds z₀ (show (0 : ℝ) < c₀ / 4 by positivity))
      (Filter.Eventually.mono (Metric.ball_mem_nhds z₀ (show (0 : ℝ) < c₀ / 4 by positivity)) hF1_meas)
      hF1_int hF2_meas ?_ hbound2_int ?_
    · refine Filter.Eventually.of_forall fun w x hx => ?_
      by_cases hw : w ∈ Bband
      · rw [indicator_of_mem hw, norm_smul, Real.norm_eq_abs]
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' hx hw.1
        have h1 := hK₂ d hd0 (x - w) hsep.2.1
        have h2 := hsep.2.2.2
        dsimp only [bound2]
        rw [indicator_of_mem (hBband_sub hw)]
        calc |g w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (x - w)‖
            ≤ (Mb * δ) * (K₂ / √((x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2) ^ 3) :=
              mul_le_mul (hg_bd w) h1 (norm_nonneg (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (x - w))) (mul_nonneg hMb_nn hδ)
          _ ≤ (Mb * δ) * (K₂ * ((2 / c₀) / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2))) := by
              gcongr; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 hK₂_nn
          _ = (2 * K₂ * Mb * δ / c₀) * (1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) := by ring
      · rw [indicator_of_notMem hw, norm_zero]
        dsimp only [bound2]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
    · refine Filter.Eventually.of_forall fun w x hx => ?_
      by_cases hw : w ∈ Bband
      · simp only [indicator_of_mem hw]
        have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' hx hw.1
        have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ (Gcut ϱ d)) (x - w) :=
          (contDiffAt_Gcut ϱ d hsep.2.1).fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)
        have hGdiff2 : HasFDerivAt (fderiv ℝ (Gcut ϱ d)) (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (x - w)) (x - w) :=
          (hfd1.differentiableAt (by simp)).hasFDerivAt
        have hsub : HasFDerivAt (fun q : ℝ × ℝ => q - w) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
          (hasFDerivAt_id x).sub_const w
        have hcomp : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ (Gcut ϱ d) (q - w))
            (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (x - w)) x := by
          have h := hGdiff2.comp x hsub
          rw [ContinuousLinearMap.comp_id] at h
          exact h
        exact hcomp.const_smul (g w)
      · simp only [indicator_of_notMem hw]
        exact hasFDerivAt_const (0 : (ℝ × ℝ) →L[ℝ] ℝ) x
  -- Since `Kd ϱ d g =ᶠ[𝓝 z₀] L_Kd ∘ I1`, its fderiv at `z₀` is `L_Kd.comp I2`!
  have hKd_ev : Kd ϱ d g =ᶠ[𝓝 z₀] fun x => L_Kd (I1 x) := by
    filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < c₀ / 4)] with x hx
    have hx2 : |x.2| ≤ 3 * γ + c₀ / 4 := by
      have hdx2 : |x.2 - z₀.2| < c₀ / 4 := by
        simpa [Real.dist_eq] using (le_max_right _ _).trans_lt (Metric.mem_ball.mp hx)
      calc |x.2| = |(x.2 - z₀.2) + z₀.2| := by ring_nf
        _ ≤ |x.2 - z₀.2| + |z₀.2| := abs_add_le _ _
        _ ≤ c₀ / 4 + 3 * γ := by linarith
        _ = 3 * γ + c₀ / 4 := by ring
    exact hKd_eq x hx2
  have hKd_fderiv : HasFDerivAt (Kd ϱ d g) (L_Kd.comp I2) z₀ :=
    (L_Kd.hasFDerivAt.comp z₀ hI1_fderiv).congr_of_eventuallyEq hKd_ev
  have hKd_fd_bd : ‖fderiv ℝ (Kd ϱ d g) z₀‖ ≤ C₁ * δ := by
    rw [hKd_fderiv.fderiv]
    have hstep1 : ‖L_Kd.comp I2‖ ≤ ‖I2‖ := by
      calc ‖L_Kd.comp I2‖ ≤ ‖L_Kd‖ * ‖I2‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖I2‖ := mul_le_mul_of_nonneg_right hL_Kd_norm (norm_nonneg I2)
        _ = ‖I2‖ := one_mul _
    have hstep2 : ‖I2‖ ≤ (2 * K₂ * Mb * δ / c₀) * (2 * H * π / c₀) := by
      calc ‖I2‖
          ≤ ∫ w : ℝ × ℝ, ‖Bband.indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)) w‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ w : ℝ × ℝ, (2 * K₂ * Mb * δ / c₀) *
              BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => by
                dsimp only
                exact norm_nonneg (Bband.indicator (fun w => g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)) w))
              (hlor_int.const_mul _) (Filter.Eventually.of_forall fun w => ?_)
            dsimp only
            by_cases hw : w ∈ Bband
            · rw [indicator_of_mem hw, indicator_of_mem (hBband_sub hw)]
              have hsm_le : ‖g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖ ≤
                  |g w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖ := by
                refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
                calc ‖(g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)) v‖
                    = |g w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w) v‖ := by
                      rw [smul_apply, norm_smul, Real.norm_eq_abs]
                  _ ≤ |g w| * (‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖ * ‖v‖) :=
                      mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)).le_opNorm v) (abs_nonneg _)
                  _ = |g w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖ * ‖v‖ := by ring
              have hsep := ball_gap_sep rfl hP.lo_pos hγ' hz₀' (Metric.mem_ball_self (by positivity)) hw.1
              have h1 := hK₂ d hd0 (z₀ - w) hsep.2.1
              have h2 := hsep.2.2.2
              calc ‖g w • fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖
                  ≤ |g w| * ‖fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w)‖ := hsm_le
                _ ≤ (Mb * δ) * (K₂ / √((z₀.1 - w.1) ^ 2 + (z₀.2 - w.2) ^ 2) ^ 3) :=
                    mul_le_mul (hg_bd w) h1 (norm_nonneg (fderiv ℝ (fderiv ℝ (Gcut ϱ d)) (z₀ - w))) (mul_nonneg hMb_nn hδ)
                _ ≤ (Mb * δ) * (K₂ * ((2 / c₀) / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2))) := by
                    gcongr; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2 hK₂_nn
                _ = (2 * K₂ * Mb * δ / c₀) * (1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) := by ring
            · rw [indicator_of_notMem hw, @norm_zero ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) _]
              exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) _)
        _ = (2 * K₂ * Mb * δ / c₀) * ∫ w : ℝ × ℝ,
              BH.indicator (fun w : ℝ × ℝ => 1 / ((z₀.1 - w.1) ^ 2 + c₀ ^ 2)) w := integral_const_mul _ _
        _ = (2 * K₂ * Mb * δ / c₀) * (2 * H * π / c₀) := by rw [hlor_val]
    have hC1 : 4 * H * π * K₂ * Mb / c₀ ^ 2 ≤ C₁ := le_max_right _ _
    calc ‖L_Kd.comp I2‖ ≤ (2 * K₂ * Mb * δ / c₀) * (2 * H * π / c₀) := hstep1.trans hstep2
      _ = (4 * H * π * K₂ * Mb / c₀ ^ 2) * δ := by ring
      _ ≤ C₁ * δ := mul_le_mul_of_nonneg_right hC1 hδ
  exact ⟨hKd_val_bd, hKd_fd_bd⟩

end SQG.FinishAux
