/-
Bridge lemmas connecting the analytic-strip `JetC`-valued Wiener spaces
(`Sqg/Strip/Slow/{WienerSpace,WienerConv,PotentialKernel,Periodize}.lean`) to the
physical-space graph norms `CmLe`, `GraphOK`, `graphScalar`, `invLabel`, and the cut-off
SQG velocity `Kd ϱ d` (`Sqg/Strip/{Graphs,Finish/GraphCm,Slow/EarlyGraph}.lean`).

Compiled via `lake env lean -o .lake/build/lib/lean/Sqg/Strip/Slow/PotBridge.olean`
(do NOT run `lake build` per #66).
-/
import Sqg.Strip.Slow.Periodize
import Sqg.Strip.Finish.GraphCm
import Sqg.Strip.Slow.EarlyGraph

open MeasureTheory Filter Topology Real Set
open Complex (I)
open scoped ContDiff ENNReal Classical

noncomputable section

namespace SQG.Slow

/-! ### Section 1: Generic `JetC`-curve → `CmLe` and box `iteratedFDerivWithin` -/

lemma Eset_eq_profile_E (P : Profile) : Eset P.lo P.hi = P.E := rfl

lemma profile_p_contDiff {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ P.p := by
  have heq : P.p = fun y => -(fderiv ℝ P.b y 1) := funext fun y => by
    have h1 := (hP.b_smooth.differentiable (by simp) y).hasFDerivAt.hasDerivAt
    rw [← h1.deriv, hP.b_deriv]; ring
  rw [heq]
  exact ((hP.b_smooth.fderiv_right (by simp : ((∞ : WithTop ℕ∞) + 1) ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const).neg

lemma profile_p_eq_zero_of_notMem_Eset {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (hy : y ∉ Eset P.lo P.hi) : P.p y = 0 := by
  have hnot : |y| ∉ Ioo P.lo P.hi := fun h => hy ⟨h.1.le, h.2.le⟩
  have hφ : P.φ y = 0 := by
    have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hnot
    rcases le_total 0 y with h | h
    · rwa [abs_of_nonneg h] at h1
    · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1
  simp [Profile.p, hφ]

/-- Physical-space evaluation of a `JetC i lo hi`-valued curve `G : ℝ → JetC i lo hi`. -/
def jetCurveEval {i : ℕ} {lo hi : ℝ} (G : ℝ → JetC i lo hi) (q : ℝ × ℝ) : ℝ :=
  if hy : q.2 ∈ Eset lo hi then ((G q.1).val 0 ⟨q.2, hy⟩).re else 0

lemma jetCurveEval_of_mem {i : ℕ} {lo hi : ℝ} (G : ℝ → JetC i lo hi) {q : ℝ × ℝ}
    (hy : q.2 ∈ Eset lo hi) :
    jetCurveEval G q = ((G q.1).val 0 ⟨q.2, hy⟩).re := by
  simp [jetCurveEval, hy]

lemma jetCurveEval_abs_le {i : ℕ} {lo hi : ℝ} (G : ℝ → JetC i lo hi) {q : ℝ × ℝ}
    (hy : q.2 ∈ Eset lo hi) :
    |jetCurveEval G q| ≤ ‖G q.1‖ := by
  rw [jetCurveEval_of_mem G hy]
  calc |((G q.1).val 0 ⟨q.2, hy⟩).re|
      ≤ ‖(G q.1).val 0 ⟨q.2, hy⟩‖ := Complex.abs_re_le_norm _
    _ ≤ ‖G q.1‖ := by simpa using JetC.apply_norm_le (G q.1) 0 ⟨q.2, hy⟩

lemma jetCurveEval_continuousOn {i : ℕ} {lo hi : ℝ} {s : Set ℝ} {G : ℝ → JetC i lo hi}
    (hG : ContinuousOn G s) :
    ContinuousOn (jetCurveEval G) (s ×ˢ Eset lo hi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun p : (s ×ˢ Eset lo hi : Set (ℝ × ℝ)) =>
      ((G p.1.1).val 0 ⟨p.1.2, p.2.2⟩).re) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hGx : ContinuousAt (fun p : (s ×ˢ Eset lo hi : Set (ℝ × ℝ)) => G p.1.1) p₀ :=
      (hG.comp_continuous (continuous_fst.comp continuous_subtypeVal) (fun p => p.2.1)).continuousAt
    have hGy : ContinuousAt (fun p : (s ×ˢ Eset lo hi : Set (ℝ × ℝ)) =>
        (G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩) p₀ :=
      ((G p₀.1.1).val 0).continuous.continuousAt.comp
        ((continuous_snd.comp continuous_subtypeVal).subtype_mk (fun p => p.2.2)).continuousAt
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hGx (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hGy (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
    rw [Real.dist_eq]
    have hA : |((G p.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re| < ε / 2 := by
      have hsub : ((G p.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re =
          (((G p.1.1 - G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩)).re := rfl
      rw [hsub]
      calc |((G p.1.1 - G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re|
          ≤ ‖(G p.1.1 - G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩‖ := Complex.abs_re_le_norm _
        _ ≤ ‖G p.1.1 - G p₀.1.1‖ := by simpa using JetC.apply_norm_le (G p.1.1 - G p₀.1.1) 0 ⟨p.1.2, p.2.2⟩
        _ = dist (G p.1.1) (G p₀.1.1) := (dist_eq_norm _ _).symm
        _ < ε / 2 := h1 (lt_of_lt_of_le hp (min_le_left _ _))
    have hB : |((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩).re| < ε / 2 := by
      calc |((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩).re|
          = |((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩ - (G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩).re| := by simp
        _ ≤ ‖(G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩ - (G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩‖ :=
            Complex.abs_re_le_norm _
        _ = dist _ _ := (dist_eq_norm _ _).symm
        _ < ε / 2 := h2 (lt_of_lt_of_le hp (min_le_right _ _))
    calc |((G p.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩).re|
        ≤ |((G p.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re| +
          |((G p₀.1.1).val 0 ⟨p.1.2, p.2.2⟩).re - ((G p₀.1.1).val 0 ⟨p₀.1.2, p₀.2.2⟩).re| :=
            abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hA hB
      _ = ε := add_halves ε
  refine h1.congr fun p => ?_
  exact (jetCurveEval_of_mem G p.2.2).symm

/-- First Fréchet derivative within `s ×ˢ Eset lo hi` for a differentiable `JetC (i + 1)` curve `G`. -/
lemma jetCurveEval_hasFDerivWithinAt {i : ℕ} {lo hi : ℝ} (hlo : 0 < lo)
    {s : Set ℝ} {G G' : ℝ → JetC (i + 1) lo hi}
    (hG_diff : ∀ x ∈ s, HasDerivWithinAt G (G' x) s x)
    (_hG'_cont : ContinuousOn G' s)
    {q : ℝ × ℝ} (hq : q ∈ s ×ˢ Eset lo hi) :
    HasFDerivWithinAt (jetCurveEval G)
      ((jetCurveEval (fun x => JetC.truncCLM (G' x)) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (jetCurveEval (fun x => JetC.shiftCLM (G x)) q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s ×ˢ Eset lo hi) q := by
  have hGx : HasDerivWithinAt (fun x => ((G x).val 0 ⟨q.2, hq.2⟩).re)
      (((G' q.1).val 0 ⟨q.2, hq.2⟩).re) s q.1 := by
    let φ : JetC (i + 1) lo hi →L[ℝ] ℝ :=
      Complex.reCLM.comp ((JetC.evalCLM (0 : Fin (i + 2)) ⟨q.2, hq.2⟩).restrictScalars ℝ)
    exact φ.hasFDerivAt.comp_hasDerivWithinAt q.1 (hG_diff q.1 hq.1)
  have hGy : HasDerivWithinAt (fun y => if hy : y ∈ Eset lo hi then ((G q.1).val 0 ⟨y, hy⟩).re else 0)
      (((G q.1).val 1 ⟨q.2, hq.2⟩).re) (Eset lo hi) q.2 := by
    have hcd := JetC.hasDerivWithinAt_Eset (G q.1) hlo (0 : Fin (i + 1)) hq.2
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt q.2 hcd
    have hval1 : Complex.reCLM (jetFun ((G q.1).val (Fin.succ 0)) q.2) = (((G q.1).val 1) ⟨q.2, hq.2⟩).re := by
      simp only [Complex.reCLM_apply, jetFun_of_mem _ hq.2]; rfl
    rw [hval1] at hre
    refine hre.congr (fun y hy => ?_) ?_
    · simp only [Function.comp_apply, Complex.reCLM_apply, jetFun_of_mem _ hy, hy, ↓reduceDIte]; rfl
    · simp only [Function.comp_apply, Complex.reCLM_apply, jetFun_of_mem _ hq.2, hq.2, ↓reduceDIte]; rfl
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- Continuity of `y ↦ ((G q.1).val 1 y).re` and `x ↦ G' x` gives `ε`-smallness near `q`
  have hc4 : 0 < c / 4 := by positivity
  -- 1. Vertical derivative control for `G q.1`
  have hGy_l := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hGy) hc4
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hGy_l
  obtain ⟨δ₁, hδ₁, h1⟩ := hGy_l
  -- 2. Horizontal derivative control at `q.2`
  have hGx_l := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hGx) hc4
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hGx_l
  obtain ⟨δ₂, hδ₂, h2⟩ := hGx_l
  -- 3. Continuity of `x ↦ G x`
  have hG_cont_at : ContinuousWithinAt G s q.1 := (hG_diff q.1 hq.1).continuousWithinAt
  obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.1 hG_cont_at (c / 4) hc4
  -- Also ensure `|y - q.2| < lo` so `y` and `q.2` lie in the same connected component of `Eset lo hi`!
  set δ := min (min δ₁ δ₂) (min δ₃ lo)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hlo)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun p hdist hp => ?_⟩
  have hpx_dist : |p.1 - q.1| < δ := by
    calc |p.1 - q.1| = dist p.1 q.1 := (Real.dist_eq _ _).symm
      _ ≤ dist p q := le_max_left _ _
      _ < δ := hdist
  have hpy_dist : |p.2 - q.2| < δ := by
    calc |p.2 - q.2| = dist p.2 q.2 := (Real.dist_eq _ _).symm
      _ ≤ dist p q := le_max_right _ _
      _ < δ := hdist
  -- Split `f(p) - f(q) - (fx(q)(p.1 - q.1) + fy(q)(p.2 - q.2))` into:
  -- A = `(f(p.1, p.2) - f(q.1, p.2)) - (f(p.1, q.2) - f(q.1, q.2))`
  -- B = `f(p.1, q.2) - f(q.1, q.2) - fx(q)(p.1 - q.1)`
  -- C = `f(q.1, p.2) - f(q.1, q.2) - fy(q)(p.2 - q.2)`
  have hlin_eq : ((jetCurveEval (fun x => JetC.truncCLM (G' x)) q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (jetCurveEval (fun x => JetC.shiftCLM (G x)) q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (p - q) =
      (((G' q.1).val 0 ⟨q.2, hq.2⟩).re) * (p.1 - q.1) +
      (((G q.1).val 1 ⟨q.2, hq.2⟩).re) * (p.2 - q.2) := by
    change jetCurveEval (fun x => JetC.truncCLM (G' x)) q * (p.1 - q.1) +
      jetCurveEval (fun x => JetC.shiftCLM (G x)) q * (p.2 - q.2) = _
    rw [jetCurveEval_of_mem _ hq.2, jetCurveEval_of_mem _ hq.2]; rfl
  rw [hlin_eq]
  have hf_p : jetCurveEval G p = ((G p.1).val 0 ⟨p.2, hp.2⟩).re := jetCurveEval_of_mem G hp.2
  have hf_q : jetCurveEval G q = ((G q.1).val 0 ⟨q.2, hq.2⟩).re := jetCurveEval_of_mem G hq.2
  rw [hf_p, hf_q, Real.norm_eq_abs]
  -- Bound B using `h2`:
  have hB : |((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
      ((G' q.1).val 0 ⟨q.2, hq.2⟩).re * (p.1 - q.1)| ≤ (c / 4) * |p.1 - q.1| := by
    have h2' := h2 (by rw [Real.dist_eq]; exact lt_of_lt_of_le hpx_dist ((min_le_left _ _).trans (min_le_right _ _))) hp.1
    simpa only [smul_eq_mul, mul_comm (p.1 - q.1), Real.norm_eq_abs] using h2'
  -- Bound C using `h1`:
  have hC : |((G q.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
      ((G q.1).val 1 ⟨q.2, hq.2⟩).re * (p.2 - q.2)| ≤ (c / 4) * |p.2 - q.2| := by
    have h1' := h1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le hpy_dist ((min_le_left _ _).trans (min_le_left _ _))) hp.2
    simpa only [hp.2, hq.2, ↓reduceDIte, smul_eq_mul, mul_comm (p.2 - q.2), Real.norm_eq_abs] using h1'
  -- Bound A = `Re(((G p.1 - G q.1).val 0 p.2) - ((G p.1 - G q.1).val 0 q.2))` by MVT on the segment `[p.2, q.2]`!
  have hA : |(((G p.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨p.2, hp.2⟩).re) -
      (((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re)| ≤ (c / 4) * |p.2 - q.2| := by
    let Δ : JetC (i + 1) lo hi := G p.1 - G q.1
    have hΔ_norm : ‖Δ‖ ≤ c / 4 := by
      have := h3 hp.1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le hpx_dist ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at this; exact this.le
    -- Since `|p.2 - q.2| < lo`, `p.2` and `q.2` have the same sign, so `uIcc q.2 p.2 ⊆ Eset lo hi`!
    have hseg : uIcc q.2 p.2 ⊆ Eset lo hi := by
      intro y hy
      have hlt_lo : |p.2 - q.2| < lo := lt_of_lt_of_le hpy_dist ((min_le_right _ _).trans (min_le_right _ _))
      rcases (Eset_eq_union hlo ▸ hq.2 : q.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with hqn | hqp
      · have hpn : p.2 ∈ Icc (-hi) (-lo) := by
          rcases (Eset_eq_union hlo ▸ hp.2 : p.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with h | h
          · exact h
          · exfalso; linarith [hqn.2, h.1, (abs_lt.1 hlt_lo).2]
        exact Icc_neg_subset_Eset hlo (uIcc_subset_Icc hqn hpn hy)
      · have hpp : p.2 ∈ Icc lo hi := by
          rcases (Eset_eq_union hlo ▸ hp.2 : p.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with h | h
          · exfalso; linarith [hqp.1, h.2, (abs_lt.1 hlt_lo).1]
          · exact h
        exact Icc_pos_subset_Eset hlo (uIcc_subset_Icc hqp hpp hy)
    let g : ℝ → ℝ := fun y => (jetFun (Δ.val 0) y).re
    have hg_diff : ∀ y ∈ uIcc q.2 p.2, HasDerivWithinAt g ((jetFun (Δ.val 1) y).re) (uIcc q.2 p.2) y := by
      intro y hy
      have hcd := (JetC.hasDerivWithinAt_Eset Δ hlo (0 : Fin (i + 1)) (hseg hy)).mono hseg
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y hcd
    have hg_bd : ∀ y ∈ uIcc q.2 p.2, |(jetFun (Δ.val 1) y).re| ≤ c / 4 := fun y hy => by
      calc |(jetFun (Δ.val 1) y).re|
          ≤ ‖jetFun (Δ.val 1) y‖ := Complex.abs_re_le_norm _
        _ ≤ ‖Δ‖ := by simpa using JetC.jetFun_norm_le_jet Δ 1 y
        _ ≤ c / 4 := hΔ_norm
    have hmvt : ‖g p.2 - g q.2‖ ≤ (c / 4) * ‖p.2 - q.2‖ := by
      have hconv : Convex ℝ (uIcc q.2 p.2) := convex_uIcc q.2 p.2
      exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff
        (fun y hy => by simpa [Real.norm_eq_abs] using hg_bd y hy) left_mem_uIcc right_mem_uIcc
    have hg_p : g p.2 = ((G p.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨p.2, hp.2⟩).re := by
      simp only [g, jetFun_of_mem _ hp.2]; rfl
    have hg_q : g q.2 = ((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re := by
      simp only [g, jetFun_of_mem _ hq.2]; rfl
    rw [hg_p, hg_q, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hsplit : ((G p.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
      (((G' q.1).val 0 ⟨q.2, hq.2⟩).re * (p.1 - q.1) + ((G q.1).val 1 ⟨q.2, hq.2⟩).re * (p.2 - q.2)) =
      ((((G p.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨p.2, hp.2⟩).re) -
        (((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re)) +
      (((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
        ((G' q.1).val 0 ⟨q.2, hq.2⟩).re * (p.1 - q.1)) +
      (((G q.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
        ((G q.1).val 1 ⟨q.2, hq.2⟩).re * (p.2 - q.2)) := by ring
  rw [hsplit]
  have hnx : |p.1 - q.1| ≤ ‖p - q‖ := by
    rw [Prod.norm_def]; exact (Real.norm_eq_abs _ ▸ le_max_left _ _)
  have hny : |p.2 - q.2| ≤ ‖p - q‖ := by
    rw [Prod.norm_def]; exact (Real.norm_eq_abs _ ▸ le_max_right _ _)
  have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d => by
    linarith [abs_add_le (a + b) d, abs_add_le a b]
  calc |((((G p.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨p.2, hp.2⟩).re) -
          (((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re)) +
        (((G p.1).val 0 ⟨q.2, hq.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
          ((G' q.1).val 0 ⟨q.2, hq.2⟩).re * (p.1 - q.1)) +
        (((G q.1).val 0 ⟨p.2, hp.2⟩).re - ((G q.1).val 0 ⟨q.2, hq.2⟩).re -
          ((G q.1).val 1 ⟨q.2, hq.2⟩).re * (p.2 - q.2))|
      ≤ (c / 4) * |p.2 - q.2| + (c / 4) * |p.1 - q.1| + (c / 4) * |p.2 - q.2| := by
        exact (htri _ _ _).trans (add_le_add (add_le_add hA hB) hC)
    _ ≤ (c / 4) * ‖p - q‖ + (c / 4) * ‖p - q‖ + (c / 4) * ‖p - q‖ := by gcongr
    _ ≤ c * ‖p - q‖ := by nlinarith [norm_nonneg (p - q)]

/-- Helper: `iteratedFDerivWithin ℝ j` of `q ↦ f q • L` (where `L : ℝ × ℝ →L[ℝ] ℝ` has `‖L‖ ≤ 1`). -/
private lemma contDiffOn_smul_clm_and_bound {S : Set (ℝ × ℝ)} {k : ℕ}
    (hS : UniqueDiffOn ℝ S) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f S)
    (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ContDiffOn ℝ k (fun q => f q • L) S ∧
    ∀ j ≤ k, ∀ q ∈ S,
      ‖iteratedFDerivWithin ℝ j (fun q => f q • L) S q‖ ≤
        ‖iteratedFDerivWithin ℝ j f S q‖ := by
  let Φ : ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L
  have hΦ_eq : (fun q => f q • L) = Φ ∘ f := by
    ext q : 1
    apply ContinuousLinearMap.ext; intro v; simp [Φ]
  have hΦ_norm : ‖Φ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    change ‖r • L‖ ≤ 1 * ‖r‖
    rw [norm_smul, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg r) hL
  rw [hΦ_eq]
  refine ⟨Φ.contDiff.comp_contDiffOn hf, fun j hj q hq => ?_⟩
  have hj_le : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hj
  rw [Φ.iteratedFDerivWithin_comp_left ((hf.of_le hj_le) q hq) hS hq (by exact_mod_cast le_rfl)]
  calc ‖Φ.compContinuousMultilinearMap (iteratedFDerivWithin ℝ j f S q)‖
      ≤ ‖Φ‖ * ‖iteratedFDerivWithin ℝ j f S q‖ := Φ.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDerivWithin ℝ j f S q‖ := mul_le_mul_of_nonneg_right hΦ_norm (norm_nonneg _)
    _ = ‖iteratedFDerivWithin ℝ j f S q‖ := one_mul _

/-- **Main `JetC`-curve → `C^k(s × Eset)` theorem**:
for any `s : Set ℝ` with `UniqueDiffOn ℝ s`, if `G : ℝ → JetC k lo hi` is `ContDiffOn ℝ k G s`
with `∀ a ≤ k, ∀ x ∈ s, ‖iteratedDerivWithin a G s x‖ ≤ B`, then `jetCurveEval G` is
`ContDiffOn ℝ k` on `s ×ˢ Eset lo hi` and for all `j ≤ k` and `q ∈ s ×ˢ Eset lo hi`,
`‖iteratedFDerivWithin ℝ j (jetCurveEval G) (s ×ˢ Eset lo hi) q‖ ≤ (2 : ℝ) ^ j * (k.factorial : ℝ) * B`. -/
theorem jetCurveEval_contDiffOn_and_bound {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    ∀ (k : ℕ) (G : ℝ → JetC k lo hi) (B : ℝ), 0 ≤ B →
      ContDiffOn ℝ k G s →
      (∀ a ≤ k, ∀ x ∈ s, ‖iteratedDerivWithin a G s x‖ ≤ B) →
      ContDiffOn ℝ k (jetCurveEval G) (s ×ˢ Eset lo hi) ∧
      ∀ j ≤ k, ∀ q ∈ s ×ˢ Eset lo hi,
        ‖iteratedFDerivWithin ℝ j (jetCurveEval G) (s ×ˢ Eset lo hi) q‖ ≤
          (2 : ℝ) ^ j * (k.factorial : ℝ) * B := by
  have hSE : UniqueDiffOn ℝ (s ×ˢ Eset lo hi) := hs.prod (uniqueDiffOn_Eset hlo hlt)
  intro k
  induction k with
  | zero =>
    intro G B _ hG hB
    refine ⟨contDiffOn_zero.2 (jetCurveEval_continuousOn hG.continuousOn), fun j hj q hq => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul,
      norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
    calc |jetCurveEval G q| ≤ ‖G q.1‖ := jetCurveEval_abs_le G hq.2
      _ = ‖iteratedDerivWithin 0 G s q.1‖ := by rw [iteratedDerivWithin_zero]
      _ ≤ B := hB 0 le_rfl q.1 hq.1
  | succ k ih =>
    intro G B hB_nn hG hB
    let Gx : ℝ → JetC k lo hi := fun x => JetC.truncCLM (derivWithin G s x)
    let Gy : ℝ → JetC k lo hi := fun x => JetC.shiftCLM (G x)
    have hG_diff : ∀ x ∈ s, HasDerivWithinAt G (derivWithin G s x) s x := fun x hx =>
      (hG.differentiableOn (by simp) x hx).hasDerivWithinAt
    have hderiv_cd : ContDiffOn ℝ k (derivWithin G s) s := by
      have hfd_cd : ContDiffOn ℝ k (fderivWithin ℝ G s) s :=
        hG.fderivWithin hs (by norm_cast)
      have heq_d : derivWithin G s = fun x => fderivWithin ℝ G s x 1 := by
        ext x; rw [fderivWithin_derivWithin]
      rw [heq_d]
      exact hfd_cd.clm_apply contDiffOn_const
    have hGx_cd : ContDiffOn ℝ k Gx s := (JetC.truncCLM.restrictScalars ℝ).contDiff.comp_contDiffOn hderiv_cd
    have hGy_cd : ContDiffOn ℝ k Gy s :=
      (JetC.shiftCLM.restrictScalars ℝ).contDiff.comp_contDiffOn (hG.of_le (by exact_mod_cast Nat.le_succ k))
    have hGx_bd : ∀ a ≤ k, ∀ x ∈ s, ‖iteratedDerivWithin a Gx s x‖ ≤ ((k + 1 : ℕ) : ℝ) * B := fun a ha x hx => by
      have hcomm : iteratedDerivWithin a Gx s x = JetC.truncCLM (iteratedDerivWithin a (derivWithin G s) s x) := by
        have hcd_a : ContDiffOn ℝ a (derivWithin G s) s := hderiv_cd.of_le (by exact_mod_cast ha)
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
        have hcomp := (JetC.truncCLM.restrictScalars ℝ).iteratedFDerivWithin_comp_left (hcd_a x hx) hs hx (by exact_mod_cast le_rfl)
        exact congrArg (fun M => M (fun _ => 1)) hcomp
      rw [hcomm]
      calc ‖JetC.truncCLM (iteratedDerivWithin a (derivWithin G s) s x)‖
          ≤ ‖iteratedDerivWithin a (derivWithin G s) s x‖ := JetC.truncCLM_norm_le _
        _ = ‖iteratedDerivWithin (a + 1) G s x‖ := by rw [← iteratedDerivWithin_succ']
        _ ≤ B := hB (a + 1) (Nat.succ_le_succ ha) x hx
        _ ≤ ((k + 1 : ℕ) : ℝ) * B := le_mul_of_one_le_left hB_nn (by exact_mod_cast Nat.succ_pos k)
    have hGy_bd : ∀ a ≤ k, ∀ x ∈ s, ‖iteratedDerivWithin a Gy s x‖ ≤ ((k + 1 : ℕ) : ℝ) * B := fun a ha x hx => by
      have hcomm : iteratedDerivWithin a Gy s x = JetC.shiftCLM (iteratedDerivWithin a G s x) := by
        have hcd_a : ContDiffOn ℝ a G s := hG.of_le (by exact_mod_cast ha.trans (Nat.le_succ k))
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
        have hcomp := (JetC.shiftCLM.restrictScalars ℝ).iteratedFDerivWithin_comp_left (hcd_a x hx) hs hx (by exact_mod_cast le_rfl)
        exact congrArg (fun M => M (fun _ => 1)) hcomp
      rw [hcomm]
      calc ‖JetC.shiftCLM (iteratedDerivWithin a G s x)‖
          ≤ ((k + 1 : ℕ) : ℝ) * ‖iteratedDerivWithin a G s x‖ := by
            simpa [Nat.cast_add, Nat.cast_one] using JetC.shiftCLM_norm_le (iteratedDerivWithin a G s x)
        _ ≤ ((k + 1 : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_left (hB a (ha.trans (Nat.le_succ k)) x hx) (by positivity)
    obtain ⟨hGx_ev_cd, hGx_ev_bd⟩ := ih Gx (((k + 1 : ℕ) : ℝ) * B) (by positivity) hGx_cd hGx_bd
    obtain ⟨hGy_ev_cd, hGy_ev_bd⟩ := ih Gy (((k + 1 : ℕ) : ℝ) * B) (by positivity) hGy_cd hGy_bd
    let Df : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q =>
      jetCurveEval Gx q • ContinuousLinearMap.fst ℝ ℝ ℝ +
      jetCurveEval Gy q • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfd : ∀ q ∈ s ×ˢ Eset lo hi, HasFDerivWithinAt (jetCurveEval G) (Df q) (s ×ˢ Eset lo hi) q :=
      fun q hq => jetCurveEval_hasFDerivWithinAt hlo hG_diff hderiv_cd.continuousOn hq
    have hfst_le : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]; exact le_max_left _ _
    have hsnd_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, ContinuousLinearMap.coe_snd', Prod.norm_def]; exact le_max_right _ _
    obtain ⟨hD1_cd, hD1_bd⟩ := contDiffOn_smul_clm_and_bound hSE hGx_ev_cd _ hfst_le
    obtain ⟨hD2_cd, hD2_bd⟩ := contDiffOn_smul_clm_and_bound hSE hGy_ev_cd _ hsnd_le
    have hDf_cd : ContDiffOn ℝ k Df (s ×ˢ Eset lo hi) := hD1_cd.add hD2_cd
    have hf_cd : ContDiffOn ℝ (k + 1 : ℕ) (jetCurveEval G) (s ×ˢ Eset lo hi) := by
      rw [show (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hSE]
      refine ⟨fun q hq => (hfd q hq).differentiableWithinAt, fun h => by simp at h, ?_⟩
      exact hDf_cd.congr fun q hq => (hfd q hq).fderivWithin (hSE q hq)
    refine ⟨hf_cd, fun j hj q hq => ?_⟩
    cases j with
    | zero =>
      rw [pow_zero, one_mul, norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      calc |jetCurveEval G q| ≤ ‖G q.1‖ := jetCurveEval_abs_le G hq.2
        _ = ‖iteratedDerivWithin 0 G s q.1‖ := by rw [iteratedDerivWithin_zero]
        _ ≤ B := hB 0 (Nat.zero_le _) q.1 hq.1
        _ ≤ ((k + 1).factorial : ℝ) * B := le_mul_of_one_le_left hB_nn (by exact_mod_cast Nat.factorial_pos (k + 1))
    | succ r =>
      have hr : r ≤ k := Nat.le_of_succ_le_succ hj
      have hr_le : (r : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hr
      rw [← norm_iteratedFDerivWithin_fderivWithin hSE hq]
      have hcongr : iteratedFDerivWithin ℝ r (fderivWithin ℝ (jetCurveEval G) (s ×ˢ Eset lo hi))
          (s ×ˢ Eset lo hi) q = iteratedFDerivWithin ℝ r Df (s ×ˢ Eset lo hi) q :=
        iteratedFDerivWithin_congr (fun p hp => (hfd p hp).fderivWithin (hSE p hp)) hq r
      rw [hcongr]
      have hadd := iteratedFDerivWithin_add_apply ((hD1_cd.of_le hr_le) q hq)
        ((hD2_cd.of_le hr_le) q hq) hSE hq
      change ‖iteratedFDerivWithin ℝ r ((fun p => jetCurveEval Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (fun p => jetCurveEval Gy p • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s ×ˢ Eset lo hi) q‖ ≤ _
      rw [hadd]
      calc ‖iteratedFDerivWithin ℝ r (fun p => jetCurveEval Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ) (s ×ˢ Eset lo hi) q +
            iteratedFDerivWithin ℝ r (fun p => jetCurveEval Gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (s ×ˢ Eset lo hi) q‖
          ≤ ‖iteratedFDerivWithin ℝ r (fun p => jetCurveEval Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ) (s ×ˢ Eset lo hi) q‖ +
            ‖iteratedFDerivWithin ℝ r (fun p => jetCurveEval Gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) (s ×ˢ Eset lo hi) q‖ :=
              norm_add_le _ _
        _ ≤ ‖iteratedFDerivWithin ℝ r (jetCurveEval Gx) (s ×ˢ Eset lo hi) q‖ +
            ‖iteratedFDerivWithin ℝ r (jetCurveEval Gy) (s ×ˢ Eset lo hi) q‖ :=
              add_le_add (hD1_bd r hr q hq) (hD2_bd r hr q hq)
        _ ≤ (2 : ℝ) ^ r * (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * B) +
            (2 : ℝ) ^ r * (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * B) :=
              add_le_add (hGx_ev_bd r hr q hq) (hGy_ev_bd r hr q hq)
        _ = (2 : ℝ) ^ (r + 1) * ((k + 1).factorial : ℝ) * B := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

/-- Drop top jet order from `i` down to `k ≤ i` as a norm-nonincreasing `ℂ`-linear map. -/
def jetTruncTo {lo hi : ℝ} (k : ℕ) : ∀ {i : ℕ}, k ≤ i → (JetC i lo hi →L[ℂ] JetC k lo hi)
  | 0, hki => (Nat.eq_zero_of_le_zero hki) ▸ ContinuousLinearMap.id ℂ (JetC 0 lo hi)
  | i' + 1, hki =>
    if h : k = i' + 1 then h ▸ ContinuousLinearMap.id ℂ (JetC (i' + 1) lo hi)
    else (jetTruncTo k (Nat.le_of_lt_succ (lt_of_le_of_ne hki h))).comp JetC.truncCLM

lemma jetTruncTo_val0 {lo hi : ℝ} (k : ℕ) : ∀ {i : ℕ} (hki : k ≤ i) (f : JetC i lo hi) (y : Eset lo hi),
    (jetTruncTo k hki f).val 0 y = f.val 0 y := by
  intro i
  induction i with
  | zero =>
    intro hki f y
    have hk : k = 0 := Nat.eq_zero_of_le_zero hki
    subst hk; rfl
  | succ i' ih =>
    intro hki f y
    unfold jetTruncTo
    by_cases h : k = i' + 1
    · subst h; simp only [↓reduceDIte, ContinuousLinearMap.id_apply]
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      rw [ih (Nat.le_of_lt_succ (lt_of_le_of_ne hki h))]
      rfl

lemma jetTruncTo_norm_le {lo hi : ℝ} (k : ℕ) : ∀ {i : ℕ} (hki : k ≤ i) (f : JetC i lo hi),
    ‖jetTruncTo k hki f‖ ≤ ‖f‖ := by
  intro i
  induction i with
  | zero =>
    intro hki f
    have hk : k = 0 := Nat.eq_zero_of_le_zero hki
    subst hk; simp [jetTruncTo]
  | succ i' ih =>
    intro hki f
    unfold jetTruncTo
    by_cases h : k = i' + 1
    · subst h; simp only [↓reduceDIte, ContinuousLinearMap.id_apply, le_refl]
    · simp only [h, ↓reduceDIte, ContinuousLinearMap.comp_apply]
      exact (ih _ _).trans (JetC.truncCLM_norm_le f)

/-- Version of `jetCurveEval_contDiffOn_and_bound` allowing `k ≤ i` (via `jetTruncTo`). -/
theorem jetCurveEval_contDiffOn_le_and_bound {k i : ℕ} (hki : k ≤ i) {lo hi : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (G : ℝ → JetC i lo hi) (B : ℝ) (hB_nn : 0 ≤ B)
    (hG : ContDiffOn ℝ k G s)
    (hB : ∀ a ≤ k, ∀ x ∈ s, ‖iteratedDerivWithin a G s x‖ ≤ B) :
    ContDiffOn ℝ k (jetCurveEval G) (s ×ˢ Eset lo hi) ∧
    ∀ j ≤ k, ∀ q ∈ s ×ˢ Eset lo hi,
      ‖iteratedFDerivWithin ℝ j (jetCurveEval G) (s ×ˢ Eset lo hi) q‖ ≤
        (2 : ℝ) ^ j * (k.factorial : ℝ) * B := by
  let Gt : ℝ → JetC k lo hi := fun x => jetTruncTo k hki (G x)
  have heq : jetCurveEval G = jetCurveEval Gt := by
    ext q; unfold jetCurveEval; split_ifs with hy
    · exact congrArg Complex.re (jetTruncTo_val0 k hki (G q.1) ⟨q.2, hy⟩).symm
    · rfl
  rw [heq]
  refine jetCurveEval_contDiffOn_and_bound hlo hlt hs k Gt B hB_nn
    ((jetTruncTo k hki).restrictScalars ℝ |>.contDiff.comp_contDiffOn hG) fun a ha x hx => ?_
  have hcomm : iteratedDerivWithin a Gt s x = jetTruncTo k hki (iteratedDerivWithin a G s x) := by
    have hcd_a : ContDiffOn ℝ a G s := hG.of_le (by exact_mod_cast ha)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
    have hcomp := ((jetTruncTo k hki).restrictScalars ℝ).iteratedFDerivWithin_comp_left (hcd_a x hx) hs hx (by exact_mod_cast le_rfl)
    exact congrArg (fun M => M (fun _ => 1)) hcomp
  rw [hcomm]
  exact (jetTruncTo_norm_le k hki _).trans (hB a ha x hx)

/-- Joint `C¹` regularity in `(s, x, y)` on `Icc a b ×ˢ (univ ×ˢ Eset lo hi)` for a `C¹` time-dependent
family of `C¹` `JetC i lo hi` curves `H : ℝ → ℝ → JetC i lo hi` (`1 ≤ i`).
Discharges BOTH `SlowB5.evalE_c1` AND `SlowB5.evalB_curve_c1` in one shot! -/
theorem jetCurveParam_c1 {i : ℕ} (hi1 : 1 ≤ i) {lo hi a b : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hab : a < b)
    (H Hs Hx : ℝ → ℝ → JetC i lo hi)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc a b ×ˢ univ))
    (hHs_cont : ContinuousOn (fun p : ℝ × ℝ => Hs p.1 p.2) (Icc a b ×ˢ univ))
    (hHx_cont : ContinuousOn (fun p : ℝ × ℝ => Hx p.1 p.2) (Icc a b ×ˢ univ))
    (hHs_diff : ∀ s ∈ Icc a b, ∀ x : ℝ, HasDerivWithinAt (fun σ => H σ x) (Hs s x) (Icc a b) s)
    (hHx_diff : ∀ s ∈ Icc a b, ∀ x : ℝ, HasDerivAt (fun ξ => H s ξ) (Hx s x) x) :
    ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => jetCurveEval (H p.1) p.2)
      (Icc a b ×ˢ (univ ×ˢ Eset lo hi)) := by
  let S : Set (ℝ × (ℝ × ℝ)) := Icc a b ×ˢ (univ ×ˢ Eset lo hi)
  have hS_ud : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_univ.prod (uniqueDiffOn_Eset hlo hlt))
  -- Continuous derivative formula `D(s, x, y)(ds, dx, dy) = ds * Re(Hs(s,x).0(y)) + dx * Re(Hx(s,x).0(y)) + dy * Re(H(s,x).1(y))`
  let f0 : ℝ × (ℝ × ℝ) → ℝ := fun p => jetCurveEval (H p.1) p.2
  let fs : ℝ × (ℝ × ℝ) → ℝ := fun p => jetCurveEval (Hs p.1) p.2
  let fx : ℝ × (ℝ × ℝ) → ℝ := fun p => jetCurveEval (Hx p.1) p.2
  let fy : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    if hy : p.2.2 ∈ Eset lo hi then ((H p.1 p.2.1).val ⟨1, by omega⟩ ⟨p.2.2, hy⟩).re else 0
  let pS : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let pX : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pY : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let D : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) := fun p => fs p • pS + fx p • pX + fy p • pY
  -- Continuity of any `(s, x, y) ↦ Re((K s x).val r y)` on `S` when `K` is `ContinuousOn` `Icc a b ×ˢ univ`
  have hcont_val : ∀ (K : ℝ → ℝ → JetC i lo hi) (r : Fin (i + 1)),
      ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
        if hy : p.2.2 ∈ Eset lo hi then ((K p.1 p.2.1).val r ⟨p.2.2, hy⟩).re else 0) S := by
    intro K r hK
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous (fun p : S => ((K p.1.1 p.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩).re) := by
      rw [continuous_iff_continuousAt]
      intro p₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hK_at : ContinuousAt (fun p : S => K p.1.1 p.1.2.1) p₀ :=
        (hK.comp_continuous ((continuous_fst.comp continuous_subtypeVal).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)))
          (fun p => ⟨p.2.1, trivial⟩)).continuousAt
      have hY_at : ContinuousAt (fun p : S => (K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩) p₀ :=
        ((K p₀.1.1 p₀.1.2.1).val r).continuous.continuousAt.comp
          ((continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)).subtype_mk
            (fun p => p.2.2.2)).continuousAt
      have hrf_pos : (0 : ℝ) < ((r : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r : ℕ)
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 hK_at (ε / (2 * ((r : ℕ).factorial : ℝ))) (by positivity)
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.1 hY_at (ε / 2) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
      rw [Real.dist_eq]
      have hA : |((K p.1.1 p.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩).re -
          ((K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩).re| < ε / 2 := by
        calc |((K p.1.1 p.1.2.1 - K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩).re|
            ≤ ‖(K p.1.1 p.1.2.1 - K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩‖ := Complex.abs_re_le_norm _
          _ ≤ ((r : ℕ).factorial : ℝ) * ‖K p.1.1 p.1.2.1 - K p₀.1.1 p₀.1.2.1‖ := JetC.apply_norm_le _ r _
          _ = ((r : ℕ).factorial : ℝ) * dist _ _ := by rw [dist_eq_norm]
          _ < ((r : ℕ).factorial : ℝ) * (ε / (2 * ((r : ℕ).factorial : ℝ))) :=
              mul_lt_mul_of_pos_left (h1 (lt_of_lt_of_le hp (min_le_left _ _))) hrf_pos
          _ = ε / 2 := by field_simp [hrf_pos.ne']
      have hB : |((K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩).re -
          ((K p₀.1.1 p₀.1.2.1).val r ⟨p₀.1.2.2, p₀.2.2.2⟩).re| < ε / 2 := by
        calc |((K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩ -
              (K p₀.1.1 p₀.1.2.1).val r ⟨p₀.1.2.2, p₀.2.2.2⟩).re|
            ≤ ‖(K p₀.1.1 p₀.1.2.1).val r ⟨p.1.2.2, p.2.2.2⟩ -
              (K p₀.1.1 p₀.1.2.1).val r ⟨p₀.1.2.2, p₀.2.2.2⟩‖ := Complex.abs_re_le_norm _
          _ = dist _ _ := (dist_eq_norm _ _).symm
          _ < ε / 2 := h2 (lt_of_lt_of_le hp (min_le_right _ _))
      exact (abs_sub_le _ _ _).trans_lt (by linarith)
    refine h1.congr fun p => ?_
    simp [p.2.2.2]
  have hfs_cont : ContinuousOn fs S := hcont_val Hs 0 hHs_cont
  have hfx_cont : ContinuousOn fx S := hcont_val Hx 0 hHx_cont
  have hfy_cont : ContinuousOn fy S := hcont_val H ⟨1, by omega⟩ hH_cont
  have hD_cont : ContinuousOn D S :=
    ((hfs_cont.smul continuousOn_const).add (hfx_cont.smul continuousOn_const)).add
      (hfy_cont.smul continuousOn_const)
  -- Verify `HasFDerivWithinAt f0 (D q) S q` at every `q ∈ S` via 3-step MVT decomposition!
  have hfd : ∀ q ∈ S, HasFDerivWithinAt f0 (D q) S q := by
    intro q hq
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hc6 : 0 < c / 6 := by positivity
    -- (1) Continuity of `Hs` near `(q.1, q.2.1)`
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 (hHs_cont (q.1, q.2.1) ⟨hq.1, trivial⟩) (c / 6) hc6
    -- (2) Continuity of `Hx` near `(q.1, q.2.1)`
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.1 (hHx_cont (q.1, q.2.1) ⟨hq.1, trivial⟩) (c / 6) hc6
    -- (3) Continuity of `H` near `(q.1, q.2.1)`
    obtain ⟨δ₃, hδ₃, h3⟩ := Metric.continuousWithinAt_iff.1 (hH_cont (q.1, q.2.1) ⟨hq.1, trivial⟩) (c / 6) hc6
    -- (4) Vertical derivative of `H q.1 q.2.1` at `q.2.2`
    have hHy : HasDerivWithinAt (fun y => if hy : y ∈ Eset lo hi then ((H q.1 q.2.1).val 0 ⟨y, hy⟩).re else 0)
        (((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re) (Eset lo hi) q.2.2 := by
      have hcd := JetC.hasDerivWithinAt_Eset (H q.1 q.2.1) hlo ⟨0, by omega⟩ hq.2.2
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt q.2.2 hcd
      have hval1 : Complex.reCLM (jetFun ((H q.1 q.2.1).val (⟨0, by omega⟩ : Fin i).succ) q.2.2) =
          (((H q.1 q.2.1).val ⟨1, by omega⟩) ⟨q.2.2, hq.2.2⟩).re := by
        simp only [Complex.reCLM_apply, jetFun_of_mem _ hq.2.2]; rfl
      rw [hval1] at hre
      have h0eq : (⟨0, by omega⟩ : Fin i).castSucc = (0 : Fin (i + 1)) := Fin.ext rfl
      refine hre.congr (fun y hy => ?_) ?_
      · simp only [Function.comp_apply, Complex.reCLM_apply, h0eq, jetFun_of_mem _ hy, hy, ↓reduceDIte]
      · simp only [Function.comp_apply, Complex.reCLM_apply, h0eq, jetFun_of_mem _ hq.2.2, hq.2.2, ↓reduceDIte]
    have hHy_l := Asymptotics.isLittleO_iff.1 (hasDerivWithinAt_iff_isLittleO.1 hHy) hc6
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hHy_l
    obtain ⟨δ₄, hδ₄, h4⟩ := hHy_l
    set δ := min (min δ₁ δ₂) (min (min δ₃ δ₄) lo)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ₃ hδ₄) hlo)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun p hdist hp => ?_⟩
    have hds : |p.1 - q.1| < δ := (Real.dist_eq _ _).symm.trans_lt ((le_max_left _ _).trans_lt hdist)
    have hdx : |p.2.1 - q.2.1| < δ := (Real.dist_eq _ _).symm.trans_lt
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hdist)
    have hdy : |p.2.2 - q.2.2| < δ := (Real.dist_eq _ _).symm.trans_lt
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hdist)
    have hD_eval : D q (p - q) =
        (((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re) * (p.1 - q.1) +
        (((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re) * (p.2.1 - q.2.1) +
        (((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re) * (p.2.2 - q.2.2) := by
      simp [D, fs, fx, fy, pS, pX, pY, jetCurveEval_of_mem _ hq.2.2, hq.2.2]
    rw [hD_eval, Real.norm_eq_abs]
    change |jetCurveEval (H p.1) p.2 - jetCurveEval (H q.1) q.2 - _| ≤ _
    rw [jetCurveEval_of_mem _ hp.2.2, jetCurveEval_of_mem _ hq.2.2]
    -- Split into:
    -- T1 = `(H p.1 p.2.1 - H q.1 q.2.1).0(p.2.2) - (H p.1 p.2.1 - H q.1 q.2.1).0(q.2.2)` (≤ (c/6)|dy|)
    -- T2 = `(H p.1 p.2.1 - H q.1 p.2.1).0(q.2.2) - Hs(q.1, q.2.1).0(q.2.2) * (p.1 - q.1)` (≤ (c/6)|ds|)
    -- T3 = `(H q.1 p.2.1 - H q.1 q.2.1).0(q.2.2) - Hx(q.1, q.2.1).0(q.2.2) * (p.2.1 - q.2.1)` (≤ (c/6)|dx|)
    -- T4 = `H(q.1, q.2.1).0(p.2.2) - H(q.1, q.2.1).0(q.2.2) - H(q.1, q.2.1).1(q.2.2) * (p.2.2 - q.2.2)` (≤ (c/6)|dy|)
    have hT1 : |(((H p.1 p.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re) -
        (((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re)| ≤
        (c / 6) * |p.2.2 - q.2.2| := by
      let Δ : JetC i lo hi := H p.1 p.2.1 - H q.1 q.2.1
      have hΔ : ‖Δ‖ ≤ c / 6 := by
        have hδ3 : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        have hd3 : dist (p.1, p.2.1) (q.1, q.2.1) < δ₃ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨lt_of_lt_of_le hds hδ3, lt_of_lt_of_le hdx hδ3⟩
        have h3' := h3 ⟨hp.1, trivial⟩ hd3
        rw [dist_eq_norm] at h3'; exact h3'.le
      have hseg : uIcc q.2.2 p.2.2 ⊆ Eset lo hi := by
        intro y hy
        have hδ_lo : δ ≤ lo := (min_le_right _ _).trans (min_le_right _ _)
        have hlt_lo : |p.2.2 - q.2.2| < lo := lt_of_lt_of_le hdy hδ_lo
        rcases (Eset_eq_union hlo ▸ hq.2.2 : q.2.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with hqn | hqp
        · have hpn : p.2.2 ∈ Icc (-hi) (-lo) := by
            rcases (Eset_eq_union hlo ▸ hp.2.2 : p.2.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with h | h
            · exact h
            · exfalso; linarith [hqn.2, h.1, (abs_lt.1 hlt_lo).2]
          exact Icc_neg_subset_Eset hlo (uIcc_subset_Icc hqn hpn hy)
        · have hpp : p.2.2 ∈ Icc lo hi := by
            rcases (Eset_eq_union hlo ▸ hp.2.2 : p.2.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi) with h | h
            · exfalso; linarith [hqp.1, h.2, (abs_lt.1 hlt_lo).1]
            · exact h
          exact Icc_pos_subset_Eset hlo (uIcc_subset_Icc hqp hpp hy)
      let g : ℝ → ℝ := fun y => (jetFun (Δ.val 0) y).re
      have hmvt : ‖g p.2.2 - g q.2.2‖ ≤ (c / 6) * ‖p.2.2 - q.2.2‖ := by
        refine (convex_uIcc q.2.2 p.2.2).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := fun y => (jetFun (Δ.val ⟨1, by omega⟩) y).re)
          (fun y hy => Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y
            ((JetC.hasDerivWithinAt_Eset Δ hlo ⟨0, by omega⟩ (hseg hy)).mono hseg))
          (fun y _ => by
            rw [Real.norm_eq_abs]
            have hle1 : ‖jetFun (Δ.val ⟨1, by omega⟩) y‖ ≤ ‖Δ‖ := by
              simpa using JetC.jetFun_norm_le_jet Δ ⟨1, by omega⟩ y
            exact (Complex.abs_re_le_norm _).trans (hle1.trans hΔ))
          left_mem_uIcc right_mem_uIcc
      have hgp : g p.2.2 = ((H p.1 p.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re := by
        simp only [g, jetFun_of_mem _ hp.2.2]; rfl
      have hgq : g q.2.2 = ((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re := by
        simp only [g, jetFun_of_mem _ hq.2.2]; rfl
      rw [hgp, hgq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact hmvt
    let φ : JetC i lo hi →L[ℝ] ℝ :=
      Complex.reCLM.comp ((JetC.evalCLM (0 : Fin (i + 1)) ⟨q.2.2, hq.2.2⟩).restrictScalars ℝ)
    have hφ_apply : ∀ K : JetC i lo hi, φ K = ((K.val 0) ⟨q.2.2, hq.2.2⟩).re := fun _ => rfl
    have hT2 : |((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
        ((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.1 - q.1)| ≤ (c / 6) * |p.1 - q.1| := by
      let g : ℝ → ℝ := fun σ => φ (H σ p.2.1) - φ (Hs q.1 q.2.1) * σ
      have hseg : uIcc q.1 p.1 ⊆ Icc a b := uIcc_subset_Icc hq.1 hp.1
      have hg_diff : ∀ σ ∈ uIcc q.1 p.1,
          HasDerivWithinAt g (φ (Hs σ p.2.1 - Hs q.1 q.2.1)) (uIcc q.1 p.1) σ := fun σ hσ => by
        have h1' := (φ.hasFDerivAt.comp_hasDerivWithinAt σ (hHs_diff σ (hseg hσ) p.2.1)).mono hseg
        have h2' : HasDerivWithinAt (fun t : ℝ => φ (Hs q.1 q.2.1) * t) (φ (Hs q.1 q.2.1)) (uIcc q.1 p.1) σ := by
          simpa only [mul_one] using (hasDerivAt_id' σ).hasDerivWithinAt.const_mul (φ (Hs q.1 q.2.1))
        have hsub := h1'.sub h2'
        rwa [← map_sub] at hsub
      have hmvt : ‖g p.1 - g q.1‖ ≤ (c / 6) * ‖p.1 - q.1‖ := by
        refine (convex_uIcc q.1 p.1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff
          (fun σ hσ => ?_) left_mem_uIcc right_mem_uIcc
        have hσ_dist : |σ - q.1| ≤ |p.1 - q.1| := by
          rcases le_total q.1 p.1 with hle | hle
          · rw [uIcc_of_le hle] at hσ
            rw [abs_of_nonneg (sub_nonneg.2 hσ.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hσ.2]
          · rw [uIcc_of_ge hle] at hσ
            rw [abs_of_nonpos (sub_nonpos.2 hσ.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hσ.1]
        have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hd1 : dist (σ, p.2.1) (q.1, q.2.1) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨lt_of_le_of_lt hσ_dist (lt_of_lt_of_le hds hδ1), lt_of_lt_of_le hdx hδ1⟩
        have h1' := h1 ⟨hseg hσ, trivial⟩ hd1
        rw [dist_eq_norm] at h1'
        have hnorm := h1'.le
        rw [Real.norm_eq_abs, hφ_apply]
        have hle0 : ‖((Hs σ p.2.1 - Hs q.1 q.2.1).val 0) ⟨q.2.2, hq.2.2⟩‖ ≤ ‖Hs σ p.2.1 - Hs q.1 q.2.1‖ := by
          simpa using JetC.apply_norm_le (Hs σ p.2.1 - Hs q.1 q.2.1) 0 ⟨q.2.2, hq.2.2⟩
        exact (Complex.abs_re_le_norm _).trans (hle0.trans hnorm)
      have heq_g : g p.1 - g q.1 = ((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.1 - q.1) := by
        dsimp only [g]; rw [hφ_apply, hφ_apply, hφ_apply]; ring
      rw [heq_g, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact hmvt
    have hT3 : |((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
        ((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.2.1 - q.2.1)| ≤ (c / 6) * |p.2.1 - q.2.1| := by
      let g : ℝ → ℝ := fun ξ => φ (H q.1 ξ) - φ (Hx q.1 q.2.1) * ξ
      have hg_diff : ∀ ξ ∈ uIcc q.2.1 p.2.1,
          HasDerivWithinAt g (φ (Hx q.1 ξ - Hx q.1 q.2.1)) (uIcc q.2.1 p.2.1) ξ := fun ξ _ => by
        have h1' : HasDerivWithinAt (fun ξ => φ (H q.1 ξ)) (φ (Hx q.1 ξ)) (uIcc q.2.1 p.2.1) ξ :=
          (φ.hasFDerivAt.comp_hasDerivAt ξ (hHx_diff q.1 hq.1 ξ)).hasDerivWithinAt
        have h2' : HasDerivWithinAt (fun t : ℝ => φ (Hx q.1 q.2.1) * t) (φ (Hx q.1 q.2.1)) (uIcc q.2.1 p.2.1) ξ := by
          simpa only [mul_one] using (hasDerivAt_id' ξ).hasDerivWithinAt.const_mul (φ (Hx q.1 q.2.1))
        have hsub := h1'.sub h2'
        rwa [← map_sub] at hsub
      have hmvt : ‖g p.2.1 - g q.2.1‖ ≤ (c / 6) * ‖p.2.1 - q.2.1‖ := by
        refine (convex_uIcc q.2.1 p.2.1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_diff
          (fun ξ hξ => ?_) left_mem_uIcc right_mem_uIcc
        have hξ_dist : |ξ - q.2.1| ≤ |p.2.1 - q.2.1| := by
          rcases le_total q.2.1 p.2.1 with hle | hle
          · rw [uIcc_of_le hle] at hξ
            rw [abs_of_nonneg (sub_nonneg.2 hξ.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hξ.2]
          · rw [uIcc_of_ge hle] at hξ
            rw [abs_of_nonpos (sub_nonpos.2 hξ.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hξ.1]
        have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
        have hd2 : dist (q.1, ξ) (q.1, q.2.1) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
          exact ⟨hδ₂, lt_of_le_of_lt hξ_dist (lt_of_lt_of_le hdx hδ2)⟩
        have h2' := h2 ⟨hq.1, trivial⟩ hd2
        rw [dist_eq_norm] at h2'
        have hnorm := h2'.le
        rw [Real.norm_eq_abs, hφ_apply]
        have hle0 : ‖((Hx q.1 ξ - Hx q.1 q.2.1).val 0) ⟨q.2.2, hq.2.2⟩‖ ≤ ‖Hx q.1 ξ - Hx q.1 q.2.1‖ := by
          simpa using JetC.apply_norm_le (Hx q.1 ξ - Hx q.1 q.2.1) 0 ⟨q.2.2, hq.2.2⟩
        exact (Complex.abs_re_le_norm _).trans (hle0.trans hnorm)
      have heq_g : g p.2.1 - g q.2.1 = ((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.2.1 - q.2.1) := by
        dsimp only [g]; rw [hφ_apply, hφ_apply, hφ_apply]; ring
      rw [heq_g, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      exact hmvt
    have hT4 : |((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
        ((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re * (p.2.2 - q.2.2)| ≤
        (c / 6) * |p.2.2 - q.2.2| := by
      have hδ4 : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have h4' := h4 (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdy hδ4) hp.2.2
      simpa only [hp.2.2, hq.2.2, ↓reduceDIte, smul_eq_mul, mul_comm (p.2.2 - q.2.2), Real.norm_eq_abs] using h4'
    have hsplit : ((H p.1 p.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
        (((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.1 - q.1) +
         ((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.2.1 - q.2.1) +
         ((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re * (p.2.2 - q.2.2)) =
        ((((H p.1 p.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re) -
          (((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re)) +
        (((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.1 - q.1)) +
        (((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.2.1 - q.2.1)) +
        (((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
          ((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re * (p.2.2 - q.2.2)) := by ring
    rw [hsplit]
    have hns : |p.1 - q.1| ≤ ‖p - q‖ := by
      rw [Prod.norm_def]; exact Real.norm_eq_abs _ ▸ le_max_left _ _
    have hnx : |p.2.1 - q.2.1| ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.norm_def]; exact Real.norm_eq_abs _ ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hny : |p.2.2 - q.2.2| ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.norm_def]; exact Real.norm_eq_abs _ ▸ (le_max_right _ _).trans (le_max_right _ _)
    have htri4 : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := fun x₁ x₂ x₃ x₄ => by
      linarith [abs_add_le (x₁ + x₂ + x₃) x₄, abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂]
    calc |((((H p.1 p.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re) -
            (((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re)) +
          (((H p.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
            ((Hs q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.1 - q.1)) +
          (((H q.1 p.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
            ((Hx q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re * (p.2.1 - q.2.1)) +
          (((H q.1 q.2.1).val 0 ⟨p.2.2, hp.2.2⟩).re - ((H q.1 q.2.1).val 0 ⟨q.2.2, hq.2.2⟩).re -
            ((H q.1 q.2.1).val ⟨1, by omega⟩ ⟨q.2.2, hq.2.2⟩).re * (p.2.2 - q.2.2))|
        ≤ (c / 6) * |p.2.2 - q.2.2| + (c / 6) * |p.1 - q.1| + (c / 6) * |p.2.1 - q.2.1| + (c / 6) * |p.2.2 - q.2.2| :=
          (htri4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)
      _ ≤ (c / 6) * ‖p - q‖ + (c / 6) * ‖p - q‖ + (c / 6) * ‖p - q‖ + (c / 6) * ‖p - q‖ := by gcongr
      _ ≤ c * ‖p - q‖ := by nlinarith [norm_nonneg (p - q)]
  change ContDiffOn ℝ ((0 : ℕ) + 1 : ℕ) f0 S
  rw [show (((0 + 1 : ℕ) : WithTop ℕ∞)) = (0 : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hS_ud]
  refine ⟨fun q hq => (hfd q hq).differentiableWithinAt, fun h => by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hD_cont.congr fun q hq => (hfd q hq).fderivWithin (hS_ud q hq)

/-! ### Section 2: `evalLineGraph` and `evalPerGraph` realizations & `CmLe` bounds -/

/-- Real physical graph evaluated from `f : WienerLine ρ (JetC i lo hi)`. -/
def evalLineGraph {i : ℕ} {lo hi ρ : ℝ} (f : WienerLine ρ (JetC i lo hi)) : ℝ × ℝ → ℝ :=
  jetCurveEval (wienerLineEval f)

/-- Real physical graph evaluated from `a : WienerPer N ρ (JetC i lo hi)`. -/
def evalPerGraph {i N : ℕ} {lo hi ρ : ℝ} (a : WienerPer N ρ (JetC i lo hi)) : ℝ × ℝ → ℝ :=
  jetCurveEval (wienerPerEval a)

lemma evalLineGraph_add {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (f g : WienerLine ρ (JetC i lo hi)) (q : ℝ × ℝ) :
    evalLineGraph (f + g) q = evalLineGraph f q + evalLineGraph g q := by
  unfold evalLineGraph jetCurveEval
  split_ifs with hy
  · have h_int : ∀ u : WienerLine ρ (JetC i lo hi),
        Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * q.1 * ξ) * I) • (u : ℝ → JetC i lo hi) ξ) volume := fun u =>
      (wienerLine_integrable_weight u).2.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight u).1)
        (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
    have hev : wienerLineEval (f + g) q.1 = wienerLineEval f q.1 + wienerLineEval g q.1 := by
      unfold wienerLineEval
      rw [← integral_add (h_int f) (h_int g)]
      refine integral_congr_ae ?_
      filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_add f g)] with ξ hξ
      rw [hξ, Pi.add_apply, smul_add]
    rw [hev]; rfl
  · simp

lemma evalLineGraph_sub {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (f g : WienerLine ρ (JetC i lo hi)) (q : ℝ × ℝ) :
    evalLineGraph (f - g) q = evalLineGraph f q - evalLineGraph g q := by
  unfold evalLineGraph jetCurveEval
  split_ifs with hy
  · have h_int : ∀ u : WienerLine ρ (JetC i lo hi),
        Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * q.1 * ξ) * I) • (u : ℝ → JetC i lo hi) ξ) volume := fun u =>
      (wienerLine_integrable_weight u).2.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight u).1)
        (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
    have hev : wienerLineEval (f - g) q.1 = wienerLineEval f q.1 - wienerLineEval g q.1 := by
      unfold wienerLineEval
      rw [← integral_sub (h_int f) (h_int g)]
      refine integral_congr_ae ?_
      filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_sub f g)] with ξ hξ
      rw [hξ, Pi.sub_apply, smul_sub]
    rw [hev]; rfl
  · simp

lemma evalPerGraph_add {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (a b : WienerPer N ρ (JetC i lo hi)) (q : ℝ × ℝ) :
    evalPerGraph (a + b) q = evalPerGraph a q + evalPerGraph b q := by
  unfold evalPerGraph jetCurveEval
  split_ifs with hy
  · have h_sum : ∀ u : WienerPer N ρ (JetC i lo hi),
        Summable (fun k : ℤ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (u : ℤ → JetC i lo hi) k) := fun u => by
      have hu := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp u))
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    have hev : wienerPerEval (a + b) q.1 = wienerPerEval a q.1 + wienerPerEval b q.1 := by
      unfold wienerPerEval
      rw [← (h_sum a).tsum_add (h_sum b)]
      refine tsum_congr fun k => ?_
      have hadd := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) k
      rw [hadd, Pi.add_apply, smul_add]
    rw [hev]; rfl
  · simp

lemma evalPerGraph_sub {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (a b : WienerPer N ρ (JetC i lo hi)) (q : ℝ × ℝ) :
    evalPerGraph (a - b) q = evalPerGraph a q - evalPerGraph b q := by
  unfold evalPerGraph jetCurveEval
  split_ifs with hy
  · have h_sum : ∀ u : WienerPer N ρ (JetC i lo hi),
        Summable (fun k : ℤ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (u : ℤ → JetC i lo hi) k) := fun u => by
      have hu := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp u))
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    have hev : wienerPerEval (a - b) q.1 = wienerPerEval a q.1 - wienerPerEval b q.1 := by
      unfold wienerPerEval
      rw [← (h_sum a).tsum_sub (h_sum b)]
      refine tsum_congr fun k => ?_
      have hsub := (ae_perWeight_iff _).1 (Lp.coeFn_sub a b) k
      rw [hsub, Pi.sub_apply, smul_sub]
    rw [hev]; rfl
  · simp

lemma evalPerGraph_smul {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ)
    (c : ℝ) (a : WienerPer N ρ (JetC i lo hi)) (q : ℝ × ℝ) :
    evalPerGraph (c • a) q = c * evalPerGraph a q := by
  unfold evalPerGraph jetCurveEval
  split_ifs with hy
  · have h_sum : Summable (fun k : ℤ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (a : ℤ → JetC i lo hi) k) := by
      have hu := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    have hev : wienerPerEval (c • a) q.1 = c • wienerPerEval a q.1 := by
      unfold wienerPerEval
      rw [← (h_sum.hasSum.const_smul c).tsum_eq]
      refine tsum_congr fun k => ?_
      have hsm := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a) k
      rw [hsm, Pi.smul_apply, smul_comm]
    rw [hev]
    change (c • ((wienerPerEval a q.1).val 0 ⟨q.2, hy⟩)).re = _
    simp [Complex.real_smul]
  · simp

lemma evalPerGraph_per {i N : ℕ} (hN : 1 ≤ N) {lo hi ρ : ℝ}
    (a : WienerPer N ρ (JetC i lo hi)) : PerX (N : ℝ) (evalPerGraph a) := fun q => by
  unfold evalPerGraph jetCurveEval
  split_ifs with hy
  · rw [wienerPerEval_periodic hN a q.1]
  · rfl

lemma evalLineGraph_odd {i : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) {f : WienerLine ρ (JetC i lo hi)}
    (hf : IsOddLine f) : OddGraph (evalLineGraph f) := fun q => by
  unfold evalLineGraph jetCurveEval
  have hmem : (-q).2 ∈ Eset lo hi ↔ q.2 ∈ Eset lo hi := by
    simp only [Prod.snd_neg, Eset, Set.mem_ofPred_eq, abs_neg]
  by_cases hy : q.2 ∈ Eset lo hi
  · have hyn : (-q).2 ∈ Eset lo hi := hmem.2 hy
    simp only [hy, hyn, ↓reduceDIte, Prod.fst_neg]
    have hint : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * q.1 * ξ) * I) • (f : ℝ → JetC i lo hi) ξ) volume :=
      (wienerLine_integrable_weight f).2.mono'
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul
          (wienerLine_integrable_weight f).1)
        (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
    have hev : wienerLineEval f (-q.1) = -(wienerLineEval f q.1).negJet := by
      unfold wienerLineEval
      have hsub := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ξ : ℝ => Complex.exp (↑(2 * π * (-q.1) * ξ) * I) • (f : ℝ → JetC i lo hi) ξ)
      rw [← hsub]
      have hcomm := negJetRLM.integral_comp_comm hint
      change _ = -negJetRLM (∫ ξ : ℝ, Complex.exp (↑(2 * π * q.1 * ξ) * I) • (f : ℝ → JetC i lo hi) ξ)
      rw [← hcomm, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hf] with ξ hξ
      have hmul : 2 * π * (-q.1) * (-ξ) = 2 * π * q.1 * ξ := by ring
      simp only [hmul]
      rw [hξ, smul_neg]
      change -(Complex.exp (↑(2 * π * q.1 * ξ) * I) • ((f : ℝ → JetC i lo hi) ξ).negJet) =
        -((Complex.exp (↑(2 * π * q.1 * ξ) * I) • (f : ℝ → JetC i lo hi) ξ).negJet)
      rw [JetC.negJet_smul]
    rw [hev]
    change ((-(wienerLineEval f q.1).negJet).val 0 ⟨-q.2, hyn⟩).re = _
    have hval : ((-(wienerLineEval f q.1).negJet).val 0 ⟨-q.2, hyn⟩) =
        -((wienerLineEval f q.1).val 0 ⟨q.2, hy⟩) := by
      simp [JetC.negJet]
    rw [hval, Complex.neg_re]
  · have hyn : (-q).2 ∉ Eset lo hi := fun h => hy (hmem.1 h)
    simp only [hy, hyn, ↓reduceDIte, neg_zero]

lemma evalPerGraph_odd {i N : ℕ} {lo hi ρ : ℝ} (hρ : 0 ≤ ρ) {a : WienerPer N ρ (JetC i lo hi)}
    (ha : IsOddPer a) : OddGraph (evalPerGraph a) := fun q => by
  unfold evalPerGraph jetCurveEval
  have hmem : (-q).2 ∈ Eset lo hi ↔ q.2 ∈ Eset lo hi := by
    simp only [Prod.snd_neg, Eset, Set.mem_ofPred_eq, abs_neg]
  by_cases hy : q.2 ∈ Eset lo hi
  · have hyn : (-q).2 ∈ Eset lo hi := hmem.2 hy
    simp only [hy, hyn, ↓reduceDIte, Prod.fst_neg]
    have hsum : Summable (fun k : ℤ => Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (a : ℤ → JetC i lo hi) k) := by
      have ha_int := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha_int)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
    have hev : wienerPerEval a (-q.1) = -(wienerPerEval a q.1).negJet := by
      unfold wienerPerEval
      rw [← (Equiv.neg ℤ).tsum_eq]
      change _ = -negJetRLM (∑' k : ℤ, Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (a : ℤ → JetC i lo hi) k)
      rw [negJetRLM.map_tsum hsum, ← tsum_neg]
      refine tsum_congr fun k => ?_
      simp only [Equiv.neg_apply, Int.cast_neg]
      have hmul : -q.1 * -(k : ℝ) / (N : ℝ) = q.1 * (k : ℝ) / (N : ℝ) := by ring
      rw [hmul, ha k, smul_neg]
      change -(Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • ((a : ℤ → JetC i lo hi) k).negJet) =
        -((Complex.exp (↑(q.1 * (k : ℝ) / N) * I) • (a : ℤ → JetC i lo hi) k).negJet)
      rw [JetC.negJet_smul]
    rw [hev]
    have hval : ((-(wienerPerEval a q.1).negJet).val 0 ⟨-q.2, hyn⟩) =
        -((wienerPerEval a q.1).val 0 ⟨q.2, hy⟩) := by
      simp [JetC.negJet]
    change ((-(wienerPerEval a q.1).negJet).val 0 ⟨-q.2, hyn⟩).re = _
    rw [hval, Complex.neg_re]
  · have hyn : (-q).2 ∉ Eset lo hi := fun h => hy (hmem.1 h)
    simp only [hy, hyn, ↓reduceDIte, neg_zero]

/-- `CmLe P k` bound for a band-limited `WienerLine` element (`0 ≤ ρ`). -/
theorem evalLineGraph_bandLimited_cmLe {k i : ℕ} (hki : k ≤ i) {P : Profile} (hP : P.IsStrip)
    {ρ Λ : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ) (f : WienerLine ρ (JetC i P.lo P.hi))
    (hsupp : HasFreqSupportLine Λ f) :
    CmLe P k (evalLineGraph f) ((2 : ℝ) ^ k * (k.factorial : ℝ) * max 1 (2 * π * Λ) ^ k * ‖f‖) := by
  obtain ⟨hcd, hder, _⟩ := wienerLineEval_bandLimited_contDiff_and_deriv hρ hΛ f hsupp
  have hB_nn : 0 ≤ max 1 (2 * π * Λ) ^ k * ‖f‖ := by positivity
  have hres := jetCurveEval_contDiffOn_le_and_bound hki hP.lo_pos hP.lo_lt_hi uniqueDiffOn_univ
    (wienerLineEval f) (max 1 (2 * π * Λ) ^ k * ‖f‖) hB_nn
    (hcd.of_le (by exact_mod_cast le_top)).contDiffOn
    (fun a ha x _ => by
      rw [iteratedDerivWithin_univ]
      calc ‖iteratedDeriv a (wienerLineEval f) x‖
          ≤ (2 * π * Λ) ^ a * ‖f‖ := hder a x
        _ ≤ max 1 (2 * π * Λ) ^ a * ‖f‖ := by gcongr; exact le_max_right _ _
        _ ≤ max 1 (2 * π * Λ) ^ k * ‖f‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 (2 * π * Λ)) ha) (norm_nonneg _))
  refine ⟨hres.1, fun j hj q hq => (hres.2 j hj q hq).trans ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ h12 hj
  have hrw : (2 : ℝ) ^ j * (k.factorial : ℝ) * (max 1 (2 * π * Λ) ^ k * ‖f‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (max 1 (2 * π * Λ) ^ k * ‖f‖) := by gcongr
  linarith

/-- `CmLe P k` bound for `WienerLine ρ` with `0 < ρ`. -/
theorem evalLineGraph_analytic_cmLe {k i : ℕ} (hki : k ≤ i) {P : Profile} (hP : P.IsStrip)
    {ρ : ℝ} (hρ : 0 < ρ) (f : WienerLine ρ (JetC i P.lo P.hi)) :
    CmLe P k (evalLineGraph f)
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k) * ‖f‖) := by
  obtain ⟨hcd, hder⟩ := wienerLineEval_contDiff_and_bound hρ f
  have hB_nn : 0 ≤ ((k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k) * ‖f‖ := by positivity
  have hres := jetCurveEval_contDiffOn_le_and_bound hki hP.lo_pos hP.lo_lt_hi uniqueDiffOn_univ
    (wienerLineEval f) (((k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k) * ‖f‖) hB_nn
    (hcd.of_le (by exact_mod_cast le_top)).contDiffOn
    (fun a ha x _ => by
      rw [iteratedDerivWithin_univ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hfac : (a.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
      have hpw : (2 * π / ρ) ^ a ≤ max 1 (2 * π / ρ) ^ k :=
        (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 * π / ρ)) a).trans
          (pow_le_pow_right₀ (le_max_left 1 (2 * π / ρ)) ha)
      calc ‖iteratedFDeriv ℝ a (wienerLineEval f) x‖
          ≤ ((2 * π) ^ a * (a.factorial : ℝ) / ρ ^ a) * ‖f‖ := hder a x
        _ = (a.factorial : ℝ) * (2 * π / ρ) ^ a * ‖f‖ := by rw [div_pow]; ring
        _ ≤ (k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k * ‖f‖ := by gcongr)
  refine ⟨hres.1, fun j hj q hq => (hres.2 j hj q hq).trans ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ h12 hj
  have hrw : (2 : ℝ) ^ j * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k) * ‖f‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (2 * π / ρ) ^ k) * ‖f‖) := by gcongr
  linarith

/-- `CmLe P k` tail bound for `evalLineGraph (wienerLineTrunc Λ f - f)` (`0 < ρ`). -/
theorem evalLineGraph_trunc_tail_cmLe {k i : ℕ} (hki : k ≤ i) {P : Profile} (hP : P.IsStrip)
    {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) (f : WienerLine ρ (JetC i P.lo P.hi)) :
    CmLe P k (fun q => evalLineGraph (wienerLineTrunc Λ f) q - evalLineGraph f q)
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖f‖) := by
  have hcd1 := (wienerLineEval_contDiff_and_bound hρ f).1
  have hcd2 := (wienerLineEval_contDiff_and_bound hρ (wienerLineTrunc Λ f)).1
  have hB_nn : 0 ≤ ((k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖f‖ := by positivity
  let G : ℝ → JetC i P.lo P.hi := fun t => wienerLineEval (wienerLineTrunc Λ f) t - wienerLineEval f t
  have hG_eq : (fun q => evalLineGraph (wienerLineTrunc Λ f) q - evalLineGraph f q) = jetCurveEval G := by
    ext q; unfold evalLineGraph jetCurveEval G; split_ifs with hy <;> simp
  rw [hG_eq]
  have hres := jetCurveEval_contDiffOn_le_and_bound hki hP.lo_pos hP.lo_lt_hi uniqueDiffOn_univ
    G (((k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖f‖) hB_nn
    ((hcd2.sub hcd1).of_le (by exact_mod_cast le_top)).contDiffOn
    (fun a ha x _ => by
      rw [iteratedDerivWithin_univ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hneg : G = -(fun t => wienerLineEval f t - wienerLineEval (wienerLineTrunc Λ f) t) := by
        ext t; simp [G]
      rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
      have hfac : (a.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
      have hpw : (4 * π / ρ) ^ a ≤ max 1 (4 * π / ρ) ^ k :=
        (pow_le_pow_left₀ (by positivity) (le_max_right 1 (4 * π / ρ)) a).trans
          (pow_le_pow_right₀ (le_max_left 1 (4 * π / ρ)) ha)
      calc ‖iteratedFDeriv ℝ a (fun t => wienerLineEval f t - wienerLineEval (wienerLineTrunc Λ f) t) x‖
          ≤ ((2 * π) ^ a * (a.factorial : ℝ) / (ρ / 2) ^ a) * exp (-(ρ / 2) * Λ) * ‖f‖ :=
            wienerLineTrunc_tail_cm_bound hρ hΛ f a x
        _ = (a.factorial : ℝ) * (4 * π / ρ) ^ a * exp (-(ρ / 2) * Λ) * ‖f‖ := by
            have h4 : (4 * π / ρ) ^ a = (2 * π) ^ a / (ρ / 2) ^ a := by
              rw [← div_pow]; congr 1; field_simp [hρ.ne']; ring
            rw [h4]; ring
        _ ≤ (k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ) * ‖f‖ := by gcongr)
  refine ⟨hres.1, fun j hj q hq => (hres.2 j hj q hq).trans ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ h12 hj
  have hrw : (2 : ℝ) ^ j * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖f‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (4 * π / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖f‖) := by gcongr
  linarith

/-- `CmLe P k` bound for `WienerPer N ρ` with `0 < N`, `0 < ρ`. -/
theorem evalPerGraph_analytic_cmLe {k i N : ℕ} (hki : k ≤ i) {P : Profile} (hP : P.IsStrip)
    (hN : 0 < N) {ρ : ℝ} (hρ : 0 < ρ) (a : WienerPer N ρ (JetC i P.lo P.hi)) :
    CmLe P k (evalPerGraph a)
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k.factorial : ℝ) * max 1 (1 / ρ) ^ k) * ‖a‖) := by
  obtain ⟨hcd, hder⟩ := wienerPerEval_contDiff_and_bound hN hρ a
  have hB_nn : 0 ≤ ((k.factorial : ℝ) * max 1 (1 / ρ) ^ k) * ‖a‖ := by positivity
  have hres := jetCurveEval_contDiffOn_le_and_bound hki hP.lo_pos hP.lo_lt_hi uniqueDiffOn_univ
    (wienerPerEval a) (((k.factorial : ℝ) * max 1 (1 / ρ) ^ k) * ‖a‖) hB_nn
    (hcd.of_le (by exact_mod_cast le_top)).contDiffOn
    (fun r hr x _ => by
      rw [iteratedDerivWithin_univ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hfac : (r.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
      have hpw : (1 / ρ) ^ r ≤ max 1 (1 / ρ) ^ k :=
        (pow_le_pow_left₀ (by positivity) (le_max_right 1 (1 / ρ)) r).trans
          (pow_le_pow_right₀ (le_max_left 1 (1 / ρ)) hr)
      calc ‖iteratedFDeriv ℝ r (wienerPerEval a) x‖
          ≤ ((r.factorial : ℝ) / ρ ^ r) * ‖a‖ := hder r x
        _ = (r.factorial : ℝ) * (1 / ρ) ^ r * ‖a‖ := by rw [one_div_pow]; ring
        _ ≤ (k.factorial : ℝ) * max 1 (1 / ρ) ^ k * ‖a‖ := by gcongr)
  refine ⟨hres.1, fun j hj q hq => (hres.2 j hj q hq).trans ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ h12 hj
  have hrw : (2 : ℝ) ^ j * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (1 / ρ) ^ k) * ‖a‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (1 / ρ) ^ k) * ‖a‖) := by gcongr
  linarith

/-- `CmLe P k` tail bound for `evalPerGraph (wienerPerTrunc Λ a - a)` (`0 < N, 0 < ρ`). -/
theorem evalPerGraph_trunc_tail_cmLe {k i N : ℕ} (hki : k ≤ i) {P : Profile} (hP : P.IsStrip)
    (hN : 0 < N) {ρ Λ : ℝ} (hρ : 0 < ρ) (a : WienerPer N ρ (JetC i P.lo P.hi)) :
    CmLe P k (fun q => evalPerGraph (wienerPerTrunc Λ a) q - evalPerGraph a q)
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖a‖) := by
  have hcd1 := (wienerPerEval_contDiff_and_bound hN hρ a).1
  have hcd2 := (wienerPerEval_contDiff_and_bound hN hρ (wienerPerTrunc Λ a)).1
  have hB_nn : 0 ≤ ((k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖a‖ := by positivity
  let G : ℝ → JetC i P.lo P.hi := fun t => wienerPerEval (wienerPerTrunc Λ a) t - wienerPerEval a t
  have hG_eq : (fun q => evalPerGraph (wienerPerTrunc Λ a) q - evalPerGraph a q) = jetCurveEval G := by
    ext q; unfold evalPerGraph jetCurveEval G; split_ifs with hy <;> simp
  rw [hG_eq]
  have hres := jetCurveEval_contDiffOn_le_and_bound hki hP.lo_pos hP.lo_lt_hi uniqueDiffOn_univ
    G (((k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖a‖) hB_nn
    ((hcd2.sub hcd1).of_le (by exact_mod_cast le_top)).contDiffOn
    (fun r hr x _ => by
      rw [iteratedDerivWithin_univ, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hneg : G = -(fun t => wienerPerEval a t - wienerPerEval (wienerPerTrunc Λ a) t) := by
        ext t; simp [G]
      rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
      have hfac : (r.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
      have hpw : (2 / ρ) ^ r ≤ max 1 (2 / ρ) ^ k :=
        (pow_le_pow_left₀ (by positivity) (le_max_right 1 (2 / ρ)) r).trans
          (pow_le_pow_right₀ (le_max_left 1 (2 / ρ)) hr)
      calc ‖iteratedFDeriv ℝ r (fun t => wienerPerEval a t - wienerPerEval (wienerPerTrunc Λ a) t) x‖
          ≤ ((r.factorial : ℝ) / (ρ / 2) ^ r) * exp (-(ρ / 2) * Λ) * ‖a‖ :=
            wienerPerTrunc_tail_cm_bound hN hρ a r x
        _ = (r.factorial : ℝ) * (2 / ρ) ^ r * exp (-(ρ / 2) * Λ) * ‖a‖ := by
            rw [div_pow, div_pow]; field_simp [hρ.ne']
        _ ≤ (k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ) * ‖a‖ := by gcongr)
  refine ⟨hres.1, fun j hj q hq => (hres.2 j hj q hq).trans ?_⟩
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ h12 hj
  have hrw : (2 : ℝ) ^ j * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖a‖) ≤
      (2 : ℝ) ^ k * (k.factorial : ℝ) * (((k.factorial : ℝ) * max 1 (2 / ρ) ^ k * exp (-(ρ / 2) * Λ)) * ‖a‖) := by gcongr
  linarith

lemma evalLineGraph_deriv_x {i : ℕ} {lo hi ρ Λ : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (f : WienerLine ρ (JetC i lo hi)) (hsupp : HasFreqSupportLine Λ f)
    {q : ℝ × ℝ} (hq : q.2 ∈ Eset lo hi) :
    deriv (fun x => evalLineGraph f (x, q.2)) q.1 = evalLineGraph (wienerLineDeriv Λ f) q := by
  have hd := (wienerLineEval_bandLimited_contDiff_and_deriv hρ hΛ f hsupp).2.2 q.1
  let φ : JetC i lo hi →L[ℝ] ℝ :=
    Complex.reCLM.comp ((JetC.evalCLM (0 : Fin (i + 1)) ⟨q.2, hq⟩).restrictScalars ℝ)
  have h1 := φ.hasFDerivAt.comp_hasDerivAt q.1 hd
  have hfun : (fun x => evalLineGraph f (x, q.2)) = φ ∘ wienerLineEval f := by
    ext x; simp [evalLineGraph, jetCurveEval, hq, φ]
  rw [hfun, h1.deriv]
  simp [evalLineGraph, jetCurveEval, hq, φ]

lemma evalPerGraph_deriv_x {i N : ℕ} {lo hi ρ Λ : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (a : WienerPer N ρ (JetC i lo hi)) (hsupp : HasFreqSupportPer N Λ a)
    {q : ℝ × ℝ} (hq : q.2 ∈ Eset lo hi) :
    deriv (fun x => evalPerGraph a (x, q.2)) q.1 = evalPerGraph (wienerPerDeriv N Λ a) q := by
  have hd := wienerPerEval_hasDerivAt hρ hΛ a hsupp q.1
  let φ : JetC i lo hi →L[ℝ] ℝ :=
    Complex.reCLM.comp ((JetC.evalCLM (0 : Fin (i + 1)) ⟨q.2, hq⟩).restrictScalars ℝ)
  have h1 := φ.hasFDerivAt.comp_hasDerivAt q.1 hd
  have hfun : (fun x => evalPerGraph a (x, q.2)) = φ ∘ wienerPerEval a := by
    ext x; simp [evalPerGraph, jetCurveEval, hq, φ]
  rw [hfun, h1.deriv]
  simp [evalPerGraph, jetCurveEval, hq, φ]

/-! ### Section 3: `C^m` chain-rule bound for `-r(x, invLabel P Z q) * ∂_Y(graphScalar P Z)(q)` -/

private lemma iteratedFDerivWithin_component_eq {P : Profile} (hP : P.IsStrip)
    {a b : ℝ} (hab : (a = P.lo ∧ b = P.hi) ∨ (a = -P.hi ∧ b = -P.lo))
    (f : ℝ × ℝ → ℝ) (k : ℕ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc a b) :
    iteratedFDerivWithin ℝ k f ((univ : Set ℝ) ×ˢ Icc a b) q =
      iteratedFDerivWithin ℝ k f ((univ : Set ℝ) ×ˢ P.E) q := by
  have hsub : (univ : Set ℝ) ×ˢ Icc a b ⊆ (univ : Set ℝ) ×ˢ P.E := by
    intro p hp
    refine ⟨mem_univ _, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rw [abs_of_pos (lt_of_lt_of_le hP.lo_pos hp.2.1)]; exact hp.2.1,
             by rw [abs_of_pos (lt_of_lt_of_le hP.lo_pos hp.2.1)]; exact hp.2.2⟩
    · have hneg : p.2 < 0 := by linarith [hP.lo_pos, hp.2.2]
      exact ⟨by rw [abs_of_neg hneg]; linarith [hp.2.2],
             by rw [abs_of_neg hneg]; linarith [hp.2.1]⟩
  have hev : (univ : Set ℝ) ×ˢ Icc a b =ᶠ[𝓝 q] (univ : Set ℝ) ×ˢ P.E := by
    rw [Filter.eventuallyEqSet_iff]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
        (⟨trivial, lt_of_lt_of_le hP.lo_pos hq.1⟩ : q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ))] with p hp
      have hp_pos : 0 < p.2 := hp.2
      simp only [mem_prod, mem_univ, true_and, mem_Icc, Profile.E, Set.mem_ofPred_eq, abs_of_pos hp_pos]
    · filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (⟨trivial, show q.2 < 0 by linarith [hP.lo_pos, hq.2]⟩ : q ∈ (univ : Set ℝ) ×ˢ Iio (0 : ℝ))] with p hp
      have hp_neg : p.2 < 0 := hp.2
      simp only [mem_prod, mem_univ, true_and, mem_Icc, Profile.E, Set.mem_ofPred_eq, abs_of_neg hp_neg]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact iteratedFDerivWithin_congr_set hev k

private lemma mono_of_abs_fderiv_le_half_aux {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F)
    (hFy : ∀ x y, |fderiv ℝ F (x, y) (0, 1)| ≤ 1 / 2) (x y₁ y₂ : ℝ) (hle : y₁ ≤ y₂) :
    (y₂ - y₁) / 2 ≤ (y₂ + F (x, y₂)) - (y₁ + F (x, y₁)) := by
  let g : ℝ → ℝ := fun y => y + F (x, y) - y / 2
  have hg_diff : ∀ y : ℝ, HasDerivAt g (1 / 2 + fderiv ℝ F (x, y) (0, 1)) y := fun y => by
    have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ => F (x, t)) (fderiv ℝ F (x, y) (0, 1)) y :=
      (hF (x, y)).hasFDerivAt.comp_hasDerivAt y h1
    have h3 : HasDerivAt (fun t : ℝ => t + F (x, t) - t / 2) (1 + fderiv ℝ F (x, y) (0, 1) - 1 / 2) y :=
      ((hasDerivAt_id y).add h2).sub ((hasDerivAt_id y).div_const 2)
    convert h3 using 1; ring
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun y => (hg_diff y).differentiableAt) fun y => by
    rw [(hg_diff y).deriv]; linarith [(abs_le.1 (hFy x y)).1]
  have hle' := hmono hle
  dsimp only [g] at hle'
  linarith

/-- Pointwise `C^m` chain-rule bound for the scalar-level residual product
`q ↦ -r(q.1, invLabel P Z q) * fderiv ℝ (graphScalar P Z) q (0, 1)`, discharging `SlowB5.resE_cm_bound`. -/
theorem resGraph_scalar_cm_bound {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ ε₀ > (0 : ℝ), ∃ C_res ≥ (0 : ℝ), ∀ (Z r : ℝ × ℝ → ℝ) (B : ℝ),
      0 ≤ B → GraphOK P Z → CmLe P (m + 1) Z ε₀ → CmLe P m r B →
      ∀ k ≤ m, ∀ p : ℝ × ℝ,
        ‖iteratedFDeriv ℝ k
            (fun q : ℝ × ℝ => -r (q.1, invLabel P Z q) * fderiv ℝ (graphScalar P Z) q (0, 1)) p‖ ≤
          C_res * B := by
  let m' : ℕ := m + 1
  have hm' : 1 ≤ m' := Nat.succ_pos m
  obtain ⟨ε₁, hε₁_pos, C_W, hCW_nn, hGS⟩ := FinishAux.graphScalar_contDiff_and_bounds hP m' hm'
  let η : ℝ := min ((P.hi - P.lo) / (4 * ((m' : ℝ) + 1))) (P.lo / 2)
  have hη_pos : 0 < η :=
    lt_min (div_pos (sub_pos.mpr hP.lo_lt_hi) (by positivity)) (by linarith [hP.lo_pos])
  have hη_le_m' : η ≤ (P.hi - P.lo) / (4 * ((m' : ℝ) + 1)) := min_le_left _ _
  have hη_le_m : η ≤ (P.hi - P.lo) / (4 * ((m : ℝ) + 1)) := hη_le_m'.trans
    (div_le_div_of_nonneg_left (sub_nonneg.2 hP.lo_lt_hi.le) (by positivity)
      (by dsimp only [m']; push_cast; linarith))
  have hη_le_neg_m' : η ≤ ((-P.lo) - (-P.hi)) / (4 * ((m' : ℝ) + 1)) := by
    have : (-P.lo) - (-P.hi) = P.hi - P.lo := by ring
    rw [this]; exact hη_le_m'
  have hη_le_neg_m : η ≤ ((-P.lo) - (-P.hi)) / (4 * ((m : ℝ) + 1)) := by
    have : (-P.lo) - (-P.hi) = P.hi - P.lo := by ring
    rw [this]; exact hη_le_m
  obtain ⟨KpZ, hKpZ1, hExtZ_pos⟩ := FinishAux.hestenesExt_contDiff_and_pointwise_bound m' hP.lo_lt_hi hη_pos hη_le_m'
  obtain ⟨KnZ, hKnZ1, hExtZ_neg⟩ := FinishAux.hestenesExt_contDiff_and_pointwise_bound m'
    (by linarith [hP.lo_lt_hi] : -P.hi < -P.lo) hη_pos hη_le_neg_m'
  obtain ⟨Kpr, hKpr1, hExtr_pos⟩ := FinishAux.hestenesExt_contDiff_and_pointwise_bound m hP.lo_lt_hi hη_pos hη_le_m
  obtain ⟨Knr, hKnr1, hExtr_neg⟩ := FinishAux.hestenesExt_contDiff_and_pointwise_bound m
    (by linarith [hP.lo_lt_hi] : -P.hi < -P.lo) hη_pos hη_le_neg_m
  obtain ⟨Cimp, hCimp_ge, hImp_bd⟩ := FinishAux.globalImplicit_deriv_bound
  let KZ : ℝ := max KpZ KnZ
  have hKZ1 : 1 ≤ KZ := hKpZ1.trans (le_max_left _ _)
  let Kr : ℝ := max Kpr Knr
  have hKr1 : 1 ≤ Kr := hKpr1.trans (le_max_left _ _)
  let ε₀ : ℝ := min ε₁ (1 / (4 * KZ))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (by positivity)
  let Dg : ℝ := max 1 (∑ s ∈ Finset.range (m' + 1), Cimp s 1)
  have hDg1 : 1 ≤ Dg := le_max_left _ _
  -- Combined chain-rule + Leibniz constant `C_res`
  let C_comp : ℝ := (m.factorial : ℝ) * Kr * Dg ^ m
  let C_res : ℝ := (2 : ℝ) ^ m * C_comp * max 1 C_W
  refine ⟨ε₀, hε₀_pos, C_res, by positivity, fun Z r B hB_nn hZ_ok hZ_cm hr_cm k hk p => ?_⟩
  have hZ_cm_ε1 : CmLe P m' Z ε₁ :=
    ⟨hZ_cm.1, fun j hj q hq => (hZ_cm.2 j hj q hq).trans (min_le_left _ _)⟩
  obtain ⟨hW_cd, hW_bd⟩ := hGS Z hZ_ok hZ_cm_ε1
  -- `gW(q) := fderiv ℝ (graphScalar P Z) q (0, 1)` is `ContDiff ℝ m` with `‖D^j gW‖ ≤ C_W`!
  let gW : ℝ × ℝ → ℝ := fun q => fderiv ℝ (graphScalar P Z) q (0, 1)
  have hgW_cd : ContDiff ℝ m gW := by
    have hfd : ContDiff ℝ m (fderiv ℝ (graphScalar P Z)) :=
      hW_cd.fderiv_right (by exact_mod_cast le_rfl : (m : WithTop ℕ∞) + 1 ≤ (m' : WithTop ℕ∞))
    exact hfd.clm_apply contDiff_const
  have hgW_bd : ∀ j ≤ m, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ j gW q‖ ≤ max 1 C_W := fun j hj q => by
    let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hev_norm : ‖ev01‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      calc ‖L (0, 1)‖ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
        _ = 1 * ‖L‖ := by rw [h01, mul_one, one_mul]
    have hfd_cd : ContDiff ℝ m (fderiv ℝ (graphScalar P Z)) :=
      hW_cd.fderiv_right (by exact_mod_cast le_rfl : (m : WithTop ℕ∞) + 1 ≤ (m' : WithTop ℕ∞))
    have heq_gW : gW = ev01 ∘ fderiv ℝ (graphScalar P Z) := rfl
    have hj_le : (j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hj
    rw [heq_gW, ev01.iteratedFDeriv_comp_left ((hfd_cd.of_le hj_le).contDiffAt) (by exact_mod_cast le_rfl)]
    calc ‖ev01.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ (graphScalar P Z)) q)‖
        ≤ ‖ev01‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ (graphScalar P Z)) q‖ := ev01.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) (graphScalar P Z) q‖ := by
          rw [norm_iteratedFDeriv_fderiv]
          exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (j + 1) (graphScalar P Z) q‖ := one_mul _
      _ ≤ C_W := hW_bd (j + 1) (Nat.succ_le_succ hj) q
      _ ≤ max 1 C_W := le_max_right _ _
  -- Build Hestenes extensions on `[P.lo, P.hi]` and `[-P.hi, -P.lo]`
  have hsub_pos : (univ : Set ℝ) ×ˢ Icc P.lo P.hi ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by simp [Profile.E, abs_of_pos (lt_of_lt_of_le hP.lo_pos hq.2.1), hq.2.1, hq.2.2]⟩
  have hsub_neg : (univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo) ⊆ (univ : Set ℝ) ×ˢ P.E :=
    fun q hq => ⟨mem_univ _, by
      have hneg : q.2 < 0 := by linarith [hP.lo_pos, hq.2.2]
      simp [Profile.E, abs_of_neg hneg]; constructor <;> linarith [hq.2.1, hq.2.2]⟩
  -- Helper proving the derivative bound for one half-plane (`a < b`, either `[P.lo, P.hi]` or `[-P.hi, -P.lo]`)
  have hhalf : ∀ {a b : ℝ} (hab : (a = P.lo ∧ b = P.hi) ∨ (a = -P.hi ∧ b = -P.lo))
      (hab_lt : a < b) (hsub : (univ : Set ℝ) ×ˢ Icc a b ⊆ (univ : Set ℝ) ×ˢ P.E)
      (hZ_cd : ContDiff ℝ m' (FinishAux.hestenesExt m' a b η Z))
      (hZ_le : ∀ j ≤ m', ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m' a b η Z) q‖ ≤ 1 / 4)
      (hr_cd : ContDiff ℝ m (FinishAux.hestenesExt m a b η r))
      (hr_le : ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m a b η r) q‖ ≤ Kr * B)
      (hside : ∀ q : ℝ × ℝ, (a = P.lo ∧ b = P.hi → -P.lo / 2 < q.2) ∧ (a = -P.hi ∧ b = -P.lo → q.2 < P.lo / 2) →
        ∀ g : ℝ × ℝ → ℝ, (∀ w, g w + FinishAux.hestenesExt m' a b η Z (w.1, g w) = w.2) →
          -r (q.1, invLabel P Z q) * gW q = -(FinishAux.hestenesExt m a b η r (q.1, g q)) * gW q),
      ((a = P.lo ∧ b = P.hi → -P.lo / 2 < p.2) ∧ (a = -P.hi ∧ b = -P.lo → p.2 < P.lo / 2)) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => -r (q.1, invLabel P Z q) * gW q) p‖ ≤ C_res * B := by
    intro a b hab _ _ hZ_cd hZ_le hr_cd hr_le hside hp_side
    have hFy : ∀ x y, |fderiv ℝ (FinishAux.hestenesExt m' a b η Z) (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (FinishAux.hestenesExt m' a b η Z) (x, y) (0, 1)‖
          ≤ ‖fderiv ℝ (FinishAux.hestenesExt m' a b η Z) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 1 (FinishAux.hestenesExt m' a b η Z) (x, y)‖ := by
            rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
        _ ≤ 1 / 4 := hZ_le 1 hm' (x, y)
        _ ≤ 1 / 2 := by norm_num
    obtain ⟨g, hg_eq, _, hg_cd, hg_fd⟩ := FinishAux.globalImplicit_exists_contDiff hm' hZ_cd hFy
    -- Local equality on an open neighborhood of `p`!
    have hev : (fun q : ℝ × ℝ => -r (q.1, invLabel P Z q) * gW q) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ => -(FinishAux.hestenesExt m a b η r (q.1, g q)) * gW q := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (hp_side.1 ⟨rfl, rfl⟩)] with q hq
        exact hside q ⟨fun _ => hq, fun h => by linarith [h.1, hP.lo_pos, hP.lo_lt_hi]⟩ g hg_eq
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (hp_side.2 ⟨rfl, rfl⟩)] with q hq
        exact hside q ⟨fun h => by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], fun _ => hq⟩ g hg_eq
    have heq_it : iteratedFDeriv ℝ k (fun q : ℝ × ℝ => -r (q.1, invLabel P Z q) * gW q) p =
        iteratedFDeriv ℝ k (fun q : ℝ × ℝ => -(FinishAux.hestenesExt m a b η r (q.1, g q)) * gW q) p := by
      rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
      exact Filter.EventuallyEq.iteratedFDerivWithin_eq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds k
    rw [heq_it]
    -- Bound `Φ(q) := (q.1, g q)` derivatives of order `1 ≤ s ≤ m` by `Dg ^ s`!
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, g q)
    have hΦ_cd : ContDiff ℝ m Φ := contDiff_fst.prodMk (hg_cd.of_le (by exact_mod_cast Nat.le_succ m))
    have hΦ_bd : ∀ s, 1 ≤ s → s ≤ m → ∀ q, ‖iteratedFDeriv ℝ s Φ q‖ ≤ Dg ^ s := fun s hs1 hsm q => by
      have hg_s : ‖iteratedFDeriv ℝ s g q‖ ≤ Dg ^ s := by
        have h1 := hImp_bd hm' hZ_cd hFy hg_cd hg_fd q 1 le_rfl
          (fun j _ hjm => (hZ_le j hjm _).trans (by norm_num)) s hs1 (hsm.trans (Nat.le_succ m))
        have h2 : Cimp s 1 ≤ Dg :=
          (Finset.single_le_sum (fun j _ => le_trans zero_le_one (hCimp_ge j 1 le_rfl))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsm.trans (Nat.le_succ m))))).trans (le_max_right _ _)
        exact h1.trans (h2.trans (le_self_pow₀ hDg1 (by omega)))
      have hfst_s : ‖iteratedFDeriv ℝ s (Prod.fst : ℝ × ℝ → ℝ) q‖ ≤ Dg ^ s := by
        cases s with
        | zero => omega
        | succ s' =>
          cases s' with
          | zero =>
            rw [norm_iteratedFDeriv_one, hasFDerivAt_fst.fderiv]
            have hfst1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
              rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]; exact le_max_left _ _
            exact hfst1.trans (by simpa using hDg1)
          | succ s'' =>
            have hf0 : iteratedFDeriv ℝ (s'' + 1) (fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ)) q = 0 := by
              have hc : fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) = fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ :=
                funext fun _ => hasFDerivAt_fst.fderiv
              rw [hc]; exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero s'') _) q
            rw [← norm_iteratedFDeriv_fderiv, hf0, norm_zero]; positivity
      have hprod_le : ‖iteratedFDeriv ℝ s Φ q‖ ≤
          max ‖iteratedFDeriv ℝ s (Prod.fst : ℝ × ℝ → ℝ) q‖ ‖iteratedFDeriv ℝ s g q‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
        have hs_le : (s : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hsm
        have hcomp_fst := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
          ((hΦ_cd.of_le hs_le).contDiffAt (x := q)) (by exact_mod_cast le_rfl)
        have hcomp_snd := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
          ((hΦ_cd.of_le hs_le).contDiffAt (x := q)) (by exact_mod_cast le_rfl)
        have hf1 : (iteratedFDeriv ℝ s Φ q v).1 = iteratedFDeriv ℝ s (Prod.fst : ℝ × ℝ → ℝ) q v :=
          (congrArg (fun M => M v) hcomp_fst).symm
        have hf2 : (iteratedFDeriv ℝ s Φ q v).2 = iteratedFDeriv ℝ s g q v :=
          (congrArg (fun M => M v) hcomp_snd).symm
        rw [Prod.norm_def, hf1, hf2, max_le_iff]
        exact ⟨(ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
               (ContinuousMultilinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      exact hprod_le.trans (max_le hfst_s hg_s)
    -- Bound `‖D^j (-(rt ∘ Φ)) p‖ ≤ C_comp * B` for all `j ≤ k` via Faà di Bruno!
    let Rcomp : ℝ × ℝ → ℝ := fun q => -(FinishAux.hestenesExt m a b η r (Φ q))
    have hRcomp_cd : ContDiff ℝ m Rcomp := (hr_cd.comp hΦ_cd).neg
    have hRcomp_bd : ∀ j ≤ m, ‖iteratedFDeriv ℝ j Rcomp p‖ ≤ C_comp * B := fun j hj => by
      have hneg : Rcomp = -(FinishAux.hestenesExt m a b η r ∘ Φ) := rfl
      rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
      have hcomp := norm_iteratedFDeriv_comp_le hr_cd hΦ_cd (by exact_mod_cast hj) p
        (fun s hs => hr_le s (hs.trans hj) (Φ p))
        (fun s hs1 hsj => hΦ_bd s hs1 (hsj.trans hj) p)
      have hfac : (j.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
      have hpow : Dg ^ j ≤ Dg ^ m := pow_le_pow_right₀ hDg1 hj
      calc ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m a b η r ∘ Φ) p‖
          ≤ (j.factorial : ℝ) * (Kr * B) * Dg ^ j := hcomp
        _ = ((j.factorial : ℝ) * Kr * Dg ^ j) * B := by ring
        _ ≤ ((m.factorial : ℝ) * Kr * Dg ^ m) * B := by gcongr
        _ = C_comp * B := rfl
    -- Apply Leibniz rule (`norm_iteratedFDeriv_mul_le`) to `Rcomp * gW`!
    have hk_le : (k : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hk
    have hmul_bd := norm_iteratedFDeriv_mul_le
      (𝕜 := ℝ) (f := Rcomp) (g := gW) (hRcomp_cd.of_le hk_le)
      (hgW_cd.of_le hk_le) p (by exact_mod_cast le_rfl)
    calc ‖iteratedFDeriv ℝ k (fun q => Rcomp q * gW q) p‖
        ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j Rcomp p‖ *
            ‖iteratedFDeriv ℝ (k - j) gW p‖ := hmul_bd
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (C_comp * B) * max 1 C_W := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have h1 := hRcomp_bd j (hjk.trans hk)
          have h2 := hgW_bd (k - j) ((Nat.sub_le k j).trans hk) p
          gcongr
      _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (C_comp * B * max 1 C_W) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
      _ = (2 : ℝ) ^ k * (C_comp * B * max 1 C_W) := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ m * (C_comp * B * max 1 C_W) := by
          have h12 : (1 : ℝ) ≤ 2 := by norm_num
          have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ h12 hk
          gcongr
      _ = C_res * B := by dsimp only [C_res]; ring
  -- Instantiate both half-planes and apply `hhalf` depending on `p.2 ≥ 0` or `p.2 < 0`!
  rcases le_or_gt 0 p.2 with hp0 | hp0
  · obtain ⟨hZp_cd, hZp_bd⟩ := hExtZ_pos Z (hZ_cm.1.mono hsub_pos)
    obtain ⟨hrp_cd, hrp_bd⟩ := hExtr_pos r (hr_cm.1.mono hsub_pos)
    have hZp_le : ∀ j ≤ m', ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m' P.lo P.hi η Z) q‖ ≤ 1 / 4 := by
      intro j hj q
      have h1 := hZp_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_component_eq hP (Or.inl ⟨rfl, rfl⟩) Z s hy]
        exact hZ_cm.2 s hs (q.1, y) (hsub_pos ⟨mem_univ _, hy⟩)) j hj q.2
      have hle : KpZ * ε₀ ≤ 1 / 4 := calc
        KpZ * ε₀ ≤ KZ * (1 / (4 * KZ)) := mul_le_mul (le_max_left _ _) (min_le_right _ _) hε₀_pos.le (by positivity)
        _ = 1 / 4 := by field_simp [show KZ ≠ 0 by positivity]
      exact h1.trans hle
    have hrp_le : ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m P.lo P.hi η r) q‖ ≤ Kr * B := by
      intro j hj q
      have h1 := hrp_bd q.1 B hB_nn (fun s hs y hy => by
        rw [iteratedFDerivWithin_component_eq hP (Or.inl ⟨rfl, rfl⟩) r s hy]
        exact hr_cm.2 s hs (q.1, y) (hsub_pos ⟨mem_univ _, hy⟩)) j hj q.2
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn)
    refine hhalf (Or.inl ⟨rfl, rfl⟩) hP.lo_lt_hi hsub_pos hZp_cd hZp_le hrp_cd hrp_le ?_
      ⟨fun _ => by linarith [hP.lo_pos], fun h => by linarith [h.1, hP.lo_pos, hP.lo_lt_hi]⟩
    intro q hq g hg_eq
    have hq_pos : -P.lo / 2 < q.2 := hq.1 ⟨rfl, rfl⟩
    by_cases hmem : g q ∈ Icc P.lo P.hi
    · have hZeq : FinishAux.hestenesExt m' P.lo P.hi η Z (q.1, g q) = Z (q.1, g q) :=
        FinishAux.hestenesExt_eq_on hη_pos Z hmem
      have hreq : FinishAux.hestenesExt m P.lo P.hi η r (q.1, g q) = r (q.1, g q) :=
        FinishAux.hestenesExt_eq_on hη_pos r hmem
      have hYeq : g q + Z (q.1, g q) = q.2 := by rw [← hZeq]; exact hg_eq q
      have hinv : invLabel P Z q = g q := by
        have h1 := invLabel_on_graph hP hZ_ok q.1 (g q) (hsub_pos (a := (q.1, g q)) ⟨mem_univ _, hmem⟩).2
        rwa [hYeq] at h1
      rw [hinv, hreq]
    · -- `g q ∉ Icc P.lo P.hi` ⇒ `graphScalar P Z` is locally constant near `q`, so `gW q = 0`!
      have hgW0 : gW q = 0 := by
        have hZeq_on : ∀ y ∈ Icc P.lo P.hi, FinishAux.hestenesExt m' P.lo P.hi η Z (q.1, y) = Z (q.1, y) :=
          fun y hy => FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, y)) hy
        have hFy : ∀ x y, |fderiv ℝ (FinishAux.hestenesExt m' P.lo P.hi η Z) (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (FinishAux.hestenesExt m' P.lo P.hi η Z) (x, y) (0, 1)‖
              ≤ ‖fderiv ℝ (FinishAux.hestenesExt m' P.lo P.hi η Z) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 1 (FinishAux.hestenesExt m' P.lo P.hi η Z) (x, y)‖ := by
                rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
            _ ≤ 1 / 4 := hZp_le 1 hm' (x, y)
            _ ≤ 1 / 2 := by norm_num
        have h1m' : (1 : WithTop ℕ∞) ≤ m' := by exact_mod_cast hm'
        have hZdiff : Differentiable ℝ (FinishAux.hestenesExt m' P.lo P.hi η Z) :=
          hZp_cd.differentiable (by intro h; rw [h] at h1m'; simp at h1m')
        have hmono := mono_of_abs_fderiv_le_half_aux hZdiff hFy
        -- Since `g q ∉ Icc P.lo P.hi`, either `g q < P.lo` (so `q.2 < P.lo + Z(q.1, P.lo)`) or `P.hi < g q`!
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · -- `g q < P.lo` ⇒ on an open nhd of `q`, `w.2 < P.lo + Z(w.1, P.lo)` and `-P.lo/2 < w.2`, so `graphScalar = 1`!
          have hq_lt : q.2 < P.lo + Z (q.1, P.lo) := by
            have hm := hmono q.1 (g q) P.lo hlt.le
            rw [hg_eq q, hZeq_on P.lo (left_mem_Icc.2 hP.lo_lt_hi.le)] at hm
            linarith
          have hcont_Zlo : Continuous (fun w : ℝ × ℝ => P.lo + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.lo)) :=
            continuous_const.add (hZp_cd.continuous.comp (continuous_fst.prodMk continuous_const))
          have hopen : IsOpen {w : ℝ × ℝ | -P.lo / 2 < w.2 ∧ w.2 < P.lo + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.lo)} :=
            (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd hcont_Zlo)
          have hmem_q : q ∈ {w : ℝ × ℝ | -P.lo / 2 < w.2 ∧ w.2 < P.lo + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.lo)} := by
            refine ⟨hq_pos, ?_⟩
            rw [FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, P.lo)) (left_mem_Icc.2 hP.lo_lt_hi.le)]
            exact hq_lt
          have hev_const : graphScalar P Z =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
            filter_upwards [hopen.mem_nhds hmem_q] with w hw
            have hw2 : w.2 < P.lo + Z (w.1, P.lo) := by
              have h2 := hw.2
              rwa [FinishAux.hestenesExt_eq_on hη_pos Z (p := (w.1, P.lo)) (left_mem_Icc.2 hP.lo_lt_hi.le)] at h2
            -- Every `y ∈ P.E` with `y + Z(w.1, y) ≤ w.2` has `y ≤ -P.lo`, and `-P.lo` achieves the max!
            have hneglo_E : -P.lo ∈ P.E := by
              simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le]
            have hneglo_le : -P.lo + Z (w.1, -P.lo) ≤ w.2 := by
              have hsm := hZ_ok.small w.1 (-P.lo) hneglo_E
              linarith [(abs_le.1 hsm).2, hw.1]
            have hex : ∃ y ∈ P.E, y + Z (w.1, y) ≤ w.2 := ⟨-P.lo, hneglo_E, hneglo_le⟩
            have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (w.1, y) ≤ w.2} (-P.lo) := by
              refine ⟨⟨hneglo_E, hneglo_le⟩, fun y hy => ?_⟩
              by_contra hnot; push Not at hnot
              have hy_pos : P.lo ≤ y := by
                rcases le_or_gt 0 y with h0 | h0
                · simpa [Profile.E, abs_of_nonneg h0] using hy.1.1
                · exfalso; have h1 := hy.1.1; rw [abs_of_neg h0] at h1; linarith
              have hlip := hZ_ok.lip w.1 y hy.1 P.lo (by simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le])
                (mul_pos (lt_of_lt_of_le hP.lo_pos hy_pos) hP.lo_pos)
              rw [abs_of_nonneg (sub_nonneg.2 hy_pos)] at hlip
              linarith [(abs_le.1 hlip).1, hy.2, hw2]
            simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
            have hbeven : P.b (-P.lo) = 1 := by
              have hcont : Continuous (fun t => -P.p t) := (profile_p_contDiff hP).continuous.neg
              have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := P.b) (f' := fun t => -P.p t) (a := -P.lo) (b := 0)
                (fun t _ => by rw [← hP.b_deriv t]; exact (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
                (hcont.intervalIntegrable _ _)
              have hzero : ∫ t in (-P.lo)..(0 : ℝ), -P.p t = 0 := by
                rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                  intervalIntegral.integral_zero]
                rw [uIcc_of_le (by linarith [hP.lo_pos])] at ht
                have hnot : |t| ∉ Ioo P.lo P.hi := fun h => by
                  rw [abs_of_nonpos ht.2] at h; linarith [ht.1, h.1]
                have hφ0 : P.φ t = 0 := by
                  have h1 := hP.φ_zero |t| (abs_nonneg t) hnot
                  rwa [abs_of_nonpos ht.2, hP.φ_even] at h1
                simp [Profile.p, hφ0]
              rw [hzero, hP.b_zero] at hint; linarith
            exact hbeven
          have hfd0 : fderiv ℝ (graphScalar P Z) q = 0 := by
            rw [hev_const.fderiv_eq, fderiv_const_apply]
          simp [gW, hfd0]
        · -- `P.hi < g q` ⇒ on an open nhd of `q`, `P.hi + Z(w.1, P.hi) < w.2`, so `graphScalar = 0`!
          have hq_gt : P.hi + Z (q.1, P.hi) < q.2 := by
            have hm := hmono q.1 P.hi (g q) hgt.le
            rw [hg_eq q, hZeq_on P.hi (right_mem_Icc.2 hP.lo_lt_hi.le)] at hm
            linarith
          have hcont_Zhi : Continuous (fun w : ℝ × ℝ => P.hi + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.hi)) :=
            continuous_const.add (hZp_cd.continuous.comp (continuous_fst.prodMk continuous_const))
          have hopen : IsOpen {w : ℝ × ℝ | P.hi + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.hi) < w.2} :=
            isOpen_lt hcont_Zhi continuous_snd
          have hmem_q : q ∈ {w : ℝ × ℝ | P.hi + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.hi) < w.2} := by
            show P.hi + FinishAux.hestenesExt m' P.lo P.hi η Z (q.1, P.hi) < q.2
            rw [FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, P.hi)) (right_mem_Icc.2 hP.lo_lt_hi.le)]
            exact hq_gt
          have hev_const : graphScalar P Z =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hmem_q] with w hw
            have hw2 : P.hi + Z (w.1, P.hi) < w.2 := by
              change P.hi + FinishAux.hestenesExt m' P.lo P.hi η Z (w.1, P.hi) < w.2 at hw
              rwa [FinishAux.hestenesExt_eq_on hη_pos Z (p := (w.1, P.hi)) (right_mem_Icc.2 hP.lo_lt_hi.le)] at hw
            have hhi_E : P.hi ∈ P.E := by
              simp [Profile.E, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi), hP.lo_lt_hi.le]
            have hex : ∃ y ∈ P.E, y + Z (w.1, y) ≤ w.2 := ⟨P.hi, hhi_E, hw2.le⟩
            have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (w.1, y) ≤ w.2} P.hi :=
              ⟨⟨hhi_E, hw2.le⟩, fun y hy => (le_abs_self y).trans hy.1.2⟩
            simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq, hP.b_top P.hi le_rfl]
          have hfd0 : fderiv ℝ (graphScalar P Z) q = 0 := by
            rw [hev_const.fderiv_eq, fderiv_const_apply]
          simp [gW, hfd0]
      simp [hgW0]
  · -- Negative half-plane `p.2 < 0 < P.lo / 2`
    obtain ⟨hZn_cd, hZn_bd⟩ := hExtZ_neg Z (hZ_cm.1.mono hsub_neg)
    obtain ⟨hrn_cd, hrn_bd⟩ := hExtr_neg r (hr_cm.1.mono hsub_neg)
    have hZn_le : ∀ j ≤ m', ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) q‖ ≤ 1 / 4 := by
      intro j hj q
      have h1 := hZn_bd q.1 ε₀ hε₀_pos.le (fun s hs y hy => by
        rw [iteratedFDerivWithin_component_eq hP (Or.inr ⟨rfl, rfl⟩) Z s hy]
        exact hZ_cm.2 s hs (q.1, y) (hsub_neg ⟨mem_univ _, hy⟩)) j hj q.2
      have hle : KnZ * ε₀ ≤ 1 / 4 := calc
        KnZ * ε₀ ≤ KZ * (1 / (4 * KZ)) := mul_le_mul (le_max_right _ _) (min_le_right _ _) hε₀_pos.le (by positivity)
        _ = 1 / 4 := by field_simp [show KZ ≠ 0 by positivity]
      exact h1.trans hle
    have hrn_le : ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j (FinishAux.hestenesExt m (-P.hi) (-P.lo) η r) q‖ ≤ Kr * B := by
      intro j hj q
      have h1 := hrn_bd q.1 B hB_nn (fun s hs y hy => by
        rw [iteratedFDerivWithin_component_eq hP (Or.inr ⟨rfl, rfl⟩) r s hy]
        exact hr_cm.2 s hs (q.1, y) (hsub_neg ⟨mem_univ _, hy⟩)) j hj q.2
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB_nn)
    refine hhalf (Or.inr ⟨rfl, rfl⟩) (by linarith [hP.lo_lt_hi]) hsub_neg hZn_cd hZn_le hrn_cd hrn_le ?_
      ⟨fun h => by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], fun _ => by linarith [hP.lo_pos]⟩
    intro q hq g hg_eq
    have hq_neg : q.2 < P.lo / 2 := hq.2 ⟨rfl, rfl⟩
    have hneg_lt : -P.hi ≤ -P.lo := by linarith [hP.lo_lt_hi]
    by_cases hmem : g q ∈ Icc (-P.hi) (-P.lo)
    · have hZeq : FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (q.1, g q) = Z (q.1, g q) :=
        FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, g q)) hmem
      have hreq : FinishAux.hestenesExt m (-P.hi) (-P.lo) η r (q.1, g q) = r (q.1, g q) :=
        FinishAux.hestenesExt_eq_on hη_pos r (p := (q.1, g q)) hmem
      have hYeq : g q + Z (q.1, g q) = q.2 := by rw [← hZeq]; exact hg_eq q
      have hinv : invLabel P Z q = g q := by
        have h1 := invLabel_on_graph hP hZ_ok q.1 (g q) (hsub_neg (a := (q.1, g q)) ⟨mem_univ _, hmem⟩).2
        rwa [hYeq] at h1
      rw [hinv, hreq]
    · have hgW0 : gW q = 0 := by
        have hZeq_on : ∀ y ∈ Icc (-P.hi) (-P.lo), FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (q.1, y) = Z (q.1, y) :=
          fun y hy => FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, y)) hy
        have hFy : ∀ x y, |fderiv ℝ (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) (x, y) (0, 1)| ≤ 1 / 2 := fun x y => by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) (x, y) (0, 1)‖
              ≤ ‖fderiv ℝ (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) (x, y)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖iteratedFDeriv ℝ 1 (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) (x, y)‖ := by
                rw [norm_iteratedFDeriv_one]; simp [Prod.norm_def]
            _ ≤ 1 / 4 := hZn_le 1 hm' (x, y)
            _ ≤ 1 / 2 := by norm_num
        have h1m' : (1 : WithTop ℕ∞) ≤ m' := by exact_mod_cast hm'
        have hZdiff : Differentiable ℝ (FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z) :=
          hZn_cd.differentiable (by intro h; rw [h] at h1m'; simp at h1m')
        have hmono := mono_of_abs_fderiv_le_half_aux hZdiff hFy
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · -- `g q < -P.hi` ⇒ `q.2 < -P.hi + Z(q.1, -P.hi)` ⇒ `graphScalar = 0` on nhd!
          have hq_lt : q.2 < -P.hi + Z (q.1, -P.hi) := by
            have hm := hmono q.1 (g q) (-P.hi) hlt.le
            rw [hg_eq q, hZeq_on (-P.hi) (left_mem_Icc.2 hneg_lt)] at hm
            linarith
          have hcont_Z : Continuous (fun w : ℝ × ℝ => -P.hi + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.hi)) :=
            continuous_const.add (hZn_cd.continuous.comp (continuous_fst.prodMk continuous_const))
          have hopen : IsOpen {w : ℝ × ℝ | w.2 < -P.hi + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.hi)} :=
            isOpen_lt continuous_snd hcont_Z
          have hmem_q : q ∈ {w : ℝ × ℝ | w.2 < -P.hi + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.hi)} := by
            show q.2 < -P.hi + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (q.1, -P.hi)
            rw [FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, -P.hi)) (left_mem_Icc.2 hneg_lt)]
            exact hq_lt
          have hev_const : graphScalar P Z =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hmem_q] with w hw
            have hw2 : w.2 < -P.hi + Z (w.1, -P.hi) := by
              change w.2 < -P.hi + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.hi) at hw
              rwa [FinishAux.hestenesExt_eq_on hη_pos Z (p := (w.1, -P.hi)) (left_mem_Icc.2 hneg_lt)] at hw
            have hneghi_E : -P.hi ∈ P.E := (hsub_neg (a := (w.1, -P.hi)) ⟨mem_univ _, left_mem_Icc.2 hneg_lt⟩).2
            have hno : ¬ ∃ y ∈ P.E, y + Z (w.1, y) ≤ w.2 := by
              rintro ⟨y, hyE, hyw⟩
              rcases le_or_gt 0 y with h0 | h0
              · have hsm1 := hZ_ok.small w.1 y hyE
                have hsm2 := hZ_ok.small w.1 (-P.hi) hneghi_E
                have hy_lo : P.lo ≤ y := by simpa [Profile.E, abs_of_nonneg h0] using hyE.1
                linarith [(abs_le.1 hsm1).1, (abs_le.1 hsm2).2, hP.lo_pos, hP.lo_lt_hi]
              · have hy_ge : -P.hi ≤ y := by
                  have h2 := hyE.2; rw [abs_of_neg h0] at h2; linarith
                have hlip := hZ_ok.lip w.1 y hyE (-P.hi) hneghi_E
                  (mul_pos_of_neg_of_neg h0 (by linarith [hP.lo_pos, hP.lo_lt_hi]))
                rw [abs_of_nonneg (sub_nonneg.2 hy_ge)] at hlip
                linarith [(abs_le.1 hlip).1]
            simp only [graphScalar, hno, ↓reduceIte, hP.b_top P.hi le_rfl]
          have hfd0 : fderiv ℝ (graphScalar P Z) q = 0 := by
            rw [hev_const.fderiv_eq, fderiv_const_apply]
          simp [gW, hfd0]
        · -- `-P.lo < g q` ⇒ `-P.lo + Z(q.1, -P.lo) < q.2 < P.lo / 2` ⇒ `graphScalar = 1` on nhd!
          have hq_gt : -P.lo + Z (q.1, -P.lo) < q.2 := by
            have hm := hmono q.1 (-P.lo) (g q) hgt.le
            rw [hg_eq q, hZeq_on (-P.lo) (right_mem_Icc.2 hneg_lt)] at hm
            linarith
          have hcont_Z : Continuous (fun w : ℝ × ℝ => -P.lo + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.lo)) :=
            continuous_const.add (hZn_cd.continuous.comp (continuous_fst.prodMk continuous_const))
          have hopen : IsOpen {w : ℝ × ℝ | -P.lo + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.lo) < w.2 ∧ w.2 < P.lo / 2} :=
            (isOpen_lt hcont_Z continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
          have hmem_q : q ∈ {w : ℝ × ℝ | -P.lo + FinishAux.hestenesExt m' (-P.hi) (-P.lo) η Z (w.1, -P.lo) < w.2 ∧ w.2 < P.lo / 2} := by
            refine ⟨?_, hq_neg⟩
            rw [FinishAux.hestenesExt_eq_on hη_pos Z (p := (q.1, -P.lo)) (right_mem_Icc.2 hneg_lt)]
            exact hq_gt
          have hev_const : graphScalar P Z =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
            filter_upwards [hopen.mem_nhds hmem_q] with w hw
            have hw1 : -P.lo + Z (w.1, -P.lo) < w.2 := by
              have h1 := hw.1
              rwa [FinishAux.hestenesExt_eq_on hη_pos Z (p := (w.1, -P.lo)) (right_mem_Icc.2 hneg_lt)] at h1
            have hneglo_E : -P.lo ∈ P.E := by
              simp [Profile.E, abs_of_pos hP.lo_pos, hP.lo_lt_hi.le]
            have hex : ∃ y ∈ P.E, y + Z (w.1, y) ≤ w.2 := ⟨-P.lo, hneglo_E, hw1.le⟩
            have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (w.1, y) ≤ w.2} (-P.lo) := by
              refine ⟨⟨hneglo_E, hw1.le⟩, fun y hy => ?_⟩
              rcases le_or_gt 0 y with h0 | h0
              · exfalso
                have hy_lo : P.lo ≤ y := by simpa [Profile.E, abs_of_nonneg h0] using hy.1.1
                have hsm := hZ_ok.small w.1 y hy.1
                linarith [(abs_le.1 hsm).1, hy.2, hw.2]
              · have h1 := hy.1.1; rw [abs_of_neg h0] at h1; linarith
            simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
            have hcont : Continuous (fun t => -P.p t) := (profile_p_contDiff hP).continuous.neg
            have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := P.b) (f' := fun t => -P.p t) (a := -P.lo) (b := 0)
              (fun t _ => by rw [← hP.b_deriv t]; exact (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
              (hcont.intervalIntegrable _ _)
            have hzero : ∫ t in (-P.lo)..(0 : ℝ), -P.p t = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
                intervalIntegral.integral_zero]
              rw [uIcc_of_le (by linarith [hP.lo_pos])] at ht
              have hnot : |t| ∉ Ioo P.lo P.hi := fun h => by
                rw [abs_of_nonpos ht.2] at h; linarith [ht.1, h.1]
              have hφ0 : P.φ t = 0 := by
                have h1 := hP.φ_zero |t| (abs_nonneg t) hnot
                rwa [abs_of_nonpos ht.2, hP.φ_even] at h1
              simp [Profile.p, hφ0]
            rw [hzero, hP.b_zero] at hint; linarith
          have hfd0 : fderiv ℝ (graphScalar P Z) q = 0 := by
            rw [hev_const.fderiv_eq, fderiv_const_apply]
          simp [gW, hfd0]
      simp [hgW0]

/-! ### Section 4: Cut-off SQG velocity `Kd ϱ d` → `potOpLine` / `potOpPer` exact bridge -/

/-- On `y ∈ P.E`, `graphScalar P Z (x, y + Z (x, y)) = P.b y`. -/
private lemma graphScalar_on_graph_eq {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ}
    (hok : GraphOK P Z) (x y : ℝ) (hy : y ∈ P.E) :
    graphScalar P Z (x, y + Z (x, y)) = P.b y := by
  have hex : ∃ y' ∈ P.E, y' + Z (x, y') ≤ y + Z (x, y) := ⟨y, hy, le_rfl⟩
  have hgr : IsGreatest {y' | y' ∈ P.E ∧ y' + Z (x, y') ≤ y + Z (x, y)} y := by
    refine ⟨⟨hy, le_rfl⟩, fun y' hy' => ?_⟩
    by_contra hlt; push Not at hlt
    rcases le_or_gt 0 y with hy0 | hy0
    · have hy_pos : 0 < y := lt_of_lt_of_le hP.lo_pos (by simpa [Profile.E, abs_of_nonneg hy0] using hy.1)
      have hy'_pos : 0 < y' := hy_pos.trans hlt
      have hlip := hok.lip x y' hy'.1 y hy (mul_pos hy'_pos hy_pos)
      rw [abs_of_pos (sub_pos.2 hlt)] at hlip
      linarith [(abs_le.1 hlip).1, hy'.2]
    · rcases le_or_gt 0 y' with hy'0 | hy'0
      · have hy_le : y ≤ -P.lo := by have := hy.1; rw [abs_of_neg hy0] at this; linarith
        have hy'_ge : P.lo ≤ y' := by simpa [Profile.E, abs_of_nonneg hy'0] using hy'.1.1
        have hsm1 := hok.small x y hy
        have hsm2 := hok.small x y' hy'.1
        linarith [(abs_le.1 hsm1).2, (abs_le.1 hsm2).1, hy'.2, hP.lo_pos]
      · have hlip := hok.lip x y' hy'.1 y hy (mul_pos_of_neg_of_neg hy'0 hy0)
        rw [abs_of_pos (sub_pos.2 hlt)] at hlip
        linarith [(abs_le.1 hlip).1, hy'.2]
  simp only [graphScalar, hex, ↓reduceIte, hgr.csSup_eq]

/-- Helper: `volume.restrict P.E` equals `volume.restrict (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)`. -/
private lemma restrict_E_eq_Ioo_union {P : Profile} (hP : P.IsStrip) :
    volume.restrict P.E = volume.restrict (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) := by
  have h1 : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := Eset_eq_union hP.lo_pos
  rw [h1, Measure.restrict_union (disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hP.lo_pos]) measurableSet_Icc,
      Measure.restrict_union (disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1, hP.lo_pos]) measurableSet_Ioo,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

/-- Exact `Kd ϱ d` graph velocity combination formula for any `C¹` admissible graph `Z`:
when `CmLe P 1 Z ε₁` (`ε₁` from `graphScalar_contDiff_and_bounds hP 1`), `GraphOK P Z`,
`0 < lam`, `4 * (2 * P.hi + P.lo) ≤ d`, and `q.2 ∈ P.E`:
`(Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)).2 - lam * (Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)).1 * Z_x q`
equals `lam * ∫ r in Icc (-d) d, ∫ y' in P.E, (ϱ(r/d) / (2π √(r² + ΔY²))) * P.p y' * (Z_x (q.1 - lam * r, y') - Z_x q)`. -/
theorem Kd_graphVel_combo_eq_integral (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε₁ > (0 : ℝ), ∀ (d lam : ℝ) (Z : ℝ × ℝ → ℝ),
      4 * (2 * P.hi + P.lo) ≤ d → 0 < lam →
      GraphOK P Z → CmLe P 1 Z ε₁ →
      ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        let u := Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)
        let Zx := fun p : ℝ × ℝ => deriv (fun x => Z (x, p.2)) p.1
        u.2 - lam * u.1 * Zx q =
          lam * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
            (ϱ.toFun (r / d) / (2 * π *
              √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) *
              P.p y' * (Zx (q.1 - lam * r, y') - Zx q) := by
  obtain ⟨ε₁, hε₁_pos, C_W, hCW_nn, hGS⟩ := FinishAux.graphScalar_contDiff_and_bounds hP 1 le_rfl
  refine ⟨ε₁, hε₁_pos, fun d lam Z hd hlam hok hZ_cm q hq => ?_⟩
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d := by linarith [hP.lo_pos, hhi_pos]
  obtain ⟨hW_cd, hW_bd⟩ := hGS Z hok hZ_cm
  let θ : ℝ × ℝ → ℝ := physScalar P lam Z
  let L_lam : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hθ_eq : θ = (graphScalar P Z) ∘ L_lam := rfl
  have hθ_cd : ContDiff ℝ 1 θ := hW_cd.comp L_lam.contDiff
  have hL_norm : ‖L_lam‖ ≤ max 1 lam := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    change max ‖lam * v.1‖ ‖v.2‖ ≤ max 1 lam * max ‖v.1‖ ‖v.2‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hlam, max_le_iff]
    constructor
    · exact mul_le_mul (le_max_right 1 lam) (le_max_left _ _) (norm_nonneg _) (by positivity)
    · calc ‖v.2‖ = 1 * ‖v.2‖ := (one_mul _).symm
        _ ≤ max 1 lam * max ‖v.1‖ ‖v.2‖ :=
            mul_le_mul (le_max_left 1 lam) (le_max_right _ _) (norm_nonneg _) (by positivity)
  let M_θ : ℝ := max 1 (max 1 lam * C_W)
  have hM_nn : 0 ≤ M_θ := by positivity
  have hθ_bdd : ∀ z, |θ z| ≤ M_θ := fun z => by
    dsimp only [θ, physScalar]
    have hr := (graphScalar_range P hP Z hok (lam * z.1, z.2)).1
    rw [abs_of_nonneg hr.1]; exact hr.2.trans (le_max_left _ _)
  have hθ'_bdd : ∀ z, ‖fderiv ℝ θ z‖ ≤ M_θ := fun z => by
    have h1 : fderiv ℝ θ z = (fderiv ℝ (graphScalar P Z) (L_lam z)).comp L_lam := by
      have hfd := ((hW_cd.differentiable (by simp) (L_lam z)).hasFDerivAt.comp z L_lam.hasFDerivAt).fderiv
      exact hfd
    rw [h1]
    calc ‖(fderiv ℝ (graphScalar P Z) (L_lam z)).comp L_lam‖
        ≤ ‖fderiv ℝ (graphScalar P Z) (L_lam z)‖ * ‖L_lam‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_W * max 1 lam := by
          have hb := hW_bd 1 le_rfl (L_lam z)
          rw [norm_iteratedFDeriv_one] at hb
          exact mul_le_mul hb hL_norm (norm_nonneg _) hCW_nn
      _ = max 1 lam * C_W := mul_comm _ _
      _ ≤ M_θ := le_max_right _ _
  have hθ_diff : ∀ z, HasFDerivAt θ (fderiv ℝ θ z) z := fun z =>
    (hθ_cd.differentiable (by simp) z).hasFDerivAt
  have hθ'_cont : Continuous (fderiv ℝ θ) := hθ_cd.continuous_fderiv (by simp)
  -- Express `Kd ϱ d θ z` via `NearPot.Kd_eq_integral_fderiv`
  set z : ℝ × ℝ := (q.1 / lam, q.2 + Z q)
  have hKd := NearPot.Kd_eq_integral_fderiv ϱ hd_pos M_θ hθ_cd.continuous hθ'_cont hθ_bdd hθ'_bdd hθ_diff z
  -- Helper: compute 1D vertical integral `∫ Y', Gcut(r, z.2 - Y') * g(X', Y')` by change of variables `Y' = y' + Z(lam X', y')`!
  have hF_int : ∀ (v : ℝ × ℝ), ‖v‖ = 1 →
      Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ θ z' v) volume := fun v hv => by
    have hG_sub : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z')) volume :=
      (NearPot.Gcut_integrable ϱ hd_pos).comp_sub_left z
    refine (hG_sub.mul_const M_θ).mono' ?_ (ae_of_all _ fun z' => ?_)
    · exact ((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hθ'_cont).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      have hle : |fderiv ℝ θ z' v| ≤ M_θ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ θ z' v‖ ≤ ‖fderiv ℝ θ z'‖ * ‖v‖ := (fderiv ℝ θ z').le_opNorm v
          _ = ‖fderiv ℝ θ z'‖ := by rw [hv, mul_one]
          _ ≤ M_θ := hθ'_bdd z'
      exact mul_le_mul_of_nonneg_left hle (NearPot.Gcut_nonneg ϱ d _)
  -- Step 1: For every `X'`, compute `∫ Y', Gcut(z.1 - X', z.2 - Y') * (-(∂_Y θ)(X', Y'))` and
  -- `∫ Y', Gcut(z.1 - X', z.2 - Y') * (∂_X θ)(X', Y')` via 1D change of variables on `Ioo (-P.hi) (-P.lo)` and `Ioo P.lo P.hi`!
  have h1d_subst : ∀ (X' : ℝ),
      (∀ (g : ℝ × ℝ → ℝ) (q_g : ℝ → ℝ),
        (∀ y' ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi,
          g (X', y' + Z (lam * X', y')) * (1 + deriv (fun y => Z (lam * X', y)) y') = q_g y') →
        (∀ Y' : ℝ, Y' ∉ (fun y' => y' + Z (lam * X', y')) '' (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) →
          Y' ≠ -P.hi + Z (lam * X', -P.hi) → Y' ≠ -P.lo + Z (lam * X', -P.lo) →
          Y' ≠ P.lo + Z (lam * X', P.lo) → Y' ≠ P.hi + Z (lam * X', P.hi) → g (X', Y') = 0) →
        (∫ Y' : ℝ, Gcut ϱ d (z.1 - X', z.2 - Y') * g (X', Y')) =
          ∫ y' in P.E, Gcut ϱ d (z.1 - X', z.2 - (y' + Z (lam * X', y'))) * q_g y') := by
    intro X' g q_g hval hzero
    let ψ : ℝ → ℝ := fun y' => y' + Z (lam * X', y')
    let Sneg : Set ℝ := Ioo (-P.hi) (-P.lo)
    let Spos : Set ℝ := Ioo P.lo P.hi
    let S : Set ℝ := Sneg ∪ Spos
    have hψ_deriv : ∀ y' ∈ S, HasDerivAt ψ (1 + deriv (fun y => Z (lam * X', y)) y') y' ∧
        1 / 2 ≤ 1 + deriv (fun y => Z (lam * X', y)) y' := by
      intro y' hy'
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ S) := isOpen_univ.prod (isOpen_Ioo.union isOpen_Ioo)
      have hS_sub : S ⊆ P.E := by
        intro y hy
        rcases hy with hn | hp
        · exact Icc_neg_subset_Eset hP.lo_pos ⟨hn.1.le, hn.2.le⟩
        · exact Icc_pos_subset_Eset hP.lo_pos ⟨hp.1.le, hp.2.le⟩
      have hmem_nhds : (univ : Set ℝ) ×ˢ P.E ∈ 𝓝 (lam * X', y') :=
        Filter.mem_of_superset (hopen.mem_nhds ⟨trivial, hy'⟩) (fun p hp => ⟨trivial, hS_sub hp.2⟩)
      have hZ_diff_at : DifferentiableAt ℝ Z (lam * X', y') :=
        (hZ_cm.1.differentiableOn (by simp) (lam * X', y') ⟨trivial, hS_sub hy'⟩).differentiableAt hmem_nhds
      have hy_diff : DifferentiableAt ℝ (fun y => Z (lam * X', y)) y' :=
        hZ_diff_at.comp y' ((differentiableAt_const _).prodMk differentiableAt_id)
      have hψ_d : HasDerivAt ψ (1 + deriv (fun y => Z (lam * X', y)) y') y' :=
        (hasDerivAt_id y').add hy_diff.hasDerivAt
      refine ⟨hψ_d, ?_⟩
      -- Show `|deriv (fun y => Z (lam * X', y)) y'| ≤ 1 / 2` from `GraphOK.lip`!
      have hlip_nhds : ∀ᶠ y in 𝓝 y', |Z (lam * X', y) - Z (lam * X', y')| ≤ |y - y'| / 2 := by
        rcases hy' with hn | hp
        · filter_upwards [isOpen_Ioo.mem_nhds hn] with y hy
          exact hok.lip (lam * X') y (hS_sub (Or.inl hy)) y' (hS_sub (Or.inl hn))
            (mul_pos_of_neg_of_neg (lt_of_lt_of_le hy.2 (by linarith [hP.lo_pos]))
              (lt_of_lt_of_le hn.2 (by linarith [hP.lo_pos])))
        · filter_upwards [isOpen_Ioo.mem_nhds hp] with y hy
          exact hok.lip (lam * X') y (hS_sub (Or.inr hy)) y' (hS_sub (Or.inr hp))
            (mul_pos (lt_of_lt_of_le hP.lo_pos hy.1.le) (lt_of_lt_of_le hP.lo_pos hp.1.le))
      have hslope_le : |deriv (fun y => Z (lam * X', y)) y'| ≤ 1 / 2 := by
        have hlim : Tendsto (fun y => |Z (lam * X', y) - Z (lam * X', y')| / |y - y'|)
            (𝓝[≠] y') (𝓝 |deriv (fun y => Z (lam * X', y)) y'|) := by
          have h1 := (hasDerivAt_iff_tendsto_slope.1 hy_diff.hasDerivAt).norm
          refine h1.congr' (eventually_nhdsWithin_of_forall fun y hy => ?_)
          simp only [slope_def_field, Real.norm_eq_abs, abs_div]
        refine le_of_tendsto hlim ?_
        filter_upwards [nhdsWithin_le_nhds hlip_nhds, self_mem_nhdsWithin] with y hy hne
        have hpos : 0 < |y - y'| := abs_pos.2 (sub_ne_zero.2 hne)
        rw [div_le_iff₀ hpos]; linarith
      linarith [(abs_le.1 hslope_le).1]
    have hψ_inj : InjOn ψ S := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hmono_lt : ∀ a b, a ∈ S → b ∈ S → a < b → ψ a < ψ b := fun a b ha hb hlt => by
        have hS_sub : S ⊆ P.E := fun y hy => by
          rcases hy with hn | hp
          · exact Icc_neg_subset_Eset hP.lo_pos ⟨hn.1.le, hn.2.le⟩
          · exact Icc_pos_subset_Eset hP.lo_pos ⟨hp.1.le, hp.2.le⟩
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · have hlip := hok.lip (lam * X') b (hS_sub (Or.inl hb)) a (hS_sub (Or.inl ha))
            (mul_pos_of_neg_of_neg (by linarith [hb.2, hP.lo_pos]) (by linarith [ha.2, hP.lo_pos]))
          rw [abs_of_pos (sub_pos.2 hlt)] at hlip
          dsimp only [ψ]; linarith [(abs_le.1 hlip).1]
        · have hsm1 := hok.small (lam * X') a (hS_sub (Or.inl ha))
          have hsm2 := hok.small (lam * X') b (hS_sub (Or.inr hb))
          dsimp only [ψ]; linarith [(abs_le.1 hsm1).2, (abs_le.1 hsm2).1, ha.2, hb.1, hP.lo_pos]
        · exfalso; linarith [ha.1, hb.2, hP.lo_pos]
        · have hlip := hok.lip (lam * X') b (hS_sub (Or.inr hb)) a (hS_sub (Or.inr ha))
            (mul_pos (by linarith [hb.1, hP.lo_pos]) (by linarith [ha.1, hP.lo_pos]))
          rw [abs_of_pos (sub_pos.2 hlt)] at hlip
          dsimp only [ψ]; linarith [(abs_le.1 hlip).1]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hmono_lt y₁ y₂ hy₁ hy₂ hlt).ne heq
      · exact (hmono_lt y₂ y₁ hy₂ hy₁ hgt).ne heq.symm
    have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul hS_meas
      (fun y' hy' => (hψ_deriv y' hy').1.hasDerivWithinAt) hψ_inj
      (fun Y' => Gcut ϱ d (z.1 - X', z.2 - Y') * g (X', Y'))
    -- Integral over `ℝ` equals integral over `ψ '' S` because integrand vanishes a.e. outside `ψ '' S`!
    have hcompl : ∀ᵐ Y' ∂volume, Y' ∉ ψ '' S → Gcut ϱ d (z.1 - X', z.2 - Y') * g (X', Y') = 0 := by
      have hne4 : ∀ᵐ Y' ∂volume, Y' ≠ ψ (-P.hi) ∧ Y' ≠ ψ (-P.lo) ∧ Y' ≠ ψ P.lo ∧ Y' ≠ ψ P.hi := by
        refine (ae_iff.2 (by simp)).and ((ae_iff.2 (by simp)).and ((ae_iff.2 (by simp)).and (ae_iff.2 (by simp))))
      filter_upwards [hne4] with Y' ⟨h1, h2, h3, h4⟩ hnot
      rw [hzero Y' hnot h1 h2 h3 h4, mul_zero]
    have hψ_im_meas : MeasurableSet (ψ '' S) := by
      have him_open : ∀ a b : ℝ, a < b → Icc a b ⊆ P.E →
          (∀ y₁ ∈ Icc a b, ∀ y₂ ∈ Icc a b, y₁ < y₂ → ψ y₁ < ψ y₂) →
          ψ '' Ioo a b = Ioo (ψ a) (ψ b) := by
        intro a b hab hsub hsm
        have hcont : ContinuousOn ψ (Icc a b) :=
          continuous_id.continuousOn.add (hZ_cm.1.continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨trivial, hsub hy⟩))
        ext Y; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hsm a (left_mem_Icc.2 hab.le) y ⟨hy.1.le, hy.2.le⟩ hy.1,
                 hsm y ⟨hy.1.le, hy.2.le⟩ b (right_mem_Icc.2 hab.le) hy.2⟩
        · intro hY
          exact intermediate_value_Ioo hab.le hcont hY
      have hsm_neg : ∀ y₁ ∈ Icc (-P.hi) (-P.lo), ∀ y₂ ∈ Icc (-P.hi) (-P.lo), y₁ < y₂ → ψ y₁ < ψ y₂ := by
        intro y₁ hy₁ y₂ hy₂ hlt
        have hlip := hok.lip (lam * X') y₂ (Icc_neg_subset_Eset hP.lo_pos hy₂) y₁ (Icc_neg_subset_Eset hP.lo_pos hy₁)
          (mul_pos_of_neg_of_neg (by linarith [hy₂.2, hP.lo_pos]) (by linarith [hy₁.2, hP.lo_pos]))
        rw [abs_of_pos (sub_pos.2 hlt)] at hlip
        dsimp only [ψ]; linarith [(abs_le.1 hlip).1]
      have hsm_pos : ∀ y₁ ∈ Icc P.lo P.hi, ∀ y₂ ∈ Icc P.lo P.hi, y₁ < y₂ → ψ y₁ < ψ y₂ := by
        intro y₁ hy₁ y₂ hy₂ hlt
        have hlip := hok.lip (lam * X') y₂ (Icc_pos_subset_Eset hP.lo_pos hy₂) y₁ (Icc_pos_subset_Eset hP.lo_pos hy₁)
          (mul_pos (by linarith [hy₂.1, hP.lo_pos]) (by linarith [hy₁.1, hP.lo_pos]))
        rw [abs_of_pos (sub_pos.2 hlt)] at hlip
        dsimp only [ψ]; linarith [(abs_le.1 hlip).1]
      have h1 := him_open (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (Icc_neg_subset_Eset hP.lo_pos) hsm_neg
      have h2 := him_open P.lo P.hi hP.lo_lt_hi (Icc_pos_subset_Eset hP.lo_pos) hsm_pos
      dsimp only [S, Sneg, Spos]
      rw [Set.image_union, h1, h2]
      exact measurableSet_Ioo.union measurableSet_Ioo
    have hfull_eq : (∫ Y' : ℝ, Gcut ϱ d (z.1 - X', z.2 - Y') * g (X', Y')) =
        ∫ Y' in ψ '' S, Gcut ϱ d (z.1 - X', z.2 - Y') * g (X', Y') := by
      symm
      rw [← integral_indicator hψ_im_meas]
      refine integral_congr_ae ?_
      filter_upwards [hcompl] with Y' hY'
      by_cases hm : Y' ∈ ψ '' S
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, hY' hm]
    rw [hfull_eq, hcov, restrict_E_eq_Ioo_union hP]
    refine setIntegral_congr_fun hS_meas fun y' hy' => ?_
    have hpos_d : 0 ≤ 1 + deriv (fun y => Z (lam * X', y)) y' := by linarith [(hψ_deriv y' hy').2]
    rw [smul_eq_mul, abs_of_nonneg hpos_d, ← hval y' hy']
    dsimp only [ψ]; ring
  -- Step 2: Verify `hval` and `hzero` for BOTH `g₁ = -∂_Y θ` and `g₂ = ∂_X θ`!
  have hθ_zero_out : ∀ (X' Y' : ℝ),
      Y' ∉ (fun y' => y' + Z (lam * X', y')) '' (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi) →
      Y' ≠ -P.hi + Z (lam * X', -P.hi) → Y' ≠ -P.lo + Z (lam * X', -P.lo) →
      Y' ≠ P.lo + Z (lam * X', P.lo) → Y' ≠ P.hi + Z (lam * X', P.hi) →
      fderiv ℝ θ (X', Y') = 0 := by
    intro X' Y' hnot h1 h2 h3 h4
    -- `θ` is locally constant near `(X', Y')` because `(X', Y')` lies strictly in one of the 3 gap regions!
    have hZ_cont_pt : ∀ c ∈ P.E, Continuous (fun X : ℝ => c + Z (lam * X, c)) := fun c hc =>
      continuous_const.add (hZ_cm.1.continuousOn.comp_continuous
        ((continuous_const.mul continuous_id).prodMk continuous_const) (fun X => ⟨trivial, hc⟩))
    have hc_E : ∀ c : ℝ, c = -P.hi ∨ c = -P.lo ∨ c = P.lo ∨ c = P.hi → c ∈ P.E := by
      intro c hc; rcases hc with rfl | rfl | rfl | rfl <;>
        simp [Profile.E, abs_of_pos hP.lo_pos, abs_of_pos hhi_pos, hP.lo_lt_hi.le]
    let ψ : ℝ → ℝ := fun y' => y' + Z (lam * X', y')
    have hψ_cont_neg : ContinuousOn ψ (Icc (-P.hi) (-P.lo)) :=
      continuous_id.continuousOn.add (hZ_cm.1.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨trivial, Icc_neg_subset_Eset hP.lo_pos hy⟩))
    have hψ_cont_pos : ContinuousOn ψ (Icc P.lo P.hi) :=
      continuous_id.continuousOn.add (hZ_cm.1.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun y hy => ⟨trivial, Icc_pos_subset_Eset hP.lo_pos hy⟩))
    -- By IVT, since `Y' ∉ ψ '' (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)` and `Y' ≠ ψ(±lo), ψ(±hi)`:
    -- either `Y' < ψ(-hi)`, or `ψ(-lo) < Y' < ψ(lo)`, or `ψ(hi) < Y'`!
    have hgap : Y' < ψ (-P.hi) ∨ (ψ (-P.lo) < Y' ∧ Y' < ψ P.lo) ∨ ψ P.hi < Y' := by
      by_contra hno
      push Not at hno
      rcases hno with ⟨hge1, hmid, hle4⟩
      have hgt1 : ψ (-P.hi) < Y' := lt_of_le_of_ne hge1 h1.symm
      have hlt4 : Y' < ψ P.hi := lt_of_le_of_ne hle4 h4
      rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
      · -- `ψ(-hi) < Y' < ψ(-lo)` ⇒ by IVT `∃ y' ∈ Ioo (-hi) (-lo), ψ y' = Y'`!
        have hivt := intermediate_value_Ioo (by linarith [hP.lo_lt_hi] : -P.hi ≤ -P.lo) hψ_cont_neg ⟨hgt1, hlt2⟩
        obtain ⟨y', hy', heq⟩ := hivt
        exact hnot ⟨y', Or.inl hy', heq⟩
      · have hge3 : ψ P.lo ≤ Y' := hmid hgt2
        have hgt3 : ψ P.lo < Y' := lt_of_le_of_ne hge3 h3.symm
        have hivt := intermediate_value_Ioo hP.lo_lt_hi.le hψ_cont_pos ⟨hgt3, hlt4⟩
        obtain ⟨y', hy', heq⟩ := hivt
        exact hnot ⟨y', Or.inr hy', heq⟩
    have hev_const : ∃ c : ℝ, θ =ᶠ[𝓝 (X', Y')] fun _ => c := by
      rcases hgap with hlt | ⟨hgt, hlt⟩ | hgt
      · refine ⟨0, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | w.2 < -P.hi + Z (lam * w.1, -P.hi)} :=
          isOpen_lt continuous_snd (hZ_cont_pt (-P.hi) (hc_E _ (Or.inl rfl)) |>.comp continuous_fst)
        filter_upwards [hopen.mem_nhds hlt] with w hw
        have hno : ¬ ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2 := by
          rintro ⟨y, hyE, hyw⟩
          rcases le_or_gt 0 y with h0 | h0
          · have hsm1 := hok.small (lam * w.1) y hyE
            have hsm2 := hok.small (lam * w.1) (-P.hi) (hc_E _ (Or.inl rfl))
            have hylo : P.lo ≤ y := by simpa [Profile.E, abs_of_nonneg h0] using hyE.1
            linarith [(abs_le.1 hsm1).1, (abs_le.1 hsm2).2, hP.lo_pos, hP.lo_lt_hi, show w.2 < -P.hi + Z (lam * w.1, -P.hi) from hw]
          · have hyge : -P.hi ≤ y := by have := hyE.2; rw [abs_of_neg h0] at this; linarith
            have hlip := hok.lip (lam * w.1) y hyE (-P.hi) (hc_E _ (Or.inl rfl))
              (mul_pos_of_neg_of_neg h0 (by linarith [hhi_pos]))
            rw [abs_of_nonneg (sub_nonneg.2 hyge)] at hlip
            linarith [(abs_le.1 hlip).1, show w.2 < -P.hi + Z (lam * w.1, -P.hi) from hw]
        simp only [θ, physScalar, graphScalar, hno, ↓reduceIte, hP.b_top P.hi le_rfl]
      · refine ⟨1, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | -P.lo + Z (lam * w.1, -P.lo) < w.2 ∧ w.2 < P.lo + Z (lam * w.1, P.lo)} :=
          (isOpen_lt ((hZ_cont_pt (-P.lo) (hc_E _ (Or.inr (Or.inl rfl)))).comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd ((hZ_cont_pt P.lo (hc_E _ (Or.inr (Or.inr (Or.inl rfl))))).comp continuous_fst))
        filter_upwards [hopen.mem_nhds ⟨hgt, hlt⟩] with w hw
        have hlo_E := hc_E (-P.lo) (Or.inr (Or.inl rfl))
        have hex : ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2 := ⟨-P.lo, hlo_E, hw.1.le⟩
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} (-P.lo) := by
          refine ⟨⟨hlo_E, hw.1.le⟩, fun y hy => ?_⟩
          by_contra hnot'; push Not at hnot'
          have hy_pos : P.lo ≤ y := by
            rcases le_or_gt 0 y with h0 | h0
            · simpa [Profile.E, abs_of_nonneg h0] using hy.1.1
            · exfalso; have := hy.1.1; rw [abs_of_neg h0] at this; linarith
          have hlip := hok.lip (lam * w.1) y hy.1 P.lo (hc_E P.lo (Or.inr (Or.inr (Or.inl rfl))))
            (mul_pos (lt_of_lt_of_le hP.lo_pos hy_pos) hP.lo_pos)
          rw [abs_of_nonneg (sub_nonneg.2 hy_pos)] at hlip
          linarith [(abs_le.1 hlip).1, hy.2, hw.2]
        simp only [θ, physScalar, graphScalar, hex, ↓reduceIte, hgr.csSup_eq]
        have hcont : Continuous (fun t => -P.p t) := (profile_p_contDiff hP).continuous.neg
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := P.b) (f' := fun t => -P.p t) (a := -P.lo) (b := 0)
          (fun t _ => by rw [← hP.b_deriv t]; exact (hP.b_smooth.differentiable (by simp) t).hasDerivAt)
          (hcont.intervalIntegrable _ _)
        have hzero : ∫ t in (-P.lo)..(0 : ℝ), -P.p t = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
          rw [uIcc_of_le (by linarith [hP.lo_pos])] at ht
          have hnotI : |t| ∉ Ioo P.lo P.hi := fun h => by rw [abs_of_nonpos ht.2] at h; linarith [ht.1, h.1]
          have hφ0 : P.φ t = 0 := by
            have h1' := hP.φ_zero |t| (abs_nonneg t) hnotI
            rwa [abs_of_nonpos ht.2, hP.φ_even] at h1'
          simp [Profile.p, hφ0]
        rw [hzero, hP.b_zero] at hint; linarith
      · refine ⟨0, ?_⟩
        have hopen : IsOpen {w : ℝ × ℝ | P.hi + Z (lam * w.1, P.hi) < w.2} :=
          isOpen_lt ((hZ_cont_pt P.hi (hc_E _ (Or.inr (Or.inr (Or.inr rfl))))).comp continuous_fst) continuous_snd
        filter_upwards [hopen.mem_nhds hgt] with w hw
        have hhi_E := hc_E P.hi (Or.inr (Or.inr (Or.inr rfl)))
        have hex : ∃ y ∈ P.E, y + Z (lam * w.1, y) ≤ w.2 := ⟨P.hi, hhi_E, hw.le⟩
        have hgr : IsGreatest {y | y ∈ P.E ∧ y + Z (lam * w.1, y) ≤ w.2} P.hi :=
          ⟨⟨hhi_E, hw.le⟩, fun y hy => (le_abs_self y).trans hy.1.2⟩
        simp only [θ, physScalar, graphScalar, hex, ↓reduceIte, hgr.csSup_eq, hP.b_top P.hi le_rfl]
    obtain ⟨c, hc⟩ := hev_const
    rw [hc.fderiv_eq, fderiv_const_apply]
  have hθ_val_in : ∀ (X' y' : ℝ), y' ∈ Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi →
      (-(fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1))) * (1 + deriv (fun y => Z (lam * X', y)) y') = P.p y' ∧
      (fderiv ℝ θ (X', y' + Z (lam * X', y')) (1, 0)) * (1 + deriv (fun y => Z (lam * X', y)) y') =
        lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') := by
    intro X' y' hy'
    have hS_sub : Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi ⊆ P.E := fun y hy => by
      rcases hy with hn | hp
      · exact Icc_neg_subset_Eset hP.lo_pos ⟨hn.1.le, hn.2.le⟩
      · exact Icc_pos_subset_Eset hP.lo_pos ⟨hp.1.le, hp.2.le⟩
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ (Ioo (-P.hi) (-P.lo) ∪ Ioo P.lo P.hi)) :=
      isOpen_univ.prod (isOpen_Ioo.union isOpen_Ioo)
    have hmem_nhds : (univ : Set ℝ) ×ˢ P.E ∈ 𝓝 (lam * X', y') :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨trivial, hy'⟩) (fun p hp => ⟨trivial, hS_sub hp.2⟩)
    have hZ_diff : DifferentiableAt ℝ Z (lam * X', y') :=
      (hZ_cm.1.differentiableOn (by simp) (lam * X', y') ⟨trivial, hS_sub hy'⟩).differentiableAt hmem_nhds
    have hZy_diff : DifferentiableAt ℝ (fun y => Z (lam * X', y)) y' :=
      hZ_diff.comp y' ((differentiableAt_const _).prodMk differentiableAt_id)
    have hZx_diff : DifferentiableAt ℝ (fun x => Z (x, y')) (lam * X') :=
      hZ_diff.comp (lam * X') (differentiableAt_id.prodMk (differentiableAt_const _))
    -- (a) Differentiate `y ↦ θ(X', y + Z(lam * X', y)) = P.b y` at `y'`!
    have hdy_lhs : HasDerivAt (fun y => θ (X', y + Z (lam * X', y)))
        (fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1) * (1 + deriv (fun y => Z (lam * X', y)) y')) y' := by
      have hp1 : HasDerivAt (fun y => (X', y + Z (lam * X', y)))
          ((0 : ℝ), 1 + deriv (fun y => Z (lam * X', y)) y') y' :=
        (hasDerivAt_const y' X').prodMk ((hasDerivAt_id y').add hZy_diff.hasDerivAt)
      have hcomp := (hθ_diff (X', y' + Z (lam * X', y'))).comp_hasDerivAt y' hp1
      have hvec : ((0 : ℝ), 1 + deriv (fun y => Z (lam * X', y)) y') =
          (1 + deriv (fun y => Z (lam * X', y)) y') • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hvec, map_smul, smul_eq_mul, mul_comm (1 + _)] at hcomp
      exact hcomp
    have hdy_ev : (fun y => θ (X', y + Z (lam * X', y))) =ᶠ[𝓝 y'] P.b := by
      filter_upwards [(isOpen_Ioo.union isOpen_Ioo).mem_nhds hy'] with y hy
      exact graphScalar_on_graph_eq hP hok (lam * X') y (hS_sub hy)
    have hdy_rhs : HasDerivAt (fun y => θ (X', y + Z (lam * X', y))) (-P.p y') y' := by
      have hb : HasDerivAt P.b (-P.p y') y' := by
        rw [← hP.b_deriv y']; exact (hP.b_smooth.differentiable (by simp) y').hasDerivAt
      exact hb.congr_of_eventuallyEq hdy_ev
    have h1 : fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1) * (1 + deriv (fun y => Z (lam * X', y)) y') = -P.p y' :=
      hdy_lhs.unique hdy_rhs
    -- (b) Differentiate `X ↦ θ(X, y' + Z(lam * X, y')) = P.b y'` (constant!) at `X'`!
    have hdx_lhs : HasDerivAt (fun X => θ (X, y' + Z (lam * X, y')))
        (fderiv ℝ θ (X', y' + Z (lam * X', y')) (1, 0) +
         fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1) * (lam * deriv (fun x => Z (x, y')) (lam * X'))) X' := by
      have hZ_comp : HasDerivAt (fun X => Z (lam * X, y')) (deriv (fun x => Z (x, y')) (lam * X') * lam) X' :=
        hZx_diff.hasDerivAt.comp X' (by simpa only [mul_one] using (hasDerivAt_id' X').const_mul lam)
      have hp1 : HasDerivAt (fun X => (X, y' + Z (lam * X, y')))
          ((1 : ℝ), deriv (fun x => Z (x, y')) (lam * X') * lam) X' :=
        (hasDerivAt_id X').prodMk (hZ_comp.const_add y')
      have hcomp := (hθ_diff (X', y' + Z (lam * X', y'))).comp_hasDerivAt X' hp1
      have hvec : ((1 : ℝ), deriv (fun x => Z (x, y')) (lam * X') * lam) =
          ((1 : ℝ), (0 : ℝ)) + (lam * deriv (fun x => Z (x, y')) (lam * X')) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [mul_comm]
      rw [hvec, map_add, map_smul, smul_eq_mul, mul_comm (lam * _)] at hcomp
      exact hcomp
    have hdx_const : (fun X => θ (X, y' + Z (lam * X, y'))) = fun _ => P.b y' :=
      funext fun X => graphScalar_on_graph_eq hP hok (lam * X) y' (hS_sub hy')
    have hdx_rhs : HasDerivAt (fun X => θ (X, y' + Z (lam * X, y'))) 0 X' := by
      rw [hdx_const]; exact hasDerivAt_const X' (P.b y')
    have h2 : fderiv ℝ θ (X', y' + Z (lam * X', y')) (1, 0) +
        fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1) * (lam * deriv (fun x => Z (x, y')) (lam * X')) = 0 :=
      hdx_lhs.unique hdx_rhs
    refine ⟨by rw [neg_mul, h1, neg_neg], ?_⟩
    have h3 : fderiv ℝ θ (X', y' + Z (lam * X', y')) (1, 0) =
        -(fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1)) * (lam * deriv (fun x => Z (x, y')) (lam * X')) := by
      linarith
    rw [h3]
    calc (-(fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1)) * (lam * deriv (fun x => Z (x, y')) (lam * X'))) *
          (1 + deriv (fun y => Z (lam * X', y)) y')
        = (lam * (-(fderiv ℝ θ (X', y' + Z (lam * X', y')) (0, 1)) * (1 + deriv (fun y => Z (lam * X', y)) y'))) *
          deriv (fun x => Z (x, y')) (lam * X') := by ring
      _ = lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') := by rw [neg_mul, h1, neg_neg]
  -- Step 3: Apply Fubini + `h1d_subst` + substitution `X' = z.1 - r` + `ϱ(ΔY/d) = 1`!
  have hu1_eq : (Kd ϱ d θ z).1 = ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) * P.p y' := by
    rw [hKd]
    change -(∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ θ z' (0, 1)) = _
    rw [← integral_neg]
    have hF1 : Integrable (fun z' : ℝ × ℝ => -(Gcut ϱ d (z - z') * fderiv ℝ θ z' (0, 1))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (hF_int (0, 1) (by simp [Prod.norm_def])).neg
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF1]
    have h1d : ∀ X' : ℝ, (∫ Y' : ℝ, -(Gcut ϱ d (z - (X', Y')) * fderiv ℝ θ (X', Y') (0, 1))) =
        ∫ y' in P.E, Gcut ϱ d (z.1 - X', z.2 - (y' + Z (lam * X', y'))) * P.p y' := fun X' => by
      have heq : (fun Y' : ℝ => -(Gcut ϱ d (z - (X', Y')) * fderiv ℝ θ (X', Y') (0, 1))) =
          fun Y' => Gcut ϱ d (z.1 - X', z.2 - Y') * (-(fderiv ℝ θ (X', Y') (0, 1))) := by
        ext Y'; rw [← mul_neg]; rfl
      rw [heq]
      exact h1d_subst X' (fun w => -(fderiv ℝ θ w (0, 1))) P.p
        (fun y' hy' => (hθ_val_in X' y' hy').1)
        (fun Y' hnot h1 h2 h3 h4 => by simp [hθ_zero_out X' Y' hnot h1 h2 h3 h4])
    simp_rw [h1d]
    -- Substitute `X' = z.1 - r` (`r = z.1 - X'`)!
    rw [← MeasureTheory.integral_sub_left_eq_self _ volume z.1]
    -- Restrict `r` to `Icc (-d) d` (since `ϱ(r / d) = 0` for `|r| ≥ d`) and simplify `ϱ(ΔY / d) = 1`!
    have hzero_out : ∀ r : ℝ, r ∉ Set.Icc (-d) d →
        (∫ y' in P.E, Gcut ϱ d (z.1 - (z.1 - r), z.2 - (y' + Z (lam * (z.1 - r), y'))) * P.p y') = 0 := by
      intro r hr
      have hge : 1 ≤ |r / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        rw [mem_Icc, not_and_or, not_le, not_le] at hr
        rcases hr with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨r0, hr0_lt, hr0⟩ := ϱ.support
      have hϱ0 : ϱ.toFun (r / d) = 0 := hr0 _ (hr0_lt.le.trans hge)
      simp [Gcut, hϱ0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
    have hlam_r : lam * (z.1 - r) = q.1 - lam * r := by dsimp only [z]; field_simp [hlam.ne']
    have hΔY : z.2 - (y' + Z (lam * (z.1 - r), y')) = q.2 - y' + (Z q - Z (q.1 - lam * r, y')) := by
      dsimp only [z]; rw [hlam_r]; ring
    have hϱY : ϱ.toFun ((q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) / d) = 1 := by
      apply ϱ.one
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hsm1 := hok.small q.1 q.2 hq
      have hsm2 := hok.small (q.1 - lam * r) y' hy'
      have hq_hi : |q.2| ≤ P.hi := hq.2
      have hy'_hi : |y'| ≤ P.hi := hy'.2
      have habs : |q.2 - y' + (Z q - Z (q.1 - lam * r, y'))| ≤ 2 * P.hi + P.lo := by
        have h1 : |q.2 - y'| ≤ |q.2| + |y'| := abs_sub _ _
        have h2 : |Z q - Z (q.1 - lam * r, y')| ≤ |Z q| + |Z (q.1 - lam * r, y')| := abs_sub _ _
        linarith [abs_add_le (q.2 - y') (Z q - Z (q.1 - lam * r, y'))]
      linarith
    simp only [sub_sub_cancel, hΔY, Gcut, hϱY, mul_one]
  have hu2_eq : (Kd ϱ d θ z).2 = lam * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) *
        P.p y' * deriv (fun x => Z (x, y')) (q.1 - lam * r) := by
    rw [hKd]
    change (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ θ z' (1, 0)) = _
    have hF2 : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ θ z' (1, 0)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hF_int (1, 0) (by simp [Prod.norm_def])
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF2]
    have h1d : ∀ X' : ℝ, (∫ Y' : ℝ, Gcut ϱ d (z - (X', Y')) * fderiv ℝ θ (X', Y') (1, 0)) =
        ∫ y' in P.E, Gcut ϱ d (z.1 - X', z.2 - (y' + Z (lam * X', y'))) *
          (lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X')) := fun X' =>
      h1d_subst X' (fun w => fderiv ℝ θ w (1, 0))
        (fun y' => lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X'))
        (fun y' hy' => (hθ_val_in X' y' hy').2)
        (fun Y' hnot h1 h2 h3 h4 => by simp [hθ_zero_out X' Y' hnot h1 h2 h3 h4])
    simp_rw [h1d]
    rw [← MeasureTheory.integral_sub_left_eq_self _ volume z.1]
    have hzero_out : ∀ r : ℝ, r ∉ Set.Icc (-d) d →
        (∫ y' in P.E, Gcut ϱ d (z.1 - (z.1 - r), z.2 - (y' + Z (lam * (z.1 - r), y'))) *
          (lam * P.p y' * deriv (fun x => Z (x, y')) (lam * (z.1 - r)))) = 0 := by
      intro r hr
      have hge : 1 ≤ |r / d| := by
        rw [abs_div, abs_of_pos hd_pos, one_le_div hd_pos]
        rw [mem_Icc, not_and_or, not_le, not_le] at hr
        rcases hr with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨r0, hr0_lt, hr0⟩ := ϱ.support
      have hϱ0 : ϱ.toFun (r / d) = 0 := hr0 _ (hr0_lt.le.trans hge)
      simp [Gcut, hϱ0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
    have hlam_r : lam * (z.1 - r) = q.1 - lam * r := by dsimp only [z]; field_simp [hlam.ne']
    have hΔY : z.2 - (y' + Z (lam * (z.1 - r), y')) = q.2 - y' + (Z q - Z (q.1 - lam * r, y')) := by
      dsimp only [z]; rw [hlam_r]; ring
    have hϱY : ϱ.toFun ((q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) / d) = 1 := by
      apply ϱ.one
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hsm1 := hok.small q.1 q.2 hq
      have hsm2 := hok.small (q.1 - lam * r) y' hy'
      have habs : |q.2 - y' + (Z q - Z (q.1 - lam * r, y'))| ≤ 2 * P.hi + P.lo := by
        have h1 : |q.2 - y'| ≤ |q.2| + |y'| := abs_sub _ _
        have h2 : |Z q - Z (q.1 - lam * r, y')| ≤ |Z q| + |Z (q.1 - lam * r, y')| := abs_sub _ _
        linarith [abs_add_le (q.2 - y') (Z q - Z (q.1 - lam * r, y')), hq.2, hy'.2]
      linarith
    rw [sub_sub_cancel, hΔY, hlam_r, Gcut, hϱY, mul_one]; ring
  -- Combine `u.2 - lam * u.1 * Zx q` by linearity of the Bochner integral!
  -- First note integrability of both `r`-integrals comes from `hF_int` + `h1d_subst`!
  dsimp only
  rw [hu2_eq, hu1_eq, mul_assoc lam, ← mul_sub]
  refine congrArg (fun x => lam * x) ?_
  -- Integrability of both `r`-integrands on `Icc (-d) d` (from `Integrable.integral_prod_left` of `hF_int`!)
  have hint_u1 : IntegrableOn (fun r => ∫ y' in P.E,
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) * P.p y')
      (Set.Icc (-d) d) volume := by
    have hF1_int : Integrable (fun X' => ∫ Y' : ℝ, -(Gcut ϱ d (z - (X', Y')) * fderiv ℝ θ (X', Y') (0, 1))) volume := by
      have h1 : Integrable (fun z' : ℝ × ℝ => -(Gcut ϱ d (z - z') * fderiv ℝ θ z' (0, 1))) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (hF_int (0, 1) (by simp [Prod.norm_def])).neg
      exact h1.integral_prod_left
    have hsub_int := hF1_int.comp_sub_left z.1
    refine hsub_int.integrableOn.congr_fun (fun r _ => ?_) measurableSet_Icc
    dsimp only
    have heq : (fun Y' : ℝ => -(Gcut ϱ d (z - (z.1 - r, Y')) * fderiv ℝ θ (z.1 - r, Y') (0, 1))) =
        fun Y' => Gcut ϱ d (z.1 - (z.1 - r), z.2 - Y') * (-(fderiv ℝ θ (z.1 - r, Y') (0, 1))) := by
      ext Y'; rw [← mul_neg]; rfl
    rw [heq, h1d_subst (z.1 - r) (fun w => -(fderiv ℝ θ w (0, 1))) P.p
      (fun y' hy' => (hθ_val_in (z.1 - r) y' hy').1)
      (fun Y' hnot h1 h2 h3 h4 => by simp [hθ_zero_out (z.1 - r) Y' hnot h1 h2 h3 h4])]
    refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
    have hlam_r : lam * (z.1 - r) = q.1 - lam * r := by dsimp only [z]; field_simp [hlam.ne']
    have hΔY : z.2 - (y' + Z (lam * (z.1 - r), y')) = q.2 - y' + (Z q - Z (q.1 - lam * r, y')) := by
      dsimp only [z]; rw [hlam_r]; ring
    have hϱY : ϱ.toFun ((q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) / d) = 1 := by
      apply ϱ.one; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hsm1 := hok.small q.1 q.2 hq; have hsm2 := hok.small (q.1 - lam * r) y' hy'
      linarith [abs_add_le (q.2 - y') (Z q - Z (q.1 - lam * r, y')), abs_sub q.2 y',
        abs_sub (Z q) (Z (q.1 - lam * r, y')), hq.2, hy'.2]
    simp only [sub_sub_cancel, hΔY, Gcut, hϱY, mul_one]
  have hint_u2 : IntegrableOn (fun r => ∫ y' in P.E,
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) *
        P.p y' * deriv (fun x => Z (x, y')) (q.1 - lam * r))
      (Set.Icc (-d) d) volume := by
    have hF2_int : Integrable (fun X' => ∫ Y' : ℝ, Gcut ϱ d (z - (X', Y')) * fderiv ℝ θ (X', Y') (1, 0)) volume := by
      have h2 : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ θ z' (1, 0)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hF_int (1, 0) (by simp [Prod.norm_def])
      exact h2.integral_prod_left
    have hsub_int := (hF2_int.comp_sub_left z.1).div_const lam
    refine hsub_int.integrableOn.congr_fun (fun r _ => ?_) measurableSet_Icc
    dsimp only
    have hsub_eq : (fun Y' : ℝ => Gcut ϱ d (z - (z.1 - r, Y')) * fderiv ℝ θ (z.1 - r, Y') (1, 0)) =
        fun Y' => Gcut ϱ d (z.1 - (z.1 - r), z.2 - Y') * fderiv ℝ θ (z.1 - r, Y') (1, 0) := rfl
    rw [hsub_eq, h1d_subst (z.1 - r) (fun w => fderiv ℝ θ w (1, 0))
      (fun y' => lam * P.p y' * deriv (fun x => Z (x, y')) (lam * (z.1 - r)))
      (fun y' hy' => (hθ_val_in (z.1 - r) y' hy').2)
      (fun Y' hnot h1 h2 h3 h4 => by simp [hθ_zero_out (z.1 - r) Y' hnot h1 h2 h3 h4]),
      ← integral_div]
    refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
    have hlam_r : lam * (z.1 - r) = q.1 - lam * r := by dsimp only [z]; field_simp [hlam.ne']
    have hΔY : z.2 - (y' + Z (lam * (z.1 - r), y')) = q.2 - y' + (Z q - Z (q.1 - lam * r, y')) := by
      dsimp only [z]; rw [hlam_r]; ring
    have hϱY : ϱ.toFun ((q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) / d) = 1 := by
      apply ϱ.one; rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      have hsm1 := hok.small q.1 q.2 hq; have hsm2 := hok.small (q.1 - lam * r) y' hy'
      linarith [abs_add_le (q.2 - y') (Z q - Z (q.1 - lam * r, y')), abs_sub q.2 y',
        abs_sub (Z q) (Z (q.1 - lam * r, y')), hq.2, hy'.2]
    rw [sub_sub_cancel, hΔY, hlam_r, Gcut, hϱY, mul_one]; field_simp [hlam.ne']
  rw [← integral_mul_const, ← integral_sub hint_u2 (hint_u1.mul_const _)]
  -- For a.e. `r ∈ Icc (-d) d` (namely `r ≠ 0`), both `y'`-integrands are bounded continuous on compact `P.E`,
  -- so we combine the inner `y'`-integrals!
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hne0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := ae_iff.2 (by simp)
  filter_upwards [hne0] with r hr0 _
  have hker_cont : ContinuousOn (fun y' : ℝ =>
      ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) P.E := by
    refine continuousOn_const.div ?_ (fun y' _ => by
      have hpos : 0 < r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr0) (sq_nonneg _)
      exact ne_of_gt (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.2 hpos)))
    refine continuousOn_const.mul (ContinuousOn.sqrt (continuousOn_const.add (ContinuousOn.pow ?_ 2)))
    exact (continuousOn_const.sub continuousOn_id).add
      (continuousOn_const.sub (hZ_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y' hy' => ⟨trivial, hy'⟩)))
  have hp_cont : ContinuousOn P.p P.E := (profile_p_contDiff hP).continuous.continuousOn
  have hZx_cont : ContinuousOn (fun y' : ℝ => deriv (fun x => Z (x, y')) (q.1 - lam * r)) P.E := by
    have hfd_cont := (hZ_cm.1.continuousOn_fderivWithin (uniqueDiffOn_univ_prod_Eset hP.lo_pos hP.lo_lt_hi) (by simp))
    have h1 : ContinuousOn (fun y' : ℝ => fderivWithin ℝ Z (univ ×ˢ P.E) (q.1 - lam * r, y') (1, 0)) P.E :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hfd_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun y' hy' => ⟨trivial, hy'⟩)))
    refine h1.congr fun y' hy' => ?_
    have hline : HasDerivAt (fun x : ℝ => Z (x, y')) (fderivWithin ℝ Z (univ ×ˢ P.E) (q.1 - lam * r, y') (1, 0)) (q.1 - lam * r) := by
      have hfd := (hZ_cm.1.differentiableOn (by simp) (q.1 - lam * r, y') ⟨trivial, hy'⟩).hasFDerivWithinAt
      have hpx : HasDerivWithinAt (fun x : ℝ => (x, y')) ((1 : ℝ), (0 : ℝ)) univ (q.1 - lam * r) :=
        (hasDerivWithinAt_id (q.1 - lam * r) univ).prodMk (hasDerivWithinAt_const _ _ y')
      have hmaps : Set.MapsTo (fun x : ℝ => (x, y')) univ (univ ×ˢ P.E) := fun x _ => ⟨trivial, hy'⟩
      have hcomp := hfd.comp_hasDerivWithinAt (q.1 - lam * r) hpx hmaps
      rwa [hasDerivWithinAt_univ] at hcomp
    exact hline.deriv
  have hint_y1 : IntegrableOn (fun y' =>
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) * P.p y')
      P.E volume :=
    (hker_cont.mul hp_cont).integrableOn_compact (isCompact_Eset P.lo P.hi)
  have hint_y2 : IntegrableOn (fun y' =>
      (ϱ.toFun (r / d) / (2 * π * √(r ^ 2 + (q.2 - y' + (Z q - Z (q.1 - lam * r, y'))) ^ 2))) *
        P.p y' * deriv (fun x => Z (x, y')) (q.1 - lam * r)) P.E volume :=
    ((hker_cont.mul hp_cont).mul hZx_cont).integrableOn_compact (isCompact_Eset P.lo P.hi)
  rw [← integral_mul_const, ← integral_sub hint_y2 (hint_y1.mul_const _)]
  refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' _ => by ring

/-- Exact identity connecting `Kd ϱ d (graphScalar P (evalLineGraph Z))` (early problem, `lam = 1`)
to `evalLineGraph (potOpLine ... (wienerLineDeriv Λ Z) Z)`! -/
theorem early_Kd_combo_eq_potOpLine (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {i : ℕ} (hi1 : 1 ≤ i) {ρ d Λ : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (hd1 : 1 ≤ d)
    {Z : WienerLine ρ (JetC i P.lo P.hi)}
    (hZ_supp : HasFreqSupportLine Λ Z) (hZ_real : IsRealLine Z)
    (hZ_pot : diffLineFactor i hP.lo_pos hP.lo_lt_hi Λ 1 * ‖Z‖ ≤ 1 / 2)
    (hKd_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let u := Kd ϱ d (physScalar P 1 (evalLineGraph Z)) (q.1 / 1, q.2 + evalLineGraph Z q)
      let Zx := fun p : ℝ × ℝ => deriv (fun x => evalLineGraph Z (x, p.2)) p.1
      u.2 - 1 * u.1 * Zx q =
        1 * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
          (ϱ.toFun (r / d) / (2 * π *
            √(r ^ 2 + (q.2 - y' + (evalLineGraph Z q - evalLineGraph Z (q.1 - 1 * r, y'))) ^ 2))) *
            P.p y' * (Zx (q.1 - 1 * r, y') - Zx q))
    (q : ℝ × ℝ) (hq : q.2 ∈ P.E) :
    let u := Kd ϱ d (graphScalar P (evalLineGraph Z)) (q.1, q.2 + evalLineGraph Z q)
    u.2 - u.1 * deriv (fun x => evalLineGraph Z (x, q.2)) q.1 =
      evalLineGraph (potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λ 1
        (wienerLineDeriv Λ Z) Z) q := by
  have hphys : physScalar P 1 (evalLineGraph Z) = graphScalar P (evalLineGraph Z) := by
    ext p; simp [physScalar]
  have h1 := hKd_eq q hq
  simp only [hphys, div_one, one_mul] at h1
  dsimp only
  rw [h1]
  have hpot := potOpLine_eval_eq_integral hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p
    (profile_p_contDiff hP) (fun y' hy' => profile_p_eq_zero_of_notMem_Eset hP hy')
    hd1 Λ 1
    (by
      filter_upwards [wienerLineDeriv_ae_eq Λ Z] with ξ hξ hgt
      rw [hξ]; simp [not_le.2 hgt])
    hZ_supp
    (wienerLineDeriv_isReal hZ_real) hZ_real hZ_pot q.1 ⟨q.2, hq⟩
  have hpot' : evalLineGraph (potOpLine hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λ 1
        (wienerLineDeriv Λ Z) Z) q =
      ∫ r in Set.Icc (-d) d, ∫ y' in Eset P.lo P.hi,
        (ϱ.toFun (r / d) / (2 * π *
          √(r ^ 2 + (q.2 - y' + (((wienerLineEval Z q.1).val 0 ⟨q.2, hq⟩).re -
            (if hy' : y' ∈ Eset P.lo P.hi then ((wienerLineEval Z (q.1 - 1 * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
          P.p y' *
          ((if hy' : y' ∈ Eset P.lo P.hi then ((wienerLineEval (wienerLineDeriv Λ Z) (q.1 - 1 * r)).val 0 ⟨y', hy'⟩).re else 0) -
            ((wienerLineEval (wienerLineDeriv Λ Z) q.1).val 0 ⟨q.2, hq⟩).re) := by
    unfold evalLineGraph; rw [jetCurveEval_of_mem _ hq, hpot]
  rw [hpot']
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
  have hy'E : y' ∈ Eset P.lo P.hi := hy'
  have hZ_q : evalLineGraph Z q = ((wienerLineEval Z q.1).val 0 ⟨q.2, hq⟩).re :=
    jetCurveEval_of_mem _ hq
  have hZ_r : evalLineGraph Z (q.1 - r, y') = ((wienerLineEval Z (q.1 - r)).val 0 ⟨y', hy'E⟩).re :=
    jetCurveEval_of_mem _ hy'E
  have hZx_q : deriv (fun x => evalLineGraph Z (x, q.2)) q.1 =
      ((wienerLineEval (wienerLineDeriv Λ Z) q.1).val 0 ⟨q.2, hq⟩).re := by
    rw [evalLineGraph_deriv_x hρ hΛ Z hZ_supp hq, evalLineGraph, jetCurveEval_of_mem _ hq]
  have hZx_r : deriv (fun x => evalLineGraph Z (x, y')) (q.1 - r) =
      ((wienerLineEval (wienerLineDeriv Λ Z) (q.1 - r)).val 0 ⟨y', hy'E⟩).re := by
    rw [evalLineGraph_deriv_x hρ hΛ Z hZ_supp (q := (q.1 - r, y')) hy'E, evalLineGraph, jetCurveEval_of_mem _ hy'E]
  simp only [one_mul, hy'E, ↓reduceDIte, hZ_q, hZ_r, hZx_q, hZx_r]

/-- Exact identity connecting `Kd ϱ d (physScalar P lam (evalPerGraph Z))` (late periodic problem)
to `lam * evalPerGraph (potOpPer ... (wienerPerDeriv N Λ Z) Z)`! -/
theorem late_Kd_combo_eq_potOpPer (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {i N : ℕ} (hi1 : 1 ≤ i) {ρ d Λ lam : ℝ} (hρ : 0 ≤ ρ) (hΛ : 0 ≤ Λ)
    (hd1 : 1 ≤ d)
    {Z : WienerPer N ρ (JetC i P.lo P.hi)}
    (hZ_supp : HasFreqSupportPer N Λ Z) (hZ_real : IsRealPer Z)
    (hZ_pot : diffPerFactor i hP.lo_pos hP.lo_lt_hi Λ lam * ‖Z‖ ≤ 1 / 2)
    (hKd_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      let u := Kd ϱ d (physScalar P lam (evalPerGraph Z)) (q.1 / lam, q.2 + evalPerGraph Z q)
      let Zx := fun p : ℝ × ℝ => deriv (fun x => evalPerGraph Z (x, p.2)) p.1
      u.2 - lam * u.1 * Zx q =
        lam * ∫ r in Set.Icc (-d) d, ∫ y' in P.E,
          (ϱ.toFun (r / d) / (2 * π *
            √(r ^ 2 + (q.2 - y' + (evalPerGraph Z q - evalPerGraph Z (q.1 - lam * r, y'))) ^ 2))) *
            P.p y' * (Zx (q.1 - lam * r, y') - Zx q))
    (q : ℝ × ℝ) (hq : q.2 ∈ P.E) :
    let u := Kd ϱ d (physScalar P lam (evalPerGraph Z)) (q.1 / lam, q.2 + evalPerGraph Z q)
    u.2 - lam * u.1 * deriv (fun x => evalPerGraph Z (x, q.2)) q.1 =
      lam * evalPerGraph (potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λ lam
        (wienerPerDeriv N Λ Z) Z) q := by
  dsimp only
  have h1 := hKd_eq q hq
  dsimp only at h1
  rw [h1]
  refine congrArg (fun x => lam * x) ?_
  have hpot := potOpPer_eval_eq_integral hi1 hP.lo_pos hP.lo_lt_hi hρ ϱ P.p
    (profile_p_contDiff hP) (fun y' hy' => profile_p_eq_zero_of_notMem_Eset hP hy')
    hd1 Λ lam
    (fun k hgt => by rw [wienerPerDeriv_apply N Λ Z k]; simp [not_le.2 hgt])
    hZ_supp
    (wienerPerDeriv_isReal hZ_real) hZ_real hZ_pot q.1 ⟨q.2, hq⟩
  have hpot' : evalPerGraph (potOpPer hP.lo_pos hP.lo_lt_hi hρ ϱ P.p (profile_p_contDiff hP) d Λ lam
        (wienerPerDeriv N Λ Z) Z) q =
      ∫ r in Set.Icc (-d) d, ∫ y' in Eset P.lo P.hi,
        (ϱ.toFun (r / d) / (2 * π *
          √(r ^ 2 + (q.2 - y' + (((wienerPerEval Z q.1).val 0 ⟨q.2, hq⟩).re -
            (if hy' : y' ∈ Eset P.lo P.hi then ((wienerPerEval Z (q.1 - lam * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
          P.p y' *
          ((if hy' : y' ∈ Eset P.lo P.hi then ((wienerPerEval (wienerPerDeriv N Λ Z) (q.1 - lam * r)).val 0 ⟨y', hy'⟩).re else 0) -
            ((wienerPerEval (wienerPerDeriv N Λ Z) q.1).val 0 ⟨q.2, hq⟩).re) := by
    unfold evalPerGraph; rw [jetCurveEval_of_mem _ hq, hpot]
  rw [hpot']
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  refine setIntegral_congr_fun (isClosed_Eset P.lo P.hi).measurableSet fun y' hy' => ?_
  have hy'E : y' ∈ Eset P.lo P.hi := hy'
  have hZ_q : evalPerGraph Z q = ((wienerPerEval Z q.1).val 0 ⟨q.2, hq⟩).re :=
    jetCurveEval_of_mem _ hq
  have hZ_r : evalPerGraph Z (q.1 - lam * r, y') = ((wienerPerEval Z (q.1 - lam * r)).val 0 ⟨y', hy'E⟩).re :=
    jetCurveEval_of_mem _ hy'E
  have hZx_q : deriv (fun x => evalPerGraph Z (x, q.2)) q.1 =
      ((wienerPerEval (wienerPerDeriv N Λ Z) q.1).val 0 ⟨q.2, hq⟩).re := by
    rw [evalPerGraph_deriv_x hρ hΛ Z hZ_supp hq, evalPerGraph, jetCurveEval_of_mem _ hq]
  have hZx_r : deriv (fun x => evalPerGraph Z (x, y')) (q.1 - lam * r) =
      ((wienerPerEval (wienerPerDeriv N Λ Z) (q.1 - lam * r)).val 0 ⟨y', hy'E⟩).re := by
    rw [evalPerGraph_deriv_x hρ hΛ Z hZ_supp (q := (q.1 - lam * r, y')) hy'E, evalPerGraph, jetCurveEval_of_mem _ hy'E]
  simp only [hy'E, ↓reduceDIte, hZ_q, hZ_r, hZx_q, hZx_r]

end SQG.Slow
