/-
Helper for `Sqg/Strip/Graphs.lean` (`kernel_T_L2`, Lemma `l:kernel` last sentence of paragraph 1):
* Density of smooth `2πN`-periodic test functions supported strictly inside `E` in `L²(μ)`
  (`L2_sq_le_of_test_bound`), proving `MemLp q 2 μ` and `∫ q² ∂μ ≤ B²` from the weak `L²` bound.
* Pointwise `L¹`-envelope bound on `Gcut(u, v + ΔZ) - Gcut(u, v)` (`≤ C * δ * kEnv(u, v)`).
* Tonelli a.e. integrability of `Tcut Z q` and Schur's test `Tcut_sub_zero_L2`.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Sqg.Strip.Graphs.NearPot

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG.KernelTL2

/-! ### Section 1: Density of periodic cylinder test functions and `L²` norm recovery -/

/-- Periodic `L¹` translation invariance on `Ioc 0 P`: if `g` is `P`-periodic, then
`∫ x in Ioc 0 P, g (x - u) = ∫ x in Ioc 0 P, g x`. -/
lemma setIntegral_Ioc_periodic_sub {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg : Function.Periodic g P) (u : ℝ) :
    ∫ x in Ioc 0 P, g (x - u) = ∫ x in Ioc 0 P, g x := by
  have h1 := hg.intervalIntegral_add_eq (-u) 0
  rw [zero_add] at h1
  have h2 : ∫ x in (-u)..(-u + P), g x = ∫ x in (0 : ℝ)..P, g (x - u) := by
    have hcomp := intervalIntegral.integral_comp_sub_right g u (a := 0) (b := P)
    simp [sub_eq_add_neg, add_comm]
  rw [← intervalIntegral.integral_of_le hP.le, ← intervalIntegral.integral_of_le hP.le]
  linarith

/-- Periodic `lintegral` translation invariance on `Ioc 0 P`. -/
lemma setLIntegral_Ioc_periodic_sub {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ≥0∞}
    (hg : Function.Periodic g P) (u : ℝ) :
    ∫⁻ x in Ioc 0 P, g (x - u) = ∫⁻ x in Ioc 0 P, g x := by
  have hshift : ∫⁻ x in Ioc 0 P, g (x - u) = ∫⁻ x in Ioc (-u) (-u + P), g x := by
    have h := lintegral_add_right_eq_self (μ := volume) (fun t => (Ioc (-u) (-u + P)).indicator g t) (-u)
    have hL : (∫⁻ t, (Ioc (-u) (-u + P)).indicator g (t + (-u))) =
        ∫⁻ t in Ioc 0 P, g (t - u) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 P
      · have hmem : t + (-u) ∈ Ioc (-u) (-u + P) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem hmem, indicator_of_mem ht, sub_eq_add_neg]
      · have hnot : t + (-u) ∉ Ioc (-u) (-u + P) := fun h =>
          ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem ht]
    rw [← hL, h, lintegral_indicator measurableSet_Ioc]
  rw [hshift]
  -- Reduce `-u` mod `P` into `[0, P)`
  let k : ℤ := ⌊-u / P⌋
  let r : ℝ := -u - k * P
  have hr0 : 0 ≤ r := by
    have hle : (k : ℝ) ≤ -u / P := Int.floor_le (-u / P)
    have : (k : ℝ) * P ≤ -u := (le_div_iff₀ hP).1 hle
    dsimp only [r]; linarith
  have hrP : r < P := by
    have hlt : -u / P < (k : ℝ) + 1 := Int.lt_floor_add_one (-u / P)
    have : -u < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP).1 hlt
    dsimp only [r]; linarith
  have hper_k : ∀ t, g (t + k * P) = g t := fun t => by
    have := hg.int_mul k t
    simpa [zsmul_eq_mul, add_comm] using this
  have hred : ∫⁻ x in Ioc (-u) (-u + P), g x = ∫⁻ x in Ioc r (r + P), g x := by
    have h := lintegral_add_right_eq_self (μ := volume) (fun t => (Ioc (-u) (-u + P)).indicator g t) (k * P)
    have hL : (∫⁻ t, (Ioc (-u) (-u + P)).indicator g (t + k * P)) =
        ∫⁻ t in Ioc r (r + P), g t := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc r (r + P)
      · have hmem : t + k * P ∈ Ioc (-u) (-u + P) := by
          dsimp only [r] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem hmem, indicator_of_mem ht, hper_k t]
      · have hnot : t + k * P ∉ Ioc (-u) (-u + P) := fun h => by
          apply ht; dsimp only [r]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem ht]
    rw [← hL, h, lintegral_indicator measurableSet_Ioc]
  rw [hred]
  -- Split `Ioc r (r + P) = Ioc r P ∪ Ioc P (r + P)` and shift the second piece by `-P`
  have hU1 : Ioc r (r + P) = Ioc r P ∪ Ioc P (r + P) := (Ioc_union_Ioc_eq_Ioc hrP.le (by linarith)).symm
  have hD1 : Disjoint (Ioc r P) (Ioc P (r + P)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hU2 : Ioc 0 P = Ioc 0 r ∪ Ioc r P := (Ioc_union_Ioc_eq_Ioc hr0 hrP.le).symm
  have hD2 : Disjoint (Ioc 0 r) (Ioc r P) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [hU1, lintegral_union measurableSet_Ioc hD1, hU2, lintegral_union measurableSet_Ioc hD2]
  have hpiece : ∫⁻ x in Ioc P (r + P), g x = ∫⁻ x in Ioc 0 r, g x := by
    have h := lintegral_add_right_eq_self (μ := volume) (fun t => (Ioc P (r + P)).indicator g t) P
    have hL : (∫⁻ t, (Ioc P (r + P)).indicator g (t + P)) = ∫⁻ t in Ioc 0 r, g t := by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Ioc 0 r
      · have hmem : t + P ∈ Ioc P (r + P) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [indicator_of_mem hmem, indicator_of_mem ht, hg t]
      · have hnot : t + P ∉ Ioc P (r + P) := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hnot, indicator_of_notMem ht]
    rw [← hL, h, lintegral_indicator measurableSet_Ioc]
  rw [hpiece, add_comm]

/-- Periodize a smooth function `g : ℝ × ℝ → ℝ` vanishing for `x ≤ δ` and `x ≥ P - δ` in `x`
to a smooth `P`-periodic function `ψ(x, y) = g(toIocMod hP 0 x, y)`. -/
private lemma periodize_smooth_of_zero_near_ends {P δ : ℝ} (hP : 0 < P) (hδ : 0 < δ)
    (hδP : 10 * δ ≤ P) {g : ℝ × ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_zero_x : ∀ a : ℝ × ℝ, (a.1 ≤ δ ∨ P - δ ≤ a.1) → g a = 0) :
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => g (toIocMod hP 0 a.1, a.2)) := by
  let ψ : ℝ × ℝ → ℝ := fun a => g (toIocMod hP 0 a.1, a.2)
  change ContDiff ℝ ∞ ψ
  rw [contDiff_iff_contDiffAt]
  intro a
  set r_x := toIocMod hP 0 a.1
  have hr_mem : r_x ∈ Ioc 0 (0 + P) := toIocMod_mem_Ioc hP 0 a.1
  rw [zero_add] at hr_mem
  let k : ℤ := toIocDiv hP 0 a.1
  have hsub : r_x = a.1 - k * P := by
    have hadd := toIocMod_add_toIocDiv_zsmul hP 0 a.1
    rw [zsmul_eq_mul] at hadd; linarith
  by_cases hmid : r_x ∈ Ioo (δ / 2) (P - δ / 2)
  · have hopen : IsOpen {q : ℝ × ℝ | δ / 2 < q.1 - k * P ∧ q.1 - k * P < P - δ / 2} :=
      (isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)
    have ha_mem : a ∈ {q : ℝ × ℝ | δ / 2 < q.1 - k * P ∧ q.1 - k * P < P - δ / 2} := by
      show δ / 2 < a.1 - k * P ∧ a.1 - k * P < P - δ / 2; rwa [← hsub]
    have hev : ψ =ᶠ[𝓝 a] fun q : ℝ × ℝ => g (q.1 - k * P, q.2) := by
      filter_upwards [hopen.mem_nhds ha_mem] with q hq
      have hIoc : q.1 - k * P ∈ Ioc 0 (0 + P) := by
        rw [zero_add]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have hmod : toIocMod hP 0 q.1 = q.1 - k * P := by
        have h2 : q.1 = (q.1 - k * P) + k • P := by simp [zsmul_eq_mul]
        conv_lhs => rw [h2, toIocMod_add_zsmul]
        exact (toIocMod_eq_self hP).2 hIoc
      dsimp only [ψ]; rw [hmod]
    have hsm_sh : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => g (q.1 - k * P, q.2)) a :=
      (hg_smooth.contDiffAt).comp a
        ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
    exact hsm_sh.congr_of_eventuallyEq hev
  · have hseam : r_x ≤ δ / 2 ∨ P - δ / 2 ≤ r_x := by
      by_contra hnot; push Not at hnot; exact hmid ⟨hnot.1, hnot.2⟩
    have hev : ψ =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds a (by positivity : (0 : ℝ) < δ / 3)] with q hq
      have h1 : |q.1 - a.1| < δ / 3 := by
        rw [Metric.mem_ball, dist_eq_norm] at hq
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le (q - a)) hq
      rcases hseam with hlo_x | hhi_x
      · rcases lt_or_ge (q.1 - k * P) 0 with hneg | hnn
        · have hIoc : q.1 - (k - 1 : ℤ) * P ∈ Ioc 0 (0 + P) := by
            rw [zero_add]; push_cast
            refine ⟨by linarith [(abs_lt.1 h1).1, hsub, hr_mem.1, hδP], by linarith⟩
          have hmod : toIocMod hP 0 q.1 = q.1 - (k - 1 : ℤ) * P := by
            have h2 : q.1 = (q.1 - (k - 1 : ℤ) * P) + (k - 1 : ℤ) • P := by simp [zsmul_eq_mul]
            conv_lhs => rw [h2, toIocMod_add_zsmul]
            exact (toIocMod_eq_self hP).2 hIoc
          dsimp only [ψ]; rw [hmod]
          refine hg_zero_x _ (Or.inr ?_)
          push_cast; linarith [(abs_lt.1 h1).1, hsub, hr_mem.1, hδP]
        · rcases eq_or_lt_of_le hnn with h0 | hpos
          · have hmod : toIocMod hP 0 q.1 = P := by
              have h2 : q.1 = P + (k - 1 : ℤ) • P := by simp [zsmul_eq_mul]; linarith
              conv_lhs => rw [h2, toIocMod_add_zsmul]
              exact (toIocMod_eq_self hP).2 ⟨hP, by linarith⟩
            dsimp only [ψ]; rw [hmod]; exact hg_zero_x _ (Or.inr (by linarith))
          · have hIoc : q.1 - k * P ∈ Ioc 0 (0 + P) := by
              rw [zero_add]; exact ⟨hpos, by linarith [(abs_lt.1 h1).2, hsub, hlo_x, hδP]⟩
            have hmod : toIocMod hP 0 q.1 = q.1 - k * P := by
              have h2 : q.1 = (q.1 - k * P) + k • P := by simp [zsmul_eq_mul]
              conv_lhs => rw [h2, toIocMod_add_zsmul]
              exact (toIocMod_eq_self hP).2 hIoc
            dsimp only [ψ]; rw [hmod]
            exact hg_zero_x _ (Or.inl (by linarith [(abs_lt.1 h1).2, hsub, hlo_x]))
      · rcases le_or_gt (q.1 - k * P) P with hleP | hgtP
        · have hIoc : q.1 - k * P ∈ Ioc 0 (0 + P) := by
            rw [zero_add]; exact ⟨by linarith [(abs_lt.1 h1).1, hsub, hhi_x, hδP], hleP⟩
          have hmod : toIocMod hP 0 q.1 = q.1 - k * P := by
            have h2 : q.1 = (q.1 - k * P) + k • P := by simp [zsmul_eq_mul]
            conv_lhs => rw [h2, toIocMod_add_zsmul]
            exact (toIocMod_eq_self hP).2 hIoc
          dsimp only [ψ]; rw [hmod]
          exact hg_zero_x _ (Or.inr (by linarith [(abs_lt.1 h1).1, hsub, hhi_x]))
        · have hIoc : q.1 - (k + 1 : ℤ) * P ∈ Ioc 0 (0 + P) := by
            rw [zero_add]; push_cast
            exact ⟨by linarith, by linarith [(abs_lt.1 h1).2, hsub, hr_mem.2, hδP]⟩
          have hmod : toIocMod hP 0 q.1 = q.1 - (k + 1 : ℤ) * P := by
            have h2 : q.1 = (q.1 - (k + 1 : ℤ) * P) + (k + 1 : ℤ) • P := by simp [zsmul_eq_mul]
            conv_lhs => rw [h2, toIocMod_add_zsmul]
            exact (toIocMod_eq_self hP).2 hIoc
          dsimp only [ψ]; rw [hmod]
          refine hg_zero_x _ (Or.inl ?_)
          push_cast; linarith [(abs_lt.1 h1).2, hsub, hr_mem.2, hδP]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Given a bounded measurable function `f` on `Ioc 0 P × E` (`|f| ≤ M`), approximate it arbitrarily
closely in `L²` by a smooth `P`-periodic test function `ψ` supported strictly inside `E` with
`|ψ| ≤ M`. -/
lemma exists_test_L2_approx_of_bdd {P lo hi M ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hM : 0 ≤ M) (hε : 0 < ε)
    {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f
      ((volume.restrict (Ioc 0 P)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))))
    (hf_bdd : ∀ a, |f a| ≤ M) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict E)
    ∃ ψ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧
      (∀ x y, ψ (x + P, y) = ψ (x, y)) ∧
      (∃ δ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → ψ a = 0) ∧
      (∀ a : ℝ × ℝ, |ψ a| ≤ M) ∧
      ∫ a, (f a - ψ a) ^ 2 ∂μ ≤ ε ^ 2 := by
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let S : Set (ℝ × ℝ) := Ioc 0 P ×ˢ E
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod hE_meas
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict E)
  have hμ_eq : μ = volume.restrict S := by
    dsimp only [μ, S]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hE_vol : volume E = ENNReal.ofReal (2 * (hi - lo)) := by
    have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) := by
      rw [Set.disjoint_iff]
      intro y hy; linarith [hy.1.2, hy.2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hS_vol : volume S = ENNReal.ofReal (P * (2 * (hi - lo))) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, hE_vol,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_eq, Measure.restrict_apply_univ, hS_vol]; exact ENNReal.ofReal_lt_top⟩
  have hf_memLp : MemLp f 2 μ :=
    MemLp.of_bound hf_meas M (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hf_bdd a)
  -- Choose `δ > 0` small enough that truncating `f` to `S_δ` incurs `L²` error ≤ `ε / 3`.
  let vol0 : ℝ := P * (2 * (hi - lo))
  have hvol0 : 0 < vol0 := by dsimp only [vol0]; nlinarith
  let δ : ℝ := min (min (P / 10) ((hi - lo) / 10))
    ((ε / 3) ^ 2 / (max (M ^ 2) 1 * (4 * (2 * (hi - lo)) + 8 * P) + 1))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by positivity)
  have hδ_P : 10 * δ ≤ P := by
    have h1 : δ ≤ P / 10 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ_E : 10 * δ ≤ hi - lo := by
    have h1 : δ ≤ (hi - lo) / 10 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let E_in : Set ℝ := Icc (-hi + 2 * δ) (-lo - 2 * δ) ∪ Icc (lo + 2 * δ) (hi - 2 * δ)
  let S_in : Set (ℝ × ℝ) := Icc (2 * δ) (P - 2 * δ) ×ˢ E_in
  have hEin_sub : E_in ⊆ E := fun y hy => by
    rcases hy with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSin_sub : S_in ⊆ S := fun a ha =>
    ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, hEin_sub ha.2⟩
  have hSin_meas : MeasurableSet S_in :=
    measurableSet_Icc.prod (measurableSet_Icc.union measurableSet_Icc)
  -- Bound the measure of `S \ S_in`
  have hdiff_vol : (volume (S \ S_in)).toReal ≤ 4 * δ * (2 * (hi - lo)) + 8 * δ * P := by
    have hsub_union : S \ S_in ⊆
        ((Ioc 0 (2 * δ) ∪ Ioc (P - 2 * δ) P) ×ˢ E) ∪
        (Ioc 0 P ×ˢ (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪
          Icc lo (lo + 2 * δ) ∪ Icc (hi - 2 * δ) hi)) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx_in : x ∈ Icc (2 * δ) (P - 2 * δ)
      · right
        refine ⟨hx, ?_⟩
        have hy_not : y ∉ E_in := fun hy_in => hnot ⟨hx_in, hy_in⟩
        rcases hy with hneg | hpos
        · by_cases h1 : y ≤ -hi + 2 * δ
          · exact Or.inl (Or.inl (Or.inl ⟨hneg.1, h1⟩))
          · push Not at h1
            have h2 : -lo - 2 * δ ≤ y := by
              by_contra hlt; push Not at hlt
              exact hy_not (Or.inl ⟨h1.le, hlt.le⟩)
            exact Or.inl (Or.inl (Or.inr ⟨h2, hneg.2⟩))
        · by_cases h1 : y ≤ lo + 2 * δ
          · exact Or.inl (Or.inr ⟨hpos.1, h1⟩)
          · push Not at h1
            have h2 : hi - 2 * δ ≤ y := by
              by_contra hlt; push Not at hlt
              exact hy_not (Or.inr ⟨h1.le, hlt.le⟩)
            exact Or.inr ⟨h2, hpos.2⟩
      · left
        refine ⟨?_, hy⟩
        by_cases h1 : x ≤ 2 * δ
        · exact Or.inl ⟨hx.1, h1⟩
        · push Not at h1
          have h2 : P - 2 * δ < x := by
            by_contra hle; push Not at hle; exact hx_in ⟨h1.le, hle⟩
          exact Or.inr ⟨h2, hx.2⟩
    have hvol_le : volume (S \ S_in) ≤
        ENNReal.ofReal (4 * δ * (2 * (hi - lo)) + 8 * δ * P) := by
      have h1 : volume ((Ioc 0 (2 * δ) ∪ Ioc (P - 2 * δ) P) ×ˢ E) ≤
          ENNReal.ofReal (4 * δ * (2 * (hi - lo))) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hE_vol]
        have hu : volume (Ioc 0 (2 * δ) ∪ Ioc (P - 2 * δ) P) ≤ ENNReal.ofReal (4 * δ) := by
          calc _ ≤ volume (Ioc 0 (2 * δ)) + volume (Ioc (P - 2 * δ) P) := measure_union_le _ _
            _ = ENNReal.ofReal (2 * δ - 0) + ENNReal.ofReal (P - (P - 2 * δ)) := by
                rw [Real.volume_Ioc, Real.volume_Ioc]
            _ = ENNReal.ofReal (4 * δ) := by
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
        calc _ ≤ ENNReal.ofReal (4 * δ) * ENNReal.ofReal (2 * (hi - lo)) := by gcongr
          _ = ENNReal.ofReal (4 * δ * (2 * (hi - lo))) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      have h2 : volume (Ioc 0 P ×ˢ (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪
            Icc lo (lo + 2 * δ) ∪ Icc (hi - 2 * δ) hi)) ≤ ENNReal.ofReal (8 * δ * P) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
        have hu : volume (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪
            Icc lo (lo + 2 * δ) ∪ Icc (hi - 2 * δ) hi) ≤ ENNReal.ofReal (8 * δ) := by
          have ha := measure_union_le (μ := volume)
            (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪ Icc lo (lo + 2 * δ))
            (Icc (hi - 2 * δ) hi)
          have hb := measure_union_le (μ := volume)
            (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo)) (Icc lo (lo + 2 * δ))
          have hc := measure_union_le (μ := volume)
            (Icc (-hi) (-hi + 2 * δ)) (Icc (-lo - 2 * δ) (-lo))
          calc _ ≤ volume (Icc (-hi) (-hi + 2 * δ)) + volume (Icc (-lo - 2 * δ) (-lo)) +
                volume (Icc lo (lo + 2 * δ)) + volume (Icc (hi - 2 * δ) hi) :=
                ha.trans (add_le_add_left (hb.trans (add_le_add_left hc _)) _)
            _ = ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) +
                ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) := by
                simp only [Real.volume_Icc]; ring_nf
            _ = ENNReal.ofReal (8 * δ) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
        calc _ ≤ ENNReal.ofReal P * ENNReal.ofReal (8 * δ) := by gcongr
          _ = ENNReal.ofReal (8 * δ * P) := by rw [← ENNReal.ofReal_mul hP.le]; congr 1; ring
      calc volume (S \ S_in) ≤ volume (((Ioc 0 (2 * δ) ∪ Ioc (P - 2 * δ) P) ×ˢ E) ∪
              (Ioc 0 P ×ˢ (Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪
                Icc lo (lo + 2 * δ) ∪ Icc (hi - 2 * δ) hi))) := measure_mono hsub_union
        _ ≤ _ + _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (4 * δ * (2 * (hi - lo))) + ENNReal.ofReal (8 * δ * P) := add_le_add h1 h2
        _ = ENNReal.ofReal (4 * δ * (2 * (hi - lo)) + 8 * δ * P) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    calc (volume (S \ S_in)).toReal
        ≤ (ENNReal.ofReal (4 * δ * (2 * (hi - lo)) + 8 * δ * P)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      _ = 4 * δ * (2 * (hi - lo)) + 8 * δ * P := ENNReal.toReal_ofReal (by positivity)
  -- Step 1: Truncated function `fδ := S_in.indicator f` on `ℝ²`
  let fδ : ℝ × ℝ → ℝ := S_in.indicator f
  have hfδ_bdd : ∀ a, |fδ a| ≤ M := fun a => by
    dsimp only [fδ]; by_cases ha : a ∈ S_in
    · rw [indicator_of_mem ha]; exact hf_bdd a
    · rw [indicator_of_notMem ha, abs_zero]; exact hM
  have hfδ_err : ∫ a, (f a - fδ a) ^ 2 ∂μ ≤ (ε / 3) ^ 2 := by
    have hpt : ∀ a ∈ S, (f a - fδ a) ^ 2 ≤ (S \ S_in).indicator (fun _ => M ^ 2) a := fun a ha => by
      by_cases ha' : a ∈ S_in
      · have hnot : a ∉ S \ S_in := fun h => h.2 ha'
        rw [indicator_of_notMem hnot]; dsimp only [fδ]; rw [indicator_of_mem ha', sub_self]; norm_num
      · have hmem : a ∈ S \ S_in := ⟨ha, ha'⟩
        rw [indicator_of_mem hmem]; dsimp only [fδ]; rw [indicator_of_notMem ha', sub_zero]
        nlinarith [hf_bdd a, sq_abs (f a), abs_nonneg (f a)]
    have hmeas_lhs : AEStronglyMeasurable (fun a => (f a - fδ a) ^ 2) μ :=
      (hf_meas.sub (hf_meas.indicator hSin_meas)).pow 2
    have hint_lhs : Integrable (fun a => (f a - fδ a) ^ 2) μ := by
      refine (integrable_const ((2 * M) ^ 2)).mono' hmeas_lhs (Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : |f a - fδ a| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hf_bdd a, hfδ_bdd a])
      nlinarith [sq_abs (f a - fδ a), abs_nonneg (f a - fδ a)]
    have hint_rhs : Integrable ((S \ S_in).indicator (fun _ => M ^ 2)) μ :=
      (integrable_const (M ^ 2)).indicator (hS_meas.diff hSin_meas)
    have hmono : ∫ a, (f a - fδ a) ^ 2 ∂μ ≤ ∫ a, (S \ S_in).indicator (fun _ => M ^ 2) a ∂μ := by
      rw [hμ_eq] at hint_lhs hint_rhs ⊢
      exact setIntegral_mono_on hint_lhs hint_rhs hS_meas hpt
    have hrhs_eq : ∫ a, (S \ S_in).indicator (fun _ => M ^ 2) a ∂μ =
        (volume (S \ S_in)).toReal * M ^ 2 := by
      rw [hμ_eq, setIntegral_indicator (hS_meas.diff hSin_meas), inter_eq_right.2 sdiff_subset,
        setIntegral_const, Measure.real_def, smul_eq_mul]
    have hδ_le : δ ≤ (ε / 3) ^ 2 / (max (M ^ 2) 1 * (4 * (2 * (hi - lo)) + 8 * P) + 1) :=
      min_le_right _ _
    have hden_pos : 0 < max (M ^ 2) 1 * (4 * (2 * (hi - lo)) + 8 * P) + 1 := by positivity
    have hδ_mul : δ * (max (M ^ 2) 1 * (4 * (2 * (hi - lo)) + 8 * P) + 1) ≤ (ε / 3) ^ 2 :=
      (le_div_iff₀ hden_pos).1 hδ_le
    calc ∫ a, (f a - fδ a) ^ 2 ∂μ
        ≤ (volume (S \ S_in)).toReal * M ^ 2 := hmono.trans_eq hrhs_eq
      _ ≤ (4 * δ * (2 * (hi - lo)) + 8 * δ * P) * max (M ^ 2) 1 :=
          mul_le_mul hdiff_vol (le_max_left _ _) (sq_nonneg M) (by positivity)
      _ ≤ δ * (max (M ^ 2) 1 * (4 * (2 * (hi - lo)) + 8 * P) + 1) := by nlinarith [hδ_pos]
      _ ≤ (ε / 3) ^ 2 := hδ_mul
  -- Step 2: Approximate `fδ` in `L²(ℝ²)` by a continuous compactly-supported function `h`
  -- with `|h| ≤ M` and support in `[3δ/2, P - 3δ/2] × E_mid`.
  have hfδ_memLp_vol : MemLp fδ 2 (volume : Measure (ℝ × ℝ)) := by
    have hf_meas_S : AEStronglyMeasurable f (volume.restrict S) := by
      change AEStronglyMeasurable f μ at hf_meas
      rwa [hμ_eq] at hf_meas
    have hmeas_vol : AEStronglyMeasurable fδ volume :=
      (aestronglyMeasurable_indicator_iff hSin_meas).2
        (hf_meas_S.mono_measure (Measure.restrict_mono hSin_sub le_rfl))
    have hsq_int : Integrable (fun a => fδ a ^ 2) volume := by
      have heq : (fun a => fδ a ^ 2) = S_in.indicator (fun a => f a ^ 2) := by
        ext a; dsimp only [fδ]; by_cases ha : a ∈ S_in <;> simp [ha]
      rw [heq, integrable_indicator_iff hSin_meas]
      have hfin : volume S_in ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hSin_sub) (by rw [hS_vol]; exact ENNReal.ofReal_lt_top)).ne
      refine (integrableOn_const (hs := hfin) (C := M ^ 2)).mono'
        ((hf_meas_S.mono_measure (Measure.restrict_mono hSin_sub le_rfl)).pow 2)
        (Eventually.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [hf_bdd a, sq_abs (f a), abs_nonneg (f a)]
    exact (memLp_two_iff_integrable_sq hmeas_vol).2 hsq_int
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨h0, _, hh0_dist, hh0_cont, hh0_memLp⟩ :=
    hfδ_memLp_vol.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3_ne
  -- Cut off `h0` to `[3δ/2, P - 3δ/2] × ([-hi + 3δ/2, -lo - 3δ/2] ∪ [lo + 3δ/2, hi - 3δ/2])` and clamp to `[-M, M]`
  let ramp : ℝ → ℝ → ℝ → ℝ := fun α β t =>
    max 0 (min 1 (min ((t - (α + 3 * δ / 2)) / (δ / 2)) (((β - 3 * δ / 2) - t) / (δ / 2))))
  let χx : ℝ → ℝ := ramp 0 P
  let χy : ℝ → ℝ := fun y => max (ramp (-hi) (-lo) y) (ramp lo hi y)
  let h : ℝ × ℝ → ℝ := fun a => χx a.1 * χy a.2 * max (-M) (min M (h0 a))
  have hramp_cont : ∀ α β, Continuous (ramp α β) := fun α β => by dsimp [ramp]; fun_prop
  have hramp_01 : ∀ α β t, 0 ≤ ramp α β t ∧ ramp α β t ≤ 1 := fun α β t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hramp_one : ∀ α β t, t ∈ Icc (α + 2 * δ) (β - 2 * δ) → ramp α β t = 1 := fun α β t ht => by
    have h1 : 1 ≤ (t - (α + 3 * δ / 2)) / (δ / 2) := by
      rw [one_le_div (by positivity)]; linarith [ht.1]
    have h2 : 1 ≤ ((β - 3 * δ / 2) - t) / (δ / 2) := by
      rw [one_le_div (by positivity)]; linarith [ht.2]
    dsimp only [ramp]
    rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hramp_zero : ∀ α β t, (t ≤ α + 3 * δ / 2 ∨ β - 3 * δ / 2 ≤ t) → ramp α β t = 0 := fun α β t ht => by
    dsimp only [ramp]
    rcases ht with h1 | h2
    · have : (t - (α + 3 * δ / 2)) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans this))
    · have : ((β - 3 * δ / 2) - t) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans this))
  have hh_cont : Continuous h := by
    have h1 : Continuous χx := hramp_cont 0 P
    have h2 : Continuous χy := (hramp_cont (-hi) (-lo)).max (hramp_cont lo hi)
    exact ((h1.comp continuous_fst).mul (h2.comp continuous_snd)).mul
      (continuous_const.max (continuous_const.min hh0_cont))
  have hχx_01 : ∀ x, 0 ≤ χx x ∧ χx x ≤ 1 := hramp_01 0 P
  have hχy_01 : ∀ y, 0 ≤ χy y ∧ χy y ≤ 1 := fun y =>
    ⟨le_trans (hramp_01 (-hi) (-lo) y).1 (le_max_left _ _),
     max_le (hramp_01 (-hi) (-lo) y).2 (hramp_01 lo hi y).2⟩
  have hh_bdd : ∀ a, |h a| ≤ M := fun a => by
    have hcl : |max (-M) (min M (h0 a))| ≤ M := abs_le.2
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hχle : 0 ≤ χx a.1 * χy a.2 ∧ χx a.1 * χy a.2 ≤ 1 :=
      ⟨mul_nonneg (hχx_01 a.1).1 (hχy_01 a.2).1,
       by nlinarith [hχx_01 a.1, hχy_01 a.2]⟩
    dsimp only [h]; rw [abs_mul, abs_of_nonneg hχle.1]
    calc (χx a.1 * χy a.2) * |max (-M) (min M (h0 a))|
        ≤ 1 * M := mul_le_mul hχle.2 hcl (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hh_zero_x : ∀ a : ℝ × ℝ, (a.1 ≤ 3 * δ / 2 ∨ P - 3 * δ / 2 ≤ a.1) → h a = 0 := fun a ha => by
    have : χx a.1 = 0 := hramp_zero 0 P a.1 (by rcases ha with h1 | h2 <;> [left; right] <;> linarith)
    simp [h, this]
  have hh_zero_y : ∀ a : ℝ × ℝ, (|a.2| ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ |a.2|) → h a = 0 := fun a ha => by
    have h1 : ramp (-hi) (-lo) a.2 = 0 := hramp_zero (-hi) (-lo) a.2 (by
      rcases ha with hsm | hbg
      · right; linarith [(abs_le.1 hsm).1]
      · rcases le_total 0 a.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hbg; right; linarith
        · rw [abs_of_nonpos h0] at hbg; left; linarith)
    have h2 : ramp lo hi a.2 = 0 := hramp_zero lo hi a.2 (by
      rcases ha with hsm | hbg
      · left; linarith [(abs_le.1 hsm).2]
      · rcases le_total 0 a.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hbg; right; linarith
        · rw [abs_of_nonpos h0] at hbg; left; linarith)
    simp [h, χy, h1, h2]
  have hh_comp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 P ×ˢ Icc (-hi) hi)) fun a ha => ?_
    rw [Function.mem_support] at ha
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra hlt; push Not at hlt; exact ha (hh_zero_x a (Or.inl (by linarith)))
    · by_contra hlt; push Not at hlt; exact ha (hh_zero_x a (Or.inr (by linarith)))
    · by_contra hlt; push Not at hlt
      exact ha (hh_zero_y a (Or.inr (by rw [abs_of_neg (by linarith)]; linarith)))
    · by_contra hlt; push Not at hlt
      exact ha (hh_zero_y a (Or.inr (by rw [abs_of_pos (by linarith)]; linarith)))
  have hh_err : ∫ a, (fδ a - h a) ^ 2 ∂μ ≤ (ε / 3) ^ 2 := by
    have hdiff_memLp : MemLp (fδ - h0) 2 (volume : Measure (ℝ × ℝ)) := hfδ_memLp_vol.sub hh0_memLp
    have hdiff_sq_int : Integrable (fun a => (fδ a - h0 a) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hdiff_memLp.aestronglyMeasurable).1 hdiff_memLp
    have hvol_le : ∫ a, (fδ a - h0 a) ^ 2 ≤ (ε / 3) ^ 2 := by
      have h1 : eLpNorm (fδ - h0) 2 volume ^ 2 ≤ ENNReal.ofReal (ε / 3) ^ 2 :=
        pow_le_pow_left hh0_dist 2
      have h2 : eLpNorm (fδ - h0) 2 volume ^ 2 = ∫⁻ a, ENNReal.ofReal ((fδ a - h0 a) ^ 2) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hdiff_memLp.aestronglyMeasurable]
        unfold eLpNorm'
        have hpow : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        refine lintegral_congr fun a => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [h2, ← ENNReal.ofReal_pow (by positivity),
        ← ofReal_integral_eq_lintegral_ofReal hdiff_sq_int (Eventually.of_forall fun _ => sq_nonneg _)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h1
    have hpt : ∀ a, (fδ a - h a) ^ 2 ≤ (fδ a - h0 a) ^ 2 := fun a => by
      have hcl_le : ∀ x y : ℝ, |x| ≤ M → |x - max (-M) (min M y)| ≤ |x - y| := fun x y hx => by
        rcases le_total y (-M) with h1 | h1
        · rw [min_eq_right (by linarith), max_eq_left h1]
          rw [abs_of_nonneg (by linarith [(abs_le.1 hx).1]), abs_of_nonneg (by linarith [(abs_le.1 hx).1])]
          linarith
        · rcases le_total y M with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1]
          · rw [min_eq_left h2, max_eq_right (by linarith)]
            rw [abs_of_nonpos (by linarith [(abs_le.1 hx).2]), abs_of_nonpos (by linarith [(abs_le.1 hx).2])]
            linarith
      by_cases ha : a ∈ S_in
      · have hχx1 : χx a.1 = 1 := hramp_one 0 P a.1 (by simpa using ha.1)
        have hχy1 : χy a.2 = 1 := by
          dsimp only [χy]
          rcases ha.2 with hneg | hpos
          · have h1 := hramp_one (-hi) (-lo) a.2 hneg
            exact le_antisymm (max_le (hramp_01 _ _ _).2 (hramp_01 _ _ _).2) (h1 ▸ le_max_left _ _)
          · have h2 := hramp_one lo hi a.2 hpos
            exact le_antisymm (max_le (hramp_01 _ _ _).2 (hramp_01 _ _ _).2) (h2 ▸ le_max_right _ _)
        have hha : h a = max (-M) (min M (h0 a)) := by simp [h, hχx1, hχy1]
        rw [hha]
        have := hcl_le (fδ a) (h0 a) (hfδ_bdd a)
        nlinarith [sq_abs (fδ a - max (-M) (min M (h0 a))), sq_abs (fδ a - h0 a),
          abs_nonneg (fδ a - max (-M) (min M (h0 a))), abs_nonneg (fδ a - h0 a)]
      · have hf0 : fδ a = 0 := indicator_of_notMem ha f
        rw [hf0, zero_sub, zero_sub, neg_sq, neg_sq]
        have hχle : 0 ≤ χx a.1 * χy a.2 ∧ χx a.1 * χy a.2 ≤ 1 :=
          ⟨mul_nonneg (hχx_01 a.1).1 (hχy_01 a.2).1,
           by nlinarith [hχx_01 a.1, hχy_01 a.2]⟩
        have hcl0 : |max (-M) (min M (h0 a))| ≤ |h0 a| := by
          simpa using hcl_le 0 (h0 a) (by simp [hM])
        have hhle : |h a| ≤ |h0 a| := by
          dsimp only [h]; rw [abs_mul, abs_of_nonneg hχle.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχle.2).trans hcl0
        nlinarith [sq_abs (h a), sq_abs (h0 a), abs_nonneg (h a), abs_nonneg (h0 a)]
    have hint_lhs : IntegrableOn (fun a => (fδ a - h a) ^ 2) S volume :=
      hdiff_sq_int.integrableOn.mono'
        (((hfδ_memLp_vol.aestronglyMeasurable.sub hh_cont.aestronglyMeasurable).pow 2).restrict)
        (Eventually.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt a)
    rw [hμ_eq]
    calc ∫ a in S, (fδ a - h a) ^ 2
        ≤ ∫ a in S, (fδ a - h0 a) ^ 2 :=
          setIntegral_mono_on hint_lhs hdiff_sq_int.integrableOn hS_meas (fun a _ => hpt a)
      _ ≤ ∫ a, (fδ a - h0 a) ^ 2 := setIntegral_le_integral hdiff_sq_int (Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ (ε / 3) ^ 2 := hvol_le
  -- Step 3: Convolve `h` with a small normalized smooth bump on `ℝ²`, then `P`-periodize in `x`!
  have hh_uc : UniformContinuous h := hh_comp.uniformContinuous_of_continuous hh_cont
  let η : ℝ := ε / (3 * √vol0)
  have hη_pos : 0 < η := by positivity
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.uniformContinuous_iff.1 hh_uc η hη_pos
  let r : ℝ := min (r0 / 2) (δ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt_r0 : r < r0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_lt_halfδ : r < δ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  let φ : ℝ × ℝ → ℝ := b.normed volume
  let g : ℝ × ℝ → ℝ := convolution φ h (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg_smooth : ContDiff ℝ ∞ g :=
    b.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hh_cont.locallyIntegrable
  have hφ_int1 : ∫ t, φ t = 1 := b.integral_normed
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t => b.nonneg_normed t
  have hφ_int : Integrable φ volume := b.integrable_normed
  have hφ_supp : ∀ t : ℝ × ℝ, r ≤ ‖t‖ → φ t = 0 := fun t ht => by
    have hnot : t ∉ Metric.ball (0 : ℝ × ℝ) b.rOut := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact ht
    dsimp [φ, ContDiffBump.normed]
    have hb0 : b t = 0 := by by_contra hne; exact hnot (b.support_eq.subset hne)
    simp [hb0]
  have hg_bdd : ∀ a : ℝ × ℝ, |g a| ≤ M := fun a => by
    change |∫ t, φ t * h (a - t)| ≤ M
    have h1 := norm_integral_le_integral_norm (f := fun t => φ t * h (a - t)) (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hpt : ∀ t, ‖φ t * h (a - t)‖ ≤ φ t * M := fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t)]
      exact mul_le_mul_of_nonneg_left (hh_bdd (a - t)) (hφ_nn t)
    have hint_n : Integrable (fun t => ‖φ t * h (a - t)‖) volume :=
      (hφ_int.mul_const M).mono'
        ((hφ_int.aestronglyMeasurable.mul
          (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).norm)
        (Eventually.of_forall fun t => by rw [norm_norm]; exact hpt t)
    calc |∫ t, φ t * h (a - t)|
        ≤ ∫ t, φ t * M := h1.trans (integral_mono hint_n (hφ_int.mul_const M) hpt)
      _ = (∫ t, φ t) * M := integral_mul_const M φ
      _ = M := by rw [hφ_int1, one_mul]
  have hg_zero_x : ∀ a : ℝ × ℝ, (a.1 ≤ δ ∨ P - δ ≤ a.1) → g a = 0 := fun a ha => by
    change ∫ t, φ t * h (a - t) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : ‖t‖ < r
    · have ht1 : |t.1| < r := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_fst_le t) ht
      have h0 : h (a - t) = 0 := hh_zero_x (a - t) (by
        rcases ha with h1 | h2
        · left; change a.1 - t.1 ≤ 3 * δ / 2; linarith [(abs_lt.1 ht1).1]
        · right; change P - 3 * δ / 2 ≤ a.1 - t.1; linarith [(abs_lt.1 ht1).2])
      simp [h0]
    · push Not at ht; simp [hφ_supp t ht]
  have hg_zero_y : ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → g a = 0 := fun a ha => by
    change ∫ t, φ t * h (a - t) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : ‖t‖ < r
    · have ht2 : |t.2| < r := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_snd_le t) ht
      have h0 : h (a - t) = 0 := hh_zero_y (a - t) (by
        change |a.2 - t.2| ≤ lo + 3 * δ / 2 ∨ hi - 3 * δ / 2 ≤ |a.2 - t.2|
        rcases ha with h1 | h2
        · left; linarith [abs_sub a.2 t.2]
        · right; linarith [abs_sub_abs_le_abs_sub a.2 t.2])
      simp [h0]
    · push Not at ht; simp [hφ_supp t ht]
  have hg_close : ∀ a : ℝ × ℝ, |h a - g a| ≤ η := fun a => by
    have hha : h a = ∫ t, φ t * h a := by
      have h1 : ∫ t, φ t * h a = h a := by rw [integral_mul_const, hφ_int1, one_mul]
      exact h1.symm
    have hsub : h a - g a = ∫ t, φ t * (h a - h (a - t)) := by
      have hint1 : Integrable (fun t => φ t * h a) volume := hφ_int.mul_const (h a)
      have hint2 : Integrable (fun t => φ t * h (a - t)) volume :=
        (hφ_int.mul_const M).mono'
          (hφ_int.aestronglyMeasurable.mul
            (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t)]
            exact mul_le_mul_of_nonneg_left (hh_bdd (a - t)) (hφ_nn t))
      change h a - ∫ t, φ t * h (a - t) = _
      conv_lhs => rw [hha]
      rw [← integral_sub hint1 hint2]
      congr 1; ext t; ring
    rw [hsub]
    have h1 := norm_integral_le_integral_norm (f := fun t => φ t * (h a - h (a - t))) (μ := volume)
    rw [Real.norm_eq_abs] at h1
    have hpt : ∀ t, ‖φ t * (h a - h (a - t))‖ ≤ φ t * η := fun t => by
      by_cases ht : ‖t‖ < r
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn t)]
        have hdist : dist a (a - t) < r0 := by
          rw [dist_eq_norm, sub_sub_cancel]; exact lt_trans ht hr_lt_r0
        have hlt := hr0 hdist
        rw [Real.dist_eq] at hlt
        exact mul_le_mul_of_nonneg_left hlt.le (hφ_nn t)
      · push Not at ht; simp [hφ_supp t ht]
    have hint_n : Integrable (fun t => ‖φ t * (h a - h (a - t))‖) volume :=
      (hφ_int.mul_const η).mono'
        ((hφ_int.aestronglyMeasurable.mul
          (continuous_const.sub (hh_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).norm)
        (Eventually.of_forall fun t => by rw [norm_norm]; exact hpt t)
    calc |∫ t, φ t * (h a - h (a - t))|
        ≤ ∫ t, φ t * η := h1.trans (integral_mono hint_n (hφ_int.mul_const η) hpt)
      _ = (∫ t, φ t) * η := integral_mul_const η φ
      _ = η := by rw [hφ_int1, one_mul]
  -- Periodize `g` in `x` with period `P`: `ψ(x, y) := g(toIocMod hP 0 x, y)`
  let ψ : ℝ × ℝ → ℝ := fun a => g (toIocMod hP 0 a.1, a.2)
  have hψ_per : ∀ x y, ψ (x + P, y) = ψ (x, y) := fun x y => by
    dsimp only [ψ]; rw [toIocMod_add_right]
  have hψ_bdd : ∀ a, |ψ a| ≤ M := fun a => hg_bdd _
  have hψ_supp : ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → ψ a = 0 := fun a ha =>
    hg_zero_y (toIocMod hP 0 a.1, a.2) ha
  have hψ_eq_g : ∀ a ∈ S, ψ a = g a := fun a ha => by
    dsimp only [ψ]
    have hx : a.1 ∈ Ioc 0 (0 + P) := by simpa using ha.1
    rw [(toIocMod_eq_self hP).2 hx]
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    periodize_smooth_of_zero_near_ends hP hδ_pos hδ_P hg_smooth hg_zero_x
  -- Combine the three `ε/3` `L²` errors via `((a + b + c)^2 ≤ 3(a^2 + b^2 + c^2))` — wait:
  -- use `L²` Minkowski directly: `eLpNorm (f - ψ) 2 μ ≤ eLpNorm (f - fδ) + eLpNorm (fδ - h) + eLpNorm (h - ψ) ≤ ε`!
  have hg_err : ∫ a, (h a - ψ a) ^ 2 ∂μ ≤ (ε / 3) ^ 2 := by
    have hpt : ∀ a ∈ S, (h a - ψ a) ^ 2 ≤ η ^ 2 := fun a ha => by
      rw [hψ_eq_g a ha]
      have := hg_close a
      nlinarith [sq_abs (h a - g a), abs_nonneg (h a - g a)]
    have hint_l : IntegrableOn (fun a => (h a - ψ a) ^ 2) S volume :=
      (integrableOn_const (hs := by rw [hS_vol]; exact ENNReal.ofReal_ne_top) (C := η ^ 2)).mono'
        (((hh_cont.sub hψ_smooth.continuous).pow 2).aestronglyMeasurable.restrict)
        ((ae_restrict_iff' hS_meas).2 (Eventually.of_forall fun a ha => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt a ha))
    rw [hμ_eq]
    calc ∫ a in S, (h a - ψ a) ^ 2
        ≤ ∫ _ in S, η ^ 2 :=
          setIntegral_mono_on hint_l
            (integrableOn_const (hs := by rw [hS_vol]; exact ENNReal.ofReal_ne_top)) hS_meas hpt
      _ = (volume S).toReal * η ^ 2 := by rw [setIntegral_const, Measure.real_def, smul_eq_mul]
      _ = vol0 * η ^ 2 := by rw [hS_vol, ENNReal.toReal_ofReal hvol0.le]
      _ = (ε / 3) ^ 2 := by
          dsimp only [η]
          rw [div_pow, mul_pow, Real.sq_sqrt hvol0.le]
          field_simp [hvol0.ne']
  -- Combine via `eLpNorm_add_le`
  have heLp_le : ∀ {u : ℝ × ℝ → ℝ} {c : ℝ}, MemLp u 2 μ → 0 ≤ c →
      ∫ a, u a ^ 2 ∂μ ≤ c ^ 2 → eLpNorm u 2 μ ≤ ENNReal.ofReal c := by
    intro u c hu hc hint_u
    have hsq : Integrable (fun a => u a ^ 2) μ := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
    have h1 : eLpNorm u 2 μ ^ 2 ≤ ENNReal.ofReal c ^ 2 := by
      have h2 : eLpNorm u 2 μ ^ 2 = ENNReal.ofReal (∫ a, u a ^ 2 ∂μ) := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu.aestronglyMeasurable]
        unfold eLpNorm'
        have hpow : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
        refine lintegral_congr fun a => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [h2, ← ENNReal.ofReal_pow hc]
      exact ENNReal.ofReal_le_ofReal hint_u
    have hsq_rpow : (eLpNorm u 2 μ ^ 2) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal c ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow h1 (by positivity)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq_rpow
    norm_num at hsq_rpow
    exact hsq_rpow
  have hfδ_memLp_μ : MemLp fδ 2 μ :=
    MemLp.of_bound (hf_meas.indicator hSin_meas) M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hfδ_bdd a)
  have hh_memLp_μ : MemLp h 2 μ :=
    MemLp.of_bound hh_cont.aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hh_bdd a)
  have hψ_memLp_μ : MemLp ψ 2 μ :=
    MemLp.of_bound hψ_smooth.continuous.aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hψ_bdd a)
  have htot_eLp : eLpNorm (f - ψ) 2 μ ≤ ENNReal.ofReal ε := by
    have heq : f - ψ = (f - fδ) + ((fδ - h) + (h - ψ)) := by ext a; simp [Pi.sub_apply, Pi.add_apply]
    rw [heq]
    have h1 := eLpNorm_add_le (f := f - fδ) (g := (fδ - h) + (h - ψ)) (p := 2) (μ := μ) (by norm_num)
    have h2 := eLpNorm_add_le (f := fδ - h) (g := h - ψ) (p := 2) (μ := μ) (by norm_num)
    have ha := heLp_le (hf_memLp.sub hfδ_memLp_μ) (by positivity) hfδ_err
    have hb := heLp_le (hfδ_memLp_μ.sub hh_memLp_μ) (by positivity) hh_err
    have hc := heLp_le (hh_memLp_μ.sub hψ_memLp_μ) (by positivity) hg_err
    calc eLpNorm ((f - fδ) + ((fδ - h) + (h - ψ))) 2 μ
        ≤ eLpNorm (f - fδ) 2 μ + (eLpNorm (fδ - h) 2 μ + eLpNorm (h - ψ) 2 μ) :=
          h1.trans (add_le_add le_rfl h2)
      _ ≤ ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
          add_le_add ha (add_le_add hb hc)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have htot_sq : ∫ a, (f a - ψ a) ^ 2 ∂μ ≤ ε ^ 2 := by
    have hdiff := hf_memLp.sub hψ_memLp_μ
    have hsq : Integrable (fun a => (f a - ψ a) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).1 hdiff
    have h1 : eLpNorm (f - ψ) 2 μ ^ 2 ≤ ENNReal.ofReal ε ^ 2 := pow_le_pow_left htot_eLp 2
    have h2 : eLpNorm (f - ψ) 2 μ ^ 2 = ENNReal.ofReal (∫ a, (f a - ψ a) ^ 2 ∂μ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hdiff.aestronglyMeasurable]
      unfold eLpNorm'
      have hpow : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun a => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h2, ← ENNReal.ofReal_pow hε.le] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).1 h1
  exact ⟨ψ, hψ_smooth, hψ_per, ⟨δ, hδ_pos, hψ_supp⟩, hψ_bdd, htot_sq⟩

/-- Recover `MemLp q 2 μ` and `∫ q² ∂μ ≤ B²` from `Integrable q μ` and the weak `L²` duality
bound against smooth `P`-periodic cylinder test functions. -/
lemma L2_sq_le_of_test_bound {P lo hi B : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hB : 0 ≤ B) {q : ℝ × ℝ → ℝ}
    (hq_int : Integrable q
      ((volume.restrict (Ioc 0 P)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))))
    (hq_dual : ∀ ψ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ ψ →
      (∀ x y, ψ (x + P, y) = ψ (x, y)) →
      (∃ δ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δ ∨ hi - δ ≤ |a.2|) → ψ a = 0) →
      ∫ a, ψ a ^ 2 ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))) ≤ 1 →
      |∫ a, q a * ψ a ∂((volume.restrict (Ioc 0 P)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi)))| ≤ B) :
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))
    MemLp q 2 μ ∧ ∫ a, q a ^ 2 ∂μ ≤ B ^ 2 := by
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P)).prod (volume.restrict E)
  have hE_vol : volume E = ENNReal.ofReal (2 * (hi - lo)) := by
    have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) := by
      rw [Set.disjoint_iff]; intro y hy; linarith [hy.1.2, hy.2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hμ_univ : μ univ = ENNReal.ofReal (P * (2 * (hi - lo))) := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, hE_vol, ← ENNReal.ofReal_mul hP.le]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.ofReal_lt_top⟩
  -- For every `M > 0`, show `∫ (clamp M q)^2 ∂μ ≤ B^2`
  have htrunc_le : ∀ M : ℝ, 0 < M →
      let qM : ℝ × ℝ → ℝ := fun a => max (-M) (min M (q a))
      ∫ a, qM a ^ 2 ∂μ ≤ B ^ 2 := by
    intro M hM
    let qM : ℝ × ℝ → ℝ := fun a => max (-M) (min M (q a))
    have hqM_meas : AEStronglyMeasurable qM μ :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        hq_int.aestronglyMeasurable
    have hqM_bdd : ∀ a, |qM a| ≤ M := fun a => abs_le.2
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hqM_sq_int : Integrable (fun a => qM a ^ 2) μ :=
      (integrable_const (M ^ 2)).mono' (hqM_meas.pow 2) (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hqM_bdd a, sq_abs (qM a), abs_nonneg (qM a)])
    have hq_qM_int : Integrable (fun a => q a * qM a) μ :=
      (hq_int.norm.mul_const M).mono' (hq_int.aestronglyMeasurable.mul hqM_meas)
        (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hqM_bdd a) (abs_nonneg _))
    have hsq_le_mul : ∫ a, qM a ^ 2 ∂μ ≤ ∫ a, q a * qM a ∂μ := by
      refine integral_mono hqM_sq_int hq_qM_int fun a => ?_
      dsimp only [qM]
      rcases le_total (q a) (-M) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1]; nlinarith
      · rcases le_total (q a) M with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; nlinarith
        · rw [min_eq_left h2, max_eq_right (by linarith)]; nlinarith
    -- Show `|∫ q * qM ∂μ| ≤ B * √(∫ qM² ∂μ)` by approximating `qM` with test functions `ψ`!
    have hdual_qM : |∫ a, q a * qM a ∂μ| ≤ B * √(∫ a, qM a ^ 2 ∂μ) := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      have htail_lim : Tendsto (fun n : ℕ => ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ) atTop (𝓝 0) := by
        have h := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) a => max 0 (|q a| - (n : ℝ)))
          (f := fun _ => (0 : ℝ)) (bound := fun a => |q a|)
          (fun n => (continuous_const.max (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
            hq_int.aestronglyMeasurable.norm)
          hq_int.abs
          (fun n => Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (Eventually.of_forall fun a => by
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨N0, hN0⟩ := exists_nat_gt |q a|
            rw [Filter.EventuallyEq, Filter.eventually_atTop]
            refine ⟨N0, fun n hn => ?_⟩
            have hle : |q a| - (n : ℝ) ≤ 0 := by
              have : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            exact (max_eq_left hle).symm)
        simpa using h
      obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 htail_lim) (η / (3 * (2 * M + 1))) (by positivity)
      have htail_le : 2 * M * ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ ≤ η / 3 := by
        have hlt := hn n le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => le_max_left _ _)] at hlt
        calc 2 * M * ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ
            ≤ (2 * M + 1) * (η / (3 * (2 * M + 1))) :=
              mul_le_mul (by linarith) hlt.le (integral_nonneg fun _ => le_max_left _ _) (by positivity)
          _ = η / 3 := by field_simp [(by positivity : (0 : ℝ) < 2 * M + 1).ne']
      let vol0 : ℝ := P * (2 * (hi - lo))
      have hvol0 : 0 < vol0 := by dsimp only [vol0]; nlinarith
      let ε : ℝ := η / (3 * ((n : ℝ) * √vol0 + B + 1))
      have hε_pos : 0 < ε := by positivity
      obtain ⟨ψ, hψ_sm, hψ_per, hψ_supp, hψ_bdd, hψ_err⟩ :=
        exists_test_L2_approx_of_bdd hP hlo hlt hM.le hε_pos hqM_meas hqM_bdd
      have hψ_meas : AEStronglyMeasurable ψ μ := hψ_sm.continuous.aestronglyMeasurable
      have hψ_memLp : MemLp ψ 2 μ :=
        MemLp.of_bound hψ_meas M (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hψ_bdd a)
      have hqM_memLp : MemLp qM 2 μ :=
        MemLp.of_bound hqM_meas M (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hqM_bdd a)
      have hq_ψ_int : Integrable (fun a => q a * ψ a) μ :=
        (hq_int.norm.mul_const M).mono' (hq_int.aestronglyMeasurable.mul hψ_meas)
          (Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hψ_bdd a) (abs_nonneg _))
      -- Bound `|∫ q * ψ ∂μ| ≤ B * √(∫ ψ² ∂μ)` by normalizing `ψ`
      have hψ_sq_nn : 0 ≤ ∫ a, ψ a ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hdual_ψ : |∫ a, q a * ψ a ∂μ| ≤ B * √(∫ a, ψ a ^ 2 ∂μ) := by
        by_cases h0 : ∫ a, ψ a ^ 2 ∂μ = 0
        · have hψ_sq_int : Integrable (fun a => ψ a ^ 2) μ :=
            (memLp_two_iff_integrable_sq hψ_meas).1 hψ_memLp
          have hae0 : ∀ᵐ a ∂μ, ψ a = 0 := by
            filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hψ_sq_int).1 h0] with a ha
            exact sq_eq_zero_iff.1 ha
          have hint0 : ∫ a, q a * ψ a ∂μ = 0 :=
            integral_eq_zero_of_ae (hae0.mono fun a ha => by simp [ha])
          rw [hint0, abs_zero, h0, Real.sqrt_zero, mul_zero]
        · have hpos : 0 < ∫ a, ψ a ^ 2 ∂μ := lt_of_le_of_ne hψ_sq_nn (Ne.symm h0)
          let c : ℝ := (√(∫ a, ψ a ^ 2 ∂μ))⁻¹
          have hc_pos : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hpos)
          have hnorm_le : ∫ a, (c * ψ a) ^ 2 ∂μ ≤ 1 := by
            have heq : (fun a => (c * ψ a) ^ 2) = fun a => c ^ 2 * ψ a ^ 2 := by ext a; ring
            rw [heq, integral_const_mul]
            dsimp only [c]
            rw [inv_pow, Real.sq_sqrt hψ_sq_nn, inv_mul_cancel₀ hpos.ne']
          obtain ⟨δ, hδ, hsupp⟩ := hψ_supp
          have hbd := hq_dual (fun a => c * ψ a) (contDiff_const.mul hψ_sm)
            (fun x y => by simp [hψ_per x y]) ⟨δ, hδ, fun a ha => by simp [hsupp a ha]⟩ hnorm_le
          have hpull : ∫ a, q a * (c * ψ a) ∂μ = c * ∫ a, q a * ψ a ∂μ := by
            rw [← integral_const_mul]; congr 1; ext a; ring
          rw [hpull, abs_mul, abs_of_pos hc_pos] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg (∫ a, ψ a ^ 2 ∂μ))
          dsimp only [c] at hmul
          rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_mul, mul_comm] at hmul
      -- `√(∫ ψ² ∂μ) ≤ √(∫ qM² ∂μ) + ε` via `eLpNorm_add_le`
      have hrt_ψ : √(∫ a, ψ a ^ 2 ∂μ) ≤ √(∫ a, qM a ^ 2 ∂μ) + ε := by
        have hsq_eq : ∀ {u : ℝ × ℝ → ℝ}, MemLp u 2 μ →
            eLpNorm u 2 μ = ENNReal.ofReal (√(∫ a, u a ^ 2 ∂μ)) := by
          intro u hu
          have hsq := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
          have h2 : eLpNorm u 2 μ ^ 2 = ENNReal.ofReal (∫ a, u a ^ 2 ∂μ) := by
            rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu.aestronglyMeasurable]
            unfold eLpNorm'
            have hpow : (2 : ℝ≥0∞).toReal = 2 := by norm_num
            rw [hpow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
            rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
            refine lintegral_congr fun a => ?_
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
          have hrt : (eLpNorm u 2 μ ^ 2) ^ (1 / 2 : ℝ) = (ENNReal.ofReal (∫ a, u a ^ 2 ∂μ)) ^ (1 / 2 : ℝ) :=
            congrArg (· ^ (1 / 2 : ℝ)) h2
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hrt
          norm_num at hrt
          rw [hrt, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)]
        have htri : eLpNorm ψ 2 μ ≤ eLpNorm qM 2 μ + eLpNorm (qM - ψ) 2 μ := by
          have heq : ψ = qM + (-(qM - ψ)) := by ext a; simp
          have h1 := eLpNorm_add_le (f := qM) (g := -(qM - ψ)) (p := 2) (μ := μ) (by norm_num)
          rw [eLpNorm_neg] at h1
          simpa only [← heq] using h1
        rw [hsq_eq hψ_memLp, hsq_eq hqM_memLp, hsq_eq (hqM_memLp.sub hψ_memLp),
          ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at htri
        have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htri
        have hε_le : √(∫ a, (qM a - ψ a) ^ 2 ∂μ) ≤ ε :=
          (Real.sqrt_le_sqrt hψ_err).trans_eq (Real.sqrt_sq hε_pos.le)
        change √(∫ a, ψ a ^ 2 ∂μ) ≤ √(∫ a, qM a ^ 2 ∂μ) + √(∫ a, (qM a - ψ a) ^ 2 ∂μ) at hle
        linarith
      -- Bound `|∫ q * qM - ∫ q * ψ| ≤ n * √vol0 * ε + 2 * M * ∫ max 0 (|q| - n)`
      have hL1_diff : ∫ a, |qM a - ψ a| ∂μ ≤ √vol0 * ε := by
        have hdiff_sq : Integrable (fun a => (qM a - ψ a) ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hqM_meas.sub hψ_meas)).1 (hqM_memLp.sub hψ_memLp)
        have hdiff_abs : Integrable (fun a => |qM a - ψ a|) μ := (hqM_memLp.sub hψ_memLp).integrable one_le_two |>.abs
        -- Cauchy-Schwarz: `|qM - ψ| ≤ (ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * (qM - ψ)^2`
        have hpt : ∀ a, |qM a - ψ a| ≤ (ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * (qM a - ψ a) ^ 2 := fun a => by
          have hsq : 0 ≤ (√(ε / √vol0) - √(√vol0 / ε) * |qM a - ψ a|) ^ 2 := sq_nonneg _
          have hmul : √(ε / √vol0) * √(√vol0 / ε) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show (ε / √vol0) * (√vol0 / ε) = 1 by field_simp, Real.sqrt_one]
          have hexp : (√(ε / √vol0) - √(√vol0 / ε) * |qM a - ψ a|) ^ 2 =
              ε / √vol0 - 2 * |qM a - ψ a| + (√vol0 / ε) * (qM a - ψ a) ^ 2 := by
            calc _ = (√(ε / √vol0)) ^ 2 - 2 * (√(ε / √vol0) * √(√vol0 / ε)) * |qM a - ψ a| +
                  (√(√vol0 / ε)) ^ 2 * |qM a - ψ a| ^ 2 := by ring
              _ = ε / √vol0 - 2 * |qM a - ψ a| + (√vol0 / ε) * (qM a - ψ a) ^ 2 := by
                  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hmul, mul_one, sq_abs]
          have h1 : ε / √vol0 = 2 * (ε / (2 * √vol0)) := by ring
          have h2 : √vol0 / ε = 2 * (√vol0 / (2 * ε)) := by ring
          nlinarith
        calc ∫ a, |qM a - ψ a| ∂μ
            ≤ ∫ a, ((ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * (qM a - ψ a) ^ 2) ∂μ :=
              integral_mono hdiff_abs ((integrable_const _).add (hdiff_sq.const_mul _)) hpt
          _ = (μ univ).toReal * (ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * ∫ a, (qM a - ψ a) ^ 2 ∂μ := by
              rw [integral_add (integrable_const _) (hdiff_sq.const_mul _), integral_const,
                Measure.real_def, smul_eq_mul, integral_const_mul]
          _ = vol0 * (ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * ∫ a, (qM a - ψ a) ^ 2 ∂μ := by
              rw [hμ_univ, ENNReal.toReal_ofReal hvol0.le]
          _ ≤ vol0 * (ε / (2 * √vol0)) + (√vol0 / (2 * ε)) * ε ^ 2 := by gcongr
          _ = √vol0 * ε := by
              have hsq : √vol0 * √vol0 = vol0 := Real.mul_self_sqrt hvol0.le
              field_simp [hε_pos.ne', (Real.sqrt_pos.2 hvol0).ne']
              nlinarith
      have hdiff_dual : |∫ a, q a * qM a ∂μ - ∫ a, q a * ψ a ∂μ| ≤
          (n : ℝ) * (√vol0 * ε) + 2 * M * ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ := by
        rw [← integral_sub hq_qM_int hq_ψ_int]
        have h1 := norm_integral_le_integral_norm (f := fun a => q a * qM a - q a * ψ a) (μ := μ)
        rw [Real.norm_eq_abs] at h1
        have hpt : ∀ a, ‖q a * qM a - q a * ψ a‖ ≤
            (n : ℝ) * |qM a - ψ a| + 2 * M * max 0 (|q a| - (n : ℝ)) := fun a => by
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
          have hqle : |q a| ≤ (n : ℝ) + max 0 (|q a| - (n : ℝ)) := by
            linarith [le_max_right (0 : ℝ) (|q a| - (n : ℝ))]
          have hdle : |qM a - ψ a| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hqM_bdd a, hψ_bdd a])
          calc |q a| * |qM a - ψ a|
              ≤ ((n : ℝ) + max 0 (|q a| - (n : ℝ))) * |qM a - ψ a| :=
                mul_le_mul_of_nonneg_right hqle (abs_nonneg _)
            _ = (n : ℝ) * |qM a - ψ a| + max 0 (|q a| - (n : ℝ)) * |qM a - ψ a| := by ring
            _ ≤ (n : ℝ) * |qM a - ψ a| + max 0 (|q a| - (n : ℝ)) * (2 * M) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hdle (le_max_left _ _))
            _ = _ := by ring
        have htail_int : Integrable (fun a => max 0 (|q a| - (n : ℝ))) μ :=
          hq_int.abs.mono'
            ((continuous_const.max (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
              hq_int.aestronglyMeasurable.norm)
            (Eventually.of_forall fun a => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact max_le (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        have hdiff_abs : Integrable (fun a => |qM a - ψ a|) μ := ((hqM_memLp.sub hψ_memLp).integrable one_le_two).abs
        calc |∫ a, (q a * qM a - q a * ψ a) ∂μ|
            ≤ ∫ a, ((n : ℝ) * |qM a - ψ a| + 2 * M * max 0 (|q a| - (n : ℝ))) ∂μ :=
              h1.trans (integral_mono (hq_qM_int.sub hq_ψ_int).norm
                ((hdiff_abs.const_mul _).add (htail_int.const_mul _)) hpt)
          _ = (n : ℝ) * ∫ a, |qM a - ψ a| ∂μ + 2 * M * ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ := by
              rw [integral_add (hdiff_abs.const_mul _) (htail_int.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ (n : ℝ) * (√vol0 * ε) + 2 * M * ∫ a, max 0 (|q a| - (n : ℝ)) ∂μ := by gcongr
      have hε_bound : ((n : ℝ) * √vol0 + B) * ε ≤ η / 3 := by
        dsimp only [ε]
        have hden : 0 < (n : ℝ) * √vol0 + B + 1 := by positivity
        calc ((n : ℝ) * √vol0 + B) * (η / (3 * ((n : ℝ) * √vol0 + B + 1)))
            ≤ ((n : ℝ) * √vol0 + B + 1) * (η / (3 * ((n : ℝ) * √vol0 + B + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = η / 3 := by field_simp [hden.ne']
      have htri_tot : |∫ a, q a * qM a ∂μ| ≤
          |∫ a, q a * ψ a ∂μ| + |∫ a, q a * qM a ∂μ - ∫ a, q a * ψ a ∂μ| := by
        have := abs_add_le (∫ a, q a * ψ a ∂μ) (∫ a, q a * qM a ∂μ - ∫ a, q a * ψ a ∂μ)
        rwa [add_sub_cancel] at this
      have hBψ : |∫ a, q a * ψ a ∂μ| ≤ B * √(∫ a, qM a ^ 2 ∂μ) + B * ε := by
        calc |∫ a, q a * ψ a ∂μ| ≤ B * √(∫ a, ψ a ^ 2 ∂μ) := hdual_ψ
          _ ≤ B * (√(∫ a, qM a ^ 2 ∂μ) + ε) := mul_le_mul_of_nonneg_left hrt_ψ hB
          _ = _ := by ring
      linarith [hBψ, hdiff_dual, htail_le, hε_bound]
    have hI_nn : 0 ≤ ∫ a, qM a ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h1 : ∫ a, qM a ^ 2 ∂μ ≤ B * √(∫ a, qM a ^ 2 ∂μ) :=
      hsq_le_mul.trans ((le_abs_self _).trans hdual_qM)
    show ∫ a, qM a ^ 2 ∂μ ≤ B ^ 2
    by_cases h0 : ∫ a, qM a ^ 2 ∂μ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ∫ a, qM a ^ 2 ∂μ := lt_of_le_of_ne hI_nn (Ne.symm h0)
      have hrt : √(∫ a, qM a ^ 2 ∂μ) ≤ B := by
        have hsq' : √(∫ a, qM a ^ 2 ∂μ) * √(∫ a, qM a ^ 2 ∂μ) ≤ B * √(∫ a, qM a ^ 2 ∂μ) := by
          rwa [Real.mul_self_sqrt hI_nn]
        exact le_of_mul_le_mul_right hsq' (Real.sqrt_pos.2 hpos)
      calc ∫ a, qM a ^ 2 ∂μ = √(∫ a, qM a ^ 2 ∂μ) ^ 2 := (Real.sq_sqrt hI_nn).symm
        _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
  -- Monotone convergence as `M = n + 1 → ∞`
  have hlint : ∫⁻ a, ENNReal.ofReal (q a ^ 2) ∂μ ≤ ENNReal.ofReal (B ^ 2) := by
    let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n a =>
      ENNReal.ofReal (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a)) ^ 2)
    have hg_mono : Monotone g := by
      intro m n hmn a
      apply ENNReal.ofReal_le_ofReal
      have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have habs : |max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (q a))| ≤
          |max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))| := by
        rcases le_total (q a) (-((n : ℝ) + 1)) with hq1 | hq1
        · rw [min_eq_right (by linarith), max_eq_left (by linarith),
            min_eq_right (by linarith), max_eq_left hq1, abs_neg, abs_neg,
            abs_of_pos (by positivity), abs_of_pos (by positivity)]
          exact h1
        · rcases le_total (q a) (-((m : ℝ) + 1)) with hq2 | hq2
          · rw [min_eq_right (by linarith), max_eq_left hq2,
              min_eq_right (by linarith), max_eq_right hq1,
              abs_neg, abs_of_pos (by positivity), abs_of_nonpos (by linarith)]
            linarith
          · rcases le_total (q a) ((m : ℝ) + 1) with hq3 | hq3
            · rw [min_eq_right hq3, max_eq_right hq2,
                min_eq_right (by linarith), max_eq_right hq1]
            · rcases le_total (q a) ((n : ℝ) + 1) with hq4 | hq4
              · rw [min_eq_left hq3, max_eq_right (by linarith),
                  min_eq_right hq4, max_eq_right hq1,
                  abs_of_pos (by positivity), abs_of_pos (by linarith)]
                exact hq3
              · rw [min_eq_left hq3, max_eq_right (by linarith),
                  min_eq_left hq4, max_eq_right (by linarith),
                  abs_of_pos (by positivity), abs_of_pos (by positivity)]
                exact h1
      nlinarith [sq_abs (max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (q a))),
        sq_abs (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))),
        abs_nonneg (max (-((m : ℝ) + 1)) (min ((m : ℝ) + 1) (q a))),
        abs_nonneg (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a)))]
    have hg_sup : (fun a => ⨆ n, g n a) = fun a => ENNReal.ofReal (q a ^ 2) := by
      ext a
      refine le_antisymm (iSup_le fun n => ?_) ?_
      · apply ENNReal.ofReal_le_ofReal
        have habs : |max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))| ≤ |q a| := by
          rcases le_total (q a) (-((n : ℝ) + 1)) with h1 | h1
          · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg,
              abs_of_pos (by positivity), abs_of_nonpos (by linarith)]; linarith
          · rcases le_total (q a) ((n : ℝ) + 1) with h2 | h2
            · rw [min_eq_right h2, max_eq_right h1]
            · rw [min_eq_left h2, max_eq_right (by linarith),
                abs_of_pos (by positivity), abs_of_pos (by linarith)]; exact h2
        nlinarith [sq_abs (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))), sq_abs (q a),
          abs_nonneg (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))), abs_nonneg (q a)]
      · obtain ⟨n, hn⟩ := exists_nat_gt |q a|
        refine le_iSup_of_le n ?_
        have hlo' : -((n : ℝ) + 1) ≤ q a := by linarith [(abs_le.1 hn.le).1]
        have hhi' : q a ≤ (n : ℝ) + 1 := by linarith [(abs_le.1 hn.le).2]
        dsimp only [g]; rw [min_eq_right hhi', max_eq_right hlo']
    have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n =>
      (((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        hq_int.aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal
    rw [← hg_sup, lintegral_iSup' hg_meas (Filter.Eventually.of_forall fun a => fun m n hmn => hg_mono hmn a)]
    refine iSup_le fun n => ?_
    have hM_pos : 0 < (n : ℝ) + 1 := by positivity
    have hle := htrunc_le ((n : ℝ) + 1) hM_pos
    have hsq_int : Integrable (fun a => max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a)) ^ 2) μ :=
      (integrable_const (((n : ℝ) + 1) ^ 2)).mono'
        (((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
          hq_int.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hbdd : |max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))| ≤ (n : ℝ) + 1 :=
            abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
          nlinarith [sq_abs (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a))),
            abs_nonneg (max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (q a)))])
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hsq_int : Integrable (fun a => q a ^ 2) μ := by
    refine ⟨(hq_int.aestronglyMeasurable.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hq_int.aestronglyMeasurable).2 hsq_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1 hlint

/-! ### Section 2: Elementary `L¹` envelope for `Gcut_Z - Gcut_0` -/

/-- Symmetric `L¹` envelope for the difference kernel `Gcut(u, v + ΔZ) - Gcut(u, v)`. -/
def kEnv (lo u v : ℝ) : ℝ :=
  if |u| ≤ 1 then (1 / √(u ^ 2 + v ^ 2) + 1 / (u ^ 2 + lo ^ 2)) else 1 / |u| ^ 3

lemma kEnv_nonneg (lo u v : ℝ) : 0 ≤ kEnv lo u v := by
  unfold kEnv; split_ifs <;> positivity

lemma kEnv_measurable (lo : ℝ) : Measurable (fun p : ℝ × ℝ => kEnv lo p.1 p.2) := by
  unfold kEnv
  refine Measurable.ite (measurableSet_Iic.preimage (continuous_abs.comp continuous_fst).measurable) ?_ ?_
  · have h1 : Measurable (fun p : ℝ × ℝ => (1 : ℝ) / √(p.1 ^ 2 + p.2 ^ 2)) :=
      measurable_const.div (Real.continuous_sqrt.measurable.comp
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable)
    have h2 : Measurable (fun p : ℝ × ℝ => (1 : ℝ) / (p.1 ^ 2 + lo ^ 2)) :=
      measurable_const.div ((continuous_fst.pow 2).add continuous_const).measurable
    exact h1.add h2
  · exact measurable_const.div ((continuous_abs.comp continuous_fst).pow 3).measurable

/-- Elementary algebraic identity `1 / r₁ - 1 / r₀ = (r₀² - r₁²) / (r₁ * r₀ * (r₀ + r₁))`. -/
private lemma inv_sub_inv_eq_sq_sub {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    1 / r₁ - 1 / r₀ = (r₀ ^ 2 - r₁ ^ 2) / (r₁ * r₀ * (r₀ + r₁)) := by
  have hsum : r₀ + r₁ ≠ 0 := by linarith
  field_simp [hr₀.ne', hr₁.ne', hsum]
  ring

private lemma abs_inv_sqrt_sub_opp {lo R δ u v ΔZ : ℝ}
    (hlo : 0 < lo) (hR1 : 1 ≤ R) (hδ0 : 0 ≤ δ) (hδ_lo : δ ≤ lo / 2)
    (hΔ_bdd : |ΔZ| ≤ 2 * δ) (hv_ge : 2 * lo ≤ |v|) :
    let r₀ : ℝ := √(u ^ 2 + v ^ 2)
    let r₁ : ℝ := √(u ^ 2 + (v + ΔZ) ^ 2)
    |1 / r₁ - 1 / r₀| ≤ (6 * R) * δ * (1 / r₀ + 1 / (u ^ 2 + lo ^ 2)) := by
  intro r₀ r₁
  have hvΔ_ge : lo ≤ |v + ΔZ| := by
    have := abs_sub_abs_le_abs_sub v (-ΔZ)
    rw [sub_neg_eq_add, abs_neg] at this; linarith
  have hlo_le_v : lo ≤ |v| := by linarith
  have hr₁_ge : √(u ^ 2 + lo ^ 2) ≤ r₁ := Real.sqrt_le_sqrt (by
    have hsq : lo ^ 2 ≤ (v + ΔZ) ^ 2 := by
      rw [← sq_abs (v + ΔZ)]; exact pow_le_pow_left₀ hlo.le hvΔ_ge 2
    exact add_le_add le_rfl hsq)
  have hr₀_ge : √(u ^ 2 + lo ^ 2) ≤ r₀ := Real.sqrt_le_sqrt (by
    have hsq : lo ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ hlo.le hlo_le_v 2
    exact add_le_add le_rfl hsq)
  have hsq_pos : 0 < u ^ 2 + lo ^ 2 := by positivity
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (Real.sqrt_pos.2 hsq_pos) hr₀_ge
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (Real.sqrt_pos.2 hsq_pos) hr₁_ge
  have hv_le_r₀ : |v| ≤ r₀ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hrat : 1 / r₁ - 1 / r₀ = -(ΔZ * (2 * v + ΔZ)) / (r₁ * r₀ * (r₀ + r₁)) := by
    rw [inv_sub_inv_eq_sq_sub hr₀_pos hr₁_pos, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    congr 1; ring
  rw [hrat, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
  have h2v : |2 * v + ΔZ| ≤ 3 * r₀ := by
    have h2v_abs : |2 * v| = 2 * |v| := by rw [abs_mul, abs_of_pos two_pos]
    have := abs_add_le (2 * v) ΔZ
    rw [h2v_abs] at this
    linarith [hv_le_r₀, hv_ge, hΔ_bdd, hδ_lo]
  have hden_ge : r₀ * (u ^ 2 + lo ^ 2) ≤ r₁ * r₀ * (r₀ + r₁) := by
    have h1 : u ^ 2 + lo ^ 2 ≤ r₁ * (r₀ + r₁) := by
      have hsq' : u ^ 2 + lo ^ 2 = √(u ^ 2 + lo ^ 2) * √(u ^ 2 + lo ^ 2) :=
        (Real.mul_self_sqrt hsq_pos.le).symm
      rw [hsq']
      have h2 : √(u ^ 2 + lo ^ 2) ≤ r₀ + r₁ := by linarith
      exact mul_le_mul hr₁_ge h2 (Real.sqrt_nonneg _) hr₁_pos.le
    nlinarith [hr₀_pos]
  have hle1 : |ΔZ| * |2 * v + ΔZ| / (r₁ * r₀ * (r₀ + r₁)) ≤ 6 * δ * (1 / (u ^ 2 + lo ^ 2)) := by
    rw [div_le_iff₀ (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
    have hnum : |ΔZ| * |2 * v + ΔZ| ≤ 6 * δ * r₀ := by
      calc |ΔZ| * |2 * v + ΔZ| ≤ (2 * δ) * (3 * r₀) :=
            mul_le_mul hΔ_bdd h2v (abs_nonneg _) (by positivity)
        _ = 6 * δ * r₀ := by ring
    have h2 : 6 * δ * r₀ = 6 * δ * (1 / (u ^ 2 + lo ^ 2)) * (r₀ * (u ^ 2 + lo ^ 2)) := by
      field_simp [hsq_pos.ne']
    exact hnum.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hden_ge (by positivity))
  calc |ΔZ| * |2 * v + ΔZ| / (r₁ * r₀ * (r₀ + r₁))
      ≤ 6 * δ * (1 / (u ^ 2 + lo ^ 2)) := hle1
    _ ≤ (6 * R) * δ * (1 / (u ^ 2 + lo ^ 2)) := by
        have : 6 * δ ≤ 6 * R * δ := by nlinarith [hR1, hδ0]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ ≤ (6 * R) * δ * (1 / r₀ + 1 / (u ^ 2 + lo ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

private lemma abs_inv_sqrt_sub_same {R δ u v ΔZ : ℝ}
    (hR1 : 1 ≤ R) (hδ0 : 0 ≤ δ) (hδ_8 : δ ≤ 1 / 8)
    (hr₀_pos : 0 < √(u ^ 2 + v ^ 2))
    (hΔ : |ΔZ| ≤ δ * √(u ^ 2 + v ^ 2))
    (hr_diff : |√(u ^ 2 + (v + ΔZ) ^ 2) - √(u ^ 2 + v ^ 2)| ≤ |ΔZ|) :
    let r₀ : ℝ := √(u ^ 2 + v ^ 2)
    let r₁ : ℝ := √(u ^ 2 + (v + ΔZ) ^ 2)
    |1 / r₁ - 1 / r₀| ≤ (6 * R) * δ * (1 / r₀) := by
  intro r₀ r₁
  have hv_le_r₀ : |v| ≤ r₀ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hr₁_ge : r₀ / 2 ≤ r₁ := by nlinarith [(abs_le.1 hr_diff).1, hΔ, hδ_8, hr₀_pos]
  have hr₁_pos : 0 < r₁ := by linarith
  have hrat : 1 / r₁ - 1 / r₀ = -(ΔZ * (2 * v + ΔZ)) / (r₁ * r₀ * (r₀ + r₁)) := by
    rw [inv_sub_inv_eq_sq_sub hr₀_pos hr₁_pos, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    congr 1; ring
  rw [hrat, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
  have h2v : |2 * v + ΔZ| ≤ 3 * r₀ := by
    have h2v_abs : |2 * v| = 2 * |v| := by rw [abs_mul, abs_of_pos two_pos]
    have := abs_add_le (2 * v) ΔZ
    rw [h2v_abs] at this
    nlinarith [hv_le_r₀, hΔ, hδ_8]
  have hle1 : |ΔZ| * |2 * v + ΔZ| / (r₁ * r₀ * (r₀ + r₁)) ≤ 6 * δ * (1 / r₀) := by
    rw [div_le_iff₀ (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
    have hnum : |ΔZ| * |2 * v + ΔZ| ≤ 3 * δ * r₀ ^ 2 := by
      calc |ΔZ| * |2 * v + ΔZ| ≤ (δ * r₀) * (3 * r₀) :=
            mul_le_mul hΔ h2v (abs_nonneg _) (by positivity)
        _ = 3 * δ * r₀ ^ 2 := by ring
    have hrhs : 6 * δ * (1 / r₀) * (r₁ * r₀ * (r₀ + r₁)) = 6 * δ * (r₁ * (r₀ + r₁)) := by
      have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
      field_simp [hr₀_ne]
    rw [hrhs]
    have hr_prod : r₀ ^ 2 / 2 ≤ r₁ * (r₀ + r₁) := by nlinarith [hr₁_ge, hr₀_pos]
    nlinarith
  calc |ΔZ| * |2 * v + ΔZ| / (r₁ * r₀ * (r₀ + r₁))
      ≤ 6 * δ * (1 / r₀) := hle1
    _ ≤ (6 * R) * δ * (1 / r₀) := by
        have : 6 * δ ≤ 6 * R * δ := by nlinarith [hR1, hδ0]
        exact mul_le_mul_of_nonneg_right this (by positivity)

private lemma abs_inv_sqrt_sub_large {R δ u v ΔZ : ℝ}
    (hR1 : 1 ≤ R) (hδ0 : 0 ≤ δ) (hu1 : 1 < |u|)
    (hΔ_bdd : |ΔZ| ≤ 2 * δ) (h2v : |2 * v + ΔZ| ≤ 6 * R) :
    let r₀ : ℝ := √(u ^ 2 + v ^ 2)
    let r₁ : ℝ := √(u ^ 2 + (v + ΔZ) ^ 2)
    |1 / r₁ - 1 / r₀| ≤ (6 * R) * δ * (1 / |u| ^ 3) := by
  intro r₀ r₁
  have hu_pos : 0 < |u| := by linarith
  have hu_le_r₀ : |u| ≤ r₀ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have hr₁_ge : |u| ≤ r₁ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (v + ΔZ)])
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hu_pos hu_le_r₀
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hu_pos hr₁_ge
  have hrat : 1 / r₁ - 1 / r₀ = -(ΔZ * (2 * v + ΔZ)) / (r₁ * r₀ * (r₀ + r₁)) := by
    rw [inv_sub_inv_eq_sq_sub hr₀_pos hr₁_pos, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    congr 1; ring
  rw [hrat, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
  have hden_ge : 2 * |u| ^ 3 ≤ r₁ * r₀ * (r₀ + r₁) := by
    have hprod : |u| ^ 2 ≤ r₁ * r₀ := by
      rw [sq]; exact mul_le_mul hr₁_ge hu_le_r₀ hu_pos.le hr₁_pos.le
    have hsum : 2 * |u| ≤ r₀ + r₁ := by linarith
    calc 2 * |u| ^ 3 = |u| ^ 2 * (2 * |u|) := by ring
      _ ≤ (r₁ * r₀) * (r₀ + r₁) := mul_le_mul hprod hsum (by positivity) (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < r₁ * r₀ * (r₀ + r₁))]
  have hnum : |ΔZ| * |2 * v + ΔZ| ≤ 12 * R * δ := by
    calc |ΔZ| * |2 * v + ΔZ| ≤ (2 * δ) * (6 * R) :=
          mul_le_mul hΔ_bdd h2v (abs_nonneg _) (by positivity)
      _ = 12 * R * δ := by ring
  have hrhs : 12 * R * δ = (6 * R) * δ * (1 / |u| ^ 3) * (2 * |u| ^ 3) := by
    field_simp [(pow_pos hu_pos 3).ne']; ring
  exact hnum.trans (by rw [hrhs]; exact mul_le_mul_of_nonneg_left hden_ge (by positivity))

/-- Elementary algebraic kernel difference bound (no MVT needed — pure rationalization!):
`|Gcut ϱ d (u, y - y' + ΔZ) - Gcut ϱ d (u, y - y')| ≤ C_k * δ * kEnv lo u (y - y')`. -/
lemma abs_Gcut_sub_le (ϱ : GevreyBump) {lo hi d δ u y y' ΔZ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi)
    (hd : max 1 (4 * max 1 (hi + lo / 2) + 1) ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ min (lo / 2) (1 / 8))
    (hy : y ∈ Icc (-hi) (-lo) ∪ Icc lo hi) (hy' : y' ∈ Icc (-hi) (-lo) ∪ Icc lo hi)
    (hΔ_bdd : |ΔZ| ≤ 2 * δ)
    (hΔ_same : (y ∈ Icc (-hi) (-lo) ∧ y' ∈ Icc (-hi) (-lo) ∨ y ∈ Icc lo hi ∧ y' ∈ Icc lo hi) →
      |ΔZ| ≤ δ * √(u ^ 2 + (y - y') ^ 2)) :
    let R : ℝ := max 1 (hi + lo / 2)
    |Gcut ϱ d (u, y - y' + ΔZ) - Gcut ϱ d (u, y - y')| ≤
      (2 * π)⁻¹ * (6 * R) * δ * kEnv lo u (y - y') := by
  intro R
  have hR1 : 1 ≤ R := le_max_left _ _
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hd)
  have hd4R : 4 * R + 1 ≤ d := le_trans (le_max_right _ _) hd
  have hy_le : |y| ≤ hi := by
    rcases hy with h | h <;> rw [abs_le] <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hy'_le : |y'| ≤ hi := by
    rcases hy' with h | h <;> rw [abs_le] <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have hδ_lo : δ ≤ lo / 2 := le_trans hδ (min_le_left _ _)
  have hδ_8 : δ ≤ 1 / 8 := le_trans hδ (min_le_right _ _)
  have hϱ1 : ϱ.toFun ((y - y' + ΔZ) / d) = 1 := by
    apply ϱ.one
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have htri : |y - y' + ΔZ| ≤ |y| + |y'| + |ΔZ| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hR2 : hi + lo / 2 ≤ R := le_max_right _ _
    linarith
  have hϱ0 : ϱ.toFun ((y - y') / d) = 1 := by
    apply ϱ.one
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have htri : |y - y'| ≤ |y| + |y'| := abs_sub _ _
    have hR2 : hi + lo / 2 ≤ R := le_max_right _ _
    linarith
  have hGrew : Gcut ϱ d (u, y - y' + ΔZ) - Gcut ϱ d (u, y - y') =
      (2 * π)⁻¹ * ϱ.toFun (u / d) *
        (1 / √(u ^ 2 + (y - y' + ΔZ) ^ 2) - 1 / √(u ^ 2 + (y - y') ^ 2)) := by
    simp only [Gcut, hϱ1, hϱ0, mul_one]; ring
  rw [hGrew, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
    abs_of_nonneg (ϱ.range _).1]
  have hϱu1 : ϱ.toFun (u / d) ≤ 1 := (ϱ.range _).2
  set v : ℝ := y - y'
  set r₀ : ℝ := √(u ^ 2 + v ^ 2)
  set r₁ : ℝ := √(u ^ 2 + (v + ΔZ) ^ 2)
  suffices hcore : |1 / r₁ - 1 / r₀| ≤ (6 * R) * δ * kEnv lo u v by
    calc (2 * π)⁻¹ * ϱ.toFun (u / d) * |1 / r₁ - 1 / r₀|
        ≤ (2 * π)⁻¹ * 1 * ((6 * R) * δ * kEnv lo u v) := by gcongr
      _ = (2 * π)⁻¹ * (6 * R) * δ * kEnv lo u v := by ring
  by_cases hr₀ : r₀ = 0
  · have huv0 : u = 0 ∧ v = 0 := by
      have hsq0 : u ^ 2 + v ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 hr₀
      exact ⟨by nlinarith [sq_nonneg u, sq_nonneg v], by nlinarith [sq_nonneg u, sq_nonneg v]⟩
    have hsame : y ∈ Icc (-hi) (-lo) ∧ y' ∈ Icc (-hi) (-lo) ∨ y ∈ Icc lo hi ∧ y' ∈ Icc lo hi := by
      have hy_eq : y = y' := sub_eq_zero.1 huv0.2
      rw [hy_eq]; rcases hy' with h | h <;> [exact Or.inl ⟨h, h⟩; exact Or.inr ⟨h, h⟩]
    have hΔ0 : ΔZ = 0 := by
      have h := hΔ_same hsame
      rw [hr₀, mul_zero] at h
      exact abs_nonpos_iff.1 h
    have hr₁ : r₁ = 0 := by simp [r₁, huv0.1, huv0.2, hΔ0]
    rw [hr₀, hr₁, div_zero, sub_self, abs_zero]
    have := kEnv_nonneg lo u v; positivity
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr₀)
  have hr_diff : |r₁ - r₀| ≤ |ΔZ| := by
    have hsq : (r₁ - r₀) ^ 2 ≤ ΔZ ^ 2 := by
      have h1 : r₁ ^ 2 = u ^ 2 + (v + ΔZ) ^ 2 := Real.sq_sqrt (by positivity)
      have h0 : r₀ ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : u ^ 2 + v * (v + ΔZ) ≤ r₀ * r₁ := by
        have hcs2 : (u ^ 2 + v * (v + ΔZ)) ^ 2 ≤ (r₀ * r₁) ^ 2 := by
          rw [mul_pow, h0, h1]; nlinarith [sq_nonneg (u * (v + ΔZ) - u * v)]
        have hr_nn : 0 ≤ r₀ * r₁ := mul_nonneg hr₀_pos.le (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg (r₀ * r₁ - (u ^ 2 + v * (v + ΔZ)))]
      nlinarith
    have habs_sq : |r₁ - r₀| ^ 2 ≤ |ΔZ| ^ 2 := by rwa [sq_abs, sq_abs]
    nlinarith [abs_nonneg (r₁ - r₀), abs_nonneg ΔZ]
  unfold kEnv
  by_cases hu1 : |u| ≤ 1
  · rw [ite_eq_left_iff.2 (fun h => absurd hu1 h)]
    by_cases hsame : y ∈ Icc (-hi) (-lo) ∧ y' ∈ Icc (-hi) (-lo) ∨ y ∈ Icc lo hi ∧ y' ∈ Icc lo hi
    · exact (abs_inv_sqrt_sub_same hR1 hδ0 hδ_8 hr₀_pos (hΔ_same hsame) hr_diff).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    · have hv_ge : 2 * lo ≤ |v| := by
        rcases hy with h1 | h1 <;> rcases hy' with h2 | h2
        · exact absurd (Or.inl ⟨h1, h2⟩) hsame
        · rw [abs_of_neg (by linarith [h1.2, h2.1])]; linarith [h1.2, h2.1]
        · rw [abs_of_pos (by linarith [h1.1, h2.2])]; linarith [h1.1, h2.2]
        · exact absurd (Or.inr ⟨h1, h2⟩) hsame
      exact abs_inv_sqrt_sub_opp hlo hR1 hδ0 hδ_lo hΔ_bdd hv_ge
  · rw [ite_eq_right_iff.2 (fun h => absurd h hu1)]
    push Not at hu1
    have h2v : |2 * v + ΔZ| ≤ 6 * R := by
      have hR2 : hi + lo / 2 ≤ R := le_max_right _ _
      have h2v_abs : |2 * v| = 2 * |v| := by rw [abs_mul, abs_of_pos two_pos]
      have h1 := abs_add_le (2 * v) ΔZ
      rw [h2v_abs] at h1
      have h2 : |v| ≤ 2 * hi := (abs_sub y y').trans (by linarith)
      linarith
    exact abs_inv_sqrt_sub_large hR1 hδ0 hu1 hΔ_bdd h2v

/-- Uniform `L¹` bound for `kEnv lo u (y - y')` over `u ∈ ℝ` and `y' ∈ E`, valid for every `y ∈ E`. -/
lemma lintegral_kEnv_le {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let Mk : ℝ := 16 * √(2 * hi) + 8 * hi / lo ^ 2 + 4 * hi
    0 ≤ Mk ∧ ∀ y ∈ E, ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤ ENNReal.ofReal Mk := by
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  let Mk : ℝ := 16 * √(2 * hi) + 8 * hi / lo ^ 2 + 4 * hi
  have hhi_pos : 0 < hi := hlo.trans hlt
  refine ⟨by positivity, fun y hy => ?_⟩
  have hE_sub : E ⊆ Icc (-hi) hi := fun t ht => by
    rcases ht with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hy_sub : |y| ≤ hi := abs_le.2 (hE_sub hy)
  -- First reduce `∫⁻ y' in E, f(y - y')` to `∫⁻ v in Icc (-2*hi) (2*hi), f v`
  have hinner_sub : ∀ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤
      ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) := fun u => by
    have h1 : ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤
        ∫⁻ y' in Icc (-hi) hi, ENNReal.ofReal (kEnv lo u (y - y')) :=
      lintegral_mono_set hE_sub
    have hshift : ∫⁻ y' in Icc (-hi) hi, ENNReal.ofReal (kEnv lo u (y - y')) =
        ∫⁻ v in Icc (y - hi) (y + hi), ENNReal.ofReal (kEnv lo u v) := by
      have h := lintegral_sub_left_eq_self (μ := volume)
        (fun v => (Icc (y - hi) (y + hi)).indicator (fun v => ENNReal.ofReal (kEnv lo u v)) v) y
      have hL : (∫⁻ y', (Icc (y - hi) (y + hi)).indicator (fun v => ENNReal.ofReal (kEnv lo u v)) (y - y')) =
          ∫⁻ y' in Icc (-hi) hi, ENNReal.ofReal (kEnv lo u (y - y')) := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun y' => ?_
        by_cases hm : y' ∈ Icc (-hi) hi
        · have hmem : y - y' ∈ Icc (y - hi) (y + hi) := ⟨by linarith [hm.2], by linarith [hm.1]⟩
          rw [indicator_of_mem hmem, indicator_of_mem hm]
        · have hnot : y - y' ∉ Icc (y - hi) (y + hi) := fun h => hm ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hnot, indicator_of_notMem hm]
      rw [← hL, h, lintegral_indicator measurableSet_Icc]
    have hsub2 : Icc (y - hi) (y + hi) ⊆ Icc (-(2 * hi)) (2 * hi) := fun v hv =>
      ⟨by linarith [hv.1, (abs_le.1 hy_sub).1], by linarith [hv.2, (abs_le.1 hy_sub).2]⟩
    exact h1.trans (hshift.le.trans (lintegral_mono_set hsub2))
  -- Split `u` into `Icc (-1) 1` and `(Icc (-1) 1)ᶜ`
  have hsplit_u : ∫⁻ u : ℝ, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) =
      (∫⁻ u in Icc (-1 : ℝ) 1, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v)) +
      (∫⁻ u in (Icc (-1 : ℝ) 1)ᶜ, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v)) := by
    rw [← lintegral_add_compl _ measurableSet_Icc]
  -- Helper: `∫⁻ t in Icc (-a) a, ENNReal.ofReal (|t| ^ (-1/2 : ℝ)) = ENNReal.ofReal (4 * √a)` for `a > 0`
  have hint_half : ∀ a : ℝ, 0 < a →
      ∫⁻ t in Icc (-a) a, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal (4 * √a) := fun a ha => by
    have hpos_int : ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal (2 * √a) := by
      have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 a :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hint_Ioc : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 a) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 hint1
      have hval : ∫ t in Ioc 0 a, t ^ (-(1 / 2 : ℝ)) = 2 * √a := by
        rw [← intervalIntegral.integral_of_le ha.le,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
        have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
        rw [h0, sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring
      rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht =>
          Real.rpow_nonneg ht.1.le _))]
    have hsplit : Icc (-a) a =ᵐ[volume] (Ioc (-a) 0 ∪ Ioc 0 a : Set ℝ) := by
      have h1 : (Icc (-a) a : Set ℝ) =ᵐ[volume] Ioc (-a) a := Ioc_ae_eq_Icc.symm
      have h2 : Ioc (-a) a = Ioc (-a) 0 ∪ Ioc 0 a := (Ioc_union_Ioc_eq_Ioc (by linarith) ha.le).symm
      rwa [h2] at h1
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    have hR : ∫⁻ t in Ioc 0 a, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal (2 * √a) := by
      rw [← hpos_int]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [abs_of_pos ht.1]
    have hL : ∫⁻ t in Ioc (-a) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal (2 * √a) := by
      have hneg := lintegral_neg_eq_self (μ := volume)
        (fun t => (Ioc 0 a).indicator (fun t => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) t)
      have heq1 : (∫⁻ t, (Ioc 0 a).indicator (fun t => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) (-t)) =
          ∫⁻ t in Ico (-a) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) := by
        rw [← lintegral_indicator measurableSet_Ico]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ Ico (-a) 0
        · have hmem : -t ∈ Ioc 0 a := ⟨by linarith [ht.2], by linarith [ht.1]⟩
          rw [indicator_of_mem hmem, indicator_of_mem ht, abs_of_neg ht.2]
        · have hnot : -t ∉ Ioc 0 a := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hnot, indicator_of_notMem ht]
      rw [setLIntegral_congr Ico_ae_eq_Ioc.symm, ← heq1, hneg, lintegral_indicator measurableSet_Ioc, hpos_int]
    rw [hL, hR, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- Piece 1: `|u| ≤ 1` (use `∀ᵐ u`, `∀ᵐ v` to avoid the null lines `u = 0` and `v = 0`)
  have hpiece1 : ∫⁻ u in Icc (-1 : ℝ) 1, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) ≤
      ENNReal.ofReal (16 * √(2 * hi) + 8 * hi / lo ^ 2) := by
    have hae0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp
    have hinner1 : ∀ᵐ u ∂(volume.restrict (Icc (-1 : ℝ) 1)),
        ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) ≤
        ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (4 * √(2 * hi)) +
        ENNReal.ofReal (4 * hi / lo ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae0] with u hu hu0
      have hu1 : |u| ≤ 1 := abs_le.2 hu
      have hu_pos : 0 < |u| := abs_pos.2 hu0
      have hpt_v : ∀ᵐ v ∂(volume.restrict (Icc (-(2 * hi)) (2 * hi))),
          ENNReal.ofReal (kEnv lo u v) ≤
          ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (|v| ^ (-(1 / 2 : ℝ))) +
          ENNReal.ofReal (1 / lo ^ 2) := by
        filter_upwards [ae_restrict_of_ae hae0] with v hv0
        have hv_pos : 0 < |v| := abs_pos.2 hv0
        unfold kEnv; rw [ite_eq_left_iff.2 (fun h => absurd hu1 h),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hge : √|u| * √|v| ≤ √(u ^ 2 + v ^ 2) := by
            rw [← Real.sqrt_mul (abs_nonneg u)]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_abs u, sq_abs v, sq_nonneg (|u| - |v|)])
          have hrew : |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) = 1 / (√|u| * √|v|) := by
            rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
            field_simp [(Real.sqrt_pos.2 hu_pos).ne', (Real.sqrt_pos.2 hv_pos).ne']
          rw [hrew]
          exact one_div_le_one_div_of_le (by positivity) hge
        · apply ENNReal.ofReal_le_ofReal
          exact one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg u])
      have hmeas_v : Measurable (fun v : ℝ => ENNReal.ofReal (|v| ^ (-(1 / 2 : ℝ)))) :=
        (continuous_abs.measurable.pow_const _).ennreal_ofReal
      calc ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v)
          ≤ ∫⁻ v in Icc (-(2 * hi)) (2 * hi),
              (ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (|v| ^ (-(1 / 2 : ℝ))) +
                ENNReal.ofReal (1 / lo ^ 2)) := lintegral_mono_ae hpt_v
        _ = ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) *
              (∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (|v| ^ (-(1 / 2 : ℝ)))) +
              ENNReal.ofReal (1 / lo ^ 2) * volume (Icc (-(2 * hi)) (2 * hi)) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_v, setLIntegral_const]
        _ = ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (4 * √(2 * hi)) +
              ENNReal.ofReal (4 * hi / lo ^ 2) := by
            rw [hint_half (2 * hi) (by positivity), Real.volume_Icc]
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hmeas_u : Measurable (fun u : ℝ => ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ)))) :=
      (continuous_abs.measurable.pow_const _).ennreal_ofReal
    calc ∫⁻ u in Icc (-1 : ℝ) 1, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v)
        ≤ ∫⁻ u in Icc (-1 : ℝ) 1,
            (ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal (4 * √(2 * hi)) +
              ENNReal.ofReal (4 * hi / lo ^ 2)) := lintegral_mono_ae hinner1
      _ = (∫⁻ u in Icc (-1 : ℝ) 1, ENNReal.ofReal (|u| ^ (-(1 / 2 : ℝ)))) * ENNReal.ofReal (4 * √(2 * hi)) +
            ENNReal.ofReal (4 * hi / lo ^ 2) * volume (Icc (-1 : ℝ) 1) := by
          rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ hmeas_u, setLIntegral_const]
      _ = ENNReal.ofReal (4 * √1) * ENNReal.ofReal (4 * √(2 * hi)) +
            ENNReal.ofReal (4 * hi / lo ^ 2) * ENNReal.ofReal (1 - (-1)) := by
          rw [hint_half 1 zero_lt_one, Real.volume_Icc]
      _ = ENNReal.ofReal (16 * √(2 * hi) + 8 * hi / lo ^ 2) := by
          rw [Real.sqrt_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Piece 2: `|u| > 1`
  have hpiece2 : ∫⁻ u in (Icc (-1 : ℝ) 1)ᶜ, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) ≤
      ENNReal.ofReal (4 * hi) := by
    have hinner2 : ∀ u ∈ (Icc (-1 : ℝ) 1)ᶜ,
        ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) =
          ENNReal.ofReal (4 * hi) * ENNReal.ofReal (|u| ^ (-3 : ℤ)) := fun u hu => by
      have hu1 : ¬(|u| ≤ 1) := fun h => hu (abs_le.1 h)
      have heq : ∀ v, kEnv lo u v = |u| ^ (-3 : ℤ) := fun v => by
        unfold kEnv; rw [ite_eq_right_iff.2 (fun h => absurd h hu1), zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl,
          zpow_natCast, one_div]
      simp_rw [heq]
      rw [setLIntegral_const, Real.volume_Icc, mul_comm]
      congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Icc.compl hinner2, lintegral_const_mul _
      (by
        have heq : (fun u : ℝ => ENNReal.ofReal (|u| ^ (-3 : ℤ))) =
            fun u : ℝ => ENNReal.ofReal ((|u| ^ 3)⁻¹) := by
          ext u; rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
        rw [heq]
        exact ((continuous_abs.measurable.pow_const 3).inv).ennreal_ofReal)]
    -- `∫⁻_{|u| > 1} |u|^{-3} = 1`
    have hu_int : ∫⁻ u in (Icc (-1 : ℝ) 1)ᶜ, ENNReal.ofReal (|u| ^ (-3 : ℤ)) = ENNReal.ofReal 1 := by
      have hset : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1) ∪ Ioi 1 := by
        ext u; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
        constructor
        · intro h; by_contra hnot; push Not at hnot; exact h ⟨hnot.1, hnot.2⟩
        · intro h hm; rcases h with h | h <;> linarith [hm.1, hm.2]
      rw [hset, lintegral_union measurableSet_Ioi (by
        rw [Set.disjoint_iff]; intro u hu
        simp only [mem_inter_iff, mem_Iio, mem_Ioi] at hu; linarith [hu.1, hu.2])]
      have hR : ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (|u| ^ (-3 : ℤ)) = ENNReal.ofReal (1 / 2) := by
        have hpos_int : IntegrableOn (fun u : ℝ => u ^ (-3 : ℝ)) (Ioi 1) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        have hval : ∫ u in Ioi (1 : ℝ), u ^ (-3 : ℝ) = 1 / 2 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hpos_int
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
            Real.rpow_nonneg (by linarith [hu.out]) _))]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [abs_of_pos (by linarith [hu.out]), show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      have hL : ∫⁻ u in Iio (-1 : ℝ), ENNReal.ofReal (|u| ^ (-3 : ℤ)) = ENNReal.ofReal (1 / 2) := by
        have hneg := lintegral_neg_eq_self (μ := volume)
          (fun u => (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℤ))) u)
        have heq1 : (∫⁻ u, (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℤ))) (-u)) =
            ∫⁻ u in Iio (-1 : ℝ), ENNReal.ofReal (|u| ^ (-3 : ℤ)) := by
          rw [← lintegral_indicator measurableSet_Iio]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ Iio (-1 : ℝ)
          · have hmem : -u ∈ Ioi (1 : ℝ) := by simp [mem_Ioi, mem_Iio] at hu ⊢; linarith
            rw [indicator_of_mem hmem, indicator_of_mem hu, abs_neg]
          · have hnot : -u ∉ Ioi (1 : ℝ) := fun h => hu (by simp [mem_Ioi, mem_Iio] at h ⊢; linarith)
            rw [indicator_of_notMem hnot, indicator_of_notMem hu]
        rw [← heq1, hneg, lintegral_indicator measurableSet_Ioi, hR]
      rw [hL, hR, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [hu_int, ← ENNReal.ofReal_mul (by positivity), mul_one]
  calc ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y'))
      ≤ ∫⁻ u : ℝ, ∫⁻ v in Icc (-(2 * hi)) (2 * hi), ENNReal.ofReal (kEnv lo u v) :=
        lintegral_mono hinner_sub
    _ = _ + _ := hsplit_u
    _ ≤ ENNReal.ofReal (16 * √(2 * hi) + 8 * hi / lo ^ 2) + ENNReal.ofReal (4 * hi) :=
        add_le_add hpiece1 hpiece2
    _ = ENNReal.ofReal Mk := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### Section 3: Periodicity measurability and Tonelli integrability of `Tcut` -/

/-- A `P`-periodic function which is `AEStronglyMeasurable` on `Ioc 0 P × E` is
`AEStronglyMeasurable` on `ℝ × E`. -/
lemma aestronglyMeasurable_of_periodic {P : ℝ} (hP : 0 < P) {E : Set ℝ} {q : ℝ × ℝ → ℝ}
    (hq_per : ∀ x y, q (x + P, y) = q (x, y))
    (hq_meas : AEStronglyMeasurable q ((volume.restrict (Ioc 0 P)).prod (volume.restrict E))) :
    AEStronglyMeasurable q (volume.prod (volume.restrict E)) := by
  let μE : Measure ℝ := volume.restrict E
  have hcover : (univ : Set (ℝ × ℝ)) = ⋃ k : ℤ, Ioc ((k : ℝ) * P) (((k : ℝ) + 1) * P) ×ˢ univ := by
    ext ⟨x, y⟩
    simp only [mem_univ, mem_iUnion, mem_prod, mem_Ioc, and_true, true_iff]
    refine ⟨⌈x / P⌉ - 1, ?_, ?_⟩
    · have h2 : (⌈x / P⌉ : ℝ) - 1 < x / P := by
        have := Int.ceil_lt_add_one (x / P); linarith
      have h3 := (lt_div_iff₀ hP).1 h2
      push_cast; linarith
    · have h1 : x / P ≤ (⌈x / P⌉ : ℝ) := Int.le_ceil (x / P)
      have h3 := (div_le_iff₀ hP).1 h1
      push_cast; linarith
  rw [← Measure.restrict_univ (μ := volume.prod μE), hcover]
  refine aestronglyMeasurable_iUnion_iff.2 fun k => ?_
  have hper_neg : ∀ x y, q (x - (k : ℝ) * P, y) = q (x, y) := fun x y => by
    have h := (show Function.Periodic (fun t => q (t, y)) P from fun t => hq_per t y).int_mul (-k) x
    simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using h
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + (k : ℝ) * P, p.2)
  let Tinv : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - (k : ℝ) * P, p.2)
  have hT_meas : Measurable T := (measurable_fst.add measurable_const).prodMk measurable_snd
  have hTinv_meas : Measurable Tinv := (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hmap : Measure.map T ((volume.restrict (Ioc 0 P)).prod μE) =
      (volume.prod μE).restrict (Ioc ((k : ℝ) * P) (((k : ℝ) + 1) * P) ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    have h1 : Measure.map (Prod.map (fun x : ℝ => x + (k : ℝ) * P) id)
        ((volume.restrict (Ioc 0 P)).prod μE) =
        (Measure.map (fun x : ℝ => x + (k : ℝ) * P) (volume.restrict (Ioc 0 P))).prod
          (Measure.map id μE) :=
      (Measure.map_prod_map _ _ (measurable_id.add_const _) measurable_id).symm
    change Measure.map (Prod.map (fun x : ℝ => x + (k : ℝ) * P) id) _ = _
    rw [h1, Measure.map_id]
    congr 1
    have hmp : MeasurePreserving (fun x : ℝ => x + (k : ℝ) * P) volume volume :=
      measurePreserving_add_right volume ((k : ℝ) * P)
    have hpre : (fun x : ℝ => x + (k : ℝ) * P) ⁻¹' Ioc ((k : ℝ) * P) (((k : ℝ) + 1) * P) = Ioc 0 P := by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hres := hmp.restrict_preimage_emb (measurableEmbedding_addRight ((k : ℝ) * P))
      (Ioc ((k : ℝ) * P) (((k : ℝ) + 1) * P))
    rw [hpre] at hres
    exact hres.map_eq
  rw [← hmap]
  have hmp_inv : MeasurePreserving Tinv (Measure.map T ((volume.restrict (Ioc 0 P)).prod μE))
      ((volume.restrict (Ioc 0 P)).prod μE) := by
    refine ⟨hTinv_meas, ?_⟩
    rw [Measure.map_map hTinv_meas hT_meas]
    have hcomp : Tinv ∘ T = id := by ext ⟨x, y⟩ <;> simp [T, Tinv]
    rw [hcomp, Measure.map_id]
  have hcomp_q : q ∘ Tinv = q := by ext ⟨x, y⟩; exact hper_neg x y
  have hres := hq_meas.comp_quasiMeasurePreserving hmp_inv.quasiMeasurePreserving
  rwa [hcomp_q] at hres

/-- 1D vertical change-of-variables `lintegral` bound: for `y ↦ y + Z (x, y)` `1/2`-monotone on each
band of `E`, `∫⁻ y in E, ENNReal.ofReal (Gcut ϱ d (u, y + Z (x, y) - c)) ≤ 2 * ∫⁻ Y, ENNReal.ofReal (Gcut ϱ d (u, Y))`. -/
private lemma lintegral_Gcut_graph_vertical_le (ϱ : GevreyBump) {lo hi d u c : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (_hd : 0 < d)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)))
    (hZ_small : ∀ x, ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, |Z (x, y)| ≤ lo / 2)
    (hZ_mono : ∀ x,
      (∀ y ∈ Icc (-hi) (-lo), ∀ y' ∈ Icc (-hi) (-lo), y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))) ∧
      (∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi, y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))))
    (x : ℝ) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    ∫⁻ y in E, ENNReal.ofReal (Gcut ϱ d (u, y + Z (x, y) - c)) ≤
      2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y)) := by
  let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let g : ℝ → ℝ := fun y => y + Z (x, y) - c
  let g' : ℝ → ℝ := fun y => 1 + derivWithin (fun t => Z (x, t)) E y
  have hg_inj : InjOn g E := by
    intro y₁ hy₁ y₂ hy₂ heq
    rcases hy₁ with h1 | h1 <;> rcases hy₂ with h2 | h2
    · rcases le_total y₁ y₂ with hle | hle
      · have := (hZ_mono x).1 y₁ h1 y₂ h2 hle; dsimp only [g] at heq; linarith
      · have := (hZ_mono x).1 y₂ h2 y₁ h1 hle; dsimp only [g] at heq; linarith
    · have s1 := hZ_small x y₁ (Or.inl h1)
      have s2 := hZ_small x y₂ (Or.inr h2)
      dsimp only [g] at heq; linarith [(abs_le.1 s1).2, (abs_le.1 s2).1, h1.2, h2.1]
    · have s1 := hZ_small x y₁ (Or.inr h1)
      have s2 := hZ_small x y₂ (Or.inl h2)
      dsimp only [g] at heq; linarith [(abs_le.1 s1).1, (abs_le.1 s2).2, h1.1, h2.2]
    · rcases le_total y₁ y₂ with hle | hle
      · have := (hZ_mono x).2 y₁ h1 y₂ h2 hle; dsimp only [g] at heq; linarith
      · have := (hZ_mono x).2 y₂ h2 y₁ h1 hle; dsimp only [g] at heq; linarith
  have hg_deriv : ∀ y ∈ E, HasDerivWithinAt g (g' y) E y := fun y hy => by
    have hslice : DifferentiableWithinAt ℝ (fun t => Z (x, t)) E y :=
      (hZ_cd.differentiableOn (by simp) (x, y) ⟨trivial, hy⟩).comp y
        ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id) (fun t ht => ⟨trivial, ht⟩)
    exact ((hasDerivWithinAt_id y E).add hslice.hasDerivWithinAt).sub_const c
  have hg'_ge : ∀ y ∈ E, 1 / 2 ≤ g' y := fun y hy => by
    have hgd := hg_deriv y hy
    rcases hy with hneg | hpos
    · have hgd' : HasDerivWithinAt (fun t => g t - t / 2) (g' y - 1 / 2) (Icc (-hi) (-lo)) y :=
        (hgd.mono subset_union_left).sub ((hasDerivWithinAt_id y (Icc (-hi) (-lo))).div_const 2)
      have hmono : MonotoneOn (fun t => g t - t / 2) (Icc (-hi) (-lo)) := fun t ht t' ht' htt' => by
        have := (hZ_mono x).1 t ht t' ht' htt'; dsimp only [g]; linarith
      have hnn := hmono.derivWithin_nonneg (x := y)
      rw [hgd'.derivWithin (uniqueDiffOn_Icc (by linarith) y hneg)] at hnn; linarith
    · have hgd' : HasDerivWithinAt (fun t => g t - t / 2) (g' y - 1 / 2) (Icc lo hi) y :=
        (hgd.mono subset_union_right).sub ((hasDerivWithinAt_id y (Icc lo hi)).div_const 2)
      have hmono : MonotoneOn (fun t => g t - t / 2) (Icc lo hi) := fun t ht t' ht' htt' => by
        have := (hZ_mono x).2 t ht t' ht' htt'; dsimp only [g]; linarith
      have hnn := hmono.derivWithin_nonneg (x := y)
      rw [hgd'.derivWithin (uniqueDiffOn_Icc hlt y hpos)] at hnn; linarith
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hE_meas hg_deriv hg_inj
    (fun Y => ENNReal.ofReal (Gcut ϱ d (u, Y)))
  have hle_pt : ∀ y ∈ E, ENNReal.ofReal (Gcut ϱ d (u, g y)) ≤
      2 * (ENNReal.ofReal |g' y| * ENNReal.ofReal (Gcut ϱ d (u, g y))) := fun y hy => by
    have hg1 : (1 : ℝ) ≤ 2 * |g' y| := by
      have h1 := hg'_ge y hy
      rw [abs_of_pos (by linarith)]; linarith
    rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_left (NearPot.Gcut_nonneg ϱ d _) hg1
  calc ∫⁻ y in E, ENNReal.ofReal (Gcut ϱ d (u, g y))
      ≤ ∫⁻ y in E, 2 * (ENNReal.ofReal |g' y| * ENNReal.ofReal (Gcut ϱ d (u, g y))) :=
        setLIntegral_mono_ae' hE_meas (Eventually.of_forall hle_pt)
    _ = 2 * ∫⁻ y in E, ENNReal.ofReal |g' y| * ENNReal.ofReal (Gcut ϱ d (u, g y)) :=
        lintegral_const_mul' 2 _ (by norm_num)
    _ = 2 * ∫⁻ Y in g '' E, ENNReal.ofReal (Gcut ϱ d (u, Y)) := by rw [← hcov]
    _ ≤ 2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y)) := by
        gcongr; exact Measure.restrict_le_self

/-! ### Section 4: Schur's test for `Tcut Z q - Tcut 0 q` (`SQG.kernel_T_L2`) -/

private lemma ae_shift_eq_of_ae_prod {E : Set ℝ} {P_per : ℝ} {q qm : ℝ × ℝ → ℝ}
    (hqm_ae_ν : q =ᵐ[volume.prod (volume.restrict E)] qm) (u : ℝ) :
    ∀ᵐ y' ∂(volume.restrict E),
      ∀ᵐ x ∂(volume.restrict (Ioc 0 P_per)), qm (x - u, y') = q (x - u, y') := by
  have hsw : ∀ᵐ p ∂((volume.restrict E).prod (volume : Measure ℝ)), q (p.2, p.1) = qm (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := volume.restrict E) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae
      (p := fun z : ℝ × ℝ => q z = qm z) hqm_ae_ν
  have h1 : ∀ᵐ y' ∂(volume.restrict E), ∀ᵐ x' : ℝ ∂volume, q (x', y') = qm (x', y') :=
    Measure.ae_ae_of_ae_prod hsw
  filter_upwards [h1] with y' hy'
  have hsh : ∀ᵐ x : ℝ ∂volume, q (x - u, y') = qm (x - u, y') :=
    (measurePreserving_sub_right (volume : Measure ℝ) u).quasiMeasurePreserving.ae
      (p := fun x' : ℝ => q (x', y') = qm (x', y')) hy'
  exact (ae_restrict_of_ae hsh).mono fun x hx => hx.symm

private lemma kEnv_schur_step1 {lo hi P_per : ℝ}
    (hP : 0 < P_per)
    {q qm : ℝ × ℝ → ℝ}
    (hq_per : ∀ x y, q (x + P_per, y) = q (x, y))
    (hqm_ae_ν : q =ᵐ[volume.prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))] qm)
    (G : ℝ → ℝ)
    (hm_F : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (G (qm p)))) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P_per)).prod (volume.restrict E)
    (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E,
      ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (G (qm (a.1 - u, y')))) ∂μ) =
    ∫⁻ u : ℝ, ∫⁻ y' in E,
      (∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
        ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x, y'))) := by
  intro E μ
  let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
  have hqm_ae_x_per := ae_shift_eq_of_ae_prod (P_per := P_per) hqm_ae_ν
  have hm_in : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (kEnv lo ap.2.1 (ap.1.2 - ap.2.2)) * ENNReal.ofReal (G (qm (ap.1.1 - ap.2.1, ap.2.2)))) :=
    (((kEnv_measurable lo).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).ennreal_ofReal).mul
      (hm_F.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hA : (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (G (qm (a.1 - u, y')))) ∂μ) =
      ∫⁻ a, (∫⁻ uy',
        ENNReal.ofReal (kEnv lo uy'.1 (a.2 - uy'.2)) * ENNReal.ofReal (G (qm (a.1 - uy'.1, uy'.2))) ∂ν) ∂μ :=
    lintegral_congr fun a => (lintegral_prod _ (hm_in.comp ((measurable_const (a := a)).prodMk measurable_id)).aemeasurable).symm
  rw [hA, lintegral_lintegral_swap hm_in.aemeasurable, lintegral_prod _ (hm_in.lintegral_prod_left').aemeasurable]
  refine lintegral_congr fun u => ?_
  refine lintegral_congr_ae ((hqm_ae_x_per u).mono fun y' hy' => ?_)
  dsimp only
  have hm_x : AEMeasurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (kEnv lo u (x.2 - y')) * ENNReal.ofReal (G (qm (x.1 - u, y')))) μ :=
    (hm_in.comp (measurable_id.prodMk (measurable_const (a := (u, y'))))).aemeasurable
  rw [lintegral_prod_symm _ hm_x]
  have hfact : ∀ y : ℝ, (∫⁻ x in Ioc 0 P_per,
        ENNReal.ofReal (kEnv lo u (y - y')) * ENNReal.ofReal (G (qm (x - u, y')))) =
      ENNReal.ofReal (kEnv lo u (y - y')) * ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x, y'))) := fun y => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hcongr : (∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x - u, y')))) =
        ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x - u, y'))) :=
      lintegral_congr_ae (hy'.mono fun x hx => congrArg (fun t => ENNReal.ofReal (G t)) hx)
    rw [hcongr]
    exact setLIntegral_Ioc_periodic_sub hP (g := fun x => ENNReal.ofReal (G (q (x, y'))))
      (fun x => by dsimp only; rw [hq_per x y']) u
  simp_rw [hfact]
  exact lintegral_mul_const _ ((kEnv_measurable lo).comp ((measurable_const (a := u)).prodMk (measurable_id.sub (measurable_const (a := y'))))).ennreal_ofReal

private lemma kEnv_schur_lintegral {lo hi P_per : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hP : 0 < P_per)
    {q qm : ℝ × ℝ → ℝ}
    (hq_per : ∀ x y, q (x + P_per, y) = q (x, y))
    (hqm_ae_ν : q =ᵐ[volume.prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))] qm)
    (G : ℝ → ℝ)
    (hm_F : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (G (qm p)))) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P_per)).prod (volume.restrict E)
    let Mk : ℝ := 16 * √(2 * hi) + 8 * hi / lo ^ 2 + 4 * hi
    (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E,
      ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (G (qm (a.1 - u, y')))) ∂μ) ≤
    ENNReal.ofReal Mk * ∫⁻ a, ENNReal.ofReal (G (q a)) ∂μ := by
  intro E μ Mk
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
  have hkEnv_bd : ∀ y ∈ E, ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤ ENNReal.ofReal Mk :=
    (lintegral_kEnv_le hlo hlt).2
  have hμ_le_ν : μ ≤ ν := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hqm_ae_μ : q =ᵐ[μ] qm := ae_mono hμ_le_ν hqm_ae_ν
  rw [kEnv_schur_step1 hP hq_per hqm_ae_ν G hm_F]
  have hm_uy' : Measurable (fun uy' : ℝ × ℝ =>
      (∫⁻ y in E, ENNReal.ofReal (kEnv lo uy'.1 (y - uy'.2))) *
        ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, uy'.2)))) :=
    (((kEnv_measurable lo).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.sub (measurable_snd.comp measurable_fst)))).ennreal_ofReal.lintegral_prod_right').mul
      ((hm_F.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).lintegral_prod_right')
  have hq_ae_slice : ∀ᵐ y' ∂(volume.restrict E),
      ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x, y'))) =
      ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y'))) := by
    have hmp : MeasurePreserving Prod.swap ((volume.restrict E).prod (volume.restrict (Ioc 0 P_per))) μ :=
      Measure.measurePreserving_swap
    have hsw : ∀ᵐ p ∂((volume.restrict E).prod (volume.restrict (Ioc 0 P_per))), q (p.2, p.1) = qm (p.2, p.1) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hqm_ae_μ
    filter_upwards [Measure.ae_ae_of_ae_prod hsw] with y' hy'
    exact lintegral_congr_ae (hy'.mono fun x hx => by dsimp only; rw [hx])
  have hswap : (∫⁻ u : ℝ, ∫⁻ y' in E,
        (∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
          ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x, y')))) =
      ∫⁻ y' in E, (∫⁻ u : ℝ, ∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
        ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y'))) := by
    have hA : (∫⁻ u : ℝ, ∫⁻ y' in E,
          (∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
            ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (q (x, y')))) =
        ∫⁻ u : ℝ, ∫⁻ y' in E,
          (∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
            ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y'))) :=
      lintegral_congr fun u => lintegral_congr_ae (hq_ae_slice.mono fun y' hy' => by dsimp only; rw [hy'])
    rw [hA, lintegral_lintegral_swap hm_uy'.aemeasurable]
    refine lintegral_congr fun y' => ?_
    exact lintegral_mul_const _ (((kEnv_measurable lo).comp
      (measurable_fst.prodMk (measurable_snd.sub measurable_const))).ennreal_ofReal.lintegral_prod_right')
  rw [hswap]
  have hsym : ∀ y' ∈ E, ∫⁻ u : ℝ, ∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤ ENNReal.ofReal Mk := by
    intro y' hy'
    have hsym_eq : ∀ u y, kEnv lo u (y - y') = kEnv lo u (y' - y) := fun u y => by
      unfold kEnv; split_ifs
      · congr 2; congr 1; ring
      · rfl
    simp_rw [hsym_eq]
    exact hkEnv_bd y' hy'
  calc ∫⁻ y' in E, (∫⁻ u : ℝ, ∫⁻ y in E, ENNReal.ofReal (kEnv lo u (y - y'))) *
          ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y')))
      ≤ ∫⁻ y' in E, ENNReal.ofReal Mk * ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y'))) :=
        setLIntegral_mono_ae' hE_meas (Eventually.of_forall fun y' hy' => by
          gcongr; exact hsym y' hy')
    _ = ENNReal.ofReal Mk * ∫⁻ y' in E, ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal (G (qm (x, y'))) :=
        lintegral_const_mul _ ((hm_F.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right')
    _ = ENNReal.ofReal Mk * ∫⁻ a, ENNReal.ofReal (G (q a)) ∂μ := by
        congr 1
        rw [← lintegral_prod_symm _ hm_F.aemeasurable]
        exact lintegral_congr_ae (hqm_ae_μ.mono fun a ha => by dsimp only; rw [ha])

private lemma Tcut_tonelli_slice_le (ϱ : GevreyBump) {lo hi d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hd_pos : 0 < d)
    {qm W W0 : ℝ × ℝ → ℝ}
    (hqm_meas : Measurable qm)
    (hW0_meas : Measurable W0)
    (hW0_eq : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi → W0 p = W p)
    (hW_cd : ContDiffOn ℝ 1 W (univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)))
    (hW_small : ∀ x, ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, |W (x, y)| ≤ lo / 2)
    (hW_mono : ∀ x,
      (∀ y ∈ Icc (-hi) (-lo), ∀ y' ∈ Icc (-hi) (-lo), y ≤ y' → (y' - y) / 2 ≤ (y' + W (x, y')) - (y + W (x, y))) ∧
      (∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi, y ≤ y' → (y' - y) / 2 ≤ (y' + W (x, y')) - (y + W (x, y))))
    (x : ℝ) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    ∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
      ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|) ≤
    ∫⁻ u : ℝ, (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
      ∫⁻ y' in E, ENNReal.ofReal |qm (x - u, y')| := by
  intro E
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
  have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (Gcut ϱ d (p.2.1, p.1 - p.2.2 + W0 (x, p.1) - W0 (x - p.2.1, p.2.2)) * |qm (x - p.2.1, p.2.2)|)) :=
    (((NearPot.Gcut_measurable ϱ d).comp
      ((measurable_fst.comp measurable_snd).prodMk
        ((((measurable_fst.sub (measurable_snd.comp measurable_snd)).add
          (hW0_meas.comp (measurable_const.prodMk measurable_fst))).sub
          (hW0_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))))))).mul
      (continuous_abs.measurable.comp
        (hqm_meas.comp ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))))).ennreal_ofReal
  have hsw1 : (∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|)) =
      ∫⁻ u : ℝ, ∫⁻ y' in E, ∫⁻ y in E,
        ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|) := by
    have hA : (∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
          ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|)) =
        ∫⁻ y in E, (∫⁻ uy',
          ENNReal.ofReal (Gcut ϱ d (uy'.1, y - uy'.2 + W0 (x, y) - W0 (x - uy'.1, uy'.2)) * |qm (x - uy'.1, uy'.2)|) ∂ν) :=
      lintegral_congr fun y => (lintegral_prod _ (hm1.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    rw [hA, lintegral_lintegral_swap hm1.aemeasurable, lintegral_prod _ (hm1.lintegral_prod_left').aemeasurable]
  rw [hsw1]
  refine lintegral_mono fun u => ?_
  have hm_abs : Measurable (fun y' : ℝ => ENNReal.ofReal |qm (x - u, y')|) :=
    (continuous_abs.measurable.comp (hqm_meas.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  rw [← lintegral_const_mul _ hm_abs]
  refine setLIntegral_mono_ae' hE_meas (Eventually.of_forall fun y' hy' => ?_)
  have hfact : ∀ y ∈ E,
      ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|) =
      ENNReal.ofReal (Gcut ϱ d (u, y + W (x, y) - (y' + W (x - u, y')))) * ENNReal.ofReal |qm (x - u, y')| := fun y hy => by
    rw [hW0_eq (x, y) hy, hW0_eq (x - u, y') hy',
      ENNReal.ofReal_mul (NearPot.Gcut_nonneg ϱ d _)]
    congr 2; congr 1; congr 1; ring
  rw [setLIntegral_congr_fun hE_meas hfact, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact lintegral_Gcut_graph_vertical_le ϱ hlo hlt hd_pos hW_cd hW_small hW_mono x

private lemma Tcut_tonelli_lt_top (ϱ : GevreyBump) {lo hi P_per d : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hP : 0 < P_per) (hd_pos : 0 < d)
    {q qm W W0 : ℝ × ℝ → ℝ}
    (hq_per : ∀ x y, q (x + P_per, y) = q (x, y))
    (hq_int : Integrable q ((volume.restrict (Ioc 0 P_per)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))))
    (hqm_meas : Measurable qm)
    (hqm_ae_ν : q =ᵐ[volume.prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))] qm)
    (hW0_meas : Measurable W0)
    (hW0_eq : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-hi) (-lo) ∪ Icc lo hi → W0 p = W p)
    (hW_cd : ContDiffOn ℝ 1 W (univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)))
    (hW_small : ∀ x, ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, |W (x, y)| ≤ lo / 2)
    (hW_mono : ∀ x,
      (∀ y ∈ Icc (-hi) (-lo), ∀ y' ∈ Icc (-hi) (-lo), y ≤ y' → (y' - y) / 2 ≤ (y' + W (x, y')) - (y + W (x, y))) ∧
      (∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi, y ≤ y' → (y' - y) / 2 ≤ (y' + W (x, y')) - (y + W (x, y)))) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P_per)).prod (volume.restrict E)
    let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
    (∫⁻ a, (∫⁻ p, ENNReal.ofReal (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + W0 a - W0 p) * |qm p|) ∂ν) ∂μ) < ⊤ := by
  intro E μ ν
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hqm_ae_x_per := ae_shift_eq_of_ae_prod (P_per := P_per) hqm_ae_ν
  have hKW_meas : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (Gcut ϱ d (ap.1.1 - ap.2.1, ap.1.2 - ap.2.2 + W0 ap.1 - W0 ap.2) * |qm ap.2|)) :=
    (((NearPot.Gcut_measurable ϱ d).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).measurable.prodMk
        ((((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).measurable.add
          (hW0_meas.comp measurable_fst)).sub (hW0_meas.comp measurable_snd)))).mul
      (continuous_abs.measurable.comp (hqm_meas.comp measurable_snd))).ennreal_ofReal
  have hGcut_lint : ∫⁻ u : ℝ, ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y)) < ⊤ := by
    have hGint := NearPot.Gcut_integrable ϱ hd_pos
    have h1 : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Gcut ϱ d z) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall (NearPot.Gcut_nonneg ϱ d))]
      exact ENNReal.ofReal_lt_top
    rw [Measure.volume_eq_prod, lintegral_prod _ (NearPot.Gcut_measurable ϱ d).ennreal_ofReal.aemeasurable] at h1
    exact h1
  have hq_lint : ∫⁻ y' in E, ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal |q (x, y')| < ⊤ := by
    have h1 : ∫⁻ a, ENNReal.ofReal |q a| ∂μ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hq_int.abs (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hm_q : AEMeasurable (fun a : ℝ × ℝ => ENNReal.ofReal |q a|) μ :=
      hq_int.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
    rw [lintegral_prod_symm _ hm_q] at h1
    exact h1
  have hstep1 : (∫⁻ a, (∫⁻ p, ENNReal.ofReal (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + W0 a - W0 p) * |qm p|) ∂ν) ∂μ) =
      ∫⁻ x in Ioc 0 P_per, ∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|) := by
    rw [lintegral_prod _ (hKW_meas.lintegral_prod_right').aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    refine setLIntegral_congr_fun hE_meas fun y _ => ?_
    dsimp only
    have hm_p : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Gcut ϱ d (x - p.1, y - p.2 + W0 (x, y) - W0 p) * |qm p|)) :=
      (((NearPot.Gcut_measurable ϱ d).comp
        ((measurable_const.sub measurable_fst).prodMk
          (((measurable_const.sub measurable_snd).add measurable_const).sub hW0_meas))).mul
        (continuous_abs.measurable.comp hqm_meas)).ennreal_ofReal
    rw [lintegral_prod _ hm_p.aemeasurable]
    have hsub := lintegral_sub_left_eq_self (μ := volume)
      (fun u : ℝ => ∫⁻ y' in E, ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|)) x
    convert hsub using 1
    refine lintegral_congr fun x' => ?_
    simp only [sub_sub_cancel]
  rw [hstep1]
  have hstep2 : ∀ x : ℝ,
      ∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|) ≤
      ∫⁻ u : ℝ, (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
        ∫⁻ y' in E, ENNReal.ofReal |qm (x - u, y')| :=
    Tcut_tonelli_slice_le ϱ hlo hlt hd_pos hqm_meas hW0_meas hW0_eq hW_cd hW_small hW_mono
  have hm_rhs : Measurable (fun p : ℝ × ℝ =>
      (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (p.2, Y))) *
        ∫⁻ y' in E, ENNReal.ofReal |qm (p.1 - p.2, y')|) := by
    have hmG : Measurable (fun u : ℝ => 2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) :=
      measurable_const.mul ((NearPot.Gcut_measurable ϱ d).ennreal_ofReal.lintegral_prod_right')
    have hmq2 : Measurable (fun xu : ℝ × ℝ => ∫⁻ y' in E, ENNReal.ofReal |qm (xu.1 - xu.2, y')|) :=
      (continuous_abs.measurable.comp (hqm_meas.comp
        ((measurable_fst.comp measurable_fst |>.sub (measurable_snd.comp measurable_fst)).prodMk measurable_snd))).ennreal_ofReal.lintegral_prod_right'
    exact (hmG.comp measurable_snd).mul hmq2
  have hle_tot : (∫⁻ x in Ioc 0 P_per, ∫⁻ y in E, ∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (Gcut ϱ d (u, y - y' + W0 (x, y) - W0 (x - u, y')) * |qm (x - u, y')|)) ≤
      (2 * ∫⁻ u : ℝ, ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
        ∫⁻ y' in E, ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal |q (x, y')| := by
    calc _ ≤ ∫⁻ x in Ioc 0 P_per, ∫⁻ u : ℝ, (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
            ∫⁻ y' in E, ENNReal.ofReal |qm (x - u, y')| := lintegral_mono hstep2
      _ = ∫⁻ u : ℝ, ∫⁻ x in Ioc 0 P_per, (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
            ∫⁻ y' in E, ENNReal.ofReal |qm (x - u, y')| := lintegral_lintegral_swap hm_rhs.aemeasurable
      _ = ∫⁻ u : ℝ, (2 * ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
            ∫⁻ y' in E, ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal |q (x, y')| := by
          refine lintegral_congr fun u => ?_
          have hm_x : Measurable (fun x : ℝ => ∫⁻ y' in E, ENNReal.ofReal |qm (x - u, y')|) :=
            (continuous_abs.measurable.comp
              (hqm_meas.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))).ennreal_ofReal.lintegral_prod_right'
          rw [lintegral_const_mul _ hm_x]
          congr 1
          have hm_xy : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal |qm (p.1 - u, p.2)|) :=
            (continuous_abs.measurable.comp
              (hqm_meas.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))).ennreal_ofReal
          rw [lintegral_lintegral_swap hm_xy.aemeasurable]
          refine lintegral_congr_ae ((hqm_ae_x_per u).mono fun y' hy' => ?_)
          dsimp only
          rw [lintegral_congr_ae (hy'.mono fun x hx => congrArg (fun t => ENNReal.ofReal |t|) hx)]
          exact setLIntegral_Ioc_periodic_sub hP (g := fun x => ENNReal.ofReal |q (x, y')|)
            (fun x => by dsimp only; rw [hq_per x y']) u
      _ = (2 * ∫⁻ u : ℝ, ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) *
            ∫⁻ y' in E, ∫⁻ x in Ioc 0 P_per, ENNReal.ofReal |q (x, y')| := by
          have hm_u : Measurable (fun u : ℝ => ∫⁻ Y : ℝ, ENNReal.ofReal (Gcut ϱ d (u, Y))) :=
            (NearPot.Gcut_measurable ϱ d).ennreal_ofReal.lintegral_prod_right'
          rw [lintegral_mul_const _ (hm_u.const_mul 2), lintegral_const_mul _ hm_u]
  exact lt_of_le_of_lt hle_tot (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hGcut_lint) hq_lint)

private lemma Tcut_sub_zero_pt_bound (ϱ : GevreyBump) {lo hi P_per d δ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hP : 0 < P_per)
    (hd : max 1 (4 * max 1 (hi + lo / 2) + 1) ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ min (lo / 2) (1 / 8))
    {Z q : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)))
    (hZ_bdd : ∀ x, ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, |Z (x, y)| ≤ δ)
    (hZ_lip : ∀ x x', ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, ∀ y' ∈ Icc (-hi) (-lo) ∪ Icc lo hi,
      (y ∈ Icc (-hi) (-lo) ∧ y' ∈ Icc (-hi) (-lo) ∨ y ∈ Icc lo hi ∧ y' ∈ Icc lo hi) →
      |Z (x, y) - Z (x', y')| ≤ δ * √((x - x') ^ 2 + (y - y') ^ 2))
    (hZ_mono : ∀ x,
      (∀ y ∈ Icc (-hi) (-lo), ∀ y' ∈ Icc (-hi) (-lo), y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))) ∧
      (∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi, y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))))
    (hq_per : ∀ x y, q (x + P_per, y) = q (x, y))
    (hq_int : Integrable q ((volume.restrict (Ioc 0 P_per)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi)))) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P_per)).prod (volume.restrict E)
    let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
    let Ck : ℝ := (2 * π)⁻¹ * (6 * max 1 (hi + lo / 2))
    let diff : ℝ × ℝ → ℝ := fun a =>
      (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')) -
      (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y') * q (x', y'))
    ∃ qm : ℝ × ℝ → ℝ, Measurable qm ∧ q =ᵐ[ν] qm ∧ AEStronglyMeasurable diff μ ∧
      ∀ᵐ a ∂μ, ENNReal.ofReal |diff a| ≤
        ENNReal.ofReal (Ck * δ) *
          ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|) := by
  intro E μ ν Ck diff
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let R : ℝ := max 1 (hi + lo / 2)
  have hCk_nn : 0 ≤ Ck := by positivity
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hd)
  have hq_meas_ν : AEStronglyMeasurable q ν :=
    aestronglyMeasurable_of_periodic hP hq_per hq_int.aestronglyMeasurable
  have hZ_small : ∀ x, ∀ y ∈ E, |Z (x, y)| ≤ lo / 2 := fun x y hy =>
    (hZ_bdd x y hy).trans (hδ.trans (min_le_left _ _))
  -- Extend `Z` by 0 outside `univ ×ˢ E` for global measurability
  let Z0 : ℝ × ℝ → ℝ := (univ ×ˢ E).indicator Z
  have hZ0_meas : Measurable Z0 := by
    classical
    refine measurable_of_isOpen fun U hU => ?_
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.1 (hU.preimage hZ_cd.continuousOn.domRestrict)
    have hpre_eq : Z0 ⁻¹' U = ((univ ×ˢ E) ∩ V) ∪ (if (0 : ℝ) ∈ U then (univ ×ˢ E)ᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ univ ×ˢ E
      · simp only [Z0, mem_preimage, indicator_of_mem hp, mem_union, mem_inter_iff, hp, true_and]
        have hmem_sub : (⟨p, hp⟩ : ↥(univ ×ˢ E)) ∈ Subtype.val ⁻¹' V ↔ p ∈ V := Iff.rfl
        have hmem_Z : (⟨p, hp⟩ : ↥(univ ×ˢ E)) ∈ (univ ×ˢ E).domRestrict Z ⁻¹' U ↔ Z p ∈ U := Iff.rfl
        rw [← hmem_Z, ← hV_eq, hmem_sub]
        split_ifs <;> simp [hp]
      · simp only [Z0, mem_preimage, indicator_of_notMem hp, mem_union, mem_inter_iff, hp, false_and, false_or]
        split_ifs with h0 <;> simp [hp, h0]
    rw [hpre_eq]
    have hUE : MeasurableSet ((univ : Set ℝ) ×ˢ E) := MeasurableSet.prod MeasurableSet.univ hE_meas
    refine (hUE.inter hV_open.measurableSet).union ?_
    split_ifs
    · exact hUE.compl
    · exact MeasurableSet.empty
  have hZ0_eq : ∀ p : ℝ × ℝ, p.2 ∈ E → Z0 p = Z p := fun p hp =>
    indicator_of_mem (mem_prod.2 ⟨mem_univ p.1, hp⟩) Z
  -- Joint measurability of `K_Z (a, p) * q p` and `K_0 (a, p) * q p` on `μ.prod ν`
  have hKZ_meas : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      Gcut ϱ d (ap.1.1 - ap.2.1, ap.1.2 - ap.2.2 + Z0 ap.1 - Z0 ap.2)) :=
    (NearPot.Gcut_measurable ϱ d).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).measurable.prodMk
        ((((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).measurable.add
          (hZ0_meas.comp measurable_fst)).sub (hZ0_meas.comp measurable_snd)))
  have hK0_meas : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      Gcut ϱ d (ap.1.1 - ap.2.1, ap.1.2 - ap.2.2)) :=
    (NearPot.Gcut_measurable ϱ d).comp
      (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).measurable.prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).measurable)
  have hq_snd_meas : AEStronglyMeasurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => q ap.2) (μ.prod ν) :=
    hq_meas_ν.comp_snd
  -- Use the genuinely measurable representative `qm := hq_meas_ν.mk q` (`qm =ᵐ[ν] q`, hence `qm =ᵐ[μ] q`)
  let qm : ℝ × ℝ → ℝ := hq_meas_ν.mk q
  have hqm_meas : Measurable qm := hq_meas_ν.stronglyMeasurable_mk.measurable
  have hqm_ae_ν : q =ᵐ[ν] qm := hq_meas_ν.ae_eq_mk
  have hμ_le_ν : μ ≤ ν := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hqm_ae_μ : q =ᵐ[μ] qm := ae_mono hμ_le_ν hqm_ae_ν
  -- For any `x'`, `qm(x', ·) = q(x', ·)` a.e. on `E`, for `volume`-a.e. `x'`; hence outer integrals agree everywhere!
  have hqm_outer_eq : ∀ (F : ℝ × ℝ → ℝ),
      (∫ x', ∫ y' in E, F (x', y') * q (x', y')) = ∫ x', ∫ y' in E, F (x', y') * qm (x', y') := fun F => by
    have hae_x' : ∀ᵐ x' : ℝ ∂volume, ∀ᵐ y' ∂(volume.restrict E), q (x', y') = qm (x', y') :=
      Measure.ae_ae_of_ae_prod hqm_ae_ν
    refine integral_congr_ae (hae_x'.mono fun x' hx' => ?_)
    exact integral_congr_ae (hx'.mono fun y' hy' => by dsimp only; rw [hy'])
  have hTonZ := Tcut_tonelli_lt_top ϱ hlo hlt hP hd_pos hq_per hq_int hqm_meas hqm_ae_ν
    hZ0_meas hZ0_eq hZ_cd hZ_small hZ_mono
  have hTon0 := Tcut_tonelli_lt_top ϱ hlo hlt hP hd_pos (W := fun _ => 0) (W0 := fun _ => 0)
    hq_per hq_int hqm_meas hqm_ae_ν
    measurable_const (fun _ _ => rfl) contDiffOn_const (fun _ _ _ => by simp; positivity)
    (fun _ => ⟨fun y _ y' _ hle => by linarith, fun y _ y' _ hle => by linarith⟩)
  have hmZ_ap : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (Gcut ϱ d (ap.1.1 - ap.2.1, ap.1.2 - ap.2.2 + Z0 ap.1 - Z0 ap.2) * |qm ap.2|)) :=
    (hKZ_meas.mul (continuous_abs.measurable.comp (hqm_meas.comp measurable_snd))).ennreal_ofReal
  have hm0_ap : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (Gcut ϱ d (ap.1.1 - ap.2.1, ap.1.2 - ap.2.2) * |qm ap.2|)) :=
    (hK0_meas.mul (continuous_abs.measurable.comp (hqm_meas.comp measurable_snd))).ennreal_ofReal
  have hae_Z : ∀ᵐ a ∂μ, Integrable (fun p : ℝ × ℝ =>
      Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) * qm p) ν := by
    have hfin := ae_lt_top hmZ_ap.lintegral_prod_right' hTonZ.ne
    filter_upwards [hfin] with a ha
    refine ⟨(((NearPot.Gcut_measurable ϱ d).comp
      ((measurable_const.sub measurable_fst).prodMk
        (((measurable_const.sub measurable_snd).add measurable_const).sub hZ0_meas))).mul hqm_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    convert ha using 1
    refine lintegral_congr fun p => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
  have hae_0 : ∀ᵐ a ∂μ, Integrable (fun p : ℝ × ℝ =>
      Gcut ϱ d (a.1 - p.1, a.2 - p.2) * qm p) ν := by
    have hTon0' : (∫⁻ a, (∫⁻ p, ENNReal.ofReal (Gcut ϱ d (a.1 - p.1, a.2 - p.2) * |qm p|) ∂ν) ∂μ) < ⊤ := by
      simpa using hTon0
    have hfin := ae_lt_top hm0_ap.lintegral_prod_right' hTon0'.ne
    filter_upwards [hfin] with a ha
    refine ⟨(((NearPot.Gcut_measurable ϱ d).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul hqm_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    convert ha using 1
    refine lintegral_congr fun p => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
  -- Express `diff a` for `μ`-a.e. `a` as a single `ν`-integral, yielding measurability & pointwise envelope bound!
  let diffm : ℝ × ℝ → ℝ := fun a =>
    ∫ p, (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) - Gcut ϱ d (a.1 - p.1, a.2 - p.2)) * qm p ∂ν
  have hμ_ae_E : ∀ᵐ a ∂μ, a.2 ∈ E := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod hE_meas)).mono fun a ha => ha.2
  have hdiff_ae : diff =ᵐ[μ] diffm := by
    filter_upwards [hμ_ae_E, hae_Z, hae_0] with a haE hZ_int h0_int
    have h1 : (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')) =
        ∫ p, Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) * qm p ∂ν := by
      rw [hqm_outer_eq (fun p => Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z a - Z p)),
        integral_prod _ hZ_int]
      refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      rw [hZ0_eq a haE, hZ0_eq (x', y') hy']
    have h2 : (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y') * q (x', y')) =
        ∫ p, Gcut ϱ d (a.1 - p.1, a.2 - p.2) * qm p ∂ν := by
      rw [hqm_outer_eq (fun p => Gcut ϱ d (a.1 - p.1, a.2 - p.2)), integral_prod _ h0_int]
    dsimp only [diff, diffm]
    rw [h1, h2, ← integral_sub hZ_int h0_int]
    congr 1; ext p; ring
  have hdiff_meas : AEStronglyMeasurable diff μ := by
    have hdm : StronglyMeasurable diffm :=
      (((hKZ_meas.sub hK0_meas).mul (hqm_meas.comp measurable_snd)).stronglyMeasurable).integral_prod_right'
    exact hdm.aestronglyMeasurable.congr hdiff_ae.symm
  -- Pointwise bound `ENNReal.ofReal |diff a| ≤ ENNReal.ofReal (Ck * δ) * ∫⁻ u, ∫⁻ y' in E, ofReal(kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)`
  have hdiff_pt : ∀ᵐ a ∂μ, ENNReal.ofReal |diff a| ≤
      ENNReal.ofReal (Ck * δ) *
        ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|) := by
    filter_upwards [hμ_ae_E, hae_Z, hae_0, hdiff_ae] with a haE hZ_int h0_int hdeq
    rw [hdeq]
    have hsub_int : Integrable (fun p : ℝ × ℝ =>
        (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) - Gcut ϱ d (a.1 - p.1, a.2 - p.2)) * qm p) ν :=
      (hZ_int.sub h0_int).congr (Eventually.of_forall fun p => (sub_mul _ _ _).symm)
    have h1 : ENNReal.ofReal |diffm a| ≤
        ∫⁻ p, ENNReal.ofReal (|(Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) -
          Gcut ϱ d (a.1 - p.1, a.2 - p.2)) * qm p|) ∂ν := by
      have hnorm := norm_integral_le_integral_norm
        (f := fun p => (Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) - Gcut ϱ d (a.1 - p.1, a.2 - p.2)) * qm p)
        (μ := ν)
      rw [Real.norm_eq_abs] at hnorm
      have h2 := ENNReal.ofReal_le_ofReal hnorm
      rw [ofReal_integral_eq_lintegral_ofReal hsub_int.norm (Eventually.of_forall fun _ => norm_nonneg _)] at h2
      simpa only [Real.norm_eq_abs] using h2
    have h2 : (∫⁻ p, ENNReal.ofReal (|(Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z0 a - Z0 p) -
          Gcut ϱ d (a.1 - p.1, a.2 - p.2)) * qm p|) ∂ν) ≤
        ENNReal.ofReal (Ck * δ) *
          (∫⁻ p, ENNReal.ofReal (kEnv lo (a.1 - p.1) (a.2 - p.2) * |qm p|) ∂ν) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hν_ae_E : ∀ᵐ p ∂ν, p.2 ∈ E := by
        dsimp only [ν]; rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
        exact (ae_restrict_mem (MeasurableSet.prod MeasurableSet.univ hE_meas)).mono fun p hp => hp.2
      refine lintegral_mono_ae (hν_ae_E.mono fun p hpE => ?_)
      rw [hZ0_eq a haE, hZ0_eq p hpE, abs_mul, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hΔ_bdd : |Z a - Z p| ≤ 2 * δ := (abs_sub _ _).trans (by linarith [hZ_bdd a.1 a.2 haE, hZ_bdd p.1 p.2 hpE])
      have hGbd := abs_Gcut_sub_le ϱ hlo hlt hd hδ0 hδ haE hpE hΔ_bdd
        (fun hsame => hZ_lip a.1 p.1 a.2 haE p.2 hpE hsame)
      calc |Gcut ϱ d (a.1 - p.1, a.2 - p.2 + Z a - Z p) - Gcut ϱ d (a.1 - p.1, a.2 - p.2)| * |qm p|
          ≤ (Ck * δ * kEnv lo (a.1 - p.1) (a.2 - p.2)) * |qm p| := by
            have harg : a.2 - p.2 + (Z a - Z p) = a.2 - p.2 + Z a - Z p := by ring
            rw [← harg]
            exact mul_le_mul_of_nonneg_right hGbd (abs_nonneg _)
        _ = (Ck * δ) * (kEnv lo (a.1 - p.1) (a.2 - p.2) * |qm p|) := by ring
    have h3 : (∫⁻ p, ENNReal.ofReal (kEnv lo (a.1 - p.1) (a.2 - p.2) * |qm p|) ∂ν) =
        ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|) := by
      have hm_kp : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (kEnv lo (a.1 - p.1) (a.2 - p.2) * |qm p|)) :=
        (((kEnv_measurable lo).comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).mul
          (continuous_abs.measurable.comp hqm_meas)).ennreal_ofReal
      rw [lintegral_prod _ hm_kp.aemeasurable]
      have hsub := lintegral_sub_left_eq_self (μ := volume)
        (fun u : ℝ => ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) a.1
      convert hsub using 1
      refine lintegral_congr fun x' => ?_
      simp only [sub_sub_cancel]
    exact h1.trans (h2.trans_eq (by rw [h3]))
  exact ⟨qm, hqm_meas, hqm_ae_ν, hdiff_meas, hdiff_pt⟩

/-- **Main Schur `L²` operator-norm bound for `Tcut Z - Tcut 0`**:
under `|Z| ≤ δ`, band-Lipschitz `|Z(x, y) - Z(x', y')| ≤ δ * √((x-x')^2 + (y-y')^2)`,
and `1/2`-monotonicity on each band, `diff := Tcut Z q - Tcut 0 q` is integrable on `μ` and
satisfies `|∫ diff * ψ ∂μ| ≤ C * δ * A` for every `ψ ∈ L²(μ)` with `∫ ψ² ∂μ ≤ 1`,
where `C` depends ONLY on `(lo, hi)` (independent of `P_per` and `d ≥ d₀`)! -/
lemma Tcut_sub_zero_L2 (ϱ : GevreyBump) {lo hi P_per d δ A : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi) (hP : 0 < P_per)
    (hd : max 1 (4 * max 1 (hi + lo / 2) + 1) ≤ d)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ min (lo / 2) (1 / 8)) (hA : 0 ≤ A)
    {Z q : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ (Icc (-hi) (-lo) ∪ Icc lo hi)))
    (hZ_bdd : ∀ x, ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, |Z (x, y)| ≤ δ)
    (hZ_lip : ∀ x x', ∀ y ∈ Icc (-hi) (-lo) ∪ Icc lo hi, ∀ y' ∈ Icc (-hi) (-lo) ∪ Icc lo hi,
      (y ∈ Icc (-hi) (-lo) ∧ y' ∈ Icc (-hi) (-lo) ∨ y ∈ Icc lo hi ∧ y' ∈ Icc lo hi) →
      |Z (x, y) - Z (x', y')| ≤ δ * √((x - x') ^ 2 + (y - y') ^ 2))
    (hZ_mono : ∀ x,
      (∀ y ∈ Icc (-hi) (-lo), ∀ y' ∈ Icc (-hi) (-lo), y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))) ∧
      (∀ y ∈ Icc lo hi, ∀ y' ∈ Icc lo hi, y ≤ y' → (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))))
    (hq_per : ∀ x y, q (x + P_per, y) = q (x, y))
    (hq_memLp : MemLp q 2 ((volume.restrict (Ioc 0 P_per)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))))
    (hq_L2 : ∫ a, q a ^ 2 ∂((volume.restrict (Ioc 0 P_per)).prod (volume.restrict (Icc (-hi) (-lo) ∪ Icc lo hi))) ≤ A ^ 2) :
    let E : Set ℝ := Icc (-hi) (-lo) ∪ Icc lo hi
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 P_per)).prod (volume.restrict E)
    let C : ℝ := (2 * π)⁻¹ * (6 * max 1 (hi + lo / 2)) * (16 * √(2 * hi) + 8 * hi / lo ^ 2 + 4 * hi)
    let diff : ℝ × ℝ → ℝ := fun a =>
      (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')) -
      (∫ x', ∫ y' in E, Gcut ϱ d (a.1 - x', a.2 - y') * q (x', y'))
    Integrable diff μ ∧
    ∀ ψ : ℝ × ℝ → ℝ, AEStronglyMeasurable ψ μ → MemLp ψ 2 μ → ∫ a, ψ a ^ 2 ∂μ ≤ 1 →
      |∫ a, diff a * ψ a ∂μ| ≤ C * δ * A := by
  intro E μ C diff
  have hE_meas : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  let ν : Measure (ℝ × ℝ) := volume.prod (volume.restrict E)
  let R : ℝ := max 1 (hi + lo / 2)
  let Mk : ℝ := 16 * √(2 * hi) + 8 * hi / lo ^ 2 + 4 * hi
  let Ck : ℝ := (2 * π)⁻¹ * (6 * R)
  have hCk_nn : 0 ≤ Ck := by positivity
  have hMk_nn : 0 ≤ Mk := (lintegral_kEnv_le hlo hlt).1
  have hkEnv_bd : ∀ y ∈ E, ∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (y - y')) ≤ ENNReal.ofReal Mk :=
    (lintegral_kEnv_le hlo hlt).2
  have hE_vol : volume E = ENNReal.ofReal (2 * (hi - lo)) := by
    have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) := by
      rw [Set.disjoint_iff]; intro y hy; linarith [hy.1.2, hy.2.1]
    rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, hE_vol, ← ENNReal.ofReal_mul hP.le]
    exact ENNReal.ofReal_lt_top⟩
  have hq_int : Integrable q μ := hq_memLp.integrable one_le_two
  obtain ⟨qm, hqm_meas, hqm_ae_ν, hdiff_meas, hdiff_pt⟩ :=
    Tcut_sub_zero_pt_bound ϱ hlo hlt hP hd hδ0 hδ hZ_cd hZ_bdd hZ_lip hZ_mono hq_per hq_int
  have hμ_ae_E : ∀ᵐ a ∂μ, a.2 ∈ E := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod hE_meas)).mono fun a ha => ha.2
  have hSchur_q : ∀ (G : ℝ → ℝ) (_hG_meas : Measurable G),
      ∀ (hm_F : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (G (qm p)))),
      (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E,
        ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (G (qm (a.1 - u, y')))) ∂μ) ≤
      ENNReal.ofReal Mk * ∫⁻ a, ENNReal.ofReal (G (q a)) ∂μ := fun G _ hm_F =>
    kEnv_schur_lintegral hlo hlt hP hq_per hqm_ae_ν G hm_F
  -- Step 2: `Integrable diff μ` (integrate `hdiff_pt` over `μ` using `hSchur_q` with `G = abs`!)
  have hdiff_int : Integrable diff μ := by
    refine ⟨hdiff_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hq_abs_fin : ∫⁻ a, ENNReal.ofReal |q a| ∂μ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hq_int.abs (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hbound : (∫⁻ a, ENNReal.ofReal (Ck * δ) *
        (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) ∂μ) ≤
        ENNReal.ofReal (Ck * δ) * (ENNReal.ofReal Mk * ∫⁻ a, ENNReal.ofReal |q a| ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      have hrew : (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) ∂μ) =
          ∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal |qm (a.1 - u, y')|) ∂μ := by
        refine lintegral_congr fun a => lintegral_congr fun u => lintegral_congr fun y' => ?_
        exact ENNReal.ofReal_mul (kEnv_nonneg lo u (a.2 - y'))
      rw [hrew]
      exact hSchur_q abs continuous_abs.measurable
        (continuous_abs.measurable.comp hqm_meas).ennreal_ofReal
    calc ∫⁻ a, ‖diff a‖ₑ ∂μ = ∫⁻ a, ENNReal.ofReal |diff a| ∂μ :=
          lintegral_congr fun a => Real.eNorm_eq_ofReal_abs (diff a)
      _ ≤ ∫⁻ a, ENNReal.ofReal (Ck * δ) *
            (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) ∂μ :=
          lintegral_mono_ae hdiff_pt
      _ ≤ ENNReal.ofReal (Ck * δ) * (ENNReal.ofReal Mk * ∫⁻ a, ENNReal.ofReal |q a| ∂μ) := hbound
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_abs_fin)
  -- Step 3: Schur's test via AM-GM on `ENNReal`!
  refine ⟨hdiff_int, fun ψ hψ_meas hψ_memLp hψ_L2 => ?_⟩
  have hq_sq_int : Integrable (fun a => q a ^ 2) μ :=
    (memLp_two_iff_integrable_sq hq_memLp.aestronglyMeasurable).1 hq_memLp
  have hψ_sq_int : Integrable (fun a => ψ a ^ 2) μ :=
    (memLp_two_iff_integrable_sq hψ_meas).1 hψ_memLp
  have hq_sq_lint : ∫⁻ a, ENNReal.ofReal (q a ^ 2) ∂μ ≤ ENNReal.ofReal (A ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hq_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hq_L2
  have hψ_sq_lint : ∫⁻ a, ENNReal.ofReal (ψ a ^ 2) ∂μ ≤ ENNReal.ofReal 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_sq_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hψ_L2
  -- For every `t > 0`, `∫⁻ a, ofReal (|diff a * ψ a|) ∂μ ≤ ofReal (Ck * δ * Mk * ((t / 2) * A^2 + 1 / (2 * t)))`
  have hAMGM : ∀ t : ℝ, 0 < t →
      ∫⁻ a, ENNReal.ofReal |diff a * ψ a| ∂μ ≤
        ENNReal.ofReal (Ck * δ * Mk * ((t / 2) * A ^ 2 + 1 / (2 * t))) := fun t ht => by
    have hpt_amgm : ∀ᵐ a ∂μ, ENNReal.ofReal |diff a * ψ a| ≤
        ENNReal.ofReal (Ck * δ) *
          (ENNReal.ofReal (t / 2) *
            (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
          ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * ENNReal.ofReal (ψ a ^ 2)) := by
      filter_upwards [hμ_ae_E, hdiff_pt] with a haE hda
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      have h1 : ENNReal.ofReal |diff a| * ENNReal.ofReal |ψ a| ≤
          ENNReal.ofReal (Ck * δ) *
            ((∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) * ENNReal.ofReal |ψ a|) := by
        rw [← mul_assoc]; gcongr
      refine h1.trans ?_
      gcongr
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have h2 : ∀ u : ℝ,
          (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) * ENNReal.ofReal |ψ a| ≤
          ENNReal.ofReal (t / 2) *
            (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
          ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (ψ a ^ 2) *
            (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y'))) := fun u => by
        have hm_f : Measurable (fun y' : ℝ =>
            ENNReal.ofReal (t / 2) *
              (ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2))) :=
          measurable_const.mul
            (((kEnv_measurable lo).comp (measurable_const.prodMk (measurable_const.sub measurable_id))).ennreal_ofReal.mul
              ((hqm_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal)
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          ← lintegral_add_left hm_f]
        refine lintegral_mono fun y' => ?_
        have hq_amgm : |qm (a.1 - u, y')| * |ψ a| ≤ (t / 2) * qm (a.1 - u, y') ^ 2 + (1 / (2 * t)) * ψ a ^ 2 := by
          have hsq : 0 ≤ (√t * |qm (a.1 - u, y')| - (1 / √t) * |ψ a|) ^ 2 := sq_nonneg _
          have hmul : √t * (1 / √t) = 1 := by field_simp [(Real.sqrt_pos.2 ht).ne']
          have hexp : (√t * |qm (a.1 - u, y')| - (1 / √t) * |ψ a|) ^ 2 =
              t * qm (a.1 - u, y') ^ 2 - 2 * (|qm (a.1 - u, y')| * |ψ a|) + (1 / t) * ψ a ^ 2 := by
            calc _ = (√t) ^ 2 * |qm (a.1 - u, y')| ^ 2 - 2 * (√t * (1 / √t)) * (|qm (a.1 - u, y')| * |ψ a|) +
                  (1 / √t) ^ 2 * |ψ a| ^ 2 := by ring
              _ = t * qm (a.1 - u, y') ^ 2 - 2 * (|qm (a.1 - u, y')| * |ψ a|) + (1 / t) * ψ a ^ 2 := by
                  rw [div_pow, one_pow, Real.sq_sqrt ht.le, hmul, mul_one, sq_abs, sq_abs]
          have h1' : t * qm (a.1 - u, y') ^ 2 = 2 * ((t / 2) * qm (a.1 - u, y') ^ 2) := by ring
          have h2' : (1 / t) * ψ a ^ 2 = 2 * ((1 / (2 * t)) * ψ a ^ 2) := by ring
          linarith
        have hk_nn : 0 ≤ kEnv lo u (a.2 - y') := kEnv_nonneg lo u (a.2 - y')
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc kEnv lo u (a.2 - y') * |qm (a.1 - u, y')| * |ψ a|
            = kEnv lo u (a.2 - y') * (|qm (a.1 - u, y')| * |ψ a|) := by ring
          _ ≤ kEnv lo u (a.2 - y') * ((t / 2) * qm (a.1 - u, y') ^ 2 + (1 / (2 * t)) * ψ a ^ 2) :=
              mul_le_mul_of_nonneg_left hq_amgm hk_nn
          _ = t / 2 * (kEnv lo u (a.2 - y') * qm (a.1 - u, y') ^ 2) +
                1 / (2 * t) * ψ a ^ 2 * kEnv lo u (a.2 - y') := by ring
      calc ∫⁻ u : ℝ, (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y') * |qm (a.1 - u, y')|)) * ENNReal.ofReal |ψ a|
          ≤ ∫⁻ u : ℝ, (ENNReal.ofReal (t / 2) *
                (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
              ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (ψ a ^ 2) *
                (∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')))) := lintegral_mono h2
        _ = ENNReal.ofReal (t / 2) *
              (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (ψ a ^ 2) *
              (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y'))) := by
            rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            exact ((((kEnv_measurable lo).comp
              (measurable_fst.prodMk (measurable_const.sub measurable_snd))).ennreal_ofReal.mul
              ((hqm_meas.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).pow_const 2).ennreal_ofReal).lintegral_prod_right').const_mul _
        _ ≤ ENNReal.ofReal (t / 2) *
              (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * ENNReal.ofReal (ψ a ^ 2) :=
            add_le_add le_rfl (by
              calc ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (ψ a ^ 2) *
                      (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')))
                  ≤ ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal (ψ a ^ 2) * ENNReal.ofReal Mk := by
                    gcongr; exact hkEnv_bd a.2 haE
                _ = ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * ENNReal.ofReal (ψ a ^ 2) := by ring)
    have hm_term1 : Measurable (fun a : ℝ × ℝ =>
        ENNReal.ofReal (t / 2) *
          (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2))) := by
      have hm_in : Measurable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (kEnv lo ap.2.1 (ap.1.2 - ap.2.2)) * ENNReal.ofReal (qm (ap.1.1 - ap.2.1, ap.2.2) ^ 2)) :=
        (((kEnv_measurable lo).comp
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)))).ennreal_ofReal).mul
          (((hqm_meas.comp (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd))).pow_const 2).ennreal_ofReal)
      have heq : ∀ a : ℝ × ℝ,
            (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) =
            ∫⁻ uy', ENNReal.ofReal (kEnv lo uy'.1 (a.2 - uy'.2)) * ENNReal.ofReal (qm (a.1 - uy'.1, uy'.2) ^ 2) ∂ν :=
        fun a => (lintegral_prod _ (hm_in.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      simp_rw [heq]
      exact (hm_in.lintegral_prod_right').const_mul _
    calc ∫⁻ a, ENNReal.ofReal |diff a * ψ a| ∂μ
        ≤ ∫⁻ a, ENNReal.ofReal (Ck * δ) *
            (ENNReal.ofReal (t / 2) *
              (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * ENNReal.ofReal (ψ a ^ 2)) ∂μ :=
          lintegral_mono_ae hpt_amgm
      _ = ENNReal.ofReal (Ck * δ) *
            (ENNReal.ofReal (t / 2) *
              (∫⁻ a, (∫⁻ u : ℝ, ∫⁻ y' in E, ENNReal.ofReal (kEnv lo u (a.2 - y')) * ENNReal.ofReal (qm (a.1 - u, y') ^ 2)) ∂μ) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * (∫⁻ a, ENNReal.ofReal (ψ a ^ 2) ∂μ)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_term1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ ENNReal.ofReal (Ck * δ) *
            (ENNReal.ofReal (t / 2) * (ENNReal.ofReal Mk * ENNReal.ofReal (A ^ 2)) +
            ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal Mk * ENNReal.ofReal 1) := by
          gcongr
          · exact (hSchur_q (fun x => x ^ 2) (measurable_id.pow_const 2)
              ((hqm_meas.pow_const 2).ennreal_ofReal)).trans (by gcongr)
      _ = ENNReal.ofReal (Ck * δ * Mk * ((t / 2) * A ^ 2 + 1 / (2 * t))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Deduce `Integrable (fun a => diff a * ψ a) μ` and `|∫ a, diff a * ψ a ∂μ| ≤ Ck * Mk * δ * A`!
  have hprod_int : Integrable (fun a => diff a * ψ a) μ := by
    refine ⟨hdiff_meas.mul hψ_meas, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ a, ‖diff a * ψ a‖ₑ ∂μ = ∫⁻ a, ENNReal.ofReal |diff a * ψ a| ∂μ :=
          lintegral_congr fun a => Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (Ck * δ * Mk * ((1 / 2) * A ^ 2 + 1 / (2 * 1))) := hAMGM 1 zero_lt_one
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hnorm_le_t : ∀ t : ℝ, 0 < t →
      |∫ a, diff a * ψ a ∂μ| ≤ Ck * δ * Mk * ((t / 2) * A ^ 2 + 1 / (2 * t)) := fun t ht => by
    have h1 := norm_integral_le_integral_norm (f := fun a => diff a * ψ a) (μ := μ)
    rw [Real.norm_eq_abs] at h1
    have h2 : ENNReal.ofReal (∫ a, |diff a * ψ a| ∂μ) ≤
        ENNReal.ofReal (Ck * δ * Mk * ((t / 2) * A ^ 2 + 1 / (2 * t))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int.abs (Eventually.of_forall fun _ => abs_nonneg _)]
      exact hAMGM t ht
    have h3 : ∫ a, |diff a * ψ a| ∂μ ≤ Ck * δ * Mk * ((t / 2) * A ^ 2 + 1 / (2 * t)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    exact h1.trans (by simpa only [Real.norm_eq_abs] using h3)
  by_cases hA0 : A = 0
  · subst hA0
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hbd := hnorm_le_t ((Ck * δ * Mk + 1) / η) (by positivity)
    have hsimp : Ck * δ * Mk * ((Ck * δ * Mk + 1) / η / 2 * 0 ^ 2 + 1 / (2 * ((Ck * δ * Mk + 1) / η))) ≤ η := by
      have hpos : 0 < Ck * δ * Mk + 1 := by positivity
      have heq : Ck * δ * Mk * ((Ck * δ * Mk + 1) / η / 2 * 0 ^ 2 + 1 / (2 * ((Ck * δ * Mk + 1) / η))) =
          (Ck * δ * Mk / (2 * (Ck * δ * Mk + 1))) * η := by
        field_simp [hpos.ne', hη.ne']; ring
      rw [heq]
      have hfrac : Ck * δ * Mk / (2 * (Ck * δ * Mk + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show 0 ≤ Ck * δ * Mk by positivity]
      nlinarith
    linarith [show Ck * Mk * δ * 0 = 0 by ring]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hbd := hnorm_le_t (1 / A) (by positivity)
    calc |∫ a, diff a * ψ a ∂μ|
        ≤ Ck * δ * Mk * ((1 / A / 2) * A ^ 2 + 1 / (2 * (1 / A))) := hbd
      _ = Ck * Mk * δ * A := by field_simp [hA_pos.ne']; ring

end SQG.KernelTL2
