/-
Smooth dependence on a parameter of an integral over a compact set, where the parameter
ranges over a convex set (not necessarily open), e.g. `Icc 0 T ×ˢ univ`.

Everything in this file is proved (no `sorry`).
-/
import Mathlib

open Set MeasureTheory Metric Filter Topology
open scoped ContDiff

noncomputable section

-- This is the project-wide value (`lakefile.toml`); it is repeated here so that the file also
-- compiles with a bare `lake env lean`.
set_option maxSynthPendingDepth 3

namespace SQG

section ParamIntegral

variable {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

omit [NormedSpace ℝ P] [NormedSpace ℝ H] in
/-- A function continuous on `s ×ˢ K`, `K` compact, has integrable slices on `K`. -/
lemma integrableOn_slice {s : Set P} {K : Set Y} (hK : IsCompact K) {Φ : P → Y → H}
    (hΦ : ContinuousOn (Function.uncurry Φ) (s ×ˢ K)) {p : P} (hp : p ∈ s) :
    IntegrableOn (fun y => Φ p y) K μ := by
  refine ContinuousOn.integrableOn_compact hK ?_
  exact hΦ.comp (f := fun y => (p, y)) (by fun_prop) (fun y hy => ⟨hp, hy⟩)

omit [NormedSpace ℝ P] in
/-- Continuity of a parametric integral over a compact set. -/
lemma continuousOn_setIntegral {s : Set P} {K : Set Y} (hK : IsCompact K) {Φ : P → Y → H}
    (hΦ : ContinuousOn (Function.uncurry Φ) (s ×ˢ K)) :
    ContinuousOn (fun p => ∫ y in K, Φ p y ∂μ) s := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hμK : μ K < ⊤ := hK.measure_lt_top
  set M := μ.real K with hMdef
  have hM : 0 ≤ M := measureReal_nonneg
  set ε' := ε / (2 * (M + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  have hεM : ε' * M < ε := by
    rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hM]
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod hΦ hp₀ (Metric.dist_mem_uniformity hε'pos)
  filter_upwards [hv, self_mem_nhdsWithin] with p hp hps
  rw [dist_eq_norm, ← integral_sub (integrableOn_slice hK hΦ hps) (integrableOn_slice hK hΦ hp₀)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hμK (C := ε') fun y hy => ?_) hεM
  have := hv' p hp y hy
  rw [← dist_eq_norm]
  exact this.le

/-- Differentiation under the integral sign, within a convex set. -/
lemma hasFDerivWithinAt_setIntegral [CompleteSpace H] {s : Set P} (hs : Convex ℝ s)
    {K : Set Y} (hK : IsCompact K) {Φ : P → Y → H} {Φ' : P → Y → P →L[ℝ] H}
    (hΦ : ContinuousOn (Function.uncurry Φ) (s ×ˢ K))
    (hd : ∀ p ∈ s, ∀ y ∈ K, HasFDerivWithinAt (fun p => Φ p y) (Φ' p y) s p)
    (hΦ' : ContinuousOn (Function.uncurry Φ') (s ×ˢ K)) {p₀ : P} (hp₀ : p₀ ∈ s) :
    HasFDerivWithinAt (fun p => ∫ y in K, Φ p y ∂μ) (∫ y in K, Φ' p₀ y ∂μ) s p₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hμK : μ K < ⊤ := hK.measure_lt_top
  set M := μ.real K with hMdef
  have hM : 0 ≤ M := measureReal_nonneg
  set ε' := ε / (2 * (M + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  have hεM : ε' * M ≤ ε := by
    rw [hε', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hM]
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod hΦ' hp₀ (Metric.dist_mem_uniformity hε'pos)
  obtain ⟨δ, hδ, hδv⟩ := Metric.mem_nhdsWithin_iff.1 hv
  have hball : ball p₀ δ ∩ s ∈ 𝓝[s] p₀ := Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hball] with p hp
  have hps : p ∈ s := hp.2
  have hconv : Convex ℝ (ball p₀ δ ∩ s) := (convex_ball p₀ δ).inter hs
  have hp₀' : p₀ ∈ ball p₀ δ ∩ s := ⟨mem_ball_self hδ, hp₀⟩
  have key : ∀ y ∈ K, ‖Φ p y - Φ p₀ y - Φ' p₀ y (p - p₀)‖ ≤ ε' * ‖p - p₀‖ := by
    intro y hy
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun p => Φ p y)
      (f' := fun q => Φ' q y)
      (fun q (hq : q ∈ ball p₀ δ ∩ s) => (hd q hq.2 y hy).mono inter_subset_right)
      (fun q hq => ?_) hp₀' hp
    have := hv' q (hδv hq) y hy
    rw [← dist_eq_norm]
    exact this.le
  have hint : ∀ q ∈ s, IntegrableOn (fun y => Φ q y) K μ :=
    fun q hq => integrableOn_slice hK hΦ hq
  have hint' : IntegrableOn (fun y => Φ' p₀ y) K μ := integrableOn_slice hK hΦ' hp₀
  have e : (∫ y in K, Φ p y ∂μ) - (∫ y in K, Φ p₀ y ∂μ) - (∫ y in K, Φ' p₀ y ∂μ) (p - p₀) =
      ∫ y in K, (Φ p y - Φ p₀ y - Φ' p₀ y (p - p₀)) ∂μ := by
    rw [ContinuousLinearMap.integral_apply hint', integral_sub,
      integral_sub (hint p hps) (hint p₀ hp₀)]
    · exact (hint p hps).sub (hint p₀ hp₀)
    · exact hint'.apply_continuousLinearMap _
  rw [e]
  calc ‖∫ y in K, (Φ p y - Φ p₀ y - Φ' p₀ y (p - p₀)) ∂μ‖
      ≤ ε' * ‖p - p₀‖ * M := norm_setIntegral_le_of_norm_le_const hμK key
    _ = (ε' * M) * ‖p - p₀‖ := by ring
    _ ≤ ε * ‖p - p₀‖ := by gcongr

variable [CompleteSpace H] {s : Set P} {K : Set Y} {F : P → Y → H}

omit [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [CompleteSpace H] in
/-- Joint continuity of the derivative of the `m`-th iterated derivative. -/
lemma continuousOn_fderivWithin_iteratedFDerivWithin
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K)) (m : ℕ) :
    ContinuousOn (Function.uncurry fun (q : P) (y : Y) =>
      fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s q) (s ×ˢ K) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => P) H).continuous.comp_continuousOn
    (hc (m + 1))

/-- The derivative within `s` of the integral of the `m`-th iterated derivatives. -/
lemma hasFDerivWithinAt_setIntegral_iteratedFDerivWithin (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ s) (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffOn ℝ ∞ (fun p => F p y) s)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K))
    (m : ℕ) {p : P} (hp : p ∈ s) :
    HasFDerivWithinAt (fun p => ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ)
      (∫ y in K, fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p ∂μ) s p := by
  refine hasFDerivWithinAt_setIntegral (μ := μ) hs hK
    (Φ := fun p y => iteratedFDerivWithin ℝ m (fun p => F p y) s p)
    (Φ' := fun q y => fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s q)
    (hc m) (fun q hq y hy => ?_) (continuousOn_fderivWithin_iteratedFDerivWithin hc m) hp
  exact ((hF y hy).differentiableOn_iteratedFDerivWithin
    (by exact_mod_cast ENat.natCast_lt_top m) hsu q hq).hasFDerivWithinAt

/-- The iterated derivatives within `s` of a parametric integral over a compact set are the
integrals of the iterated derivatives. -/
theorem iteratedFDerivWithin_setIntegral (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffOn ℝ ∞ (fun p => F p y) s)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K))
    (m : ℕ) {p : P} (hp : p ∈ s) :
    iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s p =
      ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ := by
  induction m generalizing p with
  | zero =>
    ext v
    rw [iteratedFDerivWithin_zero_apply, ContinuousMultilinearMap.integral_apply
      (integrableOn_slice hK
        (Φ := fun p y => iteratedFDerivWithin ℝ 0 (fun p => F p y) s p) (hc 0) hp)]
    simp only [iteratedFDerivWithin_zero_apply]
  | succ m ih =>
    have hc' := continuousOn_fderivWithin_iteratedFDerivWithin hc m
    have h1 : fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s) s p =
        ∫ y in K, fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p ∂μ := by
      rw [fderivWithin_congr (fun q hq => ih hq) (ih hp)]
      exact (hasFDerivWithinAt_setIntegral_iteratedFDerivWithin hs hsu hK hF hc m
        hp).fderivWithin (hsu p hp)
    have hi1 : IntegrableOn
        (fun y => fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p) K μ :=
      integrableOn_slice hK hc' hp
    have hi2 : IntegrableOn
        (fun y => iteratedFDerivWithin ℝ (m + 1) (fun p => F p y) s p) K μ :=
      integrableOn_slice hK
        (Φ := fun p y => iteratedFDerivWithin ℝ (m + 1) (fun p => F p y) s p) (hc (m + 1)) hp
    ext v
    rw [iteratedFDerivWithin_succ_apply_left, h1, ContinuousLinearMap.integral_apply hi1,
      ContinuousMultilinearMap.integral_apply (hi1.apply_continuousLinearMap _),
      ContinuousMultilinearMap.integral_apply hi2]
    rfl

/-- **Smoothness of a parametric integral over a compact set**, the parameter ranging over a
convex set with unique differentials: if each `p ↦ F p y` is smooth on `s` and all its iterated
derivatives within `s` are jointly continuous on `s ×ˢ K`, then `p ↦ ∫ y in K, F p y ∂μ` is
smooth on `s`. -/
theorem contDiffOn_setIntegral (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s) (hK : IsCompact K)
    (hF : ∀ y ∈ K, ContDiffOn ℝ ∞ (fun p => F p y) s)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K)) :
    ContDiffOn ℝ ∞ (fun p => ∫ y in K, F p y ∂μ) s := by
  have hform : ∀ (m : ℕ), ∀ p ∈ s,
      iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s p =
        ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ :=
    fun m p hp => iteratedFDerivWithin_setIntegral hs hsu hK hF hc m hp
  refine contDiffOn_of_continuousOn_differentiableOn (n := (⊤ : ℕ∞)) (fun m _ => ?_)
    (fun m _ => ?_)
  · exact (continuousOn_setIntegral hK
      (Φ := fun p y => iteratedFDerivWithin ℝ m (fun p => F p y) s p) (hc m)).congr (hform m)
  · intro p hp
    exact ((hasFDerivWithinAt_setIntegral_iteratedFDerivWithin hs hsu hK hF hc m hp).congr
      (hform m) (hform m p hp)).differentiableWithinAt

end ParamIntegral

/-- The setting in which `contDiffOn_setIntegral` is used. -/
example {T : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ × ℝ → ℂ}
    (hs : Convex ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))))
    (hsu : UniqueDiffOn ℝ (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))))
    (hF : ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ContDiffOn ℝ ∞ (fun p => F p y) (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))))
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => iteratedFDerivWithin ℝ m (fun p => F p q.2)
        (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))) q.1)
      ((Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))) ×ˢ
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))) :
    ContDiffOn ℝ ∞
      (fun p => ∫ y in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi), F p y)
      (Icc (0 : ℝ) T ×ˢ (univ : Set (ℝ × ℝ))) :=
  contDiffOn_setIntegral hs hsu (isCompact_Icc.prod isCompact_Icc) hF hc

end SQG
