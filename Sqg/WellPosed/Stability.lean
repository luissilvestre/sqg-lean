/-
The `H^s` stability estimate for smooth solutions of SQG on a closed time interval
(`SmoothSolutionOn.stability`): if `θ` is a smooth solution on `[0, T]` and `s ≥ 4`, there is
`K` such that every smooth solution `θ'` on `[0, T]` whose initial datum is close enough to
that of `θ` in `H^s` satisfies `‖θ'(t) - θ(t)‖²_{H^s} ≤ ‖θ'(0) - θ(0)‖²_{H^s} e^{Kt}`.

Everything in this file is proved (no `sorry`).
-/
import Sqg.Skeleton.SolutionDefs
import Sqg.WellPosed.Time
import Sqg.WellPosed.Bootstrap
import Sqg.WellPosed.Ck

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace SQG

lemma clm_apply_eq (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : L v = v.1 * L (1, 0) + v.2 * L (0, 1) := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

lemma pdw_zero (w : List Bool) : pdw w (fun _ => (0 : ℝ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pdw_cons, ih]
    funext z
    simp [pd]

lemma Hs_zero (s : ℕ) : Hs s (fun _ => (0 : ℝ)) = 0 := by
  unfold Hs
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [pdw_zero]
  simp [N2]

namespace SmoothSolutionOn

variable {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}

lemma fam (h : SmoothSolutionOn θ₀ T θ u) : Fam (Icc 0 T) (fun p => θ p.1 p.2) :=
  ⟨h.smooth, fun t ht => h.periodic t ht⟩

lemma sp (h : SmoothSolutionOn θ₀ T θ u) {t : ℝ} (ht : t ∈ Icc 0 T) : SP (θ t) :=
  ⟨h.contDiff_slice ht, h.periodic t ht⟩

lemma velOf (h : SmoothSolutionOn θ₀ T θ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    VelOf (θ t) (fun z => (u t z).1) (fun z => (u t z).2) :=
  (h.vel t ht).velOf (h.sp ht)

lemma contDiffOn_open (h : SmoothSolutionOn θ₀ T θ u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Ioo 0 T ×ˢ univ) :=
  h.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)

/-- The time derivative of a solution, from the equation. -/
lemma Dt_eq (h : SmoothSolutionOn θ₀ T θ u) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ × ℝ) :
    Dt (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (t, x) =
      -((u t x).1 * pd true (θ t) x + (u t x).2 * pd false (θ t) x) := by
  have h1 := (hasDerivAt_time isOpen_Ioo h.contDiffOn_open ht x).deriv
  have h2 := h.eqn t ht x
  have h3 : deriv (fun s => θ s x) t =
      Dt (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (t, x) := h1
  rw [h3, clm_apply_eq] at h2
  unfold pd
  simp only [dir_true, dir_false]
  linarith

/-- **`H^s` stability** of smooth solutions on a closed time interval. -/
theorem stability (hT : 0 < T) (h : SmoothSolutionOn θ₀ T θ u) {s : ℕ} (hs : 4 ≤ s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {θ₀' : ℝ × ℝ → ℝ} {θ' : ℝ → ℝ × ℝ → ℝ} {u' : ℝ → ℝ × ℝ → ℝ × ℝ},
      SmoothSolutionOn θ₀' T θ' u' →
      Hs s (fun z => θ' 0 z - θ 0 z) * exp (K * T) < 1 →
      ∀ t ∈ Icc 0 T, Hs s (fun z => θ' t z - θ t z) ≤
        Hs s (fun z => θ' 0 z - θ 0 z) * exp (K * t) := by
  have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hcM : ContinuousOn (fun t => Hs (s + 1) (θ t)) (Icc 0 T) :=
    h.fam.continuousOn_Hs hSu (s + 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcM
  have hM' : ∀ t ∈ Icc 0 T, Hs (s + 1) (θ t) ≤ M := fun t ht =>
    (le_abs_self _).trans (hM t ht)
  have hM0 : 0 ≤ M := (Hs_nonneg _ _).trans (hM' 0 ⟨le_rfl, hT.le⟩)
  have hCE := CE_nonneg s
  refine ⟨2 * CE s * (√M + 1), by positivity, ?_⟩
  intro θ₀' θ' u' h' hsmall
  have hΔ : Fam (Icc 0 T) (fun p : ℝ × (ℝ × ℝ) => θ' p.1 p.2 - θ p.1 p.2) := h'.fam.sub h.fam
  have hc : ContinuousOn (fun t => Hs s (fun z => θ' t z - θ t z)) (Icc 0 T) :=
    hΔ.continuousOn_Hs hSu s
  have hΔo : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ' p.1 p.2 - θ p.1 p.2)
      (Ioo 0 T ×ˢ univ) := hΔ.1.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  -- the time derivative of the difference
  have hDt : ∀ t ∈ Ioo 0 T, (fun x => Dt (fun p : ℝ × (ℝ × ℝ) => θ' p.1 p.2 - θ p.1 p.2) (t, x)) =
      fun z => -((u' t z).1 * pd true (θ' t) z + (u' t z).2 * pd false (θ' t) z) +
        ((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z) := by
    intro t ht
    funext x
    have d1 := hasDerivAt_time isOpen_Ioo hΔo ht x
    have d2 := (hasDerivAt_time isOpen_Ioo h'.contDiffOn_open ht x).sub
      (hasDerivAt_time isOpen_Ioo h.contDiffOn_open ht x)
    have d3 := d1.unique d2
    rw [d3, h'.Dt_eq ht, h.Dt_eq ht]
    ring
  have hder : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t => Hs s (fun z => θ' t z - θ t z))
      (2 * ∑ w ∈ words s, ∫ z in Q, pdw w (fun z => θ' t z - θ t z) z *
        pdw w (fun z => -((u' t z).1 * pd true (θ' t) z + (u' t z).2 * pd false (θ' t) z) +
          ((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z) t := by
    intro t ht
    have := hasDerivAt_Hs_slice isOpen_Ioo (convex_Ioo 0 T) hΔo s ht
    rw [hDt t ht] at this
    exact this
  refine bootstrap (by positivity) hc (fun t ht => (hder t ht).differentiableAt) ?_
    (Hs_nonneg _ _) hsmall
  intro t ht hle
  have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  rw [(hder t ht).deriv]
  have hv : VelOf (fun z => θ' t z - θ t z) (fun z => (u' t z).1 - (u t z).1)
      (fun z => (u' t z).2 - (u t z).2) :=
    ((h.vel t htI).sub (h'.vel t htI) (h.sp htI).continuous (h'.sp htI).continuous).velOf
      ((h'.sp htI).sub (h.sp htI))
  have key := energy_step (h.sp htI) (h'.sp htI) (h'.velOf htI) hv hs
  set E := Hs s (fun z => θ' t z - θ t z) with hE
  have hE0 : 0 ≤ E := Hs_nonneg _ _
  have h1 : √(Hs (s + 1) (θ t)) ≤ √M := Real.sqrt_le_sqrt (hM' t htI)
  have h2 : √E ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hle
  have h3 : (√(Hs (s + 1) (θ t)) + √E) * E ≤ (√M + 1) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE0
  have h4 := mul_le_mul_of_nonneg_left h3 hCE
  linarith

end SmoothSolutionOn

end SQG
