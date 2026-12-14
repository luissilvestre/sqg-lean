/-
Self-contained smooth regularity bootstrap for the eigenfunction lift `𝒵` in `Passage.lean`:
from `GkerReg.lean` (`L² → C^{3/8} → C¹ → C^m` + smoothness of `stripU`), proves that for any
eigenpair `(z, q, P)` of `(𝒟, 𝒦)` with `z ∈ (0, C_z]` and `κ > 0`, the lifted profiles
`z⁻¹ * waveFre` and `z⁻¹ * waveFim` extend to `C^m(ℝ)` functions with all derivatives up to order
`m` bounded by `C_m * (1 + κ^{-1/8})^(2*m + 2) * √(ip q q + ip P P)`.

Zero external axioms, zero Fourier transforms, and depends only on `GkerReg` and `CylSobolev`.
-/
import Sqg.Strip.Passage.GkerReg
import Sqg.Strip.Passage.CylSobolev

open Real Set MeasureTheory Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: Smoothness of `sign * f` and `stripU`, and cutoff `χ` on `symE lo hi` -/

/-- If `f` is `C^∞` on `ℝ` and vanishes on `(-δ, δ)` with `δ > 0`, then `y ↦ sign y * f y` is `C^∞`. -/
theorem signed_contDiff_of_zero_near_zero {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ ∞ f) (hzero : ∀ y, |y| < δ → f y = 0) :
    ContDiff ℝ ∞ (fun y => Real.sign y * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · refine (hf.neg.contDiffAt (x := y)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
    rw [Real.sign_of_neg ht]; simp
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    filter_upwards [hnhds] with t ht
    have hlt : |t| < δ := abs_lt.mpr ht
    rw [hzero t hlt, mul_zero]
  · refine (hf.contDiffAt (x := y)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy)] with t ht
    rw [Real.sign_of_pos (show 0 < t from ht), one_mul]

/-- Smoothness of `stripU` for a strip profile: `y ↦ -(1/π) ∫ log |y - z| * (sign z * φ z ^ 2)`
is `C^∞` on `ℝ`. -/
theorem stripU_contDiff_raw {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ y, y ∉ symE lo hi → φ y = 0) :
    ContDiff ℝ ∞ (fun y : ℝ => -(1 / π) * ∫ z, log |y - z| * (Real.sign z * φ z ^ 2)) := by
  have hp_cd : ContDiff ℝ ∞ (fun z : ℝ => Real.sign z * φ z ^ 2) :=
    signed_contDiff_of_zero_near_zero hlo (hφ_cd.pow 2) fun z hz => by
      have hnot : z ∉ symE lo hi := fun h => not_lt_of_ge h.1 hz
      rw [hφ_supp z hnot]; ring
  have hp_supp : ∀ z, z ∉ Icc (-hi) hi → Real.sign z * φ z ^ 2 = 0 := fun z hz => by
    have hnot : z ∉ symE lo hi := fun h => hz (abs_le.mp h.2)
    rw [hφ_supp z hnot]; ring
  exact logConv_contDiff (by linarith : 0 < hi) hp_cd hp_supp

/-- Smooth cutoff `χ : ℝ → ℝ` equal to `1` on `symE lo hi`, even, `0 ≤ χ ≤ 1`, supported inside
`Ioo (-(hi + 1/2)) (hi + 1/2)`, with `|U y| ≥ c / 2` wherever `χ y ≠ 0`. -/
theorem exists_symE_cutoff {lo hi c : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hc : 0 < c)
    {U : ℝ → ℝ} (hU_cont : Continuous U) (hU_odd : ∀ y, U (-y) = -U y)
    (hU_lo : ∀ y ∈ Icc lo hi, c ≤ U y) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, χ (-y) = χ y) ∧ (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ symE lo hi, χ y = 1) ∧
      (∀ y, χ y ≠ 0 → y ∈ Ioo (-(hi + 1 / 2)) (hi + 1 / 2) ∧ c / 2 ≤ |U y|) := by
  -- By uniform continuity of `U` on compact `[lo - 1, hi + 1]`, pick `δ > 0` with `U ≥ c / 2` on `[lo - δ, hi + δ]`
  have huc : UniformContinuousOn U (Icc (lo - 1) (hi + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hU_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hU_uc⟩ := huc (c / 2) (half_pos hc)
  set δ := min (min (lo / 2) (1 / 4)) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hδ_lo : δ ≤ lo / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_q : δ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
  have hU_ext : ∀ y ∈ Ioo (lo - δ) (hi + δ), c / 2 ≤ U y := by
    intro y hy
    set y₀ := max lo (min y hi)
    have hy₀_mem : y₀ ∈ Icc lo hi := ⟨le_max_left _ _, max_le hlt.le (min_le_right _ _)⟩
    have hy_big : y ∈ Icc (lo - 1) (hi + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hy₀_big : y₀ ∈ Icc (lo - 1) (hi + 1) := ⟨by linarith [hy₀_mem.1], by linarith [hy₀_mem.2]⟩
    have hdist : dist y y₀ < δ₀ := by
      rw [Real.dist_eq]
      have hle : |y - y₀| ≤ δ := by
        rw [abs_le]
        rcases le_total y lo with h1 | h1
        · have : y₀ = lo := max_eq_left (le_trans (min_le_left _ _) h1)
          rw [this]; constructor <;> linarith [hy.1]
        · rcases le_total y hi with h2 | h2
          · have : y₀ = y := by dsimp [y₀]; rw [min_eq_left h2, max_eq_right h1]
            rw [this, sub_self]; constructor <;> linarith
          · have : y₀ = hi := by dsimp [y₀]; rw [min_eq_right h2, max_eq_right hlt.le]
            rw [this]; constructor <;> linarith [hy.2]
      exact lt_of_le_of_lt hle hδ_lt
    have hdiff := hU_uc y hy_big y₀ hy₀_big hdist
    rw [Real.dist_eq] at hdiff
    have h1 := (abs_lt.mp hdiff).1
    linarith [hU_lo y₀ hy₀_mem]
  -- Build bump centered at `mid = (lo + hi) / 2` with `rIn = (hi - lo) / 2`, `rOut = (hi - lo) / 2 + δ`
  set mid := (lo + hi) / 2
  set rIn := (hi - lo) / 2
  set rOut := (hi - lo) / 2 + δ
  have hrIn_pos : 0 < rIn := by dsimp [rIn]; linarith
  have hrIn_lt : rIn < rOut := by dsimp [rIn, rOut]; linarith
  let b : ContDiffBump mid := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let χ : ℝ → ℝ := fun y => b y + b (-y)
  have hb_zero_of_not : ∀ y : ℝ, y ∉ Ioo (lo - δ) (hi + δ) → b y = 0 := by
    intro y hy
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    change (hi - lo) / 2 + δ ≤ |y - (lo + hi) / 2|
    by_contra hlt'
    push Not at hlt'
    have := abs_lt.mp hlt'
    exact hy ⟨by linarith, by linarith⟩
  have hb_one_of_mem : ∀ y ∈ Icc lo hi, b y = 1 := by
    intro y hy
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |y - (lo + hi) / 2| ≤ (hi - lo) / 2
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  refine ⟨χ, b.contDiff.add (b.contDiff.comp contDiff_neg), fun y => by dsimp [χ]; rw [neg_neg, add_comm], ?_, ?_, ?_⟩
  · intro y
    constructor
    · exact add_nonneg b.nonneg b.nonneg
    · by_cases hy : 0 ≤ y
      · have hnot : -y ∉ Ioo (lo - δ) (hi + δ) := fun h => by linarith [h.1]
        dsimp [χ]; rw [hb_zero_of_not (-y) hnot, add_zero]; exact b.le_one
      · have hnot : y ∉ Ioo (lo - δ) (hi + δ) := fun h => by linarith [h.1]
        dsimp [χ]; rw [hb_zero_of_not y hnot, zero_add]; exact b.le_one
  · intro y hy
    dsimp [χ]
    rcases le_total 0 y with h0 | h0
    · have hypos : y ∈ Icc lo hi := by rwa [symE, mem_ofPred_eq, abs_of_nonneg h0] at hy
      have hnot : -y ∉ Ioo (lo - δ) (hi + δ) := fun h => by linarith [h.1]
      rw [hb_one_of_mem y hypos, hb_zero_of_not (-y) hnot, add_zero]
    · have hyneg : -y ∈ Icc lo hi := by
        have h' : lo ≤ -y ∧ -y ≤ hi := by rwa [symE, mem_ofPred_eq, abs_of_nonpos h0] at hy
        exact h'
      have hnot : y ∉ Ioo (lo - δ) (hi + δ) := fun h => by linarith [h.1]
      rw [hb_zero_of_not y hnot, hb_one_of_mem (-y) hyneg, zero_add]
  · intro y hne
    dsimp [χ] at hne
    by_cases h1 : y ∈ Ioo (lo - δ) (hi + δ)
    · refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
      have hU := hU_ext y h1
      rw [abs_of_pos (by linarith)]; exact hU
    · by_cases h2 : -y ∈ Ioo (lo - δ) (hi + δ)
      · refine ⟨⟨by linarith [h2.2], by linarith [h2.1]⟩, ?_⟩
        have hU := hU_ext (-y) h2
        rw [hU_odd y] at hU
        rw [abs_of_neg (by linarith)]; linarith
      · exfalso; apply hne
        rw [hb_zero_of_not y h1, hb_zero_of_not (-y) h2, add_zero]

/-! ### Part 2: Uniform `C^m` bounds for smooth `(z, y)` families on compact rectangles -/

/-- The `k`-th `y`-derivative of a smooth function `H : ℝ × ℝ → ℝ` equals its `k`-th Fréchet
derivative evaluated on `(0, 1)`. -/
private theorem iteratedDeriv_snd_eq_iteratedFDeriv {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (k : ℕ) (z y : ℝ) :
    iteratedDeriv k (fun t => H (z, t)) y =
      iteratedFDeriv ℝ k H (z, y) (fun _ : Fin k => ((0 : ℝ), (1 : ℝ))) := by
  induction k generalizing H with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hH1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ H p (0, 1)) := by
      have hf : ContDiff ℝ ∞ (fderiv ℝ H) := by
        rw [contDiff_infty] at hH ⊢
        intro n
        exact (contDiff_succ_iff_fderiv.mp (hH (n + 1))).2.2
      exact hf.clm_apply contDiff_const
    have hderiv_eq : deriv (fun t => H (z, t)) = fun t => fderiv ℝ H (z, t) (0, 1) := by
      ext t
      have h1 : HasFDerivAt H (fderiv ℝ H (z, t)) (z, t) :=
        (hH.differentiable (by simp) (z, t)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (z, s)) ((0 : ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
      exact (h1.comp_hasDerivAt t h2).deriv
    rw [iteratedDeriv_succ', hderiv_eq, ih hH1]
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
    have hF : ContDiff ℝ ∞ (fderiv ℝ H) := by
      rw [contDiff_infty] at hH ⊢
      intro n; exact (contDiff_succ_iff_fderiv.mp (hH (n + 1))).2.2
    have hcomp := ev.iteratedFDeriv_comp_left (f := fderiv ℝ H)
      ((hF.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := (z, y))) (i := k) le_rfl
    have hcomp_app := congrArg (fun L => L (fun _ : Fin k => ((0 : ℝ), (1 : ℝ)))) hcomp
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at hcomp_app
    rw [show (fun p : ℝ × ℝ => fderiv ℝ H p (0, 1)) = ev ∘ fderiv ℝ H from rfl, hcomp_app,
      iteratedFDeriv_succ_apply_right]
    rfl

/-- Uniform `C^m` derivative bound on `Icc 0 C_z ×ˢ Icc (-R) R` for any smooth `H : ℝ × ℝ → ℝ`. -/
theorem uniform_iteratedDeriv_bound_of_contDiff {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {C_z R : ℝ} (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Icc (0 : ℝ) C_z, ∀ k ≤ m, ∀ y ∈ Icc (-R) R,
      |iteratedDeriv k (fun t => H (z, t)) y| ≤ M := by
  have h1 : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z ∈ Icc (0 : ℝ) C_z, ∀ y ∈ Icc (-R) R,
      |iteratedDeriv k (fun t => H (z, t)) y| ≤ Mk := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k H) := hH.continuous_iteratedFDeriv (by simp)
    obtain ⟨M', hM'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) C_z ×ˢ Icc (-R) R) hcont.continuousOn
    refine ⟨max M' 0, le_max_right _ _, fun z hz y hy => ?_⟩
    rw [iteratedDeriv_snd_eq_iteratedFDeriv hH k z y, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ k H (z, y) (fun _ : Fin k => ((0 : ℝ), (1 : ℝ)))‖
        ≤ ‖iteratedFDeriv ℝ k H (z, y)‖ * ∏ _i : Fin k, ‖((0 : ℝ), (1 : ℝ))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ k H (z, y)‖ := by
          have hnorm : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          simp [hnorm]
      _ ≤ M' := hM' (z, y) ⟨hz, hy⟩
      _ ≤ max M' 0 := le_max_left _ _
  choose Mk hMk_nn hMk using h1
  refine ⟨(∑ k ∈ Finset.range (m + 1), Mk k) + 1, by
    have : 0 ≤ ∑ k ∈ Finset.range (m + 1), Mk k := Finset.sum_nonneg fun k _ => hMk_nn k
    linarith, fun z hz k hk y hy => ?_⟩
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hle : Mk k ≤ ∑ j ∈ Finset.range (m + 1), Mk j :=
    Finset.single_le_sum (fun j _ => hMk_nn j) hmem
  linarith [hMk k z hz y hy]

/-! ### Part 3: Calculus helpers for the `C^k → C^{k+1}` Schauder bootstrap -/

private theorem contDiff_infty_iteratedDeriv {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ∀ i : ℕ, ContDiff ℝ ∞ (iteratedDeriv i w) := by
  intro i
  induction i with
  | zero => simpa [iteratedDeriv_zero] using hw
  | succ i ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    exact (contDiff_succ_iff_deriv.mp (ih.of_le (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).2.2

/-- If `f` is `ContDiffOn ℝ k` on an open set `s` and `iteratedDeriv k f` has continuous
derivative `g` on `s`, then `f` is `ContDiffOn ℝ (k + 1)` on `s` and `iteratedDeriv (k + 1) f = g` on `s`. -/
private theorem contDiffOn_succ_of_iteratedDeriv {s : Set ℝ} (hs : IsOpen s) :
    ∀ (k : ℕ) (f g : ℝ → ℝ),
      ContDiffOn ℝ (k : ℕ) f s →
      (∀ y ∈ s, HasDerivAt (iteratedDeriv k f) (g y) y) →
      ContinuousOn g s →
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s ∧ ∀ y ∈ s, iteratedDeriv (k + 1) f y = g y := by
  intro k
  induction k with
  | zero =>
    intro f g _ hder hgc
    have hder' : ∀ y ∈ s, HasDerivAt f (g y) y := by
      simpa [iteratedDeriv_zero] using hder
    have hdiff : DifferentiableOn ℝ f s := fun y hy => (hder' y hy).differentiableAt.differentiableWithinAt
    have hdeq : EqOn (deriv f) g s := fun y hy => (hder' y hy).deriv
    have hcd1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) f s := by
      rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen hs]
      refine ⟨hdiff, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hgc.congr hdeq
    refine ⟨hcd1, fun y hy => ?_⟩
    rw [iteratedDeriv_one]; exact hdeq hy
  | succ k ih =>
    intro f g hcd hder hgc
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hs] at hcd ⊢
    rcases hcd with ⟨hdiff, _, hcd_d⟩
    have hder_d : ∀ y ∈ s, HasDerivAt (iteratedDeriv k (deriv f)) (g y) y := by
      intro y hy
      have heq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f := (iteratedDeriv_succ' (n := k) (f := f)).symm
      rw [heq]; exact hder y hy
    obtain ⟨hcd_d', hval_d⟩ := ih (deriv f) g hcd_d hder_d hgc
    refine ⟨⟨hdiff, by simp, hcd_d'⟩, fun y hy => ?_⟩
    rw [iteratedDeriv_succ']; exact hval_d y hy

/-- If `w` is `ContDiff ℝ k` on `ℝ` and vanishes outside `Icc (-hi) hi`, and `f` is `ContDiffOn ℝ k`
on `Ioo (-R) R` with `hi < R`, then `w * f` is `ContDiff ℝ k` on ALL of `ℝ`, vanishes outside
`Icc (-hi) hi`, and agrees with `iteratedDeriv j (w * f)` locally. -/
private theorem contDiff_mul_of_supp_and_contDiffOn {hi R : ℝ} (hhiR : hi < R) {k : ℕ}
    {w f : ℝ → ℝ} (hw : ContDiff ℝ (k : ℕ) w) (hw_supp : ∀ y, y ∉ Icc (-hi) hi → w y = 0)
    (hf : ContDiffOn ℝ (k : ℕ) f (Ioo (-R) R)) :
    ContDiff ℝ (k : ℕ) (fun y => w y * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ioo (-R) R
  · exact (hw.contDiffAt).mul (hf.contDiffAt (isOpen_Ioo.mem_nhds hy))
  · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht
    rw [hw_supp t ht, zero_mul]

/-- Repeated differentiation under `gkerConv`: if `g` is `ContDiff ℝ k` on `ℝ` and vanishes outside
`Icc (-R) R`, then `iteratedDeriv j (gkerConv κ g) = gkerConv κ (iteratedDeriv j g)` for all `j ≤ k`. -/
private theorem iteratedDeriv_gkerConv {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    ∀ (j : ℕ) (g : ℝ → ℝ), ContDiff ℝ (j : ℕ) g → (∀ y, y ∉ Icc (-R) R → g y = 0) →
      iteratedDeriv j (gkerConv κ g) = gkerConv κ (iteratedDeriv j g) := by
  intro j
  induction j with
  | zero => intro g _ _; simp [iteratedDeriv_zero]
  | succ j ih =>
    intro g hg hsupp
    have hg1 : ContDiff ℝ (1 : ℕ) g := hg.of_le (by norm_cast; omega)
    have hderiv_eq : deriv (gkerConv κ g) = gkerConv κ (deriv g) :=
      funext fun y => (gkerConv_hasDerivAt_of_contDiff_one hR hκ hg1 hsupp y).deriv
    have hdg_cd : ContDiff ℝ (j : ℕ) (deriv g) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hg
      exact hg.2.2
    have hdg_supp : ∀ y, y ∉ Icc (-R) R → deriv g y = 0 := fun y hy => by
      have hnhds : ∀ᶠ t in 𝓝 y, g t = 0 := by
        filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hy] with t ht; exact hsupp t ht
      exact ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hnhds).deriv
    rw [iteratedDeriv_succ', hderiv_eq, ih (deriv g) hdg_cd hdg_supp, ← iteratedDeriv_succ']

/-- If `w` is `C¹` on `ℝ`, vanishes outside `Icc (-hi) hi`, `|w| ≤ Mw`, `|deriv w| ≤ Lw`,
and `f` is bounded by `Mf` and `3/8`-Hölder with constant `Hf` on `Icc (-(hi+1)) (hi+1)`,
then `w * f` vanishes outside `Icc (-hi) hi`, is bounded by `Mw * Mf` on `ℝ`, and is globally
`3/8`-Hölder on `ℝ` with constant `2 * Mw * Mf + Mw * Hf + Lw * Mf`. -/
private theorem holder38_mul_of_supp {hi Mw Lw Mf Hf : ℝ}
    (hMw : 0 ≤ Mw) (hLw : 0 ≤ Lw) (hMf : 0 ≤ Mf) (hHf : 0 ≤ Hf)
    {w f : ℝ → ℝ} (hw_cd : ContDiff ℝ (1 : ℕ) w)
    (hw_supp : ∀ y, y ∉ Icc (-hi) hi → w y = 0)
    (hw_bd : ∀ y, |w y| ≤ Mw) (hdw_bd : ∀ y, |deriv w y| ≤ Lw)
    (hf_bd : ∀ y ∈ Icc (-(hi + 1)) (hi + 1), |f y| ≤ Mf)
    (hf_hol : ∀ y₁ ∈ Icc (-(hi + 1)) (hi + 1), ∀ y₂ ∈ Icc (-(hi + 1)) (hi + 1),
      |f y₁ - f y₂| ≤ Hf * |y₁ - y₂| ^ (3 / 8 : ℝ)) :
    (∀ y, y ∉ Icc (-hi) hi → w y * f y = 0) ∧
    (∀ y, |w y * f y| ≤ Mw * Mf) ∧
    (∀ y₁ y₂, |w y₁ * f y₁ - w y₂ * f y₂| ≤ (2 * Mw * Mf + Mw * Hf + Lw * Mf) * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
  have hsupp : ∀ y, y ∉ Icc (-hi) hi → w y * f y = 0 := fun y hy => by rw [hw_supp y hy, zero_mul]
  have hbd : ∀ y, |w y * f y| ≤ Mw * Mf := fun y => by
    by_cases hy : y ∈ Icc (-hi) hi
    · rw [abs_mul]
      exact mul_le_mul (hw_bd y) (hf_bd y ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_nonneg _) hMw
    · rw [hsupp y hy, abs_zero]; positivity
  refine ⟨hsupp, hbd, fun y₁ y₂ => ?_⟩
  set h := |y₁ - y₂|
  by_cases hh1 : 1 ≤ h
  · have h38 : 1 ≤ h ^ (3 / 8 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    calc |w y₁ * f y₁ - w y₂ * f y₂|
        ≤ |w y₁ * f y₁| + |w y₂ * f y₂| := abs_sub _ _
      _ ≤ Mw * Mf + Mw * Mf := add_le_add (hbd y₁) (hbd y₂)
      _ = (2 * Mw * Mf) * 1 := by ring
      _ ≤ (2 * Mw * Mf + Mw * Hf + Lw * Mf) * h ^ (3 / 8 : ℝ) := by
          apply mul_le_mul _ h38 zero_le_one (by positivity)
          linarith [mul_nonneg hMw hHf, mul_nonneg hLw hMf]
  · push Not at hh1
    by_cases hmem : y₁ ∈ Icc (-hi) hi ∨ y₂ ∈ Icc (-hi) hi
    · -- Both `y₁, y₂ ∈ Icc (-(hi + 1)) (hi + 1)` since `|y₁ - y₂| < 1`
      have hdist := abs_le.mp hh1.le
      have hy1 : y₁ ∈ Icc (-(hi + 1)) (hi + 1) := by
        rcases hmem with h1 | h2
        · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hy2 : y₂ ∈ Icc (-(hi + 1)) (hi + 1) := by
        rcases hmem with h1 | h2
        · exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hw_lip : |w y₁ - w y₂| ≤ Lw * h := by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := w) (f' := deriv w) (s := Set.univ) (C := Lw)
          (fun t _ => (hw_cd.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt)
          (fun t _ => by rw [Real.norm_eq_abs]; exact hdw_bd t)
          convex_univ (mem_univ y₂) (mem_univ y₁)
        simpa [Real.norm_eq_abs, h] using hmvt
      have hh_le : h ≤ h ^ (3 / 8 : ℝ) := by
        by_cases h0 : h = 0
        · rw [h0, Real.zero_rpow (by norm_num)]
        · have hpos : 0 < h := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          calc h = h ^ (1 : ℝ) := (rpow_one h).symm
            _ ≤ h ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hh1.le (by norm_num)
      have hsplit : w y₁ * f y₁ - w y₂ * f y₂ = w y₁ * (f y₁ - f y₂) + (w y₁ - w y₂) * f y₂ := by ring
      rw [hsplit]
      calc |w y₁ * (f y₁ - f y₂) + (w y₁ - w y₂) * f y₂|
          ≤ |w y₁ * (f y₁ - f y₂)| + |(w y₁ - w y₂) * f y₂| := abs_add_le _ _
        _ = |w y₁| * |f y₁ - f y₂| + |w y₁ - w y₂| * |f y₂| := by rw [abs_mul, abs_mul]
        _ ≤ Mw * (Hf * h ^ (3 / 8 : ℝ)) + (Lw * h) * Mf :=
            add_le_add (mul_le_mul (hw_bd y₁) (hf_hol y₁ hy1 y₂ hy2) (abs_nonneg _) hMw)
              (mul_le_mul hw_lip (hf_bd y₂ hy2) (abs_nonneg _) (by positivity))
        _ ≤ Mw * (Hf * h ^ (3 / 8 : ℝ)) + (Lw * h ^ (3 / 8 : ℝ)) * Mf :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le hLw) hMf)
        _ = (Mw * Hf + Lw * Mf) * h ^ (3 / 8 : ℝ) := by ring
        _ ≤ (2 * Mw * Mf + Mw * Hf + Lw * Mf) * h ^ (3 / 8 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [mul_nonneg hMw hMf]
    · push Not at hmem
      rw [hsupp y₁ hmem.1, hsupp y₂ hmem.2, sub_self, abs_zero]
      positivity

/-- If `f` is `C¹` on `Ioo (-R) R` with `|f| ≤ M` and `|deriv f| ≤ L` on `Icc (-(hi+1)) (hi+1)`
(where `hi + 1 < R`), then `f` is `3/8`-Hölder on `Icc (-(hi+1)) (hi+1)` with constant `2 * M + L`. -/
private theorem holder38_of_deriv_bd {r M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf_diff : ∀ y ∈ Icc (-r) r, HasDerivAt f (deriv f y) y)
    (hf_bd : ∀ y ∈ Icc (-r) r, |f y| ≤ M) (hdf_bd : ∀ y ∈ Icc (-r) r, |deriv f y| ≤ L) :
    ∀ y₁ ∈ Icc (-r) r, ∀ y₂ ∈ Icc (-r) r, |f y₁ - f y₂| ≤ (2 * M + L) * |y₁ - y₂| ^ (3 / 8 : ℝ) := by
  intro y₁ hy₁ y₂ hy₂
  set h := |y₁ - y₂|
  by_cases hh1 : 1 ≤ h
  · have h38 : 1 ≤ h ^ (3 / 8 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    calc |f y₁ - f y₂| ≤ |f y₁| + |f y₂| := abs_sub _ _
      _ ≤ M + M := add_le_add (hf_bd y₁ hy₁) (hf_bd y₂ hy₂)
      _ = (2 * M) * 1 := by ring
      _ ≤ (2 * M + L) * h ^ (3 / 8 : ℝ) := mul_le_mul (by linarith) h38 zero_le_one (by positivity)
  · push Not at hh1
    have hlip : |f y₁ - f y₂| ≤ L * h := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := deriv f) (s := Icc (-r) r) (C := L)
        (fun t ht => (hf_diff t ht).hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hdf_bd t ht)
        (convex_Icc _ _) hy₂ hy₁
      simpa [Real.norm_eq_abs, h] using hmvt
    have hh_le : h ≤ h ^ (3 / 8 : ℝ) := by
      by_cases h0 : h = 0
      · rw [h0, Real.zero_rpow (by norm_num)]
      · have hpos : 0 < h := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
        calc h = h ^ (1 : ℝ) := (rpow_one h).symm
          _ ≤ h ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hh1.le (by norm_num)
    calc |f y₁ - f y₂| ≤ L * h := hlip
      _ ≤ L * h ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hh_le hL
      _ ≤ (2 * M + L) * h ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Part 4: The main `C^m` bootstrap for eigenpairs `(z, q, P)` -/

/-- Even convolution `GevRaw κ lo hi F y = ∫ y' in lo..hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * F y'`. -/
def GevRaw (κ lo hi : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in lo..hi, (gkerRaw κ (y - y') + gkerRaw κ (y + y')) * F y'

/-- Odd convolution `GodRaw κ lo hi F y = ∫ y' in lo..hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * F y'`. -/
def GodRaw (κ lo hi : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in lo..hi, (gkerRaw κ (y - y') - gkerRaw κ (y + y')) * F y'

/-- Identification of `gkerConv κ g_e` with `GevRaw` and `gkerConv κ g_o` with `GodRaw`. -/
private theorem gkerConv_even_odd_eq {lo hi κ : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hκ : 0 < κ)
    {F : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Icc lo hi))) (y : ℝ) :
    gkerConv κ (fun t => if t ∈ symE lo hi then F |t| else 0) y = GevRaw κ lo hi F |y| ∧
    gkerConv κ (fun t => if t ∈ symE lo hi then Real.sign t * F |t| else 0) y =
      Real.sign y * GodRaw κ lo hi F |y| := by
  -- Helper: `gkerRaw κ (y - t) * F |t|` is integrable on `Icc lo hi` and `Icc (-hi) (-lo)`
  have hB : 0 < max hi |y| + 1 := by positivity
  have hgL2 : ∀ z : ℝ, |z| ≤ max hi |y| + 1 →
      MemLp (fun t => gkerRaw κ (z - t)) 2 (volume.restrict (Icc (-(max hi |y| + 1)) (max hi |y| + 1))) :=
    fun z hz => (gkerRaw_L2_Icc hB hκ z (abs_le.mp hz)).1
  have hsub_pos : Icc lo hi ⊆ Icc (-(max hi |y| + 1)) (max hi |y| + 1) := fun t ht =>
    ⟨by linarith [ht.1, le_max_left hi |y|], by linarith [ht.2, le_max_left hi |y|]⟩
  have hsub_neg : Icc (-hi) (-lo) ⊆ Icc (-(max hi |y| + 1)) (max hi |y| + 1) := fun t ht =>
    ⟨by linarith [ht.1, le_max_left hi |y|], by linarith [ht.2, le_max_left hi |y|]⟩
  have hmem_pos : MemLp (fun t => gkerRaw κ (y - t)) 2 (volume.restrict (Icc lo hi)) :=
    (hgL2 y (by linarith [le_max_right hi |y|])).mono_measure (Measure.restrict_mono hsub_pos le_rfl)
  have hmem_neg_y : MemLp (fun t => gkerRaw κ (y + t)) 2 (volume.restrict (Icc lo hi)) := by
    have h1 := (hgL2 (-y) (by rw [abs_neg]; linarith [le_max_right hi |y|])).mono_measure
      (Measure.restrict_mono hsub_pos le_rfl)
    refine h1.ae_eq (Filter.Eventually.of_forall fun t => ?_)
    rw [show -y - t = -(y + t) by ring, gkerRaw_neg]
  have hF_abs_pos : MemLp (fun t => F |t|) 2 (volume.restrict (Icc lo hi)) :=
    hF.ae_eq ((ae_restrict_mem measurableSet_Icc).mono fun t ht => by
      dsimp only; rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)])
  have hi_pos : IntegrableOn (fun t => gkerRaw κ (y - t) * F |t|) (Icc lo hi) :=
    hmem_pos.integrable_mul hF_abs_pos
  have hi_pos_add : IntegrableOn (fun t => gkerRaw κ (y + t) * F |t|) (Icc lo hi) :=
    hmem_neg_y.integrable_mul hF_abs_pos
  have hi_neg : IntegrableOn (fun t => gkerRaw κ (y - t) * F |t|) (Icc (-hi) (-lo)) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -hi ≤ -lo)]
    have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hi_pos_add
    have h1 := h0.comp_sub_left 0
    simpa [sub_neg_eq_add, abs_neg, ← sub_eq_add_neg] using h1.symm
  have hsymE_eq : symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := symE_eq_union hlo
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
  have hsplit_gker : ∀ (s : ℝ → ℝ) (hs_pos : ∀ t ∈ Icc lo hi, s t = 1)
      (hs_neg : ∀ t ∈ Icc (-hi) (-lo), s t = -1 ∨ s t = 1)
      (cneg : ℝ) (hcneg : ∀ t ∈ Icc (-hi) (-lo), s t = cneg),
      gkerConv κ (fun t => if t ∈ symE lo hi then s t * F |t| else 0) y =
        ∫ t in lo..hi, (gkerRaw κ (y - t) + cneg * gkerRaw κ (y + t)) * F t := by
    intro s hs_pos _ cneg hcneg
    unfold gkerConv
    have hind : (fun t => gkerRaw κ (y - t) * (if t ∈ symE lo hi then s t * F |t| else 0)) =
        (symE lo hi).indicator (fun t => gkerRaw κ (y - t) * (s t * F |t|)) := by
      ext t; by_cases ht : t ∈ symE lo hi <;> simp [ht]
    rw [hind, integral_indicator (by rw [hsymE_eq]; exact measurableSet_Icc.union measurableSet_Icc)]
    have hp_int : IntegrableOn (fun t => gkerRaw κ (y - t) * (s t * F |t|)) (Icc lo hi) :=
      IntegrableOn.congr_fun hi_pos (fun t ht => by rw [hs_pos t ht, one_mul]) measurableSet_Icc
    have hn_int : IntegrableOn (fun t => gkerRaw κ (y - t) * (s t * F |t|)) (Icc (-hi) (-lo)) :=
      IntegrableOn.congr_fun (hi_neg.const_mul cneg) (fun t ht => by rw [hcneg t ht]; ring) measurableSet_Icc
    rw [hsymE_eq, setIntegral_union hdisj measurableSet_Icc hn_int hp_int]
    have h1 : (∫ t in Icc lo hi, gkerRaw κ (y - t) * (s t * F |t|)) =
        ∫ t in lo..hi, gkerRaw κ (y - t) * F t := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht
      rw [hs_pos t ht, one_mul, abs_of_pos (lt_of_lt_of_le hlo ht.1)]
    have h2 : (∫ t in Icc (-hi) (-lo), gkerRaw κ (y - t) * (s t * F |t|)) =
        ∫ t in lo..hi, (cneg * gkerRaw κ (y + t)) * F t := by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo)]
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun t => gkerRaw κ (y - t) * (s t * F |t|)) (a := lo) (b := hi)
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht
      have htneg : -t ∈ Icc (-hi) (-lo) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hcneg (-t) htneg, abs_neg, abs_of_pos (lt_of_lt_of_le hlo ht.1), sub_neg_eq_add]
      ring
    rw [h1, h2]
    have hi1 : IntervalIntegrable (fun t => gkerRaw κ (y - t) * F t) volume lo hi := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
      exact IntegrableOn.congr_fun hi_pos (fun t ht => by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]) measurableSet_Icc
    have hi2 : IntervalIntegrable (fun t => (cneg * gkerRaw κ (y + t)) * F t) volume lo hi := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le]
      exact IntegrableOn.congr_fun (hi_pos_add.const_mul cneg)
        (fun t ht => by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; ring) measurableSet_Icc
    rw [add_comm, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have h := hsplit_gker (fun _ => 1) (fun _ _ => rfl) (fun _ _ => Or.inr rfl) 1 (fun _ _ => rfl)
    simp only [one_mul] at h
    rw [h]; unfold GevRaw
    refine intervalIntegral.integral_congr fun t _ => ?_
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy, show -y - t = -(y + t) by ring, show -y + t = -(y - t) by ring,
        gkerRaw_neg, gkerRaw_neg]; ring
  · have h := hsplit_gker Real.sign (fun t ht => Real.sign_of_pos (lt_of_lt_of_le hlo ht.1))
      (fun t ht => Or.inl (Real.sign_of_neg (by linarith [ht.2]))) (-1)
      (fun t ht => Real.sign_of_neg (by linarith [ht.2]))
    rw [h]; unfold GodRaw
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy, abs_of_neg hy, show -y - t = -(y + t) by ring,
        show -y + t = -(y - t) by ring, gkerRaw_neg, gkerRaw_neg]; ring
    · rw [Real.sign_zero, abs_zero, zero_mul, zero_sub, zero_add, gkerRaw_neg]; ring
    · rw [Real.sign_of_pos hy, abs_of_pos hy]; ring

set_option maxHeartbeats 600000 in
/-- **Main `C^m` bootstrap theorem for eigenfunctions of `(𝒟, 𝒦)`:**
Given `φ, U` and `m : ℕ`, there exists `C_m > 0` such that for any `κ > 0`, `z ∈ (0, C_z]`, and
`q, Pv ∈ L²(lo, hi)` solving the critical system
`U q - φ Gev(φ q) = -z Pv` and `U Pv - φ God(φ Pv) = z q` a.e. on `[lo, hi]`,
there exist `ContDiff ℝ m` functions `F_re, F_im : ℝ → ℝ` agreeing on `symE lo hi` with
`z⁻¹ * waveFre` and `z⁻¹ * waveFim`, with all derivatives up to order `m` bounded by
`C_m * (1 + κ^{-1/8})^(2*m + 2) * √(2 ∫ q² + 2 ∫ Pv²)`. -/
theorem waveF_smooth_bootstrap {lo hi c C_z : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hc : 0 < c) (_hCz : 0 < C_z)
    {φ U : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_even : ∀ y, φ (-y) = φ y)
    (hφ_supp : ∀ y, y ∉ symE lo hi → φ y = 0)
    (hU_cd : ContDiff ℝ ∞ U) (hU_odd : ∀ y, U (-y) = -U y)
    (hU_lo : ∀ y ∈ Icc lo hi, c ≤ U y) (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (κ z : ℝ) (q Pv : ℝ → ℝ),
      0 < κ → 0 < z → z ≤ C_z →
      MemLp q 2 (volume.restrict (Icc lo hi)) →
      MemLp Pv 2 (volume.restrict (Icc lo hi)) →
      (∀ᵐ y ∂(volume.restrict (Icc lo hi)),
        U y * q y - φ y * GevRaw κ lo hi (fun t => φ t * q t) y = -z * Pv y) →
      (∀ᵐ y ∂(volume.restrict (Icc lo hi)),
        U y * Pv y - φ y * GodRaw κ lo hi (fun t => φ t * Pv t) y = z * q y) →
      ∃ F_re F_im : ℝ → ℝ,
        ContDiff ℝ (m : ℕ) F_re ∧ ContDiff ℝ (m : ℕ) F_im ∧
        (∀ y ∈ symE lo hi,
          F_re y = (GevRaw κ lo hi (fun t => φ t * q t) |y| * U y -
            z * (Real.sign y * GodRaw κ lo hi (fun t => φ t * Pv t) |y|)) / (U y ^ 2 + z ^ 2) ∧
          F_im y = (Real.sign y * GodRaw κ lo hi (fun t => φ t * Pv t) |y| * U y +
            z * GevRaw κ lo hi (fun t => φ t * q t) |y|) / (U y ^ 2 + z ^ 2)) ∧
        ∀ j ≤ m, ∀ y ∈ symE lo hi,
          |iteratedDeriv j F_re y| ≤ C_m * (1 + κ ^ (-(1 / 8 : ℝ))) ^ (2 * m + 2) *
            √(2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2)) ∧
          |iteratedDeriv j F_im y| ≤ C_m * (1 + κ ^ (-(1 / 8 : ℝ))) ^ (2 * m + 2) *
            √(2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2)) := by
  have hhi_pos : 0 < hi := lt_trans hlo hlt
  set R := hi + 1
  have hR : 0 < R := by positivity
  -- Step 0: Smooth cutoff `χ` and smooth `(z, y)` coefficient families `W_even, W_odd, Q1, Q2`
  obtain ⟨χ, hχ_cd, hχ_even, hχ_01, hχ_one, hχ_supp⟩ := exists_symE_cutoff hlo hlt hc hU_cd.continuous hU_odd hU_lo
  let D : ℝ × ℝ → ℝ := fun p => χ p.2 * (U p.2 ^ 2 + p.1 ^ 2) + (1 - χ p.2) * (c / 2) ^ 2
  have hD_pos : ∀ p : ℝ × ℝ, (c / 2) ^ 2 ≤ D p := fun p => by
    dsimp [D]
    have h01 := hχ_01 p.2
    by_cases hχ0 : χ p.2 = 0
    · rw [hχ0]; ring_nf; exact le_rfl
    · have hU2 : (c / 2) ^ 2 ≤ U p.2 ^ 2 := by
        rw [← sq_abs (U p.2)]
        exact pow_le_pow_left₀ (by positivity) (hχ_supp p.2 hχ0).2 2
      have h1 : (c / 2) ^ 2 ≤ U p.2 ^ 2 + p.1 ^ 2 := by linarith [sq_nonneg p.1]
      nlinarith
  have hD_ne : ∀ p : ℝ × ℝ, D p ≠ 0 := fun p =>
    ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos (half_pos hc)) (hD_pos p))
  have hD_cd : ContDiff ℝ ∞ D := by
    have hχ2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => χ p.2) := hχ_cd.comp contDiff_snd
    have hU2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.2) := hU_cd.comp contDiff_snd
    exact (hχ2.mul ((hU2.pow 2).add (contDiff_fst.pow 2))).add ((contDiff_const.sub hχ2).mul contDiff_const)
  have hD_eq : ∀ z : ℝ, ∀ y ∈ symE lo hi, D (z, y) = U y ^ 2 + z ^ 2 := fun z y hy => by
    dsimp [D]; rw [hχ_one y hy]; ring
  let pφ : ℝ → ℝ := fun y => Real.sign y * φ y ^ 2
  have hpφ_cd : ContDiff ℝ ∞ pφ :=
    signed_contDiff_of_zero_near_zero hlo (hφ_cd.pow 2) fun y hy => by
      rw [hφ_supp y (fun h => not_lt_of_ge h.1 hy)]; ring
  let We : ℝ × ℝ → ℝ := fun p => pφ p.2 * U p.2 / D p
  let Wo : ℝ × ℝ → ℝ := fun p => pφ p.2 * p.1 / D p
  let Q1 : ℝ × ℝ → ℝ := fun p => χ p.2 * U p.2 / D p
  let Q2 : ℝ × ℝ → ℝ := fun p => χ p.2 * p.1 / D p
  have hWe_cd : ContDiff ℝ ∞ We := ((hpφ_cd.comp contDiff_snd).mul (hU_cd.comp contDiff_snd)).div hD_cd hD_ne
  have hWo_cd : ContDiff ℝ ∞ Wo := ((hpφ_cd.comp contDiff_snd).mul contDiff_fst).div hD_cd hD_ne
  have hQ1_cd : ContDiff ℝ ∞ Q1 := ((hχ_cd.comp contDiff_snd).mul (hU_cd.comp contDiff_snd)).div hD_cd hD_ne
  have hQ2_cd : ContDiff ℝ ∞ Q2 := ((hχ_cd.comp contDiff_snd).mul contDiff_fst).div hD_cd hD_ne
  have hWe_supp : ∀ z y, y ∉ Icc (-hi) hi → We (z, y) = 0 := fun z y hy => by
    dsimp [We, pφ]; rw [hφ_supp y (fun h => hy (abs_le.mp h.2))]; simp
  have hWo_supp : ∀ z y, y ∉ Icc (-hi) hi → Wo (z, y) = 0 := fun z y hy => by
    dsimp [Wo, pφ]; rw [hφ_supp y (fun h => hy (abs_le.mp h.2))]; simp
  have hQ1_supp : ∀ z y, y ∉ Icc (-(hi + 1 / 2)) (hi + 1 / 2) → Q1 (z, y) = 0 := fun z y hy => by
    dsimp [Q1]
    by_cases hχ0 : χ y = 0
    · simp [hχ0]
    · exfalso; exact hy (Ioo_subset_Icc_self (hχ_supp y hχ0).1)
  have hQ2_supp : ∀ z y, y ∉ Icc (-(hi + 1 / 2)) (hi + 1 / 2) → Q2 (z, y) = 0 := fun z y hy => by
    dsimp [Q2]
    by_cases hχ0 : χ y = 0
    · simp [hχ0]
    · exfalso; exact hy (Ioo_subset_Icc_self (hχ_supp y hχ0).1)
  -- Uniform `C^{m+1}` bounds for `We, Wo, Q1, Q2` on `Icc 0 C_z ×ˢ Icc (-R) R`
  obtain ⟨MWe, hMWe_pos, hMWe⟩ := uniform_iteratedDeriv_bound_of_contDiff hWe_cd (C_z := C_z) (R := R) (m + 1)
  obtain ⟨MWo, hMWo_pos, hMWo⟩ := uniform_iteratedDeriv_bound_of_contDiff hWo_cd (C_z := C_z) (R := R) (m + 1)
  obtain ⟨MQ1, hMQ1_pos, hMQ1⟩ := uniform_iteratedDeriv_bound_of_contDiff hQ1_cd (C_z := C_z) (R := R) m
  obtain ⟨MQ2, hMQ2_pos, hMQ2⟩ := uniform_iteratedDeriv_bound_of_contDiff hQ2_cd (C_z := C_z) (R := R) m
  set MW := max MWe MWo
  have hMW_pos : 0 < MW := lt_of_lt_of_le hMWe_pos (le_max_left _ _)
  -- Global derivative bounds for `We (z, ·)` and `Wo (z, ·)` (vanishing outside `[-hi, hi]`)
  have hW_glob : ∀ z ∈ Icc (0 : ℝ) C_z, ∀ k ≤ m + 1, ∀ y : ℝ,
      |iteratedDeriv k (fun t => We (z, t)) y| ≤ MW ∧
      |iteratedDeriv k (fun t => Wo (z, t)) y| ≤ MW := by
    intro z hz k hk y
    by_cases hy : y ∈ Icc (-R) R
    · exact ⟨(hMWe z hz k hk y hy).trans (le_max_left _ _), (hMWo z hz k hk y hy).trans (le_max_right _ _)⟩
    · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
      have h0e : iteratedDeriv k (fun t => We (z, t)) y = 0 := by
        have heq : (fun t => We (z, t)) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht
          exact hWe_supp z t ht
        rw [heq.iteratedDeriv_eq]; simp
      have h0o : iteratedDeriv k (fun t => Wo (z, t)) y = 0 := by
        have heq : (fun t => Wo (z, t)) =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht
          exact hWo_supp z t ht
        rw [heq.iteratedDeriv_eq]; simp
      rw [h0e, h0o, abs_zero]; exact ⟨hMW_pos.le, hMW_pos.le⟩
  -- Constants from `GkerReg` on `[-R, R]` (for `gkerConv_sup_and_holder`) and on `[-(hi+1), hi+1]` (for `gkerConv_deriv_cont_and_bd`)
  obtain ⟨C_hol, hC_hol_pos, hGker_hol⟩ := gkerConv_sup_and_holder (R := R) hR
  obtain ⟨C_der, hC_der_pos, hGker_der_cb⟩ := gkerConv_deriv_cont_and_bd (R := R) hR
  -- Uniform bound on `|φ|` on `Icc lo hi`
  obtain ⟨Mφ', hMφ'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc lo hi) hφ_cd.continuous.continuousOn
  set Mφ := max Mφ' 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_bd : ∀ y ∈ Icc lo hi, |φ y| ≤ Mφ := fun y hy =>
    (show |φ y| ≤ Mφ' by simpa [Real.norm_eq_abs] using hMφ' y hy).trans (le_max_left _ _)
  -- Define inductive growth constant `B k` for `‖a^{(j)}‖, ‖b^{(j)}‖ ≤ B k * K^(2*k + 1) * N_0` on `Icc (-R) R`
  let B : ℕ → ℝ := Nat.rec
    (C_hol * Mφ + 1)
    (fun k Bk => max Bk
      (C_hol * √(2 * R) * (2 * (2 : ℝ) ^ (k + 1) * MW *
        max Bk (C_der * (10 * (2 : ℝ) ^ k * MW * Bk))) + 1))
  have hB_pos : ∀ k, 0 < B k := by
    intro k; induction k with
    | zero => dsimp [B]; positivity
    | succ k ih => dsimp [B]; exact lt_of_lt_of_le ih (le_max_left _ _)
  -- Final constant `C_m` for `F_re, F_im`
  set C_m := 2 * (2 : ℝ) ^ m * (max MQ1 MQ2) * B m + 1
  have hBm_pos : 0 < B m := hB_pos m
  refine ⟨C_m, by positivity, fun κ z q Pv hκ hz hzC hq hP heqD heqK => ?_⟩
  set K := 1 + κ ^ (-(1 / 8 : ℝ))
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [Real.rpow_nonneg hκ.le (-(1 / 8 : ℝ))]
  have hK_pos : 0 < K := by linarith
  set N0 := √(2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2))
  have hN0_nn : 0 ≤ N0 := sqrt_nonneg _
  -- Define `ge, go` and `a, b`
  let ge : ℝ → ℝ := fun y => if y ∈ symE lo hi then φ y * q |y| else 0
  let go : ℝ → ℝ := fun y => if y ∈ symE lo hi then Real.sign y * (φ y * Pv |y|) else 0
  let a : ℝ → ℝ := gkerConv κ ge
  let b : ℝ → ℝ := gkerConv κ go
  have hφq_L2 : MemLp (fun t => φ t * q t) 2 (volume.restrict (Icc lo hi)) := by
    refine (hq.norm.const_mul Mφ).mono'
      (hφ_cd.continuous.aestronglyMeasurable.mul hq.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ_bd t ht) (abs_nonneg _)
  have hφP_L2 : MemLp (fun t => φ t * Pv t) 2 (volume.restrict (Icc lo hi)) := by
    refine (hP.norm.const_mul Mφ).mono'
      (hφ_cd.continuous.aestronglyMeasurable.mul hP.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ_bd t ht) (abs_nonneg _)
  -- Connect `a, b` to `GevRaw, GodRaw`
  have hab_eq : ∀ y : ℝ, a y = GevRaw κ lo hi (fun t => φ t * q t) |y| ∧
      b y = Real.sign y * GodRaw κ lo hi (fun t => φ t * Pv t) |y| := by
    intro y
    have h1 := (gkerConv_even_odd_eq hlo hlt hκ hφq_L2 y).1
    have h2 := (gkerConv_even_odd_eq hlo hlt hκ hφP_L2 y).2
    have hge_eq : ge = fun t => if t ∈ symE lo hi then φ |t| * q |t| else 0 := by
      ext t; dsimp [ge]; split_ifs
      · rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, hφ_even t]
      · rfl
    have hgo_eq : go = fun t => if t ∈ symE lo hi then Real.sign t * (φ |t| * Pv |t|) else 0 := by
      ext t; dsimp [go]; split_ifs
      · rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]
        · rw [abs_of_nonpos ht, hφ_even t]
      · rfl
    exact ⟨by dsimp [a]; rw [hge_eq]; exact h1, by dsimp [b]; rw [hgo_eq]; exact h2⟩
  -- Key a.e. algebraic identity: `ge = We * a - Wo * b` and `go = We * b + Wo * a` a.e. on `ℝ`!
  let geT : ℝ → ℝ := fun y => We (z, y) * a y - Wo (z, y) * b y
  let goT : ℝ → ℝ := fun y => We (z, y) * b y + Wo (z, y) * a y
  have hae_pos : ∀ᵐ y ∂(volume.restrict (Icc lo hi)), ge y = geT y ∧ go y = goT y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, heqD, heqK] with y hy hD_y hK_y
    have hy_pos : 0 < y := lt_of_lt_of_le hlo hy.1
    have hy_sym : y ∈ symE lo hi := by
      rw [symE, mem_ofPred_eq, abs_of_pos hy_pos]; exact hy
    have hDval : D (z, y) = U y ^ 2 + z ^ 2 := hD_eq z y hy_sym
    have hDen_ne : U y ^ 2 + z ^ 2 ≠ 0 := by positivity
    have ha_y : a y = GevRaw κ lo hi (fun t => φ t * q t) y := by
      rw [(hab_eq y).1, abs_of_pos hy_pos]
    have hb_y : b y = GodRaw κ lo hi (fun t => φ t * Pv t) y := by
      rw [(hab_eq y).2, Real.sign_of_pos hy_pos, one_mul, abs_of_pos hy_pos]
    rw [← ha_y] at hD_y; rw [← hb_y] at hK_y
    have hq_sol : (U y ^ 2 + z ^ 2) * q y = φ y * (U y * a y - z * b y) := by
      linear_combination U y * hD_y - z * hK_y
    have hP_sol : (U y ^ 2 + z ^ 2) * Pv y = φ y * (U y * b y + z * a y) := by
      linear_combination z * hD_y + U y * hK_y
    have hge_y : ge y = φ y * q y := by dsimp [ge]; simp [hy_sym, abs_of_pos hy_pos]
    have hgo_y : go y = φ y * Pv y := by dsimp [go]; simp [hy_sym, Real.sign_of_pos hy_pos, abs_of_pos hy_pos]
    constructor
    · rw [hge_y]; dsimp [geT, We, Wo, pφ]
      rw [hDval, Real.sign_of_pos hy_pos, one_mul]
      field_simp [hDen_ne]
      linear_combination φ y * hq_sol
    · rw [hgo_y]; dsimp [goT, We, Wo, pφ]
      rw [hDval, Real.sign_of_pos hy_pos, one_mul]
      field_simp [hDen_ne]
      linear_combination φ y * hP_sol
  have hae_all : ge =ᵐ[volume] geT ∧ go =ᵐ[volume] goT := by
    have hparity : ∀ y : ℝ, ge (-y) = ge y ∧ go (-y) = -go y ∧ geT (-y) = geT y ∧ goT (-y) = -goT y := by
      intro y
      have hsym : (-y ∈ symE lo hi) ↔ (y ∈ symE lo hi) := by simp [symE]
      have ha_ev : a (-y) = a y := by rw [(hab_eq (-y)).1, (hab_eq y).1, abs_neg]
      have hb_od : b (-y) = -b y := by rw [(hab_eq (-y)).2, (hab_eq y).2, Real.sign_neg, abs_neg]; ring
      have hD_ev : D (z, -y) = D (z, y) := by dsimp [D]; rw [hχ_even, hU_odd, neg_sq]
      have hpφ_od : pφ (-y) = -pφ y := by dsimp [pφ]; rw [Real.sign_neg, hφ_even]; ring
      have hWe_ev : We (z, -y) = We (z, y) := by dsimp [We]; rw [hpφ_od, hU_odd, hD_ev]; ring
      have hWo_od : Wo (z, -y) = -Wo (z, y) := by dsimp [Wo]; rw [hpφ_od, hD_ev]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [ge]; by_cases hy : y ∈ symE lo hi
        · simp [hy, hsym.mpr hy, hφ_even, abs_neg]
        · simp [hy, mt hsym.mp hy]
      · dsimp [go]; by_cases hy : y ∈ symE lo hi
        · simp [hy, hsym.mpr hy, Real.sign_neg, hφ_even, abs_neg]
        · simp [hy, mt hsym.mp hy]
      · dsimp [geT]; rw [hWe_ev, hWo_od, ha_ev, hb_od]; ring
      · dsimp [goT]; rw [hWe_ev, hWo_od, ha_ev, hb_od]; ring
    have hae_neg : ∀ᵐ y ∂(volume.restrict (Icc (-hi) (-lo))), ge y = geT y ∧ go y = goT y := by
      have hnull : volume {y ∈ Icc lo hi | ¬ (ge y = geT y ∧ go y = goT y)} = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc] at hae_pos
        rw [ae_iff] at hae_pos
        exact measure_mono_null (fun y hy => by intro h; exact hy.2 (h hy.1)) hae_pos
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hsub : {y | ¬ (y ∈ Icc (-hi) (-lo) → ge y = geT y ∧ go y = goT y)} ⊆
          (fun t : ℝ => -t) '' {y ∈ Icc lo hi | ¬ (ge y = geT y ∧ go y = goT y)} := by
        intro y hy
        simp only [mem_ofPred_eq, not_imp] at hy
        refine ⟨-y, ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩, ?_⟩, neg_neg y⟩
        intro ⟨h1, h2⟩
        apply hy.2
        obtain ⟨p1, p2, p3, p4⟩ := hparity y
        exact ⟨by linarith, by linarith⟩
      refine measure_mono_null hsub ?_
      rw [show (fun t : ℝ => -t) '' _ = (fun t : ℝ => -t) ⁻¹' _ from
        congrFun (Set.image_eq_preimage_of_inverse (fun x => neg_neg x) (fun x => neg_neg x)) _]
      rw [Measure.measure_preimage_neg, hnull]
    have hsymE_eq : symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := symE_eq_union hlo
    have hboth : ∀ᵐ y ∂volume, ge y = geT y ∧ go y = goT y := by
      rw [ae_restrict_iff' measurableSet_Icc] at hae_pos hae_neg
      filter_upwards [hae_pos, hae_neg] with y hp hn
      by_cases hy : y ∈ symE lo hi
      · rw [hsymE_eq] at hy
        rcases hy with h1 | h2
        · exact hn h1
        · exact hp h2
      · have hge0 : ge y = 0 := by dsimp [ge]; simp [hy]
        have hgo0 : go y = 0 := by dsimp [go]; simp [hy]
        have hφ0 : φ y = 0 := hφ_supp y hy
        have hgeT0 : geT y = 0 := by dsimp [geT, We, Wo, pφ]; rw [hφ0]; simp
        have hgoT0 : goT y = 0 := by dsimp [goT, We, Wo, pφ]; rw [hφ0]; simp
        exact ⟨hge0.trans hgeT0.symm, hgo0.trans hgoT0.symm⟩
    exact ⟨hboth.mono fun _ h => h.1, hboth.mono fun _ h => h.2⟩
  have ha_eqT : a = gkerConv κ geT := funext fun y => integral_congr_ae (hae_all.1.mono fun t ht => by dsimp only; rw [ht])
  have hb_eqT : b = gkerConv κ goT := funext fun y => integral_congr_ae (hae_all.2.mono fun t ht => by dsimp only; rw [ht])
  -- `L²(Icc (-R) R)` membership and norm bounds for `ge` and `go`
  have hge_go_L2 :
      MemLp ge 2 (volume.restrict (Icc (-R) R)) ∧ √(∫ y in Icc (-R) R, ge y ^ 2) ≤ Mφ * N0 ∧
      MemLp go 2 (volume.restrict (Icc (-R) R)) ∧ √(∫ y in Icc (-R) R, go y ^ 2) ≤ Mφ * N0 := by
    have hsymE_sub : symE lo hi ⊆ Icc (-R) R := fun y hy => by
      have := abs_le.mp hy.2; exact ⟨by linarith, by linarith⟩
    have hsymE_eq : symE lo hi = Icc (-hi) (-lo) ∪ Icc lo hi := symE_eq_union hlo
    have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
      Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
    have hmk : ∀ (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Icc lo hi))) (s : ℝ → ℝ)
        (hs_meas : Measurable s) (hs_abs : ∀ t, |s t| ≤ 1),
        let g : ℝ → ℝ := fun y => if y ∈ symE lo hi then s y * (φ y * f |y|) else 0
        MemLp g 2 (volume.restrict (Icc (-R) R)) ∧
        (∫ y in Icc (-R) R, g y ^ 2) ≤ Mφ ^ 2 * (2 * ∫ t in lo..hi, f t ^ 2) := by
      intro f hf s hs_meas hs_abs g
      have hpos : MemLp (fun y => s y * (φ y * f |y|)) 2 (volume.restrict (Icc lo hi)) := by
        refine (hf.norm.const_mul Mφ).mono' ?_ ?_
        · have hf_abs : AEStronglyMeasurable (fun y => f |y|) (volume.restrict (Icc lo hi)) :=
            hf.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun y hy =>
              by dsimp only; rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)])
          exact hs_meas.aestronglyMeasurable.mul (hφ_cd.continuous.aestronglyMeasurable.mul hf_abs)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_of_pos (lt_of_lt_of_le hlo hy.1), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          calc |s y| * (|φ y| * |f y|) ≤ 1 * (Mφ * |f y|) :=
                mul_le_mul (hs_abs y) (mul_le_mul_of_nonneg_right (hφ_bd y hy) (abs_nonneg _)) (by positivity) zero_le_one
            _ = Mφ * |f y| := one_mul _
      have hneg_f : MemLp (fun y => f (-y)) 2 (volume.restrict (Icc (-hi) (-lo))) := by
        have h1 : MemLp ((Icc lo hi).indicator f) 2 volume :=
          (memLp_indicator_iff_restrict (s := Icc lo hi) measurableSet_Icc.nullMeasurableSet).mpr hf
        have h2 : MemLp (fun y => (Icc lo hi).indicator f (-y)) 2 volume :=
          h1.comp_measurePreserving (Measure.measurePreserving_neg volume)
        have h3 : MemLp ((Icc (-hi) (-lo)).indicator (fun y => f (-y))) 2 volume := by
          refine h2.ae_eq (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ Icc (-hi) (-lo)
          · have hny : -y ∈ Icc lo hi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
            simp [hy, hny]
          · have hny : -y ∉ Icc lo hi := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [hy, hny]
        exact (memLp_indicator_iff_restrict (s := Icc (-hi) (-lo)) measurableSet_Icc.nullMeasurableSet).mp h3
      have hneg : MemLp (fun y => s y * (φ y * f |y|)) 2 (volume.restrict (Icc (-hi) (-lo))) := by
        refine (hneg_f.norm.const_mul Mφ).mono' ?_ ?_
        · have hf_abs : AEStronglyMeasurable (fun y => f |y|) (volume.restrict (Icc (-hi) (-lo))) :=
            hneg_f.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun y hy =>
              by dsimp only; rw [abs_of_neg (by linarith [hy.2])])
          exact hs_meas.aestronglyMeasurable.mul (hφ_cd.continuous.aestronglyMeasurable.mul hf_abs)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          have hny : -y ∈ Icc lo hi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [abs_of_neg (by linarith [hy.2]), Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, ← hφ_even y]
          calc |s y| * (|φ (-y)| * |f (-y)|) ≤ 1 * (Mφ * |f (-y)|) :=
                mul_le_mul (hs_abs y) (mul_le_mul_of_nonneg_right (hφ_bd (-y) hny) (abs_nonneg _)) (by positivity) zero_le_one
            _ = Mφ * |f (-y)| := one_mul _
      have hg_mem_vol : MemLp g 2 volume := by
        have h1 : MemLp ((Icc lo hi).indicator (fun y => s y * (φ y * f |y|))) 2 volume :=
          (memLp_indicator_iff_restrict (s := Icc lo hi) measurableSet_Icc.nullMeasurableSet).mpr hpos
        have h2 : MemLp ((Icc (-hi) (-lo)).indicator (fun y => s y * (φ y * f |y|))) 2 volume :=
          (memLp_indicator_iff_restrict (s := Icc (-hi) (-lo)) measurableSet_Icc.nullMeasurableSet).mpr hneg
        refine (h1.add h2).ae_eq (Filter.Eventually.of_forall fun y => ?_)
        dsimp [g, Pi.add_apply]
        by_cases hp : y ∈ Icc lo hi
        · have hn : y ∉ Icc (-hi) (-lo) := fun h => by linarith [h.2, hp.1]
          have hs' : y ∈ symE lo hi := by rw [hsymE_eq]; exact Or.inr hp
          simp [hp, hn, hs']
        · by_cases hn : y ∈ Icc (-hi) (-lo)
          · have hs' : y ∈ symE lo hi := by rw [hsymE_eq]; exact Or.inl hn
            simp [hp, hn, hs']
          · have hs' : y ∉ symE lo hi := by rw [hsymE_eq]; rintro (h | h) <;> [exact hn h; exact hp h]
            simp [hp, hn, hs']
      refine ⟨hg_mem_vol.restrict (Icc (-R) R), ?_⟩
      have hind_sq : (∫ y in Icc (-R) R, g y ^ 2) =
          (∫ y in Icc (-hi) (-lo), (s y * (φ y * f |y|)) ^ 2) +
          (∫ y in Icc lo hi, (s y * (φ y * f |y|)) ^ 2) := by
        have h1 : (∫ y in Icc (-R) R, g y ^ 2) = ∫ y in symE lo hi, (s y * (φ y * f |y|)) ^ 2 := by
          rw [← integral_indicator measurableSet_Icc, ← integral_indicator (by rw [hsymE_eq]; exact measurableSet_Icc.union measurableSet_Icc)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ symE lo hi
          · rw [Set.indicator_of_mem (hsymE_sub hy), Set.indicator_of_mem hy]; simp [g, hy]
          · by_cases hR' : y ∈ Icc (-R) R
            · rw [Set.indicator_of_mem hR', Set.indicator_of_notMem hy]; simp [g, hy]
            · rw [Set.indicator_of_notMem hR', Set.indicator_of_notMem hy]
        rw [h1, hsymE_eq, setIntegral_union hdisj measurableSet_Icc hneg.integrable_sq hpos.integrable_sq]
      rw [hind_sq]
      have hpos_bd : (∫ y in Icc lo hi, (s y * (φ y * f |y|)) ^ 2) ≤ Mφ ^ 2 * ∫ t in lo..hi, f t ^ 2 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le,
          ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hlt.le
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hpos.integrable_sq)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr (hf.integrable_sq.const_mul _))
        intro y hy
        rw [abs_of_pos (lt_of_lt_of_le hlo hy.1), mul_pow, mul_pow]
        have hs1 : s y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hs_abs y, abs_nonneg (s y)]
        have hφ1 : φ y ^ 2 ≤ Mφ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y hy) 2
        calc s y ^ 2 * (φ y ^ 2 * f y ^ 2) ≤ 1 * (Mφ ^ 2 * f y ^ 2) :=
              mul_le_mul hs1 (mul_le_mul_of_nonneg_right hφ1 (sq_nonneg _)) (by positivity) zero_le_one
          _ = Mφ ^ 2 * f y ^ 2 := one_mul _
      have hneg_bd : (∫ y in Icc (-hi) (-lo), (s y * (φ y * f |y|)) ^ 2) ≤ Mφ ^ 2 * ∫ t in lo..hi, f t ^ 2 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith : -hi ≤ -lo)]
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun y => (s y * (φ y * f |y|)) ^ 2) (a := lo) (b := hi)
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        have hneg_ii : IntervalIntegrable (fun y => (s (-y) * (φ (-y) * f |-y|)) ^ 2) volume lo hi := by
          have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -hi ≤ -lo)).mpr hneg.integrable_sq
          simpa using (h0.comp_sub_left 0).symm
        apply intervalIntegral.integral_mono_on hlt.le hneg_ii
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr (hf.integrable_sq.const_mul _))
        intro y hy
        rw [abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1), hφ_even, mul_pow, mul_pow]
        have hs1 : s (-y) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hs_abs (-y), abs_nonneg (s (-y))]
        have hφ1 : φ y ^ 2 ≤ Mφ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y hy) 2
        calc s (-y) ^ 2 * (φ y ^ 2 * f y ^ 2) ≤ 1 * (Mφ ^ 2 * f y ^ 2) :=
              mul_le_mul hs1 (mul_le_mul_of_nonneg_right hφ1 (sq_nonneg _)) (by positivity) zero_le_one
          _ = Mφ ^ 2 * f y ^ 2 := one_mul _
      linarith
    have hq_nn : 0 ≤ ∫ t in lo..hi, q t ^ 2 := intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
    have hP_nn : 0 ≤ ∫ t in lo..hi, Pv t ^ 2 := intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
    obtain ⟨hge_m, hge_sq⟩ := hmk q hq (fun _ => 1) measurable_const (fun _ => by simp)
    obtain ⟨hgo_m, hgo_sq⟩ := hmk Pv hP Real.sign (by
      have : Real.sign = fun t => if 0 < t then (1 : ℝ) else if t < 0 then -1 else 0 := by
        ext t; rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht]; simp [not_lt.mpr ht.le, ht]
        · simp [Real.sign_zero]
        · rw [Real.sign_of_pos ht]; simp [ht]
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const))
      (fun t => by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht]; norm_num
        · simp
        · rw [Real.sign_of_pos ht]; norm_num)
    have hge_eq' : (fun y => if y ∈ symE lo hi then 1 * (φ y * q |y|) else 0) = ge := by ext y; simp [ge]
    rw [hge_eq'] at hge_m hge_sq
    refine ⟨hge_m, ?_, hgo_m, ?_⟩
    · have h1 : Mφ ^ 2 * (2 * ∫ t in lo..hi, q t ^ 2) ≤
          Mφ ^ 2 * (2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Mφ)
      calc √(∫ y in Icc (-R) R, ge y ^ 2)
          ≤ √(Mφ ^ 2 * (2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2))) :=
            sqrt_le_sqrt (hge_sq.trans h1)
        _ = Mφ * N0 := by dsimp [N0]; rw [sqrt_mul (sq_nonneg Mφ), sqrt_sq hMφ_pos.le]
    · have h1 : Mφ ^ 2 * (2 * ∫ t in lo..hi, Pv t ^ 2) ≤
          Mφ ^ 2 * (2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg Mφ)
      calc √(∫ y in Icc (-R) R, go y ^ 2)
          ≤ √(Mφ ^ 2 * (2 * (∫ t in lo..hi, q t ^ 2) + 2 * (∫ t in lo..hi, Pv t ^ 2))) :=
            sqrt_le_sqrt (hgo_sq.trans h1)
        _ = Mφ * N0 := by dsimp [N0]; rw [sqrt_mul (sq_nonneg Mφ), sqrt_sq hMφ_pos.le]
  -- Inductive Schauder bootstrap for `k ≤ m`!
  have hboot : ∀ k ≤ m,
      ContDiffOn ℝ (k : ℕ) a (Ioo (-R) R) ∧ ContDiffOn ℝ (k : ℕ) b (Ioo (-R) R) ∧
      (∀ j ≤ k, ∀ y ∈ Icc (-R) R,
        |iteratedDeriv j a y| ≤ B k * K ^ (2 * k + 1) * N0 ∧
        |iteratedDeriv j b y| ≤ B k * K ^ (2 * k + 1) * N0) ∧
      (∀ j ≤ k, ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
        |iteratedDeriv j a y₁ - iteratedDeriv j a y₂| ≤ B k * K ^ (2 * k + 1) * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) ∧
        |iteratedDeriv j b y₁ - iteratedDeriv j b y₂| ≤ B k * K ^ (2 * k + 1) * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hge_supp : ∀ y, y ∉ Icc (-R) R → ge y = 0 := fun y hy => by
        have hnot : y ∉ symE lo hi := fun h => hy ⟨by linarith [(abs_le.mp h.2).1], by linarith [(abs_le.mp h.2).2]⟩
        dsimp [ge]; simp [hnot]
      have hgo_supp : ∀ y, y ∉ Icc (-R) R → go y = 0 := fun y hy => by
        have hnot : y ∉ symE lo hi := fun h => hy ⟨by linarith [(abs_le.mp h.2).1], by linarith [(abs_le.mp h.2).2]⟩
        dsimp [go]; simp [hnot]
      obtain ⟨ha_sup, ha_hol⟩ := hGker_hol κ ge hκ hge_supp hge_go_L2.1
      obtain ⟨hb_sup, hb_hol⟩ := hGker_hol κ go hκ hgo_supp hge_go_L2.2.2.1
      have hB0_ge : C_hol * Mφ ≤ B 0 := by dsimp [B]; linarith
      have ha_sup' : ∀ y ∈ Icc (-R) R, |a y| ≤ B 0 * K ^ 1 * N0 := fun y hy => by
        rw [pow_one]
        calc |a y| ≤ C_hol * K * √(∫ y in Icc (-R) R, ge y ^ 2) := ha_sup y hy
          _ ≤ C_hol * K * (Mφ * N0) := mul_le_mul_of_nonneg_left hge_go_L2.2.1 (by positivity)
          _ = (C_hol * Mφ) * K * N0 := by ring
          _ ≤ B 0 * K * N0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0_ge hK_pos.le) hN0_nn
      have hb_sup' : ∀ y ∈ Icc (-R) R, |b y| ≤ B 0 * K ^ 1 * N0 := fun y hy => by
        rw [pow_one]
        calc |b y| ≤ C_hol * K * √(∫ y in Icc (-R) R, go y ^ 2) := hb_sup y hy
          _ ≤ C_hol * K * (Mφ * N0) := mul_le_mul_of_nonneg_left hge_go_L2.2.2.2 (by positivity)
          _ = (C_hol * Mφ) * K * N0 := by ring
          _ ≤ B 0 * K * N0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0_ge hK_pos.le) hN0_nn
      have ha_hol' : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
          |a y₁ - a y₂| ≤ B 0 * K ^ 1 * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) := fun y₁ hy₁ y₂ hy₂ => by
        rw [pow_one]
        calc |a y₁ - a y₂| ≤ C_hol * K * √(∫ y in Icc (-R) R, ge y ^ 2) * |y₁ - y₂| ^ (3 / 8 : ℝ) := ha_hol y₁ hy₁ y₂ hy₂
          _ ≤ C_hol * K * (Mφ * N0) * |y₁ - y₂| ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge_go_L2.2.1 (by positivity)) (by positivity)
          _ = (C_hol * Mφ) * K * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) := by ring
          _ ≤ B 0 * K * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0_ge hK_pos.le) hN0_nn) (by positivity)
      have hb_hol' : ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
          |b y₁ - b y₂| ≤ B 0 * K ^ 1 * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) := fun y₁ hy₁ y₂ hy₂ => by
        rw [pow_one]
        calc |b y₁ - b y₂| ≤ C_hol * K * √(∫ y in Icc (-R) R, go y ^ 2) * |y₁ - y₂| ^ (3 / 8 : ℝ) := hb_hol y₁ hy₁ y₂ hy₂
          _ ≤ C_hol * K * (Mφ * N0) * |y₁ - y₂| ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge_go_L2.2.2.2 (by positivity)) (by positivity)
          _ = (C_hol * Mφ) * K * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) := by ring
          _ ≤ B 0 * K * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB0_ge hK_pos.le) hN0_nn) (by positivity)
      have hcont_of_hol : ∀ f : ℝ → ℝ, (∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
          |f y₁ - f y₂| ≤ B 0 * K ^ 1 * N0 * |y₁ - y₂| ^ (3 / 8 : ℝ)) →
          ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) f (Ioo (-R) R) := by
        intro f hf
        rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero, Metric.continuousOn_iff]
        intro y hy ε hε
        set H0 := B 0 * K ^ 1 * N0 + 1
        have hB0_pos : 0 < B 0 := hB_pos 0
        have hH0 : 0 < H0 := by positivity
        refine ⟨min (min (y - (-R)) (R - y)) ((ε / H0) ^ (8 / 3 : ℝ)),
          lt_min (lt_min (by linarith [hy.1]) (by linarith [hy.2])) (by positivity), fun w hw hwy => ?_⟩
        rw [Real.dist_eq] at hwy ⊢
        have hpow : |w - y| ^ (3 / 8 : ℝ) < ε / H0 := by
          calc |w - y| ^ (3 / 8 : ℝ) < ((ε / H0) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) :=
                Real.rpow_lt_rpow (abs_nonneg _) (lt_of_lt_of_le hwy (min_le_right _ _)) (by norm_num)
            _ = ε / H0 := by rw [← Real.rpow_mul (by positivity)]; norm_num
        calc |f w - f y| ≤ B 0 * K ^ 1 * N0 * |w - y| ^ (3 / 8 : ℝ) := hf w (Ioo_subset_Icc_self hw) y (Ioo_subset_Icc_self hy)
          _ ≤ H0 * |w - y| ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_right (by dsimp [H0]; linarith) (by positivity)
          _ < H0 * (ε / H0) := mul_lt_mul_of_pos_left hpow hH0
          _ = ε := by field_simp
      refine ⟨hcont_of_hol a ha_hol', hcont_of_hol b hb_hol', fun j hj y hy => ?_, fun j hj y₁ hy₁ y₂ hy₂ => ?_⟩
      · have hj0 : j = 0 := Nat.le_zero.mp hj; subst hj0; simp only [iteratedDeriv_zero]; exact ⟨ha_sup' y hy, hb_sup' y hy⟩
      · have hj0 : j = 0 := Nat.le_zero.mp hj; subst hj0; simp only [iteratedDeriv_zero]; exact ⟨ha_hol' y₁ hy₁ y₂ hy₂, hb_hol' y₁ hy₁ y₂ hy₂⟩
    | succ k ih =>
      intro hk_le
      have hk_lt : k < m := Nat.lt_of_succ_le hk_le
      obtain ⟨ha_cd, hb_cd, hab_sup, hab_hol⟩ := ih hk_lt.le
      set Ak := B k * K ^ (2 * k + 1) * N0
      have hAk_nn : 0 ≤ Ak := by have := hB_pos k; positivity
      -- Smoothness of `We(z, ·)` and `Wo(z, ·)`
      have hWe_z_cd : ContDiff ℝ ∞ (fun t => We (z, t)) :=
        hWe_cd.comp (contDiff_const.prodMk contDiff_id)
      have hWo_z_cd : ContDiff ℝ ∞ (fun t => Wo (z, t)) :=
        hWo_cd.comp (contDiff_const.prodMk contDiff_id)
      -- Step 1: `geT, goT` are `ContDiff ℝ k` on `ℝ`, vanishing outside `Icc (-hi) hi`
      have hgeT_cd : ContDiff ℝ (k : ℕ) geT :=
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp))
          (hWe_supp z) ha_cd).sub
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp))
          (hWo_supp z) hb_cd)
      have hgoT_cd : ContDiff ℝ (k : ℕ) goT :=
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp))
          (hWe_supp z) hb_cd).add
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp))
          (hWo_supp z) ha_cd)
      have hgeT_supp : ∀ y, y ∉ Icc (-hi) hi → geT y = 0 := fun y hy => by
        dsimp [geT]; rw [hWe_supp z y hy, hWo_supp z y hy]; ring
      have hgoT_supp : ∀ y, y ∉ Icc (-hi) hi → goT y = 0 := fun y hy => by
        dsimp [goT]; rw [hWe_supp z y hy, hWo_supp z y hy]; ring
      -- Step 2: `iteratedDeriv k geT` and `iteratedDeriv k goT` vanish outside `[-hi, hi]`, are bounded by `2 * 2^k * MW * Ak`,
      -- and globally `3/8`-Hölder with constant `8 * 2^k * MW * Ak`
      have hleib_prod : ∀ (w f : ℝ → ℝ), ContDiff ℝ ∞ w → (∀ y, y ∉ Icc (-hi) hi → w y = 0) →
          (∀ r ≤ k + 1, ∀ y, |iteratedDeriv r w y| ≤ MW) →
          ContDiffOn ℝ (k : ℕ) f (Ioo (-R) R) →
          (∀ r ≤ k, ∀ y ∈ Icc (-R) R, |iteratedDeriv r f y| ≤ Ak) →
          (∀ r ≤ k, ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
            |iteratedDeriv r f y₁ - iteratedDeriv r f y₂| ≤ Ak * |y₁ - y₂| ^ (3 / 8 : ℝ)) →
          (∀ y, y ∉ Icc (-hi) hi → iteratedDeriv k (fun t => w t * f t) y = 0) ∧
          (∀ y, |iteratedDeriv k (fun t => w t * f t) y| ≤ (2 : ℝ) ^ k * MW * Ak) ∧
          (∀ y₁ y₂, |iteratedDeriv k (fun t => w t * f t) y₁ - iteratedDeriv k (fun t => w t * f t) y₂| ≤
            (4 * (2 : ℝ) ^ k * MW * Ak) * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
        intro w f hw_cd hw_supp hw_bd hf_cd hf_sup hf_hol
        have hwf_eq : ∀ y : ℝ, iteratedDeriv k (fun t => w t * f t) y =
            ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
              (iteratedDeriv i w y * iteratedDeriv (k - i) f y) := by
          intro y
          by_cases hy : y ∈ Ioo (-R) R
          · have hmul := iteratedDeriv_mul (n := k) (x := y) (f := w) (g := f)
              (hw_cd.of_le (by simp)).contDiffAt (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hy))
            change iteratedDeriv k (w * f) y = _
            rw [hmul]
            refine Finset.sum_congr rfl fun i _ => by ring
          · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
            have hwf0 : iteratedDeriv k (fun t => w t * f t) y = 0 := by
              have heq : (fun t => w t * f t) =ᶠ[𝓝 y] 0 := by
                filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht
                change w t * f t = 0
                rw [hw_supp t ht, zero_mul]
              rw [heq.iteratedDeriv_eq]; simp
            have hwi0 : ∀ i, iteratedDeriv i w y = 0 := fun i => by
              have heq : w =ᶠ[𝓝 y] 0 := by
                filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht; exact hw_supp t ht
              rw [heq.iteratedDeriv_eq]; simp
            rw [hwf0]; symm; exact Finset.sum_eq_zero fun i _ => by rw [hwi0 i, zero_mul, mul_zero]
        have hterm : ∀ i ∈ Finset.range (k + 1),
            (∀ y, y ∉ Icc (-hi) hi → iteratedDeriv i w y * iteratedDeriv (k - i) f y = 0) ∧
            (∀ y, |iteratedDeriv i w y * iteratedDeriv (k - i) f y| ≤ MW * Ak) ∧
            (∀ y₁ y₂, |iteratedDeriv i w y₁ * iteratedDeriv (k - i) f y₁ -
                iteratedDeriv i w y₂ * iteratedDeriv (k - i) f y₂| ≤
              (4 * MW * Ak) * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
          intro i hi_m
          have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
          have hwi_cd : ContDiff ℝ (1 : ℕ) (iteratedDeriv i w) :=
            (contDiff_infty_iteratedDeriv hw_cd i).of_le (by simp)
          have hwi_supp : ∀ y, y ∉ Icc (-hi) hi → iteratedDeriv i w y = 0 := fun y hy => by
            have heq : w =ᶠ[𝓝 y] 0 := by
              filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hy] with t ht; exact hw_supp t ht
            rw [heq.iteratedDeriv_eq]; simp
          have hdwi_bd : ∀ y, |deriv (iteratedDeriv i w) y| ≤ MW := fun y => by
            rw [← iteratedDeriv_succ]; exact hw_bd (i + 1) (by omega) y
          obtain ⟨hs, hb, hh⟩ := holder38_mul_of_supp hMW_pos.le hMW_pos.le hAk_nn hAk_nn
            hwi_cd hwi_supp (hw_bd i (by omega)) hdwi_bd
            (hf_sup (k - i) (by omega)) (hf_hol (k - i) (by omega))
          refine ⟨hs, hb, fun y₁ y₂ => (hh y₁ y₂).trans_eq (by ring)⟩
        have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        refine ⟨fun y hy => ?_, fun y => ?_, fun y₁ y₂ => ?_⟩
        · rw [hwf_eq y]; exact Finset.sum_eq_zero fun i hi_m => by rw [(hterm i hi_m).1 y hy, mul_zero]
        · rw [hwf_eq y]
          calc |∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (iteratedDeriv i w y * iteratedDeriv (k - i) f y)|
              ≤ ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) * (iteratedDeriv i w y * iteratedDeriv (k - i) f y)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (MW * Ak) := by
                apply Finset.sum_le_sum; intro i hi_m
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left ((hterm i hi_m).2.1 y) (Nat.cast_nonneg _)
            _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (MW * Ak) := (Finset.sum_mul _ _ _).symm
            _ = (2 : ℝ) ^ k * MW * Ak := by rw [hsum_choose]; ring
        · rw [hwf_eq y₁, hwf_eq y₂, ← Finset.sum_sub_distrib]
          calc |∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * (iteratedDeriv i w y₁ * iteratedDeriv (k - i) f y₁) -
                  (k.choose i : ℝ) * (iteratedDeriv i w y₂ * iteratedDeriv (k - i) f y₂))|
              ≤ ∑ i ∈ Finset.range (k + 1), |(k.choose i : ℝ) * (iteratedDeriv i w y₁ * iteratedDeriv (k - i) f y₁ -
                  iteratedDeriv i w y₂ * iteratedDeriv (k - i) f y₂)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                refine Finset.sum_congr rfl fun i _ => by ring_nf
            _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((4 * MW * Ak) * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
                apply Finset.sum_le_sum; intro i hi_m
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left ((hterm i hi_m).2.2 y₁ y₂) (Nat.cast_nonneg _)
            _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * ((4 * MW * Ak) * |y₁ - y₂| ^ (3 / 8 : ℝ)) :=
                (Finset.sum_mul _ _ _).symm
            _ = (4 * (2 : ℝ) ^ k * MW * Ak) * |y₁ - y₂| ^ (3 / 8 : ℝ) := by rw [hsum_choose]; ring
      obtain ⟨hWe_a_s, hWe_a_b, hWe_a_h⟩ := hleib_prod (fun t => We (z, t)) a hWe_z_cd (hWe_supp z)
        (fun r hr y => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) y).1) ha_cd
        (fun r hr y hy => (hab_sup r hr y hy).1) (fun r hr y₁ hy₁ y₂ hy₂ => (hab_hol r hr y₁ hy₁ y₂ hy₂).1)
      obtain ⟨hWo_b_s, hWo_b_b, hWo_b_h⟩ := hleib_prod (fun t => Wo (z, t)) b hWo_z_cd (hWo_supp z)
        (fun r hr y => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) y).2) hb_cd
        (fun r hr y hy => (hab_sup r hr y hy).2) (fun r hr y₁ hy₁ y₂ hy₂ => (hab_hol r hr y₁ hy₁ y₂ hy₂).2)
      obtain ⟨hWe_b_s, hWe_b_b, hWe_b_h⟩ := hleib_prod (fun t => We (z, t)) b hWe_z_cd (hWe_supp z)
        (fun r hr y => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) y).1) hb_cd
        (fun r hr y hy => (hab_sup r hr y hy).2) (fun r hr y₁ hy₁ y₂ hy₂ => (hab_hol r hr y₁ hy₁ y₂ hy₂).2)
      obtain ⟨hWo_a_s, hWo_a_b, hWo_a_h⟩ := hleib_prod (fun t => Wo (z, t)) a hWo_z_cd (hWo_supp z)
        (fun r hr y => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) y).2) ha_cd
        (fun r hr y hy => (hab_sup r hr y hy).1) (fun r hr y₁ hy₁ y₂ hy₂ => (hab_hol r hr y₁ hy₁ y₂ hy₂).1)
      have hgeT_k_eq : ∀ y, iteratedDeriv k geT y =
          iteratedDeriv k (fun t => We (z, t) * a t) y - iteratedDeriv k (fun t => Wo (z, t) * b t) y := fun y => by
        have h1 : ContDiff ℝ (k : ℕ) (fun t => We (z, t) * a t) :=
          contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp)) (hWe_supp z) ha_cd
        have h2 : ContDiff ℝ (k : ℕ) (fun t => Wo (z, t) * b t) :=
          contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp)) (hWo_supp z) hb_cd
        exact iteratedDeriv_sub h1.contDiffAt h2.contDiffAt
      have hgoT_k_eq : ∀ y, iteratedDeriv k goT y =
          iteratedDeriv k (fun t => We (z, t) * b t) y + iteratedDeriv k (fun t => Wo (z, t) * a t) y := fun y => by
        have h1 : ContDiff ℝ (k : ℕ) (fun t => We (z, t) * b t) :=
          contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp)) (hWe_supp z) hb_cd
        have h2 : ContDiff ℝ (k : ℕ) (fun t => Wo (z, t) * a t) :=
          contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp)) (hWo_supp z) ha_cd
        exact iteratedDeriv_add h1.contDiffAt h2.contDiffAt
      set Mg := 2 * (2 : ℝ) ^ k * MW * Ak
      set Hg := 8 * (2 : ℝ) ^ k * MW * Ak
      have hgeT_k_props :
          (∀ y, y ∉ Icc (-R) R → iteratedDeriv k geT y = 0) ∧
          (∀ y, |iteratedDeriv k geT y| ≤ Mg) ∧
          (∀ y₁ y₂, |iteratedDeriv k geT y₁ - iteratedDeriv k geT y₂| ≤ Hg * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
        refine ⟨fun y hy => ?_, fun y => ?_, fun y₁ y₂ => ?_⟩
        · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [hgeT_k_eq y, hWe_a_s y hnot, hWo_b_s y hnot, sub_self]
        · rw [hgeT_k_eq y]
          exact (abs_sub _ _).trans (by linarith [hWe_a_b y, hWo_b_b y])
        · rw [hgeT_k_eq y₁, hgeT_k_eq y₂]
          have htri : |(iteratedDeriv k (fun t => We (z, t) * a t) y₁ - iteratedDeriv k (fun t => Wo (z, t) * b t) y₁) -
              (iteratedDeriv k (fun t => We (z, t) * a t) y₂ - iteratedDeriv k (fun t => Wo (z, t) * b t) y₂)| ≤
              |iteratedDeriv k (fun t => We (z, t) * a t) y₁ - iteratedDeriv k (fun t => We (z, t) * a t) y₂| +
              |iteratedDeriv k (fun t => Wo (z, t) * b t) y₁ - iteratedDeriv k (fun t => Wo (z, t) * b t) y₂| := by
            have := abs_sub (iteratedDeriv k (fun t => We (z, t) * a t) y₁ - iteratedDeriv k (fun t => We (z, t) * a t) y₂)
              (iteratedDeriv k (fun t => Wo (z, t) * b t) y₁ - iteratedDeriv k (fun t => Wo (z, t) * b t) y₂)
            convert this using 2; ring
          have := add_le_add (hWe_a_h y₁ y₂) (hWo_b_h y₁ y₂)
          linarith
      have hgoT_k_props :
          (∀ y, y ∉ Icc (-R) R → iteratedDeriv k goT y = 0) ∧
          (∀ y, |iteratedDeriv k goT y| ≤ Mg) ∧
          (∀ y₁ y₂, |iteratedDeriv k goT y₁ - iteratedDeriv k goT y₂| ≤ Hg * |y₁ - y₂| ^ (3 / 8 : ℝ)) := by
        refine ⟨fun y hy => ?_, fun y => ?_, fun y₁ y₂ => ?_⟩
        · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [hgoT_k_eq y, hWe_b_s y hnot, hWo_a_s y hnot, add_zero]
        · rw [hgoT_k_eq y]
          exact (abs_add_le _ _).trans (by linarith [hWe_b_b y, hWo_a_b y])
        · rw [hgoT_k_eq y₁, hgoT_k_eq y₂]
          have htri : |(iteratedDeriv k (fun t => We (z, t) * b t) y₁ + iteratedDeriv k (fun t => Wo (z, t) * a t) y₁) -
              (iteratedDeriv k (fun t => We (z, t) * b t) y₂ + iteratedDeriv k (fun t => Wo (z, t) * a t) y₂)| ≤
              |iteratedDeriv k (fun t => We (z, t) * b t) y₁ - iteratedDeriv k (fun t => We (z, t) * b t) y₂| +
              |iteratedDeriv k (fun t => Wo (z, t) * a t) y₁ - iteratedDeriv k (fun t => Wo (z, t) * a t) y₂| := by
            have := abs_add_le (iteratedDeriv k (fun t => We (z, t) * b t) y₁ - iteratedDeriv k (fun t => We (z, t) * b t) y₂)
              (iteratedDeriv k (fun t => Wo (z, t) * a t) y₁ - iteratedDeriv k (fun t => Wo (z, t) * a t) y₂)
            convert this using 2; ring
          have := add_le_add (hWe_b_h y₁ y₂) (hWo_a_h y₁ y₂)
          linarith
      -- Step 3: `iteratedDeriv k a = gkerConv κ (iteratedDeriv k geT)` ⇒ `a, b` are `ContDiffOn ℝ (k + 1)` on `Ioo (-R) R`!
      have ha_k_eq : iteratedDeriv k a = gkerConv κ (iteratedDeriv k geT) := by
        rw [ha_eqT]
        exact iteratedDeriv_gkerConv hR hκ k geT hgeT_cd (fun y hy => hgeT_supp y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hb_k_eq : iteratedDeriv k b = gkerConv κ (iteratedDeriv k goT) := by
        rw [hb_eqT]
        exact iteratedDeriv_gkerConv hR hκ k goT hgoT_cd (fun y hy => hgoT_supp y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩)
      have ha_k_der : ∀ y ∈ Ioo (-R) R, HasDerivAt (iteratedDeriv k a) (gkerConvDeriv R κ (iteratedDeriv k geT) y) y := by
        intro y hy; rw [ha_k_eq]
        exact gkerConv_hasDerivAt_of_holder hR hκ (by positivity) (by positivity)
          hgeT_k_props.1 hgeT_k_props.2.1 hgeT_k_props.2.2 (Ioo_subset_Icc_self hy)
      have hb_k_der : ∀ y ∈ Ioo (-R) R, HasDerivAt (iteratedDeriv k b) (gkerConvDeriv R κ (iteratedDeriv k goT) y) y := by
        intro y hy; rw [hb_k_eq]
        exact gkerConv_hasDerivAt_of_holder hR hκ (by positivity) (by positivity)
          hgoT_k_props.1 hgoT_k_props.2.1 hgoT_k_props.2.2 (Ioo_subset_Icc_self hy)
      obtain ⟨ha_d_cont, ha_d_bd⟩ := hGker_der_cb κ Mg Hg (iteratedDeriv k geT) hκ (by positivity) (by positivity)
        hgeT_k_props.2.1 hgeT_k_props.2.2
      obtain ⟨hb_d_cont, hb_d_bd⟩ := hGker_der_cb κ Mg Hg (iteratedDeriv k goT) hκ (by positivity) (by positivity)
        hgoT_k_props.2.1 hgoT_k_props.2.2
      obtain ⟨ha_cd1, ha_val1⟩ := contDiffOn_succ_of_iteratedDeriv isOpen_Ioo k a
        (gkerConvDeriv R κ (iteratedDeriv k geT)) ha_cd ha_k_der (ha_d_cont.mono Ioo_subset_Icc_self)
      obtain ⟨hb_cd1, hb_val1⟩ := contDiffOn_succ_of_iteratedDeriv isOpen_Ioo k b
        (gkerConvDeriv R κ (iteratedDeriv k goT)) hb_cd hb_k_der (hb_d_cont.mono Ioo_subset_Icc_self)
      -- Step 4: Now `geT, goT` are `ContDiff ℝ (k + 1)` on `ℝ`, with bounded `(k+1)`-st derivative on `[-hi, hi]`!
      have hgeT_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) geT :=
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp))
          (hWe_supp z) ha_cd1).sub
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp))
          (hWo_supp z) hb_cd1)
      have hgoT_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) goT :=
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp))
          (hWe_supp z) hb_cd1).add
        (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp))
          (hWo_supp z) ha_cd1)
      set Ak_mid := max (B k) (C_der * (10 * (2 : ℝ) ^ k * MW * B k)) * K ^ (2 * k + 2) * N0
      have hAk_mid_nn : 0 ≤ Ak_mid := by have := hB_pos k; positivity
      have hab_ioo_bd : ∀ j ≤ k + 1, ∀ y ∈ Ioo (-R) R, |iteratedDeriv j a y| ≤ Ak_mid ∧ |iteratedDeriv j b y| ≤ Ak_mid := by
        intro j hj y hy
        rcases Nat.lt_or_eq_of_le hj with hlt' | rfl
        · have hj' : j ≤ k := Nat.lt_succ_iff.mp hlt'
          obtain ⟨h1, h2⟩ := hab_sup j hj' y (Ioo_subset_Icc_self hy)
          have hK_pow : K ^ (2 * k + 1) ≤ K ^ (2 * k + 2) :=
            pow_le_pow_right₀ hK_ge1 (by omega)
          have hle : B k * K ^ (2 * k + 1) * N0 ≤ Ak_mid := by
            dsimp [Ak_mid]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hK_pow (by positivity) (by have := hB_pos k; positivity)) hN0_nn
          exact ⟨h1.trans hle, h2.trans hle⟩
        · rw [ha_val1 y hy, hb_val1 y hy]
          have hK_pow : K * K ^ (2 * k + 1) = K ^ (2 * k + 2) := by rw [pow_succ']; ring
          have hle_const : C_der * K * (Hg + Mg) ≤ Ak_mid := by
            have hEq : C_der * K * (Hg + Mg) = (C_der * (10 * (2 : ℝ) ^ k * MW * B k)) * K ^ (2 * k + 2) * N0 := by
              dsimp [Hg, Mg, Ak]; rw [← hK_pow]; ring
            rw [hEq]; dsimp [Ak_mid]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hN0_nn
          exact ⟨(ha_d_bd y (Ioo_subset_Icc_self hy)).trans hle_const,
            (hb_d_bd y (Ioo_subset_Icc_self hy)).trans hle_const⟩
      -- Bound `iteratedDeriv (k + 1) geT` and `iteratedDeriv (k + 1) goT` on `ℝ` via Leibniz rule!
      set Mg1 := 2 * (2 : ℝ) ^ (k + 1) * MW * Ak_mid
      have hgeT_goT_k1_bd :
          (∀ y, y ∉ Icc (-R) R → iteratedDeriv (k + 1) geT y = 0 ∧ iteratedDeriv (k + 1) goT y = 0) ∧
          (∀ y, |iteratedDeriv (k + 1) geT y| ≤ Mg1 ∧ |iteratedDeriv (k + 1) goT y| ≤ Mg1) := by
        have hmul_k1 : ∀ (w f : ℝ → ℝ), ContDiff ℝ ∞ w → (∀ y, y ∉ Icc (-hi) hi → w y = 0) →
            (∀ r ≤ k + 1, ∀ y, |iteratedDeriv r w y| ≤ MW) →
            ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Ioo (-R) R) →
            (∀ r ≤ k + 1, ∀ y ∈ Ioo (-R) R, |iteratedDeriv r f y| ≤ Ak_mid) →
            ∀ y, |iteratedDeriv (k + 1) (fun t => w t * f t) y| ≤ (2 : ℝ) ^ (k + 1) * MW * Ak_mid := by
          intro w f hw_cd hw_supp hw_bd hf_cd hf_bd y
          by_cases hy : y ∈ Ioo (-R) R
          · have hmul := iteratedDeriv_mul (n := k + 1) (x := y) (f := w) (g := f)
              (hw_cd.of_le (by simp)).contDiffAt (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hy))
            change |iteratedDeriv (k + 1) (w * f) y| ≤ _
            rw [hmul]
            have hsum_choose : (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) = (2 : ℝ) ^ (k + 1) := by
              exact_mod_cast Nat.sum_range_choose (k + 1)
            calc |∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * iteratedDeriv i w y * iteratedDeriv (k + 1 - i) f y|
                ≤ ∑ i ∈ Finset.range (k + 2), |((k + 1).choose i : ℝ) * iteratedDeriv i w y * iteratedDeriv (k + 1 - i) f y| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ) * (MW * Ak_mid) := by
                  apply Finset.sum_le_sum; intro i hi_m
                  have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
                  rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul (hw_bd i hi_le y) (hf_bd (k + 1 - i) (by omega) y hy) (abs_nonneg _) hMW_pos.le)
                    (Nat.cast_nonneg _)
              _ = (∑ i ∈ Finset.range (k + 2), ((k + 1).choose i : ℝ)) * (MW * Ak_mid) := (Finset.sum_mul _ _ _).symm
              _ = (2 : ℝ) ^ (k + 1) * MW * Ak_mid := by rw [hsum_choose]; ring
          · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
            have h0 : iteratedDeriv (k + 1) (fun t => w t * f t) y = 0 := by
              have heq : (fun t => w t * f t) =ᶠ[𝓝 y] 0 := by
                filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht
                change w t * f t = 0
                rw [hw_supp t ht, zero_mul]
              rw [heq.iteratedDeriv_eq]; simp
            rw [h0, abs_zero]; positivity
        refine ⟨fun y hy => ?_, fun y => ?_⟩
        · have hnot : y ∉ Icc (-hi) hi := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
          have h1 : geT =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht; exact hgeT_supp t ht
          have h2 : goT =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hnot] with t ht; exact hgoT_supp t ht
          rw [h1.iteratedDeriv_eq, h2.iteratedDeriv_eq]; simp
        · have hWe_a_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t => We (z, t) * a t) :=
            contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp)) (hWe_supp z) ha_cd1
          have hWo_b_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t => Wo (z, t) * b t) :=
            contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp)) (hWo_supp z) hb_cd1
          have hWe_b_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t => We (z, t) * b t) :=
            contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWe_z_cd.of_le (by simp)) (hWe_supp z) hb_cd1
          have hWo_a_cd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t => Wo (z, t) * a t) :=
            contDiff_mul_of_supp_and_contDiffOn (by linarith : hi < R) (hWo_z_cd.of_le (by simp)) (hWo_supp z) ha_cd1
          have he_sub : iteratedDeriv (k + 1) geT y =
              iteratedDeriv (k + 1) (fun t => We (z, t) * a t) y - iteratedDeriv (k + 1) (fun t => Wo (z, t) * b t) y :=
            iteratedDeriv_sub hWe_a_cd1.contDiffAt hWo_b_cd1.contDiffAt
          have ho_add : iteratedDeriv (k + 1) goT y =
              iteratedDeriv (k + 1) (fun t => We (z, t) * b t) y + iteratedDeriv (k + 1) (fun t => Wo (z, t) * a t) y :=
            iteratedDeriv_add hWe_b_cd1.contDiffAt hWo_a_cd1.contDiffAt
          have b1 := hmul_k1 (fun t => We (z, t)) a hWe_z_cd (hWe_supp z)
            (fun r hr t => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) t).1) ha_cd1 (fun r hr t ht => (hab_ioo_bd r hr t ht).1) y
          have b2 := hmul_k1 (fun t => Wo (z, t)) b hWo_z_cd (hWo_supp z)
            (fun r hr t => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) t).2) hb_cd1 (fun r hr t ht => (hab_ioo_bd r hr t ht).2) y
          have b3 := hmul_k1 (fun t => We (z, t)) b hWe_z_cd (hWe_supp z)
            (fun r hr t => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) t).1) hb_cd1 (fun r hr t ht => (hab_ioo_bd r hr t ht).2) y
          have b4 := hmul_k1 (fun t => Wo (z, t)) a hWo_z_cd (hWo_supp z)
            (fun r hr t => (hW_glob z ⟨hz.le, hzC⟩ r (by omega) t).2) ha_cd1 (fun r hr t ht => (hab_ioo_bd r hr t ht).1) y
          exact ⟨by rw [he_sub]; exact (abs_sub _ _).trans (by dsimp [Mg1]; linarith),
            by rw [ho_add]; exact (abs_add_le _ _).trans (by dsimp [Mg1]; linarith)⟩
      -- Step 5: `iteratedDeriv (k + 1) a = gkerConv κ (iteratedDeriv (k + 1) geT)` ⇒ sup & `3/8`-Hölder on `Icc (-R) R`!
      have ha_k1_eq : iteratedDeriv (k + 1) a = gkerConv κ (iteratedDeriv (k + 1) geT) := by
        rw [ha_eqT]
        exact iteratedDeriv_gkerConv hR hκ (k + 1) geT hgeT_cd1
          (fun y hy => hgeT_supp y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hb_k1_eq : iteratedDeriv (k + 1) b = gkerConv κ (iteratedDeriv (k + 1) goT) := by
        rw [hb_eqT]
        exact iteratedDeriv_gkerConv hR hκ (k + 1) goT hgoT_cd1
          (fun y hy => hgoT_supp y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩)
      have hgeT_k1_L2 : MemLp (iteratedDeriv (k + 1) geT) 2 (volume.restrict (Icc (-R) R)) ∧
          √(∫ y in Icc (-R) R, iteratedDeriv (k + 1) geT y ^ 2) ≤ √(2 * R) * Mg1 := by
        have hcont : Continuous (iteratedDeriv (k + 1) geT) := hgeT_cd1.continuous_iteratedDeriv (k + 1) (by simp)
        have hfin : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp [Real.volume_Icc]⟩
        have hmem : MemLp (iteratedDeriv (k + 1) geT) 2 (volume.restrict (Icc (-R) R)) :=
          MemLp.of_bound hcont.aestronglyMeasurable Mg1
            (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact (hgeT_goT_k1_bd.2 y).1)
        refine ⟨hmem, ?_⟩
        have hsq : (∫ y in Icc (-R) R, iteratedDeriv (k + 1) geT y ^ 2) ≤ (2 * R) * Mg1 ^ 2 := by
          calc (∫ y in Icc (-R) R, iteratedDeriv (k + 1) geT y ^ 2)
              ≤ ∫ _ in Icc (-R) R, Mg1 ^ 2 := by
                apply setIntegral_mono_on hmem.integrable_sq (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                intro y _; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgeT_goT_k1_bd.2 y).1 2
            _ = (2 * R) * Mg1 ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
                ring
        calc √(∫ y in Icc (-R) R, iteratedDeriv (k + 1) geT y ^ 2) ≤ √((2 * R) * Mg1 ^ 2) := sqrt_le_sqrt hsq
          _ = √(2 * R) * Mg1 := by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
      have hgoT_k1_L2 : MemLp (iteratedDeriv (k + 1) goT) 2 (volume.restrict (Icc (-R) R)) ∧
          √(∫ y in Icc (-R) R, iteratedDeriv (k + 1) goT y ^ 2) ≤ √(2 * R) * Mg1 := by
        have hcont : Continuous (iteratedDeriv (k + 1) goT) := hgoT_cd1.continuous_iteratedDeriv (k + 1) (by simp)
        have hfin : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp [Real.volume_Icc]⟩
        have hmem : MemLp (iteratedDeriv (k + 1) goT) 2 (volume.restrict (Icc (-R) R)) :=
          MemLp.of_bound hcont.aestronglyMeasurable Mg1
            (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact (hgeT_goT_k1_bd.2 y).2)
        refine ⟨hmem, ?_⟩
        have hsq : (∫ y in Icc (-R) R, iteratedDeriv (k + 1) goT y ^ 2) ≤ (2 * R) * Mg1 ^ 2 := by
          calc (∫ y in Icc (-R) R, iteratedDeriv (k + 1) goT y ^ 2)
              ≤ ∫ _ in Icc (-R) R, Mg1 ^ 2 := by
                apply setIntegral_mono_on hmem.integrable_sq (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                intro y _; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgeT_goT_k1_bd.2 y).2 2
            _ = (2 * R) * Mg1 ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
                ring
        calc √(∫ y in Icc (-R) R, iteratedDeriv (k + 1) goT y ^ 2) ≤ √((2 * R) * Mg1 ^ 2) := sqrt_le_sqrt hsq
          _ = √(2 * R) * Mg1 := by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
      obtain ⟨ha1_sup, ha1_hol⟩ := hGker_hol κ (iteratedDeriv (k + 1) geT) hκ
        (fun y hy => (hgeT_goT_k1_bd.1 y hy).1) hgeT_k1_L2.1
      obtain ⟨hb1_sup, hb1_hol⟩ := hGker_hol κ (iteratedDeriv (k + 1) goT) hκ
        (fun y hy => (hgeT_goT_k1_bd.1 y hy).2) hgoT_k1_L2.1
      have hB_step_new : C_hol * K * (√(2 * R) * Mg1) ≤ B (k + 1) * K ^ (2 * (k + 1) + 1) * N0 := by
        have hK_exp : K * K ^ (2 * k + 2) = K ^ (2 * (k + 1) + 1) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ']; ring
        have hEq : C_hol * K * (√(2 * R) * Mg1) =
            (C_hol * √(2 * R) * (2 * (2 : ℝ) ^ (k + 1) * MW *
              max (B k) (C_der * (10 * (2 : ℝ) ^ k * MW * B k)))) * K ^ (2 * (k + 1) + 1) * N0 := by
          dsimp [Mg1, Ak_mid]; rw [← hK_exp]; ring
        rw [hEq]
        have hle : C_hol * √(2 * R) * (2 * (2 : ℝ) ^ (k + 1) * MW *
            max (B k) (C_der * (10 * (2 : ℝ) ^ k * MW * B k))) ≤ B (k + 1) := by
          dsimp [B]; exact le_trans (by linarith) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hN0_nn
      have hB_step_old : B k * K ^ (2 * k + 1) * N0 ≤ B (k + 1) * K ^ (2 * (k + 1) + 1) * N0 := by
        have hB_mono : B k ≤ B (k + 1) := by dsimp [B]; exact le_max_left _ _
        have hK_mono : K ^ (2 * k + 1) ≤ K ^ (2 * (k + 1) + 1) :=
          pow_le_pow_right₀ hK_ge1 (by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hB_mono hK_mono (by positivity) (hB_pos (k + 1)).le) hN0_nn
      refine ⟨ha_cd1, hb_cd1, fun j hj y hy => ?_, fun j hj y₁ hy₁ y₂ hy₂ => ?_⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt' | rfl
        · obtain ⟨h1, h2⟩ := hab_sup j (Nat.lt_succ_iff.mp hlt') y hy
          exact ⟨h1.trans hB_step_old, h2.trans hB_step_old⟩
        · rw [ha_k1_eq, hb_k1_eq]
          exact ⟨(ha1_sup y hy).trans ((mul_le_mul_of_nonneg_left hgeT_k1_L2.2 (by positivity)).trans hB_step_new),
            (hb1_sup y hy).trans ((mul_le_mul_of_nonneg_left hgoT_k1_L2.2 (by positivity)).trans hB_step_new)⟩
      · rcases Nat.lt_or_eq_of_le hj with hlt' | rfl
        · obtain ⟨h1, h2⟩ := hab_hol j (Nat.lt_succ_iff.mp hlt') y₁ hy₁ y₂ hy₂
          exact ⟨h1.trans (mul_le_mul_of_nonneg_right hB_step_old (by positivity)),
            h2.trans (mul_le_mul_of_nonneg_right hB_step_old (by positivity))⟩
        · rw [ha_k1_eq, hb_k1_eq]
          exact ⟨(ha1_hol y₁ hy₁ y₂ hy₂).trans
              (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hgeT_k1_L2.2 (by positivity)).trans hB_step_new) (by positivity)),
            (hb1_hol y₁ hy₁ y₂ hy₂).trans
              (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hgoT_k1_L2.2 (by positivity)).trans hB_step_new) (by positivity))⟩
  -- Assemble `F_re = Q1 * a - Q2 * b` and `F_im = Q1 * b + Q2 * a`
  obtain ⟨ha_cdm, hb_cdm, hab_supm, _⟩ := hboot m le_rfl
  let F_re : ℝ → ℝ := fun y => Q1 (z, y) * a y - Q2 (z, y) * b y
  let F_im : ℝ → ℝ := fun y => Q1 (z, y) * b y + Q2 (z, y) * a y
  have hQ1_z_cd : ContDiff ℝ ∞ (fun t => Q1 (z, t)) := hQ1_cd.comp (contDiff_const.prodMk contDiff_id)
  have hQ2_z_cd : ContDiff ℝ ∞ (fun t => Q2 (z, t)) := hQ2_cd.comp (contDiff_const.prodMk contDiff_id)
  have hFre_cd : ContDiff ℝ (m : ℕ) F_re :=
    (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ1_z_cd.of_le (by simp))
      (hQ1_supp z) ha_cdm).sub
    (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ2_z_cd.of_le (by simp))
      (hQ2_supp z) hb_cdm)
  have hFim_cd : ContDiff ℝ (m : ℕ) F_im :=
    (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ1_z_cd.of_le (by simp))
      (hQ1_supp z) hb_cdm).add
    (contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ2_z_cd.of_le (by simp))
      (hQ2_supp z) ha_cdm)
  refine ⟨F_re, F_im, hFre_cd, hFim_cd, ?_, ?_⟩
  · intro y hy
    have hDval := hD_eq z y hy
    have hχ1 := hχ_one y hy
    obtain ⟨ha_y, hb_y⟩ := hab_eq y
    dsimp [F_re, F_im, Q1, Q2]
    rw [hχ1, one_mul, hDval, ha_y, hb_y]
    exact ⟨by ring, by ring⟩
  · intro j hj y hy
    have hy_ioo : y ∈ Ioo (-R) R := by
      have := abs_le.mp hy.2; exact ⟨by linarith, by linarith⟩
    have hy_icc : y ∈ Icc (-R) R := Ioo_subset_Icc_self hy_ioo
    have hQ_prod_bd : ∀ (Q : ℝ × ℝ → ℝ) (hQ_cd : ContDiff ℝ ∞ Q)
        (hQ_supp : ∀ t, t ∉ Icc (-(hi + 1 / 2)) (hi + 1 / 2) → Q (z, t) = 0)
        (hQ_bd : ∀ r ≤ m, ∀ t ∈ Icc (-R) R, |iteratedDeriv r (fun s => Q (z, s)) t| ≤ max MQ1 MQ2)
        (f : ℝ → ℝ) (hf_cd : ContDiffOn ℝ (m : ℕ) f (Ioo (-R) R))
        (hf_bd : ∀ r ≤ m, |iteratedDeriv r f y| ≤ B m * K ^ (2 * m + 1) * N0),
        |iteratedDeriv j (fun t => Q (z, t) * f t) y| ≤
          (2 : ℝ) ^ m * (max MQ1 MQ2) * B m * K ^ (2 * m + 2) * N0 := by
      intro Q hQ_cd _ hQ_bd f hf_cd hf_bd
      have hQz : ContDiff ℝ ∞ (fun t => Q (z, t)) := hQ_cd.comp (contDiff_const.prodMk contDiff_id)
      have hmul := iteratedDeriv_mul (n := j) (x := y) (f := fun t => Q (z, t)) (g := f)
        (hQz.of_le (by simp)).contDiffAt ((hf_cd.of_le (by norm_cast)).contDiffAt (isOpen_Ioo.mem_nhds hy_ioo))
      change |iteratedDeriv j ((fun t => Q (z, t)) * f) y| ≤ _
      rw [hmul]
      have hsum_choose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      have h2_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
      have hK_le : K ^ (2 * m + 1) ≤ K ^ (2 * m + 2) := pow_le_pow_right₀ hK_ge1 (by omega)
      calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i (fun t => Q (z, t)) y * iteratedDeriv (j - i) f y|
          ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i (fun t => Q (z, t)) y * iteratedDeriv (j - i) f y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (max MQ1 MQ2 * (B m * K ^ (2 * m + 1) * N0)) := by
            apply Finset.sum_le_sum; intro i hi_m
            have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
            rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hQ_bd i (by omega) y hy_icc) (hf_bd (j - i) (by omega)) (abs_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ j * (max MQ1 MQ2 * (B m * K ^ (2 * m + 1) * N0)) := by rw [← Finset.sum_mul, hsum_choose]
        _ ≤ (2 : ℝ) ^ m * (max MQ1 MQ2 * (B m * K ^ (2 * m + 2) * N0)) := by
            apply mul_le_mul h2_le _ (by have := hB_pos m; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (hB_pos m).le) hN0_nn) (by positivity)
        _ = (2 : ℝ) ^ m * max MQ1 MQ2 * B m * K ^ (2 * m + 2) * N0 := by ring
    have hQ1a_cd : ContDiff ℝ (m : ℕ) (fun t => Q1 (z, t) * a t) :=
      contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ1_z_cd.of_le (by simp)) (hQ1_supp z) ha_cdm
    have hQ2b_cd : ContDiff ℝ (m : ℕ) (fun t => Q2 (z, t) * b t) :=
      contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ2_z_cd.of_le (by simp)) (hQ2_supp z) hb_cdm
    have hQ1b_cd : ContDiff ℝ (m : ℕ) (fun t => Q1 (z, t) * b t) :=
      contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ1_z_cd.of_le (by simp)) (hQ1_supp z) hb_cdm
    have hQ2a_cd : ContDiff ℝ (m : ℕ) (fun t => Q2 (z, t) * a t) :=
      contDiff_mul_of_supp_and_contDiffOn (by linarith : hi + 1 / 2 < R) (hQ2_z_cd.of_le (by simp)) (hQ2_supp z) ha_cdm
    have b1 := hQ_prod_bd Q1 hQ1_cd (hQ1_supp z) (fun r hr t ht => (hMQ1 z ⟨hz.le, hzC⟩ r hr t ht).trans (le_max_left _ _))
      a ha_cdm (fun r hr => (hab_supm r hr y hy_icc).1)
    have b2 := hQ_prod_bd Q2 hQ2_cd (hQ2_supp z) (fun r hr t ht => (hMQ2 z ⟨hz.le, hzC⟩ r hr t ht).trans (le_max_right _ _))
      b hb_cdm (fun r hr => (hab_supm r hr y hy_icc).2)
    have b3 := hQ_prod_bd Q1 hQ1_cd (hQ1_supp z) (fun r hr t ht => (hMQ1 z ⟨hz.le, hzC⟩ r hr t ht).trans (le_max_left _ _))
      b hb_cdm (fun r hr => (hab_supm r hr y hy_icc).2)
    have b4 := hQ_prod_bd Q2 hQ2_cd (hQ2_supp z) (fun r hr t ht => (hMQ2 z ⟨hz.le, hzC⟩ r hr t ht).trans (le_max_right _ _))
      a ha_cdm (fun r hr => (hab_supm r hr y hy_icc).1)
    have hre_sub : iteratedDeriv j F_re y =
        iteratedDeriv j (fun t => Q1 (z, t) * a t) y - iteratedDeriv j (fun t => Q2 (z, t) * b t) y :=
      iteratedDeriv_sub ((hQ1a_cd.of_le (by norm_cast)).contDiffAt) ((hQ2b_cd.of_le (by norm_cast)).contDiffAt)
    have him_add : iteratedDeriv j F_im y =
        iteratedDeriv j (fun t => Q1 (z, t) * b t) y + iteratedDeriv j (fun t => Q2 (z, t) * a t) y :=
      iteratedDeriv_add ((hQ1b_cd.of_le (by norm_cast)).contDiffAt) ((hQ2a_cd.of_le (by norm_cast)).contDiffAt)
    have hCm_le : 2 * ((2 : ℝ) ^ m * max MQ1 MQ2 * B m * K ^ (2 * m + 2) * N0) ≤ C_m * K ^ (2 * m + 2) * N0 := by
      have h1 : 2 * (2 : ℝ) ^ m * max MQ1 MQ2 * B m ≤ C_m := by dsimp [C_m]; linarith
      calc 2 * ((2 : ℝ) ^ m * max MQ1 MQ2 * B m * K ^ (2 * m + 2) * N0)
          = (2 * (2 : ℝ) ^ m * max MQ1 MQ2 * B m) * K ^ (2 * m + 2) * N0 := by ring
        _ ≤ C_m * K ^ (2 * m + 2) * N0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hN0_nn
    exact ⟨by rw [hre_sub]; exact (abs_sub _ _).trans (by linarith),
      by rw [him_add]; exact (abs_add_le _ _).trans (by linarith)⟩

end SQG.PassageAux
