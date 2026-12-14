/-
Sobolev density for `ZeroExt` functions and period-uniform 2D Sobolev embedding `H^m ↪ C^{m-2}`
on the cylinder `ℝ / Pℤ × E` (`E = [-hi, -lo] ∪ [lo, hi]`), with constants independent of
`P ≥ P₀ > 0`.

Provides:
1. `ZeroExtCyl` integration by parts against arbitrary smooth `P`-periodic test functions
   (no boundary vanishing required) via a smooth boundary collar cutoff + `(m-1)`-step Taylor
   decay near `∂E`, and outward-dilation test-function approximation
   `exists_test_HmJ_approx_of_zeroExt`.
2. Explicit 2D rectangle `H² ↪ L^∞` (`abs_le_H2_rect`) and period-uniform `H^m ↪ C^{m-2}`
   Sobolev embedding (`norm_iteratedFDeriv_le_Hm_smooth`, `contDiffOn_and_CmLe_of_Hm`).
-/
import Sqg.Strip.Graphs.CylWeak

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators

noncomputable section

namespace SQG.CylSobolev

open SQG.CylWeak SQG.TailDxT

private lemma tendsto_finsetSum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Section 1: Smooth 1D ramp, collar cutoff, and `ZeroExt` IBP / test-function density -/

/-- Cylinder version of `ZeroExt P m q`: `C^{m-1}` on `ℝ × E` with all derivatives of order
`< m` vanishing on `∂E` (`|y| = lo` or `|y| = hi`). -/
def ZeroExtCyl (lo hi : ℝ) (m : ℕ) (q : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (m - 1 : ℕ) q ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
  ∀ i < m, ∀ a : ℝ × ℝ, (|a.2| = lo ∨ |a.2| = hi) →
    iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ cylE lo hi) a = 0

/-- `UniqueDiffOn` for `univ ×ˢ cylE lo hi`. -/
lemma uniqueDiffOn_cylE {lo hi : ℝ} (hlt : lo < hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ cylE lo hi) := by
  have h1 : UniqueDiffOn ℝ (Icc (-hi) (-lo)) := uniqueDiffOn_Icc (by linarith)
  have h2 : UniqueDiffOn ℝ (Icc lo hi) := uniqueDiffOn_Icc hlt
  exact uniqueDiffOn_univ.prod fun x hx =>
    hx.elim (fun h => (h1 x h).mono subset_union_left) (fun h => (h2 x h).mono subset_union_right)

/-- Smooth 1D ramp: `0` on `(-∞, 1]`, `1` on `[2, ∞)`, values in `[0, 1]`. -/
def ramp1D (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, moll1D (1 / 4) (s - 3 / 2)

lemma ramp1D_hasDerivAt (t : ℝ) : HasDerivAt ramp1D (moll1D (1 / 4) (t - 3 / 2)) t := by
  have hcont : Continuous (fun s : ℝ => moll1D (1 / 4) (s - 3 / 2)) :=
    moll1D_smooth.continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

lemma ramp1D_smooth : ContDiff ℝ ∞ ramp1D := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (ramp1D_hasDerivAt t).differentiableAt, ?_⟩
  have hder : deriv ramp1D = fun t => moll1D (1 / 4) (t - 3 / 2) :=
    funext fun t => (ramp1D_hasDerivAt t).deriv
  rw [hder]
  exact moll1D_smooth.comp (contDiff_id.sub contDiff_const)

lemma ramp1D_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : ramp1D t = 0 := by
  dsimp only [ramp1D]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
    intervalIntegral.integral_zero]
  have hs1 : s ≤ 1 := by
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  exact moll1D_zero_of_le (by norm_num : (0 : ℝ) < 1 / 4) (by
    rw [abs_of_nonpos (by linarith)]; linarith)

lemma ramp1D_eq_one_of_ge_two {t : ℝ} (ht : 2 ≤ t) : ramp1D t = 1 := by
  dsimp only [ramp1D]
  have hsupp : ∀ s : ℝ, s ∉ Ioc 0 t → moll1D (1 / 4) (s - 3 / 2) = 0 := by
    intro s hs
    have hcases : s ≤ 0 ∨ t < s := by
      by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩
    refine moll1D_zero_of_le (by norm_num : (0 : ℝ) < 1 / 4) ?_
    rcases hcases with h0 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t),
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    integral_sub_right_eq_self (moll1D (1 / 4)) (3 / 2),
    moll1D_integral (by norm_num : (0 : ℝ) < 1 / 4)]

lemma ramp1D_bounds (t : ℝ) : 0 ≤ ramp1D t ∧ ramp1D t ≤ 1 := by
  rcases le_total t 0 with ht0 | ht0
  · rw [ramp1D_eq_zero_of_le_one (by linarith)]; norm_num
  · refine ⟨intervalIntegral.integral_nonneg ht0 (fun s _ => moll1D_nonneg (by norm_num) _), ?_⟩
    rcases le_total t 2 with ht2 | ht2
    · have hmono : ramp1D t ≤ ramp1D 2 := by
        dsimp only [ramp1D]
        have hcont : Continuous (fun s : ℝ => moll1D (1 / 4) (s - 3 / 2)) :=
          moll1D_smooth.continuous.comp (continuous_id.sub continuous_const)
        have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 2)
        have hnn : 0 ≤ ∫ s in t..2, moll1D (1 / 4) (s - 3 / 2) :=
          intervalIntegral.integral_nonneg ht2 (fun s _ => moll1D_nonneg (by norm_num) _)
        linarith
      rwa [ramp1D_eq_one_of_ge_two le_rfl] at hmono
    · rw [ramp1D_eq_one_of_ge_two ht2]

lemma iteratedDeriv_ramp1D_zero_of_outside {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t < 1 ∨ 2 < t) :
    iteratedDeriv k ramp1D t = 0 := by
  have hev : ∀ c : ℝ, (ramp1D =ᶠ[𝓝 t] fun _ => c) → iteratedDeriv k ramp1D t = 0 := by
    intro c hc
    have h1 := (hc.iteratedDeriv k).self_of_nhds
    rw [h1]
    cases k with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => c) = (0 : ℝ → ℝ) from funext fun _ => deriv_const _ c,
        iteratedDeriv_const_zero]
  rcases ht with h1 | h2
  · exact hev 0 (by
      filter_upwards [(isOpen_lt continuous_id (continuous_const (y := (1 : ℝ)))).mem_nhds h1] with s hs
      exact ramp1D_eq_zero_of_le_one hs.le)
  · exact hev 1 (by
      filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_id).mem_nhds h2] with s hs
      exact ramp1D_eq_one_of_ge_two hs.le)

lemma iteratedDeriv_ramp1D_bounded (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv k ramp1D t| ≤ M := by
  have hcont : Continuous (iteratedDeriv k ramp1D) :=
    ramp1D_smooth.continuous_iteratedDeriv k (by simp)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 3) hcont.continuousOn
  refine ⟨max M₀ 1, by positivity, fun t => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [iteratedDeriv_zero]
    have hb := ramp1D_bounds t
    rw [abs_of_nonneg hb.1]; exact hb.2.trans (le_max_right _ _)
  · by_cases ht : t ∈ Icc (0 : ℝ) 3
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ht : |iteratedDeriv k ramp1D t| ≤ M₀).trans (le_max_left _ _)
    · have hout : t < 1 ∨ 2 < t := by
        by_contra h; push Not at h; exact ht ⟨by linarith, by linarith⟩
      rw [iteratedDeriv_ramp1D_zero_of_outside hk hout, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)

/-- Smooth collar cutoff on `cylE lo hi`: vanishes for `|y| ≤ lo + r` or `|y| ≥ hi - r`,
equals `1` for `lo + 2r ≤ |y| ≤ hi - 2r`, takes values in `[0, 1]`. -/
def collarCut (lo hi r y : ℝ) : ℝ :=
  ramp1D ((y - lo) / r) * ramp1D ((hi - y) / r) +
  ramp1D ((-y - lo) / r) * ramp1D ((hi + y) / r)

lemma collarCut_smooth {lo hi r : ℝ} : ContDiff ℝ ∞ (collarCut lo hi r) := by
  unfold collarCut
  refine ((ramp1D_smooth.comp ((contDiff_id.sub contDiff_const).div_const r)).mul
    (ramp1D_smooth.comp ((contDiff_const.sub contDiff_id).div_const r))).add
    ((ramp1D_smooth.comp ((contDiff_id.neg.sub contDiff_const).div_const r)).mul
    (ramp1D_smooth.comp ((contDiff_const.add contDiff_id).div_const r)))

lemma collarCut_eq_zero_of_near_bdry {lo hi r y : ℝ} (hlo : 0 < lo) (hr : 0 < r)
    (hy : |y| ≤ lo + r ∨ hi - r ≤ |y|) : collarCut lo hi r y = 0 := by
  unfold collarCut
  have hterm : ∀ s : ℝ, (s ≤ lo + r ∨ hi - r ≤ s) →
      ramp1D ((s - lo) / r) * ramp1D ((hi - s) / r) = 0 := by
    intro s hs
    rcases hs with h1 | h2
    · rw [ramp1D_eq_zero_of_le_one (t := (s - lo) / r) ((div_le_one hr).2 (by linarith)), zero_mul]
    · rw [ramp1D_eq_zero_of_le_one (t := (hi - s) / r) ((div_le_one hr).2 (by linarith)), mul_zero]
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy
    have h1 := hterm y hy
    have h2 : ramp1D ((-y - lo) / r) = 0 :=
      ramp1D_eq_zero_of_le_one ((div_le_one hr).2 (by linarith))
    rw [h1, h2, zero_mul, add_zero]
  · rw [abs_of_nonpos hy0] at hy
    have h1 : ramp1D ((y - lo) / r) = 0 :=
      ramp1D_eq_zero_of_le_one ((div_le_one hr).2 (by linarith))
    have h2 : ramp1D ((-y - lo) / r) * ramp1D ((hi + y) / r) = 0 := by
      have := hterm (-y) hy
      simpa [sub_neg_eq_add] using this
    rw [h1, zero_mul, h2, add_zero]

lemma collarCut_eq_one_of_interior {lo hi r y : ℝ} (hlo : 0 < lo) (hr : 0 < r)
    (h1 : lo + 2 * r ≤ |y|) (h2 : |y| ≤ hi - 2 * r) : collarCut lo hi r y = 1 := by
  unfold collarCut
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at h1 h2
    have ha : 2 ≤ (y - lo) / r := (le_div_iff₀ hr).2 (by linarith)
    have hb : 2 ≤ (hi - y) / r := (le_div_iff₀ hr).2 (by linarith)
    have hc : (-y - lo) / r ≤ 1 := (div_le_one hr).2 (by linarith)
    rw [ramp1D_eq_one_of_ge_two ha, ramp1D_eq_one_of_ge_two hb,
      ramp1D_eq_zero_of_le_one hc, one_mul, zero_mul, add_zero]
  · rw [abs_of_nonpos hy0] at h1 h2
    have ha : (y - lo) / r ≤ 1 := (div_le_one hr).2 (by linarith)
    have hb : 2 ≤ (-y - lo) / r := (le_div_iff₀ hr).2 (by linarith)
    have hc : 2 ≤ (hi + y) / r := (le_div_iff₀ hr).2 (by linarith)
    rw [ramp1D_eq_zero_of_le_one ha, ramp1D_eq_one_of_ge_two hb,
      ramp1D_eq_one_of_ge_two hc, zero_mul, one_mul, zero_add]

lemma collarCut_bounds {lo hi r y : ℝ} (hlo : 0 < lo) (hr : 0 < r) :
    0 ≤ collarCut lo hi r y ∧ collarCut lo hi r y ≤ 1 := by
  unfold collarCut
  rcases le_total 0 y with hy0 | hy0
  · have hc : ramp1D ((-y - lo) / r) = 0 :=
      ramp1D_eq_zero_of_le_one ((div_le_one hr).2 (by linarith))
    rw [hc, zero_mul, add_zero]
    have h1 := ramp1D_bounds ((y - lo) / r)
    have h2 := ramp1D_bounds ((hi - y) / r)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩
  · have hc : ramp1D ((y - lo) / r) = 0 :=
      ramp1D_eq_zero_of_le_one ((div_le_one hr).2 (by linarith))
    rw [hc, zero_mul, zero_add]
    have h1 := ramp1D_bounds ((-y - lo) / r)
    have h2 := ramp1D_bounds ((hi + y) / r)
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

private lemma iteratedDeriv_comp_affine_c {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n : ℕ) φ)
    (c d t : ℝ) :
    iteratedDeriv n (fun s => φ (c * s + d)) t = c ^ n * iteratedDeriv n φ (c * t + d) := by
  induction n generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : (iteratedDeriv n fun s => φ (c * s + d)) =
        fun s => c ^ n * iteratedDeriv n φ (c * s + d) := funext fun s =>
      ih (hφ.of_le (by exact_mod_cast Nat.le_succ n)) s
    have hder : HasDerivAt (fun s => iteratedDeriv n φ (c * s + d))
        (iteratedDeriv (n + 1) φ (c * t + d) * c) t := by
      have h1 := (hφ.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) (c * t + d)).hasDerivAt
      rw [← iteratedDeriv_succ] at h1
      have h2 := h1.comp t (((hasDerivAt_id' t).const_mul c).add_const d)
      rw [mul_one] at h2; exact h2
    rw [hcongr, deriv_const_mul _ hder.differentiableAt, hder.deriv]; ring

private lemma iteratedDeriv_mul_leibniz {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) (hg : ContDiff ℝ (k : ℕ) g) (t : ℝ) :
    iteratedDeriv k (fun s => f s * g s) t =
      ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k - l) g t := by
  induction k generalizing f g t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hder : deriv (fun s => f s * g s) = fun s => deriv f s * g s + f s * deriv g s := by
      ext s
      exact ((hf.differentiable (by simp) s).hasDerivAt.mul
        (hg.differentiable (by simp) s).hasDerivAt).deriv
    rw [hder]
    have hfk : ContDiff ℝ (k : ℕ) f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hgk : ContDiff ℝ (k : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hdf : ContDiff ℝ (k : ℕ) (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
    have hdg : ContDiff ℝ (k : ℕ) (deriv g) := (contDiff_succ_iff_deriv.1 hg).2.2
    have h1 : ContDiff ℝ (k : ℕ) (fun s => deriv f s * g s) := hdf.mul hgk
    have h2 : ContDiff ℝ (k : ℕ) (fun s => f s * deriv g s) := hfk.mul hdg
    rw [iteratedDeriv_fun_add h1.contDiffAt h2.contDiffAt, ih hdf hgk t, ih hfk hdg t]
    have hs1 : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l (deriv f) t * iteratedDeriv (k - l) g t =
        ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← congrFun (iteratedDeriv_succ' (n := l) (f := f)) t]
    have hs2 : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k - l) (deriv g) t =
        ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [← congrFun (iteratedDeriv_succ' (n := k - l) (f := g)) t, show k - l + 1 = k + 1 - l by omega]
    rw [hs1, hs2]
    rw [Finset.sum_range_succ' (f := fun l => ((k + 1).choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t)]
    rw [Finset.sum_range_succ' (f := fun l => (k.choose l : ℝ) * iteratedDeriv l f t * iteratedDeriv (k + 1 - l) g t)]
    rw [Finset.sum_range_succ (f := fun l => (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t)]
    rw [Finset.sum_range_succ (f := fun l => ((k + 1).choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t)]
    have hcomb : ∑ l ∈ Finset.range k,
        ((k + 1).choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t =
        (∑ l ∈ Finset.range k, (k.choose l : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k - l) g t) +
        (∑ l ∈ Finset.range k, (k.choose (l + 1) : ℝ) * iteratedDeriv (l + 1) f t * iteratedDeriv (k + 1 - (l + 1)) g t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show k + 1 - (l + 1) = k - l by omega]
      ring
    rw [hcomb]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one, one_mul,
      show k + 1 - (k + 1) = 0 by omega]
    ring

lemma collarCut_iteratedDeriv_bound {lo hi : ℝ} (_hlo : 0 < lo) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ y : ℝ,
      |iteratedDeriv k (collarCut lo hi r) y| ≤ C * r⁻¹ ^ k := by
  have hex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |iteratedDeriv j ramp1D t| ≤ M :=
    fun j => iteratedDeriv_ramp1D_bounded j
  choose Mf hMf_nn hMf using hex
  let M : ℝ := (Finset.range (k + 1)).sup' ⟨0, by simp⟩ Mf
  have hM_nn : 0 ≤ M := (hMf_nn 0).trans (Finset.le_sup' Mf (by simp : 0 ∈ Finset.range (k + 1)))
  have hM_le : ∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j ramp1D t| ≤ M := fun j hj t =>
    (hMf j t).trans (Finset.le_sup' Mf (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  let C : ℝ := 2 * (2 : ℝ) ^ k * M ^ 2
  refine ⟨C, by positivity, fun r hr y => ?_⟩
  have hprod_bd : ∀ (a₁ b₁ a₂ b₂ : ℝ), |a₁| = r⁻¹ → |a₂| = r⁻¹ →
      |iteratedDeriv k (fun s => ramp1D (a₁ * s + b₁) * ramp1D (a₂ * s + b₂)) y| ≤
        (2 : ℝ) ^ k * M ^ 2 * r⁻¹ ^ k := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂
    have hf : ContDiff ℝ (k : ℕ) (fun s => ramp1D (a₁ * s + b₁)) :=
      (ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hg : ContDiff ℝ (k : ℕ) (fun s => ramp1D (a₂ * s + b₂)) :=
      (ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [iteratedDeriv_mul_leibniz hf hg y]
    calc |∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
            iteratedDeriv l (fun s => ramp1D (a₁ * s + b₁)) y *
            iteratedDeriv (k - l) (fun s => ramp1D (a₂ * s + b₂)) y|
        ≤ ∑ l ∈ Finset.range (k + 1), |(k.choose l : ℝ) *
            iteratedDeriv l (fun s => ramp1D (a₁ * s + b₁)) y *
            iteratedDeriv (k - l) (fun s => ramp1D (a₂ * s + b₂)) y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * (M ^ 2 * r⁻¹ ^ k) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hl' : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          rw [iteratedDeriv_comp_affine_c (ramp1D_smooth.of_le (by simp)) a₁ b₁ y,
            iteratedDeriv_comp_affine_c (ramp1D_smooth.of_le (by simp)) a₂ b₂ y,
            abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_pow, abs_pow, ha₁, ha₂]
          have hpow : r⁻¹ ^ l * r⁻¹ ^ (k - l) = r⁻¹ ^ k := by rw [← pow_add, Nat.add_sub_of_le hl']
          have h1 := hM_le l hl' (a₁ * y + b₁)
          have h2 := hM_le (k - l) (Nat.sub_le k l) (a₂ * y + b₂)
          have hmul : |iteratedDeriv l ramp1D (a₁ * y + b₁)| * |iteratedDeriv (k - l) ramp1D (a₂ * y + b₂)| ≤ M ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hM_nn
          have hr_nn : 0 ≤ r⁻¹ ^ k := by positivity
          calc (k.choose l : ℝ) * (r⁻¹ ^ l * |iteratedDeriv l ramp1D (a₁ * y + b₁)|) *
                (r⁻¹ ^ (k - l) * |iteratedDeriv (k - l) ramp1D (a₂ * y + b₂)|)
              = (k.choose l : ℝ) * ((|iteratedDeriv l ramp1D (a₁ * y + b₁)| *
                  |iteratedDeriv (k - l) ramp1D (a₂ * y + b₂)|) * (r⁻¹ ^ l * r⁻¹ ^ (k - l))) := by ring
            _ = (k.choose l : ℝ) * ((|iteratedDeriv l ramp1D (a₁ * y + b₁)| *
                  |iteratedDeriv (k - l) ramp1D (a₂ * y + b₂)|) * r⁻¹ ^ k) := by rw [hpow]
            _ ≤ (k.choose l : ℝ) * (M ^ 2 * r⁻¹ ^ k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hr_nn) (Nat.cast_nonneg _)
      _ = (∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ)) * (M ^ 2 * r⁻¹ ^ k) := (Finset.sum_mul ..).symm
      _ = (2 : ℝ) ^ k * M ^ 2 * r⁻¹ ^ k := by
          have hbin : ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [hbin]; ring
  have hfn_eq : collarCut lo hi r =
      (fun s => ramp1D (r⁻¹ * s + (-lo * r⁻¹)) * ramp1D ((-r⁻¹) * s + hi * r⁻¹)) +
      (fun s => ramp1D ((-r⁻¹) * s + (-lo * r⁻¹)) * ramp1D (r⁻¹ * s + hi * r⁻¹)) := by
    ext s; simp only [collarCut, Pi.add_apply]; congr 1 <;> congr 1 <;> congr 1 <;> ring
  have hcd1 : ContDiff ℝ (k : ℕ) (fun s => ramp1D (r⁻¹ * s + (-lo * r⁻¹)) * ramp1D ((-r⁻¹) * s + hi * r⁻¹)) :=
    ((ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      ((ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hcd2 : ContDiff ℝ (k : ℕ) (fun s => ramp1D ((-r⁻¹) * s + (-lo * r⁻¹)) * ramp1D (r⁻¹ * s + hi * r⁻¹)) :=
    ((ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      ((ramp1D_smooth.of_le (by simp)).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  rw [hfn_eq, iteratedDeriv_add hcd1.contDiffAt hcd2.contDiffAt]
  have habs1 : |r⁻¹| = r⁻¹ := abs_of_pos (inv_pos.2 hr)
  have habs2 : |-r⁻¹| = r⁻¹ := by rw [abs_neg, habs1]
  have hb1 := hprod_bd r⁻¹ (-lo * r⁻¹) (-r⁻¹) (hi * r⁻¹) habs1 habs2
  have hb2 := hprod_bd (-r⁻¹) (-lo * r⁻¹) r⁻¹ (hi * r⁻¹) habs2 habs1
  dsimp only [C]
  calc |iteratedDeriv k _ y + iteratedDeriv k _ y|
      ≤ |iteratedDeriv k _ y| + |iteratedDeriv k _ y| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ k * M ^ 2 * r⁻¹ ^ k + (2 : ℝ) ^ k * M ^ 2 * r⁻¹ ^ k := add_le_add hb1 hb2
    _ = 2 * (2 : ℝ) ^ k * M ^ 2 * r⁻¹ ^ k := by ring

lemma collarCut_iteratedDeriv_zero_of_not_collar {lo hi r y : ℝ} (hlo : 0 < lo) (hr : 0 < r)
    {k : ℕ} (hk : 1 ≤ k) (hy : |y| < lo + r ∨ (lo + 2 * r < |y| ∧ |y| < hi - 2 * r) ∨ hi - r < |y|) :
    iteratedDeriv k (collarCut lo hi r) y = 0 := by
  have hev : ∀ c : ℝ, (collarCut lo hi r =ᶠ[𝓝 y] fun _ => c) → iteratedDeriv k (collarCut lo hi r) y = 0 := by
    intro c hc
    rw [(hc.iteratedDeriv k).self_of_nhds]
    cases k with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => c) = (0 : ℝ → ℝ) from funext fun _ => deriv_const _ c,
        iteratedDeriv_const_zero]
  rcases hy with h1 | ⟨h2a, h2b⟩ | h3
  · exact hev 0 (by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h1] with s hs
      exact collarCut_eq_zero_of_near_bdry hlo hr (Or.inl hs.le))
  · exact hev 1 (by
      have hopen : IsOpen {s : ℝ | lo + 2 * r < |s| ∧ |s| < hi - 2 * r} :=
        (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
      filter_upwards [hopen.mem_nhds ⟨h2a, h2b⟩] with s ⟨hs1, hs2⟩
      exact collarCut_eq_one_of_interior hlo hr hs1.le hs2.le)
  · exact hev 0 (by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h3] with s hs
      exact collarCut_eq_zero_of_near_bdry hlo hr (Or.inr hs.le))

/-- Leibniz rule for `dxyAux i j (fun p => ψ p * η p.2)`. -/
lemma dxyAux_mul_snd {i j : ℕ} {ψ : ℝ × ℝ → ℝ} {η : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η) (p : ℝ × ℝ) :
    dxyAux i j (fun a => ψ a * η a.2) p =
      ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * dxyAux i (j - l) ψ p * iteratedDeriv l η p.2 := by
  induction i generalizing p with
  | zero =>
    have hline : ∀ k : ℕ, dxyAux 0 k (fun a => ψ a * η a.2) p =
        iteratedDeriv k (fun y => ψ (p.1, y) * η y) p.2 := by
      intro k
      induction k generalizing p with
      | zero => simp [dxyAux_zero_zero, iteratedDeriv_zero]
      | succ k ihk =>
        have hcd : ContDiff ℝ ∞ (fun a : ℝ × ℝ => ψ a * η a.2) :=
          hψ.mul (hη.comp contDiff_snd)
        rw [dxyAux_succ_y (hcd.of_le (by simp)) p, iteratedDeriv_succ]
        congr 1; ext y; exact ihk (p.1, y)
    have hline_ψ : ∀ k : ℕ, dxyAux 0 k ψ p = iteratedDeriv k (fun y => ψ (p.1, y)) p.2 := by
      clear hline
      intro k
      induction k generalizing p with
      | zero => simp [dxyAux_zero_zero, iteratedDeriv_zero]
      | succ k ihk =>
        rw [dxyAux_succ_y (hψ.of_le (by simp)) p, iteratedDeriv_succ]
        congr 1; ext y; exact ihk (p.1, y)
    rw [hline j]
    have hf : ContDiff ℝ (j : ℕ) (fun y => ψ (p.1, y)) :=
      (hψ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hg : ContDiff ℝ (j : ℕ) η := hη.of_le (by simp)
    rw [iteratedDeriv_mul_leibniz hf hg p.2]
    rw [← Finset.sum_range_reflect (fun l => (j.choose l : ℝ) * iteratedDeriv l (fun y => ψ (p.1, y)) p.2 *
      iteratedDeriv (j - l) η p.2) (j + 1)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hsub : j + 1 - 1 - l = j - l := by omega
    have hsub2 : j - (j - l) = l := Nat.sub_sub_self hl'
    rw [hsub, hsub2, Nat.choose_symm hl', hline_ψ (j - l)]
  | succ i ihi =>
    have hcd : ContDiff ℝ ∞ (fun a : ℝ × ℝ => ψ a * η a.2) :=
      hψ.mul (hη.comp contDiff_snd)
    rw [dxyAux_succ_left (hcd.of_le (by simp)) p]
    have hcongr : (fun x => dxyAux i j (fun a => ψ a * η a.2) (x, p.2)) =
        fun x => ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * dxyAux i (j - l) ψ (x, p.2) *
          iteratedDeriv l η p.2 := funext fun x => ihi (x, p.2)
    rw [hcongr]
    have hdiff : ∀ l ∈ Finset.range (j + 1),
        DifferentiableAt ℝ (fun x => (j.choose l : ℝ) * dxyAux i (j - l) ψ (x, p.2) * iteratedDeriv l η p.2) p.1 := by
      intro l _
      have hsm : ContDiff ℝ ∞ (dxyAux i (j - l) ψ) := by
        let e : Fin (i + (j - l)) → ℝ × ℝ := fun m => if (m : ℕ) < i then (1, 0) else (0, 1)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + (j - l)) => ℝ × ℝ) ℝ e).contDiff.comp
          (hψ.iteratedFDeriv_right (by simp))
      exact (((hsm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1).const_mul _).mul_const _
    rw [deriv_fun_sum hdiff]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsm : ContDiff ℝ ∞ (dxyAux i (j - l) ψ) := by
      let e : Fin (i + (j - l)) → ℝ × ℝ := fun m => if (m : ℕ) < i then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + (j - l)) => ℝ × ℝ) ℝ e).contDiff.comp
        (hψ.iteratedFDeriv_right (by simp))
    have hd : DifferentiableAt ℝ (fun x => dxyAux i (j - l) ψ (x, p.2)) p.1 :=
      (hsm.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1
    rw [deriv_mul_const (hd.const_mul _), deriv_const_mul _ hd, ← dxyAux_succ_left (hψ.of_le (by simp)) p]

/-- 1D `n`-step Taylor bound from a left endpoint `a`. -/
private lemma abs_le_taylor_left {n : ℕ} {a b ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n : ℕ) f (Icc a b))
    (hvan : ∀ k < n, iteratedDerivWithin k f (Icc a b) a = 0)
    (hbd : ∀ t ∈ Icc a b, |iteratedDerivWithin n f (Icc a b) t| ≤ ε) :
    ∀ t ∈ Icc a b, |f t| ≤ ε * (t - a) ^ n := by
  induction n generalizing f with
  | zero =>
    intro t ht; simpa [iteratedDerivWithin_zero] using hbd t ht
  | succ n ih =>
    intro t ht
    have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hfd : ContDiffOn ℝ (n : ℕ) (derivWithin f (Icc a b)) (Icc a b) :=
      ((contDiffOn_succ_iff_derivWithin hud).1 hf).2.2
    have hvan' : ∀ k < n, iteratedDerivWithin k (derivWithin f (Icc a b)) (Icc a b) a = 0 := fun k hk => by
      rw [← iteratedDerivWithin_succ']; exact hvan (k + 1) (Nat.succ_lt_succ hk)
    have hbd' : ∀ s ∈ Icc a b, |iteratedDerivWithin n (derivWithin f (Icc a b)) (Icc a b) s| ≤ ε := fun s hs => by
      rw [← iteratedDerivWithin_succ']; exact hbd s hs
    have hd_bound : ∀ s ∈ Icc a t, |derivWithin f (Icc a b) s| ≤ ε * (t - a) ^ n := fun s hs =>
      (ih hfd hvan' hbd' s ⟨hs.1, hs.2.trans ht.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.1]) (by linarith [hs.2]) n) hε)
    have hfa : f a = 0 := by have := hvan 0 (Nat.zero_lt_succ n); rwa [iteratedDerivWithin_zero] at this
    have hdiff_on : ∀ s ∈ Icc a t, HasDerivWithinAt f (derivWithin f (Icc a b) s) (Icc a t) s := fun s hs =>
      ((hf.differentiableOn (by simp) s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt).mono
        (Icc_subset_Icc le_rfl ht.2)
    have hmv := (convex_Icc a t).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_on
      (fun s hs => by simpa [Real.norm_eq_abs] using hd_bound s hs)
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [hfa, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)] at hmv
    calc |f t| ≤ ε * (t - a) ^ n * (t - a) := hmv
      _ = ε * (t - a) ^ (n + 1) := by rw [pow_succ]; ring

/-- 1D `n`-step Taylor bound from a right endpoint `b`. -/
private lemma abs_le_taylor_right {n : ℕ} {a b ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (n : ℕ) f (Icc a b))
    (hvan : ∀ k < n, iteratedDerivWithin k f (Icc a b) b = 0)
    (hbd : ∀ t ∈ Icc a b, |iteratedDerivWithin n f (Icc a b) t| ≤ ε) :
    ∀ t ∈ Icc a b, |f t| ≤ ε * (b - t) ^ n := by
  induction n generalizing f with
  | zero =>
    intro t ht; simpa [iteratedDerivWithin_zero] using hbd t ht
  | succ n ih =>
    intro t ht
    have hud : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hfd : ContDiffOn ℝ (n : ℕ) (derivWithin f (Icc a b)) (Icc a b) :=
      ((contDiffOn_succ_iff_derivWithin hud).1 hf).2.2
    have hvan' : ∀ k < n, iteratedDerivWithin k (derivWithin f (Icc a b)) (Icc a b) b = 0 := fun k hk => by
      rw [← iteratedDerivWithin_succ']; exact hvan (k + 1) (Nat.succ_lt_succ hk)
    have hbd' : ∀ s ∈ Icc a b, |iteratedDerivWithin n (derivWithin f (Icc a b)) (Icc a b) s| ≤ ε := fun s hs => by
      rw [← iteratedDerivWithin_succ']; exact hbd s hs
    have hd_bound : ∀ s ∈ Icc t b, |derivWithin f (Icc a b) s| ≤ ε * (b - t) ^ n := fun s hs =>
      (ih hfd hvan' hbd' s ⟨ht.1.trans hs.1, hs.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) n) hε)
    have hfb : f b = 0 := by have := hvan 0 (Nat.zero_lt_succ n); rwa [iteratedDerivWithin_zero] at this
    have hdiff_on : ∀ s ∈ Icc t b, HasDerivWithinAt f (derivWithin f (Icc a b) s) (Icc t b) s := fun s hs =>
      ((hf.differentiableOn (by simp) s ⟨ht.1.trans hs.1, hs.2⟩).hasDerivWithinAt).mono
        (Icc_subset_Icc ht.1 le_rfl)
    have hmv := (convex_Icc t b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_on
      (fun s hs => by simpa [Real.norm_eq_abs] using hd_bound s hs)
      ⟨ht.2, le_rfl⟩ ⟨le_rfl, ht.2⟩
    rw [hfb, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t b, abs_of_nonneg (sub_nonneg.2 ht.2)] at hmv
    calc |f t| ≤ ε * (b - t) ^ n * (b - t) := hmv
      _ = ε * (b - t) ^ (n + 1) := by rw [pow_succ]; ring

/-- Vertical slice derivatives of a `ContDiffOn` function on `univ ×ˢ cylE lo hi` match
`iteratedFDerivWithin` evaluated on `(0, 1)`. -/
private lemma iteratedDerivWithin_slice_eq {lo hi α β : ℝ} (hlt : lo < hi) (hαβ : α < β)
    (hsub : Icc α β ⊆ cylE lo hi) {n : ℕ} {q : ℝ × ℝ → ℝ}
    (hq : ContDiffOn ℝ (n : ℕ) q ((univ : Set ℝ) ×ˢ cylE lo hi)) (x : ℝ) :
    ∀ k ≤ n, ∀ y ∈ Icc α β,
      iteratedDerivWithin k (fun s => q (x, s)) (Icc α β) y =
        iteratedFDerivWithin ℝ k q ((univ : Set ℝ) ×ˢ cylE lo hi) (x, y) (fun _ => (0, 1)) := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ cylE lo hi
  have hudS : UniqueDiffOn ℝ S := uniqueDiffOn_cylE hlt
  have hudI : UniqueDiffOn ℝ (Icc α β) := uniqueDiffOn_Icc hαβ
  have hts := hq.ftaylorSeriesWithin hudS
  intro k hk
  induction k with
  | zero =>
    intro y _
    simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro y hy
    rw [iteratedDerivWithin_succ]
    have hcongr : EqOn (iteratedDerivWithin k (fun s => q (x, s)) (Icc α β))
        (fun s => iteratedFDerivWithin ℝ k q S (x, s) (fun _ => (0, 1))) (Icc α β) :=
      fun s hs => ih (Nat.le_of_succ_le hk) s hs
    rw [derivWithin_congr hcongr (hcongr hy)]
    let e : Fin k → ℝ × ℝ := fun _ => (0, 1)
    have hfd_k : HasFDerivWithinAt (fun z => iteratedFDerivWithin ℝ k q S z)
        ((iteratedFDerivWithin ℝ (k + 1) q S (x, y)).curryLeft) S (x, y) :=
      hts.fderivWithin k (by exact_mod_cast hk) (x, y) ⟨trivial, hsub hy⟩
    have hline : HasDerivWithinAt (fun s : ℝ => (x, s)) (0, 1) (Icc α β) y :=
      (hasDerivWithinAt_const y _ x).prodMk (hasDerivWithinAt_id y _)
    have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ e).hasFDerivAt.comp_hasFDerivWithinAt
      (x, y) hfd_k).comp_hasDerivWithinAt y hline (fun s hs => ⟨trivial, hsub hs⟩)
    have hval : ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ e).comp
        (iteratedFDerivWithin ℝ (k + 1) q S (x, y)).curryLeft) (0, 1) =
        iteratedFDerivWithin ℝ (k + 1) q S (x, y) (fun _ => (0, 1)) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        ContinuousMultilinearMap.curryLeft_apply]
      congr 1; funext l
      exact Fin.cases rfl (fun _ => rfl) l
    change derivWithin ((⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ e) ∘
      fun z => iteratedFDerivWithin ℝ k q S z) ∘ Prod.mk x) (Icc α β) y = _
    rw [hcomp.derivWithin (hudI y hy), hval]

/-- Uniform `o(r^{m-1})` boundary decay for `P`-periodic `ZeroExtCyl lo hi m q` (`1 ≤ m`). -/
lemma zeroExtCyl_collar_decay {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {m : ℕ} (hm : 1 ≤ m) {q : ℝ × ℝ → ℝ}
    (hq_per : ∀ a : ℝ × ℝ, q (a.1 + P, a.2) = q a)
    (hq_ze : ZeroExtCyl lo hi m q) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, r₀ < (hi - lo) / 8 ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ a ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        (|a.2| ≤ lo + 2 * r ∨ hi - 2 * r ≤ |a.2|) →
        |q a| ≤ ε * (2 * r) ^ (m - 1) := by
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ cylE lo hi
  have hudS : UniqueDiffOn ℝ S := uniqueDiffOn_cylE hlt
  have hcont_m1 : ContinuousOn (iteratedFDerivWithin ℝ (m - 1) q S) S :=
    hq_ze.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_rfl) hudS
  -- Compact box `K = [0, P] × cylE lo hi` where `iteratedFDerivWithin (m-1) q S` is uniformly continuous
  let K : Set (ℝ × ℝ) := Icc 0 P ×ˢ cylE lo hi
  have hK_sub : K ⊆ S := fun a ha => ⟨trivial, ha.2⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  have huc : UniformContinuousOn (iteratedFDerivWithin ℝ (m - 1) q S) K :=
    hK_comp.uniformContinuousOn_of_continuous (hcont_m1.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := huc ε hε
  -- Pick `r₀ = min (δ / 4) ((hi - lo) / 16)`
  let r₀ : ℝ := min (δ / 4) ((hi - lo) / 16)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by linarith)
  have hr₀_lt : r₀ < (hi - lo) / 8 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨r₀, hr₀_pos, hr₀_lt, fun r hr hr_le a ha hnear => ?_⟩
  -- Shift `a.1` into `[0, P]`
  let x₀ : ℝ := toIocMod hP 0 a.1
  let n : ℤ := toIocDiv hP 0 a.1
  have hx₀ : x₀ ∈ Icc 0 P := by
    have h1 := toIocMod_mem_Ioc hP 0 a.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
  have hmod := toIocMod_add_toIocDiv_zsmul hP 0 a.1; simp only [zsmul_eq_mul] at hmod
  have hqa_eq : q a = q (x₀, a.2) := by
    have hper : Function.Periodic (fun x => q (x, a.2)) P := fun x => hq_per (x, a.2)
    have h1 := hper.int_mul n x₀
    rw [hmod] at h1; change q (a.1, a.2) = q (x₀, a.2); exact h1
  rw [hqa_eq]
  have h2r_lt_δ : 2 * r < δ := by
    have : r ≤ δ / 4 := hr_le.trans (min_le_left _ _)
    linarith
  have h2r_lt_gap : 2 * r < (hi - lo) / 2 := by
    have : r ≤ (hi - lo) / 16 := hr_le.trans (min_le_right _ _)
    linarith
  -- Helper: bound `‖iteratedFDerivWithin (m-1) q S (x₀, s)‖ ≤ ε` whenever `|s - y₀| ≤ 2r` with `|y₀| ∈ {lo, hi}`
  have hD_le : ∀ y₀ s : ℝ, y₀ ∈ cylE lo hi → (|y₀| = lo ∨ |y₀| = hi) → s ∈ cylE lo hi →
      |s - y₀| ≤ 2 * r → ‖iteratedFDerivWithin ℝ (m - 1) q S (x₀, s)‖ ≤ ε := by
    intro y₀ s hy₀ hbdry hs hdist
    have h0 : iteratedFDerivWithin ℝ (m - 1) q S (x₀, y₀) = 0 :=
      hq_ze.2 (m - 1) (by omega) (x₀, y₀) hbdry
    have h1 := hδ_unif (x₀, s) ⟨hx₀, hs⟩ (x₀, y₀) ⟨hx₀, hy₀⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact lt_of_le_of_lt hdist h2r_lt_δ)
    rw [dist_eq_norm, h0, sub_zero] at h1
    exact h1.le
  -- Apply 1D Taylor bound on the appropriate collar interval `[lo, lo+2r]`, `[hi-2r, hi]`, `[-hi, -hi+2r]`, `[-lo-2r, -lo]`
  rcases ha.2 with hneg | hpos
  · -- Negative band `a.2 ∈ [-hi, -lo]`
    have ha_abs : |a.2| = -a.2 := abs_of_nonpos (by linarith [hneg.2])
    rw [ha_abs] at hnear
    rcases hnear with hlo_near | hhi_near
    · -- Near `-lo`: `a.2 ∈ [-lo - 2*r, -lo]`
      have hsub : Icc (-lo - 2 * r) (-lo) ⊆ cylE lo hi := fun s hs =>
        Or.inl ⟨by linarith [hs.1], hs.2⟩
      have hf_cd : ContDiffOn ℝ (m - 1 : ℕ) (fun s => q (x₀, s)) (Icc (-lo - 2 * r) (-lo)) :=
        hq_ze.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hsub hs⟩)
      have hvan : ∀ k < m - 1, iteratedDerivWithin k (fun s => q (x₀, s)) (Icc (-lo - 2 * r) (-lo)) (-lo) = 0 := by
        intro k hk
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ k hk.le (-lo) ⟨by linarith, le_rfl⟩,
          hq_ze.2 k (by omega) (x₀, -lo) (Or.inl (by rw [abs_neg, abs_of_pos hlo]))]
        simp
      have hbd : ∀ s ∈ Icc (-lo - 2 * r) (-lo),
          |iteratedDerivWithin (m - 1) (fun t => q (x₀, t)) (Icc (-lo - 2 * r) (-lo)) s| ≤ ε := by
        intro s hs
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ (m - 1) le_rfl s hs,
          ← Real.norm_eq_abs]
        have hle := (iteratedFDerivWithin ℝ (m - 1) q S (x₀, s)).le_opNorm (fun _ => ((0 : ℝ), (1 : ℝ)))
        have hprod1 : ∏ _ : Fin (m - 1), ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hprod1, mul_one] at hle
        exact hle.trans (hD_le (-lo) s (Or.inl ⟨by linarith, le_rfl⟩)
          (Or.inl (by rw [abs_neg, abs_of_pos hlo])) (hsub hs) (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]))
      have ht := abs_le_taylor_right (by linarith : -lo - 2 * r < -lo) hε.le hf_cd hvan hbd a.2
        ⟨by linarith, hneg.2⟩
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hneg.2]) (by linarith) (m - 1)) hε.le)
    · -- Near `-hi`: `a.2 ∈ [-hi, -hi + 2*r]`
      have hsub : Icc (-hi) (-hi + 2 * r) ⊆ cylE lo hi := fun s hs =>
        Or.inl ⟨hs.1, by linarith [hs.2]⟩
      have hf_cd : ContDiffOn ℝ (m - 1 : ℕ) (fun s => q (x₀, s)) (Icc (-hi) (-hi + 2 * r)) :=
        hq_ze.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hsub hs⟩)
      have hvan : ∀ k < m - 1, iteratedDerivWithin k (fun s => q (x₀, s)) (Icc (-hi) (-hi + 2 * r)) (-hi) = 0 := by
        intro k hk
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ k hk.le (-hi) ⟨le_rfl, by linarith⟩,
          hq_ze.2 k (by omega) (x₀, -hi) (Or.inr (by rw [abs_neg, abs_of_pos (hlo.trans hlt)]))]
        simp
      have hbd : ∀ s ∈ Icc (-hi) (-hi + 2 * r),
          |iteratedDerivWithin (m - 1) (fun t => q (x₀, t)) (Icc (-hi) (-hi + 2 * r)) s| ≤ ε := by
        intro s hs
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ (m - 1) le_rfl s hs,
          ← Real.norm_eq_abs]
        have hle := (iteratedFDerivWithin ℝ (m - 1) q S (x₀, s)).le_opNorm (fun _ => ((0 : ℝ), (1 : ℝ)))
        have hprod1 : ∏ _ : Fin (m - 1), ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hprod1, mul_one] at hle
        exact hle.trans (hD_le (-hi) s (Or.inl ⟨le_rfl, by linarith⟩)
          (Or.inr (by rw [abs_neg, abs_of_pos (hlo.trans hlt)])) (hsub hs)
          (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]))
      have ht := abs_le_taylor_left (by linarith : -hi < -hi + 2 * r) hε.le hf_cd hvan hbd a.2
        ⟨hneg.1, by linarith⟩
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hneg.1]) (by linarith) (m - 1)) hε.le)
  · -- Positive band `a.2 ∈ [lo, hi]`
    have ha_abs : |a.2| = a.2 := abs_of_nonneg (by linarith [hpos.1])
    rw [ha_abs] at hnear
    rcases hnear with hlo_near | hhi_near
    · -- Near `lo`: `a.2 ∈ [lo, lo + 2*r]`
      have hsub : Icc lo (lo + 2 * r) ⊆ cylE lo hi := fun s hs =>
        Or.inr ⟨hs.1, by linarith [hs.2]⟩
      have hf_cd : ContDiffOn ℝ (m - 1 : ℕ) (fun s => q (x₀, s)) (Icc lo (lo + 2 * r)) :=
        hq_ze.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hsub hs⟩)
      have hvan : ∀ k < m - 1, iteratedDerivWithin k (fun s => q (x₀, s)) (Icc lo (lo + 2 * r)) lo = 0 := by
        intro k hk
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ k hk.le lo ⟨le_rfl, by linarith⟩,
          hq_ze.2 k (by omega) (x₀, lo) (Or.inl (abs_of_pos hlo))]
        simp
      have hbd : ∀ s ∈ Icc lo (lo + 2 * r),
          |iteratedDerivWithin (m - 1) (fun t => q (x₀, t)) (Icc lo (lo + 2 * r)) s| ≤ ε := by
        intro s hs
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ (m - 1) le_rfl s hs,
          ← Real.norm_eq_abs]
        have hle := (iteratedFDerivWithin ℝ (m - 1) q S (x₀, s)).le_opNorm (fun _ => ((0 : ℝ), (1 : ℝ)))
        have hprod1 : ∏ _ : Fin (m - 1), ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hprod1, mul_one] at hle
        exact hle.trans (hD_le lo s (Or.inr ⟨le_rfl, hlt.le⟩) (Or.inl (abs_of_pos hlo)) (hsub hs)
          (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]))
      have ht := abs_le_taylor_left (by linarith : lo < lo + 2 * r) hε.le hf_cd hvan hbd a.2
        ⟨hpos.1, hlo_near⟩
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hpos.1]) (by linarith) (m - 1)) hε.le)
    · -- Near `hi`: `a.2 ∈ [hi - 2*r, hi]`
      have hsub : Icc (hi - 2 * r) hi ⊆ cylE lo hi := fun s hs =>
        Or.inr ⟨by linarith [hs.1], hs.2⟩
      have hf_cd : ContDiffOn ℝ (m - 1 : ℕ) (fun s => q (x₀, s)) (Icc (hi - 2 * r) hi) :=
        hq_ze.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hsub hs⟩)
      have hvan : ∀ k < m - 1, iteratedDerivWithin k (fun s => q (x₀, s)) (Icc (hi - 2 * r) hi) hi = 0 := by
        intro k hk
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ k hk.le hi ⟨by linarith, le_rfl⟩,
          hq_ze.2 k (by omega) (x₀, hi) (Or.inr (abs_of_pos (hlo.trans hlt)))]
        simp
      have hbd : ∀ s ∈ Icc (hi - 2 * r) hi,
          |iteratedDerivWithin (m - 1) (fun t => q (x₀, t)) (Icc (hi - 2 * r) hi) s| ≤ ε := by
        intro s hs
        rw [iteratedDerivWithin_slice_eq hlt (by linarith) hsub hq_ze.1 x₀ (m - 1) le_rfl s hs,
          ← Real.norm_eq_abs]
        have hle := (iteratedFDerivWithin ℝ (m - 1) q S (x₀, s)).le_opNorm (fun _ => ((0 : ℝ), (1 : ℝ)))
        have hprod1 : ∏ _ : Fin (m - 1), ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [hprod1, mul_one] at hle
        exact hle.trans (hD_le hi s (Or.inr ⟨hlt.le, le_rfl⟩) (Or.inr (abs_of_pos (hlo.trans hlt))) (hsub hs)
          (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1]))
      have ht := abs_le_taylor_right (by linarith : hi - 2 * r < hi) hε.le hf_cd hvan hbd a.2
        ⟨hhi_near, hpos.2⟩
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hpos.2]) (by linarith) (m - 1)) hε.le)

/-- **Integration by parts without boundary vanishing for `ZeroExtCyl` functions:**
if `1 ≤ m`, `q` is `P`-periodic, `ZeroExtCyl lo hi m q`, and `g` is the `L²` weak `dxyAux i j`
derivative of `q` (`j ≤ m`), then IBP holds against ANY globally smooth `P`-periodic `ψ`. -/
theorem weakDeriv_zeroExt_ibp {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {m i j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m)
    {q g : ℝ × ℝ → ℝ} (hq_int : Integrable q (cylμ P lo hi))
    (hq_per : ∀ a : ℝ × ℝ, q (a.1 + P, a.2) = q a)
    (hq_ze : ZeroExtCyl lo hi m q)
    (hg_int : Integrable g (cylμ P lo hi))
    (hweak : ∀ φ : ℝ × ℝ → ℝ, IsTestCyl P lo hi φ →
      ∫ p, q p * dxyAux i j φ p ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ p, g p * φ p ∂(cylμ P lo hi))
    {ψ : ℝ × ℝ → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_per : ∀ x y : ℝ, ψ (x + P, y) = ψ (x, y)) :
    ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) =
      (-1 : ℝ) ^ (i + j) * ∫ p, g p * ψ p ∂(cylμ P lo hi) := by
  let μ := cylμ P lo hi
  -- Uniform bound `Mψ` on `|dxyAux i (j - l) ψ p|` for all `l ≤ j` and `p ∈ Icc 0 P × Icc (-hi) hi`
  have hMψ_ex : ∀ l : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc 0 P ×ˢ Icc (-hi) hi, |dxyAux i (j - l) ψ p| ≤ M := by
    intro l
    let e : Fin (i + (j - l)) → ℝ × ℝ := fun s => if (s : ℕ) < i then (1, 0) else (0, 1)
    have hcont : Continuous (dxyAux i (j - l) ψ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + (j - l)) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_cd.continuous_iteratedFDeriv (by simp))
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    exact ⟨max M₀ 0, le_max_right _ _, fun p hp =>
      (by simpa [Real.norm_eq_abs] using hM₀ p hp : |dxyAux i (j - l) ψ p| ≤ M₀).trans (le_max_left _ _)⟩
  choose Mf hMf_nn hMf using hMψ_ex
  let Mψ : ℝ := (Finset.range (j + 1)).sup' ⟨0, by simp⟩ Mf
  have hMψ_nn : 0 ≤ Mψ := (hMf_nn 0).trans (Finset.le_sup' Mf (by simp : 0 ∈ Finset.range (j + 1)))
  have hMψ : ∀ l ≤ j, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi, |dxyAux i (j - l) ψ p| ≤ Mψ := by
    intro l hl p hp
    have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
      rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
    exact (hMf l p hp').trans (Finset.le_sup' Mf (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))
  -- Uniform bound on `collarCut` derivatives
  have hCcut_ex : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ y : ℝ, |iteratedDeriv l (collarCut lo hi r) y| ≤ C * r⁻¹ ^ l :=
    fun l => collarCut_iteratedDeriv_bound hlo l
  choose Cf hCf_nn hCf using hCcut_ex
  let Ccut : ℝ := (Finset.range (j + 1)).sup' ⟨0, by simp⟩ Cf
  have hCcut_nn : 0 ≤ Ccut := (hCf_nn 0).trans (Finset.le_sup' Cf (by simp : 0 ∈ Finset.range (j + 1)))
  have hCcut : ∀ l ≤ j, ∀ r > 0, ∀ y : ℝ, |iteratedDeriv l (collarCut lo hi r) y| ≤ Ccut * r⁻¹ ^ l :=
    fun l hl r hr y => (hCf l r hr y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Cf (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) (by positivity))
  -- For `n : ℕ`, set `r_n = ((hi - lo) / 16) / (n + 1)` and `φ_n(p) = ψ(p) * collarCut lo hi r_n p.2`
  let rseq : ℕ → ℝ := fun n => min 1 ((hi - lo) / 16) / ((n : ℝ) + 1)
  have hrseq_pos : ∀ n, 0 < rseq n := fun n => by
    dsimp only [rseq]; positivity
  have hrseq_le1 : ∀ n, rseq n ≤ 1 := fun n => by
    dsimp only [rseq]
    calc min 1 ((hi - lo) / 16) / ((n : ℝ) + 1)
        ≤ 1 / 1 := div_le_div₀ zero_le_one (min_le_left _ _) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = 1 := div_one 1
  have hrseq_tend : Tendsto rseq atTop (𝓝 0) := by
    simpa [rseq] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Each `φ_n` is `IsTestCyl P lo hi`
  let φseq : ℕ → ℝ × ℝ → ℝ := fun n p => ψ p * collarCut lo hi (rseq n) p.2
  have hφ_test : ∀ n, IsTestCyl P lo hi (φseq n) := fun n =>
    ⟨hψ_cd.mul (collarCut_smooth.comp contDiff_snd),
      fun x y => by simp only [φseq, hψ_per x y],
      rseq n, hrseq_pos n,
      fun p hp => by dsimp only [φseq]; rw [collarCut_eq_zero_of_near_bdry hlo (hrseq_pos n) hp, mul_zero]⟩
  -- Pointwise convergence of `collarCut lo hi (rseq n) p.2 → 1` a.e. on `μ`
  have hcut_ae_tend : ∀ᵐ p ∂μ, Tendsto (fun n => collarCut lo hi (rseq n) p.2) atTop (𝓝 1) := by
    have hae_cyl : ∀ᵐ p ∂μ, p ∈ Ioc 0 P ×ˢ cylE lo hi := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have hae_ne : ∀ᵐ p ∂μ, |p.2| ≠ lo ∧ |p.2| ≠ hi := by
      have hnull : μ {p : ℝ × ℝ | |p.2| = lo ∨ |p.2| = hi} = 0 := by
        have hsub : {p : ℝ × ℝ | |p.2| = lo ∨ |p.2| = hi} ⊆ (univ : Set ℝ) ×ˢ ({-hi, -lo, lo, hi} : Set ℝ) := by
          intro p hp
          refine ⟨trivial, ?_⟩
          rcases hp with h | h
          · rcases abs_eq hlo.le |>.1 h with h1 | h1 <;> simp [h1]
          · rcases abs_eq (hlo.trans hlt).le |>.1 h with h1 | h1 <;> simp [h1]
        refine measure_mono_null hsub ?_
        dsimp only [μ, cylμ]
        rw [Measure.prod_prod]
        have hfin : volume.restrict (cylE lo hi) ({-hi, -lo, lo, hi} : Set ℝ) = 0 := by
          have hfin_set : ({-hi, -lo, lo, hi} : Set ℝ).Finite := by simp
          rw [Measure.restrict_apply hfin_set.measurableSet]
          exact measure_mono_null inter_subset_left (hfin_set.measure_zero _)
        rw [hfin, mul_zero]
      rw [ae_iff]; convert hnull using 2; ext p; simp; tauto
    filter_upwards [hae_cyl, hae_ne] with p hp ⟨hne1, hne2⟩
    have hgt : lo < |p.2| := by
      have hge : lo ≤ |p.2| := by
        rcases hp.2 with h | h
        · rw [abs_of_nonpos (by linarith [h.2])]; linarith [h.2]
        · rw [abs_of_nonneg (by linarith [h.1])]; exact h.1
      exact lt_of_le_of_ne hge hne1.symm
    have hlt' : |p.2| < hi := by
      have hle : |p.2| ≤ hi := by
        rcases hp.2 with h | h
        · rw [abs_of_nonpos (by linarith [h.2])]; linarith [h.1]
        · rw [abs_of_nonneg (by linarith [h.1])]; exact h.2
      exact lt_of_le_of_ne hle hne2
    let gap : ℝ := min (|p.2| - lo) (hi - |p.2|)
    have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hrseq_tend (gap / 2) (half_pos hgap_pos)
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn_ge
    have hn := hN₀ n hn_ge
    rw [Real.dist_eq, sub_zero, abs_of_pos (hrseq_pos n)] at hn
    have h1 : lo + 2 * rseq n ≤ |p.2| := by
      have : gap ≤ |p.2| - lo := min_le_left _ _
      linarith
    have h2 : |p.2| ≤ hi - 2 * rseq n := by
      have : gap ≤ hi - |p.2| := min_le_right _ _
      linarith
    exact (collarCut_eq_one_of_interior hlo (hrseq_pos n) h1 h2).symm
  have hMψ0_ex : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ p ∈ Icc 0 P ×ˢ Icc (-hi) hi, |ψ p| ≤ M₀ := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hψ_cd.continuous.continuousOn
    exact ⟨max M₀ 0, le_max_right _ _, fun p hp =>
      (by simpa [Real.norm_eq_abs] using hM₀ p hp : |ψ p| ≤ M₀).trans (le_max_left _ _)⟩
  obtain ⟨Mψ0, hMψ0_nn, hMψ0⟩ := hMψ0_ex
  -- (A) RHS limit: `∫ g * φ_n → ∫ g * ψ` by DCT
  have hae_cyl : ∀ᵐ p ∂μ, p ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  have hrhs_tend : Tendsto (fun n => ∫ p, g p * φseq n p ∂μ) atTop (𝓝 (∫ p, g p * ψ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => Mψ0 * |g p|)
      (fun n => hg_int.aestronglyMeasurable.mul (hφ_test n).1.continuous.aestronglyMeasurable)
      (hg_int.abs.const_mul Mψ0) (fun n => ?_) ?_
    · filter_upwards [hae_cyl] with p hp
      dsimp only [φseq]
      have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
        rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
      have hcb := collarCut_bounds (lo := lo) (hi := hi) hlo (hrseq_pos n) (y := p.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcb.1]
      calc |g p| * (|ψ p| * collarCut lo hi (rseq n) p.2)
          ≤ |g p| * (Mψ0 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hMψ0 p hp') hcb.2 hcb.1 hMψ0_nn) (abs_nonneg _)
        _ = Mψ0 * |g p| := by ring
    · filter_upwards [hcut_ae_tend] with p hp
      simpa [φseq] using (tendsto_const_nhds.mul hp).const_mul (g p)
  -- (B) LHS `l = 0` term: `∫ q * dxyAux i j ψ * collarCut r_n → ∫ q * dxyAux i j ψ` by DCT
  have hlhs0_tend : Tendsto (fun n => ∫ p, q p * dxyAux i j ψ p * collarCut lo hi (rseq n) p.2 ∂μ)
      atTop (𝓝 (∫ p, q p * dxyAux i j ψ p ∂μ)) := by
    let e : Fin (i + j) → ℝ × ℝ := fun s => if (s : ℕ) < i then (1, 0) else (0, 1)
    have hdψ_cont : Continuous (dxyAux i j ψ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
        (hψ_cd.continuous_iteratedFDeriv (by simp))
    refine tendsto_integral_of_dominated_convergence (fun p => Mψ * |q p|)
      (fun n => (hq_int.aestronglyMeasurable.mul hdψ_cont.aestronglyMeasurable).mul
        (collarCut_smooth.continuous.comp continuous_snd).aestronglyMeasurable)
      (hq_int.abs.const_mul Mψ) (fun n => ?_) ?_
    · filter_upwards [hae_cyl] with p hp
      have hcb := collarCut_bounds (lo := lo) (hi := hi) hlo (hrseq_pos n) (y := p.2)
      have hdle : |dxyAux i j ψ p| ≤ Mψ := by simpa [Nat.sub_zero] using hMψ 0 (Nat.zero_le j) p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hcb.1]
      calc |q p| * |dxyAux i j ψ p| * collarCut lo hi (rseq n) p.2
          ≤ |q p| * Mψ * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hdle (abs_nonneg _)) hcb.2 hcb.1 (by positivity)
        _ = Mψ * |q p| := by ring
    · filter_upwards [hcut_ae_tend] with p hp
      simpa using tendsto_const_nhds.mul hp
  -- (C) LHS `1 ≤ l ≤ j` collar remainder terms vanish as `n → ∞`
  have hrem_tend : ∀ l : ℕ, 1 ≤ l → l ≤ j →
      Tendsto (fun n => ∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
        iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ) atTop (𝓝 0) := by
    intro l hl1 hlj
    rw [Metric.tendsto_atTop]
    intro τ hτ
    -- Choose `ε > 0` small enough for the collar decay bound
    let Kconst : ℝ := ((j.choose l : ℝ) + 1) * (P * 8) * (2 : ℝ) ^ (m - 1) * (Mψ + 1) * (Ccut + 1)
    have hKconst_pos : 0 < Kconst := by dsimp only [Kconst]; positivity
    let ε : ℝ := τ / (2 * Kconst)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨r₀, hr₀_pos, _, hdecay⟩ := zeroExtCyl_collar_decay hP hlo hlt hm hq_per hq_ze hε_pos
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hrseq_tend r₀ hr₀_pos
    refine ⟨N₀, fun n hn => ?_⟩
    have hrn_lt : rseq n < r₀ := by
      have h1 := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hrseq_pos n)] at h1
    have hrn_pos : 0 < rseq n := hrseq_pos n
    have hrn_le1 : rseq n ≤ 1 := hrseq_le1 n
    -- Collar set in `y`: where `|y| ≤ lo + 2r` or `hi - 2r ≤ |y|` inside `cylE lo hi`
    let ColY : Set ℝ := Icc (-hi) (-hi + 2 * rseq n) ∪ Icc (-lo - 2 * rseq n) (-lo) ∪
      Icc lo (lo + 2 * rseq n) ∪ Icc (hi - 2 * rseq n) hi
    have hColY_meas : MeasurableSet ColY :=
      ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union measurableSet_Icc
    have hColY_vol : volume ColY ≤ ENNReal.ofReal (8 * rseq n) := by
      have h1 : volume (Icc (-hi) (-hi + 2 * rseq n)) = ENNReal.ofReal (2 * rseq n) := by
        rw [Real.volume_Icc]; ring_nf
      have h2 : volume (Icc (-lo - 2 * rseq n) (-lo)) = ENNReal.ofReal (2 * rseq n) := by
        rw [Real.volume_Icc]; ring_nf
      have h3 : volume (Icc lo (lo + 2 * rseq n)) = ENNReal.ofReal (2 * rseq n) := by
        rw [Real.volume_Icc]; ring_nf
      have h4 : volume (Icc (hi - 2 * rseq n) hi) = ENNReal.ofReal (2 * rseq n) := by
        rw [Real.volume_Icc]; ring_nf
      calc volume ColY
          ≤ volume (Icc (-hi) (-hi + 2 * rseq n) ∪ Icc (-lo - 2 * rseq n) (-lo) ∪ Icc lo (lo + 2 * rseq n)) +
              volume (Icc (hi - 2 * rseq n) hi) := measure_union_le _ _
        _ ≤ (volume (Icc (-hi) (-hi + 2 * rseq n) ∪ Icc (-lo - 2 * rseq n) (-lo)) +
              volume (Icc lo (lo + 2 * rseq n))) + volume (Icc (hi - 2 * rseq n) hi) := by
            gcongr; exact measure_union_le _ _
        _ ≤ ((volume (Icc (-hi) (-hi + 2 * rseq n)) + volume (Icc (-lo - 2 * rseq n) (-lo))) +
              volume (Icc lo (lo + 2 * rseq n))) + volume (Icc (hi - 2 * rseq n) hi) := by
            gcongr; exact measure_union_le _ _
        _ = ENNReal.ofReal (8 * rseq n) := by
            rw [h1, h2, h3, h4, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    let ColSet : Set (ℝ × ℝ) := Ioc 0 P ×ˢ ColY
    have hColSet_meas : MeasurableSet ColSet := measurableSet_Ioc.prod hColY_meas
    have hColSet_vol : μ ColSet ≤ ENNReal.ofReal (P * (8 * rseq n)) := by
      dsimp only [μ, cylμ, ColSet]
      rw [Measure.prod_prod]
      have h1 : volume.restrict (Ioc 0 P) (Ioc 0 P) = ENNReal.ofReal P := by
        rw [Measure.restrict_apply_self, Real.volume_Ioc, sub_zero]
      have h2 : volume.restrict (cylE lo hi) ColY ≤ ENNReal.ofReal (8 * rseq n) :=
        (Measure.restrict_le_self _).trans hColY_vol
      rw [h1, ENNReal.ofReal_mul hP.le]
      gcongr
    -- Pointwise bound on the integrand: zero outside `ColSet` (a.e. `μ`), bounded by `B` on `ColSet`
    let B : ℝ := (j.choose l : ℝ) * (ε * (2 * rseq n) ^ (m - 1)) * Mψ * (Ccut * (rseq n)⁻¹ ^ l)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hpt_bd : ∀ᵐ p ∂μ,
        ‖(j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p * iteratedDeriv l (collarCut lo hi (rseq n)) p.2)‖ ≤
          ColSet.indicator (fun _ => B) p := by
      filter_upwards [hae_cyl] with p hp
      by_cases hmem : p ∈ ColSet
      · rw [indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        have hnear : |p.2| ≤ lo + 2 * rseq n ∨ hi - 2 * rseq n ≤ |p.2| := by
          rcases hmem.2 with ((h1 | h2) | h3) | h4
          · right; rw [abs_of_nonpos (by linarith [h1.2, hp.2.elim (fun h => h.2) (fun h => by linarith [h.1, h1.2, hrn_lt])])]
            linarith [h1.2]
          · left; rw [abs_of_nonpos (by linarith [h2.2])]; linarith [h2.1]
          · left; rw [abs_of_nonneg (by linarith [h3.1])]; exact h3.2
          · right; rw [abs_of_nonneg (by linarith [h4.1, hlo, hlt, hrn_lt])]; exact h4.1
        have hq_bd := hdecay (rseq n) hrn_pos hrn_lt.le p ⟨trivial, hp.2⟩ hnear
        have hd_bd := hMψ l hlj p hp
        have hc_bd := hCcut l hlj (rseq n) hrn_pos p.2
        dsimp only [B]
        rw [← mul_assoc, ← mul_assoc]
        gcongr
      · rw [indicator_of_notMem hmem, Real.norm_eq_abs]
        have hnot_colY : p.2 ∉ ColY := fun h => hmem ⟨hp.1, h⟩
        have hmid : lo + 2 * rseq n < |p.2| ∧ |p.2| < hi - 2 * rseq n := by
          rcases hp.2 with hneg | hpos
          · rw [abs_of_nonpos (by linarith [hneg.2])]
            constructor
            · by_contra hle; push Not at hle
              exact hnot_colY (Or.inl (Or.inl (Or.inr ⟨by linarith, hneg.2⟩)))
            · by_contra hle; push Not at hle
              exact hnot_colY (Or.inl (Or.inl (Or.inl ⟨hneg.1, by linarith⟩)))
          · rw [abs_of_nonneg (by linarith [hpos.1])]
            constructor
            · by_contra hle; push Not at hle
              exact hnot_colY (Or.inl (Or.inr ⟨hpos.1, hle⟩))
            · by_contra hle; push Not at hle
              exact hnot_colY (Or.inr ⟨hle, hpos.2⟩)
        rw [collarCut_iteratedDeriv_zero_of_not_collar hlo hrn_pos hl1 (Or.inr (Or.inl hmid)),
          mul_zero, mul_zero, abs_zero]
    -- Integrate the bound!
    let e' : Fin (i + (j - l)) → ℝ × ℝ := fun s => if (s : ℕ) < i then (1, 0) else (0, 1)
    have hdψ'_cont : Continuous (dxyAux i (j - l) ψ) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + (j - l)) => ℝ × ℝ) ℝ e').continuous.comp
        (hψ_cd.continuous_iteratedFDeriv (by simp))
    have hcutl_cont : Continuous (iteratedDeriv l (collarCut lo hi (rseq n))) :=
      collarCut_smooth.continuous_iteratedDeriv l (by simp)
    have hind_int : Integrable (ColSet.indicator (fun _ : ℝ × ℝ => B)) μ := by
      have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
      exact (integrable_const B).indicator hColSet_meas
    have hmeas_f : AEStronglyMeasurable
        (fun p => (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p * iteratedDeriv l (collarCut lo hi (rseq n)) p.2)) μ :=
      ((hq_int.aestronglyMeasurable.mul hdψ'_cont.aestronglyMeasurable).mul
        (hcutl_cont.comp continuous_snd).aestronglyMeasurable).const_mul _
    have hf_int : Integrable
        (fun p => (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p * iteratedDeriv l (collarCut lo hi (rseq n)) p.2)) μ :=
      hind_int.mono' hmeas_f hpt_bd
    rw [Real.dist_eq, sub_zero]
    have hstep1 : |∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
        iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ| ≤ P * (8 * rseq n) * B := by
      calc |∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
              iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ|
          = ‖∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
              iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖(j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
              iteratedDeriv l (collarCut lo hi (rseq n)) p.2)‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ p, ColSet.indicator (fun _ => B) p ∂μ :=
            integral_mono_ae hf_int.norm hind_int hpt_bd
        _ = (μ ColSet).toReal * B := by
            rw [integral_indicator_const B hColSet_meas, smul_eq_mul, Measure.real_def]
        _ ≤ P * (8 * rseq n) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB_nn
            have hfin : ENNReal.ofReal (P * (8 * rseq n)) ≠ ⊤ := ENNReal.ofReal_ne_top
            calc (μ ColSet).toReal ≤ (ENNReal.ofReal (P * (8 * rseq n))).toReal :=
                  ENNReal.toReal_mono hfin hColSet_vol
              _ = P * (8 * rseq n) := ENNReal.toReal_ofReal (by positivity)
    have hpow_le : rseq n * (rseq n) ^ (m - 1) * (rseq n)⁻¹ ^ l ≤ 1 := by
      have hm_eq : rseq n * (rseq n) ^ (m - 1) = (rseq n) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have hl_le_m : l ≤ m := hlj.trans hj
      have hsplit : (rseq n) ^ m = (rseq n) ^ (m - l) * (rseq n) ^ l := by
        rw [← pow_add, Nat.sub_add_cancel hl_le_m]
      rw [hm_eq, hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero l hrn_pos.ne'), mul_one]
      exact pow_le_one₀ hrn_pos.le hrn_le1
    have hstep2 : P * (8 * rseq n) * B ≤ Kconst * ε := by
      dsimp only [B, Kconst]
      rw [mul_pow]
      have hrearr : P * (8 * rseq n) * ((j.choose l : ℝ) * (ε * ((2 : ℝ) ^ (m - 1) * (rseq n) ^ (m - 1))) *
            Mψ * (Ccut * (rseq n)⁻¹ ^ l)) =
          ((j.choose l : ℝ) * (P * 8) * (2 : ℝ) ^ (m - 1) * Mψ * Ccut * ε) *
            (rseq n * (rseq n) ^ (m - 1) * (rseq n)⁻¹ ^ l) := by ring
      rw [hrearr]
      calc ((j.choose l : ℝ) * (P * 8) * (2 : ℝ) ^ (m - 1) * Mψ * Ccut * ε) *
              (rseq n * (rseq n) ^ (m - 1) * (rseq n)⁻¹ ^ l)
          ≤ ((j.choose l : ℝ) * (P * 8) * (2 : ℝ) ^ (m - 1) * Mψ * Ccut * ε) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (j.choose l : ℝ) * (P * 8) * (2 : ℝ) ^ (m - 1) * Mψ * Ccut * ε := mul_one _
        _ ≤ ((j.choose l : ℝ) + 1) * (P * 8) * (2 : ℝ) ^ (m - 1) * (Mψ + 1) * (Ccut + 1) * ε := by
            have h1 : (j.choose l : ℝ) ≤ (j.choose l : ℝ) + 1 := by linarith
            have h2 : Mψ ≤ Mψ + 1 := by linarith
            have h3 : Ccut ≤ Ccut + 1 := by linarith
            gcongr
    have hstep3 : Kconst * ε < τ := by
      dsimp only [ε]
      have h1 : Kconst * (τ / (2 * Kconst)) = τ / 2 := by field_simp [hKconst_pos.ne']
      linarith
    exact lt_of_le_of_lt (hstep1.trans hstep2) hstep3
  -- (D) Combine Leibniz expansion for `∫ q * dxyAux i j (φ_n)` and take `n → ∞`!
  have hlhs_eq : ∀ n, ∫ p, q p * dxyAux i j (φseq n) p ∂μ =
      (∫ p, q p * dxyAux i j ψ p * collarCut lo hi (rseq n) p.2 ∂μ) +
      ∑ l ∈ Finset.Ico 1 (j + 1),
        ∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
          iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ := by
    intro n
    have hleib : ∀ p, q p * dxyAux i j (φseq n) p =
        ∑ l ∈ Finset.range (j + 1),
          (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
            iteratedDeriv l (collarCut lo hi (rseq n)) p.2) := by
      intro p
      dsimp only [φseq]
      rw [dxyAux_mul_snd hψ_cd collarCut_smooth p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hleib]
    have hint_each : ∀ l ∈ Finset.range (j + 1),
        Integrable (fun p => (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
          iteratedDeriv l (collarCut lo hi (rseq n)) p.2)) μ := by
      intro l hl
      have hl' : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      let e' : Fin (i + (j - l)) → ℝ × ℝ := fun s => if (s : ℕ) < i then (1, 0) else (0, 1)
      have hdψ'_cont : Continuous (dxyAux i (j - l) ψ) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + (j - l)) => ℝ × ℝ) ℝ e').continuous.comp
          (hψ_cd.continuous_iteratedFDeriv (by simp))
      have hcutl_cont : Continuous (iteratedDeriv l (collarCut lo hi (rseq n))) :=
        collarCut_smooth.continuous_iteratedDeriv l (by simp)
      refine (hq_int.abs.const_mul ((j.choose l : ℝ) * Mψ * (Ccut * (rseq n)⁻¹ ^ l))).mono'
        (((hq_int.aestronglyMeasurable.mul hdψ'_cont.aestronglyMeasurable).mul
          (hcutl_cont.comp continuous_snd).aestronglyMeasurable).const_mul _) ?_
      filter_upwards [hae_cyl] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 := hMψ l hl' p hp
      have h2 := hCcut l hl' (rseq n) (hrseq_pos n) p.2
      calc (j.choose l : ℝ) * (|q p| * |dxyAux i (j - l) ψ p| * |iteratedDeriv l (collarCut lo hi (rseq n)) p.2|)
          ≤ (j.choose l : ℝ) * (|q p| * Mψ * (Ccut * (rseq n)⁻¹ ^ l)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
        _ = (j.choose l : ℝ) * Mψ * (Ccut * (rseq n)⁻¹ ^ l) * |q p| := by ring
    rw [MeasureTheory.integral_finsetSum _ hint_each]
    have hsplit : Finset.range (j + 1) = insert 0 (Finset.Ico 1 (j + 1)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1; simp [Nat.choose_zero_right, iteratedDeriv_zero]
  have hsum_rem_tend : Tendsto (fun n => ∑ l ∈ Finset.Ico 1 (j + 1),
      ∫ p, (j.choose l : ℝ) * (q p * dxyAux i (j - l) ψ p *
        iteratedDeriv l (collarCut lo hi (rseq n)) p.2) ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _l ∈ Finset.Ico 1 (j + 1), (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finsetSum fun l hl =>
      hrem_tend l (Finset.mem_Ico.1 hl).1 (Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2)
  have hlhs_tend : Tendsto (fun n => ∫ p, q p * dxyAux i j (φseq n) p ∂μ) atTop
      (𝓝 (∫ p, q p * dxyAux i j ψ p ∂μ)) := by
    simp_rw [hlhs_eq]
    simpa [add_zero] using hlhs0_tend.add hsum_rem_tend
  have heq_n : ∀ n, ∫ p, q p * dxyAux i j (φseq n) p ∂μ =
      (-1 : ℝ) ^ (i + j) * ∫ p, g p * φseq n p ∂μ := fun n => hweak (φseq n) (hφ_test n)
  have hrhs_tend' : Tendsto (fun n => ∫ p, q p * dxyAux i j (φseq n) p ∂μ) atTop
      (𝓝 ((-1 : ℝ) ^ (i + j) * ∫ p, g p * ψ p ∂μ)) := by
    simp_rw [heq_n]
    exact hrhs_tend.const_mul ((-1 : ℝ) ^ (i + j))
  exact tendsto_nhds_unique hlhs_tend hrhs_tend'

/-! ### Outward dilation mollification for `ZeroExt` test-function approximation -/

/-- Smooth outward dilation of `cylE lo hi` away from the band midpoints `±(lo + hi)/2`. -/
def outwardY (lo hi δ y : ℝ) : ℝ :=
  (1 + δ) * y - δ * ((lo + hi) / 2) * stepSign lo y

lemma outwardY_smooth {lo hi δ : ℝ} : ContDiff ℝ ∞ (outwardY lo hi δ) :=
  (contDiff_const.mul contDiff_id).sub (contDiff_const.mul stepSign_smooth)

lemma outwardY_pos_band {lo hi δ y : ℝ} (hlo : 0 < lo) (hy : lo / 4 ≤ y) :
    outwardY lo hi δ y = (1 + δ) * y - δ * ((lo + hi) / 2) := by
  dsimp only [outwardY]; rw [stepSign_eq_one hlo hy, mul_one]

lemma outwardY_neg_band {lo hi δ y : ℝ} (hlo : 0 < lo) (hy : y ≤ -lo / 4) :
    outwardY lo hi δ y = (1 + δ) * y + δ * ((lo + hi) / 2) := by
  dsimp only [outwardY]; rw [stepSign_eq_neg_one hlo hy]; ring

private lemma stepSign_abs_le_one {lo : ℝ} (hlo : 0 < lo) (y : ℝ) : |stepSign lo y| ≤ 1 := by
  rcases le_total y (-lo / 4) with h1 | h1
  · rw [stepSign_eq_neg_one hlo h1]; norm_num
  · rcases le_total (lo / 4) y with h2 | h2
    · rw [stepSign_eq_one hlo h2]; norm_num
    · dsimp only [stepSign]
      have h0 : 0 ≤ ∫ t in (-lo / 4)..y, moll1D (lo / 4) t :=
        intervalIntegral.integral_nonneg h1 fun t _ => moll1D_nonneg (by linarith) _
      have hle1 : ∫ t in (-lo / 4)..y, moll1D (lo / 4) t ≤ 1 := by
        have hcont : Continuous (moll1D (lo / 4)) := (moll1D_smooth (ε := lo / 4)).continuous
        have hsub := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable (-lo / 4) y) (hcont.intervalIntegrable y (lo / 4))
        have hnn : 0 ≤ ∫ t in y..(lo / 4), moll1D (lo / 4) t :=
          intervalIntegral.integral_nonneg h2 fun t _ => moll1D_nonneg (by linarith) _
        have hfull : ∫ t in (-lo / 4)..(lo / 4), moll1D (lo / 4) t = 1 := by
          have := stepSign_eq_one hlo (le_rfl : lo / 4 ≤ lo / 4)
          dsimp only [stepSign] at this; linarith
        linarith
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Outward-dilated mollification of `q` on `ℝ / Pℤ × cylE lo hi`. -/
def outwardMoll (P lo hi δ ε : ℝ) (hP : 0 < P) (q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ p, mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2) * q p ∂(cylμ P lo hi)

lemma outwardMoll_smooth {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hε0 : 0 < ε) (hεP : ε < P / 4) {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi)) :
    ContDiff ℝ ∞ (outwardMoll P lo hi δ ε hP q) := by
  refine contDiff_integral_smooth_kernel hlo hlt ?_ hq
  exact ((mollPer_smooth hP hε0 hεP).comp ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd))).mul
    (moll1D_smooth.comp ((outwardY_smooth.comp (contDiff_snd.comp contDiff_fst)).sub
      (contDiff_snd.comp contDiff_snd)))

lemma outwardMoll_periodic {P lo hi δ ε : ℝ} (hP : 0 < P) (q : ℝ × ℝ → ℝ) (x y : ℝ) :
    outwardMoll P lo hi δ ε hP q (x + P, y) = outwardMoll P lo hi δ ε hP q (x, y) := by
  dsimp only [outwardMoll]
  congr 1; ext p
  rw [show x + P - p.1 = (x - p.1) + P by ring, mollPer_periodic hP]

/-- `outwardMoll q` is a genuine test function `IsTestCyl P lo hi`! -/
lemma outwardMoll_isTestCyl {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hδlo : δ * (lo + hi) / 2 < lo / 4)
    (hε0 : 0 < ε) (hεP : ε < P / 4) (hεlo : ε < lo / 4) (hεy : ε < δ * (hi - lo) / 4)
    {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi)) :
    IsTestCyl P lo hi (outwardMoll P lo hi δ ε hP q) := by
  refine ⟨outwardMoll_smooth hP hlo hlt hε0 hεP hq, outwardMoll_periodic hP q,
    δ * (hi - lo) / 8, by positivity, fun a ha => ?_⟩
  dsimp only [outwardMoll]
  suffices hzero : ∀ᵐ p ∂(cylμ P lo hi),
      mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2) * q p = 0 by
    rw [integral_congr_ae hzero, integral_zero]
  rw [cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
  have hp_abs : lo ≤ |p.2| ∧ |p.2| ≤ hi := by
    rcases hp.2 with h | h
    · rw [abs_of_nonpos (by linarith [h.2])]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [abs_of_nonneg (by linarith [h.1])]; exact h
  have hdist : ε ≤ |outwardY lo hi δ a.2 - p.2| := by
    have htri : |(|outwardY lo hi δ a.2| - |p.2|)| ≤ |outwardY lo hi δ a.2 - p.2| :=
      abs_abs_sub_abs_le_abs_sub _ _
    rcases ha with hlow | hhigh
    · -- `|a.2| ≤ lo + δ * (hi - lo) / 8`
      by_cases hsmall : |a.2| ≤ lo / 4
      · -- Near 0: `|outwardY(a.2)| ≤ (1+δ)*(lo/4) + δ*(lo+hi)/2 < (5/8)*lo < lo - ε`
        have hhi_pos : 0 < hi := hlo.trans hlt
        have hstep : |stepSign lo a.2| ≤ 1 := stepSign_abs_le_one hlo a.2
        have hcoef_pos : 0 < δ * ((lo + hi) / 2) := by positivity
        have hout_le : |outwardY lo hi δ a.2| ≤ (1 + δ) * (lo / 4) + δ * ((lo + hi) / 2) := by
          dsimp only [outwardY]
          calc |(1 + δ) * a.2 - δ * ((lo + hi) / 2) * stepSign lo a.2|
              ≤ |(1 + δ) * a.2| + |δ * ((lo + hi) / 2) * stepSign lo a.2| := abs_sub _ _
            _ = (1 + δ) * |a.2| + δ * ((lo + hi) / 2) * |stepSign lo a.2| := by
                rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + δ), abs_of_pos hcoef_pos]
            _ ≤ (1 + δ) * (lo / 4) + δ * ((lo + hi) / 2) * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hsmall (by linarith))
                  (mul_le_mul_of_nonneg_left hstep hcoef_pos.le)
            _ = (1 + δ) * (lo / 4) + δ * ((lo + hi) / 2) := by rw [mul_one]
        have hgap : ε ≤ |p.2| - |outwardY lo hi δ a.2| := by nlinarith
        have h2 : |p.2| - |outwardY lo hi δ a.2| ≤ |(|outwardY lo hi δ a.2| - |p.2|)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      · -- `lo / 4 < |a.2| ≤ lo + δ * (hi - lo) / 8`
        push Not at hsmall
        have hout_eq : |outwardY lo hi δ a.2| = (1 + δ) * |a.2| - δ * ((lo + hi) / 2) := by
          rcases le_total 0 a.2 with h0 | h0
          · rw [abs_of_nonneg h0] at hsmall ⊢
            rw [outwardY_pos_band hlo hsmall.le, abs_of_nonneg (by nlinarith)]
          · rw [abs_of_nonpos h0] at hsmall ⊢
            rw [outwardY_neg_band hlo (by linarith)]
            have hneg : (1 + δ) * a.2 + δ * ((lo + hi) / 2) ≤ 0 := by nlinarith
            rw [abs_of_nonpos hneg]; ring
        have hgap : ε ≤ |p.2| - |outwardY lo hi δ a.2| := by nlinarith
        have h2 : |p.2| - |outwardY lo hi δ a.2| ≤ |(|outwardY lo hi δ a.2| - |p.2|)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
    · -- `hi - δ * (hi - lo) / 8 ≤ |a.2|`
      have hgt : lo / 4 < |a.2| := by nlinarith
      have hout_eq : |outwardY lo hi δ a.2| = (1 + δ) * |a.2| - δ * ((lo + hi) / 2) := by
        rcases le_total 0 a.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hgt ⊢
          rw [outwardY_pos_band hlo hgt.le, abs_of_nonneg (by nlinarith)]
        · rw [abs_of_nonpos h0] at hgt ⊢
          rw [outwardY_neg_band hlo (by linarith)]
          have hneg : (1 + δ) * a.2 + δ * ((lo + hi) / 2) ≤ 0 := by nlinarith
          rw [abs_of_nonpos hneg]; ring
      have hgap : ε ≤ |outwardY lo hi δ a.2| - |p.2| := by nlinarith
      linarith [le_abs_self (|outwardY lo hi δ a.2| - |p.2|)]
  rw [moll1D_zero_of_le hε0 hdist, mul_zero, zero_mul]

private lemma outwardMoll_kernel_symm {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo)
    (hε0 : 0 < ε) (hεP : ε < P / 4) (i j : ℕ) {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) (p : ℝ × ℝ) :
    dxyAux i j (fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε (outwardY lo hi δ b.2 - p.2)) a =
      (-1 : ℝ) ^ (i + j) * (1 + δ) ^ j *
        dxyAux i j (fun p' => mollPer P ε hP (a.1 - p'.1) * moll1D ε (outwardY lo hi δ a.2 - p'.2)) p := by
  let c : ℝ := if 0 ≤ a.2 then -(δ * ((lo + hi) / 2)) else δ * ((lo + hi) / 2)
  have hout_ev : (fun b : ℝ × ℝ => mollPer P ε hP (b.1 - p.1) * moll1D ε (outwardY lo hi δ b.2 - p.2)) =ᶠ[𝓝 a]
      fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε ((1 + δ) * b.2 + c - p.2) := by
    rcases ha with hneg | hpos
    · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (by linarith [hneg.2] : a.2 < -lo / 4)] with b hb
      dsimp only [c]
      have hnot : ¬ (0 ≤ a.2) := by linarith [hneg.2]
      rw [outwardY_neg_band hlo hb.le]; simp only [hnot, ↓reduceIte]
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (by linarith [hpos.1] : lo / 4 < a.2)] with b hb
      dsimp only [c]
      have hge : 0 ≤ a.2 := by linarith [hpos.1]
      rw [outwardY_pos_band hlo hb.le]; simp only [hge, ↓reduceIte]; ring_nf
  have hya : outwardY lo hi δ a.2 = (1 + δ) * a.2 + c := by
    rcases ha with hneg | hpos
    · rw [outwardY_neg_band hlo (by linarith [hneg.2])]; dsimp only [c]
      have hnot : ¬ (0 ≤ a.2) := by linarith [hneg.2]
      simp only [hnot, ↓reduceIte]
    · rw [outwardY_pos_band hlo (by linarith [hpos.1])]; dsimp only [c]
      have hge : 0 ≤ a.2 := by linarith [hpos.1]
      simp only [hge, ↓reduceIte]; ring
  have hmper_cd : ContDiff ℝ (i + j : ℕ) (mollPer P ε hP) := (mollPer_smooth hP hε0 hεP).of_le (by simp)
  have hm1_cd : ContDiff ℝ (i + j : ℕ) (moll1D ε) := moll1D_smooth.of_le (by simp)
  have hlhs : dxyAux i j (fun b => mollPer P ε hP (b.1 - p.1) * moll1D ε (outwardY lo hi δ b.2 - p.2)) a =
      (iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
        ((1 + δ) ^ j * iteratedDeriv j (moll1D ε) (outwardY lo hi δ a.2 - p.2)) := by
    dsimp only [dxyAux]
    rw [(hout_ev.iteratedFDeriv ℝ (i + j)).self_of_nhds]
    have hfn_eq : (fun b : ℝ × ℝ => mollPer P ε hP (b.1 - p.1) * moll1D ε ((1 + δ) * b.2 + c - p.2)) =
        fun b : ℝ × ℝ => mollPer P ε hP (1 * b.1 + (-p.1)) * moll1D ε ((1 + δ) * b.2 + (c - p.2)) := by
      ext b; congr 1 <;> congr 1 <;> ring
    rw [hfn_eq]
    have hu : ContDiff ℝ (i + j : ℕ) (fun x => mollPer P ε hP (1 * x + (-p.1))) :=
      hmper_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hv : ContDiff ℝ (i + j : ℕ) (fun y => moll1D ε ((1 + δ) * y + (c - p.2))) :=
      hm1_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    change dxyAux i j (fun b : ℝ × ℝ => mollPer P ε hP (1 * b.1 + (-p.1)) *
      moll1D ε ((1 + δ) * b.2 + (c - p.2))) a = _
    rw [dxyAux_mul_sep hu hv a,
      iteratedDeriv_comp_affine_c (hmper_cd.of_le (by exact_mod_cast Nat.le_add_right i j)) 1 (-p.1) a.1,
      iteratedDeriv_comp_affine_c (hm1_cd.of_le (by exact_mod_cast Nat.le_add_left j i)) (1 + δ) (c - p.2) a.2,
      one_pow, one_mul, one_mul, ← sub_eq_add_neg,
      show (1 + δ) * a.2 + (c - p.2) = outwardY lo hi δ a.2 - p.2 by linarith [hya]]
  have hrhs : dxyAux i j (fun p' => mollPer P ε hP (a.1 - p'.1) * moll1D ε (outwardY lo hi δ a.2 - p'.2)) p =
      ((-1 : ℝ) ^ i * iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
        ((-1 : ℝ) ^ j * iteratedDeriv j (moll1D ε) (outwardY lo hi δ a.2 - p.2)) := by
    have hψ_eq : (fun p' : ℝ × ℝ => mollPer P ε hP (a.1 - p'.1) * moll1D ε (outwardY lo hi δ a.2 - p'.2)) =
        fun p' : ℝ × ℝ =>
          mollPer P ε hP ((-1) * p'.1 + a.1) * moll1D ε ((-1) * p'.2 + outwardY lo hi δ a.2) := by
      ext p'; congr 1 <;> congr 1 <;> ring
    rw [hψ_eq]
    have hu : ContDiff ℝ (i + j : ℕ) (fun x => mollPer P ε hP ((-1) * x + a.1)) :=
      hmper_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hv : ContDiff ℝ (i + j : ℕ) (fun y => moll1D ε ((-1) * y + outwardY lo hi δ a.2)) :=
      hm1_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    rw [dxyAux_mul_sep hu hv p,
      iteratedDeriv_comp_affine_c (hmper_cd.of_le (by exact_mod_cast Nat.le_add_right i j)) (-1) a.1 p.1,
      iteratedDeriv_comp_affine_c (hm1_cd.of_le (by exact_mod_cast Nat.le_add_left j i)) (-1) (outwardY lo hi δ a.2) p.2]
    congr 1 <;> congr 1 <;> congr 1 <;> ring
  have hsq1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsq2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hlhs, hrhs, pow_add]
  calc iteratedDeriv i (mollPer P ε hP) (a.1 - p.1) *
          ((1 + δ) ^ j * iteratedDeriv j (moll1D ε) (outwardY lo hi δ a.2 - p.2))
      = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
          (iteratedDeriv i (mollPer P ε hP) (a.1 - p.1) *
            ((1 + δ) ^ j * iteratedDeriv j (moll1D ε) (outwardY lo hi δ a.2 - p.2))) := by
        rw [hsq1, hsq2, one_mul, one_mul]
    _ = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j * (1 + δ) ^ j *
          (((-1 : ℝ) ^ i * iteratedDeriv i (mollPer P ε hP) (a.1 - p.1)) *
            ((-1 : ℝ) ^ j * iteratedDeriv j (moll1D ε) (outwardY lo hi δ a.2 - p.2))) := by ring

lemma outwardMoll_dxyAux {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hε0 : 0 < ε) (hεP : ε < P / 4)
    {m i j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m)
    {q g : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi))
    (hq_per : ∀ a : ℝ × ℝ, q (a.1 + P, a.2) = q a)
    (hq_ze : ZeroExtCyl lo hi m q)
    (hg : Integrable g (cylμ P lo hi))
    (hweak : ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ p, g p * ψ p ∂(cylμ P lo hi))
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    dxyAux i j (outwardMoll P lo hi δ ε hP q) a =
      (1 + δ) ^ j * outwardMoll P lo hi δ ε hP g a := by
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun b p =>
    mollPer P ε hP (b.1 - p.1) * moll1D ε (outwardY lo hi δ b.2 - p.2)
  have hF_smooth : ContDiff ℝ ∞ (fun bp : (ℝ × ℝ) × (ℝ × ℝ) => F bp.1 bp.2) :=
    ((mollPer_smooth hP hε0 hεP).comp ((contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd))).mul
      (moll1D_smooth.comp ((outwardY_smooth.comp (contDiff_snd.comp contDiff_fst)).sub
        (contDiff_snd.comp contDiff_snd)))
  have hfn : outwardMoll P lo hi δ ε hP q = fun b => ∫ p, F b p * q p ∂(cylμ P lo hi) := rfl
  rw [hfn, dxyAux_integral_smooth_kernel hlo hlt hF_smooth hq i j a]
  let ψ : ℝ × ℝ → ℝ := fun p => F a p
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    ((mollPer_smooth hP hε0 hεP).comp (contDiff_const.sub contDiff_fst)).mul
      (moll1D_smooth.comp (contDiff_const.sub contDiff_snd))
  have hψ_per : ∀ x y : ℝ, ψ (x + P, y) = ψ (x, y) := fun x y => by
    dsimp only [ψ, F]
    have h1 : a.1 - (x + P) = (a.1 - x) - P := by ring
    have hper_sub : mollPer P ε hP (a.1 - x - P) = mollPer P ε hP (a.1 - x) := by
      have := (mollPer_periodic hP (ε := ε) (a.1 - x - P)).symm
      rwa [sub_add_cancel] at this
    rw [h1, hper_sub]
  have h1 : ∫ p, dxyAux i j (fun b => F b p) a * q p ∂(cylμ P lo hi) =
      (-1 : ℝ) ^ (i + j) * (1 + δ) ^ j * ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) := by
    rw [← integral_const_mul]
    congr 1; ext p; rw [outwardMoll_kernel_symm hP hlo hε0 hεP i j ha p]; ring
  rw [h1, weakDeriv_zeroExt_ibp hP hlo hlt hm hj hq hq_per hq_ze hg hweak hψ_cd hψ_per]
  have hsq : (-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcomm : ∫ p, g p * ψ p ∂(cylμ P lo hi) = outwardMoll P lo hi δ ε hP g a := by
    dsimp only [outwardMoll, ψ, F]; congr 1; ext p; ring
  rw [hcomm]
  calc (-1 : ℝ) ^ (i + j) * (1 + δ) ^ j * ((-1 : ℝ) ^ (i + j) * outwardMoll P lo hi δ ε hP g a)
      = ((-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j)) * ((1 + δ) ^ j * outwardMoll P lo hi δ ε hP g a) := by ring
    _ = (1 + δ) ^ j * outwardMoll P lo hi δ ε hP g a := by rw [hsq, one_mul]

lemma outwardMoll_kernel_integral_right_le {P lo hi δ ε : ℝ} (hP : 0 < P)
    (hε0 : 0 < ε) (hεP : ε < P / 4) (a : ℝ × ℝ) :
    ∫ p, mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2) ∂(cylμ P lo hi) ≤ 1 := by
  dsimp only [cylμ]
  rw [MeasureTheory.integral_prod_mul (f := fun x' => mollPer P ε hP (a.1 - x'))
    (g := fun y' => moll1D ε (outwardY lo hi δ a.2 - y')),
    mollPer_integral hP hε0 hεP a.1, one_mul]
  calc ∫ y' in cylE lo hi, moll1D ε (outwardY lo hi δ a.2 - y')
      ≤ ∫ y' : ℝ, moll1D ε (outwardY lo hi δ a.2 - y') :=
        setIntegral_le_integral ((moll1D_integrable hε0).comp_sub_left _)
          (Eventually.of_forall fun _ => moll1D_nonneg hε0 _)
    _ = 1 := by rw [integral_sub_left_eq_self (moll1D ε) volume (outwardY lo hi δ a.2), moll1D_integral hε0]

lemma outwardMoll_kernel_integral_left_le {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεP : ε < P / 4) (p : ℝ × ℝ) :
    ∫ a, mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2) ∂(cylμ P lo hi) ≤ 2 := by
  dsimp only [cylμ]
  rw [MeasureTheory.integral_prod_mul (f := fun x => mollPer P ε hP (x - p.1))
    (g := fun y => moll1D ε (outwardY lo hi δ y - p.2)),
    mollPer_integral_left hP hε0 hεP p.1, one_mul]
  have hdisj : Disjoint (Icc (-hi) (-lo)) (Icc lo hi) :=
    Set.disjoint_left.2 fun y h1 h2 => by linarith [h1.2, h2.1]
  have hcont : Continuous (fun y => moll1D ε (outwardY lo hi δ y - p.2)) :=
    moll1D_smooth.continuous.comp (outwardY_smooth.continuous.sub continuous_const)
  have hband_le : ∀ (s : Set ℝ) (c : ℝ), MeasurableSet s →
      (∀ y ∈ s, outwardY lo hi δ y = (1 + δ) * y + c) →
      ∫ y in s, moll1D ε (outwardY lo hi δ y - p.2) ≤ (1 + δ)⁻¹ := by
    intro s c hs haff
    have hint_lin : Integrable (fun y : ℝ => moll1D ε ((1 + δ) * y + (c - p.2))) volume :=
      ((moll1D_integrable hε0).comp_add_right (c - p.2)).comp_mul_left' (by linarith : (1 + δ) ≠ 0)
    have hval_lin : ∫ y : ℝ, moll1D ε ((1 + δ) * y + (c - p.2)) = (1 + δ)⁻¹ := by
      have h1 := Measure.integral_comp_mul_left (fun u => moll1D ε (u + (c - p.2))) (1 + δ)
      rw [h1, integral_add_right_eq_self (moll1D ε) (c - p.2), moll1D_integral hε0,
        abs_of_pos (inv_pos.2 (by linarith : 0 < 1 + δ)), smul_eq_mul, mul_one]
    calc ∫ y in s, moll1D ε (outwardY lo hi δ y - p.2)
        = ∫ y in s, moll1D ε ((1 + δ) * y + (c - p.2)) :=
          setIntegral_congr_fun hs fun y hy => by rw [haff y hy]; ring_nf
      _ ≤ ∫ y : ℝ, moll1D ε ((1 + δ) * y + (c - p.2)) :=
          setIntegral_le_integral hint_lin (Eventually.of_forall fun y => moll1D_nonneg hε0 _)
      _ = (1 + δ)⁻¹ := hval_lin
  dsimp only [cylE]
  rw [setIntegral_union hdisj measurableSet_Icc hcont.integrableOn_Icc hcont.integrableOn_Icc]
  have h1 := hband_le (Icc (-hi) (-lo)) (δ * ((lo + hi) / 2)) measurableSet_Icc (fun y hy =>
    outwardY_neg_band hlo (by linarith [hy.2]))
  have h2 := hband_le (Icc lo hi) (-(δ * ((lo + hi) / 2))) measurableSet_Icc (fun y hy => by
    rw [outwardY_pos_band hlo (by linarith [hy.1])]; ring)
  have hinv1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith

lemma outwardMoll_L2_le {P lo hi δ ε : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεP : ε < P / 4)
    {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (cylμ P lo hi)) :
    ∫ a, outwardMoll P lo hi δ ε hP h a ^ 2 ∂(cylμ P lo hi) ≤
      2 * ∫ a, h a ^ 2 ∂(cylμ P lo hi) := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hh_int : Integrable h μ := hh.integrable one_le_two
  have hh_sq : Integrable (fun p => h p ^ 2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  let K : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a p =>
    mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2)
  have hK_nn : ∀ a p, 0 ≤ K a p := fun a p => mul_nonneg (mollPer_nonneg hP hε0 _) (moll1D_nonneg hε0 _)
  have hK_cont : Continuous (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2) :=
    ((mollPer_smooth hP hε0 hεP).continuous.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).mul
      (moll1D_smooth.continuous.comp ((outwardY_smooth.continuous.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_snd.comp continuous_snd)))
  let Box : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Icc 0 P ×ˢ Icc (-hi) hi) ×ˢ (Icc 0 P ×ˢ Icc (-hi) hi)
  obtain ⟨MK, hMK⟩ := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s := Box) hK_cont.continuousOn
  have hK_le : ∀ a ∈ Ioc 0 P ×ˢ cylE lo hi, ∀ p ∈ Ioc 0 P ×ˢ cylE lo hi, K a p ≤ max MK 0 := by
    intro a ha p hp
    have hab : (a, p) ∈ Box := by
      refine ⟨⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩, ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩⟩
      · rcases ha.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      · rcases hp.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    have := hMK (a, p) hab
    rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn a p)] at this
    exact this.trans (le_max_left _ _)
  have hae_cyl : ∀ᵐ a ∂μ, a ∈ Ioc 0 P ×ˢ cylE lo hi := by
    dsimp only [μ]; rw [cylμ_eq_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
  -- Pointwise Cauchy–Schwarz: `(∫ K h)² ≤ (∫ K)(∫ K h²) ≤ ∫ K h²`
  have hpt : ∀ a ∈ Ioc 0 P ×ˢ cylE lo hi,
      outwardMoll P lo hi δ ε hP h a ^ 2 ≤ ∫ p, K a p * h p ^ 2 ∂μ := by
    intro a ha
    have hK_int_a : Integrable (fun p => K a p) μ := by
      refine (integrable_const (max MK 0)).mono'
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      filter_upwards [hae_cyl] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn a p)]; exact hK_le a ha p hp
    have hKh_int_a : Integrable (fun p => K a p * h p) μ := by
      refine (hh_int.abs.const_mul (max MK 0)).mono'
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn a p)]
      exact mul_le_mul_of_nonneg_right (hK_le a ha p hp) (abs_nonneg _)
    have hKh2_int_a : Integrable (fun p => K a p * h p ^ 2) μ := by
      refine (hh_sq.const_mul (max MK 0)).mono'
        ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hh_sq.aestronglyMeasurable) ?_
      filter_upwards [hae_cyl] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn a p), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hK_le a ha p hp) (sq_nonneg _)
    set M := ∫ p, K a p ∂μ
    have hM_nn : 0 ≤ M := integral_nonneg fun p => hK_nn a p
    have hM_le1 : M ≤ 1 := outwardMoll_kernel_integral_right_le hP hε0 hεP a
    set c := outwardMoll P lo hi δ ε hP h a
    have hnn : 0 ≤ ∫ p, K a p * (h p - c) ^ 2 ∂μ :=
      integral_nonneg fun p => mul_nonneg (hK_nn a p) (sq_nonneg _)
    have hexp : (fun p => K a p * (h p - c) ^ 2) =
        fun p => (K a p * h p ^ 2 - 2 * c * (K a p * h p)) + c ^ 2 * K a p := by ext p; ring
    have hsub_int : Integrable (fun p => K a p * h p ^ 2 - 2 * c * (K a p * h p)) μ :=
      hKh2_int_a.sub (hKh_int_a.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (hK_int_a.const_mul (c ^ 2)),
      integral_sub hKh2_int_a (hKh_int_a.const_mul (2 * c)),
      integral_const_mul, integral_const_mul] at hnn
    have hc_eq : ∫ p, K a p * h p ∂μ = c := rfl
    rw [hc_eq] at hnn
    -- `0 ≤ ∫ K h² - 2c² + c² M = ∫ K h² - c² (2 - M) ≤ ∫ K h² - c²` since `M ≤ 1`!
    have : c ^ 2 * (1 - M) ≥ 0 := mul_nonneg (sq_nonneg c) (by linarith)
    nlinarith
  have hprod_int : Integrable (fun ap : (ℝ × ℝ) × (ℝ × ℝ) => K ap.1 ap.2 * h ap.2 ^ 2) (μ.prod μ) := by
    refine ((integrable_const (max MK 0)).mul_prod hh_sq).mono'
      (hK_cont.aestronglyMeasurable.mul hh_sq.aestronglyMeasurable.comp_snd) ?_
    have hms : MeasurableSet {ap : (ℝ × ℝ) × (ℝ × ℝ) | ap.1 ∈ Ioc 0 P ×ˢ cylE lo hi ∧ ap.2 ∈ Ioc 0 P ×ˢ cylE lo hi} :=
      (measurableSet_Ioc.prod (cylE_measurableSet lo hi)).prod (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
    have hmem := (Measure.ae_prod_iff_ae_ae hms).2 (by
      filter_upwards [hae_cyl] with a ha; filter_upwards [hae_cyl] with p hp; exact ⟨ha, hp⟩)
    filter_upwards [hmem] with ap ⟨ha, hp⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn ap.1 ap.2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hK_le ap.1 ha ap.2 hp) (sq_nonneg _)
  have hin_sq_int : Integrable (fun a => outwardMoll P lo hi δ ε hP h a ^ 2) μ := by
    have hcd := outwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hh_int
    refine hprod_int.integral_prod_left.mono' (hcd.continuous.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hae_cyl] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt a ha
  calc ∫ a, outwardMoll P lo hi δ ε hP h a ^ 2 ∂μ
      ≤ ∫ a, (∫ p, K a p * h p ^ 2 ∂μ) ∂μ :=
        integral_mono_ae hin_sq_int hprod_int.integral_prod_left (by filter_upwards [hae_cyl] with a ha; exact hpt a ha)
    _ = ∫ p, (∫ a, K a p * h p ^ 2 ∂μ) ∂μ := MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ p, (∫ a, K a p ∂μ) * h p ^ 2 ∂μ := by congr 1; ext p; exact integral_mul_const _ _
    _ ≤ ∫ p, (2 : ℝ) * h p ^ 2 ∂μ := by
        refine integral_mono (by simpa only [integral_mul_const] using hprod_int.integral_prod_right)
          (hh_sq.const_mul 2) fun p =>
            mul_le_mul_of_nonneg_right (outwardMoll_kernel_integral_left_le hP hlo hδ0 hε0 hεP p) (sq_nonneg _)
    _ = 2 * ∫ p, h p ^ 2 ∂μ := integral_const_mul _ _

private lemma isTestCyl_lipschitz {P lo hi : ℝ} (hP : 0 < P)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTestCyl P lo hi ψ) :
    ∃ Lψ : ℝ, 0 ≤ Lψ ∧ ∀ a b : ℝ × ℝ, |ψ a - ψ b| ≤ Lψ * max |a.1 - b.1| |a.2 - b.2| := by
  obtain ⟨hs, hp, δψ, _, hz⟩ := hψ
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc 0 P ×ˢ Icc (-hi) hi) (hs.continuous_fderiv (by simp)).continuousOn
  refine ⟨max L₀ 0, le_max_right _ _, fun a b => ?_⟩
  have hfd_bd : ∀ q : ℝ × ℝ, ‖fderiv ℝ ψ q‖ ≤ max L₀ 0 := by
    intro q
    by_cases hy : |q.2| ≤ hi
    · let x₀ : ℝ := toIocMod hP 0 q.1
      let m : ℤ := toIocDiv hP 0 q.1
      have hx₀ : x₀ ∈ Icc 0 P := by
        have h1 := toIocMod_mem_Ioc hP 0 q.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
      have hmod := toIocMod_add_toIocDiv_zsmul hP 0 q.1; simp only [zsmul_eq_mul] at hmod
      have hshift : (fun w : ℝ × ℝ => ψ (w + ((m : ℝ) * P, 0))) = ψ := by
        ext w
        have hper : Function.Periodic (fun x => ψ (x, w.2)) P := fun x => hp x w.2
        change ψ (w.1 + (m : ℝ) * P, w.2 + 0) = ψ w; rw [add_zero]; exact hper.int_mul m w.1
      have hfd_eq : fderiv ℝ ψ q = fderiv ℝ ψ (x₀, q.2) := by
        have hpt : (x₀, q.2) + ((m : ℝ) * P, (0 : ℝ)) = q := by ext <;> simp [x₀, m, hmod]
        have hadd : HasFDerivAt (fun w : ℝ × ℝ => w + ((m : ℝ) * P, (0 : ℝ)))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x₀, q.2) :=
          (hasFDerivAt_id (x₀, q.2)).add_const ((m : ℝ) * P, (0 : ℝ))
        have h1 := (hs.differentiable (by simp) _).hasFDerivAt.comp (x₀, q.2) hadd
        rw [ContinuousLinearMap.comp_id, hpt] at h1
        have h1' : HasFDerivAt ψ (fderiv ℝ ψ q) (x₀, q.2) := by
          rwa [show (ψ ∘ fun w : ℝ × ℝ => w + ((m : ℝ) * P, (0 : ℝ))) = ψ from hshift] at h1
        exact h1'.fderiv.symm
      rw [hfd_eq]
      exact (hL₀ (x₀, q.2) ⟨hx₀, abs_le.1 hy⟩).trans (le_max_left _ _)
    · push Not at hy
      have hev : ψ =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds (by linarith : hi - δψ < |q.2|)] with w hw
        exact hz w (Or.inr hw.le)
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := univ)
    (fun x _ => hs.differentiable (by simp) x) (fun x _ => hfd_bd x) convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] using hmv

private lemma outwardMoll_test_unif {P lo hi δ ε η Mψ Lψ δψ : ℝ} (hP : 0 < P) (hlo : 0 < lo)
    (hlt : lo < hi) (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεP : ε < P / 4) (hεy : ε < δ * (hi - lo) / 4)
    (hη_pos : 0 < η) (_hMψ_nn : 0 ≤ Mψ) (hLψ_nn : 0 ≤ Lψ) (_hδψ : 0 < δψ)
    (hδL : δ ≤ η / (4 * (Lψ + 1) * (hi + 1))) (hδψ_le : δ ≤ δψ / (4 * (hi - lo)))
    (j : ℕ) (h1pδ_ge1 : 1 ≤ (1 + δ) ^ j) (h1pδ_le2 : (1 + δ) ^ j ≤ 2)
    (hpow_mψ : ((1 + δ) ^ j - 1) * Mψ ≤ η / 2)
    {ψ : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) (hp : ∀ x y : ℝ, ψ (x + P, y) = ψ (x, y))
    (hz : ∀ a : ℝ × ℝ, (|a.2| ≤ lo + δψ ∨ hi - δψ ≤ |a.2|) → ψ a = 0)
    (hMψ : ∀ a : ℝ × ℝ, |ψ a| ≤ Mψ)
    (hψ_L : ∀ a b : ℝ × ℝ, |ψ a - ψ b| ≤ Lψ * max |a.1 - b.1| |a.2 - b.2|)
    {a : ℝ × ℝ} (ha : a.2 ∈ cylE lo hi) :
    |(1 + δ) ^ j * outwardMoll P lo hi δ ε hP ψ a - ψ a| ≤ η := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hout_diff : |outwardY lo hi δ a.2 - a.2| ≤ δ * (hi - lo) / 2 := by
    rcases ha with hneg | hpos
    · rw [outwardY_neg_band hlo (by linarith [hneg.2])]
      have h1 : (1 + δ) * a.2 + δ * ((lo + hi) / 2) - a.2 = δ * (a.2 + (lo + hi) / 2) := by ring
      rw [h1, abs_mul, abs_of_pos hδ0]
      have h2 : |a.2 + (lo + hi) / 2| ≤ (hi - lo) / 2 := abs_le.2 ⟨by linarith [hneg.1], by linarith [hneg.2]⟩
      nlinarith
    · rw [outwardY_pos_band hlo (by linarith [hpos.1])]
      have h1 : (1 + δ) * a.2 - δ * ((lo + hi) / 2) - a.2 = δ * (a.2 - (lo + hi) / 2) := by ring
      rw [h1, abs_mul, abs_of_pos hδ0]
      have h2 : |a.2 - (lo + hi) / 2| ≤ (hi - lo) / 2 := abs_le.2 ⟨by linarith [hpos.1], by linarith [hpos.2]⟩
      nlinarith
  have hshift_small : δ * (hi - lo) / 2 + ε < δψ / 2 := by
    have h1 : δ * (hi - lo) ≤ δψ / 4 := by
      have := (le_div_iff₀ (show 0 < 4 * (hi - lo) by positivity)).1 hδψ_le
      linarith
    linarith
  have hmoll_ψ_err : |outwardMoll P lo hi δ ε hP ψ a - ψ a| ≤ η / 4 := by
    by_cases hbdry : |a.2| ≤ lo + δψ / 2 ∨ hi - δψ / 2 ≤ |a.2|
    · have hψa0 : ψ a = 0 := hz a (by rcases hbdry with h | h <;> [left; right] <;> linarith)
      have hmoll0 : outwardMoll P lo hi δ ε hP ψ a = 0 := by
        dsimp only [outwardMoll]
        suffices h0 : ∀ p, mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2) * ψ p = 0 by
          simp [h0]
        intro p
        by_cases hdist : ε ≤ |outwardY lo hi δ a.2 - p.2|
        · rw [moll1D_zero_of_le hε0 hdist, mul_zero, zero_mul]
        · push Not at hdist
          have hpa : |p.2 - a.2| < δψ / 2 := by
            calc |p.2 - a.2| = |(p.2 - outwardY lo hi δ a.2) + (outwardY lo hi δ a.2 - a.2)| := by ring_nf
              _ ≤ |p.2 - outwardY lo hi δ a.2| + |outwardY lo hi δ a.2 - a.2| := abs_add_le _ _
              _ = |outwardY lo hi δ a.2 - p.2| + |outwardY lo hi δ a.2 - a.2| := by rw [abs_sub_comm]
              _ < ε + δ * (hi - lo) / 2 := by linarith
              _ < δψ / 2 := by linarith
          have htri := abs_abs_sub_abs_le_abs_sub p.2 a.2
          have hψp0 : ψ p = 0 := hz p (by
            rcases hbdry with h | h
            · left; linarith [(abs_le.1 (htri.trans hpa.le)).2]
            · right; linarith [(abs_le.1 (htri.trans hpa.le)).1])
          rw [hψp0, mul_zero]
      rw [hmoll0, hψa0, sub_zero, abs_zero]; positivity
    · push Not at hbdry
      have hout_int : lo + ε < |outwardY lo hi δ a.2| ∧ |outwardY lo hi δ a.2| < hi - ε := by
        have htri := abs_abs_sub_abs_le_abs_sub (outwardY lo hi δ a.2) a.2
        have hab := abs_le.1 (htri.trans hout_diff)
        exact ⟨by linarith [hbdry.1, hab.1], by linarith [hbdry.2, hab.2]⟩
      let K : ℝ × ℝ → ℝ := fun p => mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2)
      have hK_nn : ∀ p, 0 ≤ K p := fun p => mul_nonneg (mollPer_nonneg hP hε0 _) (moll1D_nonneg hε0 _)
      have hK1 : ∫ p, K p ∂μ = 1 := by
        dsimp only [μ, cylμ, K]
        rw [MeasureTheory.integral_prod_mul (f := fun x' => mollPer P ε hP (a.1 - x'))
          (g := fun y' => moll1D ε (outwardY lo hi δ a.2 - y')),
          mollPer_integral hP hε0 hεP a.1, one_mul]
        have hsupp : ∀ y' : ℝ, y' ∉ cylE lo hi → moll1D ε (outwardY lo hi δ a.2 - y') = 0 := by
          intro y' hy'
          have hout : |y'| ≤ lo ∨ hi ≤ |y'| := by
            by_contra hnot; push Not at hnot; apply hy'
            rcases le_total 0 y' with h0 | h0
            · rw [abs_of_nonneg h0] at hnot; exact Or.inr ⟨hnot.1.le, hnot.2.le⟩
            · rw [abs_of_nonpos h0] at hnot; exact Or.inl ⟨by linarith [hnot.2], by linarith [hnot.1]⟩
          refine moll1D_zero_of_le hε0 ?_
          have htri := abs_abs_sub_abs_le_abs_sub (outwardY lo hi δ a.2) y'
          rcases hout with h | h
          · linarith [le_abs_self (|outwardY lo hi δ a.2| - |y'|), hout_int.1]
          · have h2 : |y'| - |outwardY lo hi δ a.2| ≤ |(|outwardY lo hi δ a.2| - |y'|)| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith [hout_int.2]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
          integral_sub_left_eq_self (moll1D ε) volume (outwardY lo hi δ a.2), moll1D_integral hε0]
      have hK_cont : Continuous K :=
        ((mollPer_smooth hP hε0 hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
          (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
      have hK_int : Integrable K μ := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hK_cont.continuousOn
        refine (integrable_const (max M 0)).mono' hK_cont.aestronglyMeasurable ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
        have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
          rcases hp.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
        exact (hM p hp').trans (le_max_left _ _)
      have hKψ_int : Integrable (fun p => K p * ψ p) μ := by
        refine (hK_int.mul_const Mψ).mono' (hK_cont.aestronglyMeasurable.mul hs.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p)]
        exact mul_le_mul_of_nonneg_left (hMψ p) (hK_nn p)
      have hdiff_eq : outwardMoll P lo hi δ ε hP ψ a - ψ a = ∫ p, K p * (ψ p - ψ a) ∂μ := by
        dsimp only [outwardMoll]
        have h1 : ψ a = ∫ p, K p * ψ a ∂μ := by rw [integral_mul_const, hK1, one_mul]
        conv_lhs => rw [h1]
        rw [← integral_sub hKψ_int (hK_int.mul_const (ψ a))]
        congr 1; ext p; dsimp only [K]; ring
      rw [hdiff_eq]
      have hpt_err : ∀ p : ℝ × ℝ, |K p * (ψ p - ψ a)| ≤ K p * (η / 4) := by
        intro p
        rw [abs_mul, abs_of_nonneg (hK_nn p)]
        by_cases hKp0 : K p = 0
        · rw [hKp0, zero_mul, zero_mul]
        · have hm1 : mollPer P ε hP (a.1 - p.1) ≠ 0 := fun h => hKp0 (by simp [K, h])
          have hm2 : moll1D ε (outwardY lo hi δ a.2 - p.2) ≠ 0 := fun h => hKp0 (by simp [K, h])
          have hu1 : |toIocMod hP (-P / 2) (a.1 - p.1)| < ε := by
            by_contra hge; push Not at hge; exact hm1 (moll1D_zero_of_le hε0 hge)
          have hu2 : |outwardY lo hi δ a.2 - p.2| < ε := by
            by_contra hge; push Not at hge; exact hm2 (moll1D_zero_of_le hε0 hge)
          let m : ℤ := toIocDiv hP (-P / 2) (a.1 - p.1)
          have hmod := toIocMod_add_toIocDiv_zsmul hP (-P / 2) (a.1 - p.1); simp only [zsmul_eq_mul] at hmod
          let p' : ℝ × ℝ := (p.1 + (m : ℝ) * P, p.2)
          have hper_ψ : Function.Periodic (fun x => ψ (x, p.2)) P := fun x => hp x p.2
          have hψp' : ψ p' = ψ p := hper_ψ.int_mul m p.1
          have hdx : |p'.1 - a.1| < ε := by
            rw [show p'.1 - a.1 = -toIocMod hP (-P / 2) (a.1 - p.1) by dsimp only [p']; linarith, abs_neg]; exact hu1
          have hdy : |p'.2 - a.2| ≤ δ * (hi - lo) / 2 + ε := by
            calc |p'.2 - a.2| = |(p.2 - outwardY lo hi δ a.2) + (outwardY lo hi δ a.2 - a.2)| := by dsimp only [p']; ring_nf
              _ ≤ |p.2 - outwardY lo hi δ a.2| + |outwardY lo hi δ a.2 - a.2| := abs_add_le _ _
              _ = |outwardY lo hi δ a.2 - p.2| + |outwardY lo hi δ a.2 - a.2| := by rw [abs_sub_comm]
              _ ≤ ε + δ * (hi - lo) / 2 := add_le_add hu2.le hout_diff
              _ = δ * (hi - lo) / 2 + ε := add_comm _ _
          have hmax_le : max |p'.1 - a.1| |p'.2 - a.2| ≤ δ * hi :=
            max_le (by nlinarith) (by nlinarith)
          have hψ_diff : |ψ p - ψ a| ≤ η / 4 := by
            rw [← hψp']
            calc |ψ p' - ψ a| ≤ Lψ * max |p'.1 - a.1| |p'.2 - a.2| := hψ_L p' a
              _ ≤ Lψ * (δ * hi) := mul_le_mul_of_nonneg_left hmax_le hLψ_nn
              _ ≤ (Lψ + 1) * (δ * (hi + 1)) := by nlinarith [show 0 ≤ δ * hi by positivity]
              _ = δ * ((Lψ + 1) * (hi + 1)) := by ring
              _ ≤ (η / (4 * (Lψ + 1) * (hi + 1))) * ((Lψ + 1) * (hi + 1)) :=
                  mul_le_mul_of_nonneg_right hδL (by positivity)
              _ = η / 4 := by
                  have h1 : Lψ + 1 ≠ 0 := by linarith
                  have h2 : hi + 1 ≠ 0 := by linarith
                  field_simp [h1, h2]
          exact mul_le_mul_of_nonneg_left hψ_diff (hK_nn p)
      have hsub_int : Integrable (fun p => K p * (ψ p - ψ a)) μ :=
        (hKψ_int.sub (hK_int.mul_const (ψ a))).congr (Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; ring)
      calc |∫ p, K p * (ψ p - ψ a) ∂μ|
          = ‖∫ p, K p * (ψ p - ψ a) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖K p * (ψ p - ψ a)‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ p, K p * (η / 4) ∂μ := integral_mono hsub_int.norm (hK_int.mul_const (η / 4)) fun p => by
            rw [Real.norm_eq_abs]; exact hpt_err p
        _ = η / 4 := by rw [integral_mul_const, hK1, one_mul]
  have hsplit : (1 + δ) ^ j * outwardMoll P lo hi δ ε hP ψ a - ψ a =
      (1 + δ) ^ j * (outwardMoll P lo hi δ ε hP ψ a - ψ a) + ((1 + δ) ^ j - 1) * ψ a := by ring
  rw [hsplit]
  calc |(1 + δ) ^ j * (outwardMoll P lo hi δ ε hP ψ a - ψ a) + ((1 + δ) ^ j - 1) * ψ a|
      ≤ |(1 + δ) ^ j * (outwardMoll P lo hi δ ε hP ψ a - ψ a)| + |((1 + δ) ^ j - 1) * ψ a| := abs_add_le _ _
    _ = (1 + δ) ^ j * |outwardMoll P lo hi δ ε hP ψ a - ψ a| + ((1 + δ) ^ j - 1) * |ψ a| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + δ) ^ j by positivity),
          abs_of_nonneg (show 0 ≤ (1 + δ) ^ j - 1 by linarith)]
    _ ≤ 2 * (η / 4) + ((1 + δ) ^ j - 1) * Mψ :=
        add_le_add (mul_le_mul h1pδ_le2 hmoll_ψ_err (abs_nonneg _) zero_le_two)
          (mul_le_mul_of_nonneg_left (hMψ a) (by linarith))
    _ ≤ η / 2 + η / 2 := by linarith
    _ = η := add_halves η

lemma outwardMoll_L2_approx {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    (j : ℕ) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (cylμ P lo hi)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ₀ > 0, ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → 0 < ε → ε < P / 4 → ε < δ * (hi - lo) / 4 →
      ∫ a, ((1 + δ) ^ j * outwardMoll P lo hi δ ε hP h a - h a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  have hμ_vol : μ univ = ENNReal.ofReal (P * (2 * (hi - lo))) := cylμ_univ hP hlo hlt
  set Vvol : ℝ := P * (2 * (hi - lo))
  have hVvol_pos : 0 < Vvol := by positivity
  obtain ⟨ψ, hψ, hψ_dist⟩ := dense_test_Lp hP hlo hlt (hh.toLp h) (show 0 < τ / 9 by positivity)
  have hψ_mem : MemLp ψ 2 μ := hψ.memLp_two hP hlo hlt
  have hdiff_sq : ∫ a, (h a - ψ a) ^ 2 ∂μ ≤ (τ / 9) ^ 2 := by
    have hnorm_sq : ‖hh.toLp h - hψ_mem.toLp ψ‖ ^ 2 = ∫ a, (h a - ψ a) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hh.toLp h) (hψ_mem.toLp ψ), hh.coeFn_toLp, hψ_mem.coeFn_toLp] with a h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hψ_dist 2
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hψ.bounded hP hlo hlt
  obtain ⟨Lψ, hLψ_nn, hψ_L⟩ := isTestCyl_lipschitz hP hψ
  obtain ⟨hs, hp, δψ, hδψ, hz⟩ := hψ
  have hhi_pos : 0 < hi := hlo.trans hlt
  let η : ℝ := τ / (3 * √Vvol)
  have hη_pos : 0 < η := by positivity
  have hpow_lim : ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ((1 + δ) ^ j - 1) * Mψ ≤ η / 2 ∧ ((1 + δ) ^ j) ^ 2 ≤ 2 := by
    have hcont1 : Continuous (fun δ : ℝ => ((1 + δ) ^ j - 1) * Mψ) := by fun_prop
    have hcont2 : Continuous (fun δ : ℝ => ((1 + δ) ^ j) ^ 2) := by fun_prop
    have ht1 : Tendsto (fun δ : ℝ => ((1 + δ) ^ j - 1) * Mψ) (𝓝 0) (𝓝 0) := by
      simpa using hcont1.tendsto 0
    have ht2 : Tendsto (fun δ : ℝ => ((1 + δ) ^ j) ^ 2) (𝓝 0) (𝓝 1) := by
      simpa using hcont2.tendsto 0
    obtain ⟨d1, hd1, hb1⟩ := Metric.tendsto_nhds_nhds.1 ht1 (η / 2) (half_pos hη_pos)
    obtain ⟨d2, hd2, hb2⟩ := Metric.tendsto_nhds_nhds.1 ht2 1 zero_lt_one
    refine ⟨min d1 d2 / 2, by positivity, fun δ hδ0 hδle => ?_⟩
    have hd1' : dist δ 0 < d1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [min_le_left d1 d2]
    have hd2' : dist δ 0 < d2 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [min_le_right d1 d2]
    have h1 := hb1 hd1'; rw [Real.dist_eq, sub_zero] at h1
    have h2 := hb2 hd2'; rw [Real.dist_eq] at h2
    exact ⟨(le_abs_self _).trans h1.le, by linarith [(abs_le.1 h2.le).2]⟩
  obtain ⟨δ₁, hδ₁, hpow_le⟩ := hpow_lim
  let δ₀ : ℝ := min (min (1 / 2) δ₁) (min (η / (4 * (Lψ + 1) * (hi + 1))) (δψ / (4 * (hi - lo))))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by norm_num) hδ₁) (lt_min (by positivity) (by positivity))
  refine ⟨δ₀, hδ₀_pos, fun δ ε hδ0 hδle hε0 hεP hεy => ?_⟩
  have hδ1 : δ ≤ δ₁ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδL : δ ≤ η / (4 * (Lψ + 1) * (hi + 1)) := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδψ_le : δ ≤ δψ / (4 * (hi - lo)) := (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpow_bd := hpow_le δ hδ0 hδ1
  have h1pδ_ge1 : 1 ≤ (1 + δ) ^ j := one_le_pow₀ (by linarith)
  have h1pδ_le2 : (1 + δ) ^ j ≤ 2 := by nlinarith [hpow_bd.2]
  have hψ_unif : ∀ a : ℝ × ℝ, a.2 ∈ cylE lo hi →
      |(1 + δ) ^ j * outwardMoll P lo hi δ ε hP ψ a - ψ a| ≤ η := fun a ha =>
    outwardMoll_test_unif hP hlo hlt hδ0 hε0 hεP hεy hη_pos hMψ_nn hLψ_nn hδψ hδL hδψ_le j
      h1pδ_ge1 h1pδ_le2 hpow_bd.1 hs hp hz hMψ hψ_L ha
  -- Combine `T1, T2, T3` in `L²(μ)`
  have hh_int : Integrable h μ := hh.integrable one_le_two
  have hψ_int : Integrable ψ μ := hψ_mem.integrable one_le_two
  have hmoll_lin : ∀ a, outwardMoll P lo hi δ ε hP h a - outwardMoll P lo hi δ ε hP ψ a =
      outwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a := by
    intro a
    dsimp only [outwardMoll]
    have hcont : Continuous (fun p : ℝ × ℝ => mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2)) :=
      ((mollPer_smooth hP hε0 hεP).continuous.comp (continuous_const.sub continuous_fst)).mul
        (moll1D_smooth.continuous.comp (continuous_const.sub continuous_snd))
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    have hint_f : ∀ f : ℝ × ℝ → ℝ, Integrable f μ →
        Integrable (fun p => (mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2)) * f p) μ := by
      intro f hf
      refine (hf.abs.const_mul (max M 0)).mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
      have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
        refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
        rcases hp.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
      have hM' : |mollPer P ε hP (a.1 - p.1) * moll1D ε (outwardY lo hi δ a.2 - p.2)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM p hp'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM'.trans (le_max_left _ _)) (abs_nonneg _)
    rw [← integral_sub (hint_f h hh_int) (hint_f ψ hψ_int)]
    congr 1; ext p; ring
  have h3sq : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  let T1 : ℝ × ℝ → ℝ := fun a => (1 + δ) ^ j * outwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a
  let T2 : ℝ × ℝ → ℝ := fun a => (1 + δ) ^ j * outwardMoll P lo hi δ ε hP ψ a - ψ a
  let T3 : ℝ × ℝ → ℝ := fun a => ψ a - h a
  have hT1_sq : Integrable (fun a => T1 a ^ 2) μ := by
    have hcont : Continuous (fun a => T1 a ^ 2) :=
      ((continuous_const.mul (outwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP (hh_int.sub hψ_int)).continuous).pow 2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩
      rcases ha.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM a ha').trans (le_max_left _ _)
  have hT2_sq : Integrable (fun a => T2 a ^ 2) μ := by
    have hcont : Continuous (fun a => T2 a ^ 2) :=
      (((continuous_const.mul (outwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hψ_int).continuous).sub hs.continuous).pow 2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
    refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
    dsimp only [μ]; rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    have ha' : a ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
      refine ⟨⟨ha.1.1.le, ha.1.2⟩, ?_⟩
      rcases ha.2 with h' | h' <;> exact ⟨by linarith [h'.1, hlo, hlt], by linarith [h'.2, hlo, hlt]⟩
    exact (hM a ha').trans (le_max_left _ _)
  have hT3_sq : Integrable (fun a => T3 a ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hψ_mem.sub hh).aestronglyMeasurable).1 (hψ_mem.sub hh)
  have hI1 : ∫ a, T1 a ^ 2 ∂μ ≤ 4 * (τ / 9) ^ 2 := by
    have heq : (fun a => T1 a ^ 2) = fun a => ((1 + δ) ^ j) ^ 2 * outwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 := by
      ext a; dsimp only [T1]; ring
    rw [heq, integral_const_mul]
    have hL2 := outwardMoll_L2_le hP hlo hlt hδ0 hε0 hεP (hh.sub hψ_mem)
    have hnn : 0 ≤ ∫ a, outwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    calc ((1 + δ) ^ j) ^ 2 * ∫ a, outwardMoll P lo hi δ ε hP (fun p => h p - ψ p) a ^ 2 ∂μ
        ≤ 2 * (2 * ∫ a, (h a - ψ a) ^ 2 ∂μ) := mul_le_mul hpow_bd.2 hL2 hnn zero_le_two
      _ ≤ 4 * (τ / 9) ^ 2 := by linarith [hdiff_sq]
  have hI2 : ∫ a, T2 a ^ 2 ∂μ ≤ τ ^ 2 / 9 := by
    have hpt2 : ∀ᵐ a ∂μ, T2 a ^ 2 ≤ η ^ 2 := by
      dsimp only [μ]; rw [cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_unif a ha.2) 2
    calc ∫ a, T2 a ^ 2 ∂μ ≤ ∫ _a, η ^ 2 ∂μ := integral_mono_ae hT2_sq (integrable_const _) hpt2
      _ = Vvol * η ^ 2 := by
          rw [integral_const, smul_eq_mul, Measure.real, hμ_vol, ENNReal.toReal_ofReal hVvol_pos.le]
      _ = τ ^ 2 / 9 := by
          dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt hVvol_pos.le]; field_simp [hVvol_pos.ne']; ring
  have hI3 : ∫ a, T3 a ^ 2 ∂μ ≤ (τ / 9) ^ 2 := by
    have heq : (fun a => T3 a ^ 2) = fun a => (h a - ψ a) ^ 2 := by ext a; dsimp only [T3]; ring
    rw [heq]; exact hdiff_sq
  have htot_eq : ∀ a, ((1 + δ) ^ j * outwardMoll P lo hi δ ε hP h a - h a) ^ 2 = (T1 a + T2 a + T3 a) ^ 2 := by
    intro a; dsimp only [T1, T2, T3]; rw [← hmoll_lin a]; ring
  simp_rw [htot_eq]
  have hT12_sq : Integrable (fun a => T1 a ^ 2 + T2 a ^ 2) μ := hT1_sq.add hT2_sq
  have hdom_int : Integrable (fun a => 3 * (T1 a ^ 2 + T2 a ^ 2 + T3 a ^ 2)) μ := (hT12_sq.add hT3_sq).const_mul 3
  have hlhs_int : Integrable (fun a => (T1 a + T2 a + T3 a) ^ 2) μ := by
    refine hdom_int.mono' (((((outwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP (hh_int.sub hψ_int)).continuous.aestronglyMeasurable.const_mul _).add
      (((outwardMoll_smooth (δ := δ) hP hlo hlt hε0 hεP hψ_int).continuous.aestronglyMeasurable.const_mul _).sub hs.continuous.aestronglyMeasurable)).add
      (hs.continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable)).pow 2) (Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h3sq _ _ _
  calc ∫ a, (T1 a + T2 a + T3 a) ^ 2 ∂μ
      ≤ ∫ a, 3 * (T1 a ^ 2 + T2 a ^ 2 + T3 a ^ 2) ∂μ := integral_mono hlhs_int hdom_int fun a => h3sq _ _ _
    _ = 3 * (∫ a, T1 a ^ 2 ∂μ + ∫ a, T2 a ^ 2 ∂μ + ∫ a, T3 a ^ 2 ∂μ) := by
        rw [integral_const_mul, integral_add hT12_sq hT3_sq, integral_add hT1_sq hT2_sq]
    _ ≤ 3 * (4 * (τ / 9) ^ 2 + τ ^ 2 / 9 + (τ / 9) ^ 2) := by linarith
    _ ≤ τ ^ 2 := by nlinarith

/-- **Test-function `H^m_J` density for `ZeroExtCyl` functions:** given `1 ≤ m`, `P`-periodic
`ZeroExtCyl lo hi m q` with `L²(cylμ)` weak derivatives `g i j` (`i ≤ m, j ≤ min J (m - i)`),
there exists a genuine test function `u` (`IsTestCyl P lo hi u`) approximating all `g i j`
simultaneously within `τ` in `L²(cylμ)`. -/
theorem exists_test_HmJ_approx_of_zeroExt {P lo hi : ℝ} (hP : 0 < P) (hlo : 0 < lo) (hlt : lo < hi)
    {m : ℕ} (hm : 1 ≤ m) (J : ℕ) {q : ℝ × ℝ → ℝ} (hq : Integrable q (cylμ P lo hi))
    (hq_per : ∀ a : ℝ × ℝ, q (a.1 + P, a.2) = q a)
    (hq_ze : ZeroExtCyl lo hi m q)
    {g : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hg_mem : ∀ i ≤ m, ∀ j ≤ min J (m - i), MemLp (g i j) 2 (cylμ P lo hi))
    (hg_weak : ∀ i ≤ m, ∀ j ≤ min J (m - i), ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
      ∫ p, q p * dxyAux i j ψ p ∂(cylμ P lo hi) =
        (-1 : ℝ) ^ (i + j) * ∫ p, g i j p * ψ p ∂(cylμ P lo hi))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ u : ℝ × ℝ → ℝ,
      IsTestCyl P lo hi u ∧
      ∀ i ≤ m, ∀ j ≤ min J (m - i),
        ∫ a, (dxyAux i j u a - g i j a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
  have : IsFiniteMeasure (cylμ P lo hi) := isFiniteMeasure_cylμ hP hlo hlt
  let idx : Finset (ℕ × ℕ) := (Finset.range (m + 1)).product (Finset.range (J + 1))
  have hδ_each : ∀ p : ℕ × ℕ, ∃ δ₀ > 0,
      p.1 ≤ m → p.2 ≤ min J (m - p.1) →
      ∀ δ ε : ℝ, 0 < δ → δ ≤ δ₀ → 0 < ε → ε < P / 4 → ε < δ * (hi - lo) / 4 →
        ∫ a, ((1 + δ) ^ p.2 * outwardMoll P lo hi δ ε hP (g p.1 p.2) a - g p.1 p.2 a) ^ 2 ∂(cylμ P lo hi) ≤ τ ^ 2 := by
    intro ⟨i, j⟩
    by_cases h : i ≤ m ∧ j ≤ min J (m - i)
    · obtain ⟨δ₀, hδ₀, hbd⟩ := outwardMoll_L2_approx hP hlo hlt j (hg_mem i h.1 j h.2) hτ
      exact ⟨δ₀, hδ₀, fun _ _ => hbd⟩
    · exact ⟨1, zero_lt_one, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose δf hδf_pos hδf_bd using hδ_each
  have hidx_ne : idx.Nonempty := ⟨(0, 0), by simp [idx]⟩
  let δ : ℝ := min (min (1 / 2) (lo / (4 * (lo + hi)))) (idx.inf' hidx_ne δf)
  have hhi_pos : 0 < hi := hlo.trans hlt
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (by norm_num) (by positivity)) ?_
    rw [Finset.lt_inf'_iff]; intro p _; exact hδf_pos p
  have hδhalf : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδlo : δ * (lo + hi) / 2 < lo / 4 := by
    have h1 : δ ≤ lo / (4 * (lo + hi)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : δ * (4 * (lo + hi)) ≤ lo := (le_div_iff₀ (show 0 < 4 * (lo + hi) by positivity)).1 h1
    linarith
  let ε : ℝ := min (P / 8) (min (lo / 8) (δ * (hi - lo) / 8))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by nlinarith))
  have hεP : ε < P / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεlo : ε < lo / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hεy : ε < δ * (hi - lo) / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by nlinarith)
  refine ⟨outwardMoll P lo hi δ ε hP q,
    outwardMoll_isTestCyl hP hlo hlt hδ_pos hδhalf hδlo hε_pos hεP hεlo hεy hq,
    fun i hi_le j hj_le => ?_⟩
  have hij_mem : (i, j) ∈ idx :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi_le),
      Finset.mem_range.2 (Nat.lt_succ_of_le (hj_le.trans (min_le_left _ _)))⟩
  have hδ_le_ij : δ ≤ δf (i, j) := (min_le_right _ _).trans (Finset.inf'_le δf hij_mem)
  have hj_le_m : j ≤ m := (hj_le.trans (min_le_right _ _)).trans (Nat.sub_le m i)
  have hcongr : (fun a => (dxyAux i j (outwardMoll P lo hi δ ε hP q) a - g i j a) ^ 2) =ᵐ[cylμ P lo hi]
      fun a => ((1 + δ) ^ j * outwardMoll P lo hi δ ε hP (g i j) a - g i j a) ^ 2 := by
    rw [cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with a ha
    rw [outwardMoll_dxyAux hP hlo hlt hε_pos hεP hm hj_le_m hq hq_per hq_ze
      ((hg_mem i hi_le j hj_le).integrable one_le_two) (hg_weak i hi_le j hj_le) ha.2]
  rw [integral_congr_ae hcongr]
  exact hδf_bd (i, j) hi_le hj_le δ ε hδ_pos hδ_le_ij hε_pos hεP hεy

/-! ### Section 2: 2D Rectangle `H² ↪ L^∞` and Period-Uniform `H^m ↪ C^{m-2}` Embedding -/

/-- Explicit 2D `H² ↪ L^∞` inequality on a rectangle `[a, b] × [c, d]` via 4-term 2D FTC +
averaging + Cauchy–Schwarz. -/
lemma abs_le_H2_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (2 : ℕ) u) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    let W := b - a
    let H := d - c
    let R := Icc a b ×ˢ Icc c d
    |u (x, y)| ≤
      (√(W * H))⁻¹ * √(∫ p in R, u p ^ 2) +
      √(H / W) * √(∫ p in R, dxyAux 0 1 u p ^ 2) +
      √(W / H) * √(∫ p in R, dxyAux 1 0 u p ^ 2) +
      √(W * H) * √(∫ p in R, dxyAux 1 1 u p ^ 2) := by
  intro W H R
  have hW : 0 < W := sub_pos.2 hab
  have hH : 0 < H := sub_pos.2 hcd
  have hWH : 0 < W * H := mul_pos hW hH
  -- Continuity of `u, ∂_x u, ∂_y u, ∂_x ∂_y u`
  have hc00 : Continuous u := hu.continuous
  have hc10 : Continuous (dxyAux 1 0 u) := by
    let e : Fin (1 + 0) → ℝ × ℝ := fun l => if (l : ℕ) < 1 then (1, 0) else (0, 1)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) => ℝ × ℝ) ℝ e).continuous.comp
      ((hu.of_le (Nat.cast_le.2 (by omega : 1 ≤ 2))).continuous_iteratedFDeriv le_rfl)
  have hc01 : Continuous (dxyAux 0 1 u) := by
    let e : Fin (0 + 1) → ℝ × ℝ := fun l => if (l : ℕ) < 0 then (1, 0) else (0, 1)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (0 + 1) => ℝ × ℝ) ℝ e).continuous.comp
      ((hu.of_le (Nat.cast_le.2 (by omega : 1 ≤ 2))).continuous_iteratedFDeriv le_rfl)
  have hc11 : Continuous (dxyAux 1 1 u) := by
    let e : Fin 2 → ℝ × ℝ := fun l => if (l : ℕ) < 1 then (1, 0) else (0, 1)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ e).continuous.comp
      (hu.continuous_iteratedFDeriv le_rfl)
  -- Derivative identifications for FTC
  have hdx : ∀ p : ℝ × ℝ, HasDerivAt (fun ξ => u (ξ, p.2)) (dxyAux 1 0 u p) p.1 := by
    intro p
    have h1 : HasDerivAt (fun ξ => u (ξ, p.2)) (fderiv ℝ u p (1, 0)) p.1 :=
      (hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h2 : deriv (fun ξ => u (ξ, p.2)) p.1 = dxyAux 1 0 u p := by
      rw [dxyAux_succ_left (i := 0) (j := 0) (hu.of_le (Nat.cast_le.2 (by omega : 0 + 0 + 1 ≤ 2))) p]
      simp [dxyAux_zero_zero]
    rw [← h2, h1.deriv]; exact h1
  have hdy : ∀ p : ℝ × ℝ, HasDerivAt (fun η => u (p.1, η)) (dxyAux 0 1 u p) p.2 := by
    intro p
    have h1 : HasDerivAt (fun η => u (p.1, η)) (fderiv ℝ u p (0, 1)) p.2 :=
      (hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have h2 : deriv (fun η => u (p.1, η)) p.2 = dxyAux 0 1 u p := by
      rw [dxyAux_succ_y (i := 0) (j := 0) (hu.of_le (Nat.cast_le.2 (by omega : 0 + 0 + 1 ≤ 2))) p]
      simp [dxyAux_zero_zero]
    rw [← h2, h1.deriv]; exact h1
  have hdy_dx : ∀ p : ℝ × ℝ, HasDerivAt (fun η => dxyAux 1 0 u (p.1, η)) (dxyAux 1 1 u p) p.2 := by
    intro p
    have hd10_cd : ContDiff ℝ (1 : ℕ) (dxyAux 1 0 u) := by
      let e : Fin (1 + 0) → ℝ × ℝ := fun l => if (l : ℕ) < 1 then (1, 0) else (0, 1)
      have hfd1 : ContDiff ℝ (1 : ℕ) (iteratedFDeriv ℝ 1 u) :=
        contDiff_iff_contDiffAt.2 fun q =>
          (contDiff_iff_contDiffAt.1 hu q).iteratedFDeriv_right (m := (1 : ℕ)) (i := 1) (by norm_cast)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) => ℝ × ℝ) ℝ e).contDiff.comp hfd1
    have h1 : HasDerivAt (fun η => dxyAux 1 0 u (p.1, η)) (fderiv ℝ (dxyAux 1 0 u) p (0, 1)) p.2 := by
      exact (hd10_cd.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
    have h2 : deriv (fun η => dxyAux 1 0 u (p.1, η)) p.2 = dxyAux 1 1 u p :=
      (dxyAux_succ_y (i := 1) (j := 0) (by simpa using hu) p).symm
    rw [← h2, h1.deriv]; exact h1
  -- Pointwise 4-term FTC bound for every `(s, t) ∈ R`
  have hpt_ftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      |u (x, y)| ≤ |u (s, t)| + (∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) +
        (∫ ξ in Icc a b, |dxyAux 1 0 u (ξ, t)|) +
        (∫ ξ in Icc a b, ∫ η in Icc c d, |dxyAux 1 1 u (ξ, η)|) := by
    intro s hs t ht
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ => u (ξ, y))
      (f' := fun ξ => dxyAux 1 0 u (ξ, y))
      (fun ξ _ => hdx (ξ, y)) ((hc10.comp (continuous_id.prodMk continuous_const)).intervalIntegrable s x)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η => u (s, η))
      (f' := fun η => dxyAux 0 1 u (s, η))
      (fun η _ => hdy (s, η)) ((hc01.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t y)
    have h3 : ∀ ξ : ℝ, dxyAux 1 0 u (ξ, y) - dxyAux 1 0 u (ξ, t) = ∫ η in t..y, dxyAux 1 1 u (ξ, η) := fun ξ =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η => dxyAux 1 0 u (ξ, η))
        (f' := fun η => dxyAux 1 1 u (ξ, η)) (fun η _ => hdy_dx (ξ, η))
        ((hc11.comp (continuous_const.prodMk continuous_id)).intervalIntegrable t y)).symm
    have h1' : ∫ ξ in s..x, dxyAux 1 0 u (ξ, y) =
        (∫ ξ in s..x, dxyAux 1 0 u (ξ, t)) + ∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η) := by
      have hi1 : IntervalIntegrable (fun ξ => dxyAux 1 0 u (ξ, t)) volume s x :=
        (hc10.comp (continuous_id.prodMk continuous_const)).intervalIntegrable s x
      have hi2 : IntervalIntegrable (fun ξ => ∫ η in t..y, dxyAux 1 1 u (ξ, η)) volume s x := by
        have heq : (fun ξ => ∫ η in t..y, dxyAux 1 1 u (ξ, η)) =
            fun ξ => dxyAux 1 0 u (ξ, y) - dxyAux 1 0 u (ξ, t) := funext fun ξ => (h3 ξ).symm
        rw [heq]
        exact ((hc10.comp (continuous_id.prodMk continuous_const)).sub
          (hc10.comp (continuous_id.prodMk continuous_const))).intervalIntegrable s x
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun ξ _ => by linarith [h3 ξ]
    have hident : u (x, y) = u (s, t) + (∫ η in t..y, dxyAux 0 1 u (s, η)) +
        (∫ ξ in s..x, dxyAux 1 0 u (ξ, t)) + ∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η) := by
      linarith
    have hbd_1d : ∀ {p₁ p₂ α β : ℝ} {φ : ℝ → ℝ}, Continuous φ →
        p₁ ∈ Icc α β → p₂ ∈ Icc α β → |∫ r in p₁..p₂, φ r| ≤ ∫ r in Icc α β, |φ r| := by
      intro p₁ p₂ α β φ hφ hp₁ hp₂
      rcases le_total p₁ p₂ with hle | hle
      · rw [intervalIntegral.integral_of_le hle, ← Real.norm_eq_abs]
        have h1 : ‖∫ r in Ioc p₁ p₂, φ r‖ ≤ ∫ r in Ioc p₁ p₂, |φ r| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f := φ)
        exact h1.trans (setIntegral_mono_set hφ.abs.integrableOn_Icc (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun r hr => ⟨hp₁.1.trans hr.1.le, hr.2.trans hp₂.2⟩))
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle, ← Real.norm_eq_abs]
        have h1 : ‖∫ r in Ioc p₂ p₁, φ r‖ ≤ ∫ r in Ioc p₂ p₁, |φ r| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (f := φ)
        exact h1.trans (setIntegral_mono_set hφ.abs.integrableOn_Icc (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun r hr => ⟨hp₂.1.trans hr.1.le, hr.2.trans hp₁.2⟩))
    have hb2 := hbd_1d (φ := fun η => dxyAux 0 1 u (s, η))
      (hc01.comp (continuous_const.prodMk continuous_id)) ht hy
    have hb3 := hbd_1d (φ := fun ξ => dxyAux 1 0 u (ξ, t))
      (hc10.comp (continuous_id.prodMk continuous_const)) hs hx
    have hb4 : |∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η)| ≤
        ∫ ξ in Icc a b, ∫ η in Icc c d, |dxyAux 1 1 u (ξ, η)| := by
      have hcont_in : Continuous (fun ξ => ∫ η in t..y, dxyAux 1 1 u (ξ, η)) := by
        have heq : (fun ξ => ∫ η in t..y, dxyAux 1 1 u (ξ, η)) =
            fun ξ => dxyAux 1 0 u (ξ, y) - dxyAux 1 0 u (ξ, t) := funext fun ξ => (h3 ξ).symm
        rw [heq]
        exact (hc10.comp (continuous_id.prodMk continuous_const)).sub
          (hc10.comp (continuous_id.prodMk continuous_const))
      have h4a := hbd_1d hcont_in hs hx
      have h4b : ∫ ξ in Icc a b, |∫ η in t..y, dxyAux 1 1 u (ξ, η)| ≤
          ∫ ξ in Icc a b, ∫ η in Icc c d, |dxyAux 1 1 u (ξ, η)| := by
        have hint_rhs : IntegrableOn (fun ξ => ∫ η in Icc c d, |dxyAux 1 1 u (ξ, η)|) (Icc a b) volume := by
          have hp_int : IntegrableOn (fun p : ℝ × ℝ => |dxyAux 1 1 u p|) (Icc a b ×ˢ Icc c d) volume :=
            hc11.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp_int
          exact hp_int.integral_prod_left
        exact setIntegral_mono_on hcont_in.abs.integrableOn_Icc hint_rhs measurableSet_Icc
          fun ξ _ => hbd_1d (φ := fun η => dxyAux 1 1 u (ξ, η))
            (hc11.comp (continuous_const.prodMk continuous_id)) ht hy
      exact h4a.trans h4b
    rw [hident]
    calc |u (s, t) + (∫ η in t..y, dxyAux 0 1 u (s, η)) +
            (∫ ξ in s..x, dxyAux 1 0 u (ξ, t)) + ∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η)|
        ≤ |u (s, t) + (∫ η in t..y, dxyAux 0 1 u (s, η)) + (∫ ξ in s..x, dxyAux 1 0 u (ξ, t))| +
            |∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η)| := abs_add_le _ _
      _ ≤ |u (s, t) + (∫ η in t..y, dxyAux 0 1 u (s, η))| + |∫ ξ in s..x, dxyAux 1 0 u (ξ, t)| +
            |∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η)| := by linarith [abs_add_le (u (s, t) + ∫ η in t..y, dxyAux 0 1 u (s, η)) (∫ ξ in s..x, dxyAux 1 0 u (ξ, t))]
      _ ≤ |u (s, t)| + |∫ η in t..y, dxyAux 0 1 u (s, η)| + |∫ ξ in s..x, dxyAux 1 0 u (ξ, t)| +
            |∫ ξ in s..x, ∫ η in t..y, dxyAux 1 1 u (ξ, η)| := by linarith [abs_add_le (u (s, t)) (∫ η in t..y, dxyAux 0 1 u (s, η))]
      _ ≤ _ := by linarith
  -- Cauchy–Schwarz on `R`: `∫ p in R, |f p| ≤ √(W * H) * √(∫ p in R, f p ^ 2)`
  have hcs_R : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ∫ p in R, |f p| ≤ √(W * H) * √(∫ p in R, f p ^ 2) := by
    intro f hf
    let ν : Measure (ℝ × ℝ) := volume.restrict R
    have hν_vol : ν univ = ENNReal.ofReal (W * H) := by
      dsimp only [ν, R]
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_mul hW.le]
    have : IsFiniteMeasure ν := ⟨by rw [hν_vol]; exact ENNReal.ofReal_lt_top⟩
    have hf_sq : Integrable (fun p => f p ^ 2) ν :=
      (hf.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hf_abs : Integrable (fun p => |f p|) ν :=
      hf.abs.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    set I1 := ∫ p in R, |f p|
    set I2 := ∫ p in R, f p ^ 2
    have hI1_nn : 0 ≤ I1 := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun _ _ => abs_nonneg _
    let t : ℝ := I1 / (W * H)
    have hnn : 0 ≤ ∫ p, (|f p| - t) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun p => (|f p| - t) ^ 2) = fun p => (f p ^ 2 - 2 * t * |f p|) + t ^ 2 := by
      ext p; rw [sub_sq, sq_abs]; ring
    have hsub_int : Integrable (fun p => f p ^ 2 - 2 * t * |f p|) ν :=
      hf_sq.sub (hf_abs.const_mul (2 * t))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hf_sq (hf_abs.const_mul (2 * t)), integral_const_mul, integral_const,
      smul_eq_mul, Measure.real_def, hν_vol, ENNReal.toReal_ofReal hWH.le] at hnn
    have hsq : I1 ^ 2 ≤ (W * H) * I2 := by
      have h1 : I2 - 2 * (I1 / (W * H)) * I1 + (W * H) * (I1 / (W * H)) ^ 2 = I2 - I1 ^ 2 / (W * H) := by
        field_simp [hWH.ne']; ring
      have h2 : 0 ≤ I2 - I1 ^ 2 / (W * H) := by linarith
      have h3 : I1 ^ 2 / (W * H) ≤ I2 := by linarith
      rwa [div_le_iff₀ hWH, mul_comm] at h3
    calc I1 = √(I1 ^ 2) := (Real.sqrt_sq hI1_nn).symm
      _ ≤ √((W * H) * I2) := Real.sqrt_le_sqrt hsq
      _ = √(W * H) * √I2 := Real.sqrt_mul hWH.le I2
  -- Integrate `hpt_ftc` over `t ∈ [c, d]` then `s ∈ [a, b]`
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hprod_meas : (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) = volume.restrict R := by
    dsimp only [R]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod_eq : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ∫ s in Icc a b, ∫ t in Icc c d, |f (s, t)| = ∫ p in R, |f p| := by
    intro f hf
    have hp_int : Integrable (fun p : ℝ × ℝ => |f p|) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
      rw [hprod_meas]; exact hf.abs.continuousOn.integrableOn_compact hR_comp
    rw [← MeasureTheory.integral_prod _ hp_int, hprod_meas]
  have hprod_symm : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ∫ t in Icc c d, ∫ s in Icc a b, |f (s, t)| = ∫ p in R, |f p| := by
    intro f hf
    have hp_int : Integrable (fun p : ℝ × ℝ => |f p|) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
      rw [hprod_meas]; exact hf.abs.continuousOn.integrableOn_compact hR_comp
    rw [← MeasureTheory.integral_prod_symm _ hp_int, hprod_meas]
  have hint_left : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      IntegrableOn (fun s => ∫ t in Icc c d, |f (s, t)|) (Icc a b) volume := by
    intro f hf
    have hp_int : Integrable (fun p : ℝ × ℝ => |f p|) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
      rw [hprod_meas]; exact hf.abs.continuousOn.integrableOn_compact hR_comp
    exact hp_int.integral_prod_left
  have hint_right : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      IntegrableOn (fun t => ∫ s in Icc a b, |f (s, t)|) (Icc c d) volume := by
    intro f hf
    have hp_int : Integrable (fun p : ℝ × ℝ => |f p|) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
      rw [hprod_meas]; exact hf.abs.continuousOn.integrableOn_compact hR_comp
    exact hp_int.integral_prod_right
  have hvol_ab : (volume (Icc a b)).toReal = W := by rw [Real.volume_Icc, ENNReal.toReal_ofReal hW.le]
  have hvol_cd : (volume (Icc c d)).toReal = H := by rw [Real.volume_Icc, ENNReal.toReal_ofReal hH.le]
  let I11 : ℝ := ∫ ξ in Icc a b, ∫ η in Icc c d, |dxyAux 1 1 u (ξ, η)|
  have hI11_eq : I11 = ∫ p in R, |dxyAux 1 1 u p| := hprod_eq _ hc11
  -- Step 1: Integrate over `t ∈ [c, d]` for fixed `s ∈ [a, b]`
  have hstep_t : ∀ s ∈ Icc a b,
      H * |u (x, y)| ≤ (∫ t in Icc c d, |u (s, t)|) + H * (∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) +
        (∫ p in R, |dxyAux 1 0 u p|) + H * I11 := by
    intro s hs
    have hi_lhs : IntegrableOn (fun _ : ℝ => |u (x, y)|) (Icc c d) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_0 : IntegrableOn (fun t : ℝ => |u (s, t)|) (Icc c d) volume :=
      (hc00.comp (continuous_const.prodMk continuous_id)).abs.integrableOn_Icc
    have hi_1 : IntegrableOn (fun _ : ℝ => ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) (Icc c d) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_2 : IntegrableOn (fun t : ℝ => ∫ ξ in Icc a b, |dxyAux 1 0 u (ξ, t)|) (Icc c d) volume :=
      hint_right _ hc10
    have hi_3 : IntegrableOn (fun _ : ℝ => I11) (Icc c d) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_01 : IntegrableOn (fun t : ℝ => |u (s, t)| + ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) (Icc c d) volume :=
      hi_0.add hi_1
    have hi_012 : IntegrableOn (fun t : ℝ => (|u (s, t)| + ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) +
        ∫ ξ in Icc a b, |dxyAux 1 0 u (ξ, t)|) (Icc c d) volume :=
      hi_01.add hi_2
    have hm := setIntegral_mono_on hi_lhs (hi_012.add hi_3) measurableSet_Icc
      fun t ht => hpt_ftc s hs t ht
    simp only [Pi.add_apply] at hm
    rw [setIntegral_const, Measure.real_def, hvol_cd, smul_eq_mul,
      integral_add hi_012 hi_3, integral_add hi_01 hi_2,
      integral_add hi_0 hi_1, setIntegral_const, setIntegral_const, Measure.real_def, hvol_cd,
      smul_eq_mul, smul_eq_mul, hprod_symm _ hc10] at hm
    exact hm
  -- Step 2: Integrate over `s ∈ [a, b]`
  have hstep_s : W * (H * |u (x, y)|) ≤ (∫ p in R, |u p|) + H * (∫ p in R, |dxyAux 0 1 u p|) +
      W * (∫ p in R, |dxyAux 1 0 u p|) + W * (H * I11) := by
    have hi_lhs : IntegrableOn (fun _ : ℝ => H * |u (x, y)|) (Icc a b) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_0 : IntegrableOn (fun s : ℝ => ∫ t in Icc c d, |u (s, t)|) (Icc a b) volume :=
      hint_left _ hc00
    have hi_1 : IntegrableOn (fun s : ℝ => H * ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) (Icc a b) volume :=
      (hint_left _ hc01).const_mul H
    have hi_2 : IntegrableOn (fun _ : ℝ => ∫ p in R, |dxyAux 1 0 u p|) (Icc a b) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_3 : IntegrableOn (fun _ : ℝ => H * I11) (Icc a b) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hi_01 : IntegrableOn (fun s : ℝ => (∫ t in Icc c d, |u (s, t)|) +
        H * ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) (Icc a b) volume := hi_0.add hi_1
    have hi_012 : IntegrableOn (fun s : ℝ => ((∫ t in Icc c d, |u (s, t)|) +
        H * ∫ η in Icc c d, |dxyAux 0 1 u (s, η)|) + ∫ p in R, |dxyAux 1 0 u p|) (Icc a b) volume :=
      hi_01.add hi_2
    have hm := setIntegral_mono_on hi_lhs (hi_012.add hi_3) measurableSet_Icc hstep_t
    simp only [Pi.add_apply] at hm
    rw [setIntegral_const, Measure.real_def, hvol_ab, smul_eq_mul,
      integral_add hi_012 hi_3, integral_add hi_01 hi_2,
      integral_add hi_0 hi_1, integral_const_mul, setIntegral_const, setIntegral_const,
      Measure.real_def, hvol_ab, smul_eq_mul, smul_eq_mul, hprod_eq _ hc00, hprod_eq _ hc01] at hm
    exact hm
  -- Step 3: Divide by `W * H` and apply Cauchy–Schwarz `hcs_R` to each of the 4 terms
  have hdiv : |u (x, y)| ≤ (W * H)⁻¹ * (∫ p in R, |u p|) + W⁻¹ * (∫ p in R, |dxyAux 0 1 u p|) +
      H⁻¹ * (∫ p in R, |dxyAux 1 0 u p|) + (∫ p in R, |dxyAux 1 1 u p|) := by
    rw [← hI11_eq]
    have h1 := mul_le_mul_of_nonneg_left hstep_s (inv_nonneg.2 hWH.le)
    have hlhs : (W * H)⁻¹ * (W * (H * |u (x, y)|)) = |u (x, y)| := by field_simp [hW.ne', hH.ne']
    have hrhs : (W * H)⁻¹ * ((∫ p in R, |u p|) + H * (∫ p in R, |dxyAux 0 1 u p|) +
        W * (∫ p in R, |dxyAux 1 0 u p|) + W * (H * I11)) =
        (W * H)⁻¹ * (∫ p in R, |u p|) + W⁻¹ * (∫ p in R, |dxyAux 0 1 u p|) +
        H⁻¹ * (∫ p in R, |dxyAux 1 0 u p|) + I11 := by field_simp [hW.ne', hH.ne']
    linarith
  have h0 := hcs_R u hc00
  have h1 := hcs_R (dxyAux 0 1 u) hc01
  have h2 := hcs_R (dxyAux 1 0 u) hc10
  have h3 := hcs_R (dxyAux 1 1 u) hc11
  have ha0 : (W * H)⁻¹ * √(W * H) = (√(W * H))⁻¹ := by
    have hs := Real.sqrt_pos.2 hWH
    have hsq : √(W * H) * √(W * H) = W * H := Real.mul_self_sqrt hWH.le
    field_simp [hWH.ne', hs.ne']; linarith
  have ha1 : W⁻¹ * √(W * H) = √(H / W) := by
    rw [Real.sqrt_mul hW.le H, Real.sqrt_div hH.le W]
    have hs := Real.sqrt_pos.2 hW
    have hsq : √W * √W = W := Real.mul_self_sqrt hW.le
    field_simp [hW.ne', hs.ne']; nlinarith
  have ha2 : H⁻¹ * √(W * H) = √(W / H) := by
    rw [Real.sqrt_mul hW.le H, Real.sqrt_div hW.le H]
    have hs := Real.sqrt_pos.2 hH
    have hsq : √H * √H = H := Real.mul_self_sqrt hH.le
    field_simp [hH.ne', hs.ne']; nlinarith
  calc |u (x, y)|
      ≤ (W * H)⁻¹ * (√(W * H) * √(∫ p in R, u p ^ 2)) +
        W⁻¹ * (√(W * H) * √(∫ p in R, dxyAux 0 1 u p ^ 2)) +
        H⁻¹ * (√(W * H) * √(∫ p in R, dxyAux 1 0 u p ^ 2)) +
        √(W * H) * √(∫ p in R, dxyAux 1 1 u p ^ 2) := by
        have m0 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hWH.le)
        have m1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hW.le)
        have m2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hH.le)
        linarith
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ha0, ha1, ha2]

/-- Period-uniform `H² ↪ L^∞` bound on the cylinder `ℝ / Pℤ × cylE lo hi` for all `P ≥ P₀ > 0`. -/
lemma abs_le_H2_cyl {P₀ lo hi : ℝ} (hP₀ : 0 < P₀) (hlo : 0 < lo) (hlt : lo < hi) :
    ∃ C > 0, ∀ (P : ℝ), P₀ ≤ P → ∀ (u : ℝ × ℝ → ℝ),
      ContDiff ℝ (2 : ℕ) u → (∀ x y : ℝ, u (x + P, y) = u (x, y)) →
      ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        |u q| ≤ C * (√(∫ p, u p ^ 2 ∂(cylμ P lo hi)) +
          √(∫ p, dxyAux 0 1 u p ^ 2 ∂(cylμ P lo hi)) +
          √(∫ p, dxyAux 1 0 u p ^ 2 ∂(cylμ P lo hi)) +
          √(∫ p, dxyAux 1 1 u p ^ 2 ∂(cylμ P lo hi))) := by
  let H : ℝ := hi - lo
  have hH : 0 < H := sub_pos.2 hlt
  let C : ℝ := max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ √(P₀ * H) := Real.sqrt_nonneg _
    have h2 : √(P₀ * H) ≤ max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun P hP_ge u hu hu_per q hq => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  -- Shift `q.1` into `[0, P]`
  let x₀ : ℝ := toIocMod hP 0 q.1
  let m : ℤ := toIocDiv hP 0 q.1
  have hx₀ : x₀ ∈ Icc 0 P := by
    have h1 := toIocMod_mem_Ioc hP 0 q.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
  have hmod := toIocMod_add_toIocDiv_zsmul hP 0 q.1; simp only [zsmul_eq_mul] at hmod
  have huq_eq : u q = u (x₀, q.2) := by
    have hper : Function.Periodic (fun x => u (x, q.2)) P := fun x => hu_per x q.2
    have h1 := hper.int_mul m x₀
    rw [hmod] at h1; change u (q.1, q.2) = u (x₀, q.2); exact h1
  rw [huq_eq]
  -- Choose `[a, b] ⊆ [0, P]` of exact length `P₀` containing `x₀`
  let a : ℝ := if x₀ ≤ P - P₀ then x₀ else P - P₀
  let b : ℝ := a + P₀
  have hab : a < b := by dsimp only [b]; linarith
  have hba : b - a = P₀ := by dsimp only [b]; ring
  have hx₀_ab : x₀ ∈ Icc a b := by
    dsimp only [a, b]; split_ifs with h
    · exact ⟨le_rfl, by linarith⟩
    · push Not at h; exact ⟨h.le, by linarith [hx₀.2]⟩
  have hab_sub : Icc a b ⊆ Icc 0 P := by
    dsimp only [a, b]; split_ifs with h
    · exact fun s hs => ⟨hx₀.1.trans hs.1, by linarith [hs.2]⟩
    · exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Choose `[c, d] ⊆ cylE lo hi` of exact length `H = hi - lo` containing `q.2`
  have hrect_le : ∀ {c d : ℝ}, c < d → d - c = H → q.2 ∈ Icc c d → Icc c d ⊆ cylE lo hi →
      |u (x₀, q.2)| ≤ C * (√(∫ p, u p ^ 2 ∂(cylμ P lo hi)) +
        √(∫ p, dxyAux 0 1 u p ^ 2 ∂(cylμ P lo hi)) +
        √(∫ p, dxyAux 1 0 u p ^ 2 ∂(cylμ P lo hi)) +
        √(∫ p, dxyAux 1 1 u p ^ 2 ∂(cylμ P lo hi))) := by
    intro c d hcd hdc hq2 hcd_sub
    have hbase := abs_le_H2_rect hab hcd hu hx₀_ab hq2
    simp only [hba, hdc] at hbase
    have hset_le : ∀ f : ℝ × ℝ → ℝ, Continuous f →
        ∫ p in Icc a b ×ˢ Icc c d, f p ^ 2 ≤ ∫ p, f p ^ 2 ∂(cylμ P lo hi) := by
      intro f hf
      have hsub_ae : Icc a b ×ˢ Icc c d ≤ᵐ[volume] Ioc 0 P ×ˢ cylE lo hi := by
        have hdiff_null : volume ((Icc 0 P \ Ioc 0 P) ×ˢ cylE lo hi) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          have h0 : Icc (0 : ℝ) P \ Ioc 0 P ⊆ ({0} : Set ℝ) := fun s hs => by
            simp only [Set.mem_sdiff, mem_Icc, mem_Ioc, not_and_or, not_lt, not_le] at hs
            rcases hs.2 with h1 | h2
            · exact mem_singleton_iff.2 (le_antisymm h1 hs.1.1)
            · linarith [hs.1.2]
          rw [measure_mono_null h0 (by simp), zero_mul]
        have hsub' : (Icc a b ×ˢ Icc c d) \ (Ioc 0 P ×ˢ cylE lo hi) ⊆ (Icc 0 P \ Ioc 0 P) ×ˢ cylE lo hi := by
          intro p hp
          have hp1 : p.1 ∈ Icc 0 P := hab_sub hp.1.1
          have hp2 : p.2 ∈ cylE lo hi := hcd_sub hp.1.2
          refine ⟨⟨hp1, fun h1 => hp.2 ⟨h1, hp2⟩⟩, hp2⟩
        exact ae_subset.2 (measure_mono_null hsub' hdiff_null)
      have hint_cyl : IntegrableOn (fun p => f p ^ 2) (Ioc 0 P ×ˢ cylE lo hi) volume := by
        have hsub_comp : Ioc 0 P ×ˢ cylE lo hi ⊆ Icc 0 P ×ˢ Icc (-hi) hi := fun p hp => by
          refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
          rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
        exact ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_comp
      rw [cylμ_eq_restrict]
      exact setIntegral_mono_set hint_cyl (Eventually.of_forall fun _ => sq_nonneg _) hsub_ae
    have hc10 : Continuous (dxyAux 1 0 u) := by
      let e : Fin (1 + 0) → ℝ × ℝ := fun l => if (l : ℕ) < 1 then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) => ℝ × ℝ) ℝ e).continuous.comp
        ((hu.of_le (Nat.cast_le.2 (by omega : 1 ≤ 2))).continuous_iteratedFDeriv le_rfl)
    have hc01 : Continuous (dxyAux 0 1 u) := by
      let e : Fin (0 + 1) → ℝ × ℝ := fun l => if (l : ℕ) < 0 then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (0 + 1) => ℝ × ℝ) ℝ e).continuous.comp
        ((hu.of_le (Nat.cast_le.2 (by omega : 1 ≤ 2))).continuous_iteratedFDeriv le_rfl)
    have hc11 : Continuous (dxyAux 1 1 u) := by
      let e : Fin 2 → ℝ × ℝ := fun l => if (l : ℕ) < 1 then (1, 0) else (0, 1)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ e).continuous.comp
        (hu.continuous_iteratedFDeriv le_rfl)
    have hs0 := Real.sqrt_le_sqrt (hset_le u hu.continuous)
    have hs1 := Real.sqrt_le_sqrt (hset_le (dxyAux 0 1 u) hc01)
    have hs2 := Real.sqrt_le_sqrt (hset_le (dxyAux 1 0 u) hc10)
    have hs3 := Real.sqrt_le_sqrt (hset_le (dxyAux 1 1 u) hc11)
    have hC0 : (√(P₀ * H))⁻¹ ≤ C := by
      have h1 : (√(P₀ * H))⁻¹ ≤ max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) :=
        (le_max_left _ _).trans (le_max_left _ _)
      dsimp only [C]; linarith
    have hC1 : √(H / P₀) ≤ C := by
      have h1 : √(H / P₀) ≤ max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) :=
        (le_max_right _ _).trans (le_max_left _ _)
      dsimp only [C]; linarith
    have hC2 : √(P₀ / H) ≤ C := by
      have h1 : √(P₀ / H) ≤ max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [C]; linarith
    have hC3 : √(P₀ * H) ≤ C := by
      have h1 : √(P₀ * H) ≤ max (max (√(P₀ * H))⁻¹ (√(H / P₀))) (max (√(P₀ / H)) (√(P₀ * H))) :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [C]; linarith
    calc |u (x₀, q.2)|
        ≤ C * √(∫ p, u p ^ 2 ∂(cylμ P lo hi)) + C * √(∫ p, dxyAux 0 1 u p ^ 2 ∂(cylμ P lo hi)) +
          C * √(∫ p, dxyAux 1 0 u p ^ 2 ∂(cylμ P lo hi)) + C * √(∫ p, dxyAux 1 1 u p ^ 2 ∂(cylμ P lo hi)) := by
          have t0 := mul_le_mul hC0 hs0 (Real.sqrt_nonneg _) hC_pos.le
          have t1 := mul_le_mul hC1 hs1 (Real.sqrt_nonneg _) hC_pos.le
          have t2 := mul_le_mul hC2 hs2 (Real.sqrt_nonneg _) hC_pos.le
          have t3 := mul_le_mul hC3 hs3 (Real.sqrt_nonneg _) hC_pos.le
          linarith
      _ = _ := by ring
  rcases hq.2 with hneg | hpos
  · exact hrect_le (by linarith : -hi < -lo) (by dsimp only [H]; ring) hneg (fun y hy => Or.inl hy)
  · exact hrect_le hlt rfl hpos (fun y hy => Or.inr hy)

/-- Helper: `dxyAux a b (dxyAux i j u) = dxyAux (a + i) (b + j) u` for `C^{a + b + i + j}` functions. -/
lemma dxyAux_dxyAux {a b i j : ℕ} {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (a + b + i + j : ℕ) u) (q : ℝ × ℝ) :
    dxyAux a b (dxyAux i j u) q = dxyAux (a + i) (b + j) u q := by
  have hdxy_cd : ∀ {r s k : ℕ}, ContDiff ℝ (r + s + k : ℕ) u → ContDiff ℝ (k : ℕ) (dxyAux r s u) := by
    intro r s k h
    let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
    have hfd : ContDiff ℝ (k : ℕ) (iteratedFDeriv ℝ (r + s) u) := by
      rw [contDiff_iff_contDiffAt] at h ⊢
      intro p
      exact (h p).iteratedFDeriv_right (m := (k : ℕ)) (i := r + s) (by norm_cast; omega)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).contDiff.comp hfd
  induction a generalizing b i j q with
  | zero =>
    induction b generalizing i j q with
    | zero => simp [dxyAux_zero_zero]
    | succ b ihb =>
      have hcd : ContDiff ℝ (0 + (b + 1) : ℕ) (dxyAux i j u) :=
        hdxy_cd (hu.of_le (by norm_cast; omega))
      rw [dxyAux_succ_y (by simpa using hcd) q]
      have hcongr : ∀ y : ℝ, dxyAux 0 b (dxyAux i j u) (q.1, y) = dxyAux i (b + j) u (q.1, y) := fun y => by
        simpa [Nat.zero_add] using ihb (hu.of_le (by norm_cast; omega)) (q.1, y)
      simp_rw [hcongr]
      rw [← dxyAux_succ_y (hu.of_le (by norm_cast; omega)) q, Nat.zero_add, show b + 1 + j = b + j + 1 by omega]
  | succ a iha =>
    have hcd : ContDiff ℝ (a + b + 1 : ℕ) (dxyAux i j u) :=
      hdxy_cd (hu.of_le (by norm_cast; omega))
    rw [dxyAux_succ_left hcd q]
    have hcongr : ∀ x : ℝ, dxyAux a b (dxyAux i j u) (x, q.2) = dxyAux (a + i) (b + j) u (x, q.2) := fun x =>
      iha (hu.of_le (by norm_cast; omega)) (x, q.2)
    simp_rw [hcongr]
    rw [← dxyAux_succ_left (hu.of_le (by norm_cast; omega)) q, show a + 1 + i = a + i + 1 by omega]

/-- Period-uniform `H^m ↪ C^{m-2}` bound for smooth `P`-periodic functions (`P ≥ P₀ > 0`, `2 ≤ m`). -/
theorem norm_iteratedFDeriv_le_Hm_smooth {P₀ lo hi : ℝ} (hP₀ : 0 < P₀) (hlo : 0 < lo) (hlt : lo < hi)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C_sob > 0, ∀ (P : ℝ), P₀ ≤ P → ∀ (u : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ u → (∀ x y : ℝ, u (x + P, y) = u (x, y)) →
      ∀ k ≤ m - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
        ‖iteratedFDeriv ℝ k u q‖ ≤
          C_sob * √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ∫ p, dxyAux i j u p ^ 2 ∂(cylμ P lo hi)) := by
  obtain ⟨C₂, hC₂_pos, hH2⟩ := abs_le_H2_cyl hP₀ hlo hlt
  let C_sob : ℝ := 4 * (2 : ℝ) ^ m * C₂
  have hC_sob_pos : 0 < C_sob := by dsimp only [C_sob]; positivity
  refine ⟨C_sob, hC_sob_pos, fun P hP_ge u hu hu_per k hk q hq => ?_⟩
  set S : ℝ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
    ∫ p, dxyAux i j u p ^ 2 ∂(cylμ P lo hi)
  have hterm_le_S : ∀ r s : ℕ, r + s ≤ m →
      ∫ p, dxyAux r s u p ^ 2 ∂(cylμ P lo hi) ≤ S := by
    intro r s hrs
    have hr_mem : r ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have hs_mem : s ∈ Finset.range (m - r + 1) := Finset.mem_range.2 (by omega)
    have h1 : ∫ p, dxyAux r s u p ^ 2 ∂(cylμ P lo hi) ≤
        ∑ j ∈ Finset.range (m - r + 1), ∫ p, dxyAux r j u p ^ 2 ∂(cylμ P lo hi) :=
      Finset.single_le_sum (f := fun j => ∫ p, dxyAux r j u p ^ 2 ∂(cylμ P lo hi))
        (fun j _ => integral_nonneg fun _ => sq_nonneg _) hs_mem
    have h2 : ∑ j ∈ Finset.range (m - r + 1), ∫ p, dxyAux r j u p ^ 2 ∂(cylμ P lo hi) ≤ S :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (m - i + 1), ∫ p, dxyAux i j u p ^ 2 ∂(cylμ P lo hi))
        (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _) hr_mem
    exact h1.trans h2
  have hdxy_per : ∀ r s : ℕ, ∀ x y : ℝ, dxyAux r s u (x + P, y) = dxyAux r s u (x, y) := by
    intro r s x y
    dsimp only [dxyAux]
    have hshift : (fun w : ℝ × ℝ => u (w + (P, 0))) = u := by
      ext w; change u (w.1 + P, w.2 + 0) = u w; rw [add_zero, hu_per]
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := r + s) (f := u) (P, (0 : ℝ)) (x, y)
    rw [hshift] at h1
    simpa [Prod.add_def, add_zero] using congrArg (fun M => M (fun l => if (l : ℕ) < r then (1, 0) else (0, 1))) h1.symm
  have hdxy_cd : ∀ r s : ℕ, ContDiff ℝ (2 : ℕ) (dxyAux r s u) := by
    intro r s
    let e : Fin (r + s) → ℝ × ℝ := fun l => if (l : ℕ) < r then (1, 0) else (0, 1)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + s) => ℝ × ℝ) ℝ e).contDiff.comp
      (hu.iteratedFDeriv_right (m := (2 : ℕ)) (i := r + s) (by simp))
  have hsingle : ∀ i ≤ k, |dxyAux i (k - i) u q| ≤ 4 * C₂ * √S := by
    intro i hi_le
    have h2 := hH2 P hP_ge (dxyAux i (k - i) u) (hdxy_cd i (k - i)) (hdxy_per i (k - i)) q hq
    have hd00 : ∫ p, dxyAux i (k - i) u p ^ 2 ∂(cylμ P lo hi) ≤ S := hterm_le_S i (k - i) (by omega)
    have hd01 : ∫ p, dxyAux 0 1 (dxyAux i (k - i) u) p ^ 2 ∂(cylμ P lo hi) ≤ S := by
      have heq : ∀ p, dxyAux 0 1 (dxyAux i (k - i) u) p = dxyAux i (1 + (k - i)) u p := fun p => by
        simpa [Nat.zero_add] using dxyAux_dxyAux (a := 0) (b := 1) (i := i) (j := k - i) (hu.of_le (by simp)) p
      simp_rw [heq]; exact hterm_le_S i (1 + (k - i)) (by omega)
    have hd10 : ∫ p, dxyAux 1 0 (dxyAux i (k - i) u) p ^ 2 ∂(cylμ P lo hi) ≤ S := by
      have heq : ∀ p, dxyAux 1 0 (dxyAux i (k - i) u) p = dxyAux (1 + i) (k - i) u p := fun p => by
        simpa [Nat.zero_add] using dxyAux_dxyAux (a := 1) (b := 0) (i := i) (j := k - i) (hu.of_le (by simp)) p
      simp_rw [heq]; exact hterm_le_S (1 + i) (k - i) (by omega)
    have hd11 : ∫ p, dxyAux 1 1 (dxyAux i (k - i) u) p ^ 2 ∂(cylμ P lo hi) ≤ S := by
      have heq : ∀ p, dxyAux 1 1 (dxyAux i (k - i) u) p = dxyAux (1 + i) (1 + (k - i)) u p := fun p =>
        dxyAux_dxyAux (a := 1) (b := 1) (i := i) (j := k - i) (hu.of_le (by simp)) p
      simp_rw [heq]; exact hterm_le_S (1 + i) (1 + (k - i)) (by omega)
    calc |dxyAux i (k - i) u q|
        ≤ C₂ * (√S + √S + √S + √S) := h2.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add (Real.sqrt_le_sqrt hd00) (Real.sqrt_le_sqrt hd01))
              (Real.sqrt_le_sqrt hd10)) (Real.sqrt_le_sqrt hd11)) hC₂_pos.le)
      _ = 4 * C₂ * √S := by ring
  calc ‖iteratedFDeriv ℝ k u q‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |dxyAux i (k - i) u q| :=
        norm_iteratedFDeriv_le_sum_dxyAux (hu.of_le (by simp)) q
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (4 * C₂ * √S) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (hsingle i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (4 * C₂ * √S) := (Finset.sum_mul ..).symm
    _ = (2 : ℝ) ^ k * (4 * C₂ * √S) := by
        have hbin : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [hbin]
    _ ≤ (2 : ℝ) ^ m * (4 * C₂ * √S) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = C_sob * √S := by dsimp only [C_sob]; ring

/-- Mean Value Theorem limit lemma on a convex set `S`: if `u_n → u` pointwise on `S`,
`HasFDerivWithinAt (u_n) (v_n x) S x` for all `x ∈ S`, `v_n → v` uniformly on `S`, and `v`
is continuous on `S`, then `HasFDerivWithinAt u (v x) S x` for every `x ∈ S`. -/
private lemma hasFDerivWithinAt_of_tendstoUniformlyOn_convex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S)
    {un : ℕ → E → F} {u : E → F}
    {vn : ℕ → E → (E →L[ℝ] F)} {v : E → (E →L[ℝ] F)}
    (hdiff : ∀ n, ∀ x ∈ S, HasFDerivWithinAt (un n) (vn n x) S x)
    (hu_lim : ∀ x ∈ S, Tendsto (fun n => un n x) atTop (𝓝 (u x)))
    (hv_unif : TendstoUniformlyOn vn v atTop S)
    (hv_cont : ContinuousOn v S) :
    ∀ x ∈ S, HasFDerivWithinAt u (v x) S x := by
  intro x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- Pick `δ > 0` so `‖v y - v x‖ ≤ c / 2` for `y ∈ S` with `‖y - x‖ < δ`
  rw [Metric.continuousOn_iff] at hv_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := hv_cont x hx (c / 2) (half_pos hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun y hdist hy => ?_⟩
  -- For every `z ∈ segment ℝ x y ⊆ S`, `‖v z - v x‖ ≤ c / 2`
  have hseg_bd : ∀ z ∈ segment ℝ x y, z ∈ S ∧ ‖v z - v x‖ ≤ c / 2 := by
    intro z hz
    have hzS : z ∈ S := hS.segment_subset hx hy hz
    refine ⟨hzS, ?_⟩
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hzx : dist ((1 - t) • x + t • y) x < δ := by
      rw [dist_eq_norm]
      have heq : (1 - t) • x + t • y - x = t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ = dist y x := by rw [one_mul, dist_eq_norm]
        _ < δ := hdist
    exact (by simpa [dist_eq_norm] using (hδ _ hzS hzx).le)
  -- For sufficiently large `n`, `‖un n y - un n x - v x (y - x)‖ ≤ c * ‖y - x‖`; pass to `n → ∞`!
  have hev_n : ∀ᶠ n : ℕ in atTop, ‖un n y - un n x - v x (y - x)‖ ≤ c * ‖y - x‖ := by
    rw [Metric.tendstoUniformlyOn_iff] at hv_unif
    filter_upwards [hv_unif (c / 2) (half_pos hc)] with n hn
    let g : E → F := fun z => un n z - v x z
    have hg_diff : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt g (vn n z - v x) (segment ℝ x y) z := by
      intro z hz
      have h1 := (hdiff n z (hseg_bd z hz).1).mono (hS.segment_subset hx hy)
      exact h1.sub (v x).hasFDerivAt.hasFDerivWithinAt
    have hg_bd : ∀ z ∈ segment ℝ x y, ‖vn n z - v x‖ ≤ c := by
      intro z hz
      have h1 : ‖vn n z - v z‖ < c / 2 := by
        have := hn z (hseg_bd z hz).1
        rwa [dist_comm, dist_eq_norm] at this
      have h2 : ‖v z - v x‖ ≤ c / 2 := (hseg_bd z hz).2
      calc ‖vn n z - v x‖ = ‖(vn n z - v z) + (v z - v x)‖ := by congr 1; abel
        _ ≤ ‖vn n z - v z‖ + ‖v z - v x‖ := norm_add_le _ _
        _ ≤ c := by linarith
    have hmv := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_diff hg_bd
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have heq : g y - g x = un n y - un n x - v x (y - x) := by
      dsimp only [g]; rw [map_sub]; abel
    rwa [heq] at hmv
  have htend : Tendsto (fun n => ‖un n y - un n x - v x (y - x)‖) atTop (𝓝 ‖u y - u x - v x (y - x)‖) :=
    (((hu_lim y hy).sub (hu_lim x hx)).sub tendsto_const_nhds).norm
  exact le_of_tendsto htend hev_n

/-- `ContDiffOn` limit theorem on a closed convex band `S = univ ×ˢ Icc α β` (`α < β`):
if smooth `u_n` have `iteratedFDeriv ℝ k u_n → F_k` uniformly on `S` for all `k ≤ r`,
then `F_0` is `ContDiffOn ℝ r` on `S` and `iteratedFDerivWithin ℝ k F_0 S x = F_k x` for all `k ≤ r`, `x ∈ S`. -/
private lemma contDiffOn_of_tendstoUniformlyOn_band {α β : ℝ} (hαβ : α < β) (r : ℕ)
    (un : ℕ → ℝ × ℝ → ℝ) (hun : ∀ n, ContDiff ℝ (r : ℕ) (un n))
    (F : (k : ℕ) → ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ)
    (hlim : ∀ k ≤ r, TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ k (un n) x) (F k) atTop ((univ : Set ℝ) ×ˢ Icc α β)) :
    let S := (univ : Set ℝ) ×ˢ Icc α β
    ContDiffOn ℝ (r : ℕ) (fun x => F 0 x ![]) S ∧
    ∀ k ≤ r, ∀ x ∈ S, iteratedFDerivWithin ℝ k (fun y => F 0 y ![]) S x = F k x := by
  intro S
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_Icc α β)
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)
  -- Each `F k` (`k ≤ r`) is continuous on `S`
  have hF_cont : ∀ k ≤ r, ContinuousOn (F k) S := fun k hk =>
    (hlim k hk).continuousOn ((Eventually.of_forall fun n =>
      ((hun n).continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn).frequently)
  -- Build the `FormalMultilinearSeries` `p x k := F k x`
  let p : ℝ × ℝ → FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun x k => F k x
  have hts : HasFTaylorSeriesUpToOn (r : ℕ) (fun x => F 0 x ![]) p S := by
    refine ⟨fun x _ => by simp [p], fun k hk x hx => ?_, fun k hk => hF_cont k (by exact_mod_cast hk)⟩
    have hk_lt : k < r := by exact_mod_cast hk
    -- Apply `hasFDerivWithinAt_of_tendstoUniformlyOn_convex` to `un_k := iteratedFDeriv ℝ k (un n)`!
    let curry : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ →L[ℝ]
        ((ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).toLinearIsometry.toContinuousLinearMap
    have hdiff_k : ∀ n, ∀ z ∈ S,
        HasFDerivWithinAt (fun w => iteratedFDeriv ℝ k (un n) w)
          (curry (iteratedFDeriv ℝ (k + 1) (un n) z)) S z := by
      intro n z _
      exact ((hun n).ftaylorSeries.fderiv k (by exact_mod_cast hk_lt) z).hasFDerivWithinAt (s := S)
    have hv_unif : TendstoUniformlyOn (fun n z => curry (iteratedFDeriv ℝ (k + 1) (un n) z))
        (fun z => curry (F (k + 1) z)) atTop S := by
      exact curry.uniformContinuous.comp_tendstoUniformlyOn (hlim (k + 1) hk_lt)
    have hv_cont : ContinuousOn (fun z => curry (F (k + 1) z)) S :=
      curry.continuous.comp_continuousOn (hF_cont (k + 1) hk_lt)
    have hres := hasFDerivWithinAt_of_tendstoUniformlyOn_convex hS_conv hdiff_k
      (fun z hz => (hlim k hk_lt.le).tendsto_at hz) hv_unif hv_cont x hx
    exact hres
  refine ⟨hts.contDiffOn, fun k hk x hx => ?_⟩
  exact (hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hS_ud hx).symm

/-- **Period-uniform `H^m ↪ C^{m-2}` Sobolev embedding on the cylinder (`m ≥ 2`, `P ≥ P₀ > 0`):**
if `f : ℝ × ℝ → ℝ` is `P`-periodic, continuous on `ℝ × cylE lo hi`, integrable on `cylμ P lo hi`,
and has `L²(cylμ)` weak derivatives `g i j` (`i + j ≤ m`) with `∑_{i+j ≤ m} ∫ (g i j)² ≤ A²` (`0 ≤ A`),
then `f` is `ContDiffOn ℝ (m - 2)` on `ℝ × cylE lo hi`, all its derivatives of order `k ≤ m - 2`
are bounded by `C_sob * A` (with `C_sob` independent of `P ≥ P₀`!), and for `i + j ≤ m - 2`,
`g i j` agrees a.e. with the classical partial derivative `iteratedFDerivWithin`. -/
theorem contDiffOn_and_CmLe_of_Hm {P₀ lo hi : ℝ} (hP₀ : 0 < P₀) (hlo : 0 < lo) (hlt : lo < hi)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ C_sob > 0, ∀ (P : ℝ), P₀ ≤ P → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ x y : ℝ, f (x + P, y) = f (x, y)) →
      ContinuousOn f ((univ : Set ℝ) ×ˢ cylE lo hi) →
      Integrable f (cylμ P lo hi) →
      ∀ (g : ℕ → ℕ → ℝ × ℝ → ℝ),
        (∀ i ≤ m, ∀ j ≤ m - i, MemLp (g i j) 2 (cylμ P lo hi)) →
        (∀ i ≤ m, ∀ j ≤ m - i, ∀ ψ : ℝ × ℝ → ℝ, IsTestCyl P lo hi ψ →
          ∫ p, f p * dxyAux i j ψ p ∂(cylμ P lo hi) =
            (-1 : ℝ) ^ (i + j) * ∫ p, g i j p * ψ p ∂(cylμ P lo hi)) →
        (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
          ∫ p, g i j p ^ 2 ∂(cylμ P lo hi) ≤ A ^ 2) →
        ContDiffOn ℝ (m - 2 : ℕ) f ((univ : Set ℝ) ×ˢ cylE lo hi) ∧
        (∀ k ≤ m - 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE lo hi,
          ‖iteratedFDerivWithin ℝ k f ((univ : Set ℝ) ×ˢ cylE lo hi) q‖ ≤ C_sob * A) ∧
        (∀ i j : ℕ, i + j ≤ m - 2 →
          ∀ᵐ q ∂(cylμ P lo hi),
            g i j q = iteratedFDerivWithin ℝ (i + j) f ((univ : Set ℝ) ×ˢ cylE lo hi) q
              (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))) := by
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ := norm_iteratedFDeriv_le_Hm_smooth hP₀ hlo hlt m hm
  refine ⟨C_sob, hC_sob_pos, fun P hP_ge f A hA hf_per hf_cont hf_int g hg_mem hg_weak hsum_le => ?_⟩
  have hP : 0 < P := lt_of_lt_of_le hP₀ hP_ge
  let μ := cylμ P lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylμ hP hlo hlt
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ cylE lo hi
  -- Step 1: Pick smooth `P`-periodic approximants `u_n` with `‖dxyAux i j u_n - g i j‖_{L²} ≤ (1/2)^n / (m+2)`
  have hex_u : ∀ n : ℕ, ∃ u : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ x y : ℝ, u (x + P, y) = u (x, y)) ∧
      ∀ i ≤ m, ∀ j ≤ m - i,
        ∫ p, (dxyAux i j u p - g i j p) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
    intro n
    have hτ : 0 < (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2) := by positivity
    obtain ⟨u, hcd, hper, hbd⟩ := exists_smooth_HmJ_approx hP hlo hlt m m hf_int
      (fun i hi j hj => hg_mem i hi j (hj.trans (min_le_right _ _)))
      (fun i hi j hj => hg_weak i hi j (hj.trans (min_le_right _ _))) hτ
    refine ⟨u, hcd, hper, fun i hi j hj => hbd i hi j (le_min (by omega) hj)⟩
  choose un hun_cd hun_per hun_err using hex_u
  -- Step 2: Uniform Cauchy in `C^{m-2}(S)` for `un`
  have hdiff_hm : ∀ n₁ n₂ : ℕ,
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ p, dxyAux i j (fun a => un n₁ a - un n₂ a) p ^ 2 ∂μ ≤
        (2 * ((1 / 2 : ℝ) ^ n₁ + (1 / 2 : ℝ) ^ n₂)) ^ 2 := by
    intro n₁ n₂
    have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m - i + 1),
        ∫ p, dxyAux i j (fun a => un n₁ a - un n₂ a) p ^ 2 ∂μ ≤
          2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2) := by
      intro i hi_mem j hj_mem
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
      have hj' : j ≤ m - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem)
      have hdxy_sub : ∀ p, dxyAux i j (fun a => un n₁ a - un n₂ a) p =
          dxyAux i j (un n₁) p - dxyAux i j (un n₂) p := by
        intro p
        dsimp only [dxyAux]
        have hsub_fn : (fun a => un n₁ a - un n₂ a) = un n₁ + (fun a => -un n₂ a) := by ext a; simp [sub_eq_add_neg]
        rw [hsub_fn, iteratedFDeriv_add_apply ((hun_cd n₁).of_le (by simp)).contDiffAt
          ((hun_cd n₂).neg.of_le (by simp)).contDiffAt,
          show (fun a => -un n₂ a) = -(un n₂) from rfl, iteratedFDeriv_neg_apply]
        simp [sub_eq_add_neg]
      simp_rw [hdxy_sub]
      have hmem1 : MemLp (fun p => dxyAux i j (un n₁) p - g i j p) 2 μ := by
        have hcont1 : Continuous (dxyAux i j (un n₁)) := by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n₁).continuous_iteratedFDeriv (by simp))
        have hmem_u1 : MemLp (dxyAux i j (un n₁)) 2 μ := by
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont1.continuousOn
          refine MemLp.of_bound hcont1.aestronglyMeasurable (max M 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        exact hmem_u1.sub (hg_mem i hi' j hj')
      have hmem2 : MemLp (fun p => dxyAux i j (un n₂) p - g i j p) 2 μ := by
        have hcont2 : Continuous (dxyAux i j (un n₂)) := by
          let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n₂).continuous_iteratedFDeriv (by simp))
        have hmem_u2 : MemLp (dxyAux i j (un n₂)) 2 μ := by
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont2.continuousOn
          refine MemLp.of_bound hcont2.aestronglyMeasurable (max M 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        exact hmem_u2.sub (hg_mem i hi' j hj')
      have hi1 : Integrable (fun p => (dxyAux i j (un n₁) p - g i j p) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hmem1.aestronglyMeasurable).1 hmem1
      have hi2 : Integrable (fun p => (dxyAux i j (un n₂) p - g i j p) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hmem2.aestronglyMeasurable).1 hmem2
      have hi_diff : Integrable (fun p => (dxyAux i j (un n₁) p - dxyAux i j (un n₂) p) ^ 2) μ := by
        have hm12 := hmem1.sub hmem2
        have heq : (fun p => (dxyAux i j (un n₁) p - dxyAux i j (un n₂) p) ^ 2) =
            fun p => ((dxyAux i j (un n₁) p - g i j p) - (dxyAux i j (un n₂) p - g i j p)) ^ 2 := by
          ext p; ring
        rw [heq]
        exact (memLp_two_iff_integrable_sq hm12.aestronglyMeasurable).1 hm12
      calc ∫ p, (dxyAux i j (un n₁) p - dxyAux i j (un n₂) p) ^ 2 ∂μ
          ≤ ∫ p, 2 * ((dxyAux i j (un n₁) p - g i j p) ^ 2 + (dxyAux i j (un n₂) p - g i j p) ^ 2) ∂μ :=
            integral_mono hi_diff ((hi1.add hi2).const_mul 2) fun p => by
              nlinarith [sq_nonneg ((dxyAux i j (un n₁) p - g i j p) + (dxyAux i j (un n₂) p - g i j p))]
        _ = 2 * (∫ p, (dxyAux i j (un n₁) p - g i j p) ^ 2 ∂μ + ∫ p, (dxyAux i j (un n₂) p - g i j p) ^ 2 ∂μ) := by
            rw [integral_const_mul, integral_add hi1 hi2]
        _ ≤ 2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2) := by
            linarith [hun_err n₁ i hi' j hj', hun_err n₂ i hi' j hj']
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
            ∫ p, dxyAux i j (fun a => un n₁ a - un n₂ a) p ^ 2 ∂μ
        ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m - i + 1),
            (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) *
            (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2))) := by
          have h1 : ∀ i ∈ Finset.range (m + 1),
              ∑ _j ∈ Finset.range (m - i + 1),
                (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2)) ≤
              ((m : ℝ) + 1) *
                (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2)) := by
            intro i _
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (by omega : m - i + 1 ≤ m + 1)
          calc _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m : ℝ) + 1) *
                (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2))) :=
                Finset.sum_le_sum h1
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * ((1 / 2 : ℝ) ^ n₁ + (1 / 2 : ℝ) ^ n₂)) ^ 2 := by
          have hm1_le : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
          have hsq_le : (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 ≤ 1 := by nlinarith [show 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) by positivity]
          have heq : ((m : ℝ) + 1) * (((m : ℝ) + 1) *
              (2 * (((1 / 2 : ℝ) ^ n₁ / ((m : ℝ) + 2)) ^ 2 + ((1 / 2 : ℝ) ^ n₂ / ((m : ℝ) + 2)) ^ 2))) =
              (((m : ℝ) + 1) / ((m : ℝ) + 2)) ^ 2 * (2 * (((1 / 2 : ℝ) ^ n₁) ^ 2 + ((1 / 2 : ℝ) ^ n₂) ^ 2)) := by ring
          rw [heq]
          have h2 : 2 * (((1 / 2 : ℝ) ^ n₁) ^ 2 + ((1 / 2 : ℝ) ^ n₂) ^ 2) ≤
              (2 * ((1 / 2 : ℝ) ^ n₁ + (1 / 2 : ℝ) ^ n₂)) ^ 2 := by
            nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ n₁ by positivity, show 0 ≤ (1 / 2 : ℝ) ^ n₂ by positivity]
          nlinarith [show 0 ≤ 2 * (((1 / 2 : ℝ) ^ n₁) ^ 2 + ((1 / 2 : ℝ) ^ n₂) ^ 2) by positivity]
  -- Hence for each `k ≤ m - 2`, `iteratedFDeriv ℝ k (un n)` is uniformly Cauchy on `S` and converges uniformly to `F k`!
  have hcauchy_k : ∀ k ≤ m - 2,
      ∃ Fk : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ,
        TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ k (un n) x) Fk atTop S := by
    intro k hk
    have huc : UniformCauchySeqOn (fun n x => iteratedFDeriv ℝ k (un n) x) atTop S := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      have htend0 : Tendsto (fun n : ℕ => C_sob * (4 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C_sob * 4) |> fun h => by
          simpa [mul_assoc] using h
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend0 ε hε
      refine ⟨N₀, fun n₁ hn₁ n₂ hn₂ x hx => ?_⟩
      have hcd_diff : ContDiff ℝ ∞ (fun a => un n₁ a - un n₂ a) := (hun_cd n₁).sub (hun_cd n₂)
      have hper_diff : ∀ a b : ℝ, (un n₁ (a + P, b) - un n₂ (a + P, b)) = (un n₁ (a, b) - un n₂ (a, b)) :=
        fun a b => by rw [hun_per n₁, hun_per n₂]
      have hsob := hSob P hP_ge (fun a => un n₁ a - un n₂ a) hcd_diff hper_diff k hk x hx
      have hfd_sub : iteratedFDeriv ℝ k (fun a => un n₁ a - un n₂ a) x =
          iteratedFDeriv ℝ k (un n₁) x - iteratedFDeriv ℝ k (un n₂) x := by
        have hsub_fn : (fun a => un n₁ a - un n₂ a) = un n₁ + (fun a => -un n₂ a) := by ext a; simp [sub_eq_add_neg]
        rw [hsub_fn, iteratedFDeriv_add_apply ((hun_cd n₁).of_le (by simp)).contDiffAt
          ((hun_cd n₂).neg.of_le (by simp)).contDiffAt,
          show (fun a => -un n₂ a) = -(un n₂) from rfl, iteratedFDeriv_neg_apply, sub_eq_add_neg]
      rw [dist_eq_norm, ← hfd_sub]
      have hsq := Real.sqrt_le_sqrt (hdiff_hm n₁ n₂)
      rw [Real.sqrt_sq (by positivity)] at hsq
      have hle1 : (1 / 2 : ℝ) ^ n₁ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₁
      have hle2 : (1 / 2 : ℝ) ^ n₂ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₂
      have hN₀' := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hN₀'
      calc ‖iteratedFDeriv ℝ k (fun a => un n₁ a - un n₂ a) x‖
          ≤ C_sob * (2 * ((1 / 2 : ℝ) ^ n₁ + (1 / 2 : ℝ) ^ n₂)) :=
            hsob.trans (mul_le_mul_of_nonneg_left hsq hC_sob_pos.le)
        _ ≤ C_sob * (4 * (1 / 2 : ℝ) ^ N₀) := by nlinarith
        _ < ε := hN₀'
    have hpt : ∀ x ∈ S, ∃ y, Tendsto (fun n => iteratedFDeriv ℝ k (un n) x) atTop (𝓝 y) :=
      fun x hx => cauchySeq_tendsto_of_complete (huc.cauchySeq hx)
    refine ⟨fun x => limUnder atTop (fun n => iteratedFDeriv ℝ k (un n) x), ?_⟩
    exact huc.tendstoUniformlyOn_of_tendsto fun x hx => by
      obtain ⟨y, hy⟩ := hpt x hx
      rwa [hy.limUnder_eq]
  -- Assemble `F : (k : ℕ) → ...` defined for all `k` (arbitrary `0` for `k > m - 2`)
  have hex_F : ∀ k : ℕ, ∃ Fk : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ,
      k ≤ m - 2 → TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ k (un n) x) Fk atTop S := by
    intro k
    by_cases hk : k ≤ m - 2
    · obtain ⟨Fk, hFk⟩ := hcauchy_k k hk
      exact ⟨Fk, fun _ => hFk⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose F hF_lim using hex_F
  -- Step 3: `f` equals `fun x => F 0 x ![]` everywhere on `S`!
  have hF0_eq_f : ∀ x ∈ S, F 0 x ![] = f x := by
    let u0 : ℝ × ℝ → ℝ := fun x => F 0 x ![]
    have hu0_unif : TendstoUniformlyOn un u0 atTop S := by
      have h0 := hF_lim 0 (Nat.zero_le _)
      let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ ![]
      have h1 := ev0.uniformContinuous.comp_tendstoUniformlyOn h0
      have heq : (fun i => ⇑ev0 ∘ fun x => iteratedFDeriv ℝ 0 (un i) x) = un := by
        ext n x; simp [ev0, iteratedFDeriv_zero_apply]
      rwa [heq] at h1
    have hu0_cont : ContinuousOn u0 S :=
      hu0_unif.continuousOn ((Eventually.of_forall fun n => (hun_cd n).continuous.continuousOn).frequently)
    have hu0_per : ∀ x y : ℝ, (x, y) ∈ S → u0 (x + P, y) = u0 (x, y) := by
      intro x y hxy
      have h1 := hu0_unif.tendsto_at (show (x + P, y) ∈ S from ⟨trivial, hxy.2⟩)
      have h2 := hu0_unif.tendsto_at hxy
      simp_rw [hun_per] at h1
      exact tendsto_nhds_unique h1 h2
    -- Show `u0 =ᵐ[μ] g 0 0` (via `L²(μ)` convergence of `un → u0` and `un → g 0 0`) and `g 0 0 =ᵐ[μ] f`
    have hu0_ae_g00 : ∀ᵐ p ∂μ, u0 p = g 0 0 p := by
      have hsq_tend_u0 : Tendsto (fun n => ∫ p, (un n p - u0 p) ^ 2 ∂μ) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        have hvol := cylμ_univ hP hlo hlt
        set V : ℝ := P * (2 * (hi - lo))
        have hV_pos : 0 < V := by positivity
        let η : ℝ := √(τ / (2 * V))
        have hη_pos : 0 < η := Real.sqrt_pos.2 (by positivity)
        rw [Metric.tendstoUniformlyOn_iff] at hu0_unif
        obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.1 (hu0_unif η hη_pos))
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        have hae : ∀ᵐ p ∂μ, (un n p - u0 p) ^ 2 ≤ η ^ 2 := by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hd := hN₀ n hn p ⟨trivial, hp.2⟩
          rw [Real.dist_eq, abs_sub_comm] at hd
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hd.le 2
        have hint_lhs : Integrable (fun p => (un n p - u0 p) ^ 2) μ := by
          have hmeas : AEStronglyMeasurable (fun p => (un n p - u0 p) ^ 2) μ := by
            have h1 : ContinuousOn (fun p => (un n p - u0 p) ^ 2) (Ioc 0 P ×ˢ cylE lo hi) :=
              (((hun_cd n).continuous.continuousOn.sub hu0_cont).pow 2).mono (fun p hp => ⟨trivial, hp.2⟩)
            dsimp only [μ]; rw [cylμ_eq_restrict]
            exact h1.aestronglyMeasurable (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
          exact (integrable_const (η ^ 2)).mono' hmeas (by
            filter_upwards [hae] with p hp
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp)
        calc ∫ p, (un n p - u0 p) ^ 2 ∂μ ≤ ∫ _p, η ^ 2 ∂μ := integral_mono_ae hint_lhs (integrable_const _) hae
          _ = V * η ^ 2 := by rw [integral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_ofReal hV_pos.le]
          _ = τ / 2 := by dsimp only [η]; rw [Real.sq_sqrt (by positivity)]; field_simp [hV_pos.ne']
          _ < τ := half_lt_self hτ
      have hsq_tend_g00 : Tendsto (fun n => ∫ p, (un n p - g 0 0 p) ^ 2 ∂μ) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).div_const ((m : ℝ) + 2)
          simpa using h1.pow 2
        refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) h0
        have := hun_err n 0 (Nat.zero_le m) 0 (Nat.zero_le _)
        simpa only [dxyAux_zero_zero] using this
      -- Hence `∫ (u0 - g 0 0)² ∂μ = 0`!
      have hu0_mem : MemLp u0 2 μ := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ cylE lo hi) (hu0_cont.mono (fun p (hp : p ∈ Icc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩))
        refine MemLp.of_bound ?_ (max M 0) ?_
        · dsimp only [μ]; rw [cylμ_eq_restrict]
          exact (hu0_cont.mono (fun p (hp : p ∈ Ioc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩)).aestronglyMeasurable
            (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        · dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          exact (hM p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩).trans (le_max_left _ _)
      have hdiff_int : Integrable (fun p => (u0 p - g 0 0 p) ^ 2) μ :=
        (memLp_two_iff_integrable_sq (hu0_mem.sub (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _))).aestronglyMeasurable).1
          (hu0_mem.sub (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
      have hzero_int : ∫ p, (u0 p - g 0 0 p) ^ 2 ∂μ = 0 := by
        refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
          (by simpa using (hsq_tend_u0.add hsq_tend_g00).const_mul 2)
          (Eventually.of_forall fun n => ?_)) (integral_nonneg fun _ => sq_nonneg _)
        have hun_mem : MemLp (un n) 2 μ := by
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) (hun_cd n).continuous.continuousOn
          refine MemLp.of_bound (hun_cd n).continuous.aestronglyMeasurable (max M 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        have hi1 : Integrable (fun p => (un n p - u0 p) ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hun_mem.sub hu0_mem).aestronglyMeasurable).1 (hun_mem.sub hu0_mem)
        have hi2 : Integrable (fun p => (un n p - g 0 0 p) ^ 2) μ :=
          (memLp_two_iff_integrable_sq (hun_mem.sub (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _))).aestronglyMeasurable).1
            (hun_mem.sub (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
        calc ∫ p, (u0 p - g 0 0 p) ^ 2 ∂μ
            ≤ ∫ p, 2 * ((un n p - u0 p) ^ 2 + (un n p - g 0 0 p) ^ 2) ∂μ :=
              integral_mono hdiff_int ((hi1.add hi2).const_mul 2) fun p => by
                nlinarith [sq_nonneg ((un n p - u0 p) + (un n p - g 0 0 p))]
          _ = 2 * (∫ p, (un n p - u0 p) ^ 2 ∂μ + ∫ p, (un n p - g 0 0 p) ^ 2 ∂μ) := by
              rw [integral_const_mul, integral_add hi1 hi2]
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_int).1 hzero_int
      filter_upwards [hae0] with p hp
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hp)
    have hg00_ae_f : ∀ᵐ p ∂μ, g 0 0 p = f p := by
      have hf_mem : MemLp f 2 μ := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ cylE lo hi) (hf_cont.mono (fun p (hp : p ∈ Icc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩))
        refine MemLp.of_bound ?_ (max M 0) ?_
        · dsimp only [μ]; rw [cylμ_eq_restrict]
          exact (hf_cont.mono (fun p (hp : p ∈ Ioc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩)).aestronglyMeasurable
            (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
        · dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          exact (hM p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩).trans (le_max_left _ _)
      exact weakDeriv_unique hP hlo hlt (hg_mem 0 (Nat.zero_le _) 0 (Nat.zero_le _)) hf_mem fun ψ hψ => by
        have h1 := hg_weak 0 (Nat.zero_le _) 0 (Nat.zero_le _) ψ hψ
        simp only [dxyAux_zero_zero, Nat.add_zero, pow_zero, one_mul] at h1
        exact h1.symm
    have hu0_ae_f : ∀ᵐ p ∂μ, u0 p = f p := by
      filter_upwards [hu0_ae_g00, hg00_ae_f] with p h1 h2; exact h1.trans h2
    -- Continuous `P`-periodic functions on `S` that agree a.e. on `cylμ P lo hi` agree EVERYWHERE on `S`!
    intro x hx
    let x₀ : ℝ := toIocMod hP 0 x.1
    let n : ℤ := toIocDiv hP 0 x.1
    have hx₀ : x₀ ∈ Icc 0 P := by
      have h1 := toIocMod_mem_Ioc hP 0 x.1; rw [zero_add] at h1; exact ⟨h1.1.le, h1.2⟩
    have hmod := toIocMod_add_toIocDiv_zsmul hP 0 x.1; simp only [zsmul_eq_mul] at hmod
    have hf_sh : f x = f (x₀, x.2) := by
      have hper : Function.Periodic (fun t => f (t, x.2)) P := fun t => hf_per t x.2
      have h1 := hper.int_mul n x₀
      rw [hmod] at h1; change f (x.1, x.2) = f (x₀, x.2); exact h1
    have hu0_sh : u0 x = u0 (x₀, x.2) := by
      have hper : Function.Periodic (fun t => u0 (t, x.2)) P := fun t => hu0_per t x.2 ⟨trivial, hx.2⟩
      have h1 := hper.int_mul n x₀
      rw [hmod] at h1; change u0 (x.1, x.2) = u0 (x₀, x.2); exact h1
    change u0 x = f x
    rw [hf_sh, hu0_sh]
    by_contra hne
    have hdiff_pos : 0 < |u0 (x₀, x.2) - f (x₀, x.2)| := abs_pos.2 (sub_ne_zero.2 hne)
    have hcont_sub : ContinuousOn (fun p => u0 p - f p) S := hu0_cont.sub hf_cont
    rw [Metric.continuousOn_iff] at hcont_sub
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_sub (x₀, x.2) ⟨trivial, hx.2⟩ (|u0 (x₀, x.2) - f (x₀, x.2)| / 2) (half_pos hdiff_pos)
    -- Pick a nonempty open sub-rectangle `(a₁, b₁) × (c₁, d₁) ⊆ (Ioc 0 P ×ˢ cylE lo hi) ∩ ball (x₀, x.2) δ`
    have hsub_x : ∃ a₁ b₁ : ℝ, a₁ < b₁ ∧ Ioo a₁ b₁ ⊆ Ioc 0 P ∧ ∀ t ∈ Ioo a₁ b₁, |t - x₀| < δ := by
      by_cases hx0_mid : x₀ ≤ P / 2
      · refine ⟨x₀, x₀ + min (δ / 2) (P / 2), by linarith [lt_min (half_pos hδ_pos) (half_pos hP)],
          fun t ht => ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2, min_le_right (δ / 2) (P / 2)]⟩,
          fun t ht => by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2, min_le_left (δ / 2) (P / 2)]⟩
      · push Not at hx0_mid
        refine ⟨x₀ - min (δ / 2) (P / 2), x₀, by linarith [lt_min (half_pos hδ_pos) (half_pos hP)],
          fun t ht => ⟨by linarith [ht.1, min_le_right (δ / 2) (P / 2)], by linarith [ht.2, hx₀.2]⟩,
          fun t ht => by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1, min_le_left (δ / 2) (P / 2)]⟩
    have hsub_y : ∃ c₁ d₁ : ℝ, c₁ < d₁ ∧ Ioo c₁ d₁ ⊆ cylE lo hi ∧ ∀ s ∈ Ioo c₁ d₁, |s - x.2| < δ := by
      have hband : ∀ α β : ℝ, α < β → Icc α β ⊆ cylE lo hi → x.2 ∈ Icc α β →
          ∃ c₁ d₁ : ℝ, c₁ < d₁ ∧ Ioo c₁ d₁ ⊆ cylE lo hi ∧ ∀ s ∈ Ioo c₁ d₁, |s - x.2| < δ := by
        intro α β hαβ hsub hy
        by_cases hmid : x.2 ≤ (α + β) / 2
        · refine ⟨x.2, x.2 + min (δ / 2) ((β - α) / 2), by linarith [lt_min (half_pos hδ_pos) (show 0 < (β - α) / 2 by linarith)],
            fun s hs => hsub ⟨by linarith [hs.1, hy.1], by linarith [hs.2, min_le_right (δ / 2) ((β - α) / 2)]⟩,
            fun s hs => by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2, min_le_left (δ / 2) ((β - α) / 2)]⟩
        · push Not at hmid
          refine ⟨x.2 - min (δ / 2) ((β - α) / 2), x.2, by linarith [lt_min (half_pos hδ_pos) (show 0 < (β - α) / 2 by linarith)],
            fun s hs => hsub ⟨by linarith [hs.1, min_le_right (δ / 2) ((β - α) / 2)], by linarith [hs.2, hy.2]⟩,
            fun s hs => by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.1, min_le_left (δ / 2) ((β - α) / 2)]⟩
      rcases hx.2 with hneg | hpos
      · exact hband (-hi) (-lo) (by linarith) (fun y hy => Or.inl hy) hneg
      · exact hband lo hi hlt (fun y hy => Or.inr hy) hpos
    obtain ⟨a₁, b₁, hab₁, hsub₁, hdx₁⟩ := hsub_x
    obtain ⟨c₁, d₁, hcd₁, hsub₂, hdy₁⟩ := hsub_y
    have hrect_ne : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo c₁ d₁, u0 p ≠ f p := by
      intro p hp
      have hdist : dist p (x₀, x.2) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hdx₁ p.1 hp.1) (hdy₁ p.2 hp.2)
      have hval := hδ p ⟨trivial, hsub₂ hp.2⟩ hdist
      rw [Real.dist_eq] at hval
      intro heq; rw [heq, sub_self, zero_sub, abs_neg] at hval; linarith
    have hpos_meas : 0 < μ (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁) := by
      dsimp only [μ, cylμ]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub₁,
        Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub₂,
        Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab₁)).ne'
        (ENNReal.ofReal_pos.2 (sub_pos.2 hcd₁)).ne'
    have hzero_meas : μ (Ioo a₁ b₁ ×ˢ Ioo c₁ d₁) = 0 := by
      rw [ae_iff] at hu0_ae_f
      exact measure_mono_null (fun p hp => hrect_ne p hp) hu0_ae_f
    exact hpos_meas.ne' hzero_meas
  -- Step 4: Apply `contDiffOn_of_tendstoUniformlyOn_band` to each band and patch them on `S = S₋ ∪ S₊`!
  let Sneg : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-hi) (-lo)
  let Spos : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc lo hi
  have hS_eq : S = Sneg ∪ Spos := by ext p; simp [S, Sneg, Spos, cylE]
  have hneg_res := contDiffOn_of_tendstoUniformlyOn_band (by linarith : -hi < -lo) (m - 2) un
    (fun n => (hun_cd n).of_le (by simp)) F
    (fun k hk => (hF_lim k hk).mono (fun p hp => ⟨trivial, Or.inl hp.2⟩))
  have hpos_res := contDiffOn_of_tendstoUniformlyOn_band hlt (m - 2) un
    (fun n => (hun_cd n).of_le (by simp)) F
    (fun k hk => (hF_lim k hk).mono (fun p hp => ⟨trivial, Or.inr hp.2⟩))
  -- Patch `ContDiffOn` and `iteratedFDerivWithin` across the separated closed bands `Sneg` and `Spos`!
  have hS_ev_neg : ∀ q ∈ Sneg, (S : Set (ℝ × ℝ)) =ᶠ[𝓝 q] Sneg := by
    intro q hq
    have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
    have hmem : {p : ℝ × ℝ | p.2 < 0} ∈ 𝓝 q := hopen.mem_nhds (show q.2 < 0 by linarith [hq.2.2])
    filter_upwards [hmem] with p hp
    constructor
    · intro hpS
      rcases hpS.2 with h1 | h2
      · exact ⟨trivial, h1⟩
      · exfalso; change p.2 < 0 at hp; linarith [h2.1]
    · intro hpN; exact ⟨trivial, Or.inl hpN.2⟩
  have hS_ev_pos : ∀ q ∈ Spos, (S : Set (ℝ × ℝ)) =ᶠ[𝓝 q] Spos := by
    intro q hq
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hmem : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 q := hopen.mem_nhds (show 0 < q.2 by linarith [hq.2.1])
    filter_upwards [hmem] with p hp
    constructor
    · intro hpS
      rcases hpS.2 with h1 | h2
      · exfalso; change 0 < p.2 at hp; linarith [h1.2]
      · exact ⟨trivial, h2⟩
    · intro hpP; exact ⟨trivial, Or.inr hpP.2⟩
  have hf_cd : ContDiffOn ℝ (m - 2 : ℕ) f S := by
    intro q hq
    have hcongr_f : EqOn f (fun x => F 0 x ![]) S := fun p hp => (hF0_eq_f p hp).symm
    rw [hS_eq] at hq
    rcases hq with hq | hq
    · have h1 := (hneg_res.1 q hq).congr (fun p hp => hcongr_f ⟨trivial, Or.inl hp.2⟩) (hcongr_f ⟨trivial, Or.inl hq.2⟩)
      exact (contDiffWithinAt_congr_set (hS_ev_neg q hq)).2 h1
    · have h1 := (hpos_res.1 q hq).congr (fun p hp => hcongr_f ⟨trivial, Or.inr hp.2⟩) (hcongr_f ⟨trivial, Or.inr hq.2⟩)
      exact (contDiffWithinAt_congr_set (hS_ev_pos q hq)).2 h1
  have hf_deriv_eq : ∀ k ≤ m - 2, ∀ q ∈ S, iteratedFDerivWithin ℝ k f S q = F k q := by
    intro k hk q hq
    have hcongr_f : EqOn f (fun x => F 0 x ![]) S := fun p hp => (hF0_eq_f p hp).symm
    rw [iteratedFDerivWithin_congr hcongr_f hq k]
    rcases hq.2 with hneg | hpos
    · have hq' : q ∈ Sneg := ⟨trivial, hneg⟩
      have heq_set : iteratedFDerivWithin ℝ k (fun x => F 0 x ![]) S q =
          iteratedFDerivWithin ℝ k (fun x => F 0 x ![]) Sneg q := by
        have hopen : IsOpen {p : ℝ × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
        have hU : S ∩ {p : ℝ × ℝ | p.2 < 0} = Sneg ∩ {p : ℝ × ℝ | p.2 < 0} := by
          ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, S, Sneg, cylE, mem_prod, mem_univ, true_and, mem_union]
          exact ⟨fun ⟨h, hl⟩ => ⟨h.elim id (fun h2 => by linarith [h2.1]), hl⟩, fun ⟨h, hl⟩ => ⟨Or.inl h, hl⟩⟩
        have h1 := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (n := k) (f := fun x => F 0 x ![]) (s := S) hopen (show q.2 < 0 by linarith [hneg.2])
        have h2 := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (n := k) (f := fun x => F 0 x ![]) (s := Sneg) hopen (show q.2 < 0 by linarith [hneg.2])
        rw [← h1, hU, h2]
      rw [heq_set, hneg_res.2 k hk q hq']
    · have hq' : q ∈ Spos := ⟨trivial, hpos⟩
      have heq_set : iteratedFDerivWithin ℝ k (fun x => F 0 x ![]) S q =
          iteratedFDerivWithin ℝ k (fun x => F 0 x ![]) Spos q := by
        have hopen : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
        have hU : S ∩ {p : ℝ × ℝ | 0 < p.2} = Spos ∩ {p : ℝ × ℝ | 0 < p.2} := by
          ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, S, Spos, cylE, mem_prod, mem_univ, true_and, mem_union]
          exact ⟨fun ⟨h, hg⟩ => ⟨h.elim (fun h1 => by linarith [h1.2]) id, hg⟩, fun ⟨h, hg⟩ => ⟨Or.inr h, hg⟩⟩
        have h1 := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (n := k) (f := fun x => F 0 x ![]) (s := S) hopen (show 0 < q.2 by linarith [hpos.1])
        have h2 := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (n := k) (f := fun x => F 0 x ![]) (s := Spos) hopen (show 0 < q.2 by linarith [hpos.1])
        rw [← h1, hU, h2]
      rw [heq_set, hpos_res.2 k hk q hq']
  -- Step 5: Quantitative bound `‖iteratedFDerivWithin ℝ k f S q‖ ≤ C_sob * A`
  have hf_bd : ∀ k ≤ m - 2, ∀ q ∈ S, ‖iteratedFDerivWithin ℝ k f S q‖ ≤ C_sob * A := by
    intro k hk q hq
    rw [hf_deriv_eq k hk q hq]
    -- Show `∑ ∫ (dxyAux i j (un n))² → ∑ ∫ (g i j)² ≤ A²` as `n → ∞`!
    have hnorm_tend : Tendsto (fun n => ‖iteratedFDeriv ℝ k (un n) q‖) atTop (𝓝 ‖F k q‖) :=
      ((hF_lim k hk).tendsto_at hq).norm
    have hsum_tend : Tendsto (fun n => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ p, dxyAux i j (un n) p ^ 2 ∂μ) atTop
        (𝓝 (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), ∫ p, g i j p ^ 2 ∂μ)) := by
      refine tendsto_finsetSum fun i hi_mem => tendsto_finsetSum fun j hj_mem => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
      have hj' : j ≤ m - i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj_mem)
      -- Use `L²` norm convergence: `|‖dxy u_n‖_{L²} - ‖g i j‖_{L²}| ≤ ‖dxy u_n - g i j‖_{L²} → 0`
      have hL2_u : ∀ n, MemLp (dxyAux i j (un n)) 2 μ := fun n => by
        let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
        have hcont : Continuous (dxyAux i j (un n)) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e).continuous.comp
            ((hun_cd n).continuous_iteratedFDeriv (by simp))
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
        refine MemLp.of_bound hcont.aestronglyMeasurable (max M 0) ?_
        dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
        have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
          refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
          rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
        exact (hM p hp').trans (le_max_left _ _)
      have hLp_tend : Tendsto (fun n => (hL2_u n).toLp (dxyAux i j (un n))) atTop
          (𝓝 ((hg_mem i hi' j hj').toLp (g i j))) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).div_const ((m : ℝ) + 2)
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
        refine ⟨N₀, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have hnsq : ‖(hL2_u n).toLp (dxyAux i j (un n)) - (hg_mem i hi' j hj').toLp (g i j)‖ ^ 2 =
            ∫ p, (dxyAux i j (un n) p - g i j p) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hL2_u n).toLp _) ((hg_mem i hi' j hj').toLp _),
            (hL2_u n).coeFn_toLp, (hg_mem i hi' j hj').coeFn_toLp] with p h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hle : ‖(hL2_u n).toLp (dxyAux i j (un n)) - (hg_mem i hi' j hj').toLp (g i j)‖ ≤
            (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2) := by
          have hsq_le : ‖(hL2_u n).toLp (dxyAux i j (un n)) - (hg_mem i hi' j hj').toLp (g i j)‖ ^ 2 ≤
              ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by rw [hnsq]; exact hun_err n i hi' j hj'
          have hsr := Real.sqrt_le_sqrt hsq_le
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
        have hlt' := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt'
        exact hle.trans_lt hlt'
      have hsq_eq_u : ∀ n, ‖(hL2_u n).toLp (dxyAux i j (un n))‖ ^ 2 = ∫ p, dxyAux i j (un n) p ^ 2 ∂μ := fun n => by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hL2_u n).coeFn_toLp] with p h1
        rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hsq_eq_g : ‖(hg_mem i hi' j hj').toLp (g i j)‖ ^ 2 = ∫ p, g i j p ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hg_mem i hi' j hj').coeFn_toLp] with p h1
        rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have ht := (hLp_tend.norm).pow 2
      simp_rw [hsq_eq_u, hsq_eq_g] at ht
      exact ht
    have hrhs_tend : Tendsto (fun n => C_sob * √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
        ∫ p, dxyAux i j (un n) p ^ 2 ∂μ)) atTop
        (𝓝 (C_sob * √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), ∫ p, g i j p ^ 2 ∂μ))) :=
      (hsum_tend.sqrt).const_mul C_sob
    have hlim_le := le_of_tendsto_of_tendsto hnorm_tend hrhs_tend
      (Eventually.of_forall fun n => hSob P hP_ge (un n) (hun_cd n) (hun_per n) k hk q hq)
    calc ‖F k q‖
        ≤ C_sob * √(∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), ∫ p, g i j p ^ 2 ∂μ) := hlim_le
      _ ≤ C_sob * √(A ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) hC_sob_pos.le
      _ = C_sob * A := by rw [Real.sqrt_sq hA]
  -- Step 6: A.e. identification of `g i j` with classical `iteratedFDerivWithin ℝ (i + j) f S · e` for `i + j ≤ m - 2`
  have hae_ident : ∀ i j : ℕ, i + j ≤ m - 2 →
      ∀ᵐ q ∂μ, g i j q = iteratedFDerivWithin ℝ (i + j) f S q
        (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1)) := by
    intro i j hij
    let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ e
    have hdu_unif : TendstoUniformlyOn (fun n q => dxyAux i j (un n) q) (fun q => F (i + j) q e) atTop S :=
      ev.uniformContinuous.comp_tendstoUniformlyOn (hF_lim (i + j) hij)
    have hFij_cont : ContinuousOn (fun q => F (i + j) q e) S :=
      hdu_unif.continuousOn ((Eventually.of_forall fun n =>
        (ev.continuous.comp ((hun_cd n).continuous_iteratedFDeriv (by simp))).continuousOn).frequently)
    have hFij_mem : MemLp (fun q => F (i + j) q e) 2 μ := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).exists_bound_of_continuousOn
        (s := Icc 0 P ×ˢ cylE lo hi) (hFij_cont.mono (fun p (hp : p ∈ Icc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩))
      refine MemLp.of_bound ?_ (max M 0) ?_
      · dsimp only [μ]; rw [cylμ_eq_restrict]
        exact (hFij_cont.mono (fun p (hp : p ∈ Ioc 0 P ×ˢ cylE lo hi) => ⟨trivial, hp.2⟩)).aestronglyMeasurable
          (measurableSet_Ioc.prod (cylE_measurableSet lo hi))
      · dsimp only [μ]; rw [cylμ_eq_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
        exact (hM p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩).trans (le_max_left _ _)
    -- Show `g i j =ᵐ[μ] fun q => F (i + j) q e` via `weakDeriv_unique` (testing against `IsTestCyl`)!
    have hae_F : ∀ᵐ q ∂μ, g i j q = F (i + j) q e := by
      refine weakDeriv_unique hP hlo hlt (hg_mem i (by omega) j (by omega)) hFij_mem fun ψ hψ => ?_
      -- Pass `∫ dxyAux i j (un n) * ψ ∂μ → ∫ F(i+j) e * ψ ∂μ` and `∫ dxyAux i j (un n) * ψ → ∫ g i j * ψ`!
      obtain ⟨Mψ, hMψ_nn, hMψ⟩ := hψ.bounded hP hlo hlt
      have ht1 : Tendsto (fun n => ∫ p, dxyAux i j (un n) p * ψ p ∂μ) atTop
          (𝓝 (∫ p, F (i + j) p e * ψ p ∂μ)) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        have hvol := cylμ_univ hP hlo hlt
        set V : ℝ := P * (2 * (hi - lo))
        have hV_pos : 0 < V := by positivity
        let η : ℝ := τ / (2 * V * (Mψ + 1))
        have hη_pos : 0 < η := by positivity
        rw [Metric.tendstoUniformlyOn_iff] at hdu_unif
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hdu_unif η hη_pos)
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hi_u : Integrable (fun p => dxyAux i j (un n) p * ψ p) μ := by
          have hcont : Continuous (fun p => dxyAux i j (un n) p * ψ p) :=
            (ev.continuous.comp ((hun_cd n).continuous_iteratedFDeriv (by simp))).mul hψ.1.continuous
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        have hi_F : Integrable (fun p => F (i + j) p e * ψ p) μ :=
          (hFij_mem.integrable_mul (hψ.memLp_two hP hlo hlt))
        rw [← integral_sub hi_u hi_F]
        have hae : ∀ᵐ p ∂μ, ‖dxyAux i j (un n) p * ψ p - F (i + j) p e * ψ p‖ ≤ η * Mψ := by
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hd := hN₀ n hn p ⟨trivial, hp.2⟩
          rw [Real.dist_eq, abs_sub_comm] at hd
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          exact mul_le_mul hd.le (hMψ p) (abs_nonneg _) hη_pos.le
        calc |∫ p, (dxyAux i j (un n) p * ψ p - F (i + j) p e * ψ p) ∂μ|
            = ‖∫ p, (dxyAux i j (un n) p * ψ p - F (i + j) p e * ψ p) ∂μ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖dxyAux i j (un n) p * ψ p - F (i + j) p e * ψ p‖ ∂μ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _p, η * Mψ ∂μ := integral_mono_ae (hi_u.sub hi_F).norm (integrable_const _) hae
          _ = V * (η * Mψ) := by rw [integral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_ofReal hV_pos.le]
          _ ≤ V * (η * (Mψ + 1)) := by nlinarith
          _ = τ / 2 := by dsimp only [η]; field_simp [hV_pos.ne', show Mψ + 1 ≠ 0 by linarith]
          _ < τ := half_lt_self hτ
      have ht2 : Tendsto (fun n => ∫ p, dxyAux i j (un n) p * ψ p ∂μ) atTop
          (𝓝 (∫ p, g i j p * ψ p ∂μ)) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        have hvol := cylμ_univ hP hlo hlt
        set V : ℝ := P * (2 * (hi - lo))
        have hV_pos : 0 < V := by positivity
        have h0 : Tendsto (fun n : ℕ => √V * Mψ * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2))) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).div_const ((m : ℝ) + 2)).const_mul (√V * Mψ)
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h0 τ hτ
        refine ⟨N₀, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have hi_u : Integrable (fun p => dxyAux i j (un n) p * ψ p) μ := by
          have hcont : Continuous (fun p => dxyAux i j (un n) p * ψ p) :=
            (ev.continuous.comp ((hun_cd n).continuous_iteratedFDeriv (by simp))).mul hψ.1.continuous
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          refine (integrable_const (max M 0)).mono' hcont.aestronglyMeasurable ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        have hi_g : Integrable (fun p => g i j p * ψ p) μ :=
          (hg_mem i (by omega) j (by omega)).integrable_mul (hψ.memLp_two hP hlo hlt)
        rw [← integral_sub hi_u hi_g]
        have hL2_u : MemLp (dxyAux i j (un n)) 2 μ := by
          have hcont : Continuous (dxyAux i j (un n)) :=
            ev.continuous.comp ((hun_cd n).continuous_iteratedFDeriv (by simp))
          obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            (s := Icc 0 P ×ˢ Icc (-hi) hi) hcont.continuousOn
          refine MemLp.of_bound hcont.aestronglyMeasurable (max M 0) ?_
          dsimp only [μ]; rw [cylμ_eq_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with p hp
          have hp' : p ∈ Icc 0 P ×ˢ Icc (-hi) hi := by
            refine ⟨⟨hp.1.1.le, hp.1.2⟩, ?_⟩
            rcases hp.2 with h | h <;> exact ⟨by linarith [h.1, hlo, hlt], by linarith [h.2, hlo, hlt]⟩
          exact (hM p hp').trans (le_max_left _ _)
        have hdiff_m := hL2_u.sub (hg_mem i (by omega) j (by omega))
        have hcs : |∫ p, (dxyAux i j (un n) p - g i j p) * ψ p ∂μ| ≤
            ‖hdiff_m.toLp (dxyAux i j (un n) - g i j)‖ * ‖(hψ.memLp_two hP hlo hlt).toLp ψ‖ := by
          have hinner : ∫ p, (dxyAux i j (un n) p - g i j p) * ψ p ∂μ =
              @inner ℝ _ _ (hdiff_m.toLp (dxyAux i j (un n) - g i j)) ((hψ.memLp_two hP hlo hlt).toLp ψ) := by
            rw [MeasureTheory.L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hdiff_m.coeFn_toLp, (hψ.memLp_two hP hlo hlt).coeFn_toLp] with p h1 h2
            rw [h1, h2, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [hinner]
          exact abs_real_inner_le_norm _ _
        have hn1 : ‖hdiff_m.toLp (dxyAux i j (un n) - g i j)‖ ≤ (1 / 2 : ℝ) ^ n / ((m : ℝ) + 2) := by
          have hsq : ‖hdiff_m.toLp (dxyAux i j (un n) - g i j)‖ ^ 2 =
              ∫ p, (dxyAux i j (un n) p - g i j p) ^ 2 ∂μ := by
            rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hdiff_m.coeFn_toLp] with p h1
            rw [h1, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          have hsq_le : ‖hdiff_m.toLp (dxyAux i j (un n) - g i j)‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) ^ 2 := by
            rw [hsq]; exact hun_err n i (by omega) j (by omega)
          have hsr := Real.sqrt_le_sqrt hsq_le
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
        have hn2 : ‖(hψ.memLp_two hP hlo hlt).toLp ψ‖ ≤ √V * Mψ := by
          have hsq : ‖(hψ.memLp_two hP hlo hlt).toLp ψ‖ ^ 2 ≤ V * Mψ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
            have heq : ∫ p, @inner ℝ _ _ ((hψ.memLp_two hP hlo hlt).toLp ψ p) ((hψ.memLp_two hP hlo hlt).toLp ψ p) ∂μ =
                ∫ p, ψ p ^ 2 ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [(hψ.memLp_two hP hlo hlt).coeFn_toLp] with p h1
              rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            rw [heq]
            have hiψ : Integrable (fun p => ψ p ^ 2) μ :=
              (memLp_two_iff_integrable_sq (hψ.memLp_two hP hlo hlt).aestronglyMeasurable).1 (hψ.memLp_two hP hlo hlt)
            calc ∫ p, ψ p ^ 2 ∂μ ≤ ∫ _p, Mψ ^ 2 ∂μ := integral_mono hiψ (integrable_const _) fun p => by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMψ p) 2
              _ = V * Mψ ^ 2 := by rw [integral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_ofReal hV_pos.le]
          have hsr := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hV_pos.le, Real.sqrt_sq hMψ_nn] at hsr
          exact hsr
        have heq_sub : ∫ p, (dxyAux i j (un n) p * ψ p - g i j p * ψ p) ∂μ =
            ∫ p, (dxyAux i j (un n) p - g i j p) * ψ p ∂μ := by congr 1; ext p; ring
        rw [heq_sub]
        have hlt' := hN₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
        calc |∫ p, (dxyAux i j (un n) p - g i j p) * ψ p ∂μ|
            ≤ ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) * (√V * Mψ) :=
              hcs.trans (mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity))
          _ = √V * Mψ * ((1 / 2 : ℝ) ^ n / ((m : ℝ) + 2)) := by ring
          _ < τ := hlt'
      exact tendsto_nhds_unique ht2 ht1
    dsimp only [μ] at hae_F ⊢; rw [cylμ_eq_restrict] at hae_F ⊢
    filter_upwards [hae_F, ae_restrict_mem (measurableSet_Ioc.prod (cylE_measurableSet lo hi))] with q hq hmem
    rw [hq, hf_deriv_eq (i + j) hij q ⟨trivial, hmem.2⟩]
  exact ⟨hf_cd, hf_bd, hae_ident⟩

end SQG.CylSobolev



