/-
`sqg.tex`, Section 6 (`s:graphs`, lines 1005–1150): the equation for the level sets.

* profiles `b`, `p = -b'`, `φ = √|p|`, the label set `E`;
* the scalar `θ_Z` of a graph, (e:graph);
* the velocity of a graph, the right hand side `𝓕(Z)` of the graph equation (e:graphflow);
* the potential operator `T_Z` (e:Tg) and the linearization (e:variation), Lemma `l:variation`;
* norms on the cylinder `ℝ/(2πN) × E` and the kernel estimates, Lemma `l:kernel`,
  Remark `r:period`, and (e:quasilinear)–(e:quadratic).

Conventions.
* A graph is a function `Z : ℝ × ℝ → ℝ` of `(x, y)`; only its values for `y ∈ E` matter.
* The self-induced velocity is either the cut-off velocity `K_d` of (e:near) or the full
  velocity. On the cylinder the full velocity is *defined* as the limit of `K_d` as `d → ∞`
  (Lemma `l:kernel` says that the two differ by `O(1/d)`); this avoids the divergent constant
  in the potential at horizontal frequency zero. On the square torus the full velocity is given
  by the relation `IsSQGVelocity` of `Sqg/Defs.lean`.
* `‖f‖_{C^m} ≤ C` and `‖f‖_{H^m} ≤ C` are the predicates `CmLe` and `HmLe`. The Sobolev norm on
  the cylinder uses the *unnormalized* measure `dx dy` over one period, as in the paper, and
  weak derivatives defined by duality with test functions.

STATEMENT CHANGES (approved by coordinator #122/#123, per `AGENTS.md` §5.1):
* Added the missing nonnegativity hypothesis `0 ≤ η →` to `kernel_vbound`, `kernel_large_lambda`,
  `quadratic_bounds`, and `quadratic_differences`: because `HmLe` / `HmGraph` squares its radius
  argument inside `ENNReal.ofReal (η ^ 2)`, without `0 ≤ η` a negative `η < 0` would satisfy
  `η ≤ ε` and `HmGraph N P m f η` for arbitrarily large `f` (`‖f‖_{H^m} ≤ |η|`), making the
  smallness hypothesis vacuous.
-/
import Sqg.Strip.Graphs.PotC2
import Sqg.Strip.Graphs.FullTail
import Sqg.Strip.Graphs.KernelTL2
import Sqg.Strip.Graphs.Rescale
import Sqg.Strip.Graphs.SmoothVel
import Sqg.Strip.Graphs.TailDxT
import Sqg.Strip.Graphs.KernelDxT

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG

/-! ### Profiles -/

/-- The data of a shear profile: the unperturbed scalar `b`, the weight `φ = √|p|` where
`p = -b'`, and the endpoints of the interval `E₊ = [lo, hi]` on which `p > 0`. -/
structure Profile where
  b : ℝ → ℝ
  φ : ℝ → ℝ
  lo : ℝ
  hi : ℝ

namespace Profile

variable (P : Profile)

/-- `p = sg φ²` on the labels (`sg = sign y`). -/
def p (y : ℝ) : ℝ := Real.sign y * P.φ y ^ 2

/-- `E₊ = [lo, hi]`. -/
def Eplus : Set ℝ := Icc P.lo P.hi

/-- The set of labels `E = E₊ ∪ E₋`, `E₋ = -E₊`. -/
def E : Set ℝ := {y | P.lo ≤ |y| ∧ |y| ≤ P.hi}

/-- `‖φ‖²` in `L²(E)`. -/
def normSqφ : ℝ := 2 * ∫ y in P.lo..P.hi, P.φ y ^ 2

/-- A profile on the line as in Section 6.1: `b` is a smooth even bump, `p = -b'` is supported
in `E`, positive in the interior of `E₊`, and `φ` is smooth (hence flat at the endpoints).
Normalization: `b = 1` on `[-lo, lo]` and `b = 0` outside `(-hi, hi)`. -/
structure IsStrip : Prop where
  lo_pos : 0 < P.lo
  lo_lt_hi : P.lo < P.hi
  b_smooth : ContDiff ℝ ∞ P.b
  φ_smooth : ContDiff ℝ ∞ P.φ
  φ_even : ∀ y, P.φ (-y) = P.φ y
  φ_pos : ∀ y ∈ Ioo P.lo P.hi, 0 < P.φ y
  φ_zero : ∀ y, 0 ≤ y → y ∉ Ioo P.lo P.hi → P.φ y = 0
  b_deriv : ∀ y, deriv P.b y = -P.p y
  b_top : ∀ y, P.hi ≤ y → P.b y = 0
  b_zero : P.b 0 = 1

/-- A profile on the circle `ℝ / 2πℤ` as in Sections 6.1 and 7.5: `b` is smooth, even and
`2π`-periodic of mean zero, `p = -b'` is odd, positive in the interior of `E₊ = [lo, hi] ⊂ (0, π)`
and zero on the rest of `[0, π]`. -/
structure IsTorus : Prop where
  lo_pos : 0 < P.lo
  lo_lt_hi : P.lo < P.hi
  hi_lt_pi : P.hi < π
  b_smooth : ContDiff ℝ ∞ P.b
  φ_smooth : ContDiff ℝ ∞ P.φ
  φ_even : ∀ y, P.φ (-y) = P.φ y
  φ_periodic : ∀ y, P.φ (y + 2 * π) = P.φ y
  φ_pos : ∀ y ∈ Ioo P.lo P.hi, 0 < P.φ y
  φ_zero : ∀ y ∈ Icc 0 π, y ∉ Ioo P.lo P.hi → P.φ y = 0
  b_deriv : ∀ y, deriv P.b y = -(Real.sign (sin y) * P.φ y ^ 2)
  b_mean : ∫ y in (-π)..π, P.b y = 0

end Profile

/-! ### The scalar of a graph, (e:graph) -/

/-- The scalar `θ_Z` defined by `θ_Z(x, y + Z(x,y)) = b(y)` for `y ∈ E`, with the gaps filled
with the corresponding constants: `θ_Z(x, Y) = b(y*)` where `y*` is the largest label whose
image is below `Y`, and `θ_Z = b(-hi) = b(hi)` below the image of `E`.
This is the scalar of the paper whenever `y ↦ y + Z(x, y)` is increasing on `E`. -/
def graphScalar (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if ∃ y ∈ P.E, y + Z (q.1, y) ≤ q.2 then P.b (sSup {y | y ∈ P.E ∧ y + Z (q.1, y) ≤ q.2})
  else P.b P.hi

/-- The scalar of a graph on the square torus: the same formula for the vertical variable
reduced to `(-π, π]`. -/
def graphScalarT (P : Profile) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphScalar P Z (q.1, toIocMod Real.two_pi_pos (-π) q.2)

/-- The scalar of a graph in the variables `(X, Y) = (x / λ, Y)`. -/
def physScalar (P : Profile) (lam : ℝ) (Z : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  graphScalar P Z (lam * z.1, z.2)

/-- A graph is admissible when `y ↦ y + Z(x, y)` is increasing on the label set, with room:
`|Z| ≤ lo/2` and `Z` is `1/2`-Lipschitz in `y` on each of the two intervals. -/
structure GraphOK (P : Profile) (Z : ℝ × ℝ → ℝ) : Prop where
  small : ∀ x, ∀ y ∈ P.E, |Z (x, y)| ≤ P.lo / 2
  lip : ∀ x, ∀ y ∈ P.E, ∀ y' ∈ P.E, 0 < y * y' → |Z (x, y) - Z (x, y')| ≤ |y - y'| / 2

/-- `Z(-x, -y) = -Z(x, y)`: odd under simultaneous reflection. -/
def OddGraph (Z : ℝ × ℝ → ℝ) : Prop := ∀ q : ℝ × ℝ, Z (-q) = -Z q

/-- `f` has period `2πN` in the horizontal variable. -/
def PerX {α : Type*} (N : ℝ) (f : ℝ × ℝ → α) : Prop := ∀ q : ℝ × ℝ, f (q.1 + 2 * π * N, q.2) = f q

/-- Basic properties of a strip profile `b` and `E`. -/
private lemma Profile.E_subset_union (P : Profile) :
    P.E ⊆ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
  intro y hy
  change P.lo ≤ |y| ∧ |y| ≤ P.hi at hy
  rcases le_total 0 y with h | h
  · right
    rw [abs_of_nonneg h] at hy
    exact hy
  · left
    rw [abs_of_nonpos h] at hy
    exact ⟨by linarith, by linarith⟩

private lemma Profile.Icc_pos_subset_E (P : Profile) (hlo : 0 < P.lo) :
    Icc P.lo P.hi ⊆ P.E := by
  intro y hy
  have hpos : 0 ≤ y := by linarith [hy.1]
  simpa [Profile.E, abs_of_nonneg hpos] using hy

private lemma Profile.Icc_neg_subset_E (P : Profile) (hlo : 0 < P.lo) :
    Icc (-P.hi) (-P.lo) ⊆ P.E := by
  intro y hy
  have hneg : y ≤ 0 := by linarith [hy.2]
  refine ⟨?_, ?_⟩ <;> rw [abs_of_nonpos hneg] <;> linarith [hy.1, hy.2]

private lemma Profile.p_neg (P : Profile) (heven : ∀ y, P.φ (-y) = P.φ y) (y : ℝ) :
    P.p (-y) = -P.p y := by
  simp [Profile.p, Real.sign_neg, heven]

private lemma Profile.IsStrip.b_hasDerivAt {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    HasDerivAt P.b (-P.p y) y := by
  rw [← hP.b_deriv y]
  exact (hP.b_smooth.differentiable (by simp) y).hasDerivAt

private lemma Profile.IsStrip.b_even {P : Profile} (hP : P.IsStrip) (y : ℝ) : P.b (-y) = P.b y := by
  let g : ℝ → ℝ := fun t => P.b (-t) - P.b t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => P.b (-s)) (-P.p (-t) * (-1)) t :=
      (hP.b_hasDerivAt (-t)).comp t (hasDerivAt_neg t)
    have h2 := hP.b_hasDerivAt t
    have h0 : -P.p (-t) * (-1) - (-P.p t) = 0 := by
      rw [P.p_neg hP.φ_even]; ring
    convert h1.sub h2 using 1
    exact h0.symm
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) y 0
  have h0 : g 0 = 0 := by simp [g]
  linarith [hconst, h0]

private lemma Profile.IsStrip.φ_eq_zero_of_abs {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (hy : |y| ∉ Ioo P.lo P.hi) : P.φ y = 0 := by
  have h1 : P.φ |y| = 0 := hP.φ_zero |y| (abs_nonneg y) hy
  rcases le_total 0 y with h | h
  · rwa [abs_of_nonneg h] at h1
  · rw [abs_of_nonpos h, hP.φ_even] at h1; exact h1

private lemma Profile.IsStrip.p_eq_zero_of_abs {P : Profile} (hP : P.IsStrip) {y : ℝ}
    (hy : |y| ∉ Ioo P.lo P.hi) : P.p y = 0 := by
  simp [Profile.p, hP.φ_eq_zero_of_abs hy]

private lemma Profile.IsStrip.b_eq_one {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : |y| ≤ P.lo) :
    P.b y = 1 := by
  have hcont : Continuous (fun t => -P.p t) := by
    have : (fun t => -P.p t) = deriv P.b := funext fun t => (hP.b_deriv t).symm
    rw [this]
    exact hP.b_smooth.continuous_deriv (by simp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P.b) (f' := fun t => -P.p t) (a := 0) (b := y)
    (fun t _ => hP.b_hasDerivAt t) (hcont.intervalIntegrable 0 y)
  have hzero : ∫ t in (0 : ℝ)..y, -P.p t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
      intervalIntegral.integral_zero]
    have htabs : |t| ≤ P.lo := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; linarith [(abs_le.1 hy).2]
      · rw [abs_of_nonpos h2]; linarith [(abs_le.1 hy).1]
    have hnot : |t| ∉ Ioo P.lo P.hi := fun h => not_lt.2 htabs h.1
    simp [hP.p_eq_zero_of_abs hnot]
  rw [hzero, hP.b_zero] at hint
  linarith

private lemma Profile.IsStrip.b_eq_zero {P : Profile} (hP : P.IsStrip) {y : ℝ} (hy : P.hi ≤ |y|) :
    P.b y = 0 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy; exact hP.b_top y hy
  · rw [abs_of_nonpos h] at hy; rw [← hP.b_even, hP.b_top (-y) hy]

private lemma Profile.IsStrip.b_range {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    0 ≤ P.b y ∧ P.b y ≤ 1 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 0 ≤ P.b t ∧ P.b t ≤ 1 by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · rw [← hP.b_even]; exact h (-y) (by linarith)
  intro t ht
  rcases le_total P.hi t with hhi | hhi
  · rw [hP.b_top t hhi]; norm_num
  · have hcont : Continuous (fun s => -P.p s) := by
      have : (fun s => -P.p s) = deriv P.b := funext fun s => (hP.b_deriv s).symm
      rw [this]; exact hP.b_smooth.continuous_deriv (by simp)
    have hp_nonneg : ∀ s, 0 ≤ s → 0 ≤ P.p s := by
      intro s hs
      rcases eq_or_lt_of_le hs with rfl | hpos
      · simp [Profile.p]
      · simp [Profile.p, Real.sign_of_pos hpos]; positivity
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := P.b) (f' := fun s => -P.p s) (a := 0) (b := t)
      (fun s _ => hP.b_hasDerivAt s) (hcont.intervalIntegrable 0 t)
    have hle1 : ∫ s in (0 : ℝ)..t, -P.p s ≤ 0 := by
      have : 0 ≤ ∫ s in (0 : ℝ)..t, P.p s :=
        intervalIntegral.integral_nonneg ht (fun s hs => hp_nonneg s hs.1)
      rw [intervalIntegral.integral_neg]; linarith
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := P.b) (f' := fun s => -P.p s) (a := t) (b := P.hi)
      (fun s _ => hP.b_hasDerivAt s) (hcont.intervalIntegrable t P.hi)
    have hle2 : ∫ s in t..P.hi, -P.p s ≤ 0 := by
      have : 0 ≤ ∫ s in t..P.hi, P.p s :=
        intervalIntegral.integral_nonneg hhi (fun s hs => hp_nonneg s (by linarith [hs.1]))
      rw [intervalIntegral.integral_neg]; linarith
    rw [hP.b_zero] at h1
    rw [hP.b_top P.hi le_rfl] at h2
    exact ⟨by linarith, by linarith⟩

private lemma Profile.IsTorus.b_hasDerivAt {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    HasDerivAt P.b (-(Real.sign (sin y) * P.φ y ^ 2)) y := by
  rw [← hP.b_deriv y]
  exact (hP.b_smooth.differentiable (by simp) y).hasDerivAt

private lemma Profile.IsTorus.b_even {P : Profile} (hP : P.IsTorus) (y : ℝ) : P.b (-y) = P.b y := by
  let g : ℝ → ℝ := fun t => P.b (-t) - P.b t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => P.b (-s)) (-(Real.sign (sin (-t)) * P.φ (-t) ^ 2) * (-1)) t :=
      (hP.b_hasDerivAt (-t)).comp t (hasDerivAt_neg t)
    have h2 := hP.b_hasDerivAt t
    have h0 : -(Real.sign (sin (-t)) * P.φ (-t) ^ 2) * (-1) -
        (-(Real.sign (sin t) * P.φ t ^ 2)) = 0 := by
      rw [Real.sin_neg, Real.sign_neg, hP.φ_even]; ring
    convert h1.sub h2 using 1
    exact h0.symm
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) y 0
  have h0 : g 0 = 0 := by simp [g]
  linarith [hconst, h0]

private lemma Profile.IsTorus.b_periodic {P : Profile} (hP : P.IsTorus) (y : ℝ) :
    P.b (y + 2 * π) = P.b y := by
  let f' : ℝ → ℝ := fun t => -(Real.sign (sin t) * P.φ t ^ 2)
  have hf'_cont : Continuous f' := by
    have : f' = deriv P.b := funext fun t => (hP.b_deriv t).symm
    rw [this]; exact hP.b_smooth.continuous_deriv (by simp)
  have hf'_per : Function.Periodic f' (2 * π) := by
    intro t
    simp [f', Real.sin_add_two_pi, hP.φ_periodic]
  have hf'_odd : ∀ t, f' (-t) = -f' t := by
    intro t
    simp [f', Real.sin_neg, Real.sign_neg, hP.φ_even]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := P.b) (f' := f') (a := y) (b := y + 2 * π)
    (fun t _ => hP.b_hasDerivAt t) (hf'_cont.intervalIntegrable y (y + 2 * π))
  have h2 : ∫ t in y..(y + 2 * π), f' t = ∫ t in (-π)..π, f' t := by
    have ha := hf'_per.intervalIntegral_add_eq y (-π)
    have hpi : -π + 2 * π = π := by ring
    rwa [hpi] at ha
  have h3 : ∫ t in (-π)..π, f' t = 0 := by
    have hsub := intervalIntegral.integral_comp_neg (a := -π) (b := π) f'
    simp only [neg_neg] at hsub
    have hneg : ∫ t in (-π)..π, f' (-t) = -∫ t in (-π)..π, f' t := by
      simp_rw [hf'_odd, intervalIntegral.integral_neg]
    rw [hneg] at hsub
    linarith
  rw [h2, h3] at h1
  linarith

private lemma Profile.IsTorus.b_deriv_endpoints {P : Profile} (hP : P.IsTorus) :
    deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
    deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
  have hφlo : P.φ P.lo = 0 :=
    hP.φ_zero P.lo ⟨hP.lo_pos.le, (hP.lo_lt_hi.trans hP.hi_lt_pi).le⟩ (fun h => lt_irrefl _ h.1)
  have hφhi : P.φ P.hi = 0 :=
    hP.φ_zero P.hi ⟨(hP.lo_pos.trans hP.lo_lt_hi).le, hP.hi_lt_pi.le⟩ (fun h => lt_irrefl _ h.2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hP.b_deriv, hP.φ_even, hφlo, hφhi]

private lemma GraphOK.mono_pos {P : Profile} {Z : ℝ × ℝ → ℝ} (hlo : 0 < P.lo) (hZ : GraphOK P Z)
    (x : ℝ) {y y' : ℝ} (hy : y ∈ Icc P.lo P.hi) (hy' : y' ∈ Icc P.lo P.hi) (hle : y ≤ y') :
    (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y)) := by
  have hprod : 0 < y * y' := mul_pos (lt_of_lt_of_le hlo hy.1) (lt_of_lt_of_le hlo hy'.1)
  have hlip := hZ.lip x y (P.Icc_pos_subset_E hlo hy) y' (P.Icc_pos_subset_E hlo hy') hprod
  rw [abs_of_nonpos (by linarith : y - y' ≤ 0)] at hlip
  linarith [(abs_le.1 hlip).1, (abs_le.1 hlip).2]

private lemma GraphOK.mono_neg {P : Profile} {Z : ℝ × ℝ → ℝ} (hlo : 0 < P.lo) (hZ : GraphOK P Z)
    (x : ℝ) {y y' : ℝ} (hy : y ∈ Icc (-P.hi) (-P.lo)) (hy' : y' ∈ Icc (-P.hi) (-P.lo))
    (hle : y ≤ y') :
    (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y)) := by
  have hprod : 0 < y * y' := mul_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith [hy'.2])
  have hlip := hZ.lip x y (P.Icc_neg_subset_E hlo hy) y' (P.Icc_neg_subset_E hlo hy') hprod
  rw [abs_of_nonpos (by linarith : y - y' ≤ 0)] at hlip
  linarith [(abs_le.1 hlip).1, (abs_le.1 hlip).2]

private lemma GraphOK.continuousOn_pos {P : Profile} {Z : ℝ × ℝ → ℝ} (hlo : 0 < P.lo)
    (hZ : GraphOK P Z) (x : ℝ) :
    ContinuousOn (fun y => y + Z (x, y)) (Icc P.lo P.hi) := by
  refine continuous_id.continuousOn.add ?_
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨2 * ε, by linarith, fun y' hy' hdist => ?_⟩
  have hprod : 0 < y' * y := mul_pos (lt_of_lt_of_le hlo hy'.1) (lt_of_lt_of_le hlo hy.1)
  have hlip := hZ.lip x y' (P.Icc_pos_subset_E hlo hy') y (P.Icc_pos_subset_E hlo hy) hprod
  rw [Real.dist_eq] at hdist ⊢
  linarith

private lemma GraphOK.continuousOn_neg {P : Profile} {Z : ℝ × ℝ → ℝ} (hlo : 0 < P.lo)
    (hZ : GraphOK P Z) (x : ℝ) :
    ContinuousOn (fun y => y + Z (x, y)) (Icc (-P.hi) (-P.lo)) := by
  refine continuous_id.continuousOn.add ?_
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨2 * ε, by linarith, fun y' hy' hdist => ?_⟩
  have hprod : 0 < y' * y := mul_pos_of_neg_of_neg (by linarith [hy'.2]) (by linarith [hy.2])
  have hlip := hZ.lip x y' (P.Icc_neg_subset_E hlo hy') y (P.Icc_neg_subset_E hlo hy) hprod
  rw [Real.dist_eq] at hdist ⊢
  linarith

private lemma graphScalar_eq_of_isClampInv_neg {P : Profile} {Z : ℝ × ℝ → ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi) (hbeven : ∀ y, P.b (-y) = P.b y)
    (hZ : GraphOK P Z) {x Y c : ℝ} (hY : Y < P.lo / 2)
    (hc : ClampInv.IsClampInv (fun p : ℝ × ℝ => p.2 + Z (p.1, p.2)) (-P.hi) (-P.lo) x Y c) :
    graphScalar P Z (x, Y) = P.b c := by
  let S : Set ℝ := {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}
  have hS_sub : S ⊆ Icc (-P.hi) (-P.lo) := by
    intro y hy
    rcases P.E_subset_union hy.1 with hneg | hpos
    · exact hneg
    · have hsm := hZ.small x y hy.1
      have : P.lo / 2 ≤ y + Z (x, y) := by linarith [(abs_le.1 hsm).1, hpos.1]
      linarith [hy.2]
  obtain ⟨hcI, hceq | ⟨rfl, hclt⟩ | ⟨rfl, hcgt⟩⟩ := hc
  · have hcS : c ∈ S := ⟨P.Icc_neg_subset_E hlo hcI, hceq.ge⟩
    have hgr : IsGreatest S c := ⟨hcS, fun y hy => by
      by_contra hlt'
      push Not at hlt'
      have hmono := hZ.mono_neg hlo x hcI (hS_sub hy) hlt'.le
      linarith [hy.2]⟩
    have hex : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨c, hcS⟩
    simp only [graphScalar, hex, ↓reduceIte]
    rw [show {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = S from rfl, hgr.csSup_eq]
  · have hno : ¬ ∃ y ∈ P.E, y + Z (x, y) ≤ Y := by
      rintro ⟨y, hyE, hyY⟩
      have hyI := hS_sub ⟨hyE, hyY⟩
      have hmono := hZ.mono_neg hlo x ⟨le_rfl, by linarith⟩ hyI hyI.1
      simp only at hclt
      linarith [hyI.1]
    simp only [graphScalar, hno, ↓reduceIte]
    exact (hbeven P.hi).symm
  · have hmem : -P.lo ∈ S := ⟨P.Icc_neg_subset_E hlo ⟨by linarith, le_rfl⟩, hcgt.le⟩
    have hgr : IsGreatest S (-P.lo) := ⟨hmem, fun y hy => (hS_sub hy).2⟩
    have hex : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨-P.lo, hmem⟩
    simp only [graphScalar, hex, ↓reduceIte]
    rw [show {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = S from rfl, hgr.csSup_eq]

private lemma graphScalar_eq_of_isClampInv_pos {P : Profile} {Z : ℝ × ℝ → ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi) (hbeven : ∀ y, P.b (-y) = P.b y)
    (hZ : GraphOK P Z) {x Y c : ℝ} (hY : -P.lo / 2 < Y)
    (hc : ClampInv.IsClampInv (fun p : ℝ × ℝ => p.2 + Z (p.1, p.2)) P.lo P.hi x Y c) :
    graphScalar P Z (x, Y) = P.b c := by
  let S : Set ℝ := {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y}
  have hneglo_mem : -P.lo ∈ S := by
    refine ⟨P.Icc_neg_subset_E hlo ⟨by linarith, le_rfl⟩, ?_⟩
    have hsm := hZ.small x (-P.lo) (P.Icc_neg_subset_E hlo ⟨by linarith, le_rfl⟩)
    linarith [(abs_le.1 hsm).2]
  have hex : ∃ y ∈ P.E, y + Z (x, y) ≤ Y := ⟨-P.lo, hneglo_mem⟩
  simp only [graphScalar, hex, ↓reduceIte]
  rw [show {y | y ∈ P.E ∧ y + Z (x, y) ≤ Y} = S from rfl]
  obtain ⟨hcI, hceq | ⟨rfl, hclt⟩ | ⟨rfl, hcgt⟩⟩ := hc
  · have hcS : c ∈ S := ⟨P.Icc_pos_subset_E hlo hcI, hceq.ge⟩
    have hgr : IsGreatest S c := ⟨hcS, fun y hy => by
      rcases P.E_subset_union hy.1 with hneg | hpos
      · linarith [hneg.2, hcI.1]
      · by_contra hlt'
        push Not at hlt'
        have hmono := hZ.mono_pos hlo x hcI hpos hlt'.le
        linarith [hy.2]⟩
    rw [hgr.csSup_eq]
  · have hgr : IsGreatest S (-P.lo) := ⟨hneglo_mem, fun y hy => by
      rcases P.E_subset_union hy.1 with hneg | hpos
      · exact hneg.2
      · have hmono := hZ.mono_pos hlo x ⟨le_rfl, hlt.le⟩ hpos hpos.1
        simp only at hclt
        linarith [hy.2, hpos.1]⟩
    rw [hgr.csSup_eq, hbeven]
  · have hmem : P.hi ∈ S := ⟨P.Icc_pos_subset_E hlo ⟨hlt.le, le_rfl⟩, hcgt.le⟩
    have hgr : IsGreatest S P.hi := ⟨hmem, fun y hy => by
      rcases P.E_subset_union hy.1 with hneg | hpos
      · linarith [hneg.2]
      · exact hpos.2⟩
    rw [hgr.csSup_eq]

/-- The flat graph gives back the shear. -/
theorem graphScalar_flat (P : Profile) (hP : P.IsStrip) (q : ℝ × ℝ) :
    graphScalar P (fun _ => 0) q = P.b q.2 := by
  have hZ : GraphOK P (fun _ => 0) := by
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ => ?_⟩
    · simp; linarith [hP.lo_pos]
    · simp; positivity
  rcases le_total 0 q.2 with hq | hq
  · have hY : -P.lo / 2 < q.2 := by linarith [hP.lo_pos]
    obtain ⟨c, hc⟩ := ClampInv.exists_isClampInv
      (G := fun p : ℝ × ℝ => p.2 + (0 : ℝ)) hP.lo_lt_hi.le
      (hZ.continuousOn_pos hP.lo_pos q.1) q.2
    rw [graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
    obtain ⟨hcI, hceq | ⟨rfl, hclt⟩ | ⟨rfl, hcgt⟩⟩ := hc
    · simp only [add_zero] at hceq; rw [hceq]
    · simp only [add_zero] at hclt
      rw [hP.b_eq_one (by rw [abs_of_pos hP.lo_pos]),
        hP.b_eq_one (by rw [abs_of_nonneg hq]; linarith)]
    · simp only [add_zero] at hcgt
      rw [hP.b_top P.hi le_rfl, hP.b_top q.2 hcgt.le]
  · have hY : q.2 < P.lo / 2 := by linarith [hP.lo_pos]
    obtain ⟨c, hc⟩ := ClampInv.exists_isClampInv
      (G := fun p : ℝ × ℝ => p.2 + (0 : ℝ)) (by linarith [hP.lo_lt_hi] : -P.hi ≤ -P.lo)
      (hZ.continuousOn_neg hP.lo_pos q.1) q.2
    rw [graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
    obtain ⟨hcI, hceq | ⟨rfl, hclt⟩ | ⟨rfl, hcgt⟩⟩ := hc
    · simp only [add_zero] at hceq; rw [hceq]
    · simp only [add_zero] at hclt
      rw [hP.b_eq_zero (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]),
        hP.b_eq_zero (by rw [abs_of_nonpos hq]; linarith)]
    · simp only [add_zero] at hcgt
      rw [hP.b_eq_one (by rw [abs_neg, abs_of_pos hP.lo_pos]),
        hP.b_eq_one (by rw [abs_of_nonpos hq]; linarith)]

/-- The scalar of a graph which is odd under simultaneous reflection is centrally even
(line 1023). -/
theorem graphScalar_even (P : Profile) (hP : P.IsStrip) (Z : ℝ × ℝ → ℝ) (hZ : GraphOK P Z)
    (hodd : OddGraph Z) (q : ℝ × ℝ) : graphScalar P Z (-q) = graphScalar P Z q := by
  suffices h : ∀ p : ℝ × ℝ, 0 ≤ p.2 → graphScalar P Z (-p) = graphScalar P Z p by
    rcases le_total 0 q.2 with hq | hq
    · exact h q hq
    · have := h (-q) (by simp; linarith)
      simpa using this.symm
  intro p hp
  obtain ⟨c, hc⟩ := ClampInv.exists_isClampInv
    (G := fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) hP.lo_lt_hi.le
    (hZ.continuousOn_pos hP.lo_pos p.1) p.2
  have hcneg : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) (-P.hi) (-P.lo)
      (-p.1) (-p.2) (-c) := by
    obtain ⟨hcI, hceq | ⟨rfl, hclt⟩ | ⟨rfl, hcgt⟩⟩ := hc
    · refine ⟨⟨by linarith [hcI.2], by linarith [hcI.1]⟩, Or.inl ?_⟩
      have ho := hodd (p.1, c)
      simp only [Prod.neg_mk] at ho
      linarith
    · refine ⟨⟨by linarith [hP.lo_lt_hi], le_rfl⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      have ho := hodd (p.1, P.lo)
      simp only [Prod.neg_mk] at ho
      linarith
    · refine ⟨⟨le_rfl, by linarith [hP.lo_lt_hi]⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
      have ho := hodd (p.1, P.hi)
      simp only [Prod.neg_mk] at ho
      linarith
  have h1 := graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even hZ
    (by linarith [hP.lo_pos]) hc
  have h2 := graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even hZ
    (by linarith [hP.lo_pos]) hcneg
  show graphScalar P Z (-p.1, -p.2) = graphScalar P Z (p.1, p.2)
  rw [h1, h2, hP.b_even]

/-- The values of the scalar: `0 ≤ θ_Z ≤ 1`, `θ_Z = 1` for `|Y| ≤ lo/2` and `θ_Z = 0` for
`|Y| ≥ hi + lo/2`. -/
theorem graphScalar_range (P : Profile) (hP : P.IsStrip) (Z : ℝ × ℝ → ℝ) (hZ : GraphOK P Z)
    (q : ℝ × ℝ) :
    (0 ≤ graphScalar P Z q ∧ graphScalar P Z q ≤ 1) ∧
    (|q.2| ≤ P.lo / 2 → graphScalar P Z q = 1) ∧
    (P.hi + P.lo / 2 ≤ |q.2| → graphScalar P Z q = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold graphScalar
    split_ifs <;> exact hP.b_range _
  · intro hq
    have hsm_lo := hZ.small q.1 P.lo (P.Icc_pos_subset_E hP.lo_pos ⟨le_rfl, hP.lo_lt_hi.le⟩)
    have hsm_neglo := hZ.small q.1 (-P.lo)
      (P.Icc_neg_subset_E hP.lo_pos ⟨by linarith [hP.lo_lt_hi], le_rfl⟩)
    rcases le_total 0 q.2 with h0 | h0
    · have hY : -P.lo / 2 < q.2 := by linarith [hP.lo_pos]
      have hle : q.2 ≤ P.lo + Z (q.1, P.lo) := by
        linarith [(abs_le.1 hq).2, (abs_le.1 hsm_lo).1]
      have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) P.lo P.hi q.1 q.2 P.lo := by
        refine ⟨⟨le_rfl, hP.lo_lt_hi.le⟩, ?_⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl heq
        · exact Or.inr (Or.inl ⟨rfl, hlt⟩)
      rw [graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
      exact hP.b_eq_one (by rw [abs_of_pos hP.lo_pos])
    · have hY : q.2 < P.lo / 2 := by linarith [hP.lo_pos]
      have hge : -P.lo + Z (q.1, -P.lo) ≤ q.2 := by
        linarith [(abs_le.1 hq).1, (abs_le.1 hsm_neglo).2]
      have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) (-P.hi) (-P.lo)
          q.1 q.2 (-P.lo) := by
        refine ⟨⟨by linarith [hP.lo_lt_hi], le_rfl⟩, ?_⟩
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨rfl, hlt⟩)
      rw [graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
      exact hP.b_eq_one (by rw [abs_neg, abs_of_pos hP.lo_pos])
  · intro hq
    have hsm_hi := hZ.small q.1 P.hi (P.Icc_pos_subset_E hP.lo_pos ⟨hP.lo_lt_hi.le, le_rfl⟩)
    have hsm_neghi := hZ.small q.1 (-P.hi)
      (P.Icc_neg_subset_E hP.lo_pos ⟨le_rfl, by linarith [hP.lo_lt_hi]⟩)
    rcases le_total 0 q.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hq
      have hY : -P.lo / 2 < q.2 := by linarith [hP.lo_pos, hP.lo_lt_hi]
      have hge : P.hi + Z (q.1, P.hi) ≤ q.2 := by linarith [(abs_le.1 hsm_hi).2]
      have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) P.lo P.hi q.1 q.2 P.hi := by
        refine ⟨⟨hP.lo_lt_hi.le, le_rfl⟩, ?_⟩
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inl heq.symm
        · exact Or.inr (Or.inr ⟨rfl, hlt⟩)
      rw [graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
      exact hP.b_top P.hi le_rfl
    · rw [abs_of_nonpos h0] at hq
      have hY : q.2 < P.lo / 2 := by linarith [hP.lo_pos, hP.lo_lt_hi]
      have hle : q.2 ≤ -P.hi + Z (q.1, -P.hi) := by linarith [(abs_le.1 hsm_neghi).1]
      have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) (-P.hi) (-P.lo)
          q.1 q.2 (-P.hi) := by
        refine ⟨⟨le_rfl, by linarith [hP.lo_lt_hi]⟩, ?_⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl heq
        · exact Or.inr (Or.inl ⟨rfl, hlt⟩)
      rw [graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even hZ hY hc]
      exact hP.b_eq_zero (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)])

/-! ### Norms -/

/-- `‖f‖_{C^m(ℝ × E)} ≤ C`. -/
def CmLe (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop :=
  ContDiffOn ℝ m f (univ ×ˢ P.E) ∧
  ∀ i ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖ ≤ C

/-- `C^m` bound for a pair of functions on `ℝ × E`. -/
def CmLe2 (P : Profile) (m : ℕ) (F : ℝ × ℝ → ℝ × ℝ) (C : ℝ) : Prop :=
  CmLe P m (fun q => (F q).1) C ∧ CmLe P m (fun q => (F q).2) C

/-- `‖Φ‖_{C^m(ℝ²)} ≤ C` for a prescribed field. -/
def FieldCmLe (m : ℕ) (Φ : ℝ × ℝ → ℝ × ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ m Φ ∧ ∀ i ≤ m, ∀ q, ‖iteratedFDeriv ℝ i Φ q‖ ≤ C

/-- The unnormalized measure `dx dy` on one period of the cylinder `ℝ/(2πN) × E`. -/
def cylMeasure (N : ℝ) (P : Profile) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)

/-- Test functions on the cylinder: smooth, periodic in `x`, and vanishing for `y` near the
boundary of `E` and outside `E`. -/
def IsTest (N : ℝ) (P : Profile) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ PerX N ψ ∧
  ∃ δ > 0, ∀ q : ℝ × ℝ, (|q.2| ≤ P.lo + δ ∨ P.hi - δ ≤ |q.2|) → ψ q = 0

/-- The mixed partial derivative `∂_x^i ∂_y^j ψ`. -/
def dxy (i j : ℕ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  iteratedFDeriv ℝ (i + j) ψ q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))

/-- The `L²` norm over one period of the weak derivative `∂_x^i ∂_y^j f`, as an extended real
number (it is `∞` when the weak derivative is not square integrable). -/
def weakL2 (N : ℝ) (P : Profile) (i j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1},
    ENNReal.ofReal |∫ q, f q * dxy i j ψ.1 q ∂(cylMeasure N P)|

/-- The square of the Sobolev norm: the sum over `i + j ≤ m`, `j ≤ J`, of the squares of the
`L²` norms of `∂_x^i ∂_y^j f`. The usual `H^m` norm is `J = m`; `J = 0` is `H^m_x L²_y`. -/
def hmSq (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min J (m - i) + 1), weakL2 N P i j f ^ 2

/-- `f` is integrable over one period and its derivatives of total order at most `m`, with at
most `J` vertical derivatives, have `L²` norm (over one period, unnormalized) at most `C`. -/
def HmLeJ (N : ℝ) (P : Profile) (m J : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop :=
  Integrable f (cylMeasure N P) ∧ hmSq N P m J f ≤ ENNReal.ofReal (C ^ 2)

/-- `‖f‖_{H^m} ≤ C` on the cylinder `ℝ/(2πN) × E`, with the unnormalized measure. -/
def HmLe (N : ℝ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop := HmLeJ N P m m f C

/-- `H^m` bound for a pair of functions. -/
def HmLe2 (N : ℝ) (P : Profile) (m : ℕ) (F : ℝ × ℝ → ℝ × ℝ) (C : ℝ) : Prop :=
  HmLe N P m (fun q => (F q).1) C ∧ HmLe N P m (fun q => (F q).2) C

/-- A graph of class `H^m` on the cylinder of period `2πN`, with its `C¹` representative:
`f` is periodic, `C¹` on `ℝ × E`, and `‖f‖_{H^m} ≤ C`. (For `m ≥ 4` every element of `H^m` has
such a representative.) -/
structure HmGraph (N : ℝ) (P : Profile) (m : ℕ) (f : ℝ × ℝ → ℝ) (C : ℝ) : Prop where
  per : PerX N f
  c1 : ContDiffOn ℝ 1 f (univ ×ˢ P.E)
  bound : HmLe N P m f C

/-! ### Velocities and the graph equation -/

/-- The full velocity of a bounded scalar on the plane which is constant outside a horizontal
strip: the limit of the cut-off velocities `K_d` as `d → ∞`. -/
def fullVel (ϱ : GevreyBump) (θ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  limUnder atTop (fun d : ℝ => Kd ϱ d θ z)

/-- The self-induced velocity operator: `some d` is the cut-off velocity `K_d`, `none` is the
full velocity. -/
def selfVel (ϱ : GevreyBump) : Option ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ × ℝ
  | some d, θ => Kd ϱ d θ
  | none, θ => fullVel ϱ θ

/-- The velocity `𝒱(Z)` produced by `θ_Z`, in the variables `(X, Y)`, evaluated on the graph,
that is at `(x/λ, y + Z(x, y))`. -/
def graphVel (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ) (Z : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ × ℝ :=
  selfVel ϱ k (physScalar P lam Z) (q.1 / lam, q.2 + Z q)

/-- The horizontal velocity `A_Z` on the graph for a given self-induced velocity field `u` in
the variables `(X, Y)`: `u₁ + B̂ Y + Φ₁` at `Y = y + Z`. -/
def graphA (lam Bhat : ℝ) (Φ u : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (u (q.1 / lam, q.2 + Z q)).1 + Bhat * (q.2 + Z q) + (Φ (q.1, q.2 + Z q)).1

/-- The vertical velocity `C_Z` on the graph. -/
def graphC (lam : ℝ) (Φ u : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (u (q.1 / lam, q.2 + Z q)).2 + (Φ (q.1, q.2 + Z q)).2

/-- The right hand side `C_Z - λ A_Z Z_x` of (e:graphflow) for a given self-induced velocity
field `u` in the variables `(X, Y)`, the shear `(B̂ Y, 0)` and the prescribed field `Φ(x, Y)`. -/
def graphRHS (lam Bhat : ℝ) (Φ u : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphC lam Φ u Z q - lam * graphA lam Bhat Φ u Z q * deriv (fun x => Z (x, q.2)) q.1

/-- The right hand side `𝓕(Z)` of the graph equation (e:graphflow) on the cylinder, with the
velocity operator `k`, the shear `B̂` and the prescribed field `Φ`. -/
def graphF (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphRHS lam Bhat Φ (selfVel ϱ k (physScalar P lam Z)) Z q

/-- The horizontal velocity `A_Z` on the graph, on the cylinder. -/
def graphAZ (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphA lam Bhat Φ (selfVel ϱ k (physScalar P lam Z)) Z q

/-- `Z` solves the graph equation (e:graphflow) on the cylinder for `s ∈ I`, classically:
`∂_s Z = 𝓕(Z)` at every label, where the time derivative is taken within `I`. The coefficients
`λ, B̂, Φ` depend on `s`. -/
def IsGraphSol (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (I : Set ℝ) (lam Bhat : ℝ → ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ s ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
    HasDerivWithinAt (fun σ => Z σ q) (graphF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) q) I s

/-- `Z` solves the graph equation on the square torus (`λ = N = 1`, no shear) for `s ∈ I`, with
the full velocity `u(s) = 𝒰 θ_{Z(s)}` and the prescribed field `Φ`. -/
def IsGraphSolT (P : Profile) (I : Set ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ s ∈ I, IsSQGVelocity (graphScalarT P (Z s)) (u s) ∧
    ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q) (graphRHS 1 0 (Φ s) (u s) (Z s) q) I s

private lemma clampInv_L_pde_eq
    (G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ)) (b' : ℝ → ℝ) (c : (ℝ × ℝ) × ℝ → ℝ)
    (s x Y v₁ v₂ : ℝ)
    (hGs : b' (c ((s, x), Y)) ≠ 0 →
      G' ((s, x), c ((s, x), Y)) ((1, 0), 0) =
        v₂ - v₁ * G' ((s, x), c ((s, x), Y)) ((0, 1), 0)) :
    let slice : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    ClampInv.L G' b' c ((s, x), Y) ((1, 0), 0) =
      -((ClampInv.L G' b' c ((s, x), Y)).comp slice (v₁, v₂)) := by
  intro slice
  set c₀ := c ((s, x), Y)
  set D := G' ((s, x), c₀)
  by_cases hb0 : b' c₀ = 0
  · simp [ClampInv.L, c₀, hb0]
  · have hD0v : D ((0, v₁), 0) = v₁ * D ((0, 1), 0) := by
      have hsmul : (((0 : ℝ), v₁), (0 : ℝ)) = v₁ • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by
        ext <;> simp
      rw [hsmul, map_smul, smul_eq_mul]
    simp only [ClampInv.L, slice, ContinuousLinearMap.comp_apply, smul_apply,
      sub_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply,
      zero_apply, smul_eq_mul]
    change (b' c₀ / D ((0, 0), 1)) * (0 - D ((1, 0), 0)) =
      -((b' c₀ / D ((0, 0), 1)) * (v₂ - D ((0, v₁), 0)))
    rw [hGs hb0, hD0v]
    ring

private lemma clampInv_band_Gs {P : Profile} {α β s₁ s₂ : ℝ}
    (hsub : Icc α β ⊆ P.E) (hs : s₁ < s₂)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ))
    (hG : ∀ p ∈ (Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ Icc α β,
      HasFDerivWithinAt (fun p : (ℝ × ℝ) × ℝ => p.2 + Z p.1.1 (p.1.2, p.2))
        (G' p) ((Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ Icc α β) p)
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s)
    {s x Y c₀ : ℝ} (hs' : s ∈ Icc s₁ s₂) (hcI : c₀ ∈ Icc α β) (hYeq : Y = c₀ + Z s (x, c₀)) :
    G' ((s, x), c₀) ((1, 0), 0) =
      (v s (x, Y)).2 - (v s (x, Y)).1 * G' ((s, x), c₀) ((0, 1), 0) := by
  have hp₀ : ((s, x), c₀) ∈ (Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ Icc α β := ⟨⟨hs', trivial⟩, hcI⟩
  have hGx : G' ((s, x), c₀) ((0, 1), 0) = deriv (fun ξ => Z s (ξ, c₀)) x := by
    have hpx : HasDerivWithinAt (fun ξ : ℝ => ((s, ξ), c₀)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ))
        univ x :=
      ((hasDerivWithinAt_const x _ s).prodMk (hasDerivWithinAt_id x _)).prodMk
        (hasDerivWithinAt_const x _ c₀)
    have hm : MapsTo (fun ξ : ℝ => ((s, ξ), c₀)) univ
        ((Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ Icc α β) :=
      fun _ _ => ⟨⟨hs', trivial⟩, hcI⟩
    have h1 : HasDerivAt (fun ξ : ℝ => c₀ + Z s (ξ, c₀)) (G' ((s, x), c₀) ((0, 1), 0)) x := by
      have := (hG _ hp₀).comp_hasDerivWithinAt x hpx hm
      rwa [hasDerivWithinAt_univ] at this
    have h2 : HasDerivAt (fun ξ : ℝ => Z s (ξ, c₀)) (G' ((s, x), c₀) ((0, 1), 0)) x := by
      simpa only [add_sub_cancel_left] using h1.sub_const c₀
    exact h2.deriv.symm
  have hps : HasDerivWithinAt (fun σ : ℝ => ((σ, x), c₀)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ))
      (Icc s₁ s₂) s :=
    ((hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ x)).prodMk
      (hasDerivWithinAt_const s _ c₀)
  have hm : MapsTo (fun σ : ℝ => ((σ, x), c₀)) (Icc s₁ s₂)
      ((Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ Icc α β) :=
    fun σ hσ => ⟨⟨hσ, trivial⟩, hcI⟩
  have h1 := (hG ((s, x), c₀) hp₀).comp_hasDerivWithinAt s hps hm
  have h2 : HasDerivWithinAt (fun σ : ℝ => Z σ (x, c₀))
      (G' ((s, x), c₀) ((1, 0), 0)) (Icc s₁ s₂) s := by
    simpa only [Function.comp_apply, add_sub_cancel_left] using h1.sub_const c₀
  have h3 := heq s hs' (x, c₀) (hsub hcI)
  have hu := uniqueDiffOn_Icc hs s hs'
  have huniq : G' ((s, x), c₀) ((1, 0), 0) =
      (v s (x, c₀ + Z s (x, c₀))).2 -
        (v s (x, c₀ + Z s (x, c₀))).1 * deriv (fun ξ => Z s (ξ, c₀)) x := by
    rw [← h2.derivWithin hu, h3.derivWithin hu]
  rw [huniq, ← hYeq, hGx]

private lemma clampInv_band_pde {P : Profile} {α β s₁ s₂ : ℝ}
    (hsub : Icc α β ⊆ P.E) (hs : s₁ < s₂)
    (hb'α : deriv P.b α = 0) (hb'β : deriv P.b β = 0)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ))
    (hH : ClampInv.Hyp (Icc s₁ s₂ ×ˢ (univ : Set ℝ)) α β
      (fun p => p.2 + Z p.1.1 (p.1.2, p.2)) G' P.b (deriv P.b))
    (c : (ℝ × ℝ) × ℝ → ℝ)
    (hc : ∀ a ∈ (Icc s₁ s₂ ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      ClampInv.IsClampInv (fun p => p.2 + Z p.1.1 (p.1.2, p.2)) α β a.1 a.2 (c a))
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s)
    {s : ℝ} (hs' : s ∈ Icc s₁ s₂) (z : ℝ × ℝ) :
    HasDerivWithinAt (fun σ => P.b (c ((σ, z.1), z.2)))
      (-(fderiv ℝ (fun q : ℝ × ℝ => P.b (c ((s, q.1), q.2))) z (v s z))) (Icc s₁ s₂) s := by
  let W : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ (univ : Set ℝ)
  let a₀ : (ℝ × ℝ) × ℝ := ((s, z.1), z.2)
  have ha₀ : a₀ ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨hs', trivial⟩, trivial⟩
  have hf := hH.hasFDerivWithinAt hc ha₀
  have htime : HasDerivWithinAt (fun σ => P.b (c ((σ, z.1), z.2)))
      (ClampInv.L G' (deriv P.b) c a₀ ((1, 0), 0)) (Icc s₁ s₂) s := by
    have hpath : HasDerivWithinAt (fun σ : ℝ => ((σ, z.1), z.2))
        (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) (Icc s₁ s₂) s :=
      ((hasDerivWithinAt_id s (Icc s₁ s₂)).prodMk (hasDerivWithinAt_const s _ z.1)).prodMk
        (hasDerivWithinAt_const s _ z.2)
    have hm : MapsTo (fun σ : ℝ => ((σ, z.1), z.2)) (Icc s₁ s₂) (W ×ˢ (univ : Set ℝ)) :=
      fun σ hσ => ⟨⟨hσ, trivial⟩, trivial⟩
    exact hf.comp_hasDerivWithinAt s hpath hm
  let slice : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hspace : HasFDerivAt (fun q : ℝ × ℝ => P.b (c ((s, q.1), q.2)))
      ((ClampInv.L G' (deriv P.b) c a₀).comp slice) z := by
    have hmap : HasFDerivWithinAt (fun q : ℝ × ℝ => ((s, q.1), q.2)) slice univ z :=
      (((hasFDerivAt_const s z).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd).hasFDerivWithinAt
    have hm : MapsTo (fun q : ℝ × ℝ => ((s, q.1), q.2)) univ (W ×ˢ (univ : Set ℝ)) :=
      fun _ _ => ⟨⟨hs', trivial⟩, trivial⟩
    have hcomp := hf.comp z hmap hm
    rwa [hasFDerivWithinAt_univ] at hcomp
  rw [hspace.fderiv]
  suffices hval : ClampInv.L G' (deriv P.b) c a₀ ((1, 0), 0) =
      -((ClampInv.L G' (deriv P.b) c a₀).comp slice (v s z)) by
    rwa [hval] at htime
  refine clampInv_L_pde_eq G' (deriv P.b) c s z.1 z.2 (v s z).1 (v s z).2 ?_
  intro hb0
  have hc₀ := hc a₀ ha₀
  have hYeq : z.2 = c a₀ + Z s (z.1, c a₀) := by
    obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc₀.2
    · exact h
    · exact absurd (h ▸ hb'α) hb0
    · exact absurd (h ▸ hb'β) hb0
  exact clampInv_band_Gs hsub hs v Z G' hH.hG heq hs' hc₀.1 hYeq

private lemma clampInv_band_reg_and_pde {P : Profile} {α β s₁ s₂ : ℝ}
    (hαβ : α < β) (hsub : Icc α β ⊆ P.E) (hs : s₁ < s₂)
    (hb : ContDiff ℝ ∞ P.b) (hb'α : deriv P.b α = 0) (hb'β : deriv P.b β = 0)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)))
    (hmono : ∀ s ∈ Icc s₁ s₂, ∀ x, ∀ y ∈ Icc α β, ∀ y' ∈ Icc α β, y ≤ y' →
      (y' - y) / 2 ≤ (y' + Z s (x, y')) - (y + Z s (x, y)))
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s) :
    ∃ c : (ℝ × ℝ) × ℝ → ℝ,
      (∀ s ∈ Icc s₁ s₂, ∀ x Y,
        ClampInv.IsClampInv (fun p : ℝ × ℝ => p.2 + Z s (p.1, p.2)) α β x Y (c ((s, x), Y))) ∧
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => P.b (c ((a.1, a.2.1), a.2.2))) (Icc s₁ s₂ ×ˢ univ) ∧
      (∀ s ∈ Icc s₁ s₂, ∀ z : ℝ × ℝ,
        HasDerivWithinAt (fun σ => P.b (c ((σ, z.1), z.2)))
          (-(fderiv ℝ (fun q : ℝ × ℝ => P.b (c ((s, q.1), q.2))) z (v s z))) (Icc s₁ s₂) s) := by
  let W : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ (univ : Set ℝ)
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + Z p.1.1 (p.1.2, p.2)
  let G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) := fderivWithin ℝ G (W ×ˢ Icc α β)
  have hW_uniq : UniqueDiffOn ℝ W := (uniqueDiffOn_Icc hs).prod uniqueDiffOn_univ
  have hDom_uniq : UniqueDiffOn ℝ (W ×ˢ Icc α β) := hW_uniq.prod (uniqueDiffOn_Icc hαβ)
  have hG_cd : ContDiffOn ℝ 1 G (W ×ˢ Icc α β) := by
    have hre : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.1.2, p.2))) :=
      (contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ => (p.1.1, (p.1.2, p.2)))
        (W ×ˢ Icc α β) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)) :=
      fun p hp => ⟨hp.1.1, ⟨trivial, hsub hp.2⟩⟩
    exact contDiff_snd.contDiffOn.add (hreg.comp hre.contDiffOn hmaps)
  have hH : ClampInv.Hyp W α β G G' P.b (deriv P.b) :=
    { lt := hαβ
      hG := fun p hp => (hG_cd.differentiableOn (by simp) p hp).hasFDerivWithinAt
      hG' := hG_cd.continuousOn_fderivWithin hDom_uniq (by simp)
      mono := fun w hw y hy y' hy' hle => hmono w.1 hw.1 w.2 y hy y' hy' hle
      hb := fun y => (hb.differentiable (by simp) y).hasDerivAt
      hb' := hb.continuous_deriv (by simp)
      b'α := hb'α
      b'β := hb'β }
  obtain ⟨c, hc⟩ := hH.exists_c
  refine ⟨c, ?_, ?_, ?_⟩
  · intro s hs' x Y
    exact hc ((s, x), Y) ⟨⟨hs', trivial⟩, trivial⟩
  · have hcd := hH.contDiffOn hc (hW_uniq.prod uniqueDiffOn_univ)
    have hre : ContDiff ℝ 1 (fun a : ℝ × (ℝ × ℝ) => ((a.1, a.2.1), a.2.2)) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
    exact hcd.comp hre.contDiffOn (fun a ha => ⟨⟨ha.1, trivial⟩, trivial⟩)
  · intro s hs' z
    exact clampInv_band_pde hsub hs hb'α hb'β v Z G' hH c hc heq hs' z

private lemma scalar_of_graph_core {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    (hb : ContDiff ℝ ∞ P.b) (hbeven : ∀ y, P.b (-y) = P.b y)
    (hb' : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
      deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0)
    (s₁ s₂ : ℝ) (hs : s₁ < s₂) (v : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)))
    (hok : ∀ s ∈ Icc s₁ s₂, GraphOK P (Z s))
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Z a.1) a.2) (Icc s₁ s₂ ×ˢ univ) ∧
    ∀ s ∈ Icc s₁ s₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => graphScalar P (Z σ) z)
        (-(fderiv ℝ (graphScalar P (Z s)) z (v s z))) (Icc s₁ s₂) s := by
  obtain ⟨cpos, hcpos, hcd_pos, hpde_pos⟩ := clampInv_band_reg_and_pde
    hlt (P.Icc_pos_subset_E hlo) hs hb hb'.1 hb'.2.1 v Z hreg
    (fun s hs' x y hy y' hy' hle => (hok s hs').mono_pos hlo x hy hy' hle) heq
  obtain ⟨cneg, hcneg, hcd_neg, hpde_neg⟩ := clampInv_band_reg_and_pde
    (by linarith : -P.hi < -P.lo) (P.Icc_neg_subset_E hlo) hs hb hb'.2.2.2 hb'.2.2.1 v Z hreg
    (fun s hs' x y hy y' hy' hle => (hok s hs').mono_neg hlo x hy hy' hle) heq
  have hpos_eq : ∀ s ∈ Icc s₁ s₂, ∀ x Y, -P.lo / 2 < Y →
      graphScalar P (Z s) (x, Y) = P.b (cpos ((s, x), Y)) :=
    fun s hs' x Y hY =>
      graphScalar_eq_of_isClampInv_pos hlo hlt hbeven (hok s hs') hY (hcpos s hs' x Y)
  have hneg_eq : ∀ s ∈ Icc s₁ s₂, ∀ x Y, Y < P.lo / 2 →
      graphScalar P (Z s) (x, Y) = P.b (cneg ((s, x), Y)) :=
    fun s hs' x Y hY =>
      graphScalar_eq_of_isClampInv_neg hlo hlt hbeven (hok s hs') hY (hcneg s hs' x Y)
  constructor
  · intro a ha
    rcases le_total 0 a.2.2 with h0 | h0
    · have hopen : IsOpen {p : ℝ × (ℝ × ℝ) | -P.lo / 2 < p.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      have hmem : a ∈ {p : ℝ × (ℝ × ℝ) | -P.lo / 2 < p.2.2} := by
        show -P.lo / 2 < a.2.2; linarith
      refine (hcd_pos a ha).congr_of_eventuallyEq ?_ (hpos_eq a.1 ha.1 a.2.1 a.2.2 (by linarith))
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with p hp hpa
      exact hpos_eq p.1 hpa.1 p.2.1 p.2.2 hp
    · have hopen : IsOpen {p : ℝ × (ℝ × ℝ) | p.2.2 < P.lo / 2} :=
        isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
      have hmem : a ∈ {p : ℝ × (ℝ × ℝ) | p.2.2 < P.lo / 2} := by
        show a.2.2 < P.lo / 2; linarith
      refine (hcd_neg a ha).congr_of_eventuallyEq ?_ (hneg_eq a.1 ha.1 a.2.1 a.2.2 (by linarith))
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with p hp hpa
      exact hneg_eq p.1 hpa.1 p.2.1 p.2.2 hp
  · intro s hs' z
    rcases le_total 0 z.2 with h0 | h0
    · have hY : -P.lo / 2 < z.2 := by linarith
      have hfderiv_eq : fderiv ℝ (graphScalar P (Z s)) z =
          fderiv ℝ (fun q : ℝ × ℝ => P.b (cpos ((s, q.1), q.2))) z := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        have hopen : IsOpen {q : ℝ × ℝ | -P.lo / 2 < q.2} :=
          isOpen_lt continuous_const continuous_snd
        filter_upwards [hopen.mem_nhds hY] with q hq
        exact hpos_eq s hs' q.1 q.2 hq
      rw [hfderiv_eq]
      refine (hpde_pos s hs' z).congr (fun σ hσ => hpos_eq σ hσ z.1 z.2 hY)
        (hpos_eq s hs' z.1 z.2 hY)
    · have hY : z.2 < P.lo / 2 := by linarith
      have hfderiv_eq : fderiv ℝ (graphScalar P (Z s)) z =
          fderiv ℝ (fun q : ℝ × ℝ => P.b (cneg ((s, q.1), q.2))) z := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        have hopen : IsOpen {q : ℝ × ℝ | q.2 < P.lo / 2} :=
          isOpen_lt continuous_snd continuous_const
        filter_upwards [hopen.mem_nhds hY] with q hq
        exact hneg_eq s hs' q.1 q.2 hq
      rw [hfderiv_eq]
      refine (hpde_neg s hs' z).congr (fun σ hσ => hneg_eq σ hσ z.1 z.2 hY)
        (hneg_eq s hs' z.1 z.2 hY)

/-- **The scalar of a solution of the graph equation is transported** (lines 1033–1042).
Let `v(s, x, Y)` be any velocity field in the variables `(x, Y)` and suppose that the graph `Z`,
of class `C¹` in `(s, x, y)` and admissible, satisfies `Z_s + v₁ Z_x = v₂` on the graph for
`s ∈ [s₁, s₂]`. Then `θ_Z` is `C¹` in `(s, x, Y)` and `∂_s θ_Z + v · ∇θ_Z = 0` everywhere.
(In the constant regions the equation holds trivially, also at the endpoints of `E` because
`p` is flat there.) -/
theorem scalar_of_graph (P : Profile) (hP : P.IsStrip) (s₁ s₂ : ℝ) (hs : s₁ < s₂)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)))
    (hok : ∀ s ∈ Icc s₁ s₂, GraphOK P (Z s))
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalar P (Z a.1) a.2) (Icc s₁ s₂ ×ˢ univ) ∧
    ∀ s ∈ Icc s₁ s₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => graphScalar P (Z σ) z)
        (-(fderiv ℝ (graphScalar P (Z s)) z (v s z))) (Icc s₁ s₂) s := by
  have hb' : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
      deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]
      simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]
      simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]
      simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]
      simp
  exact scalar_of_graph_core hP.lo_pos hP.lo_lt_hi hP.b_smooth hP.b_even hb' s₁ s₂ hs v Z hreg hok heq

private lemma graphScalar_eq_b_hi_of_abs_gt {P : Profile} {Z : ℝ × ℝ → ℝ}
    (hlo : 0 < P.lo) (hlt : P.lo < P.hi) (hbeven : ∀ y, P.b (-y) = P.b y)
    (hZ : GraphOK P Z) {M : ℝ} (hM : ∀ x, ∀ y ∈ P.E, |Z (x, y)| ≤ M) (hMnonneg : 0 ≤ M)
    {q : ℝ × ℝ} (hq : P.hi + M < |q.2|) :
    graphScalar P Z q = P.b P.hi := by
  rcases le_total 0 q.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hq
    have hY : -P.lo / 2 < q.2 := by linarith
    have hsm := hM q.1 P.hi (P.Icc_pos_subset_E hlo ⟨hlt.le, le_rfl⟩)
    have hgt : P.hi + Z (q.1, P.hi) < q.2 := by linarith [(abs_le.1 hsm).2]
    have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) P.lo P.hi q.1 q.2 P.hi :=
      ⟨⟨hlt.le, le_rfl⟩, Or.inr (Or.inr ⟨rfl, hgt⟩)⟩
    exact graphScalar_eq_of_isClampInv_pos hlo hlt hbeven hZ hY hc
  · rw [abs_of_nonpos h0] at hq
    have hY : q.2 < P.lo / 2 := by linarith
    have hsm := hM q.1 (-P.hi) (P.Icc_neg_subset_E hlo ⟨le_rfl, by linarith⟩)
    have hlt' : q.2 < -P.hi + Z (q.1, -P.hi) := by linarith [(abs_le.1 hsm).1]
    have hc : ClampInv.IsClampInv (fun a : ℝ × ℝ => a.2 + Z (a.1, a.2)) (-P.hi) (-P.lo)
        q.1 q.2 (-P.hi) :=
      ⟨⟨le_rfl, by linarith⟩, Or.inr (Or.inl ⟨rfl, hlt'⟩)⟩
    rw [graphScalar_eq_of_isClampInv_neg hlo hlt hbeven hZ hY hc, hbeven]

/-- The same statement on the square torus (line 1042: "The same identities hold for the first
strip"). -/
theorem scalar_of_graph_torus (P : Profile) (hP : P.IsTorus) (s₁ s₂ : ℝ) (hs : s₁ < s₂)
    (v : ℝ → ℝ × ℝ → ℝ × ℝ) (hv : ∀ s ∈ Icc s₁ s₂, Periodic2 (v s)) (Z : ℝ → ℝ × ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s₁ s₂ ×ˢ (univ ×ˢ P.E)))
    (hper : ∀ s ∈ Icc s₁ s₂, PerX 1 (Z s))
    (hok : ∀ s ∈ Icc s₁ s₂, GraphOK P (Z s) ∧ ∀ x, ∀ y ∈ P.E, |Z s (x, y)| ≤ (π - P.hi) / 2)
    (heq : ∀ s ∈ Icc s₁ s₂, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ q)
        ((v s (q.1, q.2 + Z s q)).2 -
          (v s (q.1, q.2 + Z s q)).1 * deriv (fun x => Z s (x, q.2)) q.1) (Icc s₁ s₂) s) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => graphScalarT P (Z a.1) a.2) (Icc s₁ s₂ ×ˢ univ) ∧
    (∀ s ∈ Icc s₁ s₂, Periodic2 (graphScalarT P (Z s))) ∧
    ∀ s ∈ Icc s₁ s₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => graphScalarT P (Z σ) z)
        (-(fderiv ℝ (graphScalarT P (Z s)) z (v s z))) (Icc s₁ s₂) s := by
  obtain ⟨hcd_strip, hpde_strip⟩ := scalar_of_graph_core hP.lo_pos hP.lo_lt_hi hP.b_smooth
    hP.b_even hP.b_deriv_endpoints s₁ s₂ hs v Z hreg (fun s hs' => (hok s hs').1) heq
  have hper_scalar : ∀ s ∈ Icc s₁ s₂, Periodic2 (graphScalarT P (Z s)) := by
    intro s hs' x y
    constructor
    · classical
      have hZx : ∀ t, Z s (x + 2 * π, t) = Z s (x, t) := fun t => by
        simpa [PerX] using hper s hs' (x, t)
      simp only [graphScalarT, graphScalar]
      exact if_congr (by simp_rw [hZx]) (by simp_rw [hZx]) rfl
    · simp only [graphScalarT, toIocMod_add_right]
  have hv_shift : ∀ s ∈ Icc s₁ s₂, ∀ (x y : ℝ) (k : ℤ),
      v s (x, y - k * (2 * π)) = v s (x, y) := by
    intro s hs' x y k
    have hper2 : Function.Periodic (fun t => v s (x, t)) (2 * π) := fun t => (hv s hs' x t).2
    have := hper2.int_mul (-k) y
    simpa [sub_eq_add_neg] using this
  have htwo_pi : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hmod_cases : ∀ y : ℝ,
      (∃ k : ℤ, ∀ᶠ y' in 𝓝 y, toIocMod htwo_pi (-π) y' = y' - k * (2 * π)) ∨
      (∀ᶠ y' in 𝓝 y, (P.hi + π) / 2 < |toIocMod htwo_pi (-π) y'|) := by
    intro y
    set r := toIocMod htwo_pi (-π) y
    have hr_mem : r ∈ Ioc (-π) (-π + 2 * π) := toIocMod_mem_Ioc htwo_pi (-π) y
    have hpi_eq : -π + 2 * π = π := by ring
    rw [hpi_eq] at hr_mem
    rcases lt_or_eq_of_le hr_mem.2 with hr_lt | hr_eq
    · left
      let k : ℤ := toIocDiv htwo_pi (-π) y
      refine ⟨k, ?_⟩
      have hsub : r = y - k * (2 * π) := by
        have hadd := toIocMod_add_toIocDiv_zsmul htwo_pi (-π) y
        rw [zsmul_eq_mul] at hadd
        linarith
      have hopen : IsOpen {y' : ℝ | -π < y' - k * (2 * π) ∧ y' - k * (2 * π) < π} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
          (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
      have hmem : y ∈ {y' : ℝ | -π < y' - k * (2 * π) ∧ y' - k * (2 * π) < π} := by
        show -π < y - k * (2 * π) ∧ y - k * (2 * π) < π
        rw [← hsub]; exact ⟨hr_mem.1, hr_lt⟩
      filter_upwards [hopen.mem_nhds hmem] with y' hy'
      have hy'_Ioc : y' - k * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
        rw [hpi_eq]; exact ⟨hy'.1, hy'.2.le⟩
      have h1 := (toIocMod_eq_self htwo_pi).2 hy'_Ioc
      have h2 : y' = (y' - k * (2 * π)) + k • (2 * π) := by simp [zsmul_eq_mul]
      conv_lhs => rw [h2, toIocMod_add_zsmul]
      exact h1
    · right
      let δ : ℝ := (π - P.hi) / 4
      have hδ : 0 < δ := by dsimp only [δ]; linarith [hP.hi_lt_pi]
      let k : ℤ := toIocDiv htwo_pi (-π) y
      have hsub : π = y - k * (2 * π) := by
        have hadd := toIocMod_add_toIocDiv_zsmul htwo_pi (-π) y
        rw [zsmul_eq_mul] at hadd
        linarith [hr_eq, hadd]
      filter_upwards [Metric.ball_mem_nhds y hδ] with y' hy'
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      have hy'_lo : -(π - P.hi) / 4 < y' - y := by
        have := (abs_lt.1 hy').1; dsimp only [δ] at this; linarith
      have hy'_hi : y' - y < (π - P.hi) / 4 := by
        have := (abs_lt.1 hy').2; dsimp only [δ] at this; linarith
      rcases le_or_gt y' y with hle | hgt
      · have hIoc : y' - k * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
          rw [hpi_eq]
          refine ⟨by linarith [hP.hi_lt_pi, hP.lo_pos, hP.lo_lt_hi], by linarith⟩
        have hmod : toIocMod htwo_pi (-π) y' = y' - k * (2 * π) := by
          have h2 : y' = (y' - k * (2 * π)) + k • (2 * π) := by simp [zsmul_eq_mul]
          conv_lhs => rw [h2, toIocMod_add_zsmul]
          exact (toIocMod_eq_self htwo_pi).2 hIoc
        rw [hmod, abs_of_pos (by linarith [hP.hi_lt_pi, hP.lo_pos, hP.lo_lt_hi])]
        linarith [hP.hi_lt_pi]
      · have hIoc : y' - (k + 1 : ℤ) * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
          rw [hpi_eq]
          push_cast
          refine ⟨by linarith, by linarith [hP.hi_lt_pi, hP.lo_pos, hP.lo_lt_hi]⟩
        have hmod : toIocMod htwo_pi (-π) y' = y' - (k + 1 : ℤ) * (2 * π) := by
          have h2 : y' = (y' - (k + 1 : ℤ) * (2 * π)) + (k + 1 : ℤ) • (2 * π) := by
            simp [zsmul_eq_mul]
          conv_lhs => rw [h2, toIocMod_add_zsmul]
          exact (toIocMod_eq_self htwo_pi).2 hIoc
        rw [hmod]
        push_cast
        rw [abs_of_neg (by linarith [hP.hi_lt_pi, hP.lo_pos, hP.lo_lt_hi])]
        linarith [hP.hi_lt_pi]
  refine ⟨?_, hper_scalar, ?_⟩
  · intro a ha
    rcases hmod_cases a.2.2 with ⟨k, hev⟩ | hev
    · let shift : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1, (p.2.1, p.2.2 - k * (2 * π)))
      have hshift_cd : ContDiff ℝ 1 shift :=
        contDiff_fst.prodMk
          ((contDiff_fst.comp contDiff_snd).prodMk
            ((contDiff_snd.comp contDiff_snd).sub contDiff_const))
      have hm_shift : MapsTo shift (Icc s₁ s₂ ×ˢ univ) (Icc s₁ s₂ ×ˢ univ) :=
        fun p hp => ⟨hp.1, trivial⟩
      have hcomp := (hcd_strip (shift a) ⟨ha.1, trivial⟩).comp a hshift_cd.contDiffWithinAt
        hm_shift
      have hev_a : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝[Icc s₁ s₂ ×ˢ univ] a,
          graphScalarT P (Z p.1) p.2 = graphScalar P (Z (shift p).1) (shift p).2 := by
        have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) :=
          continuous_snd.comp continuous_snd
        filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hev)] with p hp
        change toIocMod htwo_pi (-π) p.2.2 = p.2.2 - k * (2 * π) at hp
        simp only [graphScalarT, shift, hp]
      exact hcomp.congr_of_eventuallyEq hev_a (hev_a.self_of_nhdsWithin ha)
    · have hev_a : ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝[Icc s₁ s₂ ×ˢ univ] a,
          graphScalarT P (Z p.1) p.2 = P.b P.hi := by
        have hcont : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) :=
          continuous_snd.comp continuous_snd
        filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hev),
          self_mem_nhdsWithin] with p hp hpa
        change (P.hi + π) / 2 < |toIocMod htwo_pi (-π) p.2.2| at hp
        refine graphScalar_eq_b_hi_of_abs_gt hP.lo_pos hP.lo_lt_hi hP.b_even
          (hok p.1 hpa.1).1 (hok p.1 hpa.1).2 (by linarith [hP.hi_lt_pi]) ?_
        show P.hi + (π - P.hi) / 2 < |toIocMod htwo_pi (-π) p.2.2|
        linarith
      exact contDiffWithinAt_const.congr_of_eventuallyEq hev_a (hev_a.self_of_nhdsWithin ha)
  · intro s hs' z
    rcases hmod_cases z.2 with ⟨k, hev⟩ | hev
    · let z' : ℝ × ℝ := (z.1, z.2 - k * (2 * π))
      have hz_eq : ∀ σ, graphScalarT P (Z σ) z = graphScalar P (Z σ) z' := fun σ => by
        simp only [graphScalarT, z', hev.self_of_nhds]
      have hfderiv_eq : fderiv ℝ (graphScalarT P (Z s)) z =
          fderiv ℝ (graphScalar P (Z s)) z' := by
        have hev_z : (graphScalarT P (Z s)) =ᶠ[𝓝 z]
            fun q : ℝ × ℝ => graphScalar P (Z s) (q.1, q.2 - k * (2 * π)) := by
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hev] with q hq
          change toIocMod htwo_pi (-π) q.2 = q.2 - k * (2 * π) at hq
          simp only [graphScalarT, hq]
        rw [hev_z.fderiv_eq]
        have htr : (fun q : ℝ × ℝ => graphScalar P (Z s) (q.1, q.2 - k * (2 * π))) =
            fun q => graphScalar P (Z s) (q + (0, -(k * (2 * π)))) := by
          ext q; congr 1; ext <;> simp [sub_eq_add_neg]
        rw [htr, fderiv_comp_add_right]
        congr 1
        ext <;> simp [z', sub_eq_add_neg]
      rw [hfderiv_eq, ← hv_shift s hs' z.1 z.2 k]
      refine (hpde_strip s hs' z').congr (fun σ _ => hz_eq σ) (hz_eq s)
    · have hconst_t : ∀ σ ∈ Icc s₁ s₂, graphScalarT P (Z σ) z = P.b P.hi := by
        intro σ hσ
        refine graphScalar_eq_b_hi_of_abs_gt hP.lo_pos hP.lo_lt_hi hP.b_even
          (hok σ hσ).1 (hok σ hσ).2 (by linarith [hP.hi_lt_pi]) ?_
        have hgt := hev.self_of_nhds
        show P.hi + (π - P.hi) / 2 < |toIocMod htwo_pi (-π) z.2|
        linarith
      have hconst_x : (graphScalarT P (Z s)) =ᶠ[𝓝 z] fun _ => P.b P.hi := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hev] with q hq
        change (P.hi + π) / 2 < |toIocMod htwo_pi (-π) q.2| at hq
        refine graphScalar_eq_b_hi_of_abs_gt hP.lo_pos hP.lo_lt_hi hP.b_even
          (hok s hs').1 (hok s hs').2 (by linarith [hP.hi_lt_pi]) ?_
        show P.hi + (π - P.hi) / 2 < |toIocMod htwo_pi (-π) q.2|
        linarith
      rw [hconst_x.fderiv_eq, fderiv_const_apply]
      simp only [zero_apply, neg_zero]
      exact (hasDerivWithinAt_const s (Icc s₁ s₂) (P.b P.hi)).congr
        hconst_t (hconst_t s hs')

/-! ### The potential operator and the linearization, Lemma `l:variation` -/

/-- The operator `T_Z` of (e:Tg) for the cut-off potential `G_d^cut`:
`T_Z q(x, y) = ∬ G((x - x')/λ, y - y' + Z(x,y) - Z(x',y')) q(x', y') dx'/λ dy'`,
the label `y'` ranging over `E`. -/
def Tcut (ϱ : GevreyBump) (d lam : ℝ) (P : Profile) (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x', ∫ y' in P.E,
    Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam

/-- `∂_x T_Z q` for the velocity operator `k`. For the full kernel it is the limit of the
cut-off expressions as `d → ∞`. -/
def dxT (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile) (Z q : ℝ × ℝ → ℝ)
    (a : ℝ × ℝ) : ℝ :=
  match k with
  | some d => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1
  | none => limUnder atTop (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1)

/-- The divergence `(λ ∂_x Φ₁ + ∂_Y Φ₂)` of the prescribed field in the variables `(X, Y)`. -/
def divΦ (lam : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  lam * (fderiv ℝ Φ z (1, 0)).1 + (fderiv ℝ Φ z (0, 1)).2

/-- The linearization (e:variation):
`𝓕'(Z) f = λ ∂_x(-A_Z f + T_Z(p f)) + (λ ∂_x Φ₁ + ∂_Y Φ₂)(x, y + Z) f`. -/
def linF (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  -(lam * deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * f (x, a.2)) a.1) +
    lam * dxT ϱ k lam P Z (fun q => P.p q.2 * f q) a +
    divΦ lam Φ (a.1, a.2 + Z a) * f a

/-- The flat operator `𝓛_{λ,B}` of (e:flatsymbol): the linearization at `Z = 0` for the full
velocity, no prescribed field and the shear `B`. -/
def flatL (ϱ : GevreyBump) (P : Profile) (lam B : ℝ) (f : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  linF ϱ none P lam B (fun _ => 0) (fun _ => 0) f a

/-- Smooth bounded functions on `ℝ × E`: every `C^m` norm is finite. -/
def SmoothBdd (P : Profile) (f : ℝ × ℝ → ℝ) : Prop := ∀ m : ℕ, ∃ C, CmLe P m f C

/-- `P.p` is continuous and bounded on `ℝ` for a strip profile. -/
private lemma Profile.IsStrip.p_continuous {P : Profile} (hP : P.IsStrip) :
    Continuous P.p := by
  have heq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
  rw [heq]
  exact (hP.b_smooth.continuous_deriv (by simp)).neg

private lemma Profile.IsStrip.p_bounded {P : Profile} (hP : P.IsStrip) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ y : ℝ, |P.p y| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-P.hi) P.hi) hP.p_continuous.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun y => ?_⟩
  by_cases hy : y ∈ Icc (-P.hi) P.hi
  · have hCy := hC y hy
    rw [Real.norm_eq_abs] at hCy
    exact hCy.trans (le_max_right _ _)
  · have hnot : |y| ∉ Ioo P.lo P.hi := by
      intro hmem
      have : y ∈ Icc (-P.hi) P.hi := abs_le.1 hmem.2.le
      exact hy this
    rw [hP.p_eq_zero_of_abs hnot, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

private lemma Profile.IsStrip.integral_p_eq_zero {P : Profile} (hP : P.IsStrip) :
    ∫ y : ℝ, P.p y = 0 := by
  have hsupp : ∀ y, y ∉ Icc (-P.hi) P.hi → P.p y = 0 := fun y hy =>
    hP.p_eq_zero_of_abs fun hmem => hy (abs_le.1 hmem.2.le)
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hP.lo_pos, hP.lo_lt_hi])]
  have hderiv : ∀ y, HasDerivAt (fun t => -P.b t) (P.p y) y := fun y => by
    have h1 := (hP.b_hasDerivAt y).neg
    rw [neg_neg] at h1
    exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hP.p_continuous.intervalIntegrable (-P.hi) P.hi)]
  rw [hP.b_top P.hi le_rfl, hP.b_eq_zero (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)])]
  ring

private lemma Profile.IsStrip.p_integrable {P : Profile} (hP : P.IsStrip) :
    Integrable P.p volume := by
  have hsupp : ∀ y, y ∉ Icc (-P.hi) P.hi → P.p y = 0 := fun y hy =>
    hP.p_eq_zero_of_abs fun hmem => hy (abs_le.1 hmem.2.le)
  have heq : (Icc (-P.hi) P.hi).indicator P.p = P.p := by
    ext y; by_cases hy : y ∈ Icc (-P.hi) P.hi
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, hsupp y hy]
  rw [← heq, integrable_indicator_iff measurableSet_Icc]
  exact hP.p_continuous.integrableOn_Icc

/-- Inner 1D change of variables `Y' = y' + Z(lam * X', y')` on `P.E`. -/
private lemma integral_Gcut_graph_inner (ϱ : GevreyBump) {P : Profile} (hlo : 0 < P.lo)
    (hlt : P.lo < P.hi) {d lam a_x a_y : ℝ}
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ P.E)) (hok : GraphOK P Z)
    {F q : ℝ × ℝ → ℝ}
    (hF_zero : ∀ X' Y', Y' ∉ (fun y' => y' + Z (lam * X', y')) '' P.E → F (X', Y') = 0)
    (hF_val : ∀ X', ∀ y' ∈ P.E,
      F (X', y' + Z (lam * X', y')) =
        q (lam * X', y') / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y'))
    (X' : ℝ) :
    ∫ Y' : ℝ, Gcut ϱ d (a_x - X', a_y - Y') * F (X', Y') =
      ∫ y' in P.E, Gcut ϱ d (a_x - X', a_y - (y' + Z (lam * X', y'))) * q (lam * X', y') := by
  have hE_meas : MeasurableSet P.E := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
      refine Subset.antisymm P.E_subset_union (union_subset (P.Icc_neg_subset_E hlo) (P.Icc_pos_subset_E hlo))
    rw [hE_eq]
    exact measurableSet_Icc.union measurableSet_Icc
  let g : ℝ → ℝ := fun y' => y' + Z (lam * X', y')
  let g' : ℝ → ℝ := fun y' => 1 + derivWithin (fun t => Z (lam * X', t)) P.E y'
  have hzero : ∀ Y' ∈ (g '' P.E)ᶜ, Gcut ϱ d (a_x - X', a_y - Y') * F (X', Y') = 0 := by
    intro Y' hY'; rw [hF_zero X' Y' hY', mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hg_inj : InjOn g P.E := by
    intro y₁ hy₁ y₂ hy₂ heq
    rcases P.E_subset_union hy₁ with h1 | h1 <;> rcases P.E_subset_union hy₂ with h2 | h2
    · rcases le_total y₁ y₂ with hle | hle
      · have := hok.mono_neg hlo (lam * X') h1 h2 hle; dsimp [g] at heq; linarith
      · have := hok.mono_neg hlo (lam * X') h2 h1 hle; dsimp [g] at heq; linarith
    · have s1 := hok.small (lam * X') y₁ hy₁
      have s2 := hok.small (lam * X') y₂ hy₂
      dsimp [g] at heq
      linarith [(abs_le.1 s1).2, (abs_le.1 s2).1, h1.2, h2.1]
    · have s1 := hok.small (lam * X') y₁ hy₁
      have s2 := hok.small (lam * X') y₂ hy₂
      dsimp [g] at heq
      linarith [(abs_le.1 s1).1, (abs_le.1 s2).2, h1.1, h2.2]
    · rcases le_total y₁ y₂ with hle | hle
      · have := hok.mono_pos hlo (lam * X') h1 h2 hle; dsimp [g] at heq; linarith
      · have := hok.mono_pos hlo (lam * X') h2 h1 hle; dsimp [g] at heq; linarith
  have hg_deriv : ∀ y' ∈ P.E, HasDerivWithinAt g (g' y') P.E y' := by
    intro y' hy'
    have hslice : DifferentiableWithinAt ℝ (fun t => Z (lam * X', t)) P.E y' := by
      have hpath : DifferentiableWithinAt ℝ (fun t : ℝ => (lam * X', t)) P.E y' :=
        (differentiableWithinAt_const _).prodMk differentiableWithinAt_id
      exact (hZ_cd.differentiableOn (by simp) (lam * X', y') ⟨trivial, hy'⟩).comp y' hpath
        (fun t ht => ⟨trivial, ht⟩)
    exact (hasDerivWithinAt_id y' P.E).add hslice.hasDerivWithinAt
  have hg'_pos : ∀ y' ∈ P.E, 1 / 2 ≤ g' y' := by
    intro y' hy'
    have hgd := hg_deriv y' hy'
    rcases P.E_subset_union hy' with hneg | hpos
    · have hsub : Icc (-P.hi) (-P.lo) ⊆ P.E := P.Icc_neg_subset_E hlo
      have hgd' : HasDerivWithinAt (fun t => g t - t / 2) (g' y' - 1 / 2) (Icc (-P.hi) (-P.lo)) y' :=
        (hgd.mono hsub).sub ((hasDerivWithinAt_id y' (Icc (-P.hi) (-P.lo))).div_const 2)
      have hmono : MonotoneOn (fun t => g t - t / 2) (Icc (-P.hi) (-P.lo)) := by
        intro t ht t' ht' htt'
        have := hok.mono_neg hlo (lam * X') ht ht' htt'
        dsimp only [g]; linarith
      have hnn := hmono.derivWithin_nonneg (x := y')
      rw [hgd'.derivWithin (uniqueDiffOn_Icc (by linarith) y' hneg)] at hnn
      linarith
    · have hsub : Icc P.lo P.hi ⊆ P.E := P.Icc_pos_subset_E hlo
      have hgd' : HasDerivWithinAt (fun t => g t - t / 2) (g' y' - 1 / 2) (Icc P.lo P.hi) y' :=
        (hgd.mono hsub).sub ((hasDerivWithinAt_id y' (Icc P.lo P.hi)).div_const 2)
      have hmono : MonotoneOn (fun t => g t - t / 2) (Icc P.lo P.hi) := by
        intro t ht t' ht' htt'
        have := hok.mono_pos hlo (lam * X') ht ht' htt'
        dsimp only [g]; linarith
      have hnn := hmono.derivWithin_nonneg (x := y')
      rw [hgd'.derivWithin (uniqueDiffOn_Icc hlt y' hpos)] at hnn
      linarith
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul hE_meas hg_deriv hg_inj]
  refine MeasureTheory.setIntegral_congr_fun hE_meas fun y' hy' => ?_
  have hpos : 0 < g' y' := by linarith [hg'_pos y' hy']
  simp only [smul_eq_mul, abs_of_pos hpos, g, hF_val X' y' hy']
  change g' y' * (Gcut ϱ d (a_x - X', a_y - (y' + Z (lam * X', y'))) * (q (lam * X', y') / g' y')) = _
  field_simp [hpos.ne']

/-- Reusable 1D change of variables for integrating a function supported on the graph image
`y' ↦ y' + Z(lam * X', y')` (`y' ∈ P.E`) against `Gcut ϱ d`, transforming to `Tcut`. -/
private lemma integral_Gcut_graph_subst (ϱ : GevreyBump) {P : Profile} (hlo : 0 < P.lo)
    (hlt : P.lo < P.hi) {d lam a_x a_y : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ P.E)) (hok : GraphOK P Z)
    {F : ℝ × ℝ → ℝ} (hF_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d ((a_x - z'.1), (a_y - z'.2)) * F z') volume)
    {q : ℝ × ℝ → ℝ}
    (hF_zero : ∀ X' Y', Y' ∉ (fun y' => y' + Z (lam * X', y')) '' P.E → F (X', Y') = 0)
    (hF_val : ∀ X', ∀ y' ∈ P.E,
      F (X', y' + Z (lam * X', y')) =
        q (lam * X', y') / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y')) :
    ∫ z' : ℝ × ℝ, Gcut ϱ d (a_x - z'.1, a_y - z'.2) * F z' =
      ∫ x' : ℝ, ∫ y' in P.E,
        Gcut ϱ d (a_x - x' / lam, a_y - (y' + Z (x', y'))) * q (x', y') / lam := by
  have hF_int' : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a_x - z'.1, a_y - z'.2) * F z')
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hF_int']
  simp_rw [integral_Gcut_graph_inner ϱ hlo hlt hZ_cd hok hF_zero hF_val]
  -- Change of variables `X' = x' / lam` (`dx' / lam`)
  have hscale := Measure.integral_comp_mul_left
    (fun X' : ℝ => ∫ y' in P.E, Gcut ϱ d (a_x - X', a_y - (y' + Z (lam * X', y'))) * q (lam * X', y'))
    (a := lam⁻¹)
  rw [inv_inv, abs_of_pos hlam, smul_eq_mul] at hscale
  have h1 : ∫ X' : ℝ, ∫ y' in P.E, Gcut ϱ d (a_x - X', a_y - (y' + Z (lam * X', y'))) * q (lam * X', y') =
      lam⁻¹ * ∫ x' : ℝ, ∫ y' in P.E,
        Gcut ϱ d (a_x - lam⁻¹ * x', a_y - (y' + Z (lam * (lam⁻¹ * x'), y'))) * q (lam * (lam⁻¹ * x'), y') := by
    rw [hscale, inv_mul_cancel_left₀ hlam.ne']
  rw [h1, ← MeasureTheory.integral_const_mul]
  congr 1; ext x'
  rw [mul_inv_cancel_left₀ hlam.ne', ← MeasureTheory.integral_const_mul]
  congr 1; ext y'
  rw [inv_mul_eq_div, inv_mul_eq_div]

/-- Integrability of the outer `x'`-integrand in `Tcut` obtained from `integral_Gcut_graph_inner`. -/
private lemma integrable_Gcut_graph_subst (ϱ : GevreyBump) {P : Profile} (hlo : 0 < P.lo)
    (hlt : P.lo < P.hi) {d lam a_x a_y : ℝ} (hlam : 0 < lam)
    {Z : ℝ × ℝ → ℝ} (hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ P.E)) (hok : GraphOK P Z)
    {F : ℝ × ℝ → ℝ} (hF_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a_x - z'.1, a_y - z'.2) * F z') volume)
    {q : ℝ × ℝ → ℝ}
    (hF_zero : ∀ X' Y', Y' ∉ (fun y' => y' + Z (lam * X', y')) '' P.E → F (X', Y') = 0)
    (hF_val : ∀ X', ∀ y' ∈ P.E,
      F (X', y' + Z (lam * X', y')) =
        q (lam * X', y') / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y')) :
    Integrable (fun x' : ℝ => ∫ y' in P.E,
      Gcut ϱ d (a_x - x' / lam, a_y - (y' + Z (x', y'))) * q (x', y') / lam) volume := by
  have hF_int' : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (a_x - z'.1, a_y - z'.2) * F z')
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hX_int : Integrable (fun X' : ℝ => ∫ y' in P.E,
      Gcut ϱ d (a_x - X', a_y - (y' + Z (lam * X', y'))) * q (lam * X', y')) volume := by
    convert hF_int'.integral_prod_left using 1
    ext X'
    exact (integral_Gcut_graph_inner ϱ hlo hlt hZ_cd hok hF_zero hF_val X').symm
  have hcomp := (hX_int.comp_mul_left' (inv_ne_zero hlam.ne')).div_const lam
  convert hcomp using 1
  ext x'
  rw [← MeasureTheory.integral_div, mul_inv_cancel_left₀ hlam.ne']
  simp only [inv_mul_eq_div]

/-- Static `C¹` regularity and derivative formulas for `physScalar P lam Z` when `Z` is `C¹` with
bounded 1st derivative and `GraphOK P Z`. -/
private lemma physScalar_fderiv (P : Profile) (hP : P.IsStrip) {lam C_Z : ℝ} (hlam : 0 < lam)
    (Z : ℝ × ℝ → ℝ) (hZ : CmLe P 1 Z C_Z) (hok : GraphOK P Z) :
    ∃ M : ℝ, 0 ≤ M ∧
      Continuous (physScalar P lam Z) ∧
      Continuous (fderiv ℝ (physScalar P lam Z)) ∧
      (∀ z, |physScalar P lam Z z| ≤ M) ∧
      (∀ z, ‖fderiv ℝ (physScalar P lam Z) z‖ ≤ M) ∧
      (∀ z, DifferentiableAt ℝ (physScalar P lam Z) z) ∧
      (∀ X' Y', Y' ∉ (fun y' => y' + Z (lam * X', y')) '' P.E →
        fderiv ℝ (physScalar P lam Z) (X', Y') = 0) ∧
      (∀ X', ∀ y' ∈ P.E,
        -(fderiv ℝ (physScalar P lam Z) (X', y' + Z (lam * X', y')) (0, 1)) =
          P.p y' / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') ∧
        fderiv ℝ (physScalar P lam Z) (X', y' + Z (lam * X', y')) (1, 0) =
          lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') /
            (1 + derivWithin (fun t => Z (lam * X', t)) P.E y')) := by
  -- Build `ClampInv.Hyp` on `univ × [P.lo, P.hi]` and `univ × [-P.hi, -P.lo]`
  let G : ℝ × ℝ → ℝ := fun p => p.2 + Z (lam * p.1, p.2)
  have hG_cd_band : ∀ α β : ℝ, α < β → Icc α β ⊆ P.E →
      ContDiffOn ℝ 1 G (univ ×ˢ Icc α β) := fun α β _ hsub =>
    contDiff_snd.contDiffOn.add
      (hZ.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun p hp => ⟨trivial, hsub hp.2⟩))
  let G'pos : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ G (univ ×ˢ Icc P.lo P.hi)
  let G'neg : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ G (univ ×ˢ Icc (-P.hi) (-P.lo))
  have huniq_pos : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc P.lo P.hi) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hP.lo_lt_hi)
  have huniq_neg : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (-P.hi) (-P.lo)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith [hP.lo_lt_hi]))
  have hb'end : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
      deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]; simp
  have hHpos : ClampInv.Hyp (univ : Set ℝ) P.lo P.hi G G'pos P.b (deriv P.b) :=
    { lt := hP.lo_lt_hi
      hG := fun p hp => ((hG_cd_band P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos)).differentiableOn
        (by simp) p hp).hasFDerivWithinAt
      hG' := (hG_cd_band P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos)).continuousOn_fderivWithin
        huniq_pos (by simp)
      mono := fun X _ y hy y' hy' hle => hok.mono_pos hP.lo_pos (lam * X) hy hy' hle
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'end.1
      b'β := hb'end.2.1 }
  have hHneg : ClampInv.Hyp (univ : Set ℝ) (-P.hi) (-P.lo) G G'neg P.b (deriv P.b) :=
    { lt := by linarith [hP.lo_lt_hi]
      hG := fun p hp => ((hG_cd_band (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi])
        (P.Icc_neg_subset_E hP.lo_pos)).differentiableOn (by simp) p hp).hasFDerivWithinAt
      hG' := (hG_cd_band (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi])
        (P.Icc_neg_subset_E hP.lo_pos)).continuousOn_fderivWithin huniq_neg (by simp)
      mono := fun X _ y hy y' hy' hle => hok.mono_neg hP.lo_pos (lam * X) hy hy' hle
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'end.2.2.2
      b'β := hb'end.2.2.1 }
  obtain ⟨cpos, hcpos⟩ := hHpos.exists_c
  obtain ⟨cneg, hcneg⟩ := hHneg.exists_c
  -- Identify `physScalar P lam Z` on `Y > -P.lo/2` and `Y < P.lo/2`
  have hpos_eq : ∀ z : ℝ × ℝ, -P.lo / 2 < z.2 → physScalar P lam Z z = P.b (cpos z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hcpos z ⟨trivial, trivial⟩
    exact graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even hok hz ⟨h1, h2⟩
  have hneg_eq : ∀ z : ℝ × ℝ, z.2 < P.lo / 2 → physScalar P lam Z z = P.b (cneg z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hcneg z ⟨trivial, trivial⟩
    exact graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even hok hz ⟨h1, h2⟩
  -- `physScalar` has explicit `HasFDerivAt` everywhere (given by `ClampInv.L`)
  have hfd_pos : ∀ z : ℝ × ℝ, -P.lo / 2 < z.2 →
      HasFDerivAt (physScalar P lam Z) (ClampInv.L G'pos (deriv P.b) cpos z) z := by
    intro z hz
    have h1 : HasFDerivAt (fun a => P.b (cpos a)) (ClampInv.L G'pos (deriv P.b) cpos z) z := by
      have := hHpos.hasFDerivWithinAt hcpos (a₀ := z) ⟨trivial, trivial⟩
      rwa [univ_prod_univ, hasFDerivWithinAt_univ] at this
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | -P.lo / 2 < q.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hopen.mem_nhds hz] with q hq
    exact hpos_eq q hq
  have hfd_neg : ∀ z : ℝ × ℝ, z.2 < P.lo / 2 →
      HasFDerivAt (physScalar P lam Z) (ClampInv.L G'neg (deriv P.b) cneg z) z := by
    intro z hz
    have h1 : HasFDerivAt (fun a => P.b (cneg a)) (ClampInv.L G'neg (deriv P.b) cneg z) z := by
      have := hHneg.hasFDerivWithinAt hcneg (a₀ := z) ⟨trivial, trivial⟩
      rwa [univ_prod_univ, hasFDerivWithinAt_univ] at this
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | q.2 < P.lo / 2} := isOpen_lt continuous_snd continuous_const
    filter_upwards [hopen.mem_nhds hz] with q hq
    exact hneg_eq q hq
  have hdiff : ∀ z, DifferentiableAt ℝ (physScalar P lam Z) z := fun z => by
    rcases le_total 0 z.2 with h0 | h0
    · exact (hfd_pos z (by linarith [hP.lo_pos])).differentiableAt
    · exact (hfd_neg z (by linarith [hP.lo_pos])).differentiableAt
  have hcont_fderiv : Continuous (fderiv ℝ (physScalar P lam Z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases le_total 0 z.2 with h0 | h0
    · have hz : -P.lo / 2 < z.2 := by linarith [hP.lo_pos]
      have hopen : IsOpen {q : ℝ × ℝ | -P.lo / 2 < q.2} := isOpen_lt continuous_const continuous_snd
      have hcL : Continuous (ClampInv.L G'pos (deriv P.b) cpos) := by
        have := hHpos.continuousOn_L hcpos
        rwa [univ_prod_univ, continuousOn_univ] at this
      refine hcL.continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hz] with q hq
      exact (hfd_pos q hq).fderiv.symm
    · have hz : z.2 < P.lo / 2 := by linarith [hP.lo_pos]
      have hopen : IsOpen {q : ℝ × ℝ | q.2 < P.lo / 2} := isOpen_lt continuous_snd continuous_const
      have hcL : Continuous (ClampInv.L G'neg (deriv P.b) cneg) := by
        have := hHneg.continuousOn_L hcneg
        rwa [univ_prod_univ, continuousOn_univ] at this
      refine hcL.continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hz] with q hq
      exact (hfd_neg q hq).fderiv.symm
  -- Uniform bound on `‖G'pos‖` and `‖G'neg‖` from `hZ : CmLe P 1 Z C_Z`
  have hG'_bdd_band : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E),
      ∀ p ∈ (univ : Set ℝ) ×ˢ Icc α β,
        ‖fderivWithin ℝ G (univ ×ˢ Icc α β) p‖ ≤ 1 + max lam 1 * max C_Z 0 := by
    intro α β hαβ hsub p hp
    have huniq : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc α β) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)
    have hZfd : HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ P.E) (lam * p.1, p.2))
        (univ ×ˢ P.E) (lam * p.1, p.2) :=
      (hZ.1.differentiableOn (by simp) (lam * p.1, p.2) ⟨trivial, hsub hp.2⟩).hasFDerivWithinAt
    let sc : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hsc_fd : HasFDerivWithinAt (fun q : ℝ × ℝ => (lam * q.1, q.2)) sc (univ ×ˢ Icc α β) p :=
      sc.hasFDerivAt.hasFDerivWithinAt
    have hm_sc : MapsTo (fun q : ℝ × ℝ => (lam * q.1, q.2)) (univ ×ˢ Icc α β) (univ ×ˢ P.E) :=
      fun q hq => ⟨trivial, hsub hq.2⟩
    have hGfd : HasFDerivWithinAt G
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderivWithin ℝ Z (univ ×ˢ P.E) (lam * p.1, p.2)).comp sc)
        (univ ×ˢ Icc α β) p :=
      hasFDerivAt_snd.hasFDerivWithinAt.add (hZfd.comp p hsc_fd hm_sc)
    rw [hGfd.fderivWithin (huniq p hp)]
    have hsc_norm : ‖sc‖ ≤ max lam 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [sc, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
          smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
        exact mul_le_mul (le_max_left _ _) (by simpa [Real.norm_eq_abs] using norm_fst_le v)
          (abs_nonneg _) (by positivity)
      · simp only [sc, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
        calc ‖v.2‖ ≤ 1 * ‖v‖ := by simpa using norm_snd_le v
          _ ≤ max lam 1 * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
    have hZ1 : ‖fderivWithin ℝ Z (univ ×ˢ P.E) (lam * p.1, p.2)‖ ≤ max C_Z 0 := by
      have := hZ.2 1 le_rfl (lam * p.1, p.2) ⟨trivial, hsub hp.2⟩
      have huE : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ P.E) (lam * p.1, p.2) :=
        (huniq (lam * p.1, p.2) ⟨trivial, hp.2⟩).mono (Set.prod_mono Subset.rfl hsub)
      rw [norm_iteratedFDerivWithin_one (f := Z) huE] at this
      exact this.trans (le_max_left _ _)
    refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderivWithin ℝ Z (univ ×ˢ P.E) (lam * p.1, p.2)‖ * ‖sc‖
        ≤ max C_Z 0 * max lam 1 := mul_le_mul hZ1 hsc_norm (norm_nonneg _) (le_max_right _ _)
      _ = max lam 1 * max C_Z 0 := mul_comm _ _
  -- Uniform bound on `fderiv ℝ (physScalar P lam Z)`
  obtain ⟨Mp, hMp1, hMp⟩ := hP.p_bounded
  let MG : ℝ := 1 + max lam 1 * max C_Z 0
  let M : ℝ := max 1 (2 * Mp * (1 + MG))
  have hL_norm : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E)
      (G' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (H : ClampInv.Hyp univ α β G G' P.b (deriv P.b))
      (c : ℝ × ℝ → ℝ) (hc : ∀ a ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ), ClampInv.IsClampInv G α β a.1 a.2 (c a))
      (hG'M : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc α β, ‖G' p‖ ≤ MG) (z : ℝ × ℝ),
      ‖ClampInv.L G' (deriv P.b) c z‖ ≤ M := by
    intro α β hαβ hsub G' H c hc hG'M z
    have hp : (z.1, c z) ∈ (univ : Set ℝ) ×ˢ Icc α β := ⟨trivial, (hc z ⟨trivial, trivial⟩).1⟩
    have hdy : 1 / 2 ≤ G' (z.1, c z) (0, 1) := H.half_le_dy hp
    have hinv : |(G' (z.1, c z) (0, 1))⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos (by linarith)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hb'le : |deriv P.b (c z)| ≤ Mp := by
      rw [hP.b_deriv, abs_neg]; exact hMp (c z)
    have hsub_le : ‖ContinuousLinearMap.snd ℝ ℝ ℝ -
        (G' (z.1, c z)).comp ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))‖
        ≤ 1 + MG := by
      calc _ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ +
            ‖(G' (z.1, c z)).comp ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + ‖G' (z.1, c z)‖ * (‖ContinuousLinearMap.inl ℝ ℝ ℝ‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖) := by
            gcongr
            · exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
            · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 + MG * (1 * 1) := by
            gcongr
            · exact hG'M _ hp
            · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
            · exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
        _ = 1 + MG := by ring
    refine le_trans ?_ (le_max_right 1 _)
    simp only [ClampInv.L, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    calc |deriv P.b (c z)| * |(G' (z.1, c z) (0, 1))⁻¹| *
          ‖ContinuousLinearMap.snd ℝ ℝ ℝ -
            (G' (z.1, c z)).comp ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))‖
        ≤ Mp * 2 * (1 + MG) := by gcongr
      _ = 2 * Mp * (1 + MG) := by ring
  refine ⟨M, by positivity, continuous_iff_continuousAt.2 fun z => (hdiff z).continuousAt, hcont_fderiv,
    ?_, ?_, hdiff, ?_, ?_⟩
  · intro z
    have hr := (graphScalar_range P hP Z hok (lam * z.1, z.2)).1
    rw [physScalar, abs_of_nonneg hr.1]
    exact hr.2.trans (le_max_left _ _)
  · intro z
    rcases le_total 0 z.2 with h0 | h0
    · rw [(hfd_pos z (by linarith [hP.lo_pos])).fderiv]
      exact hL_norm P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos) G'pos hHpos cpos hcpos
        (hG'_bdd_band P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos)) z
    · rw [(hfd_neg z (by linarith [hP.lo_pos])).fderiv]
      exact hL_norm (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos)
        G'neg hHneg cneg hcneg
        (hG'_bdd_band (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos)) z
  · -- Outside the image of `P.E`, `fderiv = 0`
    intro X' Y' hnot
    rcases le_total 0 Y' with h0 | h0
    · rw [(hfd_pos (X', Y') (by linarith [hP.lo_pos])).fderiv]
      have hc := hcpos (X', Y') ⟨trivial, trivial⟩
      have hb0 : deriv P.b (cpos (X', Y')) = 0 := by
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc.2
        · exfalso; exact hnot ⟨cpos (X', Y'), P.Icc_pos_subset_E hP.lo_pos hc.1, h.symm⟩
        · rw [h]; exact hb'end.1
        · rw [h]; exact hb'end.2.1
      simp [ClampInv.L, hb0]
    · rw [(hfd_neg (X', Y') (by linarith [hP.lo_pos])).fderiv]
      have hc := hcneg (X', Y') ⟨trivial, trivial⟩
      have hb0 : deriv P.b (cneg (X', Y')) = 0 := by
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc.2
        · exfalso; exact hnot ⟨cneg (X', Y'), P.Icc_neg_subset_E hP.lo_pos hc.1, h.symm⟩
        · rw [h]; exact hb'end.2.2.2
        · rw [h]; exact hb'end.2.2.1
      simp [ClampInv.L, hb0]
  · -- On the graph `Y' = y' + Z(lam * X', y')`, identify both partial derivatives
    intro X' y' hy'
    have hband_deriv : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E)
        (G' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (H : ClampInv.Hyp univ α β G G' P.b (deriv P.b))
        (c : ℝ × ℝ → ℝ) (hc : ∀ a ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ), ClampInv.IsClampInv G α β a.1 a.2 (c a))
        (hyI : y' ∈ Icc α β),
        -(ClampInv.L G' (deriv P.b) c (X', y' + Z (lam * X', y')) (0, 1)) =
          P.p y' / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') ∧
        ClampInv.L G' (deriv P.b) c (X', y' + Z (lam * X', y')) (1, 0) =
          lam * P.p y' * deriv (fun x => Z (x, y')) (lam * X') /
            (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') := by
      intro α β hαβ hsub G' H c hc hyI
      have hce : c (X', y' + Z (lam * X', y')) = y' := by
        have hlip := H.lip (w := X') trivial (hc (X', y' + Z (lam * X', y')) ⟨trivial, trivial⟩) hyI
        simp only [G, sub_self, abs_zero, mul_zero] at hlip
        linarith [abs_nonneg (c (X', y' + Z (lam * X', y')) - y'),
          abs_le.1 hlip]
      have hp : (X', y') ∈ (univ : Set ℝ) ×ˢ Icc α β := ⟨trivial, hyI⟩
      -- Identify `G' (X', y') (0, 1) = 1 + derivWithin (fun t => Z (lam * X', t)) P.E y'`
      have hGy : G' (X', y') (0, 1) = 1 + derivWithin (fun t => Z (lam * X', t)) P.E y' := by
        have hpath : HasDerivWithinAt (fun t : ℝ => (X', t)) (0, 1) (Icc α β) y' :=
          (hasDerivWithinAt_const y' _ X').prodMk (hasDerivWithinAt_id y' _)
        have h1 : HasDerivWithinAt (fun t : ℝ => t + Z (lam * X', t)) (G' (X', y') (0, 1))
            (Icc α β) y' :=
          (H.hG (X', y') hp).comp_hasDerivWithinAt y' hpath (fun t ht => ⟨trivial, ht⟩)
        have h2 : HasDerivWithinAt (fun t : ℝ => Z (lam * X', t))
            (derivWithin (fun t => Z (lam * X', t)) P.E y') P.E y' := by
          have hdZ : DifferentiableWithinAt ℝ (fun t : ℝ => Z (lam * X', t)) P.E y' :=
            (hZ.1.differentiableOn (by simp) (lam * X', y') ⟨trivial, hy'⟩).comp y'
              ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id)
              (fun t ht => ⟨trivial, ht⟩)
          exact hdZ.hasDerivWithinAt
        have h3 : HasDerivWithinAt (fun t : ℝ => t + Z (lam * X', t))
            (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') (Icc α β) y' :=
          (hasDerivWithinAt_id y' _).add (h2.mono hsub)
        have hu := uniqueDiffOn_Icc hαβ y' hyI
        rw [← h1.derivWithin hu, h3.derivWithin hu]
      -- Identify `G' (X', y') (1, 0) = lam * deriv (fun x => Z (x, y')) (lam * X')`
      have hGx : G' (X', y') (1, 0) = lam * deriv (fun x => Z (x, y')) (lam * X') := by
        have hpath : HasDerivWithinAt (fun X : ℝ => (X, y')) (1, 0) univ X' :=
          (hasDerivWithinAt_id X' _).prodMk (hasDerivWithinAt_const X' _ y')
        have hm1 : MapsTo (fun X : ℝ => (X, y')) univ ((univ : Set ℝ) ×ˢ Icc α β) :=
          fun _ _ => ⟨trivial, hyI⟩
        have h1 : HasDerivAt (fun X : ℝ => y' + Z (lam * X, y')) (G' (X', y') (1, 0)) X' := by
          have := (H.hG (X', y') hp).comp_hasDerivWithinAt X' hpath hm1
          rwa [hasDerivWithinAt_univ] at this
        have h1' : HasDerivAt (fun X : ℝ => Z (lam * X, y')) (G' (X', y') (1, 0)) X' := by
          simpa only [add_sub_cancel_left] using h1.sub_const y'
        have h2 : HasDerivAt (fun x : ℝ => Z (x, y')) (deriv (fun x => Z (x, y')) (lam * X'))
            (lam * X') := by
          have hm2 : MapsTo (fun x : ℝ => (x, y')) univ ((univ : Set ℝ) ×ˢ P.E) :=
            fun _ _ => ⟨trivial, hy'⟩
          have hdZ : DifferentiableWithinAt ℝ (fun x : ℝ => Z (x, y')) univ (lam * X') :=
            (hZ.1.differentiableOn (by simp) (lam * X', y') ⟨trivial, hy'⟩).comp (lam * X')
              (differentiableWithinAt_id.prodMk (differentiableWithinAt_const _)) hm2
          exact (differentiableWithinAt_univ.1 hdZ).hasDerivAt
        have h3 : HasDerivAt (fun X : ℝ => Z (lam * X, y'))
            (deriv (fun x => Z (x, y')) (lam * X') * lam) X' := by
          have hm : HasDerivAt (fun X : ℝ => lam * X) lam X' := by
            simpa using (hasDerivAt_id X').const_mul lam
          exact h2.comp X' hm
        linarith [h1'.unique h3]
      simp only [ClampInv.L, hce, smul_apply, sub_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
        smul_eq_mul, hP.b_deriv, hGy, hGx]
      constructor
      · have h0 : G' (X', y') (0, 0) = 0 := map_zero _
        rw [h0]; ring
      · ring
    rcases P.E_subset_union hy' with hneg | hpos
    · have hY : y' + Z (lam * X', y') < P.lo / 2 := by
        have hsm := hok.small (lam * X') y' hy'
        linarith [hneg.2, (abs_le.1 hsm).2, hP.lo_pos]
      rw [(hfd_neg _ hY).fderiv]
      exact hband_deriv (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos)
        G'neg hHneg cneg hcneg hneg
    · have hY : -P.lo / 2 < y' + Z (lam * X', y') := by
        have hsm := hok.small (lam * X') y' hy'
        linarith [hpos.1, (abs_le.1 hsm).1, hP.lo_pos]
      rw [(hfd_pos _ hY).fderiv]
      exact hband_deriv P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos)
        G'pos hHpos cpos hcpos hpos

private lemma integrable_Gcut_mul_bdd (ϱ : GevreyBump) {d M : ℝ} (hd : 0 < d) (_hM : 0 ≤ M)
    (z : ℝ × ℝ) {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) (hg_bdd : ∀ z', |g z'| ≤ M) :
    Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z.1 - z'.1, z.2 - z'.2) * g z') volume := by
  have hGint_sub : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z')) volume :=
    (NearPot.Gcut_integrable ϱ hd).comp_sub_left z
  refine (hGint_sub.mul_const M).mono'
    (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hg_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z' => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
  exact mul_le_mul_of_nonneg_left (hg_bdd z') (NearPot.Gcut_nonneg ϱ d _)

private lemma Tcut_integrable_p_and_pZx (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (Z : ℝ × ℝ → ℝ) {C_Z : ℝ} (hZ1 : CmLe P 1 Z C_Z)
    (hok : GraphOK P Z) (a : ℝ × ℝ) :
    Integrable (fun x' => ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * P.p y' / lam) volume ∧
    Integrable (fun x' => ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) *
        (P.p y' * deriv (fun x => Z (x, y')) x') / lam) volume := by
  obtain ⟨M, hM, _hcont, hcont', _hbdd, hbdd', _hdiff, hzero, hval⟩ :=
    physScalar_fderiv P hP hlam Z hZ1 hok
  have hF1_int : Integrable (fun z' : ℝ × ℝ =>
      Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
        (-(fderiv ℝ (physScalar P lam Z) z' (0, 1)))) volume := by
    refine integrable_Gcut_mul_bdd ϱ hd hM (a.1 / lam, a.2 + Z a)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont').neg fun z' => ?_
    rw [abs_neg]
    calc |fderiv ℝ (physScalar P lam Z) z' (0, 1)|
        = ‖fderiv ℝ (physScalar P lam Z) z' (0, 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          (fderiv ℝ (physScalar P lam Z) z').le_opNorm _
      _ ≤ M * 1 := by
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h01]; exact mul_le_mul_of_nonneg_right (hbdd' z') zero_le_one
      _ = M := mul_one M
  have hF2_int : Integrable (fun z' : ℝ × ℝ =>
      Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
        fderiv ℝ (physScalar P lam Z) z' (1, 0)) volume := by
    refine integrable_Gcut_mul_bdd ϱ hd hM (a.1 / lam, a.2 + Z a)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont') fun z' => ?_
    calc |fderiv ℝ (physScalar P lam Z) z' (1, 0)|
        = ‖fderiv ℝ (physScalar P lam Z) z' (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          (fderiv ℝ (physScalar P lam Z) z').le_opNorm _
      _ ≤ M * 1 := by
          have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h10]; exact mul_le_mul_of_nonneg_right (hbdd' z') zero_le_one
      _ = M := mul_one M
  constructor
  · have h1 := integrable_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF1_int
      (q := fun q => P.p q.2) (fun X' Y' hnot => by simp [hzero X' Y' hnot])
      (fun X' y' hy' => (hval X' y' hy').1)
    convert h1 using 1; ext x'; congr 1; ext y'
    have h1' : a.1 / lam - x' / lam = (a.1 - x') / lam := by ring
    have h2' : a.2 + Z a - (y' + Z (x', y')) = a.2 - y' + Z a - Z (x', y') := by ring
    rw [h1', h2']
  · have h2 := (integrable_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF2_int
      (q := fun q => lam * P.p q.2 * deriv (fun x => Z (x, q.2)) q.1)
      (fun X' Y' hnot => by simp [hzero X' Y' hnot])
      (fun X' y' hy' => (hval X' y' hy').2)).div_const lam
    convert h2 using 1; ext x'
    rw [← MeasureTheory.integral_div]
    congr 1; ext y'
    have h1' : a.1 / lam - x' / lam = (a.1 - x') / lam := by ring
    have h2' : a.2 + Z a - (y' + Z (x', y')) = a.2 - y' + Z a - Z (x', y') := by ring
    rw [h1', h2']; field_simp [hlam.ne']

/-- (e:Vgraph), cut-off kernel for any `C¹` graph (`CmLe P 1 Z C_Z`). -/
private lemma Vgraph_cut_of_CmLe (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (Z : ℝ × ℝ → ℝ) {C_Z : ℝ} (hZ1 : CmLe P 1 Z C_Z)
    (hok : GraphOK P Z) (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    graphVel ϱ (some d) P lam Z a =
      (Tcut ϱ d lam P Z (fun q => P.p q.2) a,
        lam * Tcut ϱ d lam P Z (fun q => P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) := by
  let _ := ha
  obtain ⟨M, hM, hcont, hcont', hbdd, hbdd', hdiff, hzero, hval⟩ :=
    physScalar_fderiv P hP hlam Z hZ1 hok
  have hKd := NearPot.Kd_eq_integral_fderiv ϱ hd M hcont hcont' hbdd
    (fun z => hbdd' z) (fun z => (hdiff z).hasFDerivAt) (a.1 / lam, a.2 + Z a)
  change Kd ϱ d (physScalar P lam Z) (a.1 / lam, a.2 + Z a) = _
  rw [hKd]
  have hF1_int : Integrable (fun z' : ℝ × ℝ =>
      Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
        (-(fderiv ℝ (physScalar P lam Z) z' (0, 1)))) volume := by
    refine integrable_Gcut_mul_bdd ϱ hd hM (a.1 / lam, a.2 + Z a)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hcont').neg fun z' => ?_
    rw [abs_neg]
    calc |fderiv ℝ (physScalar P lam Z) z' (0, 1)|
        = ‖fderiv ℝ (physScalar P lam Z) z' (0, 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
          (fderiv ℝ (physScalar P lam Z) z').le_opNorm _
      _ ≤ M * 1 := by
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h01]; exact mul_le_mul_of_nonneg_right (hbdd' z') zero_le_one
      _ = M := mul_one M
  have hF2_int : Integrable (fun z' : ℝ × ℝ =>
      Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
        fderiv ℝ (physScalar P lam Z) z' (1, 0)) volume := by
    refine integrable_Gcut_mul_bdd ϱ hd hM (a.1 / lam, a.2 + Z a)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hcont') fun z' => ?_
    calc |fderiv ℝ (physScalar P lam Z) z' (1, 0)|
        = ‖fderiv ℝ (physScalar P lam Z) z' (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (physScalar P lam Z) z'‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          (fderiv ℝ (physScalar P lam Z) z').le_opNorm _
      _ ≤ M * 1 := by
          have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [h10]; exact mul_le_mul_of_nonneg_right (hbdd' z') zero_le_one
      _ = M := mul_one M
  ext
  · simp only
    rw [← MeasureTheory.integral_neg]
    have hneg_eq : (∫ z' : ℝ × ℝ, -(Gcut ϱ d ((a.1 / lam, a.2 + Z a) - z') *
          fderiv ℝ (physScalar P lam Z) z' (0, 1))) =
        ∫ z' : ℝ × ℝ, Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
          (-(fderiv ℝ (physScalar P lam Z) z' (0, 1))) := by
      congr 1; ext z'; rw [← mul_neg]; rfl
    rw [hneg_eq, integral_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF1_int
      (q := fun q => P.p q.2)
      (fun X' Y' hnot => by simp [hzero X' Y' hnot])
      (fun X' y' hy' => (hval X' y' hy').1)]
    unfold Tcut
    congr 1; ext x'; congr 1; ext y'
    have hsub1 : a.1 / lam - x' / lam = (a.1 - x') / lam := by ring
    have hsub2 : a.2 + Z a - (y' + Z (x', y')) = a.2 - y' + Z a - Z (x', y') := by ring
    rw [hsub1, hsub2]
  · simp only
    rw [show (∫ z' : ℝ × ℝ, Gcut ϱ d ((a.1 / lam, a.2 + Z a) - z') *
          fderiv ℝ (physScalar P lam Z) z' (1, 0)) =
        ∫ z' : ℝ × ℝ, Gcut ϱ d (a.1 / lam - z'.1, a.2 + Z a - z'.2) *
          fderiv ℝ (physScalar P lam Z) z' (1, 0) from rfl]
    rw [integral_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF2_int
      (q := fun q => lam * P.p q.2 * deriv (fun x => Z (x, q.2)) q.1)
      (fun X' Y' hnot => by simp [hzero X' Y' hnot])
      (fun X' y' hy' => (hval X' y' hy').2)]
    unfold Tcut
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext x'
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y'
    have hsub1 : a.1 / lam - x' / lam = (a.1 - x') / lam := by ring
    have hsub2 : a.2 + Z a - (y' + Z (x', y')) = a.2 - y' + Z a - Z (x', y') := by ring
    rw [hsub1, hsub2]; ring

/-- (e:Vgraph), cut-off kernel: `𝒱(Z) = (T_Z p, λ T_Z(p Z_x))`. -/
theorem Vgraph_cut (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam : ℝ) (hd : 0 < d)
    (hlam : 0 < lam) (Z : ℝ × ℝ → ℝ) (hZ : SmoothBdd P Z) (hok : GraphOK P Z) (a : ℝ × ℝ)
    (ha : a.2 ∈ P.E) :
    graphVel ϱ (some d) P lam Z a =
      (Tcut ϱ d lam P Z (fun q => P.p q.2) a,
        lam * Tcut ϱ d lam P Z (fun q => P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) a) := by
  obtain ⟨C_Z, hZ1⟩ := hZ 1
  exact Vgraph_cut_of_CmLe ϱ P hP d lam hd hlam Z hZ1 hok a ha

private lemma Profile.IsStrip.b_deriv2_eq_zero_of_deriv_eq_zero {P : Profile} (hP : P.IsStrip)
    (y : ℝ) (hb' : deriv P.b y = 0) : deriv (deriv P.b) y = 0 := by
  by_cases hy0 : y = 0
  · subst hy0
    have hev : deriv P.b =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.2 hP.lo_pos, hP.lo_pos⟩ : (0 : ℝ) ∈ Ioo (-P.lo) P.lo)] with t ht
      rw [hP.b_deriv]
      have habs : |t| < P.lo := abs_lt.2 ht
      have hnot : |t| ∉ Ioo P.lo P.hi := fun h => not_lt.2 habs.le h.1
      simp [hP.p_eq_zero_of_abs hnot]
    rw [hev.deriv_eq, deriv_const]
  · have hsign_ne : Real.sign y ≠ 0 := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    have hφ0 : P.φ y = 0 := by
      rw [hP.b_deriv, Profile.p] at hb'
      have hsq : Real.sign y * P.φ y ^ 2 = 0 := by linarith
      have h2 : P.φ y ^ 2 = 0 := (mul_eq_zero.1 hsq).resolve_left hsign_ne
      exact sq_eq_zero_iff.1 h2
    have hsign_ev : (fun t => Real.sign t) =ᶠ[𝓝 y] fun _ => Real.sign y := by
      rcases lt_or_gt_of_ne hy0 with h | h
      · filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds h] with t ht
        rw [Real.sign_of_neg ht, Real.sign_of_neg h]
      · filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds h] with t ht
        rw [Real.sign_of_pos ht, Real.sign_of_pos h]
    have hev : deriv P.b =ᶠ[𝓝 y] fun t => -(Real.sign y * P.φ t ^ 2) := by
      filter_upwards [hsign_ev] with t ht
      rw [hP.b_deriv, Profile.p, ht]
    have hφd : HasDerivAt P.φ (deriv P.φ y) y :=
      (hP.φ_smooth.differentiable (by simp) y).hasDerivAt
    have hsqd : HasDerivAt (fun t => -(Real.sign y * P.φ t ^ 2))
        (-(Real.sign y * (2 * P.φ y ^ 1 * deriv P.φ y))) y := by
      simpa [Pi.neg_def] using ((hφd.pow 2).const_mul (Real.sign y)).neg
    rw [hev.deriv_eq, hsqd.deriv, hφ0]
    ring

private lemma GraphOK.perturb_exists {P : Profile} (hlo : 0 < P.lo) (hlt : P.lo < P.hi)
    {Z f : ℝ × ℝ → ℝ} {C₀ C₁ : ℝ}
    (hstrict : ∃ ε₀ > 0, GraphOK P (fun q => (1 + ε₀) * Z q))
    (hf0 : CmLe P 0 f C₀) (hf1 : CmLe P 1 f C₁) :
    ∃ δ₀ > 0, ∀ ε ∈ Ioo (-δ₀) δ₀, GraphOK P (fun q => Z q + ε * f q) := by
  obtain ⟨ε₀, hε₀, hokε⟩ := hstrict
  have h1pos : 0 < 1 + ε₀ := by linarith
  let M₀ : ℝ := max C₀ 0 + 1
  let M₁ : ℝ := max C₁ 0 + 1
  have hM₀ : 0 < M₀ := by positivity
  have hM₁ : 0 < M₁ := by positivity
  -- Bounds on `f` and its `y`-Lipschitz constant on each band
  have hf_bdd : ∀ q, q.2 ∈ P.E → |f q| ≤ M₀ := fun q hq => by
    have h := hf0.2 0 le_rfl q ⟨trivial, hq⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
    exact h.trans ((le_max_left C₀ 0).trans (by dsimp only [M₀]; linarith))
  have hf_lip_band : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E) (x : ℝ),
      ∀ y ∈ Icc α β, ∀ y' ∈ Icc α β, |f (x, y) - f (x, y')| ≤ M₁ * |y - y'| := by
    intro α β hαβ hsub x y hy y' hy'
    have huniq_band : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc α β,
        UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ P.E) q := fun q hq =>
      ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hαβ)) q hq).mono
        (Set.prod_mono Subset.rfl hsub)
    have hdiff : ∀ t ∈ Icc α β, HasDerivWithinAt (fun s => f (x, s))
        (fderivWithin ℝ f (univ ×ˢ P.E) (x, t) (0, 1)) (Icc α β) t := by
      intro t ht
      have hfd : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ P.E) (x, t)) (univ ×ˢ P.E) (x, t) :=
        (hf1.1.differentiableOn (by simp) (x, t) ⟨trivial, hsub ht⟩).hasFDerivWithinAt
      have hpath : HasDerivWithinAt (fun s : ℝ => (x, s)) (0, 1) (Icc α β) t :=
        (hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _)
      exact hfd.comp_hasDerivWithinAt t hpath (fun s hs => ⟨trivial, hsub hs⟩)
    have hbdd' : ∀ t ∈ Icc α β, ‖fderivWithin ℝ f (univ ×ˢ P.E) (x, t) (0, 1)‖ ≤ M₁ := by
      intro t ht
      have h1 := hf1.2 1 le_rfl (x, t) ⟨trivial, hsub ht⟩
      rw [norm_iteratedFDerivWithin_one (f := f) (huniq_band (x, t) ⟨trivial, ht⟩)] at h1
      calc ‖fderivWithin ℝ f (univ ×ˢ P.E) (x, t) (0, 1)‖
          ≤ ‖fderivWithin ℝ f (univ ×ˢ P.E) (x, t)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
            (fderivWithin ℝ f (univ ×ˢ P.E) (x, t)).le_opNorm _
        _ ≤ C₁ * 1 := by
            have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [h01]; exact mul_le_mul_of_nonneg_right h1 zero_le_one
        _ = C₁ := mul_one C₁
        _ ≤ M₁ := (le_max_left C₁ 0).trans (by dsimp only [M₁]; linarith)
    have hmv := (convex_Icc α β).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbdd' hy' hy
    simpa only [Real.norm_eq_abs] using hmv
  let δ₀ : ℝ := min (ε₀ * (P.lo / 2) / ((1 + ε₀) * M₀)) (ε₀ / (2 * (1 + ε₀) * M₁))
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, fun ε hε => ⟨?_, ?_⟩⟩
  · intro x y hy
    have hεabs : |ε| ≤ δ₀ := (abs_lt.2 hε).le
    have hZsm : (1 + ε₀) * |Z (x, y)| ≤ P.lo / 2 := by
      have h := hokε.small x y hy
      rwa [abs_mul, abs_of_pos h1pos] at h
    have hZle : |Z (x, y)| ≤ (P.lo / 2) / (1 + ε₀) :=
      (le_div_iff₀' h1pos).2 hZsm
    have hfle : |ε| * |f (x, y)| ≤ ε₀ * (P.lo / 2) / (1 + ε₀) := by
      calc |ε| * |f (x, y)|
          ≤ δ₀ * M₀ := mul_le_mul hεabs (hf_bdd (x, y) hy) (abs_nonneg _) hδ₀.le
        _ ≤ (ε₀ * (P.lo / 2) / ((1 + ε₀) * M₀)) * M₀ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hM₀.le
        _ = ε₀ * (P.lo / 2) / (1 + ε₀) := by field_simp [h1pos.ne', hM₀.ne']
    calc |Z (x, y) + ε * f (x, y)|
        ≤ |Z (x, y)| + |ε * f (x, y)| := abs_add_le _ _
      _ = |Z (x, y)| + |ε| * |f (x, y)| := by rw [abs_mul]
      _ ≤ (P.lo / 2) / (1 + ε₀) + ε₀ * (P.lo / 2) / (1 + ε₀) := add_le_add hZle hfle
      _ = P.lo / 2 := by field_simp [h1pos.ne']
  · intro x y hy y' hy' hprod
    have hεabs : |ε| ≤ δ₀ := (abs_lt.2 hε).le
    have hZlip : (1 + ε₀) * |Z (x, y) - Z (x, y')| ≤ |y - y'| / 2 := by
      have h := hokε.lip x y hy y' hy' hprod
      have hfac : (1 + ε₀) * Z (x, y) - (1 + ε₀) * Z (x, y') = (1 + ε₀) * (Z (x, y) - Z (x, y')) := by ring
      rwa [hfac, abs_mul, abs_of_pos h1pos] at h
    have hZle : |Z (x, y) - Z (x, y')| ≤ (|y - y'| / 2) / (1 + ε₀) :=
      (le_div_iff₀' h1pos).2 hZlip
    have hflip_same : |f (x, y) - f (x, y')| ≤ M₁ * |y - y'| := by
      rcases P.E_subset_union hy with hneg | hpos
      · rcases P.E_subset_union hy' with hneg' | hpos'
        · exact hf_lip_band (-P.hi) (-P.lo) (by linarith) (P.Icc_neg_subset_E hlo) x y hneg y' hneg'
        · exfalso; nlinarith [hneg.2, hpos'.1]
      · rcases P.E_subset_union hy' with hneg' | hpos'
        · exfalso; nlinarith [hpos.1, hneg'.2]
        · exact hf_lip_band P.lo P.hi hlt (P.Icc_pos_subset_E hlo) x y hpos y' hpos'
    have hfle : |ε| * |f (x, y) - f (x, y')| ≤ ε₀ * (|y - y'| / 2) / (1 + ε₀) := by
      calc |ε| * |f (x, y) - f (x, y')|
          ≤ δ₀ * (M₁ * |y - y'|) := mul_le_mul hεabs hflip_same (abs_nonneg _) hδ₀.le
        _ ≤ (ε₀ / (2 * (1 + ε₀) * M₁)) * (M₁ * |y - y'|) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε₀ * (|y - y'| / 2) / (1 + ε₀) := by field_simp [h1pos.ne', hM₁.ne']
    have hdiff_eq : (Z (x, y) + ε * f (x, y)) - (Z (x, y') + ε * f (x, y')) =
        (Z (x, y) - Z (x, y')) + ε * (f (x, y) - f (x, y')) := by ring
    calc |(Z (x, y) + ε * f (x, y)) - (Z (x, y') + ε * f (x, y'))|
        = |(Z (x, y) - Z (x, y')) + ε * (f (x, y) - f (x, y'))| := by rw [hdiff_eq]
      _ ≤ |Z (x, y) - Z (x, y')| + |ε * (f (x, y) - f (x, y'))| := abs_add_le _ _
      _ = |Z (x, y) - Z (x, y')| + |ε| * |f (x, y) - f (x, y')| := by rw [abs_mul]
      _ ≤ (|y - y'| / 2) / (1 + ε₀) + ε₀ * (|y - y'| / 2) / (1 + ε₀) := add_le_add hZle hfle
      _ = |y - y'| / 2 := by field_simp [h1pos.ne']

/-- Joint `C²`-type regularity (differentiable first derivative with bounded second derivative)
for the 1-parameter family `θ (ε, z) = physScalar P lam (Z + ε f) z`, plus explicit formula
for `∂_ε θ` at `ε = 0`. -/
private lemma physScalar_param_c2 (P : Profile) (hP : P.IsStrip) {lam δ₀ C_Z C_f : ℝ}
    (hlam : 0 < lam) (hδ₀ : 0 < δ₀) (Z f : ℝ × ℝ → ℝ)
    (hZ2 : CmLe P 2 Z C_Z) (hf2 : CmLe P 2 f C_f)
    (hok_ε : ∀ ε ∈ Ioo (-δ₀) δ₀, GraphOK P (fun q => Z q + ε * f q)) :
    let θ : ℝ × (ℝ × ℝ) → ℝ := fun p => physScalar P lam (fun q => Z q + p.1 * f q) p.2
    ∃ (θ' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ)) (M K : ℝ),
      0 ≤ M ∧
      ContinuousOn θ (Ioo (-δ₀) δ₀ ×ˢ univ) ∧
      ContinuousOn θ' (Ioo (-δ₀) δ₀ ×ˢ univ) ∧
      (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), |θ p| ≤ M) ∧
      (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), ‖θ' p‖ ≤ M) ∧
      (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), HasFDerivAt θ (θ' p) p) ∧
      (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ θ' p) ∧
      (∀ p ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)), ‖fderiv ℝ θ' p‖ ≤ K) ∧
      (∀ X' Y', Y' ∉ (fun y' => y' + Z (lam * X', y')) '' P.E →
        θ' (0, (X', Y')) (1, (0, 0)) = 0) ∧
      (∀ X', ∀ y' ∈ P.E,
        θ' (0, (X', y' + Z (lam * X', y'))) (1, (0, 0)) =
          P.p y' * f (lam * X', y') / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y')) := by
  intro θ
  let W : Set (ℝ × ℝ) := Ioo (-δ₀) δ₀ ×ˢ (univ : Set ℝ)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_univ
  let U : Set (ℝ × (ℝ × ℝ)) := Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ))
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  -- Reassociation equivalence `assoc : ℝ × (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ`
  let assoc : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × ℝ) := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm
  have hassoc_apply : ∀ p : ℝ × (ℝ × ℝ), assoc p = ((p.1, p.2.1), p.2.2) := fun _ => rfl
  have hassoc_norm : ‖(assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [hassoc_apply, Prod.norm_def, max_assoc]
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + Z (lam * p.1.2, p.2) + p.1.1 * f (lam * p.1.2, p.2)
  let proj : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    (lam • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let e₁ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let e₃ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let G' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) := fun p =>
    e₃ + (fderivWithin ℝ Z (univ ×ˢ P.E) (proj p)).comp proj +
      p.1.1 • ((fderivWithin ℝ f (univ ×ˢ P.E) (proj p)).comp proj) + (f (proj p)) • e₁
  have hb'end : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧
      deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos hP.lo_pos]; exact fun h => lt_irrefl _ h.1)]; simp
    · rw [hP.b_deriv, hP.p_eq_zero_of_abs (by rw [abs_neg, abs_of_pos (hP.lo_pos.trans hP.lo_lt_hi)]; exact fun h => lt_irrefl _ h.2)]; simp
  -- Bounds on `b'` and `b''` on `[-P.hi, P.hi]`
  have hb'_cd : ContDiff ℝ 1 (deriv P.b) := by
    have h2 : ContDiff ℝ 2 P.b := hP.b_smooth.of_le (by simp)
    exact (contDiff_succ_iff_deriv (n := 1)).1 h2 |>.2.2
  obtain ⟨Mb1, hMb1_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-P.hi) P.hi) (hP.b_smooth.continuous_deriv (by simp)).continuousOn
  obtain ⟨Mb2, hMb2_le⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-P.hi) P.hi) (hb'_cd.continuous_deriv (by simp)).continuousOn
  -- Apply `PotC2.param_G_c2` on both bands
  obtain ⟨hG_pos, hG'_pos_cont, G''pos, MGpos, hMGpos1, hG''pos_fd, hG'pos_bdd, hG''pos_bdd⟩ :=
    PotC2.param_G_c2 hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos) hlam hδ₀ hZ2.1 hZ2.2 hf2.1 hf2.2
  obtain ⟨hG_neg, hG'_neg_cont, G''neg, MGneg, hMGneg1, hG''neg_fd, hG'neg_bdd, hG''neg_bdd⟩ :=
    PotC2.param_G_c2 (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos) hlam hδ₀ hZ2.1 hZ2.2 hf2.1 hf2.2
  have hHpos : ClampInv.Hyp W P.lo P.hi G G' P.b (deriv P.b) :=
    { lt := hP.lo_lt_hi
      hG := hG_pos
      hG' := hG'_pos_cont
      mono := fun w hw y hy y' hy' hle => by
        have h := (hok_ε w.1 hw.1).mono_pos hP.lo_pos (lam * w.2) hy hy' hle
        simpa [G, add_assoc] using h
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'end.1
      b'β := hb'end.2.1 }
  have hHneg : ClampInv.Hyp W (-P.hi) (-P.lo) G G' P.b (deriv P.b) :=
    { lt := by linarith [hP.lo_lt_hi]
      hG := hG_neg
      hG' := hG'_neg_cont
      mono := fun w hw y hy y' hy' hle => by
        have h := (hok_ε w.1 hw.1).mono_neg hP.lo_pos (lam * w.2) hy hy' hle
        simpa [G, add_assoc] using h
      hb := fun y => (hP.b_smooth.differentiable (by simp) y).hasDerivAt
      hb' := hP.b_smooth.continuous_deriv (by simp)
      b'α := hb'end.2.2.2
      b'β := hb'end.2.2.1 }
  obtain ⟨cpos, hcpos⟩ := hHpos.exists_c
  obtain ⟨cneg, hcneg⟩ := hHneg.exists_c
  -- Uniform bound `M_band` for `clampInv_L_differentiable_and_bdd`
  let M_band : ℝ := max (max MGpos MGneg) (max (max Mb1 Mb2) 1)
  have hMband1 : 1 ≤ M_band := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb''_at : ∀ y, HasDerivAt (deriv P.b) (deriv (deriv P.b) y) y := fun y =>
    (hb'_cd.differentiable (by simp) y).hasDerivAt
  have hb'M_pos : ∀ y ∈ Icc P.lo P.hi, |deriv P.b y| ≤ M_band := fun y hy => by
    have h := hMb1_le y ⟨by linarith [hP.lo_pos, hP.lo_lt_hi, hy.1], hy.2⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hb''M_pos : ∀ y ∈ Icc P.lo P.hi, |deriv (deriv P.b) y| ≤ M_band := fun y hy => by
    have h := hMb2_le y ⟨by linarith [hP.lo_pos, hP.lo_lt_hi, hy.1], hy.2⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hb'M_neg : ∀ y ∈ Icc (-P.hi) (-P.lo), |deriv P.b y| ≤ M_band := fun y hy => by
    have h := hMb1_le y ⟨hy.1, by linarith [hP.lo_pos, hP.lo_lt_hi, hy.2]⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hb''M_neg : ∀ y ∈ Icc (-P.hi) (-P.lo), |deriv (deriv P.b) y| ≤ M_band := fun y hy => by
    have h := hMb2_le y ⟨hy.1, by linarith [hP.lo_pos, hP.lo_lt_hi, hy.2]⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨Kpos, hLpos_diff⟩ := NearPot.clampInv_L_differentiable_and_bdd hW_open hHpos hcpos
    hG''pos_fd hb''_at hP.b_deriv2_eq_zero_of_deriv_eq_zero M_band hMband1 hb'M_pos hb''M_pos
    (fun p hp => (hG'pos_bdd p hp).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun p hp => (hG''pos_bdd p hp).trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨Kneg, hLneg_diff⟩ := NearPot.clampInv_L_differentiable_and_bdd hW_open hHneg hcneg
    hG''neg_fd hb''_at hP.b_deriv2_eq_zero_of_deriv_eq_zero M_band hMband1 hb'M_neg hb''M_neg
    (fun p hp => (hG'neg_bdd p hp).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun p hp => (hG''neg_bdd p hp).trans ((le_max_right _ _).trans (le_max_left _ _)))
  -- Identify `θ p` on `p.2.2 > -P.lo/2` and `p.2.2 < P.lo/2`
  have hpos_eq : ∀ p ∈ U, -P.lo / 2 < p.2.2 → θ p = P.b (cpos (assoc p)) := by
    intro p hp hY
    have hci : ClampInv.IsClampInv (fun q : ℝ × ℝ => q.2 + (Z (q.1, q.2) + p.1 * f (q.1, q.2)))
        P.lo P.hi (lam * p.2.1) p.2.2 (cpos (assoc p)) := by
      have hc := hcpos (assoc p) ⟨⟨hp.1, trivial⟩, trivial⟩
      refine ⟨hc.1, ?_⟩
      simpa [G, hassoc_apply, add_assoc] using hc.2
    exact graphScalar_eq_of_isClampInv_pos hP.lo_pos hP.lo_lt_hi hP.b_even (hok_ε p.1 hp.1) hY hci
  have hneg_eq : ∀ p ∈ U, p.2.2 < P.lo / 2 → θ p = P.b (cneg (assoc p)) := by
    intro p hp hY
    have hci : ClampInv.IsClampInv (fun q : ℝ × ℝ => q.2 + (Z (q.1, q.2) + p.1 * f (q.1, q.2)))
        (-P.hi) (-P.lo) (lam * p.2.1) p.2.2 (cneg (assoc p)) := by
      have hc := hcneg (assoc p) ⟨⟨hp.1, trivial⟩, trivial⟩
      refine ⟨hc.1, ?_⟩
      simpa [G, hassoc_apply, add_assoc] using hc.2
    exact graphScalar_eq_of_isClampInv_neg hP.lo_pos hP.lo_lt_hi hP.b_even (hok_ε p.1 hp.1) hY hci
  -- `HasFDerivAt θ` on the two overlapping open sets
  have hfd_pos : ∀ p ∈ U, -P.lo / 2 < p.2.2 →
      HasFDerivAt θ ((ClampInv.L G' (deriv P.b) cpos (assoc p)).comp (assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ)) p := by
    intro p hp hY
    have hWmem : assoc p ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨hp.1, trivial⟩, trivial⟩
    have h1 : HasFDerivAt (fun a => P.b (cpos a)) (ClampInv.L G' (deriv P.b) cpos (assoc p)) (assoc p) :=
      (hHpos.hasFDerivWithinAt hcpos hWmem).hasFDerivAt ((hW_open.prod isOpen_univ).mem_nhds hWmem)
    have h2 := h1.comp p assoc.toContinuousLinearMap.hasFDerivAt
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen (U ∩ {q : ℝ × (ℝ × ℝ) | -P.lo / 2 < q.2.2}) :=
      hU_open.inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    filter_upwards [hopen.mem_nhds ⟨hp, hY⟩] with q hq
    exact hpos_eq q hq.1 hq.2
  have hfd_neg : ∀ p ∈ U, p.2.2 < P.lo / 2 →
      HasFDerivAt θ ((ClampInv.L G' (deriv P.b) cneg (assoc p)).comp (assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ)) p := by
    intro p hp hY
    have hWmem : assoc p ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨hp.1, trivial⟩, trivial⟩
    have h1 : HasFDerivAt (fun a => P.b (cneg a)) (ClampInv.L G' (deriv P.b) cneg (assoc p)) (assoc p) :=
      (hHneg.hasFDerivWithinAt hcneg hWmem).hasFDerivAt ((hW_open.prod isOpen_univ).mem_nhds hWmem)
    have h2 := h1.comp p assoc.toContinuousLinearMap.hasFDerivAt
    refine h2.congr_of_eventuallyEq ?_
    have hopen : IsOpen (U ∩ {q : ℝ × (ℝ × ℝ) | q.2.2 < P.lo / 2}) :=
      hU_open.inter (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hp, hY⟩] with q hq
    exact hneg_eq q hq.1 hq.2
  -- Define `θ' := fderiv ℝ θ`
  let θ' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) := fderiv ℝ θ
  have hθ_fd : ∀ p ∈ U, HasFDerivAt θ (θ' p) p := fun p hp => by
    rcases le_total 0 p.2.2 with h0 | h0
    · have h := hfd_pos p hp (by linarith [hP.lo_pos])
      rwa [show θ' p = _ from h.fderiv]
    · have h := hfd_neg p hp (by linarith [hP.lo_pos])
      rwa [show θ' p = _ from h.fderiv]
  -- Local agreement of `θ'` with the two `ClampInv.L` formulas
  let preAssoc : ((ℝ × ℝ) × ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) :=
    (assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ).precomp ℝ
  have hpreAssoc_norm : ‖preAssoc‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    calc ‖L.comp (assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ)‖
        ≤ ‖L‖ * ‖(assoc : ℝ × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × ℝ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hassoc_norm (norm_nonneg L)
      _ = 1 * ‖L‖ := by ring
  have hθ'_ev_pos : ∀ p ∈ U, -P.lo / 2 < p.2.2 →
      θ' =ᶠ[𝓝 p] fun q => preAssoc (ClampInv.L G' (deriv P.b) cpos (assoc q)) := by
    intro p hp hY
    have hopen : IsOpen (U ∩ {q : ℝ × (ℝ × ℝ) | -P.lo / 2 < q.2.2}) :=
      hU_open.inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    filter_upwards [hopen.mem_nhds ⟨hp, hY⟩] with q hq
    exact (hfd_pos q hq.1 hq.2).fderiv
  have hθ'_ev_neg : ∀ p ∈ U, p.2.2 < P.lo / 2 →
      θ' =ᶠ[𝓝 p] fun q => preAssoc (ClampInv.L G' (deriv P.b) cneg (assoc q)) := by
    intro p hp hY
    have hopen : IsOpen (U ∩ {q : ℝ × (ℝ × ℝ) | q.2.2 < P.lo / 2}) :=
      hU_open.inter (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hp, hY⟩] with q hq
    exact (hfd_neg q hq.1 hq.2).fderiv
  -- Uniform bound on `‖ClampInv.L‖` on both bands
  have hL_bdd : ∀ (α β : ℝ) (H : ClampInv.Hyp W α β G G' P.b (deriv P.b))
      (c : (ℝ × ℝ) × ℝ → ℝ) (hc : ∀ a ∈ W ×ˢ (univ : Set ℝ), ClampInv.IsClampInv G α β a.1 a.2 (c a))
      (hb'M : ∀ y ∈ Icc α β, |deriv P.b y| ≤ M_band)
      (hG'M : ∀ p ∈ W ×ˢ Icc α β, ‖G' p‖ ≤ M_band)
      (a : (ℝ × ℝ) × ℝ), a ∈ W ×ˢ (univ : Set ℝ) →
      ‖ClampInv.L G' (deriv P.b) c a‖ ≤ 2 * M_band * (1 + M_band) := by
    intro α β H c hc hb'M hG'M a ha
    have hp : (a.1, c a) ∈ W ×ˢ Icc α β := ⟨ha.1, (hc a ha).1⟩
    have hdy : 1 / 2 ≤ G' (a.1, c a) (0, 1) := H.half_le_dy hp
    have hinv : |(G' (a.1, c a) (0, 1))⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_pos (by linarith)]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hsub_le : ‖ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
        (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))‖ ≤ 1 + M_band := by
      calc _ ≤ ‖ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ‖ +
            ‖(G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))‖ := norm_sub_le _ _
        _ ≤ 1 + ‖G' (a.1, c a)‖ * (‖ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ‖ *
              ‖ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ‖) := by
            gcongr
            · exact ContinuousLinearMap.norm_snd_le ℝ (ℝ × ℝ) ℝ
            · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 + M_band * (1 * 1) := by
            gcongr
            · exact hG'M _ hp
            · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
            · exact ContinuousLinearMap.norm_fst_le ℝ (ℝ × ℝ) ℝ
        _ = 1 + M_band := by ring
    simp only [ClampInv.L, norm_smul, Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
    calc |deriv P.b (c a)| * |(G' (a.1, c a) (0, 1))⁻¹| *
          ‖ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
            (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))‖
        ≤ M_band * 2 * (1 + M_band) := by gcongr; exact hb'M _ (hc a ha).1
      _ = 2 * M_band * (1 + M_band) := by ring
  let M : ℝ := max 1 (2 * M_band * (1 + M_band))
  let K : ℝ := max Kpos Kneg
  -- Differentiability & 2nd derivative bound for `θ'` on `U`
  have hθ'_diff_and_bdd : ∀ p ∈ U, DifferentiableAt ℝ θ' p ∧ ‖fderiv ℝ θ' p‖ ≤ K := by
    intro p hp
    have hWmem : assoc p ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨hp.1, trivial⟩, trivial⟩
    rcases le_total 0 p.2.2 with h0 | h0
    · have hL := hLpos_diff (assoc p) hWmem
      have hcomp_fd : HasFDerivAt (fun q => preAssoc (ClampInv.L G' (deriv P.b) cpos (assoc q)))
          ((preAssoc.comp (fderiv ℝ (ClampInv.L G' (deriv P.b) cpos) (assoc p))).comp
            assoc.toContinuousLinearMap) p :=
        (preAssoc.hasFDerivAt.comp (assoc p) hL.1.hasFDerivAt).comp p
          assoc.toContinuousLinearMap.hasFDerivAt
      have hfd := hcomp_fd.congr_of_eventuallyEq (hθ'_ev_pos p hp (by linarith [hP.lo_pos]))
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      have hKnn : 0 ≤ K :=
        le_trans (ContinuousLinearMap.opNorm_nonneg _) (hL.2.trans (le_max_left _ _))
      refine ContinuousLinearMap.opNorm_le_bound _ hKnn fun v => ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖preAssoc (fderiv ℝ (ClampInv.L G' (deriv P.b) cpos) (assoc p) (assoc v))‖
          ≤ ‖preAssoc‖ * ‖fderiv ℝ (ClampInv.L G' (deriv P.b) cpos) (assoc p) (assoc v)‖ :=
            preAssoc.le_opNorm _
        _ ≤ 1 * (‖fderiv ℝ (ClampInv.L G' (deriv P.b) cpos) (assoc p)‖ * ‖assoc v‖) :=
            mul_le_mul hpreAssoc_norm ((fderiv ℝ (ClampInv.L G' (deriv P.b) cpos) (assoc p)).le_opNorm _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (K * (1 * ‖v‖)) := by
            have hav : ‖assoc v‖ ≤ 1 * ‖v‖ :=
              (assoc.toContinuousLinearMap.le_opNorm v).trans
                (mul_le_mul_of_nonneg_right hassoc_norm (norm_nonneg v))
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hL.2.trans (le_max_left _ _)) hav
              (norm_nonneg _) hKnn) zero_le_one
        _ = K * ‖v‖ := by ring
    · have hL := hLneg_diff (assoc p) hWmem
      have hcomp_fd : HasFDerivAt (fun q => preAssoc (ClampInv.L G' (deriv P.b) cneg (assoc q)))
          ((preAssoc.comp (fderiv ℝ (ClampInv.L G' (deriv P.b) cneg) (assoc p))).comp
            assoc.toContinuousLinearMap) p :=
        (preAssoc.hasFDerivAt.comp (assoc p) hL.1.hasFDerivAt).comp p
          assoc.toContinuousLinearMap.hasFDerivAt
      have hfd := hcomp_fd.congr_of_eventuallyEq (hθ'_ev_neg p hp (by linarith [hP.lo_pos]))
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      have hKnn : 0 ≤ K :=
        le_trans (ContinuousLinearMap.opNorm_nonneg _) (hL.2.trans (le_max_right _ _))
      refine ContinuousLinearMap.opNorm_le_bound _ hKnn fun v => ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖preAssoc (fderiv ℝ (ClampInv.L G' (deriv P.b) cneg) (assoc p) (assoc v))‖
          ≤ ‖preAssoc‖ * ‖fderiv ℝ (ClampInv.L G' (deriv P.b) cneg) (assoc p) (assoc v)‖ :=
            preAssoc.le_opNorm _
        _ ≤ 1 * (‖fderiv ℝ (ClampInv.L G' (deriv P.b) cneg) (assoc p)‖ * ‖assoc v‖) :=
            mul_le_mul hpreAssoc_norm ((fderiv ℝ (ClampInv.L G' (deriv P.b) cneg) (assoc p)).le_opNorm _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (K * (1 * ‖v‖)) := by
            have hav : ‖assoc v‖ ≤ 1 * ‖v‖ :=
              (assoc.toContinuousLinearMap.le_opNorm v).trans
                (mul_le_mul_of_nonneg_right hassoc_norm (norm_nonneg v))
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hL.2.trans (le_max_right _ _)) hav
              (norm_nonneg _) hKnn) zero_le_one
        _ = K * ‖v‖ := by ring
  refine ⟨θ', M, K, by positivity,
    fun p hp => (hθ_fd p hp).continuousAt.continuousWithinAt,
    fun p hp => (hθ'_diff_and_bdd p hp).1.continuousAt.continuousWithinAt,
    ?_, ?_, hθ_fd, fun p hp => (hθ'_diff_and_bdd p hp).1, fun p hp => (hθ'_diff_and_bdd p hp).2,
    ?_, ?_⟩
  · intro p hp
    have hr := (graphScalar_range P hP (fun q => Z q + p.1 * f q) (hok_ε p.1 hp.1) (lam * p.2.1, p.2.2)).1
    change |graphScalar P (fun q => Z q + p.1 * f q) (lam * p.2.1, p.2.2)| ≤ M
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans (le_max_left _ _)
  · intro p hp
    have hWmem : assoc p ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨hp.1, trivial⟩, trivial⟩
    rcases le_total 0 p.2.2 with h0 | h0
    · rw [show θ' p = (ClampInv.L G' (deriv P.b) cpos (assoc p)).comp assoc.toContinuousLinearMap
        from (hfd_pos p hp (by linarith [hP.lo_pos])).fderiv]
      have h1 := hL_bdd P.lo P.hi hHpos cpos hcpos hb'M_pos
        (fun q hq => (hG'pos_bdd q hq).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (assoc p) hWmem
      calc ‖(ClampInv.L G' (deriv P.b) cpos (assoc p)).comp assoc.toContinuousLinearMap‖
          ≤ ‖ClampInv.L G' (deriv P.b) cpos (assoc p)‖ * ‖assoc.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (2 * M_band * (1 + M_band)) * 1 :=
            mul_le_mul h1 hassoc_norm (norm_nonneg _) (by positivity)
        _ ≤ M := by rw [mul_one]; exact le_max_right _ _
    · rw [show θ' p = (ClampInv.L G' (deriv P.b) cneg (assoc p)).comp assoc.toContinuousLinearMap
        from (hfd_neg p hp (by linarith [hP.lo_pos])).fderiv]
      have h1 := hL_bdd (-P.hi) (-P.lo) hHneg cneg hcneg hb'M_neg
        (fun q hq => (hG'neg_bdd q hq).trans ((le_max_right _ _).trans (le_max_left _ _)))
        (assoc p) hWmem
      calc ‖(ClampInv.L G' (deriv P.b) cneg (assoc p)).comp assoc.toContinuousLinearMap‖
          ≤ ‖ClampInv.L G' (deriv P.b) cneg (assoc p)‖ * ‖assoc.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (2 * M_band * (1 + M_band)) * 1 :=
            mul_le_mul h1 hassoc_norm (norm_nonneg _) (by positivity)
        _ ≤ M := by rw [mul_one]; exact le_max_right _ _
  · -- Outside the image of `P.E` at `ε = 0`, `θ' (0, (X', Y')) (1, (0, 0)) = 0`
    intro X' Y' hnot
    have h0U : ((0 : ℝ), (X', Y')) ∈ U := ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩
    have h0W : assoc ((0 : ℝ), (X', Y')) ∈ W ×ˢ (univ : Set ℝ) := ⟨⟨h0U.1, trivial⟩, trivial⟩
    rcases le_total 0 Y' with h0 | h0
    · rw [show θ' (0, (X', Y')) = (ClampInv.L G' (deriv P.b) cpos (assoc (0, (X', Y')))).comp
          assoc.toContinuousLinearMap from (hfd_pos _ h0U (by linarith [hP.lo_pos])).fderiv]
      have hc := hcpos (assoc (0, (X', Y'))) h0W
      have hb0 : deriv P.b (cpos (assoc (0, (X', Y')))) = 0 := by
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc.2
        · exfalso
          have hYeq : cpos (assoc (0, (X', Y'))) + Z (lam * X', cpos (assoc (0, (X', Y')))) = Y' := by
            simpa [G, hassoc_apply] using h.symm
          exact hnot ⟨cpos (assoc (0, (X', Y'))), P.Icc_pos_subset_E hP.lo_pos hc.1, hYeq⟩
        · rw [h]; exact hb'end.1
        · rw [h]; exact hb'end.2.1
      simp [ClampInv.L, hb0]
    · rw [show θ' (0, (X', Y')) = (ClampInv.L G' (deriv P.b) cneg (assoc (0, (X', Y')))).comp
          assoc.toContinuousLinearMap from (hfd_neg _ h0U (by linarith [hP.lo_pos])).fderiv]
      have hc := hcneg (assoc (0, (X', Y'))) h0W
      have hb0 : deriv P.b (cneg (assoc (0, (X', Y')))) = 0 := by
        obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc.2
        · exfalso
          have hYeq : cneg (assoc (0, (X', Y'))) + Z (lam * X', cneg (assoc (0, (X', Y')))) = Y' := by
            simpa [G, hassoc_apply] using h.symm
          exact hnot ⟨cneg (assoc (0, (X', Y'))), P.Icc_neg_subset_E hP.lo_pos hc.1, hYeq⟩
        · rw [h]; exact hb'end.2.2.2
        · rw [h]; exact hb'end.2.2.1
      simp [ClampInv.L, hb0]
  · -- On the graph `Y' = y' + Z (lam * X', y')` at `ε = 0`, `∂_ε θ = P.p y' * f / (1 + Z_y)`
    intro X' y' hy'
    have h0U : ((0 : ℝ), (X', y' + Z (lam * X', y'))) ∈ U := ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩
    have h0W : assoc ((0 : ℝ), (X', y' + Z (lam * X', y'))) ∈ W ×ˢ (univ : Set ℝ) :=
      ⟨⟨h0U.1, trivial⟩, trivial⟩
    have hband_dε : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E)
        (H : ClampInv.Hyp W α β G G' P.b (deriv P.b))
        (c : (ℝ × ℝ) × ℝ → ℝ) (hc : ∀ a ∈ W ×ˢ (univ : Set ℝ), ClampInv.IsClampInv G α β a.1 a.2 (c a))
        (hyI : y' ∈ Icc α β),
        ClampInv.L G' (deriv P.b) c ((0, X'), y' + Z (lam * X', y')) ((1, 0), 0) =
          P.p y' * f (lam * X', y') / (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') := by
      intro α β hαβ hsub H c hc hyI
      have hce : c ((0, X'), y' + Z (lam * X', y')) = y' := by
        have hlip := H.lip (w := (0, X')) ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩ (hc _ h0W) hyI
        simp only [G, hassoc_apply, zero_mul, add_zero, sub_self, abs_zero, mul_zero] at hlip
        linarith [abs_nonneg (c ((0, X'), y' + Z (lam * X', y')) - y'), abs_le.1 hlip]
      have hG'_10 : G' ((0, X'), y') ((1, 0), 0) = f (lam * X', y') := by
        have h0 : proj (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) = 0 := by
          ext <;> simp [proj]
        simp [G', h0, proj, e₁, e₃]
      have hG'_01 : G' ((0, X'), y') ((0 : ℝ × ℝ), (1 : ℝ)) =
          1 + derivWithin (fun t => Z (lam * X', t)) P.E y' := by
        have hp : ((0, X'), y') ∈ W ×ˢ Icc α β := ⟨⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩, hyI⟩
        have hpath : HasDerivWithinAt (fun t : ℝ => (((0 : ℝ), X'), t)) ((0 : ℝ × ℝ), (1 : ℝ))
            (Icc α β) y' :=
          (hasDerivWithinAt_const y' _ ((0 : ℝ), X')).prodMk (hasDerivWithinAt_id y' _)
        have h1 : HasDerivWithinAt (fun t : ℝ => t + Z (lam * X', t)) (G' ((0, X'), y') ((0 : ℝ × ℝ), (1 : ℝ)))
            (Icc α β) y' := by
          have := (H.hG _ hp).comp_hasDerivWithinAt y' hpath
            (fun t ht => ⟨⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩, ht⟩)
          simpa [Function.comp_def, G] using this
        have h2 : HasDerivWithinAt (fun t : ℝ => Z (lam * X', t))
            (derivWithin (fun t => Z (lam * X', t)) P.E y') P.E y' := by
          have hdZ : DifferentiableWithinAt ℝ (fun t : ℝ => Z (lam * X', t)) P.E y' :=
            (hZ2.1.differentiableOn (by simp) (lam * X', y') ⟨trivial, hy'⟩).comp y'
              ((differentiableWithinAt_const _).prodMk differentiableWithinAt_id)
              (fun t ht => ⟨trivial, ht⟩)
          exact hdZ.hasDerivWithinAt
        have h3 : HasDerivWithinAt (fun t : ℝ => t + Z (lam * X', t))
            (1 + derivWithin (fun t => Z (lam * X', t)) P.E y') (Icc α β) y' :=
          (hasDerivWithinAt_id y' _).add (h2.mono hsub)
        have hu := uniqueDiffOn_Icc hαβ y' hyI
        rw [← h1.derivWithin hu, h3.derivWithin hu]
      simp only [ClampInv.L, hce, smul_apply, sub_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
        smul_eq_mul, hP.b_deriv, hG'_10, hG'_01]
      ring
    have hok0 : GraphOK P Z := by
      simpa using hok_ε 0 ⟨neg_lt_zero.2 hδ₀, hδ₀⟩
    rcases P.E_subset_union hy' with hneg | hpos
    · have hY : y' + Z (lam * X', y') < P.lo / 2 := by
        have hsm := hok0.small (lam * X') y' hy'
        linarith [hneg.2, (abs_le.1 hsm).2, hP.lo_pos]
      rw [show θ' (0, (X', y' + Z (lam * X', y'))) =
          (ClampInv.L G' (deriv P.b) cneg (assoc (0, (X', y' + Z (lam * X', y'))))).comp
            assoc.toContinuousLinearMap from (hfd_neg _ h0U hY).fderiv]
      exact hband_dε (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos)
        hHneg cneg hcneg hneg
    · have hY : -P.lo / 2 < y' + Z (lam * X', y') := by
        have hsm := hok0.small (lam * X') y' hy'
        linarith [hpos.1, (abs_le.1 hsm).1, hP.lo_pos]
      rw [show θ' (0, (X', y' + Z (lam * X', y'))) =
          (ClampInv.L G' (deriv P.b) cpos (assoc (0, (X', y' + Z (lam * X', y'))))).comp
            assoc.toContinuousLinearMap from (hfd_pos _ h0U hY).fderiv]
      exact hband_dε P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos)
        hHpos cpos hcpos hpos

/-- Self-induced velocity part of **Lemma `l:variation`** (`variation_cut`), under `C^2` bounds. -/
private lemma variation_cut_self (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (Z f : ℝ × ℝ → ℝ) {C_Z2 C_f2 : ℝ}
    (hZ2 : CmLe P 2 Z C_Z2) (hok : GraphOK P Z)
    (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q)) (hf2 : CmLe P 2 f C_f2)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt
      (fun ε : ℝ =>
        (Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q))
            (a.1 / lam, a.2 + (Z a + ε * f a))).2 -
          lam * (Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q))
            (a.1 / lam, a.2 + (Z a + ε * f a))).1 *
            deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1)
      (-(lam * deriv (fun x =>
          (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1) +
        lam * dxT ϱ (some d) lam P Z (fun q => P.p q.2 * f q) a) 0 ∧
    DifferentiableAt ℝ (fun x =>
      (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1 ∧
    DifferentiableAt ℝ (fun x =>
      (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1) a.1 ∧
    DifferentiableAt ℝ (fun x =>
      Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2)) a.1 ∧
    (∀ x : ℝ, Integrable (fun x' => ∫ y' in P.E,
      Gcut ϱ d ((x - x') / lam, a.2 - y' + Z (x, a.2) - Z (x', y')) * (P.p y' * f (x', y')) / lam) volume) := by
  have hZ1 : CmLe P 1 Z C_Z2 := ⟨hZ2.1.of_le (by norm_cast), fun i hi => hZ2.2 i (by omega)⟩
  have hf0 : CmLe P 0 f C_f2 := ⟨hf2.1.of_le (by norm_cast), fun i hi => hf2.2 i (by omega)⟩
  have hf1 : CmLe P 1 f C_f2 := ⟨hf2.1.of_le (by norm_cast), fun i hi => hf2.2 i (by omega)⟩
  obtain ⟨δ₀, hδ₀, hok_ε⟩ := GraphOK.perturb_exists hP.lo_pos hP.lo_lt_hi hstrict hf0 hf1
  obtain ⟨θ', M, K, hM, hθ_cont, hθ'_cont, hθ_bdd, hθ'_bdd, hθ_fd, hθ'_diff, hθ''_bdd,
    hθ'_zero, hθ'_val⟩ := physScalar_param_c2 P hP hlam hδ₀ Z f hZ2 hf2 hok_ε
  let θ : ℝ × (ℝ × ℝ) → ℝ := fun p => physScalar P lam (fun q => Z q + p.1 * f q) p.2
  let P_pot : ℝ × (ℝ × ℝ) → ℝ := fun p => nearPotential ϱ d (fun w => θ (p.1, w)) p.2
  let P_pot' : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) :=
    fun p => ∫ w : ℝ × ℝ, Gcut ϱ d w • θ' (p.1, p.2 - w)
  obtain ⟨hP_fd, hP'_eval, hP'_diff⟩ := PotC2.nearPotential_param_c2 ϱ hd hθ_cont hθ'_cont
    hθ_bdd hθ'_bdd hθ_fd hθ'_diff hθ''_bdd
  -- Identify `P_pot' (ε, z) (0, (0, 1)) = -(Kd ...).1` and `P_pot' (ε, z) (0, (1, 0)) = (Kd ...).2`
  have hP'_Kd : ∀ ε ∈ Ioo (-δ₀) δ₀, ∀ z : ℝ × ℝ,
      P_pot' (ε, z) (0, (0, 1)) = -(Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q)) z).1 ∧
      P_pot' (ε, z) (0, (1, 0)) = (Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q)) z).2 := by
    intro ε hε z
    let slice : ℝ × ℝ →L[ℝ] ℝ × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    have hfd_slice : HasFDerivAt (nearPotential ϱ d (physScalar P lam (fun q => Z q + ε * f q)))
        ((P_pot' (ε, z)).comp slice) z := by
      have hmap : HasFDerivAt (fun w : ℝ × ℝ => (ε, w)) slice z :=
        (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)
      exact (hP_fd (ε, z) ⟨hε, trivial⟩).comp z hmap
    have hfd_eq := hfd_slice.fderiv
    constructor
    · simp only [Kd, hfd_eq, ContinuousLinearMap.comp_apply, slice, ContinuousLinearMap.inr_apply,
        neg_neg]
    · simp only [Kd, hfd_eq, ContinuousLinearMap.comp_apply, slice, ContinuousLinearMap.inr_apply]
  -- Identify `P_pot' (0, (x / lam, a.2 + Z (x, a.2))) (1, (0, 0)) = Tcut ϱ d lam P Z (p * f) (x, a.2)`
  have hP'_Tcut : ∀ x : ℝ,
      P_pot' (0, (x / lam, a.2 + Z (x, a.2))) (1, (0, 0)) =
        Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2) := by
    intro x
    have h0U : ((0 : ℝ), (x / lam, a.2 + Z (x, a.2))) ∈ Ioo (-δ₀) δ₀ ×ˢ (univ : Set (ℝ × ℝ)) :=
      ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩
    rw [hP'_eval _ h0U (1, (0, 0))]
    have hF_cont : Continuous (fun z' : ℝ × ℝ => θ' (0, z') (1, (0, 0))) := by
      have hc1 : Continuous (fun z' : ℝ × ℝ => θ' (0, z')) :=
        hθ'_cont.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp hc1
    have hF_bdd : ∀ z' : ℝ × ℝ, |θ' (0, z') (1, (0, 0))| ≤ M := fun z' => by
      have h100 : ‖((1 : ℝ), ((0 : ℝ), (0 : ℝ)))‖ = 1 := by simp [Prod.norm_def]
      calc |θ' (0, z') (1, (0, 0))| = ‖θ' (0, z') (1, (0, 0))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖θ' (0, z')‖ * ‖((1 : ℝ), ((0 : ℝ), (0 : ℝ)))‖ := (θ' (0, z')).le_opNorm _
        _ ≤ M * 1 := by
            rw [h100]
            exact mul_le_mul_of_nonneg_right (hθ'_bdd _ ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩) zero_le_one
        _ = M := mul_one M
    have hF_int := integrable_Gcut_mul_bdd ϱ hd hM (x / lam, a.2 + Z (x, a.2)) hF_cont hF_bdd
    have hsub := integral_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF_int
      (q := fun q => P.p q.2 * f q) hθ'_zero hθ'_val
    have heq_int : (∫ z' : ℝ × ℝ, Gcut ϱ d ((x / lam, a.2 + Z (x, a.2)) - z') * θ' (0, z') (1, (0, 0))) =
        ∫ z' : ℝ × ℝ, Gcut ϱ d (x / lam - z'.1, a.2 + Z (x, a.2) - z'.2) * θ' (0, z') (1, (0, 0)) := rfl
    rw [heq_int, hsub]
    unfold Tcut
    congr 1; ext x'; congr 1; ext y'
    have hsub1 : x / lam - x' / lam = (x - x') / lam := by ring
    have hsub2 : a.2 + Z (x, a.2) - (y' + Z (x', y')) = a.2 - y' + Z (x, a.2) - Z (x', y') := by ring
    rw [hsub1, hsub2]
  -- Apply `PotC2.hasDerivAt_dx_of_c2_pot` along `z₀ x = Z (x, a.2)`, `f₀ x = f (x, a.2)`
  let z₀ : ℝ → ℝ := fun x => Z (x, a.2)
  let f₀ : ℝ → ℝ := fun x => f (x, a.2)
  have hz₀_cd : ContDiff ℝ 2 z₀ := contDiffOn_univ.1
    (hZ2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  have hf₀_cd : ContDiff ℝ 2 f₀ := contDiffOn_univ.1
    (hf2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  obtain ⟨hschwarz, hdx_form, hdε_form, hdiff1, hdiff2⟩ :=
    PotC2.hasDerivAt_dx_of_c2_pot hδ₀ hP_fd hP'_diff hz₀_cd hf₀_cd (lam := lam) (y := a.2) (x₀ := a.1)
  -- Identify `fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (0, (0, 1)) * f₀ x`
  have hterm2_eq : (fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (0, (0, 1)) * f₀ x) =
      fun x => -((Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) := by
    ext x
    have h := (hP'_Kd 0 ⟨neg_lt_zero.2 hδ₀, hδ₀⟩ (x / lam, a.2 + Z (x, a.2))).1
    simp only [zero_mul, add_zero] at h
    dsimp only [z₀, f₀]
    rw [h]
    ring
  have hdiff_u1f : DifferentiableAt ℝ (fun x =>
      (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1 := by
    rw [hterm2_eq] at hdiff2
    simpa using hdiff2.neg
  -- Identify `lam * deriv (fun x => Ψ (ε, x)) a.1` for `ε ∈ Ioo (-δ₀) δ₀`
  have hlhs_ev : (fun ε : ℝ =>
        (Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q))
            (a.1 / lam, a.2 + (Z a + ε * f a))).2 -
          lam * (Kd ϱ d (physScalar P lam (fun q => Z q + ε * f q))
            (a.1 / lam, a.2 + (Z a + ε * f a))).1 *
            deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ => lam * deriv (fun x => P_pot (ε, (x / lam, a.2 + z₀ x + ε * f₀ x))) a.1 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.2 hδ₀, hδ₀⟩ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀)] with ε hε
    rw [hdx_form ε hε]
    have hKd := hP'_Kd ε hε (a.1 / lam, a.2 + z₀ a.1 + ε * f₀ a.1)
    have hdz : deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1 = deriv z₀ a.1 + ε * deriv f₀ a.1 := by
      have hz' : DifferentiableAt ℝ z₀ a.1 := hz₀_cd.differentiable (by simp) a.1
      have hf' : DifferentiableAt ℝ f₀ a.1 := hf₀_cd.differentiable (by simp) a.1
      have h1 : deriv (fun x => z₀ x + ε * f₀ x) a.1 = deriv z₀ a.1 + deriv (fun x => ε * f₀ x) a.1 :=
        deriv_add hz' (hf'.const_mul ε)
      rw [h1, deriv_const_mul ε hf']
    have ha_eq : a.2 + (Z a + ε * f a) = a.2 + z₀ a.1 + ε * f₀ a.1 := by
      dsimp only [z₀, f₀]; ring
    rw [ha_eq, hdz, hKd.1, hKd.2]
    field_simp [hlam.ne']
    ring
  -- Identify the RHS derivative
  have hrhs_eq : lam * deriv (fun x => deriv (fun ε => P_pot (ε, (x / lam, a.2 + z₀ x + ε * f₀ x))) 0) a.1 =
      -(lam * deriv (fun x =>
          (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1) +
        lam * dxT ϱ (some d) lam P Z (fun q => P.p q.2 * f q) a := by
    have hfun : (fun x => deriv (fun ε => P_pot (ε, (x / lam, a.2 + z₀ x + ε * f₀ x))) 0) =
        fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (1, (0, 0)) +
          P_pot' (0, (x / lam, a.2 + z₀ x)) (0, (0, 1)) * f₀ x :=
      funext hdε_form
    rw [hfun, deriv_fun_add hdiff1 hdiff2]
    have h1 : (fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (1, (0, 0))) =
        fun x => Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2) :=
      funext hP'_Tcut
    have hneg_d : deriv (fun x => -((Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 *
          f (x, a.2))) a.1 =
        -deriv (fun x => (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 *
          f (x, a.2)) a.1 :=
      (hdiff_u1f.hasDerivAt.neg).deriv
    rw [h1, hterm2_eq, hneg_d]
    simp only [dxT]
    ring
  have hdiff_u1 : DifferentiableAt ℝ (fun x =>
      (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1) a.1 := by
    have hpath : DifferentiableAt ℝ (fun x : ℝ => ((0 : ℝ), (x / lam, a.2 + z₀ x))) a.1 :=
      (differentiableAt_const (0 : ℝ)).prodMk
        ((differentiableAt_id.div_const lam).prodMk
          ((differentiableAt_const a.2).add (hz₀_cd.differentiable (by simp) a.1)))
    have hP'_at : DifferentiableAt ℝ P_pot' (0, (a.1 / lam, a.2 + z₀ a.1)) :=
      hP'_diff (0, (a.1 / lam, a.2 + z₀ a.1)) ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩
    have hcomp0 : DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, a.2 + z₀ x))) a.1 := by
      simpa [Function.comp_def] using hP'_at.comp a.1 hpath
    have hcomp : DifferentiableAt ℝ (fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (0, (0, 1))) a.1 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))).differentiableAt.comp a.1 hcomp0
    have hneg_eq : (fun x => -P_pot' (0, (x / lam, a.2 + z₀ x)) (0, (0, 1))) =
        fun x => (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 := by
      ext x
      have h := (hP'_Kd 0 ⟨neg_lt_zero.2 hδ₀, hδ₀⟩ (x / lam, a.2 + Z (x, a.2))).1
      simp only [zero_mul, add_zero] at h
      dsimp only [z₀]; rw [h, neg_neg]
    rw [← hneg_eq]; exact hcomp.neg
  have hdiff_Tcut : DifferentiableAt ℝ (fun x =>
      Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2)) a.1 := by
    have h1 : (fun x => P_pot' (0, (x / lam, a.2 + z₀ x)) (1, (0, 0))) =
        fun x => Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2) :=
      funext hP'_Tcut
    rwa [h1] at hdiff1
  have hint_Tcut : ∀ x : ℝ, Integrable (fun x' => ∫ y' in P.E,
      Gcut ϱ d ((x - x') / lam, a.2 - y' + Z (x, a.2) - Z (x', y')) * (P.p y' * f (x', y')) / lam) volume := by
    intro x
    have hF_cont : Continuous (fun z' : ℝ × ℝ => θ' (0, z') (1, (0, 0))) := by
      have hc1 : Continuous (fun z' : ℝ × ℝ => θ' (0, z')) :=
        hθ'_cont.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp hc1
    have hF_bdd : ∀ z' : ℝ × ℝ, |θ' (0, z') (1, (0, 0))| ≤ M := fun z' => by
      have h100 : ‖((1 : ℝ), ((0 : ℝ), (0 : ℝ)))‖ = 1 := by simp [Prod.norm_def]
      calc |θ' (0, z') (1, (0, 0))| = ‖θ' (0, z') (1, (0, 0))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖θ' (0, z')‖ * ‖((1 : ℝ), ((0 : ℝ), (0 : ℝ)))‖ := (θ' (0, z')).le_opNorm _
        _ ≤ M * 1 := by
            rw [h100]
            exact mul_le_mul_of_nonneg_right (hθ'_bdd _ ⟨⟨neg_lt_zero.2 hδ₀, hδ₀⟩, trivial⟩) zero_le_one
        _ = M := mul_one M
    have hF_int := integrable_Gcut_mul_bdd ϱ hd hM (x / lam, a.2 + Z (x, a.2)) hF_cont hF_bdd
    have hsub := integrable_Gcut_graph_subst ϱ hP.lo_pos hP.lo_lt_hi hlam hZ1.1 hok hF_int
      (q := fun q => P.p q.2 * f q) hθ'_zero hθ'_val
    convert hsub using 1; ext x'; congr 1; ext y'
    have hsub1 : x / lam - x' / lam = (x - x') / lam := by ring
    have hsub2 : a.2 + Z (x, a.2) - (y' + Z (x', y')) = a.2 - y' + Z (x, a.2) - Z (x', y') := by ring
    rw [hsub1, hsub2]
  refine ⟨?_, hdiff_u1f, hdiff_u1, hdiff_Tcut, hint_Tcut⟩
  rw [← hrhs_eq]
  exact (hschwarz.const_mul lam).congr_of_eventuallyEq hlhs_ev

/-- External shear (`Bhat`) and prescribed field (`Φ`) part of **Lemma `l:variation`** (`variation_cut`), under `C^1` bounds. -/
private lemma variation_cut_ext (P : Profile) (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (hΦ : ContDiff ℝ (1 : ℕ) Φ) (Z f : ℝ × ℝ → ℝ) {C_Z1 C_f1 : ℝ}
    (hZ1 : CmLe P 1 Z C_Z1) (hf1 : CmLe P 1 f C_f1)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt
      (fun ε : ℝ =>
        (Φ (a.1, a.2 + (Z a + ε * f a))).2 -
          lam * (Bhat * (a.2 + (Z a + ε * f a)) + (Φ (a.1, a.2 + (Z a + ε * f a))).1) *
            deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1)
      (-(lam * deriv (fun x =>
          (Bhat * (a.2 + Z (x, a.2)) + (Φ (x, a.2 + Z (x, a.2))).1) * f (x, a.2)) a.1) +
        divΦ lam Φ (a.1, a.2 + Z a) * f a) 0 ∧
    DifferentiableAt ℝ (fun x =>
      (Bhat * (a.2 + Z (x, a.2)) + (Φ (x, a.2 + Z (x, a.2))).1) * f (x, a.2)) a.1 := by
  let z₀ : ℝ → ℝ := fun x => Z (x, a.2)
  let f₀ : ℝ → ℝ := fun x => f (x, a.2)
  have hz₀_cd : ContDiff ℝ 1 z₀ := contDiffOn_univ.1
    (hZ1.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  have hf₀_cd : ContDiff ℝ 1 f₀ := contDiffOn_univ.1
    (hf1.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  have hz' : HasDerivAt z₀ (deriv z₀ a.1) a.1 := (hz₀_cd.differentiable (by simp) a.1).hasDerivAt
  have hf' : HasDerivAt f₀ (deriv f₀ a.1) a.1 := (hf₀_cd.differentiable (by simp) a.1).hasDerivAt
  have hΦ_fd : HasFDerivAt Φ (fderiv ℝ Φ (a.1, a.2 + Z a)) (a.1, a.2 + Z a) :=
    (hΦ.differentiable (by norm_num) (a.1, a.2 + Z a)).hasFDerivAt
  -- Rewrite `deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1 = deriv z₀ a.1 + ε * deriv f₀ a.1`
  have hdz_eq : ∀ ε : ℝ, deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1 =
      deriv z₀ a.1 + ε * deriv f₀ a.1 := fun ε => by
    have h1 : deriv (fun x => z₀ x + ε * f₀ x) a.1 = deriv z₀ a.1 + deriv (fun x => ε * f₀ x) a.1 :=
      deriv_add hz'.differentiableAt (hf'.differentiableAt.const_mul ε)
    rw [h1, deriv_const_mul ε hf'.differentiableAt]
  -- Derivative in `ε` at `0` of `y(ε) = a.2 + (Z a + ε * f a)`
  have hy_d : HasDerivAt (fun ε : ℝ => a.2 + (Z a + ε * f a)) (f a) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε * f a) (f a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (f a)
    have h2 := (hasDerivAt_const (0 : ℝ) (Z a)).add h1
    rw [zero_add] at h2
    have h3 := (hasDerivAt_const (0 : ℝ) a.2).add h2
    rwa [zero_add] at h3
  have hΦ_ε : HasDerivAt (fun ε : ℝ => Φ (a.1, a.2 + (Z a + ε * f a)))
      (fderiv ℝ Φ (a.1, a.2 + Z a) (0, f a)) 0 := by
    have hpath : HasDerivAt (fun ε : ℝ => (a.1, a.2 + (Z a + ε * f a))) (0, f a) 0 :=
      (hasDerivAt_const (0 : ℝ) a.1).prodMk hy_d
    have hΦ_fd0 : HasFDerivAt Φ (fderiv ℝ Φ (a.1, a.2 + Z a)) (a.1, a.2 + (Z a + 0 * f a)) := by
      simpa using hΦ_fd
    exact hΦ_fd0.comp_hasDerivAt (0 : ℝ) hpath
  have hΦ_0f : fderiv ℝ Φ (a.1, a.2 + Z a) (0, f a) = f a • fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1) := by
    have hv : ((0 : ℝ), f a) = f a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_smul]
  have hΦ1_ε : HasDerivAt (fun ε : ℝ => (Φ (a.1, a.2 + (Z a + ε * f a))).1)
      (f a * (fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1)).1) 0 := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ_ε
    simpa [Function.comp_def, hΦ_0f, smul_eq_mul] using h
  have hΦ2_ε : HasDerivAt (fun ε : ℝ => (Φ (a.1, a.2 + (Z a + ε * f a))).2)
      (f a * (fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1)).2) 0 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ_ε
    simpa [Function.comp_def, hΦ_0f, smul_eq_mul] using h
  have hdz_ε : HasDerivAt (fun ε : ℝ => deriv z₀ a.1 + ε * deriv f₀ a.1) (deriv f₀ a.1) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε * deriv f₀ a.1) (deriv f₀ a.1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deriv f₀ a.1)
    have h2 := (hasDerivAt_const (0 : ℝ) (deriv z₀ a.1)).add h1
    rwa [zero_add] at h2
  have hA_ε : HasDerivAt (fun ε : ℝ => Bhat * (a.2 + (Z a + ε * f a)) +
        (Φ (a.1, a.2 + (Z a + ε * f a))).1)
      (Bhat * f a + f a * (fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1)).1) 0 :=
    (hy_d.const_mul Bhat).add hΦ1_ε
  have hprod_ε := (hA_ε.const_mul lam).mul hdz_ε
  have htot_ε := hΦ2_ε.sub hprod_ε
  -- Derivative in `x` at `a.1` of `(Bhat * (a.2 + Z(x, a.2)) + (Φ(x, a.2 + Z(x, a.2))).1) * f(x, a.2)`
  have hΦ_x : HasDerivAt (fun x : ℝ => Φ (x, a.2 + z₀ x))
      (fderiv ℝ Φ (a.1, a.2 + Z a) (1, deriv z₀ a.1)) a.1 := by
    have hyx : HasDerivAt (fun x : ℝ => a.2 + z₀ x) (deriv z₀ a.1) a.1 := by
      have h := (hasDerivAt_const a.1 a.2).add hz'
      rwa [zero_add] at h
    have hpath : HasDerivAt (fun x : ℝ => (x, a.2 + z₀ x)) (1, deriv z₀ a.1) a.1 :=
      (hasDerivAt_id a.1).prodMk hyx
    have hcomp := hΦ_fd.comp_hasDerivAt a.1 (by simpa [z₀] using hpath)
    exact hcomp
  have hΦ_1z : fderiv ℝ Φ (a.1, a.2 + Z a) (1, deriv z₀ a.1) =
      fderiv ℝ Φ (a.1, a.2 + Z a) (1, 0) + deriv z₀ a.1 • fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1) := by
    have hv : ((1 : ℝ), deriv z₀ a.1) = ((1 : ℝ), (0 : ℝ)) + deriv z₀ a.1 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul]
  have hΦ1_x : HasDerivAt (fun x : ℝ => (Φ (x, a.2 + z₀ x)).1)
      ((fderiv ℝ Φ (a.1, a.2 + Z a) (1, 0)).1 + deriv z₀ a.1 * (fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1)).1) a.1 := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a.1 hΦ_x
    simpa [Function.comp_def, hΦ_1z, smul_eq_mul] using h
  have hAx : HasDerivAt (fun x : ℝ => (Bhat * (a.2 + z₀ x) + (Φ (x, a.2 + z₀ x)).1) * f₀ x)
      ((Bhat * deriv z₀ a.1 + ((fderiv ℝ Φ (a.1, a.2 + Z a) (1, 0)).1 +
          deriv z₀ a.1 * (fderiv ℝ Φ (a.1, a.2 + Z a) (0, 1)).1)) * f₀ a.1 +
        (Bhat * (a.2 + z₀ a.1) + (Φ (a.1, a.2 + z₀ a.1)).1) * deriv f₀ a.1) a.1 := by
    have h1 : HasDerivAt (fun x : ℝ => a.2 + z₀ x) (deriv z₀ a.1) a.1 := by
      have h := (hasDerivAt_const a.1 a.2).add hz'
      rwa [zero_add] at h
    exact ((h1.const_mul Bhat).add hΦ1_x).mul hf'
  refine ⟨?_, hAx.differentiableAt⟩
  have hfun_eq : (fun ε : ℝ =>
        (Φ (a.1, a.2 + (Z a + ε * f a))).2 -
          lam * (Bhat * (a.2 + (Z a + ε * f a)) + (Φ (a.1, a.2 + (Z a + ε * f a))).1) *
            deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1) =
      fun ε : ℝ =>
        (Φ (a.1, a.2 + (Z a + ε * f a))).2 -
          lam * (Bhat * (a.2 + (Z a + ε * f a)) + (Φ (a.1, a.2 + (Z a + ε * f a))).1) *
            (deriv z₀ a.1 + ε * deriv f₀ a.1) := by
    ext ε; rw [hdz_eq ε]
  rw [hfun_eq, hAx.deriv]
  convert htot_ε using 1
  simp only [divΦ, z₀, f₀, zero_mul, add_zero]
  ring

private lemma variation_cut_of_CmLe2 (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam Bhat : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (Φ : ℝ × ℝ → ℝ × ℝ) (hΦ : ContDiff ℝ (1 : ℕ) Φ)
    (Z f : ℝ × ℝ → ℝ) {C_Z2 C_f2 : ℝ} (hZ2 : CmLe P 2 Z C_Z2) (hok : GraphOK P Z)
    (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q)) (hf2 : CmLe P 2 f C_f2)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt (fun ε : ℝ => graphF ϱ (some d) P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (linF ϱ (some d) P lam Bhat Φ Z f a) 0 := by
  have hZ1 : CmLe P 1 Z C_Z2 := ⟨hZ2.1.of_le (by norm_cast), fun i hi => hZ2.2 i (by omega)⟩
  have hf1 : CmLe P 1 f C_f2 := ⟨hf2.1.of_le (by norm_cast), fun i hi => hf2.2 i (by omega)⟩
  obtain ⟨hself, hdiff_self, -, -, -⟩ := variation_cut_self ϱ P hP d lam hd hlam Z f hZ2 hok hstrict hf2 a ha
  obtain ⟨hext, hdiff_ext⟩ := variation_cut_ext P lam Bhat Φ hΦ Z f hZ1 hf1 a ha
  have hsum := hself.add hext
  have hAZ_eq : (fun x => graphAZ ϱ (some d) P lam Bhat Φ Z (x, a.2) * f (x, a.2)) =
      fun x =>
        (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2) +
        (Bhat * (a.2 + Z (x, a.2)) + (Φ (x, a.2 + Z (x, a.2))).1) * f (x, a.2) := by
    ext x
    simp only [graphAZ, graphA, selfVel]
    ring
  have hderiv_split : deriv (fun x => graphAZ ϱ (some d) P lam Bhat Φ Z (x, a.2) * f (x, a.2)) a.1 =
      deriv (fun x => (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1 +
      deriv (fun x => (Bhat * (a.2 + Z (x, a.2)) + (Φ (x, a.2 + Z (x, a.2))).1) * f (x, a.2)) a.1 := by
    rw [hAZ_eq, deriv_fun_add hdiff_self hdiff_ext]
  have hsum' : HasDerivAt (fun ε : ℝ => graphF ϱ (some d) P lam Bhat Φ (fun q => Z q + ε * f q) a)
      ((-(lam * deriv (fun x =>
          (Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))).1 * f (x, a.2)) a.1) +
        lam * dxT ϱ (some d) lam P Z (fun q => P.p q.2 * f q) a) +
      (-(lam * deriv (fun x =>
          (Bhat * (a.2 + Z (x, a.2)) + (Φ (x, a.2 + Z (x, a.2))).1) * f (x, a.2)) a.1) +
        divΦ lam Φ (a.1, a.2 + Z a) * f a)) 0 :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => by
      simp only [Pi.add_apply, graphF, graphRHS, graphC, graphA, selfVel]; ring)
  convert hsum' using 1
  simp only [linF, hderiv_split]
  ring

/-- **Lemma `l:variation`** (lines 1055–1075), for the cut-off velocity `K_d`: the derivative of
`ε ↦ 𝓕(Z + ε f)` at `ε = 0` is given by (e:variation). -/
theorem variation_cut (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (d lam Bhat : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (Φ : ℝ × ℝ → ℝ × ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    (Z f : ℝ × ℝ → ℝ) (hZ : SmoothBdd P Z) (hok : GraphOK P Z)
    (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q)) (hf : SmoothBdd P f)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt (fun ε : ℝ => graphF ϱ (some d) P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (linF ϱ (some d) P lam Bhat Φ Z f a) 0 := by
  obtain ⟨_, hZ2⟩ := hZ 2
  obtain ⟨_, hf2⟩ := hf 2
  exact variation_cut_of_CmLe2 ϱ P hP d lam Bhat hd hlam Φ (hΦ.of_le (by simp)) Z f hZ2 hok hstrict hf2 a ha

private lemma Profile.IsStrip.uniqueDiffOn_E {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  rw [hE_eq]
  refine uniqueDiffOn_univ.prod fun y hy => ?_
  rcases hy with h | h
  · exact (uniqueDiffOn_Icc (by linarith [hP.lo_lt_hi]) y h).mono subset_union_left
  · exact (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right

private lemma CmLe_add_smul {P : Profile} (hP : P.IsStrip) {m : ℕ} {Z f : ℝ × ℝ → ℝ}
    {C_Z C_f ε : ℝ} (hZ : CmLe P m Z C_Z) (hf : CmLe P m f C_f) (hε : |ε| ≤ 1)
    (_hCf : 0 ≤ C_f) :
    CmLe P m (fun q => Z q + ε * f q) (C_Z + C_f) := by
  refine ⟨hZ.1.add (contDiffOn_const.mul hf.1), fun i hi q hq => ?_⟩
  have hfun : (fun p => Z p + ε * f p) = Z + (ε • f) := by ext p; simp [smul_eq_mul]
  rw [hfun]
  have hZi : ContDiffWithinAt ℝ i Z (univ ×ˢ P.E) q := (hZ.1.of_le (Nat.cast_le.2 hi)) q hq
  have hfi : ContDiffWithinAt ℝ i f (univ ×ˢ P.E) q := (hf.1.of_le (Nat.cast_le.2 hi)) q hq
  have hadd := iteratedFDerivWithin_add_apply hZi (hfi.const_smul ε) hP.uniqueDiffOn_E hq
  have hsm := iteratedFDerivWithin_const_smul_apply (a := ε) hfi hP.uniqueDiffOn_E hq
  change ‖iteratedFDerivWithin ℝ i (Z + fun p => ε • f p) (univ ×ˢ P.E) q‖ ≤ C_Z + C_f
  rw [hadd]
  change ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q +
    iteratedFDerivWithin ℝ i (ε • f) (univ ×ˢ P.E) q‖ ≤ C_Z + C_f
  rw [hsm]
  calc ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q + ε • iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖
      ≤ ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q‖ +
          ‖ε • iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖ := norm_add_le _ _
    _ = ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q‖ +
          |ε| * ‖iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ C_Z + 1 * C_f := add_le_add (hZ.2 i hi q hq)
        (mul_le_mul hε (hf.2 i hi q hq) (norm_nonneg _) zero_le_one)
    _ = C_Z + C_f := by ring

private lemma SmoothBdd_add_smul {P : Profile} (hP : P.IsStrip) {Z f : ℝ × ℝ → ℝ}
    (hZ : SmoothBdd P Z) (hf : SmoothBdd P f) {ε : ℝ} (hε : |ε| ≤ 1) :
    SmoothBdd P (fun q => Z q + ε * f q) := fun m => by
  obtain ⟨C_Z, hZm⟩ := hZ m
  obtain ⟨C_f, hfm⟩ := hf m
  have hfm' : CmLe P m f (max C_f 0) :=
    ⟨hfm.1, fun i hi q hq => (hfm.2 i hi q hq).trans (le_max_left _ _)⟩
  exact ⟨C_Z + max C_f 0, CmLe_add_smul hP hZm hfm' hε (le_max_right _ _)⟩

private lemma GraphOK.perturb_strict_exists {P : Profile} (hP : P.IsStrip)
    {Z f : ℝ × ℝ → ℝ} {C₀ C₁ : ℝ}
    (hstrict : ∃ ε₀ > 0, GraphOK P (fun q => (1 + ε₀) * Z q))
    (hf0 : CmLe P 0 f C₀) (hf1 : CmLe P 1 f C₁) :
    ∃ δ₁ > 0, δ₁ ≤ 1 ∧ ∀ ε ∈ Ioo (-δ₁) δ₁,
      GraphOK P (fun q => Z q + ε * f q) ∧
      ∃ ε' > 0, GraphOK P (fun q => (1 + ε') * (Z q + ε * f q)) := by
  obtain ⟨ε₀, hε₀, hokε⟩ := hstrict
  let c : ℝ := 1 + ε₀ / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_ge1 : 1 ≤ c := by dsimp only [c]; linarith
  have hstrict' : ∃ η > 0, GraphOK P (fun q => (1 + η) * (c * Z q)) := by
    refine ⟨(ε₀ / 2) / c, by positivity, ?_⟩
    have hfun : (fun q => (1 + (ε₀ / 2) / c) * (c * Z q)) = fun q => (1 + ε₀) * Z q := by
      ext q; dsimp only [c]; field_simp [hc_pos.ne']; ring
    rwa [hfun]
  have hscale_Cm : ∀ {m : ℕ} {C : ℝ}, CmLe P m f C → CmLe P m (fun q => c * f q) (c * max C 0) := by
    intro m C hm
    refine ⟨contDiffOn_const.mul hm.1, fun i hi q hq => ?_⟩
    have hfun : (fun p => c * f p) = c • f := by ext p; simp [smul_eq_mul]
    rw [hfun, iteratedFDerivWithin_const_smul_apply ((hm.1.of_le (Nat.cast_le.2 hi)) q hq)
      hP.uniqueDiffOn_E hq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left ((hm.2 i hi q hq).trans (le_max_left _ _)) hc_pos.le
  obtain ⟨δ₀, hδ₀, hok_c⟩ := GraphOK.perturb_exists hP.lo_pos hP.lo_lt_hi hstrict'
    (hscale_Cm hf0) (hscale_Cm hf1)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, min_le_right _ _, fun ε hε => ?_⟩
  have hε0 : ε ∈ Ioo (-δ₀) δ₀ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hok_scaled : GraphOK P (fun q => c * (Z q + ε * f q)) := by
    have hfun : (fun q => c * (Z q + ε * f q)) = fun q => c * Z q + ε * (c * f q) := by
      ext q; ring
    rw [hfun]; exact hok_c ε hε0
  refine ⟨⟨fun x y hy => ?_, fun x y hy y' hy' hprod => ?_⟩, ⟨ε₀ / 2, by positivity, hok_scaled⟩⟩
  · have h := hok_scaled.small x y hy
    rw [abs_mul, abs_of_pos hc_pos] at h
    nlinarith [abs_nonneg (Z (x, y) + ε * f (x, y))]
  · have h := hok_scaled.lip x y hy y' hy' hprod
    have hsub : c * (Z (x, y) + ε * f (x, y)) - c * (Z (x, y') + ε * f (x, y')) =
        c * ((Z (x, y) + ε * f (x, y)) - (Z (x, y') + ε * f (x, y'))) := by ring
    rw [hsub, abs_mul, abs_of_pos hc_pos] at h
    nlinarith [abs_nonneg ((Z (x, y) + ε * f (x, y)) - (Z (x, y') + ε * f (x, y')))]

/-- Horizontal `C¹` derivative and uniform bounds on `univ ×ˢ P.E` extracted from `CmLe P 1`. -/
private lemma horizontal_deriv_of_CmLe1 {P : Profile} (hP : P.IsStrip) {g : ℝ × ℝ → ℝ}
    {C₀ C₁ : ℝ} (hg0 : CmLe P 0 g C₀) (hg1 : CmLe P 1 g C₁) :
    ContinuousOn g (univ ×ˢ P.E) ∧
    ContinuousOn (fun q : ℝ × ℝ => deriv (fun t => g (t, q.2)) q.1) (univ ×ˢ P.E) ∧
    (∀ y' ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => g (t, y')) (deriv (fun t => g (t, y')) x) x) ∧
    (∀ x : ℝ, ∀ y' ∈ P.E, |g (x, y')| ≤ max C₀ 0) ∧
    (∀ x : ℝ, ∀ y' ∈ P.E, |deriv (fun t => g (t, y')) x| ≤ max C₁ 0) := by
  have hgx_has : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      HasDerivAt (fun t => g (t, q.2)) (fderivWithin ℝ g (univ ×ˢ P.E) q (1, 0)) q.1 := by
    rintro ⟨qx, qy⟩ hq
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (univ ×ˢ P.E) (qx, qy)) (univ ×ˢ P.E) (qx, qy) :=
      (hg1.1.differentiableOn (by simp) (qx, qy) hq).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun t : ℝ => (t, qy)) ((1 : ℝ), (0 : ℝ)) univ qx :=
      ((hasDerivAt_id qx).prodMk (hasDerivAt_const qx qy)).hasDerivWithinAt
    have hm : MapsTo (fun t : ℝ => (t, qy)) univ (univ ×ˢ P.E) := fun _ _ => ⟨trivial, hq.2⟩
    have h1 := hfd.comp_hasDerivWithinAt qx hpath hm
    exact hasDerivWithinAt_univ.1 h1
  have hgx_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      deriv (fun t => g (t, q.2)) q.1 = fderivWithin ℝ g (univ ×ˢ P.E) q (1, 0) :=
    fun q hq => (hgx_has q hq).deriv
  have hgx_hasDeriv : ∀ y' ∈ P.E, ∀ x : ℝ,
      HasDerivAt (fun t => g (t, y')) (deriv (fun t => g (t, y')) x) x := fun y' hy' x => by
    have hd : HasDerivAt (fun t => g (t, y')) (fderivWithin ℝ g (univ ×ˢ P.E) (x, y') (1, 0)) x :=
      hgx_has (x, y') ⟨trivial, hy'⟩
    rw [hd.deriv]; exact hd
  have hgx_cont : ContinuousOn (fun q : ℝ × ℝ => deriv (fun t => g (t, q.2)) q.1) (univ ×ˢ P.E) := by
    have hc : ContinuousOn (fun q : ℝ × ℝ => fderivWithin ℝ g (univ ×ˢ P.E) q (1, 0)) (univ ×ˢ P.E) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hg1.1.continuousOn_fderivWithin hP.uniqueDiffOn_E (by simp))
    exact hc.congr hgx_eq
  refine ⟨hg0.1.continuousOn, hgx_cont, hgx_hasDeriv, ?_, ?_⟩
  · intro x y' hy'
    have h := hg0.2 0 le_rfl (x, y') ⟨trivial, hy'⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · intro x y' hy'
    rw [hgx_eq (x, y') ⟨trivial, hy'⟩]
    have h1 := hg1.2 1 le_rfl (x, y') ⟨trivial, hy'⟩
    rw [norm_iteratedFDerivWithin_one (f := g) (hP.uniqueDiffOn_E (x, y') ⟨trivial, hy'⟩)] at h1
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    calc |fderivWithin ℝ g (univ ×ˢ P.E) (x, y') (1, 0)|
        = ‖fderivWithin ℝ g (univ ×ˢ P.E) (x, y') (1, 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderivWithin ℝ g (univ ×ˢ P.E) (x, y')‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
          (fderivWithin ℝ g (univ ×ˢ P.E) (x, y')).le_opNorm _
      _ ≤ C₁ * 1 := by rw [h10]; exact mul_le_mul_of_nonneg_right h1 zero_le_one
      _ = C₁ := mul_one C₁
      _ ≤ max C₁ 0 := le_max_left _ _

/-- **Lemma `l:variation`** for the full velocity, under `C^2` bounds on `Z, f` and `C^1` on `Φ`. -/
private lemma variation_full_of_CmLe2 (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (lam Bhat : ℝ)
    (hlam : 0 < lam) (Φ : ℝ × ℝ → ℝ × ℝ) (hΦ : ContDiff ℝ (1 : ℕ) Φ)
    (Z f : ℝ × ℝ → ℝ) {C_Z2 C_f2 : ℝ} (hZ2 : CmLe P 2 Z C_Z2) (hok : GraphOK P Z)
    (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q)) (hf2 : CmLe P 2 f C_f2)
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt (fun ε : ℝ => graphF ϱ none P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (linF ϱ none P lam Bhat Φ Z f a) 0 := by
  have _ := hok
  let C_Z0 := C_Z2; let C_Z1 := C_Z2; let C_f0 := C_f2; let C_f1 := C_f2
  have hZ0 : CmLe P 0 Z C_Z0 := ⟨hZ2.1.of_le (by norm_cast), fun i hi => hZ2.2 i (by omega)⟩
  have hZ1 : CmLe P 1 Z C_Z1 := ⟨hZ2.1.of_le (by norm_cast), fun i hi => hZ2.2 i (by omega)⟩
  have hf0 : CmLe P 0 f C_f0 := ⟨hf2.1.of_le (by norm_cast), fun i hi => hf2.2 i (by omega)⟩
  have hf1 : CmLe P 1 f C_f1 := ⟨hf2.1.of_le (by norm_cast), fun i hi => hf2.2 i (by omega)⟩
  obtain ⟨δ₁, hδ₁, hδ₁_le1, hok_strict⟩ := GraphOK.perturb_strict_exists hP hstrict hf0 hf1
  obtain ⟨Mp, hMp1, hMp⟩ := hP.p_bounded
  have hMp_nn : 0 ≤ Mp := by linarith
  have hE_meas : MeasurableSet P.E := by
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
      Subset.antisymm P.E_subset_union
        (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
    rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hE_sub : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => by
    rcases P.E_subset_union hy with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
  have hhi_nn : 0 ≤ P.hi := by linarith [hP.lo_pos, hP.lo_lt_hi]
  have hE_fin : volume P.E ≠ ⊤ := (lt_of_le_of_lt (measure_mono hE_sub) measure_Icc_lt_top).ne
  let R : ℝ := max 1 (P.hi + P.lo / 2)
  have hR : 1 ≤ R := le_max_left _ _
  let d₀ : ℝ := max 1 (4 * R + 1)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let W : ℝ → ℝ × ℝ → ℝ := fun ε q => Z q + ε * f q
  have hε_le1 : ∀ ε ∈ Ioo (-δ₁) δ₁, |ε| ≤ 1 := fun ε hε =>
    ((abs_lt.2 hε).le).trans hδ₁_le1
  have hW_Cm : ∀ (m : ℕ) {C_Zm C_fm : ℝ}, CmLe P m Z C_Zm → CmLe P m f C_fm →
      ∀ ε ∈ Ioo (-δ₁) δ₁, CmLe P m (W ε) (C_Zm + max C_fm 0) := fun m C_Zm C_fm hZm hfm ε hε =>
    CmLe_add_smul hP hZm ⟨hfm.1, fun i hi q hq => (hfm.2 i hi q hq).trans (le_max_left _ _)⟩
      (hε_le1 ε hε) (le_max_right _ _)
  let MW0 : ℝ := max (C_Z0 + max C_f0 0) 0
  let MW1 : ℝ := max (C_Z1 + max C_f1 0) 0
  let Mf0 : ℝ := max C_f0 0
  let Mf1 : ℝ := max C_f1 0
  have hW_reg : ∀ ε ∈ Ioo (-δ₁) δ₁,
      ContinuousOn (W ε) (univ ×ˢ P.E) ∧
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun t => W ε (t, q.2)) q.1) (univ ×ˢ P.E) ∧
      (∀ y' ∈ P.E, ∀ x : ℝ, HasDerivAt (fun t => W ε (t, y')) (deriv (fun t => W ε (t, y')) x) x) ∧
      (∀ x : ℝ, ∀ y' ∈ P.E, |W ε (x, y')| ≤ MW0) ∧
      (∀ x : ℝ, ∀ y' ∈ P.E, |deriv (fun t => W ε (t, y')) x| ≤ MW1) :=
    fun ε hε => horizontal_deriv_of_CmLe1 hP (hW_Cm 0 hZ0 hf0 ε hε) (hW_Cm 1 hZ1 hf1 ε hε)
  have hf_reg := horizontal_deriv_of_CmLe1 hP hf0 hf1
  have hY_bdd : ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ x : ℝ, ∀ y' ∈ P.E, |y' + W ε (x, y')| ≤ R := by
    intro ε hε x y' hy'
    have hy_le : |y'| ≤ P.hi := abs_le.2 (hE_sub hy')
    have hW_le : |W ε (x, y')| ≤ P.lo / 2 := (hok_strict ε hε).1.small x y' hy'
    exact (abs_add_le y' (W ε (x, y'))).trans ((add_le_add hy_le hW_le).trans (le_max_right _ _))
  -- Integral of `P.p` over `P.E` is 0
  have hint_p_E : ∫ y' in P.E, P.p y' = 0 := by
    have hcompl : ∀ y' ∈ P.Eᶜ, P.p y' = 0 := fun y' hy' =>
      hP.p_eq_zero_of_abs fun hmem => hy' (by
        rcases le_total 0 y' with h0 | h0
        · rw [abs_of_nonneg h0] at hmem
          exact P.Icc_pos_subset_E hP.lo_pos ⟨hmem.1.le, hmem.2.le⟩
        · rw [abs_of_nonpos h0] at hmem
          exact P.Icc_neg_subset_E hP.lo_pos ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hP.integral_p_eq_zero]
  -- (A1) Uniform `O(1/d)` Cauchy bound for `u₁_d(ε, x) = (graphVel (some d) (W ε) (x, a.2)).1`
  let u₁ : ℝ → ℝ × ℝ → ℝ := fun d p =>
    (graphVel ϱ (some d) P lam (W p.1) (p.2, a.2)).1
  have hu₁_eq : ∀ d > 0, ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ x : ℝ,
      u₁ d (ε, x) = Tcut ϱ d lam P (W ε) (fun q => P.p q.2) (x, a.2) := fun d hd ε hε x => by
    dsimp only [u₁]
    rw [Vgraph_cut_of_CmLe ϱ P hP d lam hd hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hε) (hok_strict ε hε).1 (x, a.2) ha]
  obtain ⟨C₁, hC₁, hT₁⟩ := FullTail.TcutRaw_diff_le ϱ hE_meas hE_sub hhi_nn hlam hR hMp_nn le_rfl
  have hu₁_cauchy : ∀ d₁ ≥ d₀, ∀ d₂ ≥ d₀, ∀ p ∈ Ioo (-δ₁) δ₁ ×ˢ (univ : Set ℝ),
      |u₁ d₁ p - u₁ d₂ p| ≤ C₁ * (1 / d₁ + 1 / d₂) := by
    intro d₁ hd₁ d₂ hd₂ ⟨ε, x⟩ hp
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₀_pos hd₂
    rw [hu₁_eq d₁ hd₁_pos ε hp.1 x, hu₁_eq d₂ hd₂_pos ε hp.1 x]
    exact hT₁ hd₁ hd₂ (hW_reg ε hp.1).1 (hP.p_continuous.comp continuous_snd).continuousOn
      (hY_bdd ε hp.1) (fun _ y' _ => hMp y')
      (Φ_Q := fun _ => 0) (fun t => by simpa [hint_p_E] using hasDerivAt_const t (0 : ℝ))
      (fun _ => by simp) ha
      (Tcut_integrable_p_and_pZx ϱ P hP d₁ lam hd₁_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (x, a.2)).1
      (Tcut_integrable_p_and_pZx ϱ P hP d₂ lam hd₂_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (x, a.2)).1
  obtain ⟨hu₁_tend, hu₁_err, _⟩ :=
    FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv hC₁ hd₀_pos hu₁_cauchy
  -- (A2) Uniform `O(1/d)` Cauchy bound for `∂_x u₁_d(ε, x)`
  let du₁ : ℝ → ℝ × ℝ → ℝ := fun d p => deriv (fun t => u₁ d (p.1, t)) p.2
  obtain ⟨C₁', hC₁', hDT₁⟩ :=
    FullTail.TcutRaw_diff_hasDerivAt_and_le ϱ hE_meas hE_sub hhi_nn hlam hR (by positivity : 0 ≤ MW1) hMp_nn
  have hdu₁_cauchy : ∀ d₁ ≥ d₀, ∀ d₂ ≥ d₀, ∀ p ∈ Ioo (-δ₁) δ₁ ×ˢ (univ : Set ℝ),
      |du₁ d₁ p - du₁ d₂ p| ≤ C₁' * (1 / d₁ + 1 / d₂) := by
    intro d₁ hd₁ d₂ hd₂ ⟨ε, x⟩ hp
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₀_pos hd₂
    have hr := hW_reg ε hp.1
    obtain ⟨D, hD, hDle⟩ := hDT₁ hd₁ hd₂ hr.1 hr.2.1
      (q := fun q => P.p q.2) (q_x := fun _ => 0)
      (hP.p_continuous.comp continuous_snd).continuousOn continuousOn_const
      hr.2.2.1 (fun y' _ t => hasDerivAt_const t (P.p y'))
      (hY_bdd ε hp.1) hr.2.2.2.2 (fun _ y' _ => hMp y') (fun _ _ _ => by simp [hMp_nn]) ha
      (fun t => (Tcut_integrable_p_and_pZx ϱ P hP d₁ lam hd₁_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (t, a.2)).1)
      (fun t => (Tcut_integrable_p_and_pZx ϱ P hP d₂ lam hd₂_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (t, a.2)).1)
    have hdiff₁ := (variation_cut_self ϱ P hP d₁ lam hd₁_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hp.1)
      (hok_strict ε hp.1).1 (hok_strict ε hp.1).2 hf2 (x, a.2) ha).2.2.1
    have hdiff₂ := (variation_cut_self ϱ P hP d₂ lam hd₂_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hp.1)
      (hok_strict ε hp.1).1 (hok_strict ε hp.1).2 hf2 (x, a.2) ha).2.2.1
    have hfun : (fun t =>
          (∫ x', ∫ y' in P.E, Gcut ϱ d₁ ((t - x') / lam, a.2 - y' + W ε (t, a.2) - W ε (x', y')) * P.p y' / lam) -
          (∫ x', ∫ y' in P.E, Gcut ϱ d₂ ((t - x') / lam, a.2 - y' + W ε (t, a.2) - W ε (x', y')) * P.p y' / lam)) =
        fun t => u₁ d₁ (ε, t) - u₁ d₂ (ε, t) := by
      ext t; rw [hu₁_eq d₁ hd₁_pos ε hp.1 t, hu₁_eq d₂ hd₂_pos ε hp.1 t]; rfl
    rw [hfun] at hD
    have hDeq : D = du₁ d₁ (ε, x) - du₁ d₂ (ε, x) :=
      hD.unique (hdiff₁.hasDerivAt.sub hdiff₂.hasDerivAt)
    rwa [← hDeq]
  obtain ⟨_, hdu₁_err, hdu₁_unif⟩ :=
    FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv hC₁' hd₀_pos hdu₁_cauchy
  -- (B) Uniform `O(1/d)` Cauchy bound for `u₂_d(ε, x) = (graphVel (some d) (W ε) (x, a.2)).2`
  let u₂ : ℝ → ℝ × ℝ → ℝ := fun d p =>
    (graphVel ϱ (some d) P lam (W p.1) (p.2, a.2)).2
  have hu₂_eq : ∀ d > 0, ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ x : ℝ,
      u₂ d (ε, x) = lam * Tcut ϱ d lam P (W ε) (fun q => P.p q.2 * deriv (fun t => W ε (t, q.2)) q.1) (x, a.2) :=
    fun d hd ε hε x => by
      dsimp only [u₂]
      rw [Vgraph_cut_of_CmLe ϱ P hP d lam hd hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hε) (hok_strict ε hε).1 (x, a.2) ha]
  obtain ⟨C₂, hC₂, hT₂⟩ := FullTail.TcutRaw_diff_le ϱ hE_meas hE_sub hhi_nn hlam hR
    (by positivity : 0 ≤ Mp * MW1) (by positivity : 0 ≤ Mp * MW0 * (2 * P.hi))
  have hu₂_cauchy : ∀ d₁ ≥ d₀, ∀ d₂ ≥ d₀, ∀ p ∈ Ioo (-δ₁) δ₁ ×ˢ (univ : Set ℝ),
      |u₂ d₁ p - u₂ d₂ p| ≤ (lam * C₂) * (1 / d₁ + 1 / d₂) := by
    intro d₁ hd₁ d₂ hd₂ ⟨ε, x⟩ hp
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₀_pos hd₂
    have hr := hW_reg ε hp.1
    rw [hu₂_eq d₁ hd₁_pos ε hp.1 x, hu₂_eq d₂ hd₂_pos ε hp.1 x, ← mul_sub, abs_mul, abs_of_pos hlam]
    have hΦ_deriv : ∀ t : ℝ, HasDerivAt (fun s => ∫ y' in P.E, P.p y' * W ε (s, y'))
        (∫ y' in P.E, P.p y' * deriv (fun s => W ε (s, y')) t) t := fun t => by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume.restrict P.E)
        (s := univ) univ_mem
        (F := fun s y' => P.p y' * W ε (s, y'))
        (F' := fun s y' => P.p y' * deriv (fun r => W ε (r, y')) s)
        (bound := fun _ => Mp * MW1)
        (Filter.Eventually.of_forall fun s =>
          (hP.p_continuous.continuousOn.mul
            (hr.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩))).aestronglyMeasurable hE_meas)
        ((integrableOn_const (hs := hE_fin) (C := Mp * MW0)).mono'
          ((hP.p_continuous.continuousOn.mul
            (hr.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩))).aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMp y') (hr.2.2.2.1 t y' hy') (abs_nonneg _) hMp_nn)))
        ((hP.p_continuous.continuousOn.mul
          (hr.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩))).aestronglyMeasurable hE_meas)
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' s _ => by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMp y') (hr.2.2.2.2 s y' hy') (abs_nonneg _) hMp_nn))
        (integrableOn_const (hs := hE_fin))
        ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' s _ =>
          (hr.2.2.1 y' hy' s).const_mul (P.p y')))
      exact h.2
    have hΦ_bdd : ∀ t : ℝ, |∫ y' in P.E, P.p y' * W ε (t, y')| ≤ Mp * MW0 * (2 * P.hi) := fun t => by
      have h1 := MeasureTheory.norm_integral_le_integral_norm
        (f := fun y' => P.p y' * W ε (t, y')) (μ := volume.restrict P.E)
      have hint_n : IntegrableOn (fun y' => ‖P.p y' * W ε (t, y')‖) P.E volume :=
        (integrableOn_const (hs := hE_fin) (C := Mp * MW0)).mono'
          (((hP.p_continuous.continuousOn.mul
            (hr.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y' hy' => ⟨trivial, hy'⟩))).norm).aestronglyMeasurable hE_meas)
          ((ae_restrict_iff' hE_meas).2 (Filter.Eventually.of_forall fun y' hy' => by
            rw [norm_norm, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hMp y') (hr.2.2.2.1 t y' hy') (abs_nonneg _) hMp_nn))
      have hμE : (volume P.E).toReal ≤ 2 * P.hi := by
        calc (volume P.E).toReal ≤ (volume (Icc (-P.hi) P.hi)).toReal :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hE_sub)
          _ = 2 * P.hi := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ∫ _ in P.E, (Mp * MW0) :=
            h1.trans (MeasureTheory.setIntegral_mono_on hint_n (integrableOn_const (hs := hE_fin)) hE_meas
              fun y' hy' => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMp y') (hr.2.2.2.1 t y' hy') (abs_nonneg _) hMp_nn)
        _ = (volume P.E).toReal * (Mp * MW0) := by rw [MeasureTheory.setIntegral_const, Measure.real_def, smul_eq_mul]
        _ ≤ (2 * P.hi) * (Mp * MW0) := mul_le_mul_of_nonneg_right hμE (by positivity)
        _ = Mp * MW0 * (2 * P.hi) := by ring
    have hbd := hT₂ hd₁ hd₂ hr.1
      (q := fun q => P.p q.2 * deriv (fun t => W ε (t, q.2)) q.1)
      ((hP.p_continuous.comp continuous_snd).continuousOn.mul hr.2.1)
      (hY_bdd ε hp.1)
      (fun t y' hy' => by rw [abs_mul]; exact mul_le_mul (hMp y') (hr.2.2.2.2 t y' hy') (abs_nonneg _) hMp_nn)
      hΦ_deriv hΦ_bdd ha
      (Tcut_integrable_p_and_pZx ϱ P hP d₁ lam hd₁_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (x, a.2)).2
      (Tcut_integrable_p_and_pZx ϱ P hP d₂ lam hd₂_pos hlam (W ε) (hW_Cm 1 hZ1 hf1 ε hp.1) (hok_strict ε hp.1).1 (x, a.2)).2
    calc lam * |_ - _| ≤ lam * (C₂ * (1 / d₁ + 1 / d₂)) := mul_le_mul_of_nonneg_left hbd hlam.le
      _ = (lam * C₂) * (1 / d₁ + 1 / d₂) := by ring
  obtain ⟨hu₂_tend, _, _⟩ :=
    FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (by positivity : 0 ≤ lam * C₂) hd₀_pos hu₂_cauchy
  -- Identify `graphVel ϱ none P lam (W ε) (x, a.2)` with `(limUnder u₁, limUnder u₂)`
  have hvel_tend : ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ x : ℝ,
      Tendsto (fun d : ℝ => graphVel ϱ (some d) P lam (W ε) (x, a.2)) atTop
        (𝓝 (limUnder atTop (fun d => u₁ d (ε, x)), limUnder atTop (fun d => u₂ d (ε, x)))) :=
    fun ε hε x => (hu₁_tend (ε, x) ⟨hε, trivial⟩).prodMk_nhds (hu₂_tend (ε, x) ⟨hε, trivial⟩)
  have hvel_none : ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ x : ℝ,
      graphVel ϱ none P lam (W ε) (x, a.2) =
        (limUnder atTop (fun d => u₁ d (ε, x)), limUnder atTop (fun d => u₂ d (ε, x))) :=
    fun ε hε x => (hvel_tend ε hε x).limUnder_eq
  -- Horizontal derivative of `u₁_∞(ε, ·)` equals `limUnder du₁`
  have hu₁_none_deriv : ∀ ε ∈ Ioo (-δ₁) δ₁,
      HasDerivAt (fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1)
        (limUnder atTop (fun d => du₁ d (ε, a.1))) a.1 := by
    intro ε hε
    have hfun : (fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1) =
        fun x => limUnder atTop (fun d => u₁ d (ε, x)) := by
      ext x; rw [hvel_none ε hε x]
    rw [hfun]
    have hslice_unif : TendstoUniformlyOn (fun d x => du₁ d (ε, x))
        (fun x => limUnder atTop (fun d => du₁ d (ε, x))) atTop univ := by
      rw [Metric.tendstoUniformlyOn_iff] at hdu₁_unif ⊢
      intro r hr
      filter_upwards [hdu₁_unif r hr] with d hd x _
      exact hd (ε, x) ⟨hε, trivial⟩
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_univ hslice_unif ?_
      (fun x _ => hu₁_tend (ε, x) ⟨hε, trivial⟩) trivial
    filter_upwards [Ici_mem_atTop d₀] with d hd x _
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
    exact (variation_cut_self ϱ P hP d lam hd_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hε)
      (hok_strict ε hε).1 (hok_strict ε hε).2 hf2 (x, a.2) ha).2.2.1.hasDerivAt
  -- (C) Uniform `O(1/d)` Cauchy bound for `dxT (some d) (W ε) (P.p * f) a`
  let dt : ℝ → ℝ → ℝ := fun d ε => dxT ϱ (some d) lam P (W ε) (fun q => P.p q.2 * f q) a
  obtain ⟨C₃, hC₃, hDT₃⟩ :=
    FullTail.TcutRaw_diff_hasDerivAt_and_le ϱ hE_meas hE_sub hhi_nn hlam hR
      (by positivity : 0 ≤ MW1) (by positivity : 0 ≤ Mp * max Mf0 Mf1)
  have hdt_cauchy : ∀ d₁ ≥ d₀, ∀ d₂ ≥ d₀, ∀ ε ∈ Ioo (-δ₁) δ₁,
      |dt d₁ ε - dt d₂ ε| ≤ C₃ * (1 / d₁ + 1 / d₂) := by
    intro d₁ hd₁ d₂ hd₂ ε hε
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₀_pos hd₂
    have hr := hW_reg ε hε
    have hself₁ := variation_cut_self ϱ P hP d₁ lam hd₁_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hε)
      (hok_strict ε hε).1 (hok_strict ε hε).2 hf2 a ha
    have hself₂ := variation_cut_self ϱ P hP d₂ lam hd₂_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hε)
      (hok_strict ε hε).1 (hok_strict ε hε).2 hf2 a ha
    obtain ⟨D, hD, hDle⟩ := hDT₃ hd₁ hd₂ hr.1 hr.2.1
      (q := fun q => P.p q.2 * f q) (q_x := fun q => P.p q.2 * deriv (fun t => f (t, q.2)) q.1)
      ((hP.p_continuous.comp continuous_snd).continuousOn.mul hf_reg.1)
      ((hP.p_continuous.comp continuous_snd).continuousOn.mul hf_reg.2.1)
      hr.2.2.1 (fun y' hy' t => (hf_reg.2.2.1 y' hy' t).const_mul (P.p y'))
      (hY_bdd ε hε) hr.2.2.2.2
      (fun t y' hy' => by
        rw [abs_mul]; exact mul_le_mul (hMp y') ((hf_reg.2.2.2.1 t y' hy').trans (le_max_left _ _)) (abs_nonneg _) hMp_nn)
      (fun t y' hy' => by
        rw [abs_mul]; exact mul_le_mul (hMp y') ((hf_reg.2.2.2.2 t y' hy').trans (le_max_right _ _)) (abs_nonneg _) hMp_nn)
      ha hself₁.2.2.2.2 hself₂.2.2.2.2
    have hDeq : D = dt d₁ ε - dt d₂ ε :=
      hD.unique (hself₁.2.2.2.1.hasDerivAt.sub hself₂.2.2.2.1.hasDerivAt)
    rwa [← hDeq]
  obtain ⟨_, hdt_err, _⟩ :=
    FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv hC₃ hd₀_pos hdt_cauchy
  -- Combine uniform bounds to get `TendstoUniformlyOn (linF (some d)) (linF none)` on `Ioo (-δ₁) δ₁`
  have hlin_unif : TendstoUniformlyOn
      (fun d ε => linF ϱ (some d) P lam Bhat Φ (W ε) f a)
      (fun ε => linF ϱ none P lam Bhat Φ (W ε) f a) atTop (Ioo (-δ₁) δ₁) := by
    let C_tot : ℝ := lam * (C₁' * |f a| + C₁ * |deriv (fun x => f (x, a.2)) a.1| + C₃)
    have hCtot_nn : 0 ≤ C_tot := by positivity
    have hlin_err : ∀ d ≥ d₀, ∀ ε ∈ Ioo (-δ₁) δ₁,
        |linF ϱ (some d) P lam Bhat Φ (W ε) f a - linF ϱ none P lam Bhat Φ (W ε) f a| ≤ C_tot / d := by
      intro d hd ε hε
      have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
      have hdiff_ext := (variation_cut_ext P lam Bhat Φ hΦ (W ε) f (hW_Cm 1 hZ1 hf1 ε hε) hf1 a ha).2
      have hdiff_u1_d : DifferentiableAt ℝ (fun x => (graphVel ϱ (some d) P lam (W ε) (x, a.2)).1) a.1 :=
        (variation_cut_self ϱ P hP d lam hd_pos hlam (W ε) f (hW_Cm 2 hZ2 hf2 ε hε)
          (hok_strict ε hε).1 (hok_strict ε hε).2 hf2 a ha).2.2.1
      have hdiff_u1_inf : DifferentiableAt ℝ (fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1) a.1 :=
        (hu₁_none_deriv ε hε).differentiableAt
      have hdiff_f : DifferentiableAt ℝ (fun x => f (x, a.2)) a.1 :=
        (hf_reg.2.2.1 a.2 ha a.1).differentiableAt
      have hsplit_d : deriv (fun x => graphAZ ϱ (some d) P lam Bhat Φ (W ε) (x, a.2) * f (x, a.2)) a.1 =
          deriv (fun x => (graphVel ϱ (some d) P lam (W ε) (x, a.2)).1 * f (x, a.2)) a.1 +
          deriv (fun x => (Bhat * (a.2 + W ε (x, a.2)) + (Φ (x, a.2 + W ε (x, a.2))).1) * f (x, a.2)) a.1 := by
        have heq : (fun x => graphAZ ϱ (some d) P lam Bhat Φ (W ε) (x, a.2) * f (x, a.2)) =
            fun x => (graphVel ϱ (some d) P lam (W ε) (x, a.2)).1 * f (x, a.2) +
              (Bhat * (a.2 + W ε (x, a.2)) + (Φ (x, a.2 + W ε (x, a.2))).1) * f (x, a.2) := by
          ext x; simp only [graphAZ, graphA, graphVel]; ring
        rw [heq, deriv_fun_add (hdiff_u1_d.fun_mul hdiff_f) hdiff_ext]
      have hsplit_inf : deriv (fun x => graphAZ ϱ none P lam Bhat Φ (W ε) (x, a.2) * f (x, a.2)) a.1 =
          deriv (fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1 * f (x, a.2)) a.1 +
          deriv (fun x => (Bhat * (a.2 + W ε (x, a.2)) + (Φ (x, a.2 + W ε (x, a.2))).1) * f (x, a.2)) a.1 := by
        have heq : (fun x => graphAZ ϱ none P lam Bhat Φ (W ε) (x, a.2) * f (x, a.2)) =
            fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1 * f (x, a.2) +
              (Bhat * (a.2 + W ε (x, a.2)) + (Φ (x, a.2 + W ε (x, a.2))).1) * f (x, a.2) := by
          ext x; simp only [graphAZ, graphA, graphVel]; ring
        rw [heq, deriv_fun_add (hdiff_u1_inf.fun_mul hdiff_f) hdiff_ext]
      have hprod_d : deriv (fun x => (graphVel ϱ (some d) P lam (W ε) (x, a.2)).1 * f (x, a.2)) a.1 =
          du₁ d (ε, a.1) * f a + u₁ d (ε, a.1) * deriv (fun x => f (x, a.2)) a.1 :=
        (hdiff_u1_d.hasDerivAt.mul hdiff_f.hasDerivAt).deriv
      have hprod_inf : deriv (fun x => (graphVel ϱ none P lam (W ε) (x, a.2)).1 * f (x, a.2)) a.1 =
          limUnder atTop (fun d => du₁ d (ε, a.1)) * f a +
          limUnder atTop (fun d => u₁ d (ε, a.1)) * deriv (fun x => f (x, a.2)) a.1 := by
        have h := ((hu₁_none_deriv ε hε).mul hdiff_f.hasDerivAt).deriv
        rw [hvel_none ε hε a.1] at h
        exact h
      have hdiff_lin : linF ϱ (some d) P lam Bhat Φ (W ε) f a - linF ϱ none P lam Bhat Φ (W ε) f a =
          lam * (-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a -
            (u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1 +
            (dt d ε - limUnder atTop (fun d' => dt d' ε))) := by
        simp only [linF, hsplit_d, hsplit_inf, hprod_d, hprod_inf]
        change _ = lam * (-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a -
            (u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1 +
            (dxT ϱ (some d) lam P (W ε) (fun q => P.p q.2 * f q) a -
              dxT ϱ none lam P (W ε) (fun q => P.p q.2 * f q) a))
        ring
      rw [hdiff_lin, abs_mul, abs_of_pos hlam]
      have he1 := hdu₁_err d hd (ε, a.1) ⟨hε, trivial⟩
      have he2 := hu₁_err d hd (ε, a.1) ⟨hε, trivial⟩
      have he3 := hdt_err d hd ε hε
      have htri : |-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a -
            (u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1 +
            (dt d ε - limUnder atTop (fun d' => dt d' ε))| ≤
          (C₁' * |f a| + C₁ * |deriv (fun x => f (x, a.2)) a.1| + C₃) / d := by
        have h1 : |-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a| ≤ C₁' / d * |f a| := by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
        have h2 : |(u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1| ≤
            C₁ / d * |deriv (fun x => f (x, a.2)) a.1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
        have hsum1 := abs_add_le
          (-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a -
            (u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1)
          (dt d ε - limUnder atTop (fun d' => dt d' ε))
        have hsum2 := abs_sub
          (-(du₁ d (ε, a.1) - limUnder atTop (fun d' => du₁ d' (ε, a.1))) * f a)
          ((u₁ d (ε, a.1) - limUnder atTop (fun d' => u₁ d' (ε, a.1))) * deriv (fun x => f (x, a.2)) a.1)
        linarith [show C₁' / d * |f a| + C₁ / d * |deriv (fun x => f (x, a.2)) a.1| + C₃ / d =
          (C₁' * |f a| + C₁ * |deriv (fun x => f (x, a.2)) a.1| + C₃) / d by ring]
      calc lam * |_| ≤ lam * ((C₁' * |f a| + C₁ * |deriv (fun x => f (x, a.2)) a.1| + C₃) / d) :=
            mul_le_mul_of_nonneg_left htri hlam.le
        _ = C_tot / d := by dsimp only [C_tot]; ring
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr
    filter_upwards [Ici_mem_atTop (max d₀ (2 * C_tot / r + 1))] with d hd ε hε
    rw [mem_Ici] at hd
    have hd0 : d₀ ≤ d := le_trans (le_max_left _ _) hd
    have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd0
    rw [Real.dist_eq, abs_sub_comm]
    calc |linF ϱ (some d) P lam Bhat Φ (W ε) f a - linF ϱ none P lam Bhat Φ (W ε) f a|
        ≤ C_tot / d := hlin_err d hd0 ε hε
      _ < r := by
          rw [div_lt_iff₀ hd_pos]
          have h2 : 2 * C_tot / r + 1 ≤ d := le_trans (le_max_right _ _) hd
          have h3 : 2 * C_tot < r * d := by
            have := (div_lt_iff₀ hr).1 (by linarith : 2 * C_tot / r < d); linarith
          linarith
  -- Apply `hasDerivAt_of_tendstoUniformlyOn` to `F_d ε = graphF (some d) (W ε) a` on `Ioo (-δ₁) δ₁`
  have hmain := hasDerivAt_of_tendstoUniformlyOn
    (f := fun d ε => graphF ϱ (some d) P lam Bhat Φ (W ε) a)
    (g := fun ε => graphF ϱ none P lam Bhat Φ (W ε) a)
    (f' := fun d ε => linF ϱ (some d) P lam Bhat Φ (W ε) f a)
    (g' := fun ε => linF ϱ none P lam Bhat Φ (W ε) f a)
    isOpen_Ioo hlin_unif
    (by
      filter_upwards [Ici_mem_atTop d₀] with d hd ε hε
      have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
      have hcut := variation_cut_of_CmLe2 ϱ P hP d lam Bhat hd_pos hlam Φ hΦ (W ε) f
        (hW_Cm 2 hZ2 hf2 ε hε) (hok_strict ε hε).1 (hok_strict ε hε).2 hf2 a ha
      rw [← sub_self ε] at hcut
      have hshift : HasDerivAt (fun s : ℝ => s - ε) 1 ε := (hasDerivAt_id ε).sub_const ε
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - ε) ε hcut hshift
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      simp only [Function.comp_def]
      congr 1; ext q; dsimp only [W]; ring)
    (fun ε hε => by
      have h1 := hu₁_tend (ε, a.1) ⟨hε, trivial⟩
      have h2 := hu₂_tend (ε, a.1) ⟨hε, trivial⟩
      have heq : ∀ d : ℝ,
          graphF ϱ (some d) P lam Bhat Φ (W ε) a =
            (u₂ d (ε, a.1) + (Φ (a.1, a.2 + W ε a)).2) -
            lam * (u₁ d (ε, a.1) + Bhat * (a.2 + W ε a) + (Φ (a.1, a.2 + W ε a)).1) *
              deriv (fun x => W ε (x, a.2)) a.1 := fun _ => rfl
      have hlim_eq :
          graphF ϱ none P lam Bhat Φ (W ε) a =
            (limUnder atTop (fun d => u₂ d (ε, a.1)) + (Φ (a.1, a.2 + W ε a)).2) -
            lam * (limUnder atTop (fun d => u₁ d (ε, a.1)) + Bhat * (a.2 + W ε a) +
              (Φ (a.1, a.2 + W ε a)).1) * deriv (fun x => W ε (x, a.2)) a.1 := by
        have hvn := hvel_none ε hε a.1
        change (graphVel ϱ none P lam (W ε) (a.1, a.2)).2 + (Φ (a.1, a.2 + W ε a)).2 -
            lam * ((graphVel ϱ none P lam (W ε) (a.1, a.2)).1 + Bhat * (a.2 + W ε a) +
              (Φ (a.1, a.2 + W ε a)).1) * deriv (fun x => W ε (x, a.2)) a.1 = _
        rw [hvn]
      simp_rw [heq, hlim_eq]
      exact (h2.add tendsto_const_nhds).sub
        (((((h1.add tendsto_const_nhds).add tendsto_const_nhds).const_mul lam)).mul tendsto_const_nhds))
    ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
  simpa only [W, zero_mul, add_zero] using hmain

/-- **Lemma `l:variation`** for the full velocity on the cylinder of period `2πN`. -/
theorem variation_full (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (N lam Bhat : ℝ)
    (hN : 0 < N) (hlam : 0 < lam) (Φ : ℝ × ℝ → ℝ × ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hΦper : PerX N Φ)
    (Z f : ℝ × ℝ → ℝ) (hZ : SmoothBdd P Z) (hZper : PerX N Z) (hok : GraphOK P Z)
    (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q)) (hf : SmoothBdd P f)
    (hfper : PerX N f) (a : ℝ × ℝ) (ha : a.2 ∈ P.E) :
    HasDerivAt (fun ε : ℝ => graphF ϱ none P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (linF ϱ none P lam Bhat Φ Z f a) 0 := by
  have _ := hN; have _ := hΦper; have _ := hZper; have _ := hfper
  obtain ⟨_, hZ2⟩ := hZ 2
  obtain ⟨_, hf2⟩ := hf 2
  exact variation_full_of_CmLe2 ϱ P hP lam Bhat hlam Φ (hΦ.of_le (by simp)) Z f hZ2 hok hstrict hf2 a ha

/-- The horizontal velocity `U = |D_y|^{-1} p` of the flat shear on the line,
`U(y) = -(1/π) ∫ log|y - z| p(z) dz`. -/
def stripU (P : Profile) (y : ℝ) : ℝ := -(1 / π) * ∫ z, log |y - z| * P.p z

/-- The limit defining the full velocity exists for the flat shear and is `(U(Y), 0)`
(end of the proof of Lemma `l:variation`; the cut-off velocities converge by line 1093). -/
theorem fullVel_flat (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (z : ℝ × ℝ) :
    Tendsto (fun d : ℝ => Kd ϱ d (fun w => P.b w.2) z) atTop (𝓝 (stripU P z.2, 0)) := by
  obtain ⟨Mp, hMp1, hMp⟩ := hP.p_bounded
  let f : ℝ × ℝ → ℝ := fun w => P.b w.2
  let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun w => (-P.p w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_cont : Continuous f := hP.b_smooth.continuous.comp continuous_snd
  have hf'_cont : Continuous f' :=
    (hP.p_continuous.comp continuous_snd).neg.smul continuous_const
  have hf_bdd : ∀ w, |f w| ≤ Mp := fun w => by
    have hr := hP.b_range w.2
    rw [abs_of_nonneg hr.1]; exact hr.2.trans hMp1
  have hf'_bdd : ∀ w, ‖f' w‖ ≤ Mp := fun w => by
    simp only [f', norm_smul, Real.norm_eq_abs, abs_neg]
    calc |P.p w.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ Mp * 1 := mul_le_mul (hMp w.2) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _) (by positivity)
      _ = Mp := mul_one Mp
  have hf_diff : ∀ w, HasFDerivAt f (f' w) w := fun w =>
    (hP.b_hasDerivAt w.2).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  -- Rewrite `Kd ϱ d f z` for `d > 0`
  have hKd : ∀ d : ℝ, 0 < d →
      Kd ϱ d f z = (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * P.p z'.2, 0) := by
    intro d hd
    rw [NearPot.Kd_eq_integral_fderiv ϱ hd Mp hf_cont hf'_cont hf_bdd hf'_bdd hf_diff z]
    ext
    · simp only [f', smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_neg,
        MeasureTheory.integral_neg, neg_neg]
    · simp only [f', smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
        MeasureTheory.integral_zero]
  -- Simplify the first component for `d ≥ d₀ := 2 * (|z.2| + P.hi + 1)`
  let R : ℝ := |z.2| + P.hi + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg z.2, hP.lo_pos, hP.lo_lt_hi]
  let d₀ : ℝ := 2 * R
  have hd₀ : 0 < d₀ := by positivity
  have hfirst_eq : ∀ d : ℝ, d₀ ≤ d →
      (Kd ϱ d f z).1 =
        (2 * π)⁻¹ * ∫ y : ℝ,
          (∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (z.2 - y) ^ 2) - 1 / √(u ^ 2 + 1))) * P.p y := by
    intro d hd
    have hdpos : 0 < d := lt_of_lt_of_le hd₀ hd
    rw [hKd d hdpos]
    dsimp only
    have hGint_sub : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z')) volume :=
      (NearPot.Gcut_integrable ϱ hdpos).comp_sub_left z
    have hprod_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * P.p z'.2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine (hGint_sub.mul_const Mp).mono'
        (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hP.p_continuous.comp continuous_snd).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
      exact mul_le_mul_of_nonneg_left (hMp z'.2) (NearPot.Gcut_nonneg ϱ d _)
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hprod_int]
    -- Subtract the `y`-independent constant `(2π)⁻¹ * (∫ u, ϱ(u/d)/√(u²+1)) * P.p y`
    let c_d : ℝ := (2 * π)⁻¹ * ∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + 1)
    have hsub_zero : ∫ y : ℝ, c_d * P.p y = 0 := by
      rw [MeasureTheory.integral_const_mul, hP.integral_p_eq_zero, mul_zero]
    have houter_int1 : Integrable (fun y : ℝ => ∫ x : ℝ, Gcut ϱ d (z - (x, y)) * P.p y) volume :=
      hprod_int.integral_prod_right
    have houter_int2 : Integrable (fun y : ℝ => c_d * P.p y) volume :=
      hP.p_integrable.const_mul c_d
    have hdiff_eq : (∫ y : ℝ, ∫ x : ℝ, Gcut ϱ d (z - (x, y)) * P.p y) =
        ∫ y : ℝ, ((∫ x : ℝ, Gcut ϱ d (z - (x, y)) * P.p y) - c_d * P.p y) := by
      rw [MeasureTheory.integral_sub houter_int1 houter_int2, hsub_zero, sub_zero]
    rw [hdiff_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae ?_
    have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ z.2 := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with y hy
    by_cases hyE : |y| ≤ P.hi
    · have hvy : z.2 - y ≠ 0 := sub_ne_zero.2 hy.symm
      have hvy_le : |(z.2 - y) / d| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
        have htri : |z.2 - y| ≤ |z.2| + |y| := abs_sub z.2 y
        dsimp only [d₀, R] at hd
        linarith
      have hϱy : ϱ.toFun ((z.2 - y) / d) = 1 := ϱ.one _ hvy_le
      -- Shift `x ↦ z.1 - x` in the inner integral
      have hshift : ∫ x : ℝ, Gcut ϱ d (z - (x, y)) * P.p y =
          (2 * π)⁻¹ * (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) * P.p y := by
        rw [MeasureTheory.integral_mul_const]
        have hsh := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => Gcut ϱ d (u, z.2 - y)) volume z.1
        have hrew : ∫ x : ℝ, Gcut ϱ d (z - (x, y)) = ∫ u : ℝ, Gcut ϱ d (u, z.2 - y) := by
          convert hsh using 1
        rw [hrew]
        congr 1
        rw [← MeasureTheory.integral_const_mul]
        congr 1; ext u
        simp only [Gcut, hϱy, mul_one]
        ring
      -- Both compactly-supported continuous functions of `u` are integrable
      have hint_u1 : Integrable (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) volume := by
        have hcont_u : Continuous (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) :=
          (ϱ.smooth.continuous.comp (continuous_id.div_const d)).div
            (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
            (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + (z.2 - y) ^ 2 by
              linarith [sq_nonneg u, sq_pos_of_ne_zero hvy])).ne')
        have hsupp_u : ∀ u, u ∉ Icc (-d) d → ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2) = 0 := by
          intro u hu
          obtain ⟨r, hr, hsupp⟩ := ϱ.support
          have hge : d ≤ |u| := by
            by_contra hlt; push Not at hlt; exact hu (abs_le.1 hlt.le)
          have hrle : r ≤ |u / d| := by
            rw [abs_div, abs_of_pos hdpos]
            have : 1 ≤ |u| / d := (one_le_div hdpos).2 hge
            linarith
          rw [hsupp _ hrle, zero_div]
        have heq : (Icc (-d) d).indicator (fun u => ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) =
            (fun u => ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) := by
          ext u; by_cases hu : u ∈ Icc (-d) d
          · exact indicator_of_mem hu _
          · rw [indicator_of_notMem hu, hsupp_u u hu]
        exact ((integrable_indicator_iff measurableSet_Icc).2 hcont_u.integrableOn_Icc).congr
          (Filter.Eventually.of_forall fun u => by rw [heq])
      have hint_u2 : Integrable (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + 1)) volume := by
        have hcont_u : Continuous (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + 1)) :=
          (ϱ.smooth.continuous.comp (continuous_id.div_const d)).div
            (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
            (fun u => (Real.sqrt_pos.2 (show 0 < u ^ 2 + 1 by linarith [sq_nonneg u])).ne')
        have hsupp_u : ∀ u, u ∉ Icc (-d) d → ϱ.toFun (u / d) / √(u ^ 2 + 1) = 0 := by
          intro u hu
          obtain ⟨r, hr, hsupp⟩ := ϱ.support
          have hge : d ≤ |u| := by
            by_contra hlt; push Not at hlt; exact hu (abs_le.1 hlt.le)
          have hrle : r ≤ |u / d| := by
            rw [abs_div, abs_of_pos hdpos]
            have : 1 ≤ |u| / d := (one_le_div hdpos).2 hge
            linarith
          rw [hsupp _ hrle, zero_div]
        have heq : (Icc (-d) d).indicator (fun u => ϱ.toFun (u / d) / √(u ^ 2 + 1)) =
            (fun u => ϱ.toFun (u / d) / √(u ^ 2 + 1)) := by
          ext u; by_cases hu : u ∈ Icc (-d) d
          · exact indicator_of_mem hu _
          · rw [indicator_of_notMem hu, hsupp_u u hu]
        exact ((integrable_indicator_iff measurableSet_Icc).2 hcont_u.integrableOn_Icc).congr
          (Filter.Eventually.of_forall fun u => by rw [heq])
      rw [hshift]
      dsimp only [c_d]
      have hdiff_u : (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + (z.2 - y) ^ 2)) -
          (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + 1)) =
          ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (z.2 - y) ^ 2) - 1 / √(u ^ 2 + 1)) := by
        rw [← MeasureTheory.integral_sub hint_u1 hint_u2]
        congr 1; ext u; ring
      rw [← hdiff_u]; ring
    · have hp0 : P.p y = 0 := hP.p_eq_zero_of_abs (fun hmem => hyE hmem.2.le)
      simp [hp0]
  -- Apply Dominated Convergence in `y` as `d → ∞`
  have hfirst_tendsto : Tendsto (fun d : ℝ => (Kd ϱ d f z).1) atTop (𝓝 (stripU P z.2)) := by
    have htarget : stripU P z.2 = (2 * π)⁻¹ * ∫ y : ℝ, (-2 * log |z.2 - y|) * P.p y := by
      unfold stripU
      have : (fun y : ℝ => (-2 * log |z.2 - y|) * P.p y) = fun y => (-2) * (log |z.2 - y| * P.p y) :=
        funext fun y => by ring
      rw [this, MeasureTheory.integral_const_mul]
      ring
    rw [htarget]
    have hdct : Tendsto (fun d : ℝ => ∫ y : ℝ,
        (∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (z.2 - y) ^ 2) - 1 / √(u ^ 2 + 1))) * P.p y)
        atTop (𝓝 (∫ y : ℝ, (-2 * log |z.2 - y|) * P.p y)) := by
      let bound : ℝ → ℝ :=
        (Icc (-P.hi) P.hi).indicator (fun y => (2 * |log (|z.2 - y|)| + 2 * log (3 * R) + R ^ 2 + 4) * Mp)
      have hbound_int : Integrable bound volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        have hlog := NearPot.integrableOn_abs_log_sub z.2 (-P.hi) P.hi (by linarith [hP.lo_pos, hP.lo_lt_hi])
        have hconst : IntegrableOn (fun _ : ℝ => 2 * log (3 * R) + R ^ 2 + 4) (Icc (-P.hi) P.hi) volume :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hsum : IntegrableOn (fun y : ℝ => 2 * |log (|z.2 - y|)| + (2 * log (3 * R) + R ^ 2 + 4))
            (Icc (-P.hi) P.hi) volume := (hlog.const_mul 2).add hconst
        exact IntegrableOn.congr_fun (hsum.mul_const Mp) (fun y _ => by ring) measurableSet_Icc
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · refine Filter.Eventually.of_forall fun d => ?_
        -- Measurability of `y ↦ (∫ u, ϱ(u/d) * ...) * P.p y`
        have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
            ϱ.toFun (p.2 / d) * (1 / √(p.2 ^ 2 + (z.2 - p.1) ^ 2) - 1 / √(p.2 ^ 2 + 1))) := by
          refine ((ϱ.smooth.continuous.comp (continuous_snd.div_const d)).measurable).mul ?_
          refine (measurable_const.div ?_).sub (measurable_const.div ?_)
          · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add
              ((continuous_const.sub continuous_fst).pow 2))).measurable
          · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add continuous_const)).measurable
        exact hmeas_2d.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.mul
          hP.p_continuous.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun d => ?_
        have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ z.2 := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with y hy
        by_cases hyI : y ∈ Icc (-P.hi) P.hi
        · rw [Real.norm_eq_abs, abs_mul]
          dsimp only [bound]
          rw [indicator_of_mem hyI]
          have hvy : z.2 - y ≠ 0 := sub_ne_zero.2 hy.symm
          have hvyR : |z.2 - y| ≤ R := by
            have htri : |z.2 - y| ≤ |z.2| + |y| := abs_sub z.2 y
            have hyabs : |y| ≤ P.hi := abs_le.2 hyI
            dsimp only [R]; linarith
          exact mul_le_mul (NearPot.abs_integral_bump_inv_sqrt_sub_le ϱ hvy hvyR hR1 d)
            (hMp y) (abs_nonneg _) (by
              have hlogpos : 0 ≤ log (3 * R) := Real.log_nonneg (by linarith)
              positivity)
        · have hp0 : P.p y = 0 := hP.p_eq_zero_of_abs (fun hmem => hyI (abs_le.1 hmem.2.le))
          rw [Real.norm_eq_abs, hp0, mul_zero, abs_zero]
          dsimp only [bound]
          rw [indicator_of_notMem hyI]
      · have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ z.2 := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with y hy
        exact (NearPot.tendsto_bump_inv_sqrt_sub ϱ (sub_ne_zero.2 hy.symm)).mul_const (P.p y)
    refine (hdct.const_mul (2 * π)⁻¹).congr' ?_
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (hfirst_eq d hd).symm
  have hsecond_tendsto : Tendsto (fun d : ℝ => (Kd ϱ d f z).2) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    rw [hKd d hd]
  exact hfirst_tendsto.prodMk_nhds hsecond_tendsto

/-! ### The kernel estimates, Lemma `l:kernel` -/

/-- The derivative `𝒱'(Z) f` of the velocity on the graph. -/
def graphVel' (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ) (Z f : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ × ℝ :=
  deriv (fun ε : ℝ => graphVel ϱ k P lam (fun a => Z a + ε * f a) q) 0

/-- The admissible velocity operators in Section 6.2: the full one, or `K_d` with `d ≥ d₀`. -/
def KindOK (d₀ : ℝ) : Option ℝ → Prop
  | some d => d₀ ≤ d
  | none => True

private lemma Profile.IsStrip.p_smooth {P : Profile} (hP : P.IsStrip) :
    ContDiff ℝ ∞ P.p := by
  have heq : P.p = fun y => -deriv P.b y := funext fun y => by rw [hP.b_deriv]; ring
  rw [heq]
  exact (contDiff_infty_iff_deriv.1 hP.b_smooth).2.neg

private lemma CmLe_of_contDiff_global_congr {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {f g : ℝ × ℝ → ℝ} {C : ℝ}
    (hfg : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, f q = g q)
    (hg_cd : ContDiff ℝ (m : ℕ) g)
    (hg_bd : ∀ i ≤ m, ∀ a : ℝ × ℝ, ‖iteratedFDeriv ℝ i g a‖ ≤ C) :
    CmLe P m f C := by
  refine ⟨hg_cd.contDiffOn.congr hfg, fun i hi q hq => ?_⟩
  have hcongr : iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q =
      iteratedFDerivWithin ℝ i g (univ ×ˢ P.E) q :=
    iteratedFDerivWithin_congr hfg hq i
  rw [hcongr, iteratedFDerivWithin_eq_iteratedFDeriv hP.uniqueDiffOn_E
    (hg_cd.of_le (Nat.cast_le.2 hi)).contDiffAt hq]
  exact hg_bd i hi q

private lemma GraphOK_of_CmLe_small {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 1 ≤ m)
    {Z : ℝ × ℝ → ℝ} {δ : ℝ} (hZ : CmLe P m Z δ) (hδ_lo : δ ≤ P.lo / 2) (hδ_half : δ ≤ 1 / 2) :
    GraphOK P Z := by
  have hZ1 : CmLe P 1 Z δ :=
    ⟨hZ.1.of_le (Nat.cast_le.2 hm), fun i hi q hq => hZ.2 i (hi.trans hm) q hq⟩
  refine ⟨fun x y hy => ?_, fun x y hy y' hy' hprod => ?_⟩
  · have h0 := hZ1.2 0 (Nat.zero_le 1) (x, y) ⟨trivial, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans hδ_lo
  · have hlip_band : ∀ (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ P.E),
        ∀ y₁ ∈ Icc α β, ∀ y₂ ∈ Icc α β, |Z (x, y₁) - Z (x, y₂)| ≤ δ * |y₁ - y₂| := by
      intro α β hαβ hsub y₁ hy₁ y₂ hy₂
      have hdiff : ∀ t ∈ Icc α β, HasDerivWithinAt (fun s => Z (x, s))
          (fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1)) (Icc α β) t := fun t ht =>
        (hZ1.1.differentiableOn (by simp) (x, t) ⟨trivial, hsub ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
          t ((hasDerivWithinAt_const t _ x).prodMk (hasDerivWithinAt_id t _))
          (fun s hs => ⟨trivial, hsub hs⟩)
      have hbdd' : ∀ t ∈ Icc α β, ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1)‖ ≤ δ := fun t ht => by
        have h1 := hZ1.2 1 le_rfl (x, t) ⟨trivial, hsub ht⟩
        rw [norm_iteratedFDerivWithin_one (f := Z) (hP.uniqueDiffOn_E (x, t) ⟨trivial, hsub ht⟩)] at h1
        have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t) (0, 1)‖
            ≤ ‖fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
              (fderivWithin ℝ Z (univ ×ˢ P.E) (x, t)).le_opNorm _
          _ ≤ δ * 1 := by rw [h01]; exact mul_le_mul_of_nonneg_right h1 zero_le_one
          _ = δ := mul_one δ
      simpa only [Real.norm_eq_abs] using
        (convex_Icc α β).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbdd' hy₂ hy₁
    have hlip : |Z (x, y) - Z (x, y')| ≤ δ * |y - y'| := by
      rcases P.E_subset_union hy with hneg | hpos
      · rcases P.E_subset_union hy' with hneg' | hpos'
        · exact hlip_band (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos) y hneg y' hneg'
        · exfalso; nlinarith [hneg.2, hpos'.1, hP.lo_pos]
      · rcases P.E_subset_union hy' with hneg' | hpos'
        · exfalso; nlinarith [hpos.1, hneg'.2, hP.lo_pos]
        · exact hlip_band P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos) y hpos y' hpos'
    exact hlip.trans (by nlinarith [abs_nonneg (y - y')])

private lemma graphVel_cut_sub_zero_eq_series (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} {d δ δe : ℝ} (hd : 4 * (P.hi + 1) ≤ d)
    {Z Ze : ℝ × ℝ → ℝ} (hZ_Cm : CmLe P (m + 2) Z δ) (hok : GraphOK P Z)
    (hδe0 : 0 ≤ δe) (hδe : δe ≤ 1 / 4)
    (hZe_cd : ContDiff ℝ (2 : ℕ) Ze)
    (hZe_bd : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    (hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
      (∑' n : ℕ, SmoothVel.velTerm1 P.hi (fun u => ϱ.toFun (u / d)) P.p Ze n a,
       ∑' n : ℕ, SmoothVel.velTerm2 P.hi (fun u => ϱ.toFun (u / d))
         (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) P.p Ze n a) := by
  have hd_pos : 0 < d := by linarith [hP.lo_pos, hP.lo_lt_hi]
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hZ1 : CmLe P 1 Z δ :=
    ⟨hZ_Cm.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => hZ_Cm.2 i (by omega) q hq⟩
  have h0_Cm1 : CmLe P 1 (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := by
    refine ⟨contDiffOn_const, fun i _ q hq => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · rw [iteratedFDerivWithin_eq_iteratedFDeriv hP.uniqueDiffOn_E contDiffAt_const hq,
        congrFun (iteratedFDeriv_const_of_ne hpos.ne' (0 : ℝ)) q, Pi.zero_apply, norm_zero]
  have h0_ok : GraphOK P (fun _ => 0) :=
    GraphOK_of_CmLe_small hP le_rfl h0_Cm1 (by linarith [hP.lo_pos]) (by norm_num)
  rw [Vgraph_cut_of_CmLe ϱ P hP d 1 hd_pos zero_lt_one Z hZ1 hok a ha,
      Vgraph_cut_of_CmLe ϱ P hP d 1 hd_pos zero_lt_one (fun _ => 0) h0_Cm1 h0_ok a ha]
  have ha_abs : |a.2| ≤ P.hi := ha.2
  have hZex_eq : ∀ x' : ℝ, ∀ y' ∈ P.E, deriv (fun s => Z (s, y')) x' = deriv (fun s => Ze (s, y')) x' :=
    fun x' y' hy' => congrArg (fun f => deriv f x') (funext fun s => (hZe_eq (s, y') ⟨trivial, hy'⟩).symm)
  ext
  · simp only [Prod.fst_sub, Tcut, div_one, add_zero, sub_zero, hE_eq]
    have h1 : (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * P.p y') =
        ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Ze a - Ze (x', y')) * P.p y' := by
      congr 1; ext x'
      refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
      have hyE : y' ∈ P.E := by rw [hE_eq]; exact hy'
      rw [hZe_eq a ⟨trivial, ha⟩, hZe_eq (x', y') ⟨trivial, hyE⟩]
    rw [h1]
    exact SmoothVel.Tcut_p_sub_zero_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) hd hδe0 hδe hZe_cd hZe_bd ha_abs
  · simp only [Prod.snd_sub, one_mul, deriv_const, mul_zero, Tcut, div_one,
      integral_zero, sub_zero, hE_eq]
    have h2 : (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * (P.p y' * deriv (fun s => Z (s, y')) x')) =
        ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Ze a - Ze (x', y')) * (P.p y' * deriv (fun s => Ze (s, y')) x') := by
      congr 1; ext x'
      refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
      have hyE : y' ∈ P.E := by rw [hE_eq]; exact hy'
      rw [hZe_eq a ⟨trivial, ha⟩, hZe_eq (x', y') ⟨trivial, hyE⟩, hZex_eq x' y' hyE]
    rw [h2]
    exact SmoothVel.Tcut_pZx_eq_tsum ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) hd hδe0 hδe hZe_cd hZe_bd ha_abs

private lemma graphVel_zero_eq_flat (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d : ℝ)
    (a : ℝ × ℝ) :
    graphVel ϱ (some d) P 1 (fun _ => 0) a = Kd ϱ d (fun w => P.b w.2) a := by
  change Kd ϱ d (physScalar P 1 (fun _ => 0)) (a.1 / 1, a.2 + 0) = Kd ϱ d (fun w => P.b w.2) a
  have hsc : physScalar P 1 (fun _ => 0) = fun w => P.b w.2 := by
    ext w; dsimp only [physScalar]; rw [one_mul, graphScalar_flat P hP]
  rw [hsc, div_one, add_zero]

private lemma graphVel_none_sub_zero_eq_limUnder (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Z : ℝ × ℝ → ℝ} {a : ℝ × ℝ} {v₁ v₂ : ℝ}
    (ht1 : Tendsto (fun d : ℝ => (graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a).1)
      atTop (𝓝 v₁))
    (ht2 : Tendsto (fun d : ℝ => (graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a).2)
      atTop (𝓝 v₂)) :
    graphVel ϱ none P 1 Z a - graphVel ϱ none P 1 (fun _ => 0) a = (v₁, v₂) := by
  have hflat : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 (fun _ => 0) a) atTop (𝓝 (stripU P a.2, (0 : ℝ))) := by
    simp_rw [graphVel_zero_eq_flat ϱ hP]
    exact fullVel_flat ϱ P hP a
  have hdiff : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Z a - graphVel ϱ (some d) P 1 (fun _ => 0) a)
      atTop (𝓝 (v₁, v₂)) := ht1.prodMk_nhds ht2
  have hZ_tend : Tendsto (fun d : ℝ => graphVel ϱ (some d) P 1 Z a) atTop (𝓝 ((v₁, v₂) + (stripU P a.2, 0))) := by
    simpa [sub_add_cancel] using hdiff.add hflat
  have hZ_lim : graphVel ϱ none P 1 Z a = (v₁, v₂) + (stripU P a.2, 0) :=
    Filter.Tendsto.limUnder_eq hZ_tend
  have h0_lim : graphVel ϱ none P 1 (fun _ => 0) a = (stripU P a.2, 0) :=
    Filter.Tendsto.limUnder_eq hflat
  rw [hZ_lim, h0_lim, add_sub_cancel_right]

/-- **Lemma `l:kernel`, (e:smoothV)** (lines 1083–1125). Here `λ = 1`, the period `2πN` is
bounded below, and the constants do not depend on the period or on `d ≥ d₀`. -/
theorem kernel_smoothV (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N : ℝ) (k : Option ℝ), N₀ ≤ N → KindOK d₀ k →
      ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → δ ≤ ε → CmLe P (m + 2) Z δ →
        CmLe2 P (m + 1)
          (fun q => graphVel ϱ k P 1 Z q - graphVel ϱ k P 1 (fun _ => 0) q) (C * δ) := by
  let _ := hm; let _ := hN₀
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_v, ε_v, hC_v_pos, hε_v_pos, hε_v_le, hVel⟩ :=
    SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m
  obtain ⟨C_t, ε_t, hC_t_pos, hε_t_pos, _hε_t_le, hTail⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m
  let ε : ℝ := min (min (min ε_v ε_t / C_ext) (P.lo / 2)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (div_pos (lt_min hε_v_pos hε_t_pos) hC_ext_pos)
    (by linarith [hP.lo_pos])) (by norm_num)
  let d₀ : ℝ := 4 * (P.hi + 1)
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [hP.lo_pos, hP.lo_lt_hi]
  refine ⟨C_v * C_ext, ε, d₀, hε_pos, fun N k _ hk Z δ _ hδ_le hZ_Cm => ?_⟩
  have hδ0 : 0 ≤ δ := by
    have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
      ⟨trivial, P.Icc_pos_subset_E hP.lo_pos ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
    exact (norm_nonneg _).trans (hZ_Cm.2 0 (Nat.zero_le _) _ hmem)
  have hok : GraphOK P Z :=
    GraphOK_of_CmLe_small hP (by omega) hZ_Cm
      (hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hδ_le.trans (min_le_right _ _))
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hZ_cd' : ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ_Cm.1
  have hZ_bd' : ∀ i ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
      ‖iteratedFDerivWithin ℝ i Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ δ := by
    rw [← hE_eq]; exact hZ_Cm.2
  have hZe_res := hExt Z δ hδ0 hZ_cd' hZ_bd'
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hq.2)
  have hδe_le_min : C_ext * δ ≤ min ε_v ε_t := by
    have h1 : δ ≤ min ε_v ε_t / C_ext := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ hC_ext_pos).1 h1
    linarith
  have hδe_le_v : C_ext * δ ≤ ε_v := hδe_le_min.trans (min_le_left _ _)
  have hδe_le_t : C_ext * δ ≤ ε_t := hδe_le_min.trans (min_le_right _ _)
  have hδe_le4 : C_ext * δ ≤ 1 / 4 := hδe_le_v.trans hε_v_le
  have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (Nat.cast_le.2 (by omega))
  have hZe_bd2 : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ C_ext * δ :=
    fun i hi q => hZe_res.2 i (by omega) q
  let f₁ : ℝ → ℝ × ℝ → ℝ := fun d a => ∑' n : ℕ, SmoothVel.velTerm1 P.hi (fun u => ϱ.toFun (u / d)) P.p Ze n a
  let f₂ : ℝ → ℝ × ℝ → ℝ := fun d a => ∑' n : ℕ, SmoothVel.velTerm2 P.hi (fun u => ϱ.toFun (u / d))
    (fun u => d⁻¹ * deriv ϱ.toFun (u / d)) P.p Ze n a
  have hf_eq : ∀ d ≥ d₀, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      graphVel ϱ (some d) P 1 Z q - graphVel ϱ (some d) P 1 (fun _ => 0) q = (f₁ d q, f₂ d q) :=
    fun d hd q hq => graphVel_cut_sub_zero_eq_series ϱ hP hd hZ_Cm hok
      (mul_nonneg hC_ext_pos.le hδ0) hδe_le4 hZe_cd2 hZe_bd2 hZe_eq hq.2
  cases k with
  | some d =>
    have hd : d₀ ≤ d := hk
    obtain ⟨⟨h1_cd, h1_bd⟩, ⟨h2_cd, h2_bd⟩⟩ :=
      hVel d hd Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2
    refine ⟨CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.fst (hf_eq d hd q hq)) h1_cd
        (fun i hi a => (h1_bd i hi a).trans_eq (by ring)),
      CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.snd (hf_eq d hd q hq)) h2_cd
        (fun i hi a => (h2_bd i hi a).trans_eq (by ring))⟩
  | none =>
    have hlim1 := SmoothVel.contDiff_limUnder_of_cauchy_inv (B := C_v * C_ext * δ) hd₀_pos
      (mul_nonneg hC_t_pos.le (mul_nonneg hC_ext_pos.le hδ0)) f₁
      (fun d hd => (hVel d hd Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).1.1)
      (fun d hd i hi a =>
        ((hVel d hd Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).1.2 i hi a).trans_eq
          (by ring))
      (fun d₁ d₂ hd₁ hd12 i hi a =>
        (hTail d₁ d₂ hd₁ hd12 Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_t hZe_res.1 hZe_res.2).1.2 i hi a)
    have hlim2 := SmoothVel.contDiff_limUnder_of_cauchy_inv (B := C_v * C_ext * δ) hd₀_pos
      (mul_nonneg hC_t_pos.le (mul_nonneg hC_ext_pos.le hδ0)) f₂
      (fun d hd => (hVel d hd Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).2.1)
      (fun d hd i hi a =>
        ((hVel d hd Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).2.2 i hi a).trans_eq
          (by ring))
      (fun d₁ d₂ hd₁ hd12 i hi a =>
        (hTail d₁ d₂ hd₁ hd12 Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_t hZe_res.1 hZe_res.2).2.2 i hi a)
    have hnone_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
        graphVel ϱ none P 1 Z q - graphVel ϱ none P 1 (fun _ => 0) q =
          (limUnder atTop (fun d => f₁ d q), limUnder atTop (fun d => f₂ d q)) := by
      intro q hq
      apply graphVel_none_sub_zero_eq_limUnder ϱ hP
      · refine (hlim1.1 q).congr' ?_
        filter_upwards [eventually_ge_atTop d₀] with d hd
        exact (congrArg Prod.fst (hf_eq d hd q hq)).symm
      · refine (hlim2.1 q).congr' ?_
        filter_upwards [eventually_ge_atTop d₀] with d hd
        exact (congrArg Prod.snd (hf_eq d hd q hq)).symm
    exact ⟨CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.fst (hnone_eq q hq)) hlim1.2.1 hlim1.2.2.1,
      CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.snd (hnone_eq q hq)) hlim2.2.1 hlim2.2.2.1⟩

private lemma HmLeJ_iff_HmCylJ {N : ℝ} {P : Profile} (hP : P.IsStrip) (m J : ℕ)
    {f : ℝ × ℝ → ℝ} {C : ℝ} :
    HmLeJ N P m J f C ↔ CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J f C := by
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hμ_eq : cylMeasure N P = CylWeak.cylμ (2 * π * N) P.lo P.hi := by
    unfold cylMeasure CylWeak.cylμ; rw [hE_eq]
  have htest_iff : ∀ ψ : ℝ × ℝ → ℝ, IsTest N P ψ ↔ CylWeak.IsTestCyl (2 * π * N) P.lo P.hi ψ := fun ψ => by
    unfold IsTest CylWeak.IsTestCyl PerX
    constructor
    · rintro ⟨hs, hper, δ, hδ, hz⟩
      exact ⟨hs, fun x y => hper (x, y), δ, hδ, hz⟩
    · rintro ⟨hs, hper, δ, hδ, hz⟩
      exact ⟨hs, fun q => hper q.1 q.2, δ, hδ, hz⟩
  have hdxy_eq : ∀ i j ψ q, dxy i j ψ q = TailDxT.dxyAux i j ψ q := fun _ _ _ _ => rfl
  have hwl_eq : ∀ i j, weakL2 N P i j f = CylAlgebra.weakL2Cyl (2 * π * N) P.lo P.hi i j f := fun i j => by
    unfold weakL2 CylAlgebra.weakL2Cyl
    apply le_antisymm
    · refine iSup_le fun ⟨ψ, hψ_t, hψ_le⟩ => ?_
      have hψ_t' : CylWeak.IsTestCyl (2 * π * N) P.lo P.hi ψ := (htest_iff ψ).1 hψ_t
      have hψ_le' : ∫ q, ψ q ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi) ≤ 1 := by rwa [← hμ_eq]
      have h1 := le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // CylWeak.IsTestCyl (2 * π * N) P.lo P.hi ψ ∧
          ∫ q, ψ q ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * TailDxT.dxyAux i j s.1 q ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi)|)
        ⟨ψ, hψ_t', hψ_le'⟩
      simpa only [hμ_eq, hdxy_eq] using h1
    · refine iSup_le fun ⟨ψ, hψ_t, hψ_le⟩ => ?_
      have hψ_t' : IsTest N P ψ := (htest_iff ψ).2 hψ_t
      have hψ_le' : ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1 := by rwa [hμ_eq]
      have h1 := le_iSup (fun s : {ψ : ℝ × ℝ → ℝ // IsTest N P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure N P) ≤ 1} =>
        ENNReal.ofReal |∫ q, f q * dxy i j s.1 q ∂(cylMeasure N P)|) ⟨ψ, hψ_t', hψ_le'⟩
      simpa only [hμ_eq, hdxy_eq] using h1
  have hsq_eq : hmSq N P m J f = CylAlgebra.hmSqCyl (2 * π * N) P.lo P.hi m J f := by
    unfold hmSq CylAlgebra.hmSqCyl
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hwl_eq]
  unfold HmLeJ CylAlgebra.HmCylJ
  rw [hμ_eq, hsq_eq]

private lemma CmLe_two_of_HmGraph {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 4 ≤ m)
    {N₀ : ℝ} (hN₀ : 0 < N₀) :
    ∃ C_sob > 0, ∀ {N : ℝ}, N₀ ≤ N → ∀ {f : ℝ × ℝ → ℝ} {η : ℝ}, 0 ≤ η →
      HmGraph N P m f η → CmLe P 2 f (C_sob * η) := by
  have hP₀ : 0 < 2 * π * N₀ := by positivity
  obtain ⟨C_sob, hCsob_pos, hSob⟩ :=
    CylSobolev.contDiffOn_and_CmLe_of_Hm hP₀ hP.lo_pos hP.lo_lt_hi m (by omega)
  refine ⟨C_sob, hCsob_pos, fun {N} hN {f} {η} hη hf => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hP_pos : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hf_hm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m f η :=
    (HmLeJ_iff_HmCylJ hP m m).1 hf.bound
  obtain ⟨hf_int, g, hg_mem, hg_weak, hg_sum⟩ :=
    (CylAlgebra.HmCylJ_iff_exists_weakDeriv hP_pos hP.lo_pos hP.lo_lt_hi m m hη).1 hf_hm
  have hmin_eq : ∀ i ≤ m, min m (m - i) = m - i := fun i _ => min_eq_right (Nat.sub_le m i)
  have hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) := by
    rw [← hE_eq]; exact hf.c1.continuousOn
  have hg_sum' : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1),
      ∫ p, g i j p ^ 2 ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi) ≤ η ^ 2 := by
    refine le_trans (le_of_eq ?_) hg_sum
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmin_eq i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  obtain ⟨hcd, hbd, _⟩ := hSob (2 * π * N) (by nlinarith [pi_pos]) f η hη
    (fun x y => hf.per (x, y)) hf_cont hf_int g
    (fun i hi j hj => hg_mem i hi j (by rw [hmin_eq i hi]; exact hj))
    (fun i hi j hj => hg_weak i hi j (by rw [hmin_eq i hi]; exact hj))
    hg_sum'
  rw [← hE_eq] at hcd hbd
  exact ⟨hcd.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => hbd i (by omega) q hq⟩

private lemma graphVel_sub_zero_and_deriv_eq_multiVel (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {Z Ze f fe : ℝ × ℝ → ℝ} {δ δf δe δfe : ℝ}
    (hZ_Cm : CmLe P 2 Z δ) (hf_Cm : CmLe P 2 f δf)
    (_hδ0 : 0 ≤ δ) (_hδf0 : 0 ≤ δf)
    (hδ_lo : δ + δf ≤ P.lo / 2) (hδ_half : δ + δf ≤ 1 / 2)
    (hδe0 : 0 ≤ δe) (hδfe0 : 0 ≤ δfe)
    (hZe_cd : ContDiff ℝ (2 : ℕ) Ze) (hZe_bd : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ δe)
    (hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q)
    (hfe_cd : ContDiff ℝ (2 : ℕ) fe) (hfe_bd : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i fe q‖ ≤ δfe)
    (hfe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, fe q = f q)
    {ε_d : ℝ} (hεd_le : ε_d ≤ 1 / 8) (hsum_e : δe + δfe ≤ ε_d)
    (hHasD : ∀ a : ℝ × ℝ, |a.2| ≤ P.hi →
      (∀ d ≥ 4 * (P.hi + 1),
        HasDerivAt (fun ε : ℝ => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a)
          (MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a) 0 ∧
        HasDerivAt (fun ε : ℝ => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a)
          (MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) 0) ∧
      (∀ ε : ℝ, |ε| ≤ 1 →
        Tendsto (fun d : ℝ => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a) atTop
          (𝓝 (limUnder atTop (fun d : ℝ => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a))) ∧
        Tendsto (fun d : ℝ => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a) atTop
          (𝓝 (limUnder atTop (fun d : ℝ => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a)))) ∧
      (Tendsto (fun d : ℝ => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a) atTop
        (𝓝 (limUnder atTop (fun d : ℝ => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a))) ∧
       Tendsto (fun d : ℝ => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) atTop
        (𝓝 (limUnder atTop (fun d : ℝ => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)))) ∧
      HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a))
        (limUnder atTop (fun d : ℝ => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a)) 0 ∧
      HasDerivAt (fun ε : ℝ => limUnder atTop (fun d : ℝ => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ε * fe q) a))
        (limUnder atTop (fun d : ℝ => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)) 0)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    (∀ d ≥ 4 * (P.hi + 1),
      graphVel ϱ (some d) P 1 (fun q => Z q + f q) a - graphVel ϱ (some d) P 1 Z a =
        (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel1Cut ϱ d P.hi P.p Ze a,
         MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel2Cut ϱ d P.hi P.p Ze a) ∧
      graphVel' ϱ (some d) P 1 Z f a =
        (MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a, MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) ∧
      HasDerivAt (fun t : ℝ => graphVel ϱ (some d) P 1 (fun q => Z q + t * f q) a)
        (graphVel' ϱ (some d) P 1 Z f a) 0) ∧
    (graphVel ϱ none P 1 (fun q => Z q + f q) a - graphVel ϱ none P 1 Z a =
      (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
         limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p Ze a),
       limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
         limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p Ze a)) ∧
     graphVel' ϱ none P 1 Z f a =
      (limUnder atTop (fun d => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a),
       limUnder atTop (fun d => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)) ∧
     HasDerivAt (fun t : ℝ => graphVel ϱ none P 1 (fun q => Z q + t * f q) a)
       (graphVel' ϱ none P 1 Z f a) 0) := by
  have hcomb_cut : ∀ (t : ℝ), |t| ≤ 1 → ∀ d ≥ 4 * (P.hi + 1),
      graphVel ϱ (some d) P 1 (fun q => Z q + t * f q) a - graphVel ϱ (some d) P 1 (fun _ => 0) a =
        (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a,
         MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a) := by
    intro t ht d hd
    have hZt_Cm : CmLe P 2 (fun q => Z q + t * f q) (δ + δf) := by
      refine ⟨hZ_Cm.1.add (contDiffOn_const.mul hf_Cm.1), fun i hi q hq => ?_⟩
      have hcdZ : ContDiffWithinAt ℝ i Z (univ ×ˢ P.E) q := (hZ_Cm.1.of_le (Nat.cast_le.2 hi)) q hq
      have hcdf : ContDiffWithinAt ℝ i f (univ ×ˢ P.E) q := (hf_Cm.1.of_le (Nat.cast_le.2 hi)) q hq
      have hadd := iteratedFDerivWithin_add_apply (f := Z) (g := t • f)
        hcdZ (hcdf.const_smul t) hP.uniqueDiffOn_E hq
      have hsmul := iteratedFDerivWithin_const_smul_apply (f := f) (a := t) hcdf hP.uniqueDiffOn_E hq
      have hfun : (fun q => Z q + t * f q) = Z + t • f := by ext q; simp
      rw [hfun, hadd]
      calc ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q + iteratedFDerivWithin ℝ i (t • f) (univ ×ˢ P.E) q‖
          ≤ ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q‖ + ‖iteratedFDerivWithin ℝ i (t • f) (univ ×ˢ P.E) q‖ :=
            norm_add_le _ _
        _ = ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) q‖ + |t| * ‖iteratedFDerivWithin ℝ i f (univ ×ˢ P.E) q‖ := by
            rw [hsmul, norm_smul, Real.norm_eq_abs]
        _ ≤ δ + 1 * δf := add_le_add (hZ_Cm.2 i hi q hq) (mul_le_mul ht (hf_Cm.2 i hi q hq) (norm_nonneg _) zero_le_one)
        _ = δ + δf := by ring
    have hZt_ok : GraphOK P (fun q => Z q + t * f q) :=
      GraphOK_of_CmLe_small hP (by norm_num) hZt_Cm hδ_lo hδ_half
    have hZet_cd : ContDiff ℝ (2 : ℕ) (fun q => Ze q + t * fe q) :=
      hZe_cd.add (contDiff_const.mul hfe_cd)
    have hZet_bd : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i (fun q => Ze q + t * fe q) q‖ ≤ δe + δfe := fun i hi q => by
      have h1 : ContDiffAt ℝ i Ze q := (hZe_cd.of_le (Nat.cast_le.2 hi)).contDiffAt
      have h2 : ContDiffAt ℝ i fe q := (hfe_cd.of_le (Nat.cast_le.2 hi)).contDiffAt
      have h2s : ContDiffAt ℝ i (t • fe) q := h2.const_smul t
      have hfun : (fun q => Ze q + t * fe q) = Ze + t • fe := by ext q; simp
      rw [hfun, iteratedFDeriv_add_apply h1 h2s]
      calc ‖iteratedFDeriv ℝ i Ze q + iteratedFDeriv ℝ i (t • fe) q‖
          ≤ ‖iteratedFDeriv ℝ i Ze q‖ + ‖iteratedFDeriv ℝ i (t • fe) q‖ := norm_add_le _ _
        _ = ‖iteratedFDeriv ℝ i Ze q‖ + |t| * ‖iteratedFDeriv ℝ i fe q‖ := by
            rw [iteratedFDeriv_const_smul_apply h2, norm_smul, Real.norm_eq_abs]
        _ ≤ δe + 1 * δfe := add_le_add (hZe_bd i hi q) (mul_le_mul ht (hfe_bd i hi q) (norm_nonneg _) zero_le_one)
        _ = δe + δfe := by ring
    exact graphVel_cut_sub_zero_eq_series ϱ hP (m := 0) hd hZt_Cm hZt_ok
      (add_nonneg hδe0 hδfe0) (by linarith) hZet_cd hZet_bd
      (fun q hq => by rw [hZe_eq q hq, hfe_eq q hq]) ha
  have hD := hHasD a ha.2
  have hcomb_none : ∀ (t : ℝ), |t| ≤ 1 →
      graphVel ϱ none P 1 (fun q => Z q + t * f q) a - graphVel ϱ none P 1 (fun _ => 0) a =
        (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a),
         limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a)) := fun t ht => by
    apply graphVel_none_sub_zero_eq_limUnder ϱ hP
    · refine (hD.2.1 t ht).1.congr' ?_
      filter_upwards [eventually_ge_atTop (4 * (P.hi + 1))] with d hd
      exact (congrArg Prod.fst (hcomb_cut t ht d hd)).symm
    · refine (hD.2.1 t ht).2.congr' ?_
      filter_upwards [eventually_ge_atTop (4 * (P.hi + 1))] with d hd
      exact (congrArg Prod.snd (hcomb_cut t ht d hd)).symm
  refine ⟨fun d hd => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := hcomb_cut 1 (by norm_num) d hd
    have h0 := hcomb_cut 0 (by norm_num) d hd
    simp only [one_mul, zero_mul, add_zero] at h1 h0
    have hsub := congrArg₂ (· - ·) h1 h0
    simpa only [sub_sub_sub_cancel_right, Prod.mk_sub_mk] using hsub
  · have hev : (fun t : ℝ => graphVel ϱ (some d) P 1 (fun q => Z q + t * f q) a) =ᶠ[𝓝 0]
        fun t : ℝ => (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a,
                      MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a) +
                     graphVel ϱ (some d) P 1 (fun _ => 0) a := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h1 := hcomb_cut t ht.le d hd
      exact eq_add_of_sub_eq h1
    have hhd : HasDerivAt (fun t : ℝ => (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a,
        MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a) + graphVel ϱ (some d) P 1 (fun _ => 0) a)
        (MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a, MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) 0 :=
      ((hD.1 d hd).1.prodMk (hD.1 d hd).2).add_const (graphVel ϱ (some d) P 1 (fun _ => 0) a)
    have hhd' := hhd.congr_of_eventuallyEq hev
    exact ⟨hhd'.deriv, by simpa only [graphVel', hhd'.deriv] using hhd'⟩
  · have h1 := hcomb_none 1 (by norm_num)
    have h0 := hcomb_none 0 (by norm_num)
    simp only [one_mul, zero_mul, add_zero] at h1 h0
    have hsub := congrArg₂ (· - ·) h1 h0
    simpa only [sub_sub_sub_cancel_right, Prod.mk_sub_mk] using hsub
  · have hev : (fun t : ℝ => graphVel ϱ none P 1 (fun q => Z q + t * f q) a) =ᶠ[𝓝 0]
        fun t : ℝ => (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a),
                      limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a)) +
                     graphVel ϱ none P 1 (fun _ => 0) a := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h1 := hcomb_none t ht.le
      exact eq_add_of_sub_eq h1
    have hhd : HasDerivAt (fun t : ℝ => (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a),
        limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + t * fe q) a)) + graphVel ϱ none P 1 (fun _ => 0) a)
        (limUnder atTop (fun d => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a),
         limUnder atTop (fun d => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)) 0 :=
      (hD.2.2.2.1.prodMk hD.2.2.2.2).add_const (graphVel ϱ none P 1 (fun _ => 0) a)
    have hhd' := hhd.congr_of_eventuallyEq hev
    exact ⟨hhd'.deriv, by simpa only [graphVel', hhd'.deriv] using hhd'⟩

/-- **Lemma `l:kernel`, (e:vbound) and (e:vquad)**: for `Z` small in `C^{m+2}` and `f` small in
`H^m`, `‖𝒱(Z+f) - 𝒱(Z)‖_{H^m} ≤ C_m ‖f‖_{H^m}` and
`‖𝒱(Z+f) - 𝒱(Z) - 𝒱'(Z) f‖_{H^m} ≤ C_m ‖f‖²_{H^m}`. -/
theorem kernel_vbound (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N : ℝ) (k : Option ℝ), N₀ ≤ N → KindOK d₀ k →
      ∀ (Z f : ℝ × ℝ → ℝ) (η : ℝ), PerX N Z → CmLe P (m + 2) Z ε → 0 ≤ η → η ≤ ε →
        HmGraph N P m f η →
        HmLe2 N P m (fun q => graphVel ϱ k P 1 (fun a => Z a + f a) q - graphVel ϱ k P 1 Z q)
          (C * η) ∧
        HmLe2 N P m (fun q => graphVel ϱ k P 1 (fun a => Z a + f a) q - graphVel ϱ k P 1 Z q -
          graphVel' ϱ k P 1 Z f q) (C * η ^ 2) := by
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := CmLe_two_of_HmGraph hP (by omega : 4 ≤ m) hN₀
  obtain ⟨C_extZ, hCextZ_pos, hExtZ⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_extf, hCextf_pos, hExtf⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨ε_d, hεd_pos, hεd_le, hHasD⟩ :=
    MultiVel.hasDerivAt_velCut_and_velFull_eps ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy)
  obtain ⟨C_cut, ε_cut, hCcut_pos, hεcut_pos, _, hCut⟩ :=
    MultiVel.velCut_sub_and_quad_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀ hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m hm
  obtain ⟨C_full, ε_full, hCfull_pos, hεfull_pos, _, hFull⟩ :=
    MultiVel.velFull_sub_and_quad_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀ hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m hm
  let ε_m : ℝ := min (min ε_cut ε_full) (ε_d / 2)
  have hεm_pos : 0 < ε_m := lt_min (lt_min hεcut_pos hεfull_pos) (half_pos hεd_pos)
  let K_tot : ℝ := max 1 (max C_extZ (max (C_extf * C_sob) (1 + C_sob)))
  have hKtot_ge1 : 1 ≤ K_tot := le_max_left _ _
  have hKtot_pos : 0 < K_tot := by linarith
  let ε : ℝ := min (ε_m / K_tot) (min (P.lo / (2 * K_tot)) (1 / (2 * K_tot)))
  have hε_pos : 0 < ε := lt_min (div_pos hεm_pos hKtot_pos)
    (lt_min (div_pos hP.lo_pos (by positivity)) (div_pos zero_lt_one (by positivity)))
  let C : ℝ := max C_cut C_full
  let d₀ : ℝ := 4 * (P.hi + 1)
  refine ⟨C, ε, d₀, hε_pos, fun N k hN hk Z f η hZ_per hZ_Cm hη0 hη_le hf => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hf_Cm2 : CmLe P 2 f (C_sob * η) := hSob hN hη0 hf
  have hZ_Cm2 : CmLe P 2 Z ε :=
    ⟨hZ_Cm.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => hZ_Cm.2 i (by omega) q hq⟩
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  let fe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 f
  have hZe_res := hExtZ Z ε hε_pos.le (by rw [← hE_eq]; exact hZ_Cm.1) (by rw [← hE_eq]; exact hZ_Cm.2)
  have hfe_res := hExtf f (C_sob * η) (mul_nonneg hCsob_pos.le hη0)
    (by rw [← hE_eq]; exact hf_Cm2.1) (by rw [← hE_eq]; exact hf_Cm2.2)
  have hZe_per : ∀ x y : ℝ, Ze (x + 2 * π * N, y) = Ze (x, y) := fun x y =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (m + 2) (2 * π * N) (fun q => hZ_per q) (x, y)
  have hfe_per : ∀ x y : ℝ, fe (x + 2 * π * N, y) = fe (x, y) := fun x y =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * N) (fun q => hf.per q) (x, y)
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hq.2)
  have hfe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, fe q = f q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 f (by rw [← hE_eq]; exact hq.2)
  -- Bounds on `δe := C_extZ * ε`, `δfe := C_extf * (C_sob * η)`, `η`:
  have hε_K_em : K_tot * ε ≤ ε_m := by
    have h1 := min_le_left (ε_m / K_tot) (min (P.lo / (2 * K_tot)) (1 / (2 * K_tot)))
    exact (le_div_iff₀ hKtot_pos).1 h1 |> fun h => by linarith
  have hε_K_lo : K_tot * ε ≤ P.lo / 2 := by
    have h1 : ε ≤ P.lo / (2 * K_tot) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (show 0 < 2 * K_tot by positivity)).1 h1
    linarith
  have hε_K_half : K_tot * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * K_tot) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (show 0 < 2 * K_tot by positivity)).1 h1
    linarith
  have hCextZ_le : C_extZ ≤ K_tot := (le_max_left _ _).trans (le_max_right _ _)
  have hCextf_le : C_extf * C_sob ≤ K_tot := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h1sob_le : 1 + C_sob ≤ K_tot := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hδe_le : C_extZ * ε ≤ ε_m := (mul_le_mul_of_nonneg_right hCextZ_le hε_pos.le).trans hε_K_em
  have hδfe_le : C_extf * (C_sob * η) ≤ ε_m := by
    calc C_extf * (C_sob * η) = (C_extf * C_sob) * η := by ring
      _ ≤ K_tot * ε := mul_le_mul hCextf_le hη_le hη0 hKtot_pos.le
      _ ≤ ε_m := hε_K_em
  have hη_em : η ≤ ε_m := by
    calc η ≤ 1 * ε := by linarith
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right hKtot_ge1 hε_pos.le
      _ ≤ ε_m := hε_K_em
  have hδ_sum_lo : ε + C_sob * η ≤ P.lo / 2 := by
    calc ε + C_sob * η ≤ (1 + C_sob) * ε := by nlinarith
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right h1sob_le hε_pos.le
      _ ≤ P.lo / 2 := hε_K_lo
  have hδ_sum_half : ε + C_sob * η ≤ 1 / 2 := by
    calc ε + C_sob * η ≤ (1 + C_sob) * ε := by nlinarith
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right h1sob_le hε_pos.le
      _ ≤ 1 / 2 := hε_K_half
  have hsum_e : C_extZ * ε + C_extf * (C_sob * η) ≤ ε_d := by
    have h1 : ε_m ≤ ε_d / 2 := min_le_right _ _
    linarith
  have hfe_hm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m fe η := by
    have hfm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m f η := (HmLeJ_iff_HmCylJ hP m m).1 hf.bound
    refine CylAlgebra.HmCylJ_congr_ae ?_ hfm
    rw [CylWeak.cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with q hq
    exact (hfe_eq q ⟨trivial, by rw [hE_eq]; exact hq.2⟩).symm
  have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (Nat.cast_le.2 (by omega))
  have hZe_bd2 : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ C_extZ * ε := fun i hi q => hZe_res.2 i (by omega) q
  have hEq_pt : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      (∀ d ≥ 4 * (P.hi + 1),
        graphVel ϱ (some d) P 1 (fun q => Z q + f q) a - graphVel ϱ (some d) P 1 Z a =
          (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel1Cut ϱ d P.hi P.p Ze a,
           MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel2Cut ϱ d P.hi P.p Ze a) ∧
        graphVel' ϱ (some d) P 1 Z f a =
          (MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a, MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) ∧
        HasDerivAt (fun t : ℝ => graphVel ϱ (some d) P 1 (fun q => Z q + t * f q) a)
          (graphVel' ϱ (some d) P 1 Z f a) 0) ∧
      (graphVel ϱ none P 1 (fun q => Z q + f q) a - graphVel ϱ none P 1 Z a =
        (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
           limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p Ze a),
         limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
           limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p Ze a)) ∧
       graphVel' ϱ none P 1 Z f a =
        (limUnder atTop (fun d => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a),
         limUnder atTop (fun d => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)) ∧
       HasDerivAt (fun t : ℝ => graphVel ϱ none P 1 (fun q => Z q + t * f q) a)
         (graphVel' ϱ none P 1 Z f a) 0) := fun a ha =>
    graphVel_sub_zero_and_deriv_eq_multiVel ϱ hP hZ_Cm2 hf_Cm2 hε_pos.le (mul_nonneg hCsob_pos.le hη0)
      hδ_sum_lo hδ_sum_half (mul_nonneg hCextZ_pos.le hε_pos.le) (by positivity)
      hZe_cd2 hZe_bd2 hZe_eq hfe_res.1 hfe_res.2 hfe_eq hεd_le hsum_e
      (hHasD Ze fe (C_extZ * ε) (C_extf * (C_sob * η)) (mul_nonneg hCextZ_pos.le hε_pos.le) (by positivity)
        hsum_e hZe_cd2 hZe_bd2 hfe_res.1 hfe_res.2) ha
  have hae_E : ∀ᵐ q ∂(CylWeak.cylμ (2 * π * N) P.lo P.hi), q.2 ∈ P.E := by
    rw [CylWeak.cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with q hq
    rw [hE_eq]; exact hq.2
  cases k with
  | some d =>
    have hd : 4 * (P.hi + 1) ≤ d := hk
    have hres := hCut N d hN hd Ze fe (C_extZ * ε) (C_extf * (C_sob * η)) η
      (mul_nonneg hCextZ_pos.le hε_pos.le) (hδe_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (by positivity) (hδfe_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hη0 (hη_em.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hZe_res.1 hZe_per hZe_res.2 hfe_res.1 hfe_per hfe_res.2 hfe_hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0) ?_
      exact CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (congrArg Prod.fst ((hEq_pt q hq).1 d hd).1).symm) hres.1
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0) ?_
      exact CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (congrArg Prod.snd ((hEq_pt q hq).1 d hd).1).symm) hres.2.1
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η)) ?_
      refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.1
      have h1 := congrArg Prod.fst ((hEq_pt q hq).1 d hd).1
      have h2 := congrArg Prod.fst ((hEq_pt q hq).1 d hd).2.1
      simp only [Prod.fst_sub] at h1 ⊢; linarith
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η)) ?_
      refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.2
      have h1 := congrArg Prod.snd ((hEq_pt q hq).1 d hd).1
      have h2 := congrArg Prod.snd ((hEq_pt q hq).1 d hd).2.1
      simp only [Prod.snd_sub] at h1 ⊢; linarith
  | none =>
    have hres := hFull N hN Ze fe (C_extZ * ε) (C_extf * (C_sob * η)) η
      (mul_nonneg hCextZ_pos.le hε_pos.le) (hδe_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (by positivity) (hδfe_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hη0 (hη_em.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hZe_res.1 hZe_per hZe_res.2 hfe_res.1 hfe_per hfe_res.2 hfe_hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0) ?_
      exact CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (congrArg Prod.fst (hEq_pt q hq).2.1).symm) hres.1
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0) ?_
      exact CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (congrArg Prod.snd (hEq_pt q hq).2.1).symm) hres.2.1
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)) ?_
      refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.1
      have h1 := congrArg Prod.fst (hEq_pt q hq).2.1
      have h2 := congrArg Prod.fst (hEq_pt q hq).2.2.1
      simp only [Prod.fst_sub] at h1 ⊢; linarith
    · rw [HmLe, HmLeJ_iff_HmCylJ hP]
      refine CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)) ?_
      refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.2
      have h1 := congrArg Prod.snd (hEq_pt q hq).2.1
      have h2 := congrArg Prod.snd (hEq_pt q hq).2.2.1
      simp only [Prod.snd_sub] at h1 ⊢; linarith

/-- `q` has zero extension in `H^m`: it vanishes to order `m` at the endpoints of `E`.
We state it for the `C^{m-1}` representative: all derivatives of order `< m` vanish on the
boundary lines. -/
def ZeroExt (P : Profile) (m : ℕ) (q : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (m - 1 : ℕ) q (univ ×ˢ P.E) ∧
  ∀ i < m, ∀ a : ℝ × ℝ, (|a.2| = P.lo ∨ |a.2| = P.hi) →
    iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) a = 0

private lemma Tcut_one_eq_TcutRaw (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (d : ℝ)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    Tcut ϱ d 1 P Z q a = KernelDxT.TcutRaw ϱ d P.lo P.hi Z q a := by
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  unfold Tcut KernelDxT.TcutRaw
  simp only [div_one, hE_eq]

private lemma dxT_one_eq_dxT_raw (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (k : Option ℝ)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    dxT ϱ k 1 P Z q a = KernelDxT.dxT_raw ϱ k P.lo P.hi Z q a := by
  cases k with
  | some d =>
    exact congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => Tcut_one_eq_TcutRaw ϱ hP d Z q (x, a.2))
  | none =>
    exact congrArg (limUnder atTop) (funext fun d =>
      congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => Tcut_one_eq_TcutRaw ϱ hP d Z q (x, a.2)))

private lemma dxT_raw_congr_Z (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (k : Option ℝ)
    {Z₁ Z₂ q : ℝ × ℝ → ℝ} (hZ : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Z₁ p = Z₂ p)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    KernelDxT.dxT_raw ϱ k P.lo P.hi Z₁ q a = KernelDxT.dxT_raw ϱ k P.lo P.hi Z₂ q a := by
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hTcut : ∀ d x, KernelDxT.TcutRaw ϱ d P.lo P.hi Z₁ q (x, a.2) =
      KernelDxT.TcutRaw ϱ d P.lo P.hi Z₂ q (x, a.2) := fun d x => by
    unfold KernelDxT.TcutRaw
    refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
    refine setIntegral_congr_fun (CylWeak.cylE_measurableSet P.lo P.hi) fun y' hy' => ?_
    have hyE : y' ∈ P.E := by rw [hE_eq]; exact hy'
    rw [hZ (x, a.2) ⟨trivial, ha⟩, hZ (x', y') ⟨trivial, hyE⟩]
  cases k with
  | some d =>
    exact congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => hTcut d x)
  | none =>
    exact congrArg (limUnder atTop) (funext fun d =>
      congrArg (fun f : ℝ → ℝ => deriv f a.1) (funext fun x => hTcut d x))

/-- **Lemma `l:kernel`, (e:tbound)** and its variants:
`‖∂_x(T_Z - T_0) q‖_{H^m} ≤ C_m ‖Z‖_{C^{m+2}} ‖q‖_{H^m}` when `q` has zero extension in `H^m`;
the same with at most `J` vertical derivatives on both sides. -/
theorem kernel_tbound (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N : ℝ) (k : Option ℝ), N₀ ≤ N → KindOK d₀ k →
      ∀ (Z q : ℝ × ℝ → ℝ) (δ A : ℝ) (J : ℕ), PerX N Z → δ ≤ ε → CmLe P (m + 2) Z δ →
        PerX N q → ZeroExt P m q → J ≤ m → HmLeJ N P m J q A →
        HmLeJ N P m J (fun a => dxT ϱ k 1 P Z q a - dxT ϱ k 1 P (fun _ => 0) q a)
          (C * δ * A) := by
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_k, ε_k, hCk_pos, hεk_pos, _, hDxT⟩ :=
    KernelDxT.dxT_sub_zero_HmJ_zeroExt ϱ hP.lo_pos hP.lo_lt_hi hN₀ (by omega : 1 ≤ m)
  refine ⟨C_k * C_ext, ε_k / C_ext, max (4 * (P.hi + 1)) 12, div_pos hεk_pos hCext_pos, ?_⟩
  intro N k hN hk Z q δ A J hZ_per hδ_le hZ_Cm hq_per hq_ze hJ_le hq_hm
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hδ0 : 0 ≤ δ := by
    have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
      ⟨trivial, P.Icc_pos_subset_E hP.lo_pos ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
    exact (norm_nonneg _).trans (hZ_Cm.2 0 (Nat.zero_le _) (0, P.hi) hmem)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  have hZe_res := hExt Z δ hδ0 (by rw [← hE_eq]; exact hZ_Cm.1) (by rw [← hE_eq]; exact hZ_Cm.2)
  have hZe_reg : KernelDxT.HasCReg (2 * π * N) (m + 2) (C_ext * δ) Ze :=
    ⟨hZe_res.1, hZe_res.2, fun p => StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (m + 2) (2 * π * N) hZ_per p⟩
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Z p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hp.2)
  have hδe_le : C_ext * δ ≤ ε_k := by
    have := (le_div_iff₀ hCext_pos).1 hδ_le; linarith
  have hq_ze' : CylSobolev.ZeroExtCyl P.lo P.hi m q := by
    unfold CylSobolev.ZeroExtCyl CylWeak.cylE; rw [← hE_eq]; exact hq_ze
  have hq_hm_abs : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J q |A| := by
    have h1 := (HmLeJ_iff_HmCylJ hP m J).1 hq_hm
    exact ⟨h1.1, by simpa only [sq_abs] using h1.2⟩
  have hres := hDxT (k := k) hN (fun d hd => by subst hd; exact hk) (mul_nonneg hCext_pos.le hδ0) hδe_le hZe_reg
    (abs_nonneg A) hJ_le hq_per hq_ze' hq_hm_abs
  rw [HmLeJ_iff_HmCylJ hP m J]
  have hres_eq : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m J
      (fun a => KernelDxT.dxT_raw ϱ k P.lo P.hi Ze q a - KernelDxT.dxT_raw ϱ k P.lo P.hi (fun _ => 0) q a)
      (C_k * C_ext * δ * A) := by
    refine ⟨hres.1, ?_⟩
    have hsq : (C_k * (C_ext * δ) * |A|) ^ 2 = (C_k * C_ext * δ * A) ^ 2 := by
      have : (C_k * (C_ext * δ) * |A|) ^ 2 = (C_k * C_ext * δ) ^ 2 * |A| ^ 2 := by ring
      rw [this, sq_abs]; ring
    simpa only [hsq] using hres.2
  refine CylAlgebra.HmCylJ_congr_ae ?_ hres_eq
  rw [CylWeak.cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with a ha
  have haE : a.2 ∈ P.E := by rw [hE_eq]; exact ha.2
  rw [dxT_one_eq_dxT_raw ϱ hP k Z q a, dxT_one_eq_dxT_raw ϱ hP k (fun _ => 0) q a,
    dxT_raw_congr_Z ϱ hP k hZe_eq haE]

/-- **Lemma `l:kernel`**, horizontal derivatives alone: (e:tbound) holds in `H^i_x L²_y` for
`0 ≤ i ≤ m` with no boundary condition on `q`. -/
theorem kernel_tbound_horizontal (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ)
    (hm : 7 ≤ m) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N : ℝ) (k : Option ℝ), N₀ ≤ N → KindOK d₀ k →
      ∀ (Z q : ℝ × ℝ → ℝ) (δ A : ℝ) (i : ℕ), PerX N Z → δ ≤ ε → CmLe P (m + 2) Z δ →
        PerX N q → i ≤ m → HmLeJ N P i 0 q A →
        HmLeJ N P i 0 (fun a => dxT ϱ k 1 P Z q a - dxT ϱ k 1 P (fun _ => 0) q a)
          (C * δ * A) := by
  let _ := hm
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_k, ε_k, hCk_pos, hεk_pos, _, hDxT⟩ :=
    KernelDxT.dxT_sub_zero_Hm0_horizontal ϱ hP.lo_pos hP.lo_lt_hi hN₀ m
  refine ⟨C_k * C_ext, ε_k / C_ext, max (4 * (P.hi + 1)) 12, div_pos hεk_pos hCext_pos, ?_⟩
  intro N k hN hk Z q δ A i hZ_per hδ_le hZ_Cm hq_per hi_le hq_hm
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  have hδ0 : 0 ≤ δ := by
    have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
      ⟨trivial, P.Icc_pos_subset_E hP.lo_pos ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
    exact (norm_nonneg _).trans (hZ_Cm.2 0 (Nat.zero_le _) (0, P.hi) hmem)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
  have hZe_res := hExt Z δ hδ0 (by rw [← hE_eq]; exact hZ_Cm.1) (by rw [← hE_eq]; exact hZ_Cm.2)
  have hZe_reg : KernelDxT.HasCReg (2 * π * N) (m + 2) (C_ext * δ) Ze :=
    ⟨hZe_res.1, hZe_res.2, fun p => StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (m + 2) (2 * π * N) hZ_per p⟩
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Z p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hp.2)
  have hδe_le : C_ext * δ ≤ ε_k := by
    have := (le_div_iff₀ hCext_pos).1 hδ_le; linarith
  have hq_hm_abs : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi i 0 q |A| := by
    have h1 := (HmLeJ_iff_HmCylJ hP i 0).1 hq_hm
    exact ⟨h1.1, by simpa only [sq_abs] using h1.2⟩
  have hres := hDxT (k := k) hN (fun d hd => by subst hd; exact hk) (mul_nonneg hCext_pos.le hδ0) hδe_le hZe_reg
    (abs_nonneg A) hi_le hq_per hq_hm_abs
  rw [HmLeJ_iff_HmCylJ hP i 0]
  have hres_eq : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi i 0
      (fun a => KernelDxT.dxT_raw ϱ k P.lo P.hi Ze q a - KernelDxT.dxT_raw ϱ k P.lo P.hi (fun _ => 0) q a)
      (C_k * C_ext * δ * A) := by
    refine ⟨hres.1, ?_⟩
    have hsq : (C_k * (C_ext * δ) * |A|) ^ 2 = (C_k * C_ext * δ * A) ^ 2 := by
      have : (C_k * (C_ext * δ) * |A|) ^ 2 = (C_k * C_ext * δ) ^ 2 * |A| ^ 2 := by ring
      rw [this, sq_abs]; ring
    simpa only [hsq] using hres.2
  refine CylAlgebra.HmCylJ_congr_ae ?_ hres_eq
  rw [CylWeak.cylμ_eq_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with a ha
  have haE : a.2 ∈ P.E := by rw [hE_eq]; exact ha.2
  rw [dxT_one_eq_dxT_raw ϱ hP k Z q a, dxT_one_eq_dxT_raw ϱ hP k (fun _ => 0) q a,
    dxT_raw_congr_Z ϱ hP k hZe_eq haE]

private lemma Profile.IsStrip.E_eq_union {P : Profile} (hP : P.IsStrip) :
    P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
  Set.Subset.antisymm P.E_subset_union
    (Set.union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))

private lemma IsTest.bdd_dxy {N : ℝ} {P : Profile} (hN : 0 < N) (hP : P.IsStrip)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) (i j : ℕ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, |dxy i j ψ q| ≤ M := by
  obtain ⟨hsm, hper, δ, hδ, hzero⟩ := hψ
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hcont : Continuous (fun q : ℝ × ℝ => |dxy i j ψ q|) :=
    ((hsm.continuous_iteratedFDeriv (by simp)).eval_const e).abs
  let K : Set (ℝ × ℝ) := Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, by positivity⟩,
    ⟨by linarith [hP.lo_pos, hP.lo_lt_hi], by linarith [hP.lo_pos, hP.lo_lt_hi]⟩⟩
  obtain ⟨q₀, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨max 0 |dxy i j ψ q₀|, fun q => ?_⟩
  by_cases hy : |q.2| ≤ P.hi
  · have hPpos : 0 < 2 * π * N := by positivity
    let x₀ : ℝ := toIcoMod hPpos 0 q.1
    have hx₀_mem : x₀ ∈ Ico 0 (2 * π * N) := by simpa [zero_add] using toIcoMod_mem_Ico hPpos 0 q.1
    have hx₀_Icc : x₀ ∈ Icc 0 (2 * π * N) := Ico_subset_Icc_self hx₀_mem
    have hq'_K : (x₀, q.2) ∈ K := ⟨hx₀_Icc, abs_le.1 hy⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.1 = x₀ + (k : ℝ) * (2 * π * N) := by
      refine ⟨toIcoDiv hPpos 0 q.1, ?_⟩
      have h := toIcoMod_add_toIcoDiv_zsmul hPpos 0 q.1
      rw [zsmul_eq_mul] at h
      exact h.symm
    have hper_int : ∀ (n : ℤ) (a : ℝ × ℝ), ψ (a.1 + (n : ℝ) * (2 * π * N), a.2) = ψ a := by
      intro n a
      cases n with
      | ofNat m =>
        simpa using Rescale.periodic_add_nat_mul (f := fun u => ψ (u, a.2)) (fun u => hper (u, a.2)) m a.1
      | negSucc m =>
        have h1 := Rescale.periodic_add_nat_mul (f := fun u => ψ (u, a.2)) (fun u => hper (u, a.2))
          (m + 1) (a.1 + ((Int.negSucc m : ℤ) : ℝ) * (2 * π * N))
        have harg : a.1 + ((Int.negSucc m : ℤ) : ℝ) * (2 * π * N) + ((m + 1 : ℕ) : ℝ) * (2 * π * N) = a.1 := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [harg] at h1
        exact h1.symm
    have hshift : dxy i j ψ q = dxy i j ψ (x₀, q.2) := by
      have hpeq : (fun a : ℝ × ℝ => ψ (a + ((k : ℝ) * (2 * π * N), (0 : ℝ)))) = ψ := by
        ext a
        change ψ (a.1 + (k : ℝ) * (2 * π * N), a.2 + 0) = ψ (a.1, a.2)
        rw [add_zero]
        exact hper_int k a
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := ψ)
        ((k : ℝ) * (2 * π * N), (0 : ℝ)) (x₀, q.2)
      rw [hpeq] at h
      have hq_eq : (x₀, q.2) + ((k : ℝ) * (2 * π * N), (0 : ℝ)) = q := by
        ext
        · exact hk.symm
        · simp
      rw [hq_eq] at h
      unfold dxy
      rw [← h]
    rw [hshift]
    exact (hmax hq'_K).trans (le_max_right _ _)
  · push Not at hy
    have hloc : ψ =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {a : ℝ × ℝ | P.hi - δ < |a.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      have hmem : q ∈ {a : ℝ × ℝ | P.hi - δ < |a.2|} := by change P.hi - δ < |q.2|; linarith
      filter_upwards [hopen.mem_nhds hmem] with a ha
      exact hzero a (Or.inr ha.le)
    have h0 : dxy i j ψ q = 0 := by
      unfold dxy
      rw [(hloc.iteratedFDeriv ℝ (i + j)).eq_of_nhds]
      rcases eq_or_ne (i + j) 0 with h0 | hne
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0; simp
      · rw [iteratedFDeriv_const_of_ne hne]; simp
    rw [h0, abs_zero]
    exact le_max_left _ _

/-- **Lemma `l:kernel`**, last sentence of the first paragraph, for the cut-off kernel:
`‖T_Z - T_0‖_{2→2} ≤ C ‖Z‖_{C¹}`. -/
theorem kernel_T_L2 (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N d : ℝ), N₀ ≤ N → d₀ ≤ d →
      ∀ (Z q : ℝ × ℝ → ℝ) (δ A : ℝ), PerX N Z → δ ≤ ε → CmLe P 1 Z δ →
        PerX N q → HmLe N P 0 q A →
        HmLe N P 0 (fun a => Tcut ϱ d 1 P Z q a - Tcut ϱ d 1 P (fun _ => 0) q a)
          (C * δ * A) := by
  let R : ℝ := max 1 (P.hi + P.lo / 2)
  let C : ℝ := (2 * π)⁻¹ * (6 * R) * (16 * √(2 * P.hi) + 8 * P.hi / P.lo ^ 2 + 4 * P.hi)
  let ε : ℝ := min (P.lo / 2) (1 / 8)
  let d₀ : ℝ := max 1 (4 * R + 1)
  have hε_pos : 0 < ε := lt_min (by linarith [hP.lo_pos]) (by norm_num)
  refine ⟨C, ε, d₀, hε_pos, fun N d hN hd Z q δ A _ hδε hZ hq_per hq_H0 => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hPper : 0 < 2 * π * N := by positivity
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := hP.E_eq_union
  have hδ0 : 0 ≤ δ := by
    have h0 := hZ.2 0 (Nat.zero_le 1) (0, P.lo) ⟨trivial, P.Icc_pos_subset_E hP.lo_pos ⟨le_rfl, hP.lo_lt_hi.le⟩⟩
    exact (norm_nonneg _).trans h0
  have hZ_cd : ContDiffOn ℝ 1 Z (univ ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    rw [← hE_eq]; exact hZ.1
  have hZ_bdd : ∀ x, ∀ y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi, |Z (x, y)| ≤ δ := by
    intro x y hy
    have h := hZ.2 0 (Nat.zero_le 1) (x, y) ⟨trivial, by rwa [hE_eq]⟩
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h
  -- Band-Lipschitz bound from `CmLe P 1 Z δ` via `Convex.norm_image_sub_le_of_norm_fderivWithin_le`
  have hband_lip : ∀ (α β : ℝ), α < β → Icc α β ⊆ P.E →
      ∀ (x x' y y' : ℝ), y ∈ Icc α β → y' ∈ Icc α β →
        |Z (x, y) - Z (x', y')| ≤ δ * √((x - x') ^ 2 + (y - y') ^ 2) := by
    intro α β hlt hsub x x' y y' hy hy'
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc α β
    have hS_conv : Convex ℝ S := convex_univ.prod (convex_Icc α β)
    have hS_sub : S ⊆ (univ : Set ℝ) ×ˢ P.E := Set.prod_mono Subset.rfl hsub
    have hS_uniq : UniqueDiffOn ℝ S := UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hlt)
    have hdiff : DifferentiableOn ℝ Z S := (hZ.1.differentiableOn (by simp)).mono hS_sub
    have hfd_le : ∀ p ∈ S, ‖fderivWithin ℝ Z S p‖ ≤ δ := by
      intro p hp
      have hhas : HasFDerivWithinAt Z (fderivWithin ℝ Z (univ ×ˢ P.E) p) S p :=
        ((hZ.1.differentiableOn (by simp)) p (hS_sub hp)).hasFDerivWithinAt.mono hS_sub
      rw [hhas.fderivWithin (hS_uniq p hp)]
      have h1 := hZ.2 1 le_rfl p (hS_sub hp)
      rwa [norm_iteratedFDerivWithin_one (h := hP.uniqueDiffOn_E p (hS_sub hp))] at h1
    have hlip := hS_conv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd_le
      (x := (x', y')) (y := (x, y)) ⟨trivial, hy'⟩ ⟨trivial, hy⟩
    rw [Real.norm_eq_abs] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hδ0)
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y')])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - x')])
  have hZ_lip : ∀ x x', ∀ y ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
      ∀ y' ∈ Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
      (y ∈ Icc (-P.hi) (-P.lo) ∧ y' ∈ Icc (-P.hi) (-P.lo) ∨ y ∈ Icc P.lo P.hi ∧ y' ∈ Icc P.lo P.hi) →
      |Z (x, y) - Z (x', y')| ≤ δ * √((x - x') ^ 2 + (y - y') ^ 2) := by
    rintro x x' y _ y' _ (⟨hy, hy'⟩ | ⟨hy, hy'⟩)
    · exact hband_lip (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos) x x' y y' hy hy'
    · exact hband_lip P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos) x x' y y' hy hy'
  have hZ_mono : ∀ x,
      (∀ y ∈ Icc (-P.hi) (-P.lo), ∀ y' ∈ Icc (-P.hi) (-P.lo), y ≤ y' →
        (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))) ∧
      (∀ y ∈ Icc P.lo P.hi, ∀ y' ∈ Icc P.lo P.hi, y ≤ y' →
        (y' - y) / 2 ≤ (y' + Z (x, y')) - (y + Z (x, y))) := by
    intro x
    have hδ8 : δ ≤ 1 / 8 := hδε.trans (min_le_right _ _)
    constructor <;> intro y hy y' hy' hle
    · have hl := hband_lip (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) (P.Icc_neg_subset_E hP.lo_pos) x x y' y hy' hy
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq (sub_nonneg.2 hle)] at hl
      nlinarith [(abs_le.1 hl).1, hδ8, hle]
    · have hl := hband_lip P.lo P.hi hP.lo_lt_hi (P.Icc_pos_subset_E hP.lo_pos) x x y' y hy' hy
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq (sub_nonneg.2 hle)] at hl
      nlinarith [(abs_le.1 hl).1, hδ8, hle]
  -- Extract `MemLp q 2 μ` and `∫ q² ≤ |A|²` from `HmLe N P 0 q A` via `KernelTL2.L2_sq_le_of_test_bound`
  let μ : Measure (ℝ × ℝ) := cylMeasure N P
  have hμ_eq : μ = (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
    simp [μ, cylMeasure, hE_eq]
  have hq_int : Integrable q ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) := by
    rw [← hμ_eq]; exact hq_H0.1
  have hq_dual : ∀ ψ : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ ψ →
      (∀ x y, ψ (x + 2 * π * N, y) = ψ (x, y)) →
      (∃ δ₀ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ P.lo + δ₀ ∨ P.hi - δ₀ ≤ |a.2|) → ψ a = 0) →
      ∫ a, ψ a ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) ≤ 1 →
      |∫ a, q a * ψ a ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)))| ≤ |A| := by
    intro ψ hsm hper hsupp hL2
    have htest : IsTest N P ψ := ⟨hsm, fun a => hper a.1 a.2, hsupp⟩
    have hL2' : ∫ a, ψ a ^ 2 ∂(cylMeasure N P) ≤ 1 := by rwa [← hμ_eq] at hL2
    have hsq : weakL2 N P 0 0 q ^ 2 ≤ ENNReal.ofReal (|A| ^ 2) := by
      have h0 := hq_H0.2
      simp [hmSq] at h0
      simpa [sq_abs] using h0
    have hle_w : ENNReal.ofReal |∫ a, q a * ψ a ∂(cylMeasure N P)| ≤ weakL2 N P 0 0 q := by
      have hdxy0 : ∀ a, dxy 0 0 ψ a = ψ a := fun a => by simp [dxy]
      unfold weakL2
      have h := le_iSup (fun (φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ a, φ a ^ 2 ∂(cylMeasure N P) ≤ 1}) =>
        ENNReal.ofReal |∫ a, q a * dxy 0 0 φ.1 a ∂(cylMeasure N P)|) ⟨ψ, htest, hL2'⟩
      simpa only [hdxy0] using h
    have hsq2 : ENNReal.ofReal (|∫ a, q a * ψ a ∂(cylMeasure N P)| ^ 2) ≤ ENNReal.ofReal (|A| ^ 2) := by
      rw [ENNReal.ofReal_pow (abs_nonneg _)]
      exact (pow_le_pow_left hle_w 2).trans hsq
    have hr : |∫ a, q a * ψ a ∂(cylMeasure N P)| ^ 2 ≤ |A| ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq2
    rw [← hμ_eq]
    nlinarith [abs_nonneg (∫ a, q a * ψ a ∂(cylMeasure N P)), abs_nonneg A]
  obtain ⟨hq_memLp, hq_L2⟩ :=
    KernelTL2.L2_sq_le_of_test_bound hPper hP.lo_pos hP.lo_lt_hi (abs_nonneg A) hq_int hq_dual
  -- Apply `KernelTL2.Tcut_sub_zero_L2`
  obtain ⟨hdiff_int, hdiff_dual⟩ :=
    KernelTL2.Tcut_sub_zero_L2 ϱ hP.lo_pos hP.lo_lt_hi hPper hd hδ0 hδε (abs_nonneg A)
      hZ_cd hZ_bdd hZ_lip hZ_mono (fun x y => hq_per (x, y)) hq_memLp hq_L2
  have hdiff_eq : (fun a => Tcut ϱ d 1 P Z q a - Tcut ϱ d 1 P (fun _ => 0) q a) =
      fun a =>
        (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')) -
        (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y') * q (x', y')) := by
    ext a
    simp only [Tcut, div_one, hE_eq, add_zero, sub_zero]
  refine ⟨by rw [hdiff_eq]; change Integrable _ μ; rw [hμ_eq]; exact hdiff_int, ?_⟩
  simp only [hmSq, zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero, min_self]
  have hw_le : weakL2 N P 0 0 (fun a => Tcut ϱ d 1 P Z q a - Tcut ϱ d 1 P (fun _ => 0) q a) ≤
      ENNReal.ofReal (C * δ * |A|) := by
    refine iSup_le fun ⟨ψ, htest, hL2⟩ => ?_
    have hdxy0 : ∀ a, dxy 0 0 ψ a = ψ a := fun a => by simp [dxy]
    have hdiff_pt : ∀ a, Tcut ϱ d 1 P Z q a - Tcut ϱ d 1 P (fun _ => 0) q a =
        (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y')) -
        (∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d (a.1 - x', a.2 - y') * q (x', y')) := fun a => congrFun hdiff_eq a
    simp_rw [hdxy0, hdiff_pt]
    obtain ⟨M, hM⟩ := htest.bdd_dxy hN_pos hP 0 0
    have hψ_bdd : ∀ a, ‖ψ a‖ ≤ max 0 M := fun a => by
      rw [Real.norm_eq_abs]; exact (show |ψ a| ≤ M by simpa [dxy] using hM a).trans (le_max_right _ _)
    have hE_vol : volume (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi) < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)
    have hfin_μ : ((volume.restrict (Ioc 0 (2 * π * N))).prod
        (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) univ < ⊤ := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top hE_vol
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 (2 * π * N))).prod
        (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) := ⟨hfin_μ⟩
    have hψ_memLp : MemLp ψ 2 ((volume.restrict (Ioc 0 (2 * π * N))).prod
        (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) :=
      MemLp.of_bound htest.1.continuous.aestronglyMeasurable (max 0 M) (Eventually.of_forall hψ_bdd)
    have hbd := hdiff_dual ψ htest.1.continuous.aestronglyMeasurable hψ_memLp (by rwa [← hμ_eq])
    change ENNReal.ofReal |∫ a, _ ∂μ| ≤ ENNReal.ofReal (C * δ * |A|)
    rw [hμ_eq]
    exact ENNReal.ofReal_le_ofReal hbd
  have hC_nn : 0 ≤ C := by
    dsimp only [C, R]
    have hlo := hP.lo_pos
    have hhi : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
    positivity
  calc weakL2 N P 0 0 (fun a => Tcut ϱ d 1 P Z q a - Tcut ϱ d 1 P (fun _ => 0) q a) ^ 2
      ≤ ENNReal.ofReal (C * δ * |A|) ^ 2 := pow_le_pow_left hw_le 2
    _ = ENNReal.ofReal ((C * δ * |A|) ^ 2) :=
        (ENNReal.ofReal_pow (mul_nonneg (mul_nonneg hC_nn hδ0) (abs_nonneg A)) 2).symm
    _ = ENNReal.ofReal ((C * δ * A) ^ 2) := by
        congr 1; rw [mul_pow, sq_abs, ← mul_pow]

/-- Exact 1D integral identity for the flat-velocity difference `K_d(b) - (U, 0)` on `|w.2| < hi + 2`. -/
private lemma flatVel_cut_sub_stripU_eq (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d : ℝ} (hd : 4 * (P.hi + 2) + 2 ≤ d) {w : ℝ × ℝ} (hw : |w.2| < P.hi + 2) :
    Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ)) =
      ((2 * π)⁻¹ * ∫ y' in Icc (-P.hi) P.hi, P.p y' *
        ∫ u : ℝ, (ϱ.toFun (u / d) - 1) * (1 / √(u ^ 2 + (w.2 - y') ^ 2) - 1 / √(u ^ 2 + 1)), 0) := by
  obtain ⟨Mp, hMp1, hMp⟩ := hP.p_bounded
  have hd_pos : 0 < d := by linarith [hP.lo_pos, hP.lo_lt_hi]
  let f : ℝ × ℝ → ℝ := fun v => P.b v.2
  let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun v => (-P.p v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf_cont : Continuous f := hP.b_smooth.continuous.comp continuous_snd
  have hf'_cont : Continuous f' := (hP.p_continuous.comp continuous_snd).neg.smul continuous_const
  have hf_bdd : ∀ v, |f v| ≤ Mp := fun v => by
    have hr := hP.b_range v.2; rw [abs_of_nonneg hr.1]; exact hr.2.trans hMp1
  have hf'_bdd : ∀ v, ‖f' v‖ ≤ Mp := fun v => by
    simp only [f', norm_smul, Real.norm_eq_abs, abs_neg]
    calc |P.p v.2| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ Mp * 1 := mul_le_mul (hMp v.2) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _) (by positivity)
      _ = Mp := mul_one Mp
  have hf_diff : ∀ v, HasFDerivAt f (f' v) v := fun v =>
    (hP.b_hasDerivAt v.2).comp_hasFDerivAt v (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hKd : Kd ϱ d f w = (∫ z' : ℝ × ℝ, Gcut ϱ d (w - z') * P.p z'.2, 0) := by
    rw [NearPot.Kd_eq_integral_fderiv ϱ hd_pos Mp hf_cont hf'_cont hf_bdd hf'_bdd hf_diff w]
    ext
    · simp only [f', smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_neg,
        MeasureTheory.integral_neg, neg_neg]
    · simp only [f', smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero,
        MeasureTheory.integral_zero]
  rw [hKd]
  ext
  · simp only [Prod.fst_sub]
    have hGint_sub : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (w - z')) volume :=
      (NearPot.Gcut_integrable ϱ hd_pos).comp_sub_left w
    have hprod_int : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (w - z') * P.p z'.2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine (hGint_sub.mul_const Mp).mono'
        (((NearPot.Gcut_measurable ϱ d).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hP.p_continuous.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NearPot.Gcut_nonneg ϱ d _)]
          exact mul_le_mul_of_nonneg_left (hMp z'.2) (NearPot.Gcut_nonneg ϱ d _))
    let c_d : ℝ := (2 * π)⁻¹ * ∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + 1)
    have hsub_zero : ∫ y : ℝ, c_d * P.p y = 0 := by
      rw [MeasureTheory.integral_const_mul, hP.integral_p_eq_zero, mul_zero]
    have houter_int1 : Integrable (fun y : ℝ => ∫ x : ℝ, Gcut ϱ d (w - (x, y)) * P.p y) volume :=
      hprod_int.integral_prod_right
    have houter_int2 : Integrable (fun y : ℝ => c_d * P.p y) volume := hP.p_integrable.const_mul c_d
    have hfirst_eq : (∫ z' : ℝ × ℝ, Gcut ϱ d (w - z') * P.p z'.2) =
        (2 * π)⁻¹ * ∫ y in Icc (-P.hi) P.hi, P.p y *
          ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1)) := by
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hprod_int,
        show (∫ y : ℝ, ∫ x : ℝ, Gcut ϱ d (w - (x, y)) * P.p y) =
          ∫ y : ℝ, ((∫ x : ℝ, Gcut ϱ d (w - (x, y)) * P.p y) - c_d * P.p y) by
          rw [MeasureTheory.integral_sub houter_int1 houter_int2, hsub_zero, sub_zero],
        ← MeasureTheory.integral_indicator measurableSet_Icc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ w.2 := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with y hy
      by_cases hyI : y ∈ Icc (-P.hi) P.hi
      · rw [indicator_of_mem hyI]
        have hy_abs : |y| ≤ P.hi := abs_le.2 hyI
        have hvy_le : |(w.2 - y) / d| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
          have := abs_sub w.2 y; linarith
        have hϱy : ϱ.toFun ((w.2 - y) / d) = 1 := ϱ.one _ hvy_le
        have hshift : ∫ x : ℝ, Gcut ϱ d (w - (x, y)) * P.p y =
            (2 * π)⁻¹ * (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + (w.2 - y) ^ 2)) * P.p y := by
          rw [MeasureTheory.integral_mul_const]
          have hsh := MeasureTheory.integral_sub_left_eq_self (fun u : ℝ => Gcut ϱ d (u, w.2 - y)) volume w.1
          have hrew : ∫ x : ℝ, Gcut ϱ d (w - (x, y)) = ∫ u : ℝ, Gcut ϱ d (u, w.2 - y) := by
            rw [← hsh]; rfl
          rw [hrew]
          have hG : (fun u : ℝ => Gcut ϱ d (u, w.2 - y)) =
              fun u => (2 * π)⁻¹ * (ϱ.toFun (u / d) / √(u ^ 2 + (w.2 - y) ^ 2)) := by
            ext u; unfold Gcut; rw [hϱy, mul_one]; ring
          rw [hG, MeasureTheory.integral_const_mul]
        have h1_int : Integrable (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + (w.2 - y) ^ 2)) volume := by
          have hcont : Continuous (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + (w.2 - y) ^ 2)) :=
            (ϱ.smooth.continuous.comp (continuous_id.div_const d)).div
              (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
              (fun u => (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg u)
                (sq_pos_of_ne_zero (sub_ne_zero.2 hy.symm)))).ne')
          refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -d) (b := d)) fun u hu => ?_)
          by_contra hnot; apply hu
          have habs : d < |u| := by
            by_contra hle; push Not at hle; exact hnot (abs_le.1 hle)
          obtain ⟨r, hr, hsupp⟩ := ϱ.support
          have h0 : ϱ.toFun (u / d) = 0 := hsupp _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; nlinarith)
          simp [h0]
        have h2_int : Integrable (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + 1)) volume := by
          have hcont : Continuous (fun u : ℝ => ϱ.toFun (u / d) / √(u ^ 2 + 1)) :=
            (ϱ.smooth.continuous.comp (continuous_id.div_const d)).div
              (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))
              (fun u => (Real.sqrt_pos.2 (by positivity)).ne')
          refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -d) (b := d)) fun u hu => ?_)
          by_contra hnot; apply hu
          have habs : d < |u| := by
            by_contra hle; push Not at hle; exact hnot (abs_le.1 hle)
          obtain ⟨r, hr, hsupp⟩ := ϱ.support
          have h0 : ϱ.toFun (u / d) = 0 := hsupp _ (by rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]; nlinarith)
          simp [h0]
        have hdiff_u : ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1)) =
            (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + (w.2 - y) ^ 2)) - (∫ u : ℝ, ϱ.toFun (u / d) / √(u ^ 2 + 1)) := by
          rw [← MeasureTheory.integral_sub h1_int h2_int]
          congr 1; ext u; ring
        rw [hshift, hdiff_u]; dsimp only [c_d]; ring
      · rw [indicator_of_notMem hyI]
        have hp0 : P.p y = 0 := hP.p_eq_zero_of_abs (fun hmem => hyI (abs_le.1 hmem.2.le))
        simp [hp0]
    have hstrip_eq : stripU P w.2 =
        (2 * π)⁻¹ * ∫ y in Icc (-P.hi) P.hi, P.p y *
          ∫ u : ℝ, (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1)) := by
      unfold stripU
      rw [← MeasureTheory.integral_indicator measurableSet_Icc, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ w.2 := by rw [ae_iff]; simp
      filter_upwards [hae_ne] with y hy
      by_cases hyI : y ∈ Icc (-P.hi) P.hi
      · rw [indicator_of_mem hyI, (FlatCut.integral_inv_sqrt_sub_eq_neg_two_log ϱ (sub_ne_zero.2 hy.symm)).2]
        ring
      · rw [indicator_of_notMem hyI]
        have hp0 : P.p y = 0 := hP.p_eq_zero_of_abs (fun hmem => hyI (abs_le.1 hmem.2.le))
        simp [hp0]
    rw [hfirst_eq, hstrip_eq, ← mul_sub]
    congr 1
    let R : ℝ := |w.2| + P.hi + 1
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg w.2, hP.lo_pos, hP.lo_lt_hi]
    have hlog := NearPot.integrableOn_abs_log_sub w.2 (-P.hi) P.hi (by linarith [hP.lo_pos, hP.lo_lt_hi])
    have hconst : IntegrableOn (fun _ : ℝ => 2 * log (3 * R) + R ^ 2 + 4) (Icc (-P.hi) P.hi) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hdom_y : IntegrableOn (fun y : ℝ => Mp * (2 * |log (|w.2 - y|)| + (2 * log (3 * R) + R ^ 2 + 4)))
        (Icc (-P.hi) P.hi) volume := ((hlog.const_mul 2).add hconst).const_mul Mp
    have hint1 : IntegrableOn (fun y : ℝ => P.p y *
        ∫ u : ℝ, ϱ.toFun (u / d) * (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1))) (Icc (-P.hi) P.hi) volume := by
      have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
          ϱ.toFun (p.2 / d) * (1 / √(p.2 ^ 2 + (w.2 - p.1) ^ 2) - 1 / √(p.2 ^ 2 + 1))) := by
        refine ((ϱ.smooth.continuous.comp (continuous_snd.div_const d)).measurable).mul ?_
        refine (measurable_const.div ?_).sub (measurable_const.div ?_)
        · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add ((continuous_const.sub continuous_fst).pow 2))).measurable
        · exact (Real.continuous_sqrt.comp ((continuous_snd.pow 2).add continuous_const)).measurable
      refine hdom_y.mono' (hP.p_continuous.aestronglyMeasurable.mul
        hmeas_2d.stronglyMeasurable.integral_prod_right.aestronglyMeasurable) ?_
      have hae_ne : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-P.hi) P.hi), y ≠ w.2 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hae_ne, ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [Real.norm_eq_abs, abs_mul]
      have hvyR : |w.2 - y| ≤ R := (abs_sub w.2 y).trans (by dsimp only [R]; linarith [abs_le.2 hyI])
      exact mul_le_mul (hMp y)
        ((NearPot.abs_integral_bump_inv_sqrt_sub_le ϱ (sub_ne_zero.2 hy.symm) hvyR hR1 d).trans_eq (by ring))
        (abs_nonneg _) (by positivity)
    have hint2 : IntegrableOn (fun y : ℝ => P.p y *
        ∫ u : ℝ, (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1))) (Icc (-P.hi) P.hi) volume := by
      refine hdom_y.mono' ?_ ?_
      · have hlog_m : Measurable (fun y : ℝ => P.p y * (-2 * log |w.2 - y|)) :=
          hP.p_continuous.measurable.mul (measurable_const.mul (Real.measurable_log.comp
            (continuous_abs.comp (continuous_const.sub continuous_id)).measurable))
        refine hlog_m.aestronglyMeasurable.congr ?_
        have hae_ne : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-P.hi) P.hi), y ≠ w.2 :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [hae_ne] with y hy
        rw [(FlatCut.integral_inv_sqrt_sub_eq_neg_two_log ϱ (sub_ne_zero.2 hy.symm)).2]
      · have hae_ne : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-P.hi) P.hi), y ≠ w.2 :=
          ae_restrict_of_ae (by rw [ae_iff]; simp)
        filter_upwards [hae_ne] with y hy
        rw [(FlatCut.integral_inv_sqrt_sub_eq_neg_two_log ϱ (sub_ne_zero.2 hy.symm)).2,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
        have hlogR : 0 ≤ log (3 * R) := Real.log_nonneg (by linarith)
        exact mul_le_mul (hMp y) (by linarith [sq_nonneg R]) (by positivity) (by positivity)
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.integral_congr_ae ?_
    have hae_ne : ∀ᵐ y : ℝ ∂volume.restrict (Icc (-P.hi) P.hi), y ≠ w.2 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hae_ne] with y hy
    have hbase := (FlatCut.integral_inv_sqrt_sub_eq_neg_two_log ϱ (sub_ne_zero.2 hy.symm)).1
    have hmul_int : Integrable (fun u : ℝ => ϱ.toFun (u / d) * (1 / √(u ^ 2 + (w.2 - y) ^ 2) - 1 / √(u ^ 2 + 1))) volume :=
      hbase.norm.mono' ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).aestronglyMeasurable.mul hbase.aestronglyMeasurable)
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ϱ.range _).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (ϱ.range _).2)
    rw [← mul_sub, ← MeasureTheory.integral_sub hmul_int hbase]
    congr 2; ext u; ring
  · simp

/-- **Lemma `l:kernel`**, second paragraph: replacing the full kernel by the cut-off kernel
changes the positive degree terms of the velocity and the differentiated potential by terms
with an additional factor `1/d`, and the flat velocities differ by at most `C_m/d` in `C^m` (on the strip `|Y| ≤ hi + 1`).
We state the consequences that are used: the difference of the two velocities on the graph and
the difference of the two differentiated potentials. -/
theorem kernel_cut_vs_full (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (N₀ : ℝ) (hN₀ : 0 < N₀) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N d : ℝ), N₀ ≤ N → d₀ ≤ d →
      -- the flat velocities
      (∀ i ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ P.hi + 1 → ‖iteratedFDeriv ℝ i
          (fun w => Kd ϱ d (fun v => P.b v.2) w - (stripU P w.2, (0 : ℝ))) z‖ ≤ C / d) ∧
      ∀ (Z : ℝ × ℝ → ℝ) (δ : ℝ), PerX N Z → δ ≤ ε → CmLe P (m + 2) Z δ →
        -- the velocity on a smooth graph, positive degree terms
        CmLe2 P (m + 1) (fun q =>
          (graphVel ϱ (some d) P 1 Z q - graphVel ϱ (some d) P 1 (fun _ => 0) q) -
          (graphVel ϱ none P 1 Z q - graphVel ϱ none P 1 (fun _ => 0) q)) (C * δ / d) ∧
        -- the differentiated potential on `H^m`
        ∀ (q : ℝ × ℝ → ℝ) (A : ℝ), PerX N q → ZeroExt P m q → HmLe N P m q A →
          HmLe N P m (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a)
            (C * A / d) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  obtain ⟨C_flat, hC_flat_nn, hFlat⟩ := FlatCut.flatVel_diff_1D_Cm ϱ hhi_pos hP.p_continuous m
  obtain ⟨C_ext, hC_ext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 2)
  obtain ⟨C_v, ε_v, hC_v_pos, hε_v_pos, hε_v_le, hVel⟩ :=
    SmoothVel.velCut_contDiff_and_bound ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m
  obtain ⟨C_t, ε_t, hC_t_pos, hε_t_pos, _hε_t_le, hTail⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) m
  obtain ⟨C_dx, ε_dx, hC_dx_pos, hε_dx_pos, hDx⟩ :=
    TailDxT.tail_dxT_weak_bound ϱ hP.lo_pos hP.lo_lt_hi m
  let ε : ℝ := min (min (min (min ε_v ε_t / C_ext) ε_dx) (P.lo / 2)) (1 / 2)
  have hε_pos : 0 < ε :=
    lt_min (lt_min (lt_min (div_pos (lt_min hε_v_pos hε_t_pos) hC_ext_pos) hε_dx_pos)
      (by linarith [hP.lo_pos])) (by norm_num)
  let d₀ : ℝ := max (4 * (P.hi + 2) + 2) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let C : ℝ := max C_flat (max (2 * C_t * C_ext) (((m + 1 : ℕ) : ℝ) * C_dx))
  have hC_nn : 0 ≤ C := le_trans hC_flat_nn (le_max_left _ _)
  refine ⟨C, ε, d₀, hε_pos, fun N d hN hd => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  have hd_flat : 4 * (P.hi + 2) + 2 ≤ d := (le_max_left _ _).trans hd
  have hd_flat1 : 4 * (P.hi + 1) + 1 ≤ d := by linarith
  have hd_hi : 4 * (P.hi + 1) ≤ d := by linarith
  have hd_dx : max (4 * (P.hi + 1)) 12 ≤ d := max_le hd_hi ((le_max_right _ _).trans hd)
  refine ⟨?_, ?_⟩
  · -- Part 1: Flat velocity `C^m` `O(1/d)` bound on `|z.2| ≤ P.hi + 1`!
    obtain ⟨hg_cd, hg_bd⟩ := hFlat d hd_flat1
    intro i hi z hz
    have hbd := FlatCut.norm_iteratedFDeriv_snd_inl_le hg_cd hg_bd
      (fun w hw => flatVel_cut_sub_stripU_eq ϱ hP hd_flat hw) hi hz
    exact hbd.trans (div_le_div_of_nonneg_right (le_max_left _ _) hd_pos.le)
  · intro Z δ hZ_per hδ_le hZ_Cm
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
      Subset.antisymm P.E_subset_union
        (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
    have hδ0 : 0 ≤ δ := by
      have hmem : ((0 : ℝ), P.hi) ∈ (univ : Set ℝ) ×ˢ P.E :=
        ⟨trivial, P.Icc_pos_subset_E hP.lo_pos ⟨hP.lo_lt_hi.le, le_rfl⟩⟩
      exact (norm_nonneg _).trans (hZ_Cm.2 0 (Nat.zero_le _) _ hmem)
    have hZ_cd' : ContDiffOn ℝ (m + 2 : ℕ) Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
      rw [← hE_eq]; exact hZ_Cm.1
    have hZ_bd' : ∀ i ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi),
        ‖iteratedFDerivWithin ℝ i Z ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) q‖ ≤ δ := by
      rw [← hE_eq]; exact hZ_Cm.2
    refine ⟨?_, ?_⟩
    · -- Part 2: Positive-degree velocity difference `C^{m+1}` `O(δ / d)` bound!
      have hok : GraphOK P Z :=
        GraphOK_of_CmLe_small hP (by omega) hZ_Cm
          (hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
          (hδ_le.trans (min_le_right _ _))
      let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 2) Z
      have hZe_res := hExt Z δ hδ0 hZ_cd' hZ_bd'
      have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
        StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 2) Z (by rw [← hE_eq]; exact hq.2)
      have hδe_le_min : C_ext * δ ≤ min ε_v ε_t := by
        have h1 : δ ≤ min ε_v ε_t / C_ext :=
          hδ_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        linarith [(le_div_iff₀ hC_ext_pos).1 h1]
      have hδe_le_v : C_ext * δ ≤ ε_v := hδe_le_min.trans (min_le_left _ _)
      have hδe_le_t : C_ext * δ ≤ ε_t := hδe_le_min.trans (min_le_right _ _)
      have hδe_le4 : C_ext * δ ≤ 1 / 4 := hδe_le_v.trans hε_v_le
      have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (Nat.cast_le.2 (by omega))
      have hZe_bd2 : ∀ i ≤ 2, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze q‖ ≤ C_ext * δ :=
        fun i hi q => hZe_res.2 i (by omega) q
      let f₁ : ℝ → ℝ × ℝ → ℝ := fun d' a => ∑' n : ℕ, SmoothVel.velTerm1 P.hi (fun u => ϱ.toFun (u / d')) P.p Ze n a
      let f₂ : ℝ → ℝ × ℝ → ℝ := fun d' a => ∑' n : ℕ, SmoothVel.velTerm2 P.hi (fun u => ϱ.toFun (u / d'))
        (fun u => d'⁻¹ * deriv ϱ.toFun (u / d')) P.p Ze n a
      have hf_eq : ∀ d' ≥ 4 * (P.hi + 1), ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
          graphVel ϱ (some d') P 1 Z q - graphVel ϱ (some d') P 1 (fun _ => 0) q = (f₁ d' q, f₂ d' q) :=
        fun d' hd' q hq => graphVel_cut_sub_zero_eq_series ϱ hP hd' hZ_Cm hok
          (mul_nonneg hC_ext_pos.le hδ0) hδe_le4 hZe_cd2 hZe_bd2 hZe_eq hq.2
      have hlim1 := SmoothVel.contDiff_limUnder_of_cauchy_inv (show 0 < 4 * (P.hi + 1) by linarith)
        (mul_nonneg hC_t_pos.le (mul_nonneg hC_ext_pos.le hδ0)) f₁
        (fun d' hd' => (hVel d' hd' Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).1.1)
        (fun d' hd' i hi a =>
          (hVel d' hd' Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).1.2 i hi a)
        (fun d₁ d₂ hd₁ hd12 i hi a =>
          (hTail d₁ d₂ hd₁ hd12 Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_t hZe_res.1 hZe_res.2).1.2 i hi a)
      have hlim2 := SmoothVel.contDiff_limUnder_of_cauchy_inv (show 0 < 4 * (P.hi + 1) by linarith)
        (mul_nonneg hC_t_pos.le (mul_nonneg hC_ext_pos.le hδ0)) f₂
        (fun d' hd' => (hVel d' hd' Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).2.1)
        (fun d' hd' i hi a =>
          (hVel d' hd' Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_v hZe_res.1 hZe_res.2).2.2 i hi a)
        (fun d₁ d₂ hd₁ hd12 i hi a =>
          (hTail d₁ d₂ hd₁ hd12 Ze (C_ext * δ) (mul_nonneg hC_ext_pos.le hδ0) hδe_le_t hZe_res.1 hZe_res.2).2.2 i hi a)
      have hdiff_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
          (graphVel ϱ (some d) P 1 Z q - graphVel ϱ (some d) P 1 (fun _ => 0) q) -
          (graphVel ϱ none P 1 Z q - graphVel ϱ none P 1 (fun _ => 0) q) =
            (f₁ d q - limUnder atTop (fun d' => f₁ d' q),
             f₂ d q - limUnder atTop (fun d' => f₂ d' q)) := by
        intro q hq
        rw [hf_eq d hd_hi q hq]
        have hnone := graphVel_none_sub_zero_eq_limUnder ϱ hP (Z := Z) (a := q)
          (v₁ := limUnder atTop (fun d' => f₁ d' q)) (v₂ := limUnder atTop (fun d' => f₂ d' q))
          ((hlim1.1 q).congr' (by filter_upwards [eventually_ge_atTop (4 * (P.hi + 1))] with d' hd'
                                  exact (congrArg Prod.fst (hf_eq d' hd' q hq)).symm))
          ((hlim2.1 q).congr' (by filter_upwards [eventually_ge_atTop (4 * (P.hi + 1))] with d' hd'
                                  exact (congrArg Prod.snd (hf_eq d' hd' q hq)).symm))
        rw [hnone]; rfl
      have h2C_le : 2 * (C_t * (C_ext * δ)) / d ≤ C * δ / d := by
        have h1 : 2 * C_t * C_ext ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        calc 2 * (C_t * (C_ext * δ)) / d = (2 * C_t * C_ext) * δ / d := by ring
          _ ≤ C * δ / d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hδ0) hd_pos.le
      refine ⟨CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.fst (hdiff_eq q hq))
          (hlim1.2.2.2 d hd_hi).1 (fun i hi a => ((hlim1.2.2.2 d hd_hi).2 i hi a).trans h2C_le),
        CmLe_of_contDiff_global_congr hP (fun q hq => congrArg Prod.snd (hdiff_eq q hq))
          (hlim2.2.2.2 d hd_hi).1 (fun i hi a => ((hlim2.2.2.2 d hd_hi).2 i hi a).trans h2C_le)⟩
    · -- Part 3: Differentiated potential difference `H^m` `O(A / d)` bound!
      intro q A hq_per hq_ze hq_Hm
      have hPper : 0 < 2 * π * N := by positivity
      let μE : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))
      have hμ_eq : cylMeasure N P = μE := by simp [cylMeasure, μE, hE_eq]
      have hq_int : Integrable q μE := by rw [← hμ_eq]; exact hq_Hm.1
      have hq_dual : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ x y, ψ (x + 2 * π * N, y) = ψ (x, y)) →
          (∃ δ₀ > 0, ∀ a : ℝ × ℝ, (|a.2| ≤ P.lo + δ₀ ∨ P.hi - δ₀ ≤ |a.2|) → ψ a = 0) →
          ∫ a, ψ a ^ 2 ∂μE ≤ 1 → |∫ a, q a * ψ a ∂μE| ≤ |A| := by
        intro ψ hsm hper hsupp hL2
        have htest : IsTest N P ψ := ⟨hsm, fun a => hper a.1 a.2, hsupp⟩
        have hL2' : ∫ a, ψ a ^ 2 ∂(cylMeasure N P) ≤ 1 := by rwa [hμ_eq]
        have hw0_le : weakL2 N P 0 0 q ^ 2 ≤ hmSq N P m m q := by
          unfold hmSq
          calc weakL2 N P 0 0 q ^ 2
              ≤ ∑ j ∈ Finset.range (min m (m - 0) + 1), weakL2 N P 0 j q ^ 2 :=
                Finset.single_le_sum (f := fun j => weakL2 N P 0 j q ^ 2)
                  (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos _))
            _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N P i j q ^ 2 :=
                Finset.single_le_sum
                  (f := fun i => ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N P i j q ^ 2)
                  (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos _))
        have hsq : weakL2 N P 0 0 q ^ 2 ≤ ENNReal.ofReal (|A| ^ 2) := by
          simpa [sq_abs] using hw0_le.trans hq_Hm.2
        have hle_w : ENNReal.ofReal |∫ a, q a * ψ a ∂(cylMeasure N P)| ≤ weakL2 N P 0 0 q := by
          have hdxy0 : ∀ a, dxy 0 0 ψ a = ψ a := fun a => by simp [dxy]
          unfold weakL2
          have h := le_iSup (fun (φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ a, φ a ^ 2 ∂(cylMeasure N P) ≤ 1}) =>
            ENNReal.ofReal |∫ a, q a * dxy 0 0 φ.1 a ∂(cylMeasure N P)|) ⟨ψ, htest, hL2'⟩
          simpa only [hdxy0] using h
        have hsq2 : ENNReal.ofReal (|∫ a, q a * ψ a ∂(cylMeasure N P)| ^ 2) ≤ ENNReal.ofReal (|A| ^ 2) := by
          rw [ENNReal.ofReal_pow (abs_nonneg _)]
          exact (pow_le_pow_left hle_w 2).trans hsq
        have hr : |∫ a, q a * ψ a ∂(cylMeasure N P)| ^ 2 ≤ |A| ^ 2 :=
          (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq2
        rw [← hμ_eq]
        nlinarith [abs_nonneg (∫ a, q a * ψ a ∂(cylMeasure N P)), abs_nonneg A]
      obtain ⟨_, hq_L2⟩ :=
        KernelTL2.L2_sq_le_of_test_bound hPper hP.lo_pos hP.lo_lt_hi (abs_nonneg A) hq_int hq_dual
      rw [sq_abs] at hq_L2
      have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q ((univ : Set ℝ) ×ˢ (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi)) := by
        rw [← hE_eq]; exact hq_ze.1.of_le (Nat.cast_le.2 (by omega))
      have hδ_dx : δ ≤ ε_dx := hδ_le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      obtain ⟨hdiff_int, hdiff_weak⟩ :=
        hDx hN_pos hd_dx hZ_per hδ_dx hZ_cd' hZ_bd' hq_per hq_cd1 hq_L2
      have hT_eq : ∀ d' : ℝ, ∀ a : ℝ × ℝ,
          Tcut ϱ d' 1 P Z q a =
            ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
              Gcut ϱ d' (a.1 - x', a.2 - y' + Z a - Z (x', y')) * q (x', y') := fun d' a => by
        simp only [Tcut, div_one, hE_eq]
      have hD_eq : (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) =
          fun a =>
            deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
              Gcut ϱ d (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y')) a.1 -
            limUnder atTop (fun d' =>
              deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
                Gcut ϱ d' (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y')) a.1) := by
        ext a; simp only [dxT, hT_eq]
      refine ⟨by rw [hμ_eq, hD_eq]; exact hdiff_int, ?_⟩
      -- Bound each `weakL2 N P i j` by `C_dx * |A| / d`, then sum over at most `(m + 1)^2` pairs!
      have hw_le : ∀ i j : ℕ, i + j ≤ m →
          weakL2 N P i j (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) ^ 2 ≤
            ENNReal.ofReal ((C_dx * |A| / d) ^ 2) := by
        intro i j hij
        have h1 : weakL2 N P i j (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) ≤
            ENNReal.ofReal (C_dx * |A| / d) := by
          refine iSup_le fun ⟨ψ, htest, hL2⟩ => ?_
          dsimp only
          have hD_pt : ∀ p, dxT ϱ (some d) 1 P Z q p - dxT ϱ none 1 P Z q p =
              deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
                Gcut ϱ d (x - x', p.2 - y' + Z (x, p.2) - Z (x', y')) * q (x', y')) p.1 -
              limUnder atTop (fun d' =>
                deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
                  Gcut ϱ d' (x - x', p.2 - y' + Z (x, p.2) - Z (x', y')) * q (x', y')) p.1) :=
            fun p => congrFun hD_eq p
          have hdxy_eq : ∀ p, dxy i j ψ p = TailDxT.dxyAux i j ψ p := fun _ => rfl
          simp_rw [hD_pt, hdxy_eq]
          rw [hμ_eq]
          exact ENNReal.ofReal_le_ofReal (hdiff_weak i j hij ψ htest.1 htest.2.1 htest.2.2 (by rwa [hμ_eq] at hL2))
        calc weakL2 N P i j (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) ^ 2
            ≤ ENNReal.ofReal (C_dx * |A| / d) ^ 2 := pow_le_pow_left h1 2
          _ = ENNReal.ofReal ((C_dx * |A| / d) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
      unfold hmSq
      have hsum_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
            weakL2 N P i j (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) ^ 2 ≤
          ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal ((C_dx * |A| / d) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hsub_rng : Finset.range (min m (m - i) + 1) ⊆ Finset.range (m + 1) :=
          Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))
        calc ∑ j ∈ Finset.range (min m (m - i) + 1),
              weakL2 N P i j (fun a => dxT ϱ (some d) 1 P Z q a - dxT ϱ none 1 P Z q a) ^ 2
            ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal ((C_dx * |A| / d) ^ 2) :=
              Finset.sum_le_sum fun j hj => hw_le i j (by
                have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                have : j ≤ m - i := hj_le.trans (min_le_right _ _)
                omega)
          _ ≤ ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal ((C_dx * |A| / d) ^ 2) :=
              Finset.sum_le_sum_of_subset hsub_rng
      refine hsum_le.trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hC_ge : ((m + 1 : ℕ) : ℝ) * C_dx ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : (((m + 1 : ℕ) : ℝ) * C_dx * |A| / d) ^ 2 ≤ (C * |A| / d) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (abs_nonneg A)) hd_pos.le) 2
      have h2 : (C * |A| / d) ^ 2 = (C * A / d) ^ 2 := by rw [div_pow, mul_pow, sq_abs, ← mul_pow, ← div_pow]
      linarith [show ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (C_dx * |A| / d) ^ 2 =
        (((m + 1 : ℕ) : ℝ) * C_dx * |A| / d) ^ 2 by ring]

private lemma physScalar_scaleX (P : Profile) (lam : ℝ) (Z : ℝ × ℝ → ℝ) :
    physScalar P lam Z = physScalar P 1 (fun a => Z (lam * a.1, a.2)) := by
  ext z
  dsimp only [physScalar, graphScalar]
  have heq : ∀ y : ℝ, Z (lam * z.1, y) = Z (lam * (1 * z.1), y) := fun y => by rw [one_mul]
  by_cases h : ∃ y ∈ P.E, y + Z (lam * z.1, y) ≤ z.2
  · have h' : ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := by simpa only [← heq] using h
    simp only [h, h', ↓reduceIte]
    congr 2; ext y; simp [heq y]
  · have h' : ¬ ∃ y ∈ P.E, y + Z (lam * (1 * z.1), y) ≤ z.2 := by simpa only [← heq] using h
    simp only [h, h', ↓reduceIte]

private lemma graphVel_scaleX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ}
    (hlam : lam ≠ 0) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel ϱ k P lam Z q = graphVel ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  simp only [graphVel, physScalar_scaleX P lam Z, div_one, mul_div_cancel₀ _ hlam]

private lemma Kd_perX (ϱ : GevreyBump) (d N : ℝ) {θ : ℝ × ℝ → ℝ} (hθ : PerX N θ) :
    PerX N (Kd ϱ d θ) := by
  have hpot : (fun z : ℝ × ℝ => nearPotential ϱ d θ (z + (2 * π * N, (0 : ℝ)))) =
      nearPotential ϱ d θ := by
    ext z
    dsimp only [nearPotential]
    have hfn : (fun w : ℝ × ℝ => Gcut ϱ d (z + (2 * π * N, 0) - w) * θ w) =
        fun w => (fun u => Gcut ϱ d (z - u) * θ u) (w - (2 * π * N, 0)) := by
      ext w
      have harg : z + (2 * π * N, (0 : ℝ)) - w = z - (w - (2 * π * N, (0 : ℝ))) := by
        ext <;> simp; ring
      have hθw : θ w = θ (w - (2 * π * N, (0 : ℝ))) := by
        have h1 := hθ (w.1 - 2 * π * N, w.2)
        change θ w = θ (w.1 - 2 * π * N, w.2 - 0)
        rw [sub_zero]
        simpa [sub_add_cancel] using h1
      rw [harg, hθw]
    rw [hfn]
    exact integral_sub_right_eq_self (fun u : ℝ × ℝ => Gcut ϱ d (z - u) * θ u) (2 * π * N, (0 : ℝ))
  intro z
  dsimp only [Kd]
  have hfd : fderiv ℝ (fun w : ℝ × ℝ => nearPotential ϱ d θ (w + (2 * π * N, (0 : ℝ)))) z =
      fderiv ℝ (nearPotential ϱ d θ) (z + (2 * π * N, (0 : ℝ))) :=
    fderiv_comp_add_right (2 * π * N, (0 : ℝ))
  rw [hpot] at hfd
  have hz : z + (2 * π * N, (0 : ℝ)) = (z.1 + 2 * π * N, z.2) := by ext <;> simp
  rw [hz] at hfd
  rw [← hfd]

private lemma graphVel_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (N : ℝ)
    {Z : ℝ × ℝ → ℝ} (hZ : PerX N Z) : PerX N (graphVel ϱ k P 1 Z) := by
  have hθ : PerX N (physScalar P 1 Z) := fun z => by
    dsimp only [physScalar, graphScalar]
    have hZeq : ∀ y : ℝ, Z (1 * (z.1 + 2 * π * N), y) = Z (1 * z.1, y) := fun y => by
      simp only [one_mul]; exact hZ (z.1, y)
    by_cases h : ∃ y ∈ P.E, y + Z (1 * z.1, y) ≤ z.2
    · have h' : ∃ y ∈ P.E, y + Z (1 * (z.1 + 2 * π * N), y) ≤ z.2 := by simpa only [hZeq] using h
      simp only [h, h', ↓reduceIte]
      congr 2; ext y; simp [hZ (z.1, y)]
    · have h' : ¬ ∃ y ∈ P.E, y + Z (1 * (z.1 + 2 * π * N), y) ≤ z.2 := by simpa only [hZeq] using h
      simp only [h, h', ↓reduceIte]
  have hself : PerX N (selfVel ϱ k (physScalar P 1 Z)) := by
    cases k with
    | some d => exact Kd_perX ϱ d N hθ
    | none =>
      intro z
      dsimp only [selfVel, fullVel]
      congr 1; funext d
      exact Kd_perX ϱ d N hθ z
  intro q
  dsimp only [graphVel]
  rw [div_one, div_one, hZ q]
  exact hself (q.1, q.2 + Z q)

private lemma HmLe_rescale_up {P : Profile} (hP : P.IsStrip) {N lam : ℝ} {K m : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) (hK : 1 ≤ K)
    {f : ℝ × ℝ → ℝ} {η : ℝ} (hf_per : PerX N f) (hf : HmLe N P m f η) :
    let N' : ℝ := (K : ℝ) * (N / lam)
    let s : ℝ := √(K : ℝ) * max (lam ^ m / √lam) (1 / √lam)
    HmLe N' P m (fun q => f (lam * q.1, q.2)) (s * η) := by
  intro N' s
  have hPpos : 0 < 2 * π * N := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hN'_pos : 0 < N' := by positivity
  have hP'_eq : 2 * π * N' = (K : ℝ) * (2 * π * N / lam) := by dsimp only [N']; ring
  have hE_meas : MeasurableSet P.E := by
    rw [hP.E_eq_union]; exact measurableSet_Icc.union measurableSet_Icc
  have hs_nn : 0 ≤ s := by positivity
  -- Step 1: Integrability on `cylMeasure N' P`
  have hint' : Integrable (fun q : ℝ × ℝ => f (lam * q.1, q.2)) (cylMeasure N' P) := by
    dsimp only [cylMeasure]
    rw [hP'_eq]
    have h1 : Integrable (fun q : ℝ × ℝ => f (lam * q.1, q.2))
        ((volume.restrict (Ioc 0 (2 * π * N / lam))).prod (volume.restrict P.E)) := by
      rw [Rescale.integrable_prod_scaleX_iff (a := 0) (b := 2 * π * N / lam) hlam f]
      have hf1 : Integrable f ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) := hf.1
      simpa only [mul_zero, mul_div_cancel₀ _ hlam.ne'] using hf1
    exact Rescale.integrable_prod_period_mul (div_pos hPpos hlam) K
      (fun x y => by
        have harg : lam * (x + 2 * π * N / lam) = lam * x + 2 * π * N := by field_simp [hlam.ne']
        rw [harg]; exact hf_per (lam * x, y)) h1
  refine ⟨hint', ?_⟩
  -- Step 2: `weakL2 N' P i j ft ≤ ENNReal.ofReal s * weakL2 N P i j f` for `i ≤ m`
  have hw_le : ∀ i j : ℕ, i ≤ m →
      weakL2 N' P i j (fun q => f (lam * q.1, q.2)) ≤ ENNReal.ofReal s * weakL2 N P i j f := by
    intro i j hi
    refine iSup_le fun ⟨ψ, htest, hL2⟩ => ?_
    obtain ⟨M0, hM0⟩ := htest.bdd_dxy hN'_pos hP 0 0
    have hψ_bdd : ∀ q, |ψ q| ≤ max 0 M0 := fun q => (show |ψ q| ≤ M0 by simpa [dxy] using hM0 q).trans (le_max_right _ _)
    have hE_vol : volume P.E < ⊤ := by
      rw [hP.E_eq_union]
      exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)
    have hfin' : ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) univ < ⊤ := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top hE_vol
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) := ⟨hfin'⟩
    have hψ_sq_int : Integrable (fun q => ψ q ^ 2)
        ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) :=
      Integrable.of_bound (htest.1.continuous.pow 2).aestronglyMeasurable ((max 0 M0) ^ 2)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd q) 2)
    have hper' : ∀ x y, ψ (x + (K : ℝ) * (2 * π * N / lam), y) = ψ (x, y) := fun x y => by
      rw [← hP'_eq]; exact htest.2.1 (x, y)
    have hL2' : ∫ q, ψ q ^ 2 ∂((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) ≤ 1 := by
      rw [← hP'_eq]; exact hL2
    obtain ⟨hsm_a, hper_a, hzero_a, hL2_a, hid_a⟩ :=
      Rescale.test_avg_up hPpos hlam hK hE_meas (fun x y => hf_per (x, y)) hf.1
        htest.1 hper' hL2' hψ_sq_int (fun a b => htest.bdd_dxy hN'_pos hP a b)
    let ψ_avg : ℝ × ℝ → ℝ := fun q =>
      (√((K : ℝ) * lam))⁻¹ * ∑ k ∈ Finset.range K, ψ (q.1 / lam + (k : ℝ) * (2 * π * N / lam), q.2)
    have htest_a : IsTest N P ψ_avg := by
      refine ⟨hsm_a, fun q => hper_a q.1 q.2, ?_⟩
      obtain ⟨δ, hδ, hz⟩ := htest.2.2
      exact ⟨δ, hδ, fun q hq => hzero_a q (fun x => hz (x, q.2) hq)⟩
    have hid := hid_a i j
    have hcoeff : √(K : ℝ) * lam ^ i / √lam ≤ s := by
      have hl : lam ^ i / √lam ≤ max (lam ^ m / √lam) (1 / √lam) := by
        rcases le_total 1 lam with h1 | h1
        · exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ h1 hi) (Real.sqrt_nonneg _)).trans (le_max_left _ _)
        · exact (div_le_div_of_nonneg_right (pow_le_one₀ hlam.le h1) (Real.sqrt_nonneg _)).trans (le_max_right _ _)
      dsimp only [s]; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
    have hmain : |∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂(cylMeasure N' P)| ≤
        s * |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)| := by
      change |∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂((volume.restrict (Ioc 0 (2 * π * N'))).prod (volume.restrict P.E))| ≤ _
      rw [hP'_eq]
      change |∫ q, f (lam * q.1, q.2) * iteratedFDeriv ℝ (i + j) ψ q _ ∂_| ≤ _
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    calc ENNReal.ofReal |∫ q, f (lam * q.1, q.2) * dxy i j ψ q ∂(cylMeasure N' P)|
        ≤ ENNReal.ofReal (s * |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)|) :=
          ENNReal.ofReal_le_ofReal hmain
      _ = ENNReal.ofReal s * ENNReal.ofReal |∫ q, f q * dxy i j ψ_avg q ∂(cylMeasure N P)| :=
          ENNReal.ofReal_mul hs_nn
      _ ≤ ENNReal.ofReal s * weakL2 N P i j f := by
          gcongr
          exact le_iSup (fun (φ : {φ : ℝ × ℝ → ℝ // IsTest N P φ ∧ ∫ q, φ q ^ 2 ∂(cylMeasure N P) ≤ 1}) =>
            ENNReal.ofReal |∫ q, f q * dxy i j φ.1 q ∂(cylMeasure N P)|) ⟨ψ_avg, htest_a, hL2_a⟩
  -- Step 3: Sum squares over `(i, j)`
  have hsum_le : hmSq N' P m m (fun q => f (lam * q.1, q.2)) ≤
      ENNReal.ofReal (s ^ 2) * hmSq N P m m f := by
    unfold hmSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc weakL2 N' P i j (fun q => f (lam * q.1, q.2)) ^ 2
        ≤ (ENNReal.ofReal s * weakL2 N P i j f) ^ 2 := pow_le_pow_left (hw_le i j hi_le) 2
      _ = ENNReal.ofReal s ^ 2 * weakL2 N P i j f ^ 2 := mul_pow _ _ 2
      _ = ENNReal.ofReal (s ^ 2) * weakL2 N P i j f ^ 2 := by rw [ENNReal.ofReal_pow hs_nn]
  calc hmSq N' P m m (fun q => f (lam * q.1, q.2))
      ≤ ENNReal.ofReal (s ^ 2) * hmSq N P m m f := hsum_le
    _ ≤ ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (η ^ 2) := by gcongr; exact hf.2
    _ = ENNReal.ofReal ((s * η) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg s), ← mul_pow]

private lemma HmLe_rescale_down {P : Profile} (hP : P.IsStrip) {N lam : ℝ} {K m : ℕ}
    (hN : 0 < N) (hlam : 0 < lam) (hK : 1 ≤ K)
    {gt : ℝ × ℝ → ℝ} {B : ℝ} (hg_per : PerX (N / lam) gt)
    (hg : HmLe ((K : ℝ) * (N / lam)) P m gt B) :
    let r : ℝ := (√(K : ℝ))⁻¹ * max (√lam) (√lam / lam ^ m)
    HmLe N P m (fun q => gt (q.1 / lam, q.2)) (r * B) := by
  intro r
  have hPpos : 0 < 2 * π * N := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let N' : ℝ := (K : ℝ) * (N / lam)
  have hP'_eq : 2 * π * N' = (K : ℝ) * (2 * π * N / lam) := by dsimp only [N']; ring
  have hE_meas : MeasurableSet P.E := by
    rw [hP.E_eq_union]; exact measurableSet_Icc.union measurableSet_Icc
  have hr_nn : 0 ≤ r := by positivity
  have hg_per' : ∀ x y, gt (x + 2 * π * N / lam, y) = gt (x, y) := fun x y => by
    have hrew : 2 * π * N / lam = 2 * π * (N / lam) := by ring
    rw [hrew]; exact hg_per (x, y)
  have hg_int' : Integrable gt ((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) := by
    rw [← hP'_eq]; exact hg.1
  have hE_vol : volume P.E < ⊤ := by
    rw [hP.E_eq_union]
    exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)
  have hfin_N : ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) univ < ⊤ := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top hE_vol
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) := ⟨hfin_N⟩
  -- Step 1: Integrability on `cylMeasure N P` (apply `test_scale_down` to `φ = 0`)
  have hint_down : Integrable (fun q => gt (q.1 / lam, q.2)) (cylMeasure N P) := by
    have h0 := (Rescale.test_scale_down hPpos hlam hK hE_meas hg_per' hg_int'
      (φ := fun _ => (0 : ℝ)) contDiff_const (fun _ _ => rfl) (by simp)
      (by simp) (fun _ _ => ⟨0, fun q => by simp⟩)).2.2.2.2.1
    exact h0
  refine ⟨hint_down, ?_⟩
  -- Step 2: `weakL2 N P i j g ≤ ENNReal.ofReal r * weakL2 N' P i j gt` for `i ≤ m`
  have hw_le : ∀ i j : ℕ, i ≤ m →
      weakL2 N P i j (fun q => gt (q.1 / lam, q.2)) ≤ ENNReal.ofReal r * weakL2 N' P i j gt := by
    intro i j hi
    refine iSup_le fun ⟨φ, htest, hL2⟩ => ?_
    obtain ⟨M0, hM0⟩ := htest.bdd_dxy hN hP 0 0
    have hφ_bdd : ∀ q, |φ q| ≤ max 0 M0 := fun q => (show |φ q| ≤ M0 by simpa [dxy] using hM0 q).trans (le_max_right _ _)
    have hφ_sq_int : Integrable (fun q => φ q ^ 2)
        ((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E)) :=
      Integrable.of_bound (htest.1.continuous.pow 2).aestronglyMeasurable ((max 0 M0) ^ 2)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd q) 2)
    obtain ⟨hsm_t, hper_t, hzero_t, hL2_t, _, hid_t⟩ :=
      Rescale.test_scale_down hPpos hlam hK hE_meas hg_per' hg_int'
        htest.1 (fun x y => htest.2.1 (x, y)) hL2 hφ_sq_int (fun a b => htest.bdd_dxy hN hP a b)
    let φt : ℝ × ℝ → ℝ := fun q => (√((K : ℝ) / lam))⁻¹ * φ (lam * q.1, q.2)
    have htest_t : IsTest N' P φt := by
      refine ⟨hsm_t, fun q => by rw [hP'_eq]; exact hper_t q.1 q.2, ?_⟩
      obtain ⟨δ, hδ, hz⟩ := htest.2.2
      exact ⟨δ, hδ, fun q hq => hzero_t q (fun x => hz (x, q.2) hq)⟩
    have hL2_t' : ∫ q, φt q ^ 2 ∂(cylMeasure N' P) ≤ 1 := by
      dsimp only [cylMeasure]; rw [hP'_eq]; exact hL2_t
    have hid := hid_t i j
    have hcoeff : (√(K : ℝ))⁻¹ * (√lam / lam ^ i) ≤ r := by
      have hl : √lam / lam ^ i ≤ max (√lam) (√lam / lam ^ m) := by
        rcases le_total 1 lam with h1 | h1
        · have hge : 1 ≤ lam ^ i := one_le_pow₀ h1
          exact (div_le_self (Real.sqrt_nonneg _) hge).trans (le_max_left _ _)
        · have hle : lam ^ m ≤ lam ^ i := pow_le_pow_of_le_one hlam.le h1 hi
          exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos hlam m) hle).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    have hmain : |∫ q, gt (q.1 / lam, q.2) * dxy i j φ q ∂(cylMeasure N P)| ≤
        r * |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)| := by
      change |∫ q, gt (q.1 / lam, q.2) * iteratedFDeriv ℝ (i + j) φ q
          (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
          ∂((volume.restrict (Ioc 0 (2 * π * N))).prod (volume.restrict P.E))| ≤ _
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      have hrew : (∫ q, gt q * iteratedFDeriv ℝ (i + j) φt q (fun l : Fin (i + j) => if (l : ℕ) < i then (1, 0) else (0, 1))
            ∂((volume.restrict (Ioc 0 ((K : ℝ) * (2 * π * N / lam)))).prod (volume.restrict P.E))) =
          ∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P) := by
        dsimp only [cylMeasure, dxy]; rw [hP'_eq]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    calc ENNReal.ofReal |∫ q, gt (q.1 / lam, q.2) * dxy i j φ q ∂(cylMeasure N P)|
        ≤ ENNReal.ofReal (r * |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)|) :=
          ENNReal.ofReal_le_ofReal hmain
      _ = ENNReal.ofReal r * ENNReal.ofReal |∫ q, gt q * dxy i j φt q ∂(cylMeasure N' P)| :=
          ENNReal.ofReal_mul hr_nn
      _ ≤ ENNReal.ofReal r * weakL2 N' P i j gt := by
          gcongr
          exact le_iSup (fun (ψ : {ψ : ℝ × ℝ → ℝ // IsTest N' P ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeasure N' P) ≤ 1}) =>
            ENNReal.ofReal |∫ q, gt q * dxy i j ψ.1 q ∂(cylMeasure N' P)|) ⟨φt, htest_t, hL2_t'⟩
  -- Step 3: Sum squares over `(i, j)`
  have hsum_le : hmSq N P m m (fun q => gt (q.1 / lam, q.2)) ≤
      ENNReal.ofReal (r ^ 2) * hmSq N' P m m gt := by
    unfold hmSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc weakL2 N P i j (fun q => gt (q.1 / lam, q.2)) ^ 2
        ≤ (ENNReal.ofReal r * weakL2 N' P i j gt) ^ 2 := pow_le_pow_left (hw_le i j hi_le) 2
      _ = ENNReal.ofReal r ^ 2 * weakL2 N' P i j gt ^ 2 := mul_pow _ _ 2
      _ = ENNReal.ofReal (r ^ 2) * weakL2 N' P i j gt ^ 2 := by rw [ENNReal.ofReal_pow hr_nn]
  calc hmSq N P m m (fun q => gt (q.1 / lam, q.2))
      ≤ ENNReal.ofReal (r ^ 2) * hmSq N' P m m gt := hsum_le
    _ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (B ^ 2) := by gcongr; exact hg.2
    _ = ENNReal.ofReal ((r * B) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg r), ← mul_pow]

/-- **Remark `r:period`** (lines 1128–1130). For `λ` between a fixed positive constant and
`Q^{3000}` (equivalently, a short period in the variable `X`) the estimates of Lemma `l:kernel`
hold with constants `Q^{C_m}` in a ball of radius `Q^{-C_m}`. We state it for (e:vbound). -/
theorem kernel_large_lambda (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀) :
    ∃ Cm d₀ : ℝ, ∀ (Q N lam : ℝ) (k : Option ℝ), 2 ≤ Q → 1 ≤ N → lam₀ ≤ lam → lam ≤ Q ^ 3000 →
      KindOK (d₀ * Q ^ Cm) k →
      ∀ (Z f : ℝ × ℝ → ℝ) (η : ℝ), PerX N Z → CmLe P (m + 2) Z (Q ^ (-Cm)) →
        0 ≤ η → η ≤ Q ^ (-Cm) → HmGraph N P m f η →
        HmLe2 N P m (fun q => graphVel ϱ k P lam (fun a => Z a + f a) q - graphVel ϱ k P lam Z q)
          (Q ^ Cm * η) := by
  obtain ⟨Cv, εv, dv, hεv, hvbound⟩ := kernel_vbound ϱ P hP m hm 1 zero_lt_one
  let L0 : ℝ := max 1 lam₀⁻¹
  have hL0_ge1 : 1 ≤ L0 := le_max_left _ _
  have hL0_pos : 0 < L0 := lt_of_lt_of_le zero_lt_one hL0_ge1
  let B0 : ℝ := max 1 (max (εv⁻¹ * 2 * L0 ^ (m + 1)) (max 1 |Cv| * L0 ^ (m + 1)))
  obtain ⟨M0, hM0_nat⟩ := exists_nat_gt B0
  have hM0 : B0 < (2 : ℝ) ^ M0 :=
    hM0_nat.trans (by exact_mod_cast Nat.lt_two_pow_self)
  let M : ℕ := 3000 * (m + 3) + M0
  let d₀ : ℝ := max 1 dv
  refine ⟨(M : ℝ), d₀, fun Q N lam k hQ hN hlam_lo hlam_hi hk Z f η hZ_per hZ_Cm hη0 hη hf => ?_⟩
  have hQ_pos : 0 < Q := by linarith
  have hQ_ge1 : 1 ≤ Q := by linarith
  have hN_pos : 0 < N := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam₀ hlam_lo
  have hlam_inv_le : lam⁻¹ ≤ L0 := (inv_anti₀ hlam₀ hlam_lo).trans (le_max_right _ _)
  have hQM_eq : Q ^ (M : ℝ) = Q ^ M := Real.rpow_natCast Q M
  have hQnegM_eq : Q ^ (-(M : ℝ)) = (Q ^ M)⁻¹ := by
    rw [Real.rpow_neg hQ_pos.le, Real.rpow_natCast]
  have h2M0_le : B0 ≤ Q ^ M0 :=
    hM0.le.trans (pow_le_pow_left₀ (by norm_num) hQ M0)
  have hkind : KindOK dv k := by
    cases k with
    | none => trivial
    | some d =>
      dsimp only [KindOK] at hk ⊢
      have hd0_ge1 : 1 ≤ d₀ := le_max_left _ _
      have hQM_ge1 : 1 ≤ Q ^ (M : ℝ) := by rw [hQM_eq]; exact one_le_pow₀ hQ_ge1
      have hd_le : dv ≤ d₀ * Q ^ (M : ℝ) :=
        (le_max_right 1 dv).trans (le_mul_of_one_le_right (by positivity) hQM_ge1)
      exact hd_le.trans hk
  -- Choose `K : ℕ := max 1 ⌈lam / N⌉₊` so `N' := K * (N / lam) ≥ 1` and `K ≤ 2 * Q^3000`
  let K : ℕ := max 1 ⌈lam / N⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : lam / N ≤ (K : ℝ) :=
    (Nat.le_ceil (lam / N)).trans (by exact_mod_cast le_max_right 1 ⌈lam / N⌉₊)
  have hK_le : (K : ℝ) ≤ 2 * Q ^ 3000 := by
    have h1 : (1 : ℝ) ≤ Q ^ 3000 := one_le_pow₀ hQ_ge1
    have hlamN : lam / N ≤ Q ^ 3000 := (div_le_self hlam_pos.le hN).trans hlam_hi
    have hceil : (⌈lam / N⌉₊ : ℝ) ≤ Q ^ 3000 + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ lam / N)).le.trans (by linarith)
    rcases max_choice 1 ⌈lam / N⌉₊ with h | h
    · rw [show K = 1 from h]; norm_num; linarith
    · rw [show K = ⌈lam / N⌉₊ from h]; linarith
  let N' : ℝ := (K : ℝ) * (N / lam)
  have hN'_ge1 : 1 ≤ N' := by
    dsimp only [N']
    calc (1 : ℝ) = (lam / N) * (N / lam) := by field_simp [hN_pos.ne', hlam_pos.ne']
      _ ≤ (K : ℝ) * (N / lam) := mul_le_mul_of_nonneg_right hK_ge (by positivity)
  -- Rescaled inputs `Zt(X, y) = Z(lam * X, y)` and `ft(X, y) = f(lam * X, y)`
  let Zt : ℝ × ℝ → ℝ := fun q => Z (lam * q.1, q.2)
  let ft : ℝ × ℝ → ℝ := fun q => f (lam * q.1, q.2)
  have hZt_per1 : PerX (N / lam) Zt := fun q => by
    dsimp only [Zt]
    have harg : lam * (q.1 + 2 * π * (N / lam)) = lam * q.1 + 2 * π * N := by field_simp [hlam_pos.ne']
    rw [harg]; exact hZ_per (lam * q.1, q.2)
  have hZt_per : PerX N' Zt := fun q => by
    have hrew : q.1 + 2 * π * N' = q.1 + (K : ℝ) * (2 * π * (N / lam)) := by dsimp only [N']; ring
    rw [hrew]
    exact Rescale.periodic_add_nat_mul (f := fun u => Zt (u, q.2)) (fun u => hZt_per1 (u, q.2)) K q.1
  have hft_per1 : PerX (N / lam) ft := fun q => by
    dsimp only [ft]
    have harg : lam * (q.1 + 2 * π * (N / lam)) = lam * q.1 + 2 * π * N := by field_simp [hlam_pos.ne']
    rw [harg]; exact hf.per (lam * q.1, q.2)
  have hft_per : PerX N' ft := fun q => by
    have hrew : q.1 + 2 * π * N' = q.1 + (K : ℝ) * (2 * π * (N / lam)) := by dsimp only [N']; ring
    rw [hrew]
    exact Rescale.periodic_add_nat_mul (f := fun u => ft (u, q.2)) (fun u => hft_per1 (u, q.2)) K q.1
  -- `CmLe P (m + 2) Zt εv`
  have hmax_lam : max 1 lam ≤ Q ^ 3000 := max_le (one_le_pow₀ hQ_ge1) hlam_hi
  have hZt_Cm : CmLe P (m + 2) Zt εv := by
    refine ⟨hZ_Cm.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun a ha => ⟨trivial, ha.2⟩), fun i hi q hq => ?_⟩
    have hsc := Rescale.norm_iteratedFDerivWithin_scaleX_le (c := lam) hP.uniqueDiffOn_E hZ_Cm.1 i hi q hq.2
    rw [abs_of_pos hlam_pos] at hsc
    have hZi := hZ_Cm.2 i hi (lam * q.1, q.2) ⟨trivial, hq.2⟩
    have hpow_i : (max 1 lam) ^ i ≤ (Q ^ 3000) ^ (m + 2) :=
      (pow_le_pow_right₀ (le_max_left 1 lam) hi).trans
        (pow_le_pow_left₀ (by positivity) hmax_lam (m + 2))
    have hQM_split : Q ^ M = Q ^ (3000 * (m + 3)) * Q ^ M0 := by dsimp only [M]; rw [pow_add]
    have hB0_ge : εv⁻¹ ≤ Q ^ M0 := by
      have h1 : εv⁻¹ ≤ εv⁻¹ * 2 * L0 ^ (m + 1) := by
        have h2L : (1 : ℝ) ≤ 2 * L0 ^ (m + 1) := by
          have : 1 ≤ L0 ^ (m + 1) := one_le_pow₀ hL0_ge1
          linarith
        calc εv⁻¹ = εv⁻¹ * 1 := (mul_one _).symm
          _ ≤ εv⁻¹ * (2 * L0 ^ (m + 1)) := mul_le_mul_of_nonneg_left h2L (inv_nonneg.2 hεv.le)
          _ = εv⁻¹ * 2 * L0 ^ (m + 1) := by ring
      exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans h2M0_le))
    have hfin : (Q ^ 3000) ^ (m + 2) * Q ^ (-(M : ℝ)) ≤ εv := by
      rw [hQnegM_eq, ← pow_mul, hQM_split]
      have hpow_le : Q ^ (3000 * (m + 2)) ≤ Q ^ (3000 * (m + 3)) :=
        pow_le_pow_right₀ hQ_ge1 (by omega)
      have hprod : Q ^ (3000 * (m + 2)) * εv⁻¹ ≤ Q ^ (3000 * (m + 3)) * Q ^ M0 :=
        mul_le_mul hpow_le hB0_ge (inv_nonneg.2 hεv.le) (by positivity)
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hprod hεv.le
      have hcancel : εv * (Q ^ (3000 * (m + 2)) * εv⁻¹) = Q ^ (3000 * (m + 2)) := by
        field_simp [hεv.ne']
      linarith
    calc ‖iteratedFDerivWithin ℝ i Zt (univ ×ˢ P.E) q‖
        ≤ (max 1 lam) ^ i * ‖iteratedFDerivWithin ℝ i Z (univ ×ˢ P.E) (lam * q.1, q.2)‖ := hsc
      _ ≤ (Q ^ 3000) ^ (m + 2) * Q ^ (-(M : ℝ)) :=
          mul_le_mul hpow_i hZi (norm_nonneg _) (by positivity)
      _ ≤ εv := hfin
  -- `HmGraph N' P m ft (s * η)` with `s * η ≤ εv`
  let s : ℝ := √(K : ℝ) * max (lam ^ m / √lam) (1 / √lam)
  have hs_pos : 0 < s := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
    have h1 : 0 < 1 / √lam := by positivity
    exact mul_pos (Real.sqrt_pos.2 hKpos) (lt_of_lt_of_le h1 (le_max_right _ _))
  have hs_le : s ≤ 2 * L0 ^ (m + 1) * Q ^ (3000 * (m + 3)) := by
    have hrtK : √(K : ℝ) ≤ 2 * Q ^ 3000 := by
      set A := 2 * Q ^ 3000
      have h1 : (1 : ℝ) ≤ A := by
        have : (1 : ℝ) ≤ Q ^ 3000 := one_le_pow₀ hQ_ge1
        dsimp only [A]; linarith
      have hA_sq : A ≤ A ^ 2 := by
        calc A = 1 * A := (one_mul A).symm
          _ ≤ A * A := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ = A ^ 2 := (sq A).symm
      calc √(K : ℝ) ≤ √A := Real.sqrt_le_sqrt hK_le
        _ ≤ A := Real.sqrt_le_iff.2 ⟨by linarith, hA_sq⟩
    have hrt_inv : 1 / √lam ≤ L0 := by
      have h1 : (1 / √lam) ^ 2 ≤ L0 ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hlam_pos.le, one_div]
        exact hlam_inv_le.trans (le_self_pow₀ hL0_ge1 (by norm_num))
      exact (sq_le_sq₀ (by positivity) hL0_pos.le).1 h1
    have hmax_le : max (lam ^ m / √lam) (1 / √lam) ≤ (Q ^ 3000) ^ m * L0 := by
      refine max_le ?_ ?_
      · rw [div_eq_mul_one_div]
        exact mul_le_mul (pow_le_pow_left₀ hlam_pos.le hlam_hi m) hrt_inv (by positivity) (by positivity)
      · calc 1 / √lam ≤ L0 := hrt_inv
          _ = 1 * L0 := (one_mul _).symm
          _ ≤ (Q ^ 3000) ^ m * L0 := mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_pow₀ hQ_ge1)) hL0_pos.le
    have hL0_pow : L0 ≤ L0 ^ (m + 1) := le_self_pow₀ hL0_ge1 (Nat.succ_ne_zero m)
    have hQ_pow : Q ^ 3000 * (Q ^ 3000) ^ m ≤ Q ^ (3000 * (m + 3)) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ hQ_ge1 (by omega)
    calc s ≤ (2 * Q ^ 3000) * ((Q ^ 3000) ^ m * L0) :=
          mul_le_mul hrtK hmax_le (by positivity) (by positivity)
      _ = 2 * L0 * (Q ^ 3000 * (Q ^ 3000) ^ m) := by ring
      _ ≤ 2 * L0 ^ (m + 1) * Q ^ (3000 * (m + 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL0_pow (by norm_num)) hQ_pow (by positivity) (by positivity)
  have hsη_le : s * η ≤ εv := by
    have h1 : s * η ≤ s * Q ^ (-(M : ℝ)) := mul_le_mul_of_nonneg_left hη hs_pos.le
    refine h1.trans ?_
    rw [hQnegM_eq]
    have hQM_split : Q ^ M = Q ^ (3000 * (m + 3)) * Q ^ M0 := by dsimp only [M]; rw [pow_add]
    have hB0_ge : εv⁻¹ * 2 * L0 ^ (m + 1) ≤ Q ^ M0 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans h2M0_le)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), hQM_split]
    have h2 : 2 * L0 ^ (m + 1) ≤ εv * Q ^ M0 := by
      have := mul_le_mul_of_nonneg_left hB0_ge hεv.le
      have hcancel : εv * (εv⁻¹ * 2 * L0 ^ (m + 1)) = 2 * L0 ^ (m + 1) := by field_simp [hεv.ne']
      linarith
    calc s ≤ 2 * L0 ^ (m + 1) * Q ^ (3000 * (m + 3)) := hs_le
      _ ≤ (εv * Q ^ M0) * Q ^ (3000 * (m + 3)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = εv * (Q ^ (3000 * (m + 3)) * Q ^ M0) := by ring
  have hft_graph : HmGraph N' P m ft (s * η) :=
    ⟨hft_per, hf.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun a ha => ⟨trivial, ha.2⟩),
      HmLe_rescale_up hP hN_pos hlam_pos hK1 hf.per hf.bound⟩
  -- Apply `kernel_vbound` at `λ = 1`, period `2πN'`!
  have hv := (hvbound N' k hN'_ge1 hkind Zt ft (s * η) hZt_per hZt_Cm (mul_nonneg hs_pos.le hη0) hsη_le hft_graph).1
  -- Rescale the output back down from `N'` to `N`!
  let gt : ℝ × ℝ → ℝ × ℝ := fun q => graphVel ϱ k P 1 (fun a => Zt a + ft a) q - graphVel ϱ k P 1 Zt q
  have hgt_per : PerX (N / lam) gt := fun q => by
    dsimp only [gt]
    have h1 := graphVel_perX ϱ k P (N / lam) (Z := fun a => Zt a + ft a)
      (fun a => by dsimp only; rw [hZt_per1 a, hft_per1 a]) q
    have h2 := graphVel_perX ϱ k P (N / lam) hZt_per1 q
    rw [h1, h2]
  have hrew_out : (fun q => graphVel ϱ k P lam (fun a => Z a + f a) q - graphVel ϱ k P lam Z q) =
      fun q => gt (q.1 / lam, q.2) := by
    ext q
    · exact congrArg Prod.fst (by rw [graphVel_scaleX ϱ k P hlam_pos.ne', graphVel_scaleX ϱ k P hlam_pos.ne'])
    · exact congrArg Prod.snd (by rw [graphVel_scaleX ϱ k P hlam_pos.ne', graphVel_scaleX ϱ k P hlam_pos.ne'])
  let r : ℝ := (√(K : ℝ))⁻¹ * max (√lam) (√lam / lam ^ m)
  have hdown1 := HmLe_rescale_down hP hN_pos hlam_pos hK1 (gt := fun q => (gt q).1)
    (fun q => congrArg Prod.fst (hgt_per q)) hv.1
  have hdown2 := HmLe_rescale_down hP hN_pos hlam_pos hK1 (gt := fun q => (gt q).2)
    (fun q => congrArg Prod.snd (hgt_per q)) hv.2
  -- Show `|r * (Cv * s)| ≤ Q ^ M` (notice `√K` cancels identically!)
  have hrs_le : |r * (Cv * s)| ≤ Q ^ (M : ℝ) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
    have hrtK_ne : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hKpos).ne'
    have hrtlam_ne : √lam ≠ 0 := (Real.sqrt_pos.2 hlam_pos).ne'
    have hrs_eq : r * s = max (lam ^ m) 1 * max 1 (lam⁻¹ ^ m) := by
      dsimp only [r, s]
      have h1 : max (√lam) (√lam / lam ^ m) = √lam * max 1 (lam⁻¹ ^ m) := by
        rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_one, div_eq_mul_inv, ← inv_pow]
      have h2 : max (lam ^ m / √lam) (1 / √lam) = (√lam)⁻¹ * max (lam ^ m) 1 := by
        rw [mul_max_of_nonneg _ _ (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_one, div_eq_mul_inv,
          one_div, mul_comm (√lam)⁻¹]
      rw [h1, h2]
      calc (√(K : ℝ))⁻¹ * (√lam * max 1 (lam⁻¹ ^ m)) * (√(K : ℝ) * ((√lam)⁻¹ * max (lam ^ m) 1))
          = ((√(K : ℝ))⁻¹ * √(K : ℝ)) * (√lam * (√lam)⁻¹) * (max (lam ^ m) 1 * max 1 (lam⁻¹ ^ m)) := by ring
        _ = max (lam ^ m) 1 * max 1 (lam⁻¹ ^ m) := by
            rw [inv_mul_cancel₀ hrtK_ne, mul_inv_cancel₀ hrtlam_ne, one_mul, one_mul]
    have h1 : max (lam ^ m) 1 ≤ Q ^ (3000 * m) := by
      rw [pow_mul]
      exact max_le (pow_le_pow_left₀ hlam_pos.le hlam_hi m) (one_le_pow₀ (one_le_pow₀ hQ_ge1))
    have h2 : max 1 (lam⁻¹ ^ m) ≤ L0 ^ (m + 1) := by
      have hL0m : L0 ^ m ≤ L0 ^ (m + 1) := pow_le_pow_right₀ hL0_ge1 (Nat.le_succ m)
      exact max_le (one_le_pow₀ hL0_ge1) ((pow_le_pow_left₀ (inv_nonneg.2 hlam_pos.le) hlam_inv_le m).trans hL0m)
    have hB0_Cv : |Cv| * L0 ^ (m + 1) ≤ Q ^ M0 := by
      have hle : |Cv| * L0 ^ (m + 1) ≤ max 1 |Cv| * L0 ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 |Cv|) (by positivity)
      exact hle.trans ((le_max_right _ _).trans ((le_max_right _ _).trans h2M0_le))
    have hrs_nn : 0 ≤ r * s := by rw [hrs_eq]; positivity
    rw [show r * (Cv * s) = Cv * (r * s) by ring, abs_mul, abs_of_nonneg hrs_nn, hrs_eq, hQM_eq]
    have hQM_split : Q ^ M = Q ^ (3000 * (m + 3)) * Q ^ M0 := by dsimp only [M]; rw [pow_add]
    rw [hQM_split]
    calc |Cv| * (max (lam ^ m) 1 * max 1 (lam⁻¹ ^ m))
        ≤ |Cv| * (Q ^ (3000 * m) * L0 ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) (abs_nonneg _)
      _ = Q ^ (3000 * m) * (|Cv| * L0 ^ (m + 1)) := by ring
      _ ≤ Q ^ (3000 * (m + 3)) * Q ^ M0 :=
          mul_le_mul (pow_le_pow_right₀ hQ_ge1 (by omega)) hB0_Cv (by positivity) (by positivity)
  have hsq_le : (r * (Cv * (s * η))) ^ 2 ≤ (Q ^ (M : ℝ) * η) ^ 2 := by
    have hsq_eq : (r * (Cv * (s * η))) ^ 2 = |r * (Cv * s)| ^ 2 * η ^ 2 := by
      rw [sq_abs]; ring
    rw [hsq_eq, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrs_le 2) (sq_nonneg η)
  rw [hrew_out]
  exact ⟨⟨hdown1.1, hdown1.2.trans (ENNReal.ofReal_le_ofReal hsq_le)⟩,
    ⟨hdown2.1, hdown2.2.trans (ENNReal.ofReal_le_ofReal hsq_le)⟩⟩

/-! ### The quasilinear form of the equation, (e:quasilinear)–(e:quadratic) -/

/-- The transport coefficient `c(u) = λ (A_{Z+u} - A_Z)` of (e:iterate). -/
def transportCoeff (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  lam * (graphAZ ϱ k P lam Bhat Φ (fun a => Z a + u a) q - graphAZ ϱ k P lam Bhat Φ Z q)

/-- The quadratic remainder `𝒬_Z(f)` defined by (e:quasilinear):
`𝓕(Z+f) - 𝓕(Z) = 𝓕'(Z) f - λ (A_{Z+f} - A_Z) f_x + 𝒬_Z(f)`. -/
def quadQ (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  graphF ϱ k P lam Bhat Φ (fun a => Z a + f a) q - graphF ϱ k P lam Bhat Φ Z q -
    linF ϱ k P lam Bhat Φ Z f q +
    transportCoeff ϱ k P lam Bhat Φ Z f q * deriv (fun x => f (x, q.2)) q.1

/-- The standing assumptions of (e:quadratic) on the coefficients and the reference graph:
`λ` in a compact subset of `(0, ∞)`, `|B̂|` and `‖Φ‖_{C^{m+2}}` bounded by `Λ`, and `Z` periodic
and small in `C^{m+2}`. -/
structure RefOK (P : Profile) (m : ℕ) (Λ ε N lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (Z : ℝ × ℝ → ℝ) : Prop where
  lam_lower : Λ⁻¹ ≤ lam
  lam_upper : lam ≤ Λ
  Bhat : |Bhat| ≤ Λ
  field : FieldCmLe (m + 2) Φ Λ
  field_per : PerX N Φ
  per : PerX N Z
  small : CmLe P (m + 2) Z ε

private lemma graphVel'_scaleX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) {lam : ℝ}
    (hlam : lam ≠ 0) (Z f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel' ϱ k P lam Z f q =
      graphVel' ϱ k P 1 (fun a => Z (lam * a.1, a.2)) (fun a => f (lam * a.1, a.2)) (q.1 / lam, q.2) := by
  unfold graphVel'
  exact congrArg (fun g : ℝ → ℝ × ℝ => deriv g 0)
    (funext fun t => graphVel_scaleX ϱ k P hlam (fun a => Z a + t * f a) q)

private lemma graphVel'_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (N : ℝ)
    {Z f : ℝ × ℝ → ℝ} (hZ : PerX N Z) (hf : PerX N f) : PerX N (graphVel' ϱ k P 1 Z f) := by
  intro q
  unfold graphVel'
  exact congrArg (fun g : ℝ → ℝ × ℝ => deriv g 0) (funext fun t =>
    graphVel_perX ϱ k P N (fun a => by
      change Z (a.1 + 2 * π * N, a.2) + t * f (a.1 + 2 * π * N, a.2) = Z a + t * f a
      rw [hZ a, hf a]) q)

private lemma graphVel'_zero (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ)
    (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphVel' ϱ k P lam Z (fun _ => 0) q = 0 := by
  unfold graphVel'
  simp only [mul_zero, add_zero, deriv_const]

private lemma CmLe_derivX {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C > 0, ∀ (N : ℝ) (Z : ℝ × ℝ → ℝ) (ε : ℝ), 0 ≤ ε → PerX N Z → CmLe P (k + 1) Z ε →
      PerX N (fun q => deriv (fun x => Z (x, q.2)) q.1) ∧
      CmLe P k (fun q => deriv (fun x => Z (x, q.2)) q.1) (C * ε) := by
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (k + 1)
  refine ⟨C_ext, hCext_pos, fun N Z ε hε hZ_per hZ_Cm => ?_⟩
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  refine ⟨fun q => ?_, ?_⟩
  · dsimp only
    have h1 : deriv (fun x => Z (x, q.2)) (q.1 + 2 * π * N) =
        deriv (fun x => Z (x + 2 * π * N, q.2)) q.1 := by
      simpa using (deriv_comp_add_const (fun x => Z (x, q.2)) (2 * π * N) q.1).symm
    rw [h1]
    exact congrArg (fun g : ℝ → ℝ => deriv g q.1) (funext fun x => hZ_per (x, q.2))
  · let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k + 1) Z
    have hZe := hExt Z ε hε (by rw [← hE_eq]; exact hZ_Cm.1) (by rw [← hE_eq]; exact hZ_Cm.2)
    have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Z q := fun q hq =>
      StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (k + 1) Z (by rw [← hE_eq]; exact hq.2)
    have hZx := CylAlgebra.fderiv_dir_contDiff_and_bound hZe.1 hZe.2 (1, 0) (by simp [Prod.norm_def])
    refine CmLe_of_contDiff_global_congr hP (fun q hq => ?_) hZx.1 hZx.2.1
    have hfun : (fun x => Z (x, q.2)) = fun x => Ze (x, q.2) :=
      funext fun x => (hZe_eq (x, q.2) ⟨trivial, hq.2⟩).symm
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ => Ze (x, q.2)) (fderiv ℝ Ze q (1, 0)) q.1 := by
      have h1 : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      have hfd := (hZe.1.differentiable (by norm_cast) q).hasFDerivAt
      simpa [Function.comp_def] using hfd.comp_hasDerivAt q.1 h1
    exact hd.deriv

private lemma FieldCmLe_fst {n : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {Λ : ℝ} (hΦ : FieldCmLe n Φ Λ) :
    ContDiff ℝ (n : ℕ) (fun q => (Φ q).1) ∧
    ∀ i ≤ n, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun q => (Φ q).1) q‖ ≤ Λ := by
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  refine ⟨hΦ.1.fst, fun i hi q => ?_⟩
  have hcomp : iteratedFDeriv ℝ i (fun p => (Φ p).1) q =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ i Φ q) :=
    L.iteratedFDeriv_comp_left ((hΦ.1.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl
  rw [hcomp]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ i Φ q)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ i Φ q‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * Λ := mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hΦ.2 i hi q) (norm_nonneg _) zero_le_one
    _ = Λ := one_mul Λ

private lemma FieldCmLe_snd {n : ℕ} {Φ : ℝ × ℝ → ℝ × ℝ} {Λ : ℝ} (hΦ : FieldCmLe n Φ Λ) :
    ContDiff ℝ (n : ℕ) (fun q => (Φ q).2) ∧
    ∀ i ≤ n, ∀ q : ℝ × ℝ, ‖iteratedFDeriv ℝ i (fun q => (Φ q).2) q‖ ≤ Λ := by
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨hΦ.1.snd, fun i hi q => ?_⟩
  have hcomp : iteratedFDeriv ℝ i (fun p => (Φ p).2) q =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ i Φ q) :=
    L.iteratedFDeriv_comp_left ((hΦ.1.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl
  rw [hcomp]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ i Φ q)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ i Φ q‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * Λ := mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (hΦ.2 i hi q) (norm_nonneg _) zero_le_one
    _ = Λ := one_mul Λ

/-- Exact four-term decomposition of `quadQ Z f` (all `f_x` and `Bhat` cancel identically!). -/
private lemma quadQ_eq_four_terms (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip)
    (k : Option ℝ) {d₀ lam Bhat : ℝ} (hd₀ : 0 < d₀) (hk : KindOK d₀ k) (hlam : 0 < lam)
    (Φ : ℝ × ℝ → ℝ × ℝ) (hΦ : ContDiff ℝ (1 : ℕ) Φ)
    (Z f : ℝ × ℝ → ℝ) {C_Z2 C_f2 : ℝ} (hZ2 : CmLe P 2 Z C_Z2) (hf2 : CmLe P 2 f C_f2)
    (hok : GraphOK P Z) (hstrict : ∃ ε > 0, GraphOK P (fun q => (1 + ε) * Z q))
    (a : ℝ × ℝ) (ha : a.2 ∈ P.E)
    (hV_deriv : HasDerivAt (fun ε : ℝ => graphVel ϱ k P lam (fun q => Z q + ε * f q) a)
      (graphVel' ϱ k P lam Z f a) 0) :
    quadQ ϱ k P lam Bhat Φ Z f a =
      ((graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 -
        (graphVel' ϱ k P lam Z f a).2) -
      (lam * deriv (fun x => Z (x, a.2)) a.1) *
        ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
          (graphVel' ϱ k P lam Z f a).1) +
      ((Φ (a.1, a.2 + Z a + f a)).2 - (Φ (a.1, a.2 + Z a)).2 -
        fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * f a) -
      (lam * deriv (fun x => Z (x, a.2)) a.1) *
        ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a)).1 -
          fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * f a) := by
  have hvar : HasDerivAt (fun ε : ℝ => graphF ϱ k P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (linF ϱ k P lam Bhat Φ Z f a) 0 := by
    cases k with
    | some d =>
      exact variation_cut_of_CmLe2 ϱ P hP d lam Bhat (lt_of_lt_of_le hd₀ hk) hlam Φ hΦ Z f hZ2 hok hstrict hf2 a ha
    | none =>
      exact variation_full_of_CmLe2 ϱ P hP lam Bhat hlam Φ hΦ Z f hZ2 hok hstrict hf2 a ha
  let z₀ : ℝ → ℝ := fun x => Z (x, a.2)
  let f₀ : ℝ → ℝ := fun x => f (x, a.2)
  have hz₀_cd : ContDiff ℝ 1 z₀ := contDiffOn_univ.1
    ((hZ2.1.of_le (by norm_cast)).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  have hf₀_cd : ContDiff ℝ 1 f₀ := contDiffOn_univ.1
    ((hf2.1.of_le (by norm_cast)).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨trivial, ha⟩))
  have hz' : DifferentiableAt ℝ z₀ a.1 := hz₀_cd.differentiable (by simp) a.1
  have hf' : DifferentiableAt ℝ f₀ a.1 := hf₀_cd.differentiable (by simp) a.1
  have hdz_eq : ∀ ε : ℝ, deriv (fun x => Z (x, a.2) + ε * f (x, a.2)) a.1 =
      deriv z₀ a.1 + ε * deriv f₀ a.1 := fun ε => by
    have h1 : deriv (fun x => z₀ x + ε * f₀ x) a.1 = deriv z₀ a.1 + deriv (fun x => ε * f₀ x) a.1 :=
      deriv_add hz' (hf'.const_mul ε)
    rw [h1, deriv_const_mul ε hf']
  have hV1 : HasDerivAt (fun ε : ℝ => (graphVel ϱ k P lam (fun q => Z q + ε * f q) a).1)
      (graphVel' ϱ k P lam Z f a).1 0 := by
    simpa [Function.comp_def] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hV_deriv
  have hV2 : HasDerivAt (fun ε : ℝ => (graphVel ϱ k P lam (fun q => Z q + ε * f q) a).2)
      (graphVel' ϱ k P lam Z f a).2 0 := by
    simpa [Function.comp_def] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hV_deriv
  have hy_d : HasDerivAt (fun ε : ℝ => a.2 + (Z a + ε * f a)) (f a) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε * f a) (f a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (f a)
    have h2 := (hasDerivAt_const (0 : ℝ) (Z a)).add h1
    rw [zero_add] at h2
    have h3 := (hasDerivAt_const (0 : ℝ) a.2).add h2
    rwa [zero_add] at h3
  have hpath : HasDerivAt (fun ε : ℝ => (a.1, a.2 + (Z a + ε * f a))) (0, f a) 0 :=
    (hasDerivAt_const (0 : ℝ) a.1).prodMk hy_d
  have hpt : (a.1, a.2 + (Z a + (0 : ℝ) * f a)) = (a.1, a.2 + Z a) := by
    simp only [zero_mul, add_zero]
  have hΦ_fd0 : HasFDerivAt Φ (fderiv ℝ Φ (a.1, a.2 + Z a)) (a.1, a.2 + Z a) :=
    (hΦ.differentiable (by norm_num) (a.1, a.2 + Z a)).hasFDerivAt
  have hΦ_ε : HasDerivAt (fun ε : ℝ => Φ (a.1, a.2 + (Z a + ε * f a)))
      (fderiv ℝ Φ (a.1, a.2 + Z a) (0, f a)) 0 :=
    (by rwa [hpt] : HasFDerivAt Φ (fderiv ℝ Φ (a.1, a.2 + Z a)) (a.1, a.2 + (Z a + 0 * f a))).comp_hasDerivAt 0 hpath
  have hv : ((0 : ℝ), f a) = f a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hΦ1_ε : HasDerivAt (fun ε : ℝ => (Φ (a.1, a.2 + (Z a + ε * f a))).1)
      (fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * f a) 0 := by
    have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ_ε
    have hf1 : fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Φ (a.1, a.2 + Z a)) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (a.1, a.2 + Z a) hΦ_fd0).fderiv
    refine hcomp.congr_deriv ?_
    simp only [hf1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hv, map_smul,
      smul_eq_mul, mul_comm]
  have hΦ2_ε : HasDerivAt (fun ε : ℝ => (Φ (a.1, a.2 + (Z a + ε * f a))).2)
      (fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * f a) 0 := by
    have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hΦ_ε
    have hf2 : fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Φ (a.1, a.2 + Z a)) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (a.1, a.2 + Z a) hΦ_fd0).fderiv
    refine hcomp.congr_deriv ?_
    simp only [hf2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hv, map_smul,
      smul_eq_mul, mul_comm]
  have hdz_ε : HasDerivAt (fun ε : ℝ => deriv z₀ a.1 + ε * deriv f₀ a.1) (deriv f₀ a.1) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε * deriv f₀ a.1) (deriv f₀ a.1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (deriv f₀ a.1)
    have h2 := (hasDerivAt_const (0 : ℝ) (deriv z₀ a.1)).add h1
    rwa [zero_add] at h2
  have hA_ε := (hV1.add (hy_d.const_mul Bhat)).add hΦ1_ε
  have htot := (hV2.add hΦ2_ε).sub ((hA_ε.const_mul lam).mul hdz_ε)
  have htot' : HasDerivAt (fun ε : ℝ => graphF ϱ k P lam Bhat Φ (fun q => Z q + ε * f q) a)
      (((graphVel' ϱ k P lam Z f a).2 + fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * f a) -
        (lam * ((graphVel' ϱ k P lam Z f a).1 + Bhat * f a +
            fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * f a) * deriv z₀ a.1 +
          lam * ((graphVel ϱ k P lam Z a).1 + Bhat * (a.2 + Z a) + (Φ (a.1, a.2 + Z a)).1) *
            deriv f₀ a.1)) 0 := by
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).congr_deriv ?_
    · simp only [graphF, graphRHS, graphC, graphA, graphVel, hdz_eq ε, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    · simp only [Pi.add_apply, zero_mul, add_zero]
  have hlin_eq := hvar.unique htot'
  have harg : a.2 + (Z a + f a) = a.2 + Z a + f a := by ring
  have hdzf : deriv (fun x => Z (x, a.2) + f (x, a.2)) a.1 = deriv z₀ a.1 + deriv f₀ a.1 := by
    simpa [one_mul] using hdz_eq 1
  simp only [quadQ, graphF, graphRHS, graphC, graphA, transportCoeff, graphAZ, hlin_eq, hdzf, harg, graphVel]
  dsimp only [z₀, f₀]
  ring

set_option maxHeartbeats 600000 in
/-- Rescaled velocity difference & quadratic-difference bounds for `lam ∈ [Λ⁻¹, Λ]` and `N ≥ 1`. -/
private lemma graphVel_diff_and_quad_diff_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    (k_ord : ℕ) (hk_ord : 7 ≤ k_ord) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < d₀ ∧
      ∀ (N lam : ℝ) (k : Option ℝ) (Z f g : ℝ × ℝ → ℝ) (η ζ : ℝ),
        1 ≤ N → Λ⁻¹ ≤ lam → lam ≤ Λ → KindOK d₀ k →
        PerX N Z → CmLe P (k_ord + 2) Z ε →
        0 ≤ η → η ≤ ε → 0 ≤ ζ →
        HmGraph N P k_ord f η → HmGraph N P k_ord g η →
        HmLe N P k_ord (fun q => f q - g q) ζ →
        (∀ a : ℝ × ℝ, a.2 ∈ P.E →
          HasDerivAt (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * f q) a)
            (graphVel' ϱ k P lam Z f a) 0 ∧
          HasDerivAt (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * g q) a)
            (graphVel' ϱ k P lam Z g a) 0) ∧
        HmLe N P k_ord (fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).1 -
            (graphVel ϱ k P lam (fun q => Z q + g q) a).1) (C * ζ) ∧
        HmLe N P k_ord (fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).2 -
            (graphVel ϱ k P lam (fun q => Z q + g q) a).2) (C * ζ) ∧
        HmLe N P k_ord (fun a =>
            ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
              (graphVel' ϱ k P lam Z f a).1) -
            ((graphVel ϱ k P lam (fun q => Z q + g q) a).1 - (graphVel ϱ k P lam Z a).1 -
              (graphVel' ϱ k P lam Z g a).1)) (C * η * ζ) ∧
        HmLe N P k_ord (fun a =>
            ((graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 -
              (graphVel' ϱ k P lam Z f a).2) -
            ((graphVel ϱ k P lam (fun q => Z q + g q) a).2 - (graphVel ϱ k P lam Z a).2 -
              (graphVel' ϱ k P lam Z g a).2)) (C * η * ζ) := by
  have hΛ_pos : 0 < Λ := by linarith
  let K : ℕ := max 1 ⌈Λ⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hΛ_le_K : Λ ≤ (K : ℝ) := (Nat.le_ceil Λ).trans (by exact_mod_cast le_max_right 1 ⌈Λ⌉₊)
  let S_up : ℝ := √(K : ℝ) * Λ ^ (k_ord + 1)
  let R_dn : ℝ := Λ ^ (k_ord + 1)
  have hSup_pos : 0 < S_up := by positivity
  have hRdn_pos : 0 < R_dn := by positivity
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := CmLe_two_of_HmGraph hP (by omega : 4 ≤ k_ord) zero_lt_one
  obtain ⟨C_extZ, hCextZ_pos, hExtZ⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (k_ord + 2)
  obtain ⟨C_extf, hCextf_pos, hExtf⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨ε_d, hεd_pos, hεd_le, hHasD⟩ :=
    MultiVel.hasDerivAt_velCut_and_velFull_eps ϱ hP.lo_pos hP.lo_lt_hi hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy)
  obtain ⟨C_cut, ε_cut, hCcut_pos, hεcut_pos, _, hCut⟩ :=
    MultiVel.velCut_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) k_ord hk_ord
  obtain ⟨C_full, ε_full, hCfull_pos, hεfull_pos, _, hFull⟩ :=
    MultiVel.velFull_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi zero_lt_one hP.p_smooth
      (fun y hy => hP.p_eq_zero_of_abs hy) k_ord hk_ord
  let ε_m : ℝ := min (min ε_cut ε_full) (ε_d / 2)
  have hεm_pos : 0 < ε_m := lt_min (lt_min hεcut_pos hεfull_pos) (half_pos hεd_pos)
  let K_tot : ℝ := max 1 (max (C_extZ * Λ ^ (k_ord + 2))
    (max (C_extf * C_sob * S_up) (max S_up (Λ ^ (k_ord + 2) + C_sob * S_up))))
  have hKtot_ge1 : 1 ≤ K_tot := le_max_left _ _
  have hKtot_pos : 0 < K_tot := by linarith
  let ε : ℝ := min (ε_m / K_tot) (min (P.lo / (2 * K_tot)) (1 / (2 * K_tot)))
  have hε_pos : 0 < ε := lt_min (div_pos hεm_pos hKtot_pos)
    (lt_min (div_pos hP.lo_pos (by positivity)) (div_pos zero_lt_one (by positivity)))
  let C_v : ℝ := max C_cut C_full
  have hCv_pos : 0 < C_v := lt_of_lt_of_le hCcut_pos (le_max_left _ _)
  let C : ℝ := max (R_dn * C_v * S_up) (R_dn * C_v * S_up ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let d₀ : ℝ := 4 * (P.hi + 1)
  have hd₀_pos : 0 < d₀ := by linarith [hP.lo_pos, hP.lo_lt_hi]
  refine ⟨C, ε, d₀, hC_pos, hε_pos, hd₀_pos,
    fun N lam k Z f g η ζ hN hlam_lo hlam_hi hk hZ_per hZ_Cm hη0 hη_le hζ0 hf hg hfg => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam_lo
  have hlam_inv_le : lam⁻¹ ≤ Λ := by
    rw [inv_le_comm₀ hlam_pos hΛ_pos]; exact hlam_lo
  let N' : ℝ := (K : ℝ) * (N / lam)
  have hN'_ge1 : 1 ≤ N' := by
    dsimp only [N']
    have h1 : lam ≤ (K : ℝ) * N := by
      calc lam ≤ Λ := hlam_hi
        _ ≤ (K : ℝ) := hΛ_le_K
        _ = (K : ℝ) * 1 := (mul_one _).symm
        _ ≤ (K : ℝ) * N := mul_le_mul_of_nonneg_left hN hK_pos.le
    rw [mul_div_assoc', one_le_div hlam_pos]; exact h1
  have hN'_pos : 0 < N' := by linarith
  -- Bound rescaling factors `s ≤ S_up` and `r ≤ R_dn`:
  let s : ℝ := √(K : ℝ) * max (lam ^ k_ord / √lam) (1 / √lam)
  let r : ℝ := (√(K : ℝ))⁻¹ * max (√lam) (√lam / lam ^ k_ord)
  have hrt_inv : 1 / √lam ≤ Λ := by
    have hsq : (1 / √lam) ^ 2 ≤ Λ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hlam_pos.le, one_div]
      exact hlam_inv_le.trans (le_self_pow₀ hΛ (by norm_num))
    exact (sq_le_sq₀ (by positivity) hΛ_pos.le).1 hsq
  have hrt_lam : √lam ≤ Λ := by
    have hsq : (√lam) ^ 2 ≤ Λ ^ 2 := by
      rw [Real.sq_sqrt hlam_pos.le]
      exact hlam_hi.trans (le_self_pow₀ hΛ (by norm_num))
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hΛ_pos.le).1 hsq
  have hs_le : s ≤ S_up := by
    dsimp only [s, S_up]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.sqrt_nonneg _)
    · rw [div_eq_mul_one_div, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hlam_pos.le hlam_hi k_ord) hrt_inv (by positivity) (by positivity)
    · exact hrt_inv.trans (le_self_pow₀ hΛ (Nat.succ_ne_zero k_ord))
  have hr_le : r ≤ R_dn := by
    dsimp only [r, R_dn]
    have hKinv : (√(K : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hK1))
    calc (√(K : ℝ))⁻¹ * max (√lam) (√lam / lam ^ k_ord)
        ≤ 1 * Λ ^ (k_ord + 1) := by
          refine mul_le_mul hKinv (max_le ?_ ?_) (by positivity) zero_le_one
          · exact hrt_lam.trans (le_self_pow₀ hΛ (Nat.succ_ne_zero k_ord))
          · rw [div_eq_mul_inv, ← inv_pow, pow_succ']
            exact mul_le_mul hrt_lam (pow_le_pow_left₀ (inv_nonneg.2 hlam_pos.le) hlam_inv_le k_ord)
              (by positivity) hΛ_pos.le
      _ = Λ ^ (k_ord + 1) := one_mul _
  -- Rescaled functions `Zt, ft, gt` of period `N / lam` (hence also `N'`):
  let Zt : ℝ × ℝ → ℝ := fun q => Z (lam * q.1, q.2)
  let ft : ℝ × ℝ → ℝ := fun q => f (lam * q.1, q.2)
  let gt : ℝ × ℝ → ℝ := fun q => g (lam * q.1, q.2)
  have hZt_per1 : PerX (N / lam) Zt := fun q => by
    dsimp only [Zt]; rw [show lam * (q.1 + 2 * π * (N / lam)) = lam * q.1 + 2 * π * N by field_simp [hlam_pos.ne']]
    exact hZ_per (lam * q.1, q.2)
  have hft_per1 : PerX (N / lam) ft := fun q => by
    dsimp only [ft]; rw [show lam * (q.1 + 2 * π * (N / lam)) = lam * q.1 + 2 * π * N by field_simp [hlam_pos.ne']]
    exact hf.per (lam * q.1, q.2)
  have hgt_per1 : PerX (N / lam) gt := fun q => by
    dsimp only [gt]; rw [show lam * (q.1 + 2 * π * (N / lam)) = lam * q.1 + 2 * π * N by field_simp [hlam_pos.ne']]
    exact hg.per (lam * q.1, q.2)
  have hZt_per : PerX N' Zt := fun q => by
    rw [show q.1 + 2 * π * N' = q.1 + (K : ℝ) * (2 * π * (N / lam)) by dsimp only [N']; ring]
    exact Rescale.periodic_add_nat_mul (f := fun u => Zt (u, q.2)) (fun u => hZt_per1 (u, q.2)) K q.1
  have hft_per : PerX N' ft := fun q => by
    rw [show q.1 + 2 * π * N' = q.1 + (K : ℝ) * (2 * π * (N / lam)) by dsimp only [N']; ring]
    exact Rescale.periodic_add_nat_mul (f := fun u => ft (u, q.2)) (fun u => hft_per1 (u, q.2)) K q.1
  have hgt_per : PerX N' gt := fun q => by
    rw [show q.1 + 2 * π * N' = q.1 + (K : ℝ) * (2 * π * (N / lam)) by dsimp only [N']; ring]
    exact Rescale.periodic_add_nat_mul (f := fun u => gt (u, q.2)) (fun u => hgt_per1 (u, q.2)) K q.1
  -- `CmLe` for `Zt` and `HmGraph` for `ft, gt`, `HmLe` for `ft - gt`:
  have hZt_Cm : CmLe P (k_ord + 2) Zt (Λ ^ (k_ord + 2) * ε) := by
    refine ⟨hZ_Cm.1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun a ha => ⟨trivial, ha.2⟩), fun i hi q hq => ?_⟩
    have hsc := Rescale.norm_iteratedFDerivWithin_scaleX_le (c := lam) hP.uniqueDiffOn_E hZ_Cm.1 i hi q hq.2
    rw [abs_of_pos hlam_pos] at hsc
    have hmax : max 1 lam ≤ Λ := max_le hΛ hlam_hi
    have hpow : (max 1 lam) ^ i ≤ Λ ^ (k_ord + 2) :=
      (pow_le_pow_right₀ (le_max_left 1 lam) hi).trans (pow_le_pow_left₀ (by positivity) hmax (k_ord + 2))
    exact hsc.trans (mul_le_mul hpow (hZ_Cm.2 i hi (lam * q.1, q.2) ⟨trivial, hq.2⟩) (norm_nonneg _) (by positivity))
  have hft_Hm : HmLe N' P k_ord ft (S_up * η) := by
    have h1 := HmLe_rescale_up hP hN_pos hlam_pos hK1 hf.per hf.bound
    rw [HmLe, HmLeJ_iff_HmCylJ hP] at h1 ⊢
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hs_le hη0) h1
  have hgt_Hm : HmLe N' P k_ord gt (S_up * η) := by
    have h1 := HmLe_rescale_up hP hN_pos hlam_pos hK1 hg.per hg.bound
    rw [HmLe, HmLeJ_iff_HmCylJ hP] at h1 ⊢
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hs_le hη0) h1
  have hfgt_Hm : HmLe N' P k_ord (fun q => ft q - gt q) (S_up * ζ) := by
    have hfg_per : PerX N (fun q => f q - g q) := fun q => by dsimp only; rw [hf.per q, hg.per q]
    have h1 := HmLe_rescale_up hP hN_pos hlam_pos hK1 hfg_per hfg
    rw [HmLe, HmLeJ_iff_HmCylJ hP] at h1 ⊢
    exact CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hs_le hζ0) h1
  have hft_graph : HmGraph N' P k_ord ft (S_up * η) :=
    { per := hft_per
      c1 := hf.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ ha => ⟨trivial, ha.2⟩)
      bound := hft_Hm }
  have hgt_graph : HmGraph N' P k_ord gt (S_up * η) :=
    { per := hgt_per
      c1 := hg.c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ ha => ⟨trivial, ha.2⟩)
      bound := hgt_Hm }
  have hft_Cm2 : CmLe P 2 ft (C_sob * (S_up * η)) := hSob hN'_ge1 (by positivity) hft_graph
  have hgt_Cm2 : CmLe P 2 gt (C_sob * (S_up * η)) := hSob hN'_ge1 (by positivity) hgt_graph
  have hZt_Cm2 : CmLe P 2 Zt (Λ ^ (k_ord + 2) * ε) :=
    ⟨hZt_Cm.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => hZt_Cm.2 i (by omega) q hq⟩
  -- Extensions `Ze, fe, ge`:
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (k_ord + 2) Zt
  let fe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 ft
  let ge : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 gt
  have hZe_res := hExtZ Zt (Λ ^ (k_ord + 2) * ε) (by positivity)
    (by rw [← hE_eq]; exact hZt_Cm.1) (by rw [← hE_eq]; exact hZt_Cm.2)
  have hfe_res := hExtf ft (C_sob * (S_up * η)) (by positivity)
    (by rw [← hE_eq]; exact hft_Cm2.1) (by rw [← hE_eq]; exact hft_Cm2.2)
  have hge_res := hExtf gt (C_sob * (S_up * η)) (by positivity)
    (by rw [← hE_eq]; exact hgt_Cm2.1) (by rw [← hE_eq]; exact hgt_Cm2.2)
  have hZe_per : ∀ x y : ℝ, Ze (x + 2 * π * N', y) = Ze (x, y) := fun x y =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi (k_ord + 2) (2 * π * N') (fun q => hZt_per q) (x, y)
  have hfe_per : ∀ x y : ℝ, fe (x + 2 * π * N', y) = fe (x, y) := fun x y =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * N') (fun q => hft_per q) (x, y)
  have hge_per : ∀ x y : ℝ, ge (x + 2 * π * N', y) = ge (x, y) := fun x y =>
    StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * N') (fun q => hgt_per q) (x, y)
  have hZe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Ze q = Zt q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (k_ord + 2) Zt (by rw [← hE_eq]; exact hq.2)
  have hfe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, fe q = ft q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 ft (by rw [← hE_eq]; exact hq.2)
  have hge_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ge q = gt q := fun q hq =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 gt (by rw [← hE_eq]; exact hq.2)
  -- Smallness bounds:
  have hε_K_em : K_tot * ε ≤ ε_m := by
    have h1 := min_le_left (ε_m / K_tot) (min (P.lo / (2 * K_tot)) (1 / (2 * K_tot)))
    linarith [(le_div_iff₀ hKtot_pos).1 h1]
  have hε_K_lo : K_tot * ε ≤ P.lo / 2 := by
    have h1 : ε ≤ P.lo / (2 * K_tot) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (show 0 < 2 * K_tot by positivity)).1 h1]
  have hε_K_half : K_tot * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * K_tot) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (show 0 < 2 * K_tot by positivity)).1 h1]
  have hK1_le : C_extZ * Λ ^ (k_ord + 2) ≤ K_tot := (le_max_left _ _).trans (le_max_right _ _)
  have hK2_le : C_extf * C_sob * S_up ≤ K_tot :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK3_le : S_up ≤ K_tot :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK4_le : Λ ^ (k_ord + 2) + C_sob * S_up ≤ K_tot :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hδe_le : C_extZ * (Λ ^ (k_ord + 2) * ε) ≤ ε_m := by
    calc C_extZ * (Λ ^ (k_ord + 2) * ε) = (C_extZ * Λ ^ (k_ord + 2)) * ε := by ring
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right hK1_le hε_pos.le
      _ ≤ ε_m := hε_K_em
  have hδfe_le : C_extf * (C_sob * (S_up * η)) ≤ ε_m := by
    calc C_extf * (C_sob * (S_up * η)) = (C_extf * C_sob * S_up) * η := by ring
      _ ≤ K_tot * ε := mul_le_mul hK2_le hη_le hη0 hKtot_pos.le
      _ ≤ ε_m := hε_K_em
  have hηt_em : S_up * η ≤ ε_m := (mul_le_mul hK3_le hη_le hη0 hKtot_pos.le).trans hε_K_em
  have hδ_sum_lo : Λ ^ (k_ord + 2) * ε + C_sob * (S_up * η) ≤ P.lo / 2 := by
    calc Λ ^ (k_ord + 2) * ε + C_sob * (S_up * η)
        ≤ (Λ ^ (k_ord + 2) + C_sob * S_up) * ε := by nlinarith [mul_nonneg hCsob_pos.le hSup_pos.le]
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right hK4_le hε_pos.le
      _ ≤ P.lo / 2 := hε_K_lo
  have hδ_sum_half : Λ ^ (k_ord + 2) * ε + C_sob * (S_up * η) ≤ 1 / 2 := by
    calc Λ ^ (k_ord + 2) * ε + C_sob * (S_up * η)
        ≤ (Λ ^ (k_ord + 2) + C_sob * S_up) * ε := by nlinarith [mul_nonneg hCsob_pos.le hSup_pos.le]
      _ ≤ K_tot * ε := mul_le_mul_of_nonneg_right hK4_le hε_pos.le
      _ ≤ 1 / 2 := hε_K_half
  have hsum_e : C_extZ * (Λ ^ (k_ord + 2) * ε) + C_extf * (C_sob * (S_up * η)) ≤ ε_d := by
    have h1 : ε_m ≤ ε_d / 2 := min_le_right _ _
    linarith
  have hZe_cd2 : ContDiff ℝ (2 : ℕ) Ze := hZe_res.1.of_le (Nat.cast_le.2 (by omega))
  have hZe_bd2 : ∀ i ≤ 2, ∀ q, ‖iteratedFDeriv ℝ i Ze q‖ ≤ C_extZ * (Λ ^ (k_ord + 2) * ε) :=
    fun i hi q => hZe_res.2 i (by omega) q
  have hEq_f : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      (∀ d ≥ 4 * (P.hi + 1),
        graphVel ϱ (some d) P 1 (fun q => Zt q + ft q) a - graphVel ϱ (some d) P 1 Zt a =
          (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel1Cut ϱ d P.hi P.p Ze a,
           MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a - MultiVel.vel2Cut ϱ d P.hi P.p Ze a) ∧
        graphVel' ϱ (some d) P 1 Zt ft a =
          (MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a, MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a) ∧
        HasDerivAt (fun t : ℝ => graphVel ϱ (some d) P 1 (fun q => Zt q + t * ft q) a)
          (graphVel' ϱ (some d) P 1 Zt ft a) 0) ∧
      (graphVel ϱ none P 1 (fun q => Zt q + ft q) a - graphVel ϱ none P 1 Zt a =
        (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
           limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p Ze a),
         limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + fe q) a) -
           limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p Ze a)) ∧
       graphVel' ϱ none P 1 Zt ft a =
        (limUnder atTop (fun d => MultiVel.vel1LinCut ϱ d P.hi P.p Ze fe a),
         limUnder atTop (fun d => MultiVel.vel2LinCut ϱ d P.hi P.p Ze fe a)) ∧
       HasDerivAt (fun t : ℝ => graphVel ϱ none P 1 (fun q => Zt q + t * ft q) a)
         (graphVel' ϱ none P 1 Zt ft a) 0) := fun a ha =>
    graphVel_sub_zero_and_deriv_eq_multiVel ϱ hP hZt_Cm2 hft_Cm2 (by positivity) (by positivity)
      hδ_sum_lo hδ_sum_half (by positivity) (by positivity)
      hZe_cd2 hZe_bd2 hZe_eq hfe_res.1 hfe_res.2 hfe_eq hεd_le hsum_e
      (hHasD Ze fe (C_extZ * (Λ ^ (k_ord + 2) * ε)) (C_extf * (C_sob * (S_up * η)))
        (by positivity) (by positivity) hsum_e hZe_cd2 hZe_bd2 hfe_res.1 hfe_res.2) ha
  have hEq_g : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      (∀ d ≥ 4 * (P.hi + 1),
        graphVel ϱ (some d) P 1 (fun q => Zt q + gt q) a - graphVel ϱ (some d) P 1 Zt a =
          (MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ge q) a - MultiVel.vel1Cut ϱ d P.hi P.p Ze a,
           MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ge q) a - MultiVel.vel2Cut ϱ d P.hi P.p Ze a) ∧
        graphVel' ϱ (some d) P 1 Zt gt a =
          (MultiVel.vel1LinCut ϱ d P.hi P.p Ze ge a, MultiVel.vel2LinCut ϱ d P.hi P.p Ze ge a) ∧
        HasDerivAt (fun t : ℝ => graphVel ϱ (some d) P 1 (fun q => Zt q + t * gt q) a)
          (graphVel' ϱ (some d) P 1 Zt gt a) 0) ∧
      (graphVel ϱ none P 1 (fun q => Zt q + gt q) a - graphVel ϱ none P 1 Zt a =
        (limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p (fun q => Ze q + ge q) a) -
           limUnder atTop (fun d => MultiVel.vel1Cut ϱ d P.hi P.p Ze a),
         limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p (fun q => Ze q + ge q) a) -
           limUnder atTop (fun d => MultiVel.vel2Cut ϱ d P.hi P.p Ze a)) ∧
       graphVel' ϱ none P 1 Zt gt a =
        (limUnder atTop (fun d => MultiVel.vel1LinCut ϱ d P.hi P.p Ze ge a),
         limUnder atTop (fun d => MultiVel.vel2LinCut ϱ d P.hi P.p Ze ge a)) ∧
       HasDerivAt (fun t : ℝ => graphVel ϱ none P 1 (fun q => Zt q + t * gt q) a)
         (graphVel' ϱ none P 1 Zt gt a) 0) := fun a ha =>
    graphVel_sub_zero_and_deriv_eq_multiVel ϱ hP hZt_Cm2 hgt_Cm2 (by positivity) (by positivity)
      hδ_sum_lo hδ_sum_half (by positivity) (by positivity)
      hZe_cd2 hZe_bd2 hZe_eq hge_res.1 hge_res.2 hge_eq hεd_le hsum_e
      (hHasD Ze ge (C_extZ * (Λ ^ (k_ord + 2) * ε)) (C_extf * (C_sob * (S_up * η)))
        (by positivity) (by positivity) hsum_e hZe_cd2 hZe_bd2 hge_res.1 hge_res.2) ha
  have hae_E : ∀ᵐ q ∂(CylWeak.cylμ (2 * π * N') P.lo P.hi), q.2 ∈ P.E := by
    rw [CylWeak.cylμ_eq_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with q hq
    rw [hE_eq]; exact hq.2
  have hfe_hm : CylAlgebra.HmCylJ (2 * π * N') P.lo P.hi k_ord k_ord fe (S_up * η) :=
    CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (hfe_eq q ⟨trivial, hq⟩).symm)
      ((HmLeJ_iff_HmCylJ hP k_ord k_ord).1 hft_Hm)
  have hge_hm : CylAlgebra.HmCylJ (2 * π * N') P.lo P.hi k_ord k_ord ge (S_up * η) :=
    CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => (hge_eq q ⟨trivial, hq⟩).symm)
      ((HmLeJ_iff_HmCylJ hP k_ord k_ord).1 hgt_Hm)
  have hfge_hm : CylAlgebra.HmCylJ (2 * π * N') P.lo P.hi k_ord k_ord (fun q => fe q - ge q) (S_up * ζ) :=
    CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => by
      dsimp only; rw [hfe_eq q ⟨trivial, hq⟩, hge_eq q ⟨trivial, hq⟩])
      ((HmLeJ_iff_HmCylJ hP k_ord k_ord).1 hfgt_Hm)
  -- `HasDerivAt` at `lam` via `graphVel_scaleX` & `graphVel'_scaleX`:
  have hDeriv_lam : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      HasDerivAt (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * f q) a) (graphVel' ϱ k P lam Z f a) 0 ∧
      HasDerivAt (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * g q) a) (graphVel' ϱ k P lam Z g a) 0 := by
    intro a ha
    have hfun_f : (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * f q) a) =
        fun t => graphVel ϱ k P 1 (fun q => Zt q + t * ft q) (a.1 / lam, a.2) :=
      funext fun t => graphVel_scaleX ϱ k P hlam_pos.ne' (fun q => Z q + t * f q) a
    have hfun_g : (fun t : ℝ => graphVel ϱ k P lam (fun q => Z q + t * g q) a) =
        fun t => graphVel ϱ k P 1 (fun q => Zt q + t * gt q) (a.1 / lam, a.2) :=
      funext fun t => graphVel_scaleX ϱ k P hlam_pos.ne' (fun q => Z q + t * g q) a
    rw [hfun_f, hfun_g, graphVel'_scaleX ϱ k P hlam_pos.ne' Z f a, graphVel'_scaleX ϱ k P hlam_pos.ne' Z g a]
    cases k with
    | some d => exact ⟨((hEq_f (a.1 / lam, a.2) ha).1 d hk).2.2, ((hEq_g (a.1 / lam, a.2) ha).1 d hk).2.2⟩
    | none => exact ⟨(hEq_f (a.1 / lam, a.2) ha).2.2.2, (hEq_g (a.1 / lam, a.2) ha).2.2.2⟩
  -- `HmLe N' P k_ord` bounds at `lam = 1` for both `k = some d` and `k = none`:
  have hN'_bounds :
      HmLe N' P k_ord (fun a => (graphVel ϱ k P 1 (fun q => Zt q + ft q) a).1 -
          (graphVel ϱ k P 1 (fun q => Zt q + gt q) a).1) (C_v * (S_up * ζ)) ∧
      HmLe N' P k_ord (fun a => (graphVel ϱ k P 1 (fun q => Zt q + ft q) a).2 -
          (graphVel ϱ k P 1 (fun q => Zt q + gt q) a).2) (C_v * (S_up * ζ)) ∧
      HmLe N' P k_ord (fun a =>
          ((graphVel ϱ k P 1 (fun q => Zt q + ft q) a).1 - (graphVel ϱ k P 1 Zt a).1 -
            (graphVel' ϱ k P 1 Zt ft a).1) -
          ((graphVel ϱ k P 1 (fun q => Zt q + gt q) a).1 - (graphVel ϱ k P 1 Zt a).1 -
            (graphVel' ϱ k P 1 Zt gt a).1)) (C_v * (S_up * η) * (S_up * ζ)) ∧
      HmLe N' P k_ord (fun a =>
          ((graphVel ϱ k P 1 (fun q => Zt q + ft q) a).2 - (graphVel ϱ k P 1 Zt a).2 -
            (graphVel' ϱ k P 1 Zt ft a).2) -
          ((graphVel ϱ k P 1 (fun q => Zt q + gt q) a).2 - (graphVel ϱ k P 1 Zt a).2 -
            (graphVel' ϱ k P 1 Zt gt a).2)) (C_v * (S_up * η) * (S_up * ζ)) := by
    cases k with
    | some d =>
      have hd : 4 * (P.hi + 1) ≤ d := hk
      have hres := hCut N' d hN'_ge1 hd Ze fe ge
        (C_extZ * (Λ ^ (k_ord + 2) * ε)) (C_extf * (C_sob * (S_up * η))) (S_up * η) (S_up * ζ)
        (by positivity) (hδe_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by positivity) (hδfe_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (by positivity) (hηt_em.trans ((min_le_left _ _).trans (min_le_left _ _))) (by positivity)
        hZe_res.1 hZe_per hZe_res.2 hfe_res.1 hfe_per hfe_res.2 hfe_hm hge_res.1 hge_per hge_res.2 hge_hm hfge_hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.1
        have hf1 := congrArg Prod.fst ((hEq_f q hq).1 d hd).1
        have hg1 := congrArg Prod.fst ((hEq_g q hq).1 d hd).1
        simp only [Prod.fst_sub] at hf1 hg1; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.1
        have hf2 := congrArg Prod.snd ((hEq_f q hq).1 d hd).1
        have hg2 := congrArg Prod.snd ((hEq_g q hq).1 d hd).1
        simp only [Prod.snd_sub] at hf2 hg2; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.1
        have hf1 := congrArg Prod.fst ((hEq_f q hq).1 d hd).1
        have hfl1 := congrArg Prod.fst ((hEq_f q hq).1 d hd).2.1
        have hg1 := congrArg Prod.fst ((hEq_g q hq).1 d hd).1
        have hgl1 := congrArg Prod.fst ((hEq_g q hq).1 d hd).2.1
        simp only [Prod.fst_sub] at hf1 hg1; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.2
        have hf2 := congrArg Prod.snd ((hEq_f q hq).1 d hd).1
        have hfl2 := congrArg Prod.snd ((hEq_f q hq).1 d hd).2.1
        have hg2 := congrArg Prod.snd ((hEq_g q hq).1 d hd).1
        have hgl2 := congrArg Prod.snd ((hEq_g q hq).1 d hd).2.1
        simp only [Prod.snd_sub] at hf2 hg2; linarith
    | none =>
      have hres := hFull N' hN'_ge1 Ze fe ge
        (C_extZ * (Λ ^ (k_ord + 2) * ε)) (C_extf * (C_sob * (S_up * η))) (S_up * η) (S_up * ζ)
        (by positivity) (hδe_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by positivity) (hδfe_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by positivity) (hηt_em.trans ((min_le_left _ _).trans (min_le_right _ _))) (by positivity)
        hZe_res.1 hZe_per hZe_res.2 hfe_res.1 hfe_per hfe_res.2 hfe_hm hge_res.1 hge_per hge_res.2 hge_hm hfge_hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.1
        have hf1 := congrArg Prod.fst (hEq_f q hq).2.1
        have hg1 := congrArg Prod.fst (hEq_g q hq).2.1
        simp only [Prod.fst_sub] at hf1 hg1; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.1
        have hf2 := congrArg Prod.snd (hEq_f q hq).2.1
        have hg2 := congrArg Prod.snd (hEq_g q hq).2.1
        simp only [Prod.snd_sub] at hf2 hg2; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.1
        have hf1 := congrArg Prod.fst (hEq_f q hq).2.1
        have hfl1 := congrArg Prod.fst (hEq_f q hq).2.2.1
        have hg1 := congrArg Prod.fst (hEq_g q hq).2.1
        have hgl1 := congrArg Prod.fst (hEq_g q hq).2.2.1
        simp only [Prod.fst_sub] at hf1 hg1; linarith
      · rw [HmLe, HmLeJ_iff_HmCylJ hP]
        refine CylAlgebra.HmCylJ_mono_A (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)) ?_
        refine CylAlgebra.HmCylJ_congr_ae (hae_E.mono fun q hq => ?_) hres.2.2.2
        have hf2 := congrArg Prod.snd (hEq_f q hq).2.1
        have hfl2 := congrArg Prod.snd (hEq_f q hq).2.2.1
        have hg2 := congrArg Prod.snd (hEq_g q hq).2.1
        have hgl2 := congrArg Prod.snd (hEq_g q hq).2.2.1
        simp only [Prod.snd_sub] at hf2 hg2; linarith
  -- Periodicity `PerX (N / lam)` of the rescaled outputs, then rescale down to `N`:
  have hp_Zf : PerX (N / lam) (graphVel ϱ k P 1 (fun q => Zt q + ft q)) :=
    graphVel_perX ϱ k P (N / lam) (fun q => by
      change Zt (q.1 + 2 * π * (N / lam), q.2) + ft (q.1 + 2 * π * (N / lam), q.2) = Zt q + ft q
      rw [hZt_per1 q, hft_per1 q])
  have hp_Zg : PerX (N / lam) (graphVel ϱ k P 1 (fun q => Zt q + gt q)) :=
    graphVel_perX ϱ k P (N / lam) (fun q => by
      change Zt (q.1 + 2 * π * (N / lam), q.2) + gt (q.1 + 2 * π * (N / lam), q.2) = Zt q + gt q
      rw [hZt_per1 q, hgt_per1 q])
  have hp_Z : PerX (N / lam) (graphVel ϱ k P 1 Zt) := graphVel_perX ϱ k P (N / lam) hZt_per1
  have hp_Lf : PerX (N / lam) (graphVel' ϱ k P 1 Zt ft) := graphVel'_perX ϱ k P (N / lam) hZt_per1 hft_per1
  have hp_Lg : PerX (N / lam) (graphVel' ϱ k P 1 Zt gt) := graphVel'_perX ϱ k P (N / lam) hZt_per1 hgt_per1
  have h1_down := HmLe_rescale_down hP hN_pos hlam_pos hK1
    (fun q => by
      change (graphVel ϱ k P 1 (fun q => Zt q + ft q) (q.1 + 2 * π * (N / lam), q.2)).1 -
          (graphVel ϱ k P 1 (fun q => Zt q + gt q) (q.1 + 2 * π * (N / lam), q.2)).1 = _
      rw [hp_Zf q, hp_Zg q]) hN'_bounds.1
  have h2_down := HmLe_rescale_down hP hN_pos hlam_pos hK1
    (fun q => by
      change (graphVel ϱ k P 1 (fun q => Zt q + ft q) (q.1 + 2 * π * (N / lam), q.2)).2 -
          (graphVel ϱ k P 1 (fun q => Zt q + gt q) (q.1 + 2 * π * (N / lam), q.2)).2 = _
      rw [hp_Zf q, hp_Zg q]) hN'_bounds.2.1
  have h3_down := HmLe_rescale_down hP hN_pos hlam_pos hK1
    (fun q => by
      change ((graphVel ϱ k P 1 (fun q => Zt q + ft q) (q.1 + 2 * π * (N / lam), q.2)).1 -
            (graphVel ϱ k P 1 Zt (q.1 + 2 * π * (N / lam), q.2)).1 -
            (graphVel' ϱ k P 1 Zt ft (q.1 + 2 * π * (N / lam), q.2)).1) -
          ((graphVel ϱ k P 1 (fun q => Zt q + gt q) (q.1 + 2 * π * (N / lam), q.2)).1 -
            (graphVel ϱ k P 1 Zt (q.1 + 2 * π * (N / lam), q.2)).1 -
            (graphVel' ϱ k P 1 Zt gt (q.1 + 2 * π * (N / lam), q.2)).1) = _
      rw [hp_Zf q, hp_Z q, hp_Lf q, hp_Zg q, hp_Lg q]) hN'_bounds.2.2.1
  have h4_down := HmLe_rescale_down hP hN_pos hlam_pos hK1
    (fun q => by
      change ((graphVel ϱ k P 1 (fun q => Zt q + ft q) (q.1 + 2 * π * (N / lam), q.2)).2 -
            (graphVel ϱ k P 1 Zt (q.1 + 2 * π * (N / lam), q.2)).2 -
            (graphVel' ϱ k P 1 Zt ft (q.1 + 2 * π * (N / lam), q.2)).2) -
          ((graphVel ϱ k P 1 (fun q => Zt q + gt q) (q.1 + 2 * π * (N / lam), q.2)).2 -
            (graphVel ϱ k P 1 Zt (q.1 + 2 * π * (N / lam), q.2)).2 -
            (graphVel' ϱ k P 1 Zt gt (q.1 + 2 * π * (N / lam), q.2)).2) = _
      rw [hp_Zf q, hp_Z q, hp_Lf q, hp_Zg q, hp_Lg q]) hN'_bounds.2.2.2
  have hlin_bd : r * (C_v * (S_up * ζ)) ≤ C * ζ := by
    calc r * (C_v * (S_up * ζ)) = r * C_v * S_up * ζ := by ring
      _ ≤ (R_dn * C_v * S_up) * ζ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hCv_pos.le) hSup_pos.le) hζ0
      _ ≤ C * ζ := mul_le_mul_of_nonneg_right (le_max_left _ _) hζ0
  have hquad_bd : r * (C_v * (S_up * η) * (S_up * ζ)) ≤ C * η * ζ := by
    calc r * (C_v * (S_up * η) * (S_up * ζ)) = (r * C_v * S_up ^ 2) * (η * ζ) := by ring
      _ ≤ (R_dn * C_v * S_up ^ 2) * (η * ζ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hCv_pos.le) (sq_nonneg _)) (mul_nonneg hη0 hζ0)
      _ ≤ C * (η * ζ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hη0 hζ0)
      _ = C * η * ζ := by ring
  have hsc_Zf : ∀ a, graphVel ϱ k P 1 (fun q => Zt q + ft q) (a.1 / lam, a.2) =
      graphVel ϱ k P lam (fun q => Z q + f q) a := fun a =>
    (graphVel_scaleX ϱ k P hlam_pos.ne' (fun q => Z q + f q) a).symm
  have hsc_Zg : ∀ a, graphVel ϱ k P 1 (fun q => Zt q + gt q) (a.1 / lam, a.2) =
      graphVel ϱ k P lam (fun q => Z q + g q) a := fun a =>
    (graphVel_scaleX ϱ k P hlam_pos.ne' (fun q => Z q + g q) a).symm
  have hsc_Z : ∀ a, graphVel ϱ k P 1 Zt (a.1 / lam, a.2) = graphVel ϱ k P lam Z a := fun a =>
    (graphVel_scaleX ϱ k P hlam_pos.ne' Z a).symm
  have hsc_Lf : ∀ a, graphVel' ϱ k P 1 Zt ft (a.1 / lam, a.2) = graphVel' ϱ k P lam Z f a := fun a =>
    (graphVel'_scaleX ϱ k P hlam_pos.ne' Z f a).symm
  have hsc_Lg : ∀ a, graphVel' ϱ k P 1 Zt gt (a.1 / lam, a.2) = graphVel' ϱ k P lam Z g a := fun a =>
    (graphVel'_scaleX ϱ k P hlam_pos.ne' Z g a).symm
  have hrew1 : (fun q => (graphVel ϱ k P 1 (fun a => Zt a + ft a) (q.1 / lam, q.2)).1 -
      (graphVel ϱ k P 1 (fun a => Zt a + gt a) (q.1 / lam, q.2)).1) =
      fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam (fun q => Z q + g q) a).1 := by
    ext a; rw [hsc_Zf a, hsc_Zg a]
  have hrew2 : (fun q => (graphVel ϱ k P 1 (fun a => Zt a + ft a) (q.1 / lam, q.2)).2 -
      (graphVel ϱ k P 1 (fun a => Zt a + gt a) (q.1 / lam, q.2)).2) =
      fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam (fun q => Z q + g q) a).2 := by
    ext a; rw [hsc_Zf a, hsc_Zg a]
  have hrew3 : (fun q => ((graphVel ϱ k P 1 (fun a => Zt a + ft a) (q.1 / lam, q.2)).1 -
        (graphVel ϱ k P 1 Zt (q.1 / lam, q.2)).1 - (graphVel' ϱ k P 1 Zt ft (q.1 / lam, q.2)).1) -
      ((graphVel ϱ k P 1 (fun a => Zt a + gt a) (q.1 / lam, q.2)).1 -
        (graphVel ϱ k P 1 Zt (q.1 / lam, q.2)).1 - (graphVel' ϱ k P 1 Zt gt (q.1 / lam, q.2)).1)) =
      fun a => ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
          (graphVel' ϱ k P lam Z f a).1) -
        ((graphVel ϱ k P lam (fun q => Z q + g q) a).1 - (graphVel ϱ k P lam Z a).1 -
          (graphVel' ϱ k P lam Z g a).1) := by
    ext a; rw [hsc_Zf a, hsc_Zg a, hsc_Z a, hsc_Lf a, hsc_Lg a]
  have hrew4 : (fun q => ((graphVel ϱ k P 1 (fun a => Zt a + ft a) (q.1 / lam, q.2)).2 -
        (graphVel ϱ k P 1 Zt (q.1 / lam, q.2)).2 - (graphVel' ϱ k P 1 Zt ft (q.1 / lam, q.2)).2) -
      ((graphVel ϱ k P 1 (fun a => Zt a + gt a) (q.1 / lam, q.2)).2 -
        (graphVel ϱ k P 1 Zt (q.1 / lam, q.2)).2 - (graphVel' ϱ k P 1 Zt gt (q.1 / lam, q.2)).2)) =
      fun a => ((graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 -
          (graphVel' ϱ k P lam Z f a).2) -
        ((graphVel ϱ k P lam (fun q => Z q + g q) a).2 - (graphVel ϱ k P lam Z a).2 -
          (graphVel' ϱ k P lam Z g a).2) := by
    ext a; rw [hsc_Zf a, hsc_Zg a, hsc_Z a, hsc_Lf a, hsc_Lg a]
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  refine ⟨hDeriv_lam, ?_, ?_, ?_, ?_⟩
  · rw [HmLe, HmLeJ_iff_HmCylJ hP] at h1_down ⊢; rw [← hrew1]
    exact CylAlgebra.HmCylJ_mono_A (mul_nonneg hr_nn (mul_nonneg hCv_pos.le (mul_nonneg hSup_pos.le hζ0))) hlin_bd h1_down
  · rw [HmLe, HmLeJ_iff_HmCylJ hP] at h2_down ⊢; rw [← hrew2]
    exact CylAlgebra.HmCylJ_mono_A (mul_nonneg hr_nn (mul_nonneg hCv_pos.le (mul_nonneg hSup_pos.le hζ0))) hlin_bd h2_down
  · rw [HmLe, HmLeJ_iff_HmCylJ hP] at h3_down ⊢; rw [← hrew3]
    exact CylAlgebra.HmCylJ_mono_A (mul_nonneg hr_nn (mul_nonneg (mul_nonneg hCv_pos.le (mul_nonneg hSup_pos.le hη0)) (mul_nonneg hSup_pos.le hζ0))) hquad_bd h3_down
  · rw [HmLe, HmLeJ_iff_HmCylJ hP] at h4_down ⊢; rw [← hrew4]
    exact CylAlgebra.HmCylJ_mono_A (mul_nonneg hr_nn (mul_nonneg (mul_nonneg hCv_pos.le (mul_nonneg hSup_pos.le hη0)) (mul_nonneg hSup_pos.le hζ0))) hquad_bd h4_down

/-- **(e:quadratic)** (lines 1134–1144): `‖λ(A_{Z+f} - A_Z)‖_{H^m} ≤ C_m ‖f‖_{H^m}` and
`‖𝒬_Z(f)‖_{H^m} ≤ C_m ‖f‖²_{H^m}`, with constants independent of the period. -/
theorem quadratic_bounds (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ) (hm : 7 ≤ m)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
      (Z f : ℝ × ℝ → ℝ) (η : ℝ), 1 ≤ N → KindOK d₀ k → RefOK P m Λ ε N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε → HmGraph N P m f η →
      HmLe N P m (transportCoeff ϱ k P lam Bhat Φ Z f) (C * η) ∧
      HmLe N P m (quadQ ϱ k P lam Bhat Φ Z f) (C * η ^ 2) := by
  have hΛ_pos : 0 < Λ := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C_v, ε_v, d₀, hCv_pos, hεv_pos, hd₀_pos, hVel⟩ :=
    graphVel_diff_and_quad_diff_lam ϱ hP m hm Λ hΛ
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := CmLe_two_of_HmGraph hP (by omega : 4 ≤ m) zero_lt_one
  obtain ⟨C_dx, hCdx_pos, hDx⟩ := CmLe_derivX hP m
  obtain ⟨C_mul, hCmul_pos, hMul⟩ := CylAlgebra.HmCylJ_mul_of_Cm hP.lo_pos hP.lo_lt_hi m m
  obtain ⟨C_sub, hCsub_pos, hSub⟩ :=
    CylAlgebra.HmCyl_comp_sub hP.lo_pos hP.lo_lt_hi h2π m (by omega) 1 zero_le_one
  obtain ⟨C_quad, hCquad_pos, hQuad⟩ :=
    CylAlgebra.HmCyl_comp_quad hP.lo_pos hP.lo_lt_hi h2π m (by omega) 1 zero_le_one
  let ε : ℝ := min (min ε_v 1) (min (P.lo / 4) (1 / 4))
  have hε_pos : 0 < ε := lt_min (lt_min hεv_pos zero_lt_one) (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  have hε_le_v : ε ≤ ε_v := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_lo4 : ε ≤ P.lo / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_q : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let C_tr : ℝ := Λ * C_v + Λ ^ 2 + Λ * (C_sub * Λ)
  let C_q : ℝ := C_v + C_mul * (Λ * (C_dx * 1)) * C_v + C_quad * Λ +
    C_mul * (Λ * (C_dx * 1)) * (C_quad * Λ)
  let C : ℝ := max C_tr C_q
  refine ⟨C, ε, d₀, hε_pos, fun N lam Bhat k Φ Z f η hN hk href hη0 hη_le hf => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hPN_pos : 0 < 2 * π * N := by positivity
  have hPN_ge : 2 * π ≤ 2 * π * N := by nlinarith [pi_pos]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) href.lam_lower
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  -- Apply `graphVel_diff_and_quad_diff_lam` with `g = 0`, `ζ = η`:
  have hZ_Cm_v : CmLe P (m + 2) Z ε_v := ⟨href.small.1, fun i hi q hq => (href.small.2 i hi q hq).trans hε_le_v⟩
  have h0_graph : HmGraph N P m (fun _ => 0) η :=
    { per := fun _ => rfl
      c1 := contDiffOn_const
      bound := by rw [HmLe, HmLeJ_iff_HmCylJ hP]; exact CylAlgebra.HmCylJ_zero m m }
  have hf_sub0 : HmLe N P m (fun q => f q - (0 : ℝ)) η := by simpa only [sub_zero] using hf.bound
  obtain ⟨hDeriv, hV1_lin, _, hV1_quad, hV2_quad⟩ :=
    hVel N lam k Z f (fun _ => 0) η η hN href.lam_lower href.lam_upper hk href.per hZ_Cm_v
      hη0 (hη_le.trans hε_le_v) hη0 hf h0_graph hf_sub0
  simp only [add_zero, sub_self, graphVel'_zero, Prod.fst_zero, Prod.snd_zero, sub_zero] at hV1_lin hV1_quad hV2_quad
  rw [HmLe, HmLeJ_iff_HmCylJ hP] at hV1_lin hV1_quad hV2_quad
  have hV1_q : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m
      (fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
        (graphVel' ϱ k P lam Z f a).1) (C_v * η ^ 2) := by
    simpa [sq, mul_assoc] using hV1_quad
  have hV2_q : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m
      (fun a => (graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 -
        (graphVel' ϱ k P lam Z f a).2) (C_v * η ^ 2) := by
    simpa [sq, mul_assoc] using hV2_quad
  -- External field `Φ₁, Φ₂` composition bounds:
  have hΦ1 := FieldCmLe_fst href.field
  have hΦ2 := FieldCmLe_snd href.field
  have hΦ1_per : ∀ x y : ℝ, (Φ (x + 2 * π * N, y)).1 = (Φ (x, y)).1 := fun x y =>
    congrArg Prod.fst (href.field_per (x, y))
  have hΦ2_per : ∀ x y : ℝ, (Φ (x + 2 * π * N, y)).2 = (Φ (x, y)).2 := fun x y =>
    congrArg Prod.snd (href.field_per (x, y))
  have hZ_cd_m : ContDiffOn ℝ (m : ℕ) Z ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) := by
    rw [← hE_eq]; exact href.small.1.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd_m : ∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
      ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ 1 := fun r hr q hq => by
    rw [← hE_eq] at hq ⊢; exact (href.small.2 r (by omega) q hq).trans hε_le_1
  have hZ_per' : ∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y) := fun x y => href.per (x, y)
  have hf_hm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m f η := (HmLeJ_iff_HmCylJ hP m m).1 hf.bound
  have hΦ1_sub := hSub (2 * π * N) hPN_ge (fun q => (Φ q).1) Z f Λ η hΛ_pos.le hη0 (hη_le.trans hε_le_1)
    (hΦ1.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr q => hΦ1.2 r (by omega) q) hΦ1_per
    hZ_cd_m hZ_bd_m hZ_per' hf_hm
  have hΦ1_quad := hQuad (2 * π * N) hPN_ge (fun q => (Φ q).1) Z f Λ η hΛ_pos.le hη0 (hη_le.trans hε_le_1)
    hΦ1.1 hΦ1.2 hΦ1_per hZ_cd_m hZ_bd_m hZ_per' hf_hm
  have hΦ2_quad := hQuad (2 * π * N) hPN_ge (fun q => (Φ q).2) Z f Λ η hΛ_pos.le hη0 (hη_le.trans hε_le_1)
    hΦ2.1 hΦ2.2 hΦ2_per hZ_cd_m hZ_bd_m hZ_per' hf_hm
  constructor
  · -- Part 1: `transportCoeff Z f` in `H^m`:
    rw [HmLe, HmLeJ_iff_HmCylJ hP]
    have ht1 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m
        (fun a => lam * ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1))
        (Λ * C_v * η) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi m m lam (by positivity) hV1_lin
      rw [abs_of_pos hlam_pos] at h1
      exact CylAlgebra.HmCylJ_mono_A (by positivity) (by nlinarith [href.lam_upper, mul_nonneg hCv_pos.le hη0]) h1
    have ht2 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m
        (fun a => (lam * Bhat) * f a) (Λ ^ 2 * η) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi m m (lam * Bhat) hη0 hf_hm
      have hlb : |lam * Bhat| ≤ Λ ^ 2 := by
        rw [abs_mul, abs_of_pos hlam_pos, sq]
        exact mul_le_mul href.lam_upper href.Bhat (abs_nonneg _) hΛ_pos.le
      exact CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hlb hη0) h1
    have ht3 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m
        (fun a => lam * ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a)).1))
        (Λ * (C_sub * Λ) * η) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi m m lam (by positivity) hΦ1_sub
      rw [abs_of_pos hlam_pos] at h1
      exact CylAlgebra.HmCylJ_mono_A (by positivity)
        (by nlinarith [href.lam_upper, show 0 ≤ C_sub * Λ * η by positivity]) h1
    have hsum := CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi m m (by positivity) (by positivity)
      (CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi m m (by positivity) (by positivity) ht1 ht2) ht3
    have hfun_eq : (fun a => (lam * ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1) +
        (lam * Bhat) * f a) + lam * ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a)).1)) =
        transportCoeff ϱ k P lam Bhat Φ Z f := by
      ext a
      simp only [transportCoeff, graphAZ, graphA, graphVel, show a.2 + (Z a + f a) = a.2 + Z a + f a by ring]
      ring
    rw [hfun_eq] at hsum
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hsum
    calc Λ * C_v * η + Λ ^ 2 * η + Λ * (C_sub * Λ) * η = C_tr * η := by dsimp only [C_tr]; ring
      _ ≤ C * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0
  · -- Part 2: `quadQ Z f` in `H^m`:
    rw [HmLe, HmLeJ_iff_HmCylJ hP]
    have hZ_Cm_m1 : CmLe P (m + 1) Z ε :=
      ⟨href.small.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => href.small.2 i (by omega) q hq⟩
    obtain ⟨hZx_per, hZx_Cm⟩ := hDx N Z ε hε_pos.le href.per hZ_Cm_m1
    have hZ_Cm2 : CmLe P 2 Z ε :=
      ⟨href.small.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => href.small.2 i (by omega) q hq⟩
    have hf_Cm2 : CmLe P 2 f (C_sob * η) := hSob hN hη0 hf
    have hok : GraphOK P Z :=
      GraphOK_of_CmLe_small hP (by norm_num) hZ_Cm2 (by linarith [hε_le_lo4]) (by linarith [hε_le_q])
    have hstrict : ∃ δ > 0, GraphOK P (fun q => (1 + δ) * Z q) := by
      refine ⟨1, zero_lt_one, GraphOK_of_CmLe_small hP (m := 2) (by norm_num) (δ := 2 * ε) ?_
        (by linarith [hε_le_lo4]) (by linarith [hε_le_q])⟩
      have h2Z : (fun q => ((1 : ℝ) + 1) * Z q) = (2 : ℝ) • Z := by
        ext q; show ((1 : ℝ) + 1) * Z q = (2 : ℝ) * Z q; ring
      rw [h2Z]
      refine ⟨hZ_Cm2.1.const_smul (2 : ℝ), fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_const_smul_apply ((hZ_Cm2.1.of_le (Nat.cast_le.2 hi)) q hq) hP.uniqueDiffOn_E hq,
        norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (hZ_Cm2.2 i hi q hq) zero_le_two
    -- Multiplier `a_mul := lam * Z_x` in `C^m`:
    let a_mul : ℝ × ℝ → ℝ := fun q => lam * deriv (fun x => Z (x, q.2)) q.1
    have ha_cd : ContDiffOn ℝ (m : ℕ) a_mul ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) := by
      rw [← hE_eq]; exact contDiffOn_const.mul hZx_Cm.1
    have ha_bd : ∀ r ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
        ‖iteratedFDerivWithin ℝ r a_mul ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ Λ * (C_dx * 1) := by
      intro r hr q hq
      rw [← hE_eq] at hq ⊢
      have hfun : a_mul = lam • fun p => deriv (fun x => Z (x, p.2)) p.1 := by ext p; simp [a_mul]
      rw [hfun, iteratedFDerivWithin_const_smul_apply ((hZx_Cm.1.of_le (Nat.cast_le.2 hr)) q hq) hP.uniqueDiffOn_E hq,
        norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      exact mul_le_mul href.lam_upper ((hZx_Cm.2 r hr q hq).trans (mul_le_mul_of_nonneg_left hε_le_1 hCdx_pos.le))
        (norm_nonneg _) hΛ_pos.le
    have ha_per : ∀ x y : ℝ, a_mul (x + 2 * π * N, y) = a_mul (x, y) := fun x y =>
      congrArg (lam * ·) (hZx_per (x, y))
    have hT2 := hMul (2 * π * N) hPN_pos a_mul _ (Λ * (C_dx * 1)) (C_v * η ^ 2)
      (by positivity) (by positivity) ha_cd ha_bd ha_per hV1_q
    have hT4 := hMul (2 * π * N) hPN_pos a_mul _ (Λ * (C_dx * 1)) (C_quad * Λ * η ^ 2)
      (by positivity) (by positivity) ha_cd ha_bd ha_per hΦ1_quad
    have h12 := CylAlgebra.HmCylJ_sub hPN_pos hP.lo_pos hP.lo_lt_hi m m (by positivity) (by positivity) hV2_q hT2
    have h123 := CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi m m (by positivity) (by positivity) h12 hΦ2_quad
    have h1234 := CylAlgebra.HmCylJ_sub hPN_pos hP.lo_pos hP.lo_lt_hi m m (by positivity) (by positivity) h123 hT4
    have hae_eq : (fun a =>
        (((graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 - (graphVel' ϱ k P lam Z f a).2) -
          a_mul a * ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
            (graphVel' ϱ k P lam Z f a).1)) +
        ((Φ (a.1, a.2 + Z a + f a)).2 - (Φ (a.1, a.2 + Z a)).2 -
          fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * f a) -
        a_mul a * ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a)).1 -
          fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * f a)) =ᵐ[CylWeak.cylμ (2 * π * N) P.lo P.hi]
        quadQ ϱ k P lam Bhat Φ Z f := by
      rw [CylWeak.cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with a ha
      have haE : a.2 ∈ P.E := by rw [hE_eq]; exact ha.2
      exact (quadQ_eq_four_terms ϱ P hP k hd₀_pos hk hlam_pos Φ (href.field.1.of_le (by norm_cast; omega))
        Z f hZ_Cm2 hf_Cm2 hok hstrict a haE (hDeriv a haE).1).symm
    have hq_hm := CylAlgebra.HmCylJ_congr_ae hae_eq h1234
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hq_hm
    calc C_v * η ^ 2 + C_mul * (Λ * (C_dx * 1)) * (C_v * η ^ 2) + C_quad * Λ * η ^ 2 +
          C_mul * (Λ * (C_dx * 1)) * (C_quad * Λ * η ^ 2) = C_q * η ^ 2 := by dsimp only [C_q]; ring
      _ ≤ C * η ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg η)

/-- **(e:quadratic), differences** (line 1144): for `m ≥ 8` the differences of the two
expressions at `f` and `g` are bounded by `C_m ‖f - g‖_{H^{m-1}}` and
`C_m (‖f‖_{H^m} + ‖g‖_{H^m}) ‖f - g‖_{H^{m-1}}`. -/
theorem quadratic_differences (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (m : ℕ)
    (hm : 8 ≤ m) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C ε d₀ : ℝ, 0 < ε ∧ ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
      (Z f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 1 ≤ N → KindOK d₀ k → RefOK P m Λ ε N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε → HmGraph N P m f η → HmGraph N P m g η →
      HmLe N P (m - 1) (fun q => f q - g q) ζ →
      HmLe N P (m - 1) (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q -
        transportCoeff ϱ k P lam Bhat Φ Z g q) (C * ζ) ∧
      HmLe N P (m - 1) (fun q => quadQ ϱ k P lam Bhat Φ Z f q - quadQ ϱ k P lam Bhat Φ Z g q)
        (C * η * ζ) := by
  have hΛ_pos : 0 < Λ := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C_v, ε_v, d₀, hCv_pos, hεv_pos, hd₀_pos, hVel⟩ :=
    graphVel_diff_and_quad_diff_lam ϱ hP (m - 1) (by omega) Λ hΛ
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := CmLe_two_of_HmGraph hP (by omega : 4 ≤ m) zero_lt_one
  obtain ⟨C_dx, hCdx_pos, hDx⟩ := CmLe_derivX hP (m - 1)
  obtain ⟨C_mul, hCmul_pos, hMul⟩ := CylAlgebra.HmCylJ_mul_of_Cm hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1)
  obtain ⟨C_diff, hCdiff_pos, hDiff⟩ :=
    CylAlgebra.HmCyl_comp_diff hP.lo_pos hP.lo_lt_hi h2π m (by omega) 1 zero_le_one
  obtain ⟨C_qdiff, hCqdiff_pos, hQdiff⟩ :=
    CylAlgebra.HmCyl_comp_quad_diff hP.lo_pos hP.lo_lt_hi h2π m (by omega) 1 zero_le_one
  let ε : ℝ := min (min ε_v 1) (min (P.lo / 4) (1 / 4))
  have hε_pos : 0 < ε := lt_min (lt_min hεv_pos zero_lt_one) (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  have hε_le_v : ε ≤ ε_v := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_lo4 : ε ≤ P.lo / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_q : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let C_tr : ℝ := Λ * C_v + Λ ^ 2 + Λ * (C_diff * Λ)
  let C_q : ℝ := C_v + C_mul * (Λ * (C_dx * 1)) * C_v + C_qdiff * Λ +
    C_mul * (Λ * (C_dx * 1)) * (C_qdiff * Λ)
  let C : ℝ := max C_tr C_q
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, ε, d₀, hε_pos, fun N lam Bhat k Φ Z f g η ζ hN hk href hη0 hη_le hf hg hfg => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hPN_pos : 0 < 2 * π * N := by positivity
  have hPN_ge : 2 * π ≤ 2 * π * N := by nlinarith [pi_pos]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) href.lam_lower
  have hE_eq : P.E = CylWeak.cylE P.lo P.hi :=
    Subset.antisymm P.E_subset_union
      (union_subset (P.Icc_neg_subset_E hP.lo_pos) (P.Icc_pos_subset_E hP.lo_pos))
  -- Downgrade `Z`, `f`, `g` to order `m - 1`, and replace `ζ` with `|ζ| ≥ 0`:
  have hZ_Cm_v : CmLe P (m - 1 + 2) Z ε_v :=
    ⟨href.small.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => (href.small.2 i (by omega) q hq).trans hε_le_v⟩
  have hf_m1 : HmGraph N P (m - 1) f η :=
    { per := hf.per
      c1 := hf.c1
      bound := by
        rw [HmLe, HmLeJ_iff_HmCylJ hP]
        exact CylAlgebra.HmCylJ_mono_mJ (Nat.sub_le m 1) (Nat.sub_le m 1) ((HmLeJ_iff_HmCylJ hP m m).1 hf.bound) }
  have hg_m1 : HmGraph N P (m - 1) g η :=
    { per := hg.per
      c1 := hg.c1
      bound := by
        rw [HmLe, HmLeJ_iff_HmCylJ hP]
        exact CylAlgebra.HmCylJ_mono_mJ (Nat.sub_le m 1) (Nat.sub_le m 1) ((HmLeJ_iff_HmCylJ hP m m).1 hg.bound) }
  have hfg_abs_cyl : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi (m - 1) (m - 1) (fun q => f q - g q) |ζ| :=
    CylAlgebra.HmCylJ_abs_iff.2 ((HmLeJ_iff_HmCylJ hP (m - 1) (m - 1)).1 hfg)
  have hfg_abs : HmLe N P (m - 1) (fun q => f q - g q) |ζ| :=
    (HmLeJ_iff_HmCylJ hP (m - 1) (m - 1)).2 hfg_abs_cyl
  obtain ⟨hDeriv, hV1_diff, _, hV1_qdiff, hV2_qdiff⟩ :=
    hVel N lam k Z f g η |ζ| hN href.lam_lower href.lam_upper hk href.per hZ_Cm_v
      hη0 (hη_le.trans hε_le_v) (abs_nonneg ζ) hf_m1 hg_m1 hfg_abs
  rw [HmLe, HmLeJ_iff_HmCylJ hP] at hV1_diff hV1_qdiff hV2_qdiff
  -- External field `Φ₁, Φ₂` composition difference bounds:
  have hΦ1 := FieldCmLe_fst href.field
  have hΦ2 := FieldCmLe_snd href.field
  have hΦ1_per : ∀ x y : ℝ, (Φ (x + 2 * π * N, y)).1 = (Φ (x, y)).1 := fun x y =>
    congrArg Prod.fst (href.field_per (x, y))
  have hΦ2_per : ∀ x y : ℝ, (Φ (x + 2 * π * N, y)).2 = (Φ (x, y)).2 := fun x y =>
    congrArg Prod.snd (href.field_per (x, y))
  have hZ_cd_m1 : ContDiffOn ℝ (m - 1 : ℕ) Z ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) := by
    rw [← hE_eq]; exact href.small.1.of_le (Nat.cast_le.2 (by omega))
  have hZ_bd_m1 : ∀ r ≤ m - 1, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
      ‖iteratedFDerivWithin ℝ r Z ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ 1 := fun r hr q hq => by
    rw [← hE_eq] at hq ⊢; exact (href.small.2 r (by omega) q hq).trans hε_le_1
  have hZ_per' : ∀ x y : ℝ, Z (x + 2 * π * N, y) = Z (x, y) := fun x y => href.per (x, y)
  have hf_hm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m f η := (HmLeJ_iff_HmCylJ hP m m).1 hf.bound
  have hg_hm : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi m m g η := (HmLeJ_iff_HmCylJ hP m m).1 hg.bound
  have hΦ1_diff := hDiff (2 * π * N) hPN_ge (fun q => (Φ q).1) Z f g Λ η |ζ|
    hΛ_pos.le hη0 (hη_le.trans hε_le_1) (abs_nonneg ζ)
    (hΦ1.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr q => hΦ1.2 r (by omega) q) hΦ1_per
    hZ_cd_m1 hZ_bd_m1 hZ_per' hf_hm hg_hm hfg_abs_cyl
  have hΦ1_qdiff := hQdiff (2 * π * N) hPN_ge (fun q => (Φ q).1) Z f g Λ η |ζ|
    hΛ_pos.le hη0 (hη_le.trans hε_le_1) (abs_nonneg ζ)
    (hΦ1.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr q => hΦ1.2 r (by omega) q) hΦ1_per
    hZ_cd_m1 hZ_bd_m1 hZ_per' hf_hm hg_hm hfg_abs_cyl
  have hΦ2_qdiff := hQdiff (2 * π * N) hPN_ge (fun q => (Φ q).2) Z f g Λ η |ζ|
    hΛ_pos.le hη0 (hη_le.trans hε_le_1) (abs_nonneg ζ)
    (hΦ2.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr q => hΦ2.2 r (by omega) q) hΦ2_per
    hZ_cd_m1 hZ_bd_m1 hZ_per' hf_hm hg_hm hfg_abs_cyl
  constructor
  · -- Part 1: `transportCoeff Z f - transportCoeff Z g` in `H^{m-1}`:
    rw [HmLe, HmLeJ_iff_HmCylJ hP, ← CylAlgebra.HmCylJ_abs_iff, abs_mul, abs_of_pos hC_pos]
    have ht1 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi (m - 1) (m - 1)
        (fun a => lam * ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 -
          (graphVel ϱ k P lam (fun q => Z q + g q) a).1)) (Λ * C_v * |ζ|) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) lam (by positivity) hV1_diff
      rw [abs_of_pos hlam_pos] at h1
      exact CylAlgebra.HmCylJ_mono_A (by positivity)
        (by nlinarith [href.lam_upper, mul_nonneg hCv_pos.le (abs_nonneg ζ)]) h1
    have ht2 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi (m - 1) (m - 1)
        (fun a => (lam * Bhat) * (f a - g a)) (Λ ^ 2 * |ζ|) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) (lam * Bhat)
        (abs_nonneg ζ) hfg_abs_cyl
      have hlb : |lam * Bhat| ≤ Λ ^ 2 := by
        rw [abs_mul, abs_of_pos hlam_pos, sq]
        exact mul_le_mul href.lam_upper href.Bhat (abs_nonneg _) hΛ_pos.le
      exact CylAlgebra.HmCylJ_mono_A (by positivity) (mul_le_mul_of_nonneg_right hlb (abs_nonneg ζ)) h1
    have ht3 : CylAlgebra.HmCylJ (2 * π * N) P.lo P.hi (m - 1) (m - 1)
        (fun a => lam * ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a + g a)).1))
        (Λ * (C_diff * Λ) * |ζ|) := by
      have h1 := CylAlgebra.HmCylJ_const_mul hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) lam (by positivity) hΦ1_diff
      rw [abs_of_pos hlam_pos] at h1
      exact CylAlgebra.HmCylJ_mono_A (by positivity)
        (by nlinarith [href.lam_upper, show 0 ≤ C_diff * Λ * |ζ| by positivity]) h1
    have hsum := CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) (by positivity) (by positivity)
      (CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1) (by positivity) (by positivity) ht1 ht2) ht3
    have hfun_eq : (fun a => (lam * ((graphVel ϱ k P lam (fun q => Z q + f q) a).1 -
          (graphVel ϱ k P lam (fun q => Z q + g q) a).1) + (lam * Bhat) * (f a - g a)) +
        lam * ((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a + g a)).1)) =
        fun q => transportCoeff ϱ k P lam Bhat Φ Z f q - transportCoeff ϱ k P lam Bhat Φ Z g q := by
      ext a
      simp only [transportCoeff, graphAZ, graphA, graphVel,
        show a.2 + (Z a + f a) = a.2 + Z a + f a by ring,
        show a.2 + (Z a + g a) = a.2 + Z a + g a by ring]
      ring
    rw [hfun_eq] at hsum
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hsum
    calc Λ * C_v * |ζ| + Λ ^ 2 * |ζ| + Λ * (C_diff * Λ) * |ζ| = C_tr * |ζ| := by dsimp only [C_tr]; ring
      _ ≤ C * |ζ| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg ζ)
  · -- Part 2: `quadQ Z f - quadQ Z g` in `H^{m-1}`:
    rw [HmLe, HmLeJ_iff_HmCylJ hP, ← CylAlgebra.HmCylJ_abs_iff, abs_mul, abs_mul,
      abs_of_pos hC_pos, abs_of_nonneg hη0]
    have hZ_Cm_m : CmLe P (m - 1 + 1) Z ε :=
      ⟨href.small.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => href.small.2 i (by omega) q hq⟩
    obtain ⟨hZx_per, hZx_Cm⟩ := hDx N Z ε hε_pos.le href.per hZ_Cm_m
    have hZ_Cm2 : CmLe P 2 Z ε :=
      ⟨href.small.1.of_le (Nat.cast_le.2 (by omega)), fun i hi q hq => href.small.2 i (by omega) q hq⟩
    have hf_Cm2 : CmLe P 2 f (C_sob * η) := hSob hN hη0 hf
    have hg_Cm2 : CmLe P 2 g (C_sob * η) := hSob hN hη0 hg
    have hok : GraphOK P Z :=
      GraphOK_of_CmLe_small hP (by norm_num) hZ_Cm2 (by linarith [hε_le_lo4]) (by linarith [hε_le_q])
    have hstrict : ∃ δ > 0, GraphOK P (fun q => (1 + δ) * Z q) := by
      refine ⟨1, zero_lt_one, GraphOK_of_CmLe_small hP (m := 2) (by norm_num) (δ := 2 * ε) ?_
        (by linarith [hε_le_lo4]) (by linarith [hε_le_q])⟩
      have h2Z : (fun q => ((1 : ℝ) + 1) * Z q) = (2 : ℝ) • Z := by
        ext q; show ((1 : ℝ) + 1) * Z q = (2 : ℝ) * Z q; ring
      rw [h2Z]
      refine ⟨hZ_Cm2.1.const_smul (2 : ℝ), fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_const_smul_apply ((hZ_Cm2.1.of_le (Nat.cast_le.2 hi)) q hq) hP.uniqueDiffOn_E hq,
        norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      exact mul_le_mul_of_nonneg_left (hZ_Cm2.2 i hi q hq) zero_le_two
    let a_mul : ℝ × ℝ → ℝ := fun q => lam * deriv (fun x => Z (x, q.2)) q.1
    have ha_cd : ContDiffOn ℝ (m - 1 : ℕ) a_mul ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) := by
      rw [← hE_eq]; exact contDiffOn_const.mul hZx_Cm.1
    have ha_bd : ∀ r ≤ m - 1, ∀ q ∈ (univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi,
        ‖iteratedFDerivWithin ℝ r a_mul ((univ : Set ℝ) ×ˢ CylWeak.cylE P.lo P.hi) q‖ ≤ Λ * (C_dx * 1) := by
      intro r hr q hq
      rw [← hE_eq] at hq ⊢
      have hfun : a_mul = lam • fun p => deriv (fun x => Z (x, p.2)) p.1 := by ext p; simp [a_mul]
      rw [hfun, iteratedFDerivWithin_const_smul_apply ((hZx_Cm.1.of_le (Nat.cast_le.2 hr)) q hq) hP.uniqueDiffOn_E hq,
        norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      exact mul_le_mul href.lam_upper ((hZx_Cm.2 r hr q hq).trans (mul_le_mul_of_nonneg_left hε_le_1 hCdx_pos.le))
        (norm_nonneg _) hΛ_pos.le
    have ha_per : ∀ x y : ℝ, a_mul (x + 2 * π * N, y) = a_mul (x, y) := fun x y =>
      congrArg (lam * ·) (hZx_per (x, y))
    have hT2 := hMul (2 * π * N) hPN_pos a_mul _ (Λ * (C_dx * 1)) (C_v * η * |ζ|)
      (by positivity) (by positivity) ha_cd ha_bd ha_per hV1_qdiff
    have hT4 := hMul (2 * π * N) hPN_pos a_mul _ (Λ * (C_dx * 1)) (C_qdiff * Λ * η * |ζ|)
      (by positivity) (by positivity) ha_cd ha_bd ha_per hΦ1_qdiff
    have h12 := CylAlgebra.HmCylJ_sub hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1)
      (by positivity) (by positivity) hV2_qdiff hT2
    have h123 := CylAlgebra.HmCylJ_add hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1)
      (by positivity) (by positivity) h12 hΦ2_qdiff
    have h1234 := CylAlgebra.HmCylJ_sub hPN_pos hP.lo_pos hP.lo_lt_hi (m - 1) (m - 1)
      (by positivity) (by positivity) h123 hT4
    have hae_eq : (fun a =>
        ((((graphVel ϱ k P lam (fun q => Z q + f q) a).2 - (graphVel ϱ k P lam Z a).2 -
            (graphVel' ϱ k P lam Z f a).2) -
          ((graphVel ϱ k P lam (fun q => Z q + g q) a).2 - (graphVel ϱ k P lam Z a).2 -
            (graphVel' ϱ k P lam Z g a).2)) -
        a_mul a * (((graphVel ϱ k P lam (fun q => Z q + f q) a).1 - (graphVel ϱ k P lam Z a).1 -
            (graphVel' ϱ k P lam Z f a).1) -
          ((graphVel ϱ k P lam (fun q => Z q + g q) a).1 - (graphVel ϱ k P lam Z a).1 -
            (graphVel' ϱ k P lam Z g a).1))) +
        (((Φ (a.1, a.2 + Z a + f a)).2 - (Φ (a.1, a.2 + Z a)).2 -
            fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * f a) -
          ((Φ (a.1, a.2 + Z a + g a)).2 - (Φ (a.1, a.2 + Z a)).2 -
            fderiv ℝ (fun w => (Φ w).2) (a.1, a.2 + Z a) (0, 1) * g a)) -
        a_mul a * (((Φ (a.1, a.2 + Z a + f a)).1 - (Φ (a.1, a.2 + Z a)).1 -
            fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * f a) -
          ((Φ (a.1, a.2 + Z a + g a)).1 - (Φ (a.1, a.2 + Z a)).1 -
            fderiv ℝ (fun w => (Φ w).1) (a.1, a.2 + Z a) (0, 1) * g a)))
        =ᵐ[CylWeak.cylμ (2 * π * N) P.lo P.hi]
        fun q => quadQ ϱ k P lam Bhat Φ Z f q - quadQ ϱ k P lam Bhat Φ Z g q := by
      rw [CylWeak.cylμ_eq_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (CylWeak.cylE_measurableSet P.lo P.hi))] with a ha
      have haE : a.2 ∈ P.E := by rw [hE_eq]; exact ha.2
      have hqf := quadQ_eq_four_terms ϱ P hP k (Bhat := Bhat) hd₀_pos hk hlam_pos Φ
        (href.field.1.of_le (by norm_cast; omega)) Z f hZ_Cm2 hf_Cm2 hok hstrict a haE (hDeriv a haE).1
      have hqg := quadQ_eq_four_terms ϱ P hP k (Bhat := Bhat) hd₀_pos hk hlam_pos Φ
        (href.field.1.of_le (by norm_cast; omega)) Z g hZ_Cm2 hg_Cm2 hok hstrict a haE (hDeriv a haE).2
      rw [hqf, hqg]
      dsimp only [a_mul]
      ring
    have hq_hm := CylAlgebra.HmCylJ_congr_ae hae_eq h1234
    refine CylAlgebra.HmCylJ_mono_A (by positivity) ?_ hq_hm
    calc C_v * η * |ζ| + C_mul * (Λ * (C_dx * 1)) * (C_v * η * |ζ|) + C_qdiff * Λ * η * |ζ| +
          C_mul * (Λ * (C_dx * 1)) * (C_qdiff * Λ * η * |ζ|) = C_q * η * |ζ| := by dsimp only [C_q]; ring
      _ ≤ C * η * |ζ| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0) (abs_nonneg ζ)

/-! ### Weighted norms in time, line 1146 -/

/-- `‖F‖_{ω, H^m; I} ≤ C` for the time weight `wt = ω`: `‖F(s)‖_{H^m} ≤ C ω(s)` for every
`s ∈ I`. (The paper uses the essential supremum for sources which are only measurable in time;
all the sources to which the estimates are applied are defined and bounded at every time.) -/
def WHmLe (N : ℝ) (P : Profile) (m : ℕ) (I : Set ℝ) (wt : ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (C : ℝ) : Prop :=
  ∀ s ∈ I, HmLe N P m (F s) (C * wt s)

end SQG
