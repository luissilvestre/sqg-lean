/-
`sqg.tex`, Section 5.2: the compact convex set `𝒳` of initial strips.

The first strip is fixed. For the others, the amplitude varies in an interval and the
initial scalar in a set of smooth functions with prescribed support, plateau and bounds
on all derivatives. Here the set is described by abstract sequences of bounds; the
specific choices of Section 5.2 are made later.

Strips are indexed from `0` (strip `j` of the paper is index `j - 1`).
-/
import Sqg.Skeleton.Shape

open Real Set
open scoped ContDiff

noncomputable section

namespace SQG

/-- The space in which the initial strips vary: sequences `(aⱼ, qⱼ⁰)`, with the product
topology (pointwise convergence). On the compact set used below, whose elements satisfy
uniform bounds on all derivatives, this topology coincides with the smooth topology. -/
abbrev DataSpace := ℕ → ℝ × (ℝ × ℝ → ℝ)

/-- The initial datum (e:sumdata) attached to a sequence of strips. -/
def sumData (x : DataSpace) (z : ℝ × ℝ) : ℝ := ∑' j, (x j).1 * (x j).2 z

/-- The conditions on one initial strip `q` in Section 5.2 (as a periodic function):
smooth, even, with values in `[0, 1]`; in the period square it is supported in
`|z| ≤ rad`, zero for `|z₂| ≥ wid`, equal to one for `|z| ≤ core`; and
`‖Dⁱq‖_∞ ≤ bnd i` at every order. -/
structure StripShape (rad wid core : ℝ) (bnd : ℕ → ℝ) (q : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  periodic : Periodic2 q
  even : ∀ z, q (-z) = q z
  range : ∀ z, 0 ≤ q z ∧ q z ≤ 1
  zero_far : ∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → rad < √(z.1 ^ 2 + z.2 ^ 2) → q z = 0
  zero_strip : ∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → wid ≤ |z.2| → q z = 0
  one_core : ∀ z : ℝ × ℝ, √(z.1 ^ 2 + z.2 ^ 2) ≤ core → q z = 1
  bound : ∀ (i : ℕ) (z : ℝ × ℝ), ‖iteratedFDeriv ℝ i q z‖ ≤ bnd i

/-- The numbers describing the set `𝒳`. -/
structure DataParams where
  /-- amplitude of the first strip -/
  a₁ : ℝ
  /-- the first strip -/
  q₁ : ℝ × ℝ → ℝ
  /-- lower end of the interval (e:amplitude) -/
  aLo : ℕ → ℝ
  /-- upper end of the interval (e:amplitude) -/
  aHi : ℕ → ℝ
  rad : ℕ → ℝ
  wid : ℕ → ℝ
  core : ℕ → ℝ
  bnd : ℕ → ℕ → ℝ

/-- The set `𝒳` of Section 5.2. -/
def dataSet (P : DataParams) : Set DataSpace :=
  {x | x 0 = (P.a₁, P.q₁) ∧ ∀ j, 1 ≤ j →
    P.aLo j ≤ (x j).1 ∧ (x j).1 ≤ P.aHi j ∧
    StripShape (P.rad j) (P.wid j) (P.core j) (P.bnd j) (x j).2}

/-- The conditions on the numbers under which every element of `𝒳` is a family of strips
as in `StripFamily`, and `𝒳` is nonempty. -/
structure DataParams.Valid (P : DataParams) : Prop where
  a₁_pos : 0 < P.a₁
  q₁_smooth : ContDiff ℝ ∞ P.q₁
  q₁_periodic : Periodic2 P.q₁
  q₁_even : ∀ z, P.q₁ (-z) = P.q₁ z
  q₁_range : ∀ z, 0 ≤ P.q₁ z ∧ P.q₁ z ≤ 1
  q₁_one : ∃ ρ > 0, ∀ z : ℝ × ℝ, |z.1| < ρ → |z.2| < ρ → P.q₁ z = 1
  q₁_bound : ∀ i : ℕ, ∃ b : ℝ, ∀ z, ‖iteratedFDeriv ℝ i P.q₁ z‖ ≤ b
  aLo_pos : ∀ j, 1 ≤ j → 0 < P.aLo j
  aLo_le : ∀ j, 1 ≤ j → P.aLo j ≤ P.aHi j
  core_pos : ∀ j, 1 ≤ j → 0 < P.core j
  /-- the supports shrink to the origin -/
  rad_small : ∀ ε > 0, ∃ j, 1 ≤ j ∧ P.rad j < ε
  /-- (e:tail) with derivatives: the series (e:sumdata) converges in every `C^i` -/
  summable : ∀ i : ℕ, Summable (fun j => P.aHi j * P.bnd j i)
  /-- each factor is nonempty ("a fixed rescaling of a smooth cutoff") -/
  nonempty : ∀ j, 1 ≤ j → ∃ q, StripShape (P.rad j) (P.wid j) (P.core j) (P.bnd j) q

/-- A convex combination of two functions satisfying the conditions on one strip satisfies
them too. -/
lemma StripShape.convex_comb {rad wid core : ℝ} {bnd : ℕ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : StripShape rad wid core bnd f) (hg : StripShape rad wid core bnd g) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    StripShape rad wid core bnd (s • f + t • g) where
  smooth := (hf.smooth.const_smul s).add (hg.smooth.const_smul t)
  periodic := by
    intro x y
    simp only [Pi.add_apply, Pi.smul_apply, (hf.periodic x y).1, (hf.periodic x y).2,
      (hg.periodic x y).1, (hg.periodic x y).2, and_self]
  even := by
    intro z
    simp only [Pi.add_apply, Pi.smul_apply, hf.even z, hg.even z]
  range := by
    intro z
    have h1 := hf.range z
    have h2 := hg.range z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · exact add_nonneg (mul_nonneg hs h1.1) (mul_nonneg ht h2.1)
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 hs, mul_le_mul_of_nonneg_left h2.2 ht]
  zero_far := by
    intro z h1 h2 h3
    simp [hf.zero_far z h1 h2 h3, hg.zero_far z h1 h2 h3]
  zero_strip := by
    intro z h1 h2 h3
    simp [hf.zero_strip z h1 h2 h3, hg.zero_strip z h1 h2 h3]
  one_core := by
    intro z h
    simp [hf.one_core z h, hg.one_core z h, hst]
  bound := by
    intro i z
    have hfc : ContDiffAt ℝ i f z := hf.smooth.contDiffAt.of_le (mod_cast le_top)
    have hgc : ContDiffAt ℝ i g z := hg.smooth.contDiffAt.of_le (mod_cast le_top)
    have hfs : ContDiffAt ℝ i (s • f) z := hfc.const_smul s
    have hgt : ContDiffAt ℝ i (t • g) z := hgc.const_smul t
    rw [iteratedFDeriv_add_apply hfs hgt,
      iteratedFDeriv_const_smul_apply hfc, iteratedFDeriv_const_smul_apply hgc]
    calc ‖s • iteratedFDeriv ℝ i f z + t • iteratedFDeriv ℝ i g z‖
        ≤ ‖s • iteratedFDeriv ℝ i f z‖ + ‖t • iteratedFDeriv ℝ i g z‖ := norm_add_le _ _
      _ = s * ‖iteratedFDeriv ℝ i f z‖ + t * ‖iteratedFDeriv ℝ i g z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            abs_of_nonneg ht]
      _ ≤ s * bnd i + t * bnd i :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.bound i z) hs)
            (mul_le_mul_of_nonneg_left (hg.bound i z) ht)
      _ = bnd i := by rw [← add_mul, hst, one_mul]

/-- `𝒳` is convex. -/
theorem dataSet_convex (P : DataParams) : Convex ℝ (dataSet P) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_⟩
  · show s • x 0 + t • y 0 = (P.a₁, P.q₁)
    rw [hx.1, hy.1, ← add_smul, hst, one_smul]
  · intro j hj
    obtain ⟨hx1, hx2, hx3⟩ := hx.2 j hj
    obtain ⟨hy1, hy2, hy3⟩ := hy.2 j hj
    have e1 : s * P.aLo j + t * P.aLo j = P.aLo j := by rw [← add_mul, hst, one_mul]
    have e2 : s * P.aHi j + t * P.aHi j = P.aHi j := by rw [← add_mul, hst, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · show P.aLo j ≤ s * (x j).1 + t * (y j).1
      linarith [mul_le_mul_of_nonneg_left hx1 hs, mul_le_mul_of_nonneg_left hy1 ht]
    · show s * (x j).1 + t * (y j).1 ≤ P.aHi j
      linarith [mul_le_mul_of_nonneg_left hx2 hs, mul_le_mul_of_nonneg_left hy2 ht]
    · exact hx3.convex_comb hy3 hs ht hst

/-- `𝒳` is nonempty. -/
theorem dataSet_nonempty (P : DataParams) (hP : P.Valid) : (dataSet P).Nonempty := by
  classical
  refine ⟨fun j => if h : 1 ≤ j then (P.aLo j, Classical.choose (hP.nonempty j h))
    else (P.a₁, P.q₁), ?_, ?_⟩
  · simp
  · intro j hj
    simp only [hj, ↓reduceDIte]
    exact ⟨le_rfl, hP.aLo_le j hj, Classical.choose_spec (hP.nonempty j hj)⟩

/-- Every element of `𝒳` is a family of strips as in Section 5.2. -/
theorem dataSet_stripFamily (P : DataParams) (hP : P.Valid) {x : DataSpace}
    (hx : x ∈ dataSet P) : StripFamily (fun j => (x j).1) (fun j => (x j).2) := by
  obtain ⟨hx0, hxj⟩ := hx
  have h01 : (x 0).1 = P.a₁ := by rw [hx0]
  have h02 : (x 0).2 = P.q₁ := by rw [hx0]
  have hS : ∀ j, 1 ≤ j → StripShape (P.rad j) (P.wid j) (P.core j) (P.bnd j) (x j).2 :=
    fun j hj => (hxj j hj).2.2
  have hcases : ∀ j : ℕ, j = 0 ∨ 1 ≤ j := fun j => by omega
  have hsqrt : ∀ z : ℝ × ℝ, |z.1| ≤ √(z.1 ^ 2 + z.2 ^ 2) ∧ |z.2| ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
    intro z
    constructor
    · apply Real.abs_le_sqrt; nlinarith [sq_nonneg z.2]
    · apply Real.abs_le_sqrt; nlinarith [sq_nonneg z.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h01] using hP.a₁_pos
    · exact lt_of_lt_of_le (hP.aLo_pos j hj) (hxj j hj).1
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h02] using hP.q₁_smooth
    · exact (hS j hj).smooth
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h02] using hP.q₁_periodic
    · exact (hS j hj).periodic
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h02] using hP.q₁_even
    · exact (hS j hj).even
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h02] using hP.q₁_range
    · exact (hS j hj).range
  · intro j
    rcases hcases j with rfl | hj
    · simpa only [h02] using hP.q₁_one
    · have hc := hP.core_pos j hj
      refine ⟨P.core j / 2, by positivity, fun z h1 h2 => (hS j hj).one_core z ?_⟩
      apply Real.sqrt_le_iff.mpr
      refine ⟨hc.le, ?_⟩
      have e1 : z.1 ^ 2 ≤ (P.core j / 2) ^ 2 := by
        rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
      have e2 : z.2 ^ 2 ≤ (P.core j / 2) ^ 2 := by
        rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      nlinarith
  · intro ε hε
    obtain ⟨j, hj, hr⟩ := hP.rad_small ε hε
    refine ⟨j, fun z h1 h2 h3 => (hS j hj).zero_far z h1 h2 ?_⟩
    rcases h3 with h3 | h3
    · exact lt_of_lt_of_le hr (h3.trans (hsqrt z).1)
    · exact lt_of_lt_of_le hr (h3.trans (hsqrt z).2)
  · intro m
    obtain ⟨b₀, hb₀⟩ := hP.q₁_bound m
    refine ⟨fun j => (if j = 0 then P.a₁ * b₀ - P.aHi 0 * P.bnd 0 m else 0)
      + P.aHi j * P.bnd j m, ?_, ?_⟩
    · refine Summable.add ?_ (hP.summable m)
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      rw [Finset.mem_singleton] at hj
      simp [hj]
    · intro j z
      rcases hcases j with rfl | hj
      · simp only [h01, h02, ↓reduceIte, sub_add_cancel]
        exact mul_le_mul_of_nonneg_left (hb₀ z) hP.a₁_pos.le
      · have hj0 : j ≠ 0 := by omega
        simp only [hj0, ↓reduceIte, zero_add]
        obtain ⟨ha1, ha2, -⟩ := hxj j hj
        have hpos : 0 ≤ (x j).1 := (lt_of_lt_of_le (hP.aLo_pos j hj) ha1).le
        exact mul_le_mul ha2 ((hS j hj).bound m z) (norm_nonneg _) (hpos.trans ha2)

end SQG
