/-
`sqg.tex`, Section 5.1 and Section 5.5: smooth solutions on a closed time interval,
scalars transported by their velocity, and the last step of the proof of Theorem 1.1.
-/
import Sqg.Skeleton.Shape
import Sqg.Skeleton.Transport
import Sqg.Skeleton.WellPosed
import Sqg.Torus.KernelJac

open Real Set
open scoped ContDiff

noncomputable section

namespace SQG

/-- A cutoff as `ψ_i` in (e:measured): smooth, periodic, with values in `[0, 1]`, vanishing
in a neighborhood of the origin. -/
structure IsCutoffAtZero (ψ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  periodic : Periodic2 ψ
  range : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1
  zero_near : ∃ ρ > 0, ∀ z : ℝ × ℝ, |z.1| < ρ → |z.2| < ρ → ψ z = 0

/-- The partial sum `P_j = ∑_{i ≤ j} a_i (q_i - 1)` of Section 5.2 (indices from `0`). -/
def partialSum (a : ℕ → ℝ) (qt : ℕ → ℝ → ℝ × ℝ → ℝ) (j : ℕ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), a i * (qt i t z - 1)

/-- **The kernel bound used in Section 5.5** (a consequence of (e:k) at order one). If `f` is
smooth and periodic, vanishes near the origin, and `|f(z)| ≤ A |z|²` on the period square,
then `|D𝒰f(0)| ≤ C A` with a universal constant `C`. In the paper:
`|D𝒰 f(0)| ≤ C ∫ |z|^{-3} |f(z)| dz ≤ C A ∫ |z|^{-1} dz`. -/
theorem velocity_jac_bound_quadratic :
    ∃ C : ℝ, ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (A : ℝ),
      ContDiff ℝ ∞ f → Periodic2 f →
      (∃ ρ > 0, ∀ z : ℝ × ℝ, |z.1| < ρ → |z.2| < ρ → f z = 0) →
      (∀ z : ℝ × ℝ, |z.1| ≤ π → |z.2| ≤ π → |f z| ≤ A * (z.1 ^ 2 + z.2 ^ 2)) →
      IsSQGVelocity f v → frob (jac v 0) ≤ C * A :=
  jac_velocity_le_of_quadratic

/-- **Evenness is preserved** (Section 5.2: "all scalars remain even"). This follows from
the uniqueness of smooth solutions, since `θ(t, -x)` is also a solution. -/
theorem SmoothSolutionOn.even {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (h : SmoothSolutionOn θ₀ T θ u) (heven : ∀ x, θ₀ (-x) = θ₀ x) :
    ∀ t ∈ Icc 0 T, ∀ x, θ t (-x) = θ t x := by
  -- the reflected scalar is a solution with the same initial value
  have hrefl : SmoothSolutionOn θ₀ T (fun t x => θ t (-x)) (fun t x => -u t (-x)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1, -p.2)) :=
        contDiff_fst.prodMk contDiff_snd.neg
      exact h.smooth.comp h1.contDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
    · intro t ht
      exact (h.periodic t ht).comp_neg
    · funext x
      simp only [h.init, heven]
    · intro t ht
      exact (h.vel t ht).reflect (h.contDiff_slice ht).continuous (h.periodic t ht)
    · intro t ht x
      have h1 := h.eqn t ht (-x)
      have hd : HasFDerivAt (θ t) (fderiv ℝ (θ t) (-x)) (-x) :=
        ((h.contDiff_slice ⟨ht.1.le, ht.2.le⟩).differentiable (by simp) (-x)).hasFDerivAt
      have hn : HasFDerivAt (fun y : ℝ × ℝ => -y) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
        (hasFDerivAt_id x).neg
      have h2 : fderiv ℝ (fun y => θ t (-y)) x =
          (fderiv ℝ (θ t) (-x)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
        (hd.comp x hn).fderiv
      rw [h2]
      simpa using h1
  intro t ht x
  exact congrFun (hrefl.unique h t ht) x

/-- **The Taylor bound used in Section 5.5.** If the sum of a family of strips has a smooth
solution on `[0, T]` and the strips are transported by its velocity, the partial sums
satisfy `|P_j(T, z)| ≤ A |z|²`, uniformly in `j`. -/
theorem partial_sums_quadratic {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ} (hfam : StripFamily a q)
    {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsol : SmoothSolutionOn (fun z => ∑' j, a j * q j z) T θ u)
    {qt : ℕ → ℝ → ℝ × ℝ → ℝ} (hq : ∀ j, IsTransported T u (q j) (qt j)) :
    ∃ A : ℝ, ∀ (j : ℕ) (z : ℝ × ℝ), |z.1| ≤ π → |z.2| ≤ π →
      |partialSum a qt j T z| ≤ A * (z.1 ^ 2 + z.2 ^ 2) := by
  -- the solution is even, so its velocity is odd
  have heven := hsol.even hfam.shape.2.2.1
  have hodd : ∀ t ∈ Icc 0 T, ∀ x, u t (-x) = -u t x := fun t ht =>
    (hsol.vel t ht).odd (hsol.contDiff_slice ht).continuous (hsol.periodic t ht) (heven t ht)
  -- the velocity is smooth in time and space
  obtain ⟨u', hu'sm, hu'vel⟩ := exists_velocity_family hsol.smooth hsol.periodic
  have huu : ∀ t ∈ Icc 0 T, u t = u' t := fun t ht => (hsol.vel t ht).unique (hu'vel t ht)
  have husm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ) :=
    hu'sm.congr fun p hp => by rw [huu p.1 hp.1]
  obtain ⟨C, hC0, hC⟩ := transported_taylor hT.le husm (fun t ht => (hsol.vel t ht).2.1) hodd
  -- bounds for the first and second derivatives of the strips
  obtain ⟨b₁, hb₁s, hb₁⟩ := hfam.summable 1
  obtain ⟨b₂, hb₂s, hb₂⟩ := hfam.summable 2
  have hb₁0 : ∀ i, 0 ≤ b₁ i := fun i =>
    le_trans (mul_nonneg (hfam.a_pos i).le (norm_nonneg _)) (hb₁ i 0)
  have hb₂0 : ∀ i, 0 ≤ b₂ i := fun i =>
    le_trans (mul_nonneg (hfam.a_pos i).le (norm_nonneg _)) (hb₂ i 0)
  refine ⟨C * (∑' i, (b₁ i + b₂ i)), fun j z _ _ => ?_⟩
  have hz : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
  -- each term
  have hterm : ∀ i, |a i * (qt i T z - 1)| ≤ C * (b₁ i + b₂ i) * (z.1 ^ 2 + z.2 ^ 2) := by
    intro i
    have hai := hfam.a_pos i
    have hq0 : q i 0 = 1 := by
      obtain ⟨ρ, hρ, h1⟩ := hfam.one_near_zero i
      exact h1 0 (by simpa using hρ) (by simpa using hρ)
    have h := hC (q i) (qt i) (b₁ i / a i) (b₂ i / a i) (hq i) (hfam.even i)
      (fun z => by rw [le_div_iff₀' hai]; exact hb₁ i z)
      (fun z => by rw [le_div_iff₀' hai]; exact hb₂ i z) z
    rw [hq0] at h
    rw [abs_mul, abs_of_pos hai]
    calc a i * |qt i T z - 1|
        ≤ a i * (C * (b₁ i / a i + b₂ i / a i) * (z.1 ^ 2 + z.2 ^ 2)) :=
          mul_le_mul_of_nonneg_left h hai.le
      _ = C * (b₁ i + b₂ i) * (z.1 ^ 2 + z.2 ^ 2) := by
          field_simp
  have hsum : Summable (fun i => b₁ i + b₂ i) := hb₁s.add hb₂s
  calc |partialSum a qt j T z|
      ≤ ∑ i ∈ Finset.range (j + 1), |a i * (qt i T z - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), C * (b₁ i + b₂ i) * (z.1 ^ 2 + z.2 ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = C * (∑ i ∈ Finset.range (j + 1), (b₁ i + b₂ i)) * (z.1 ^ 2 + z.2 ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C * (∑' i, (b₁ i + b₂ i)) * (z.1 ^ 2 + z.2 ^ 2) := by
        gcongr
        exact hsum.sum_le_tsum _ fun i _ => add_nonneg (hb₁0 i) (hb₂0 i)

/-- **Section 5.5.** If the sum of a family of strips has a smooth solution on `[0, T]`, and
the strips are transported by its velocity, then the matrices
`M_j^o(T) = D𝒰(P_j ψ_j)(T, 0)` are bounded uniformly in `j` and in the cutoffs. -/
theorem partial_sums_matrix_bounded {a : ℕ → ℝ} {q : ℕ → ℝ × ℝ → ℝ} (hfam : StripFamily a q)
    {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsol : SmoothSolutionOn (fun z => ∑' j, a j * q j z) T θ u)
    {qt : ℕ → ℝ → ℝ × ℝ → ℝ} (hq : ∀ j, IsTransported T u (q j) (qt j)) :
    ∃ B : ℝ, ∀ (j : ℕ) (ψ : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ), IsCutoffAtZero ψ →
      IsSQGVelocity (fun z => ψ z * partialSum a qt j T z) v → frob (jac v 0) ≤ B := by
  obtain ⟨C, hC⟩ := velocity_jac_bound_quadratic
  obtain ⟨A, hA⟩ := partial_sums_quadratic hfam hT hsol hq
  have hTmem : T ∈ Icc 0 T := ⟨hT.le, le_refl T⟩
  refine ⟨C * A, fun j ψ v hψ hv => ?_⟩
  have hPsm : ContDiff ℝ ∞ (fun z => partialSum a qt j T z) := by
    unfold partialSum
    exact ContDiff.sum fun i _ =>
      contDiff_const.mul (((hq i).contDiff_slice hTmem).sub contDiff_const)
  have hPper : Periodic2 (fun z => partialSum a qt j T z) := by
    intro x y
    unfold partialSum
    exact ⟨by simp only [((hq _).periodic T hTmem x y).1],
      by simp only [((hq _).periodic T hTmem x y).2]⟩
  refine hC _ v A (hψ.smooth.mul hPsm) (fun x y => ?_) ?_ (fun z h1 h2 => ?_) hv
  · exact ⟨by simp only [(hψ.periodic x y).1, (hPper x y).1],
      by simp only [(hψ.periodic x y).2, (hPper x y).2]⟩
  · obtain ⟨ρ, hρ, hz⟩ := hψ.zero_near
    exact ⟨ρ, hρ, fun z h1 h2 => by simp only [hz z h1 h2, zero_mul]⟩
  · rw [abs_mul]
    have h0 : 0 ≤ |partialSum a qt j T z| := abs_nonneg _
    have hψ1 : |ψ z| ≤ 1 := abs_le.mpr ⟨by linarith [(hψ.range z).1], (hψ.range z).2⟩
    calc |ψ z| * |partialSum a qt j T z| ≤ 1 * |partialSum a qt j T z| :=
          mul_le_mul_of_nonneg_right hψ1 h0
      _ = |partialSum a qt j T z| := one_mul _
      _ ≤ A * (z.1 ^ 2 + z.2 ^ 2) := hA j z h1 h2

end SQG
