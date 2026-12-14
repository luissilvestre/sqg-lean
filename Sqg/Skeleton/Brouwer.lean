/-
Brouwer's fixed point theorem. It is not in Mathlib. It is used for the
Schauder–Tychonoff theorem, which is used in Section 5.3 of `sqg.tex`.

The proof is by the Milnor–Rogers volume argument (`Sqg/Brouwer/NoRetraction.lean`,
`Sqg/Brouwer/SmoothBall.lean`), followed here by smooth approximation and reduction of a general
compact convex set to the unit ball via the nearest-point projection.
-/
import Sqg.Brouwer.SmoothBall

open Set Metric

namespace SQG

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous map of a finite-dimensional inner product space into its closed unit ball
has a fixed point. -/
theorem continuous_brouwer_unit_ball (f : E → E) (hf : Continuous f)
    (hmaps : ∀ x : E, ‖f x‖ ≤ 1) : ∃ x : E, f x = x := by
  by_contra hne
  push Not at hne
  have hcpt : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hnonempty : (closedBall (0 : E) 1).Nonempty := ⟨0, by simp⟩
  have hcont : Continuous fun x : E => ‖f x - x‖ := (hf.sub continuous_id).norm
  obtain ⟨x₀, -, hmin⟩ := hcpt.exists_isMinOn hnonempty hcont.continuousOn
  set ε : ℝ := ‖f x₀ - x₀‖ with hεdef
  have hε : 0 < ε := norm_pos_iff.mpr (sub_ne_zero.mpr (hne x₀))
  obtain ⟨p, hp, hpf, -⟩ := hf.exists_contDiff_approx (n := 1) (ε := fun _ => ε / 3)
    continuous_const (fun _ => by positivity)
  have hp1 : ContDiff ℝ 1 p := by exact_mod_cast hp
  have hpnorm : ∀ x, ‖p x‖ ≤ 1 + ε / 3 := by
    intro x
    have h1 : ‖p x - f x‖ < ε / 3 := by simpa [dist_eq_norm] using hpf x
    have h2 : ‖p x‖ ≤ ‖p x - f x‖ + ‖f x‖ := by
      simpa using norm_add_le (p x - f x) (f x)
    linarith [hmaps x]
  set c : ℝ := (1 + ε / 3)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hc1 : c * (1 + ε / 3) = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨x, hx, hqx⟩ := smooth_brouwer_unit_ball (fun x => c • p x) (contDiff_const.smul hp1)
    (fun x _ => by
      rw [norm_smul, Real.norm_of_nonneg hcpos.le]
      calc c * ‖p x‖ ≤ c * (1 + ε / 3) := mul_le_mul_of_nonneg_left (hpnorm x) hcpos.le
        _ = 1 := hc1)
  have hxmin : ε ≤ ‖f x - x‖ := hmin (mem_closedBall_zero_iff.mpr hx)
  have h1 : ‖p x - f x‖ < ε / 3 := by simpa [dist_eq_norm] using hpf x
  have h2 : ‖p x - c • p x‖ ≤ ε / 3 := by
    have : p x - c • p x = (1 - c) • p x := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (by nlinarith)]
    calc (1 - c) * ‖p x‖ ≤ (1 - c) * (1 + ε / 3) :=
          mul_le_mul_of_nonneg_left (hpnorm x) (by nlinarith)
      _ = ε / 3 := by linarith
  have h3 : ‖f x - x‖ ≤ ‖p x - f x‖ + ‖p x - c • p x‖ := by
    have hx' : f x - x = -(p x - f x) + (p x - c • p x) := by
      have hqx' : c • p x = x := hqx
      rw [hqx']; abel
    rw [hx']
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

omit [FiniteDimensional ℝ E] in
/-- The nearest-point projection onto a nonempty compact convex set: a continuous retraction. -/
theorem exists_continuous_retraction {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) :
    ∃ π : E → E, Continuous π ∧ (∀ x, π x ∈ K) ∧ ∀ x ∈ K, π x = x := by
  have hex : ∀ u : E, ∃ v ∈ K, ∀ w ∈ K, inner ℝ (u - v) (w - v) ≤ 0 := by
    intro u
    obtain ⟨v, hv, hv'⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv u
    exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hv'⟩
  choose π hπK hπ using hex
  refine ⟨π, ?_, hπK, ?_⟩
  · have hlip : LipschitzWith 1 π := by
      refine LipschitzWith.mk_one fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have h1 := hπ x (π y) (hπK y)
      have h2 := hπ y (π x) (hπK x)
      have hkey : inner ℝ (π x - π y) (π x - π y) ≤ inner ℝ (x - y) (π x - π y) := by
        have : inner ℝ (x - y) (π x - π y) - inner ℝ (π x - π y) (π x - π y)
            = -inner ℝ (x - π x) (π y - π x) - inner ℝ (y - π y) (π x - π y) := by
          simp only [inner_sub_left, inner_sub_right]; ring
        linarith
      have hcs : inner ℝ (x - y) (π x - π y) ≤ ‖x - y‖ * ‖π x - π y‖ := real_inner_le_norm _ _
      rw [real_inner_self_eq_norm_sq] at hkey
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖π x - π y‖ := lt_of_le_of_lt (norm_nonneg _) hlt
      nlinarith
    exact hlip.continuous
  · intro x hx
    have h := hπ x x hx
    rw [real_inner_self_eq_norm_sq] at h
    have h0 : ‖x - π x‖ = 0 := by nlinarith [norm_nonneg (x - π x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Brouwer's fixed point theorem in a finite-dimensional real inner product space. -/
theorem brouwer_of_compact_convex {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) {f : E → E} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨π, hπc, hπK, hπid⟩ := exists_continuous_retraction hK hconv hne
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  have hRne : R ≠ 0 := hR.ne'
  have hFc : Continuous fun x : E => R⁻¹ • f (π (R • x)) :=
    continuous_const.smul
      (hf.comp_continuous (hπc.comp (continuous_const.smul continuous_id)) fun x => hπK _)
  obtain ⟨x, hx⟩ := continuous_brouwer_unit_ball (fun x : E => R⁻¹ • f (π (R • x))) hFc
    (fun x => by
      have hmem : f (π (R • x)) ∈ closedBall (0 : E) R := hKR (hmaps (hπK _))
      rw [mem_closedBall_zero_iff] at hmem
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      calc R⁻¹ * ‖f (π (R • x))‖ ≤ R⁻¹ * R :=
            mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hRne)
  have hy : f (π (R • x)) = R • x := by
    have := congrArg (fun z => R • z) hx
    simpa [smul_smul, hRne] using this
  have hyK : R • x ∈ K := hy ▸ hmaps (hπK _)
  refine ⟨R • x, hyK, ?_⟩
  rw [hπid _ hyK] at hy
  exact hy

end Brouwer

/-- **Brouwer's fixed point theorem** for compact convex sets in finite dimension. -/
theorem brouwer_fixed_point {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) (hmaps : MapsTo f K K) : ∃ x ∈ K, f x = x :=
  Brouwer.brouwer_of_compact_convex hK hconv hne hf hmaps

end SQG
