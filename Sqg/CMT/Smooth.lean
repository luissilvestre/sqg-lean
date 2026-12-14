/-
Category B1a support (`sqg.tex` §5.1, CMT local existence): joint smoothness in `(t, x)` of a
solution of SQG whose space derivatives are jointly continuous and satisfy the equation.

Bootstrap through the equation `∂ₜθ = -u · ∇θ`: if every space derivative `∂^w θ` is `C^k` in
`(t, x)` (and so is every `∂^w u`, `u = ∇^⊥(-Δ)^{-1/2}θ`), then `∂ₜ ∂^w θ = -∂^w (u · ∇θ)` and
`∂_b ∂^w θ = ∂^{b :: w} θ` are `C^k`, so `∂^w θ` is `C^{k+1}`; the velocity inherits `C^{k+1}`
from the convolution formula of `Sqg/Torus/Existence.lean`.

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Skeleton.SolutionDefs
import Sqg.WellPosed.Time
import Sqg.Torus.Existence

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Metric Filter Topology
open scoped ContDiff ComplexConjugate Pointwise

noncomputable section

namespace SQG.CMT

/-! ### Part 1: Finite-order parametric integral & convolution regularity -/

private lemma continuousOn_fderivWithin_iteratedFDerivWithin_nat
    {P H Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace Y]
    {s : Set P} {K : Set Y} {F : P → Y → H} {k : ℕ}
    (hc : ∀ m ≤ k, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K))
    {m : ℕ} (hm : m < k) :
    ContinuousOn (Function.uncurry fun (q : P) (y : Y) =>
      fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s q) (s ×ˢ K) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => P) H).continuous.comp_continuousOn
    (hc (m + 1) hm)

private lemma hasFDerivWithinAt_setIntegral_iteratedFDerivWithin_nat
    {P H Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {s : Set P} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    {K : Set Y} (hK : IsCompact K) {F : P → Y → H} {k : ℕ}
    (hF : ∀ y ∈ K, ContDiffOn ℝ k (fun p => F p y) s)
    (hc : ∀ m ≤ k, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K))
    {m : ℕ} (hm : m < k) {p : P} (hp : p ∈ s) :
    HasFDerivWithinAt (fun p => ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ)
      (∫ y in K, fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p ∂μ) s p := by
  refine hasFDerivWithinAt_setIntegral (μ := μ) hs hK
    (Φ := fun p y => iteratedFDerivWithin ℝ m (fun p => F p y) s p)
    (Φ' := fun q y => fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s q)
    (hc m hm.le) (fun q hq y hy => ?_)
    (continuousOn_fderivWithin_iteratedFDerivWithin_nat hc hm) hp
  exact ((hF y hy).differentiableOn_iteratedFDerivWithin
    (by exact_mod_cast hm) hsu q hq).hasFDerivWithinAt

private lemma iteratedFDerivWithin_setIntegral_nat
    {P H Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {s : Set P} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    {K : Set Y} (hK : IsCompact K) {F : P → Y → H} {k : ℕ}
    (hF : ∀ y ∈ K, ContDiffOn ℝ k (fun p => F p y) s)
    (hc : ∀ m ≤ k, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K))
    {m : ℕ} (hm : m ≤ k) {p : P} (hp : p ∈ s) :
    iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s p =
      ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ := by
  induction m generalizing p with
  | zero =>
    ext v
    rw [iteratedFDerivWithin_zero_apply, ContinuousMultilinearMap.integral_apply
      (integrableOn_slice hK
        (Φ := fun p y => iteratedFDerivWithin ℝ 0 (fun p => F p y) s p) (hc 0 (Nat.zero_le k)) hp)]
    simp only [iteratedFDerivWithin_zero_apply]
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    have hc' := continuousOn_fderivWithin_iteratedFDerivWithin_nat hc hm_lt
    have h1 : fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s) s p =
        ∫ y in K, fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p ∂μ := by
      rw [fderivWithin_congr (fun q hq => ih hm_lt.le hq) (ih hm_lt.le hp)]
      exact (hasFDerivWithinAt_setIntegral_iteratedFDerivWithin_nat hs hsu hK hF hc hm_lt
        hp).fderivWithin (hsu p hp)
    have hi1 : IntegrableOn
        (fun y => fderivWithin ℝ (iteratedFDerivWithin ℝ m (fun p => F p y) s) s p) K μ :=
      integrableOn_slice hK hc' hp
    have hi2 : IntegrableOn
        (fun y => iteratedFDerivWithin ℝ (m + 1) (fun p => F p y) s p) K μ :=
      integrableOn_slice hK
        (Φ := fun p y => iteratedFDerivWithin ℝ (m + 1) (fun p => F p y) s p) (hc (m + 1) hm) hp
    ext v
    rw [iteratedFDerivWithin_succ_apply_left, h1, ContinuousLinearMap.integral_apply hi1,
      ContinuousMultilinearMap.integral_apply (hi1.apply_continuousLinearMap _),
      ContinuousMultilinearMap.integral_apply hi2]
    rfl

/-- Finite-order (`C^k`) smoothness of a parametric integral over a compact set. -/
theorem contDiffOn_setIntegral_nat
    {P H Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {s : Set P} (hs : Convex ℝ s) (hsu : UniqueDiffOn ℝ s)
    {K : Set Y} (hK : IsCompact K) {F : P → Y → H} {k : ℕ}
    (hF : ∀ y ∈ K, ContDiffOn ℝ k (fun p => F p y) s)
    (hc : ∀ m ≤ k, ContinuousOn
      (fun q : P × Y => iteratedFDerivWithin ℝ m (fun p => F p q.2) s q.1) (s ×ˢ K)) :
    ContDiffOn ℝ k (fun p => ∫ y in K, F p y ∂μ) s := by
  have hform : ∀ m ≤ k, ∀ p ∈ s,
      iteratedFDerivWithin ℝ m (fun p => ∫ y in K, F p y ∂μ) s p =
        ∫ y in K, iteratedFDerivWithin ℝ m (fun p => F p y) s p ∂μ :=
    fun m hm p hp => iteratedFDerivWithin_setIntegral_nat hs hsu hK hF hc hm hp
  refine contDiffOn_of_continuousOn_differentiableOn (n := (k : ℕ∞)) (fun m hm => ?_)
    (fun m hm => ?_)
  · have hmk : m ≤ k := by exact_mod_cast hm
    exact (continuousOn_setIntegral hK
      (Φ := fun p y => iteratedFDerivWithin ℝ m (fun p => F p y) s p) (hc m hmk)).congr
      (hform m hmk)
  · have hmk : m < k := by exact_mod_cast hm
    intro p hp
    exact ((hasFDerivWithinAt_setIntegral_iteratedFDerivWithin_nat hs hsu hK hF hc hmk hp).congr
      (fun q hq => hform m hmk.le q hq) (hform m hmk.le p hp)).differentiableWithinAt

/-- Finite-order (`C^k`) smoothness of a convolution family on `S ×ˢ univ`. -/
lemma contDiffOn_conv_family_nat {S : Set ℝ} (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    {k : ℕ} {κ : ℝ × ℝ → ℂ} (hκ : Continuous κ) {G : ℝ × (ℝ × ℝ) → ℂ}
    (hG : ContDiffOn ℝ k G (S ×ˢ univ)) :
    ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => ∫ z in Q, κ z * G (p.1, p.2 + z))
      (S ×ˢ univ) := by
  set s : Set (ℝ × (ℝ × ℝ)) := S ×ˢ univ with hsdef
  have hs : Convex ℝ s := hS.prod convex_univ
  have hsu : UniqueDiffOn ℝ s := hSu.prod uniqueDiffOn_univ
  have htr : ∀ z : ℝ × ℝ, ((0, z) : ℝ × (ℝ × ℝ)) +ᵥ s = s := by
    intro z; ext p; simp [hsdef, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hmaps : ∀ z : ℝ × ℝ, MapsTo (fun p : ℝ × (ℝ × ℝ) => p + (0, z)) s s := by
    intro z p hp; exact ⟨by simpa using hp.1, mem_univ _⟩
  have hGz : ∀ z : ℝ × ℝ, ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => G (p + (0, z))) s :=
    fun z => hG.comp (contDiff_id.add contDiff_const).contDiffOn (hmaps z)
  have hF : ∀ z ∈ Q, ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) s :=
    fun z _ => contDiffOn_const.mul (hGz z)
  have hform : ∀ m ≤ k, ∀ (z : ℝ × ℝ), ∀ p ∈ s,
      iteratedFDerivWithin ℝ m (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) s p =
        κ z • iteratedFDerivWithin ℝ m G s (p + (0, z)) := by
    intro m hm z p hp
    have h1 : (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) =
        κ z • (fun p : ℝ × (ℝ × ℝ) => G (p + (0, z))) := by
      funext p; simp [smul_eq_mul]
    rw [h1, iteratedFDerivWithin_const_smul_apply
      (((hGz z) p hp).of_le (by exact_mod_cast hm)) hsu hp,
      iteratedFDerivWithin_comp_add_right, htr]
  have hc : ∀ m ≤ k, ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      iteratedFDerivWithin ℝ m (fun p : ℝ × (ℝ × ℝ) => κ q.2 * G (p + (0, q.2))) s q.1)
      (s ×ˢ Q) := by
    intro m hm
    have hcont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        κ q.2 • iteratedFDerivWithin ℝ m G s (q.1 + (0, q.2))) (s ×ˢ Q) := by
      refine ((hκ.comp continuous_snd).continuousOn).smul ?_
      refine (hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hsu).comp
        (by fun_prop : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
          q.1 + ((0, q.2) : ℝ × (ℝ × ℝ))).continuousOn ?_
      intro q hq
      exact hmaps q.2 hq.1
    exact hcont.congr (fun q hq => hform m hm q.2 q.1 hq.1)
  have key := contDiffOn_setIntegral_nat (μ := volume) hs hsu isCompact_Q hF hc
  have he : ∀ (p : ℝ × (ℝ × ℝ)) (z : ℝ × ℝ), (p.1, p.2 + z) = p + (0, z) := by
    intro p z; ext <;> simp
  simp_rw [he]
  exact key

/-! ### Part 2: Velocity transfer at finite regularity `C^k` -/

/-- The spatial `(1 - ∂₁²)(1 - ∂₂²) f` operator on a smooth periodic scalar. -/
private def spReg (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  f x - pdw [true, true] f x - pdw [false, false] f x + pdw [false, false, true, true] f x

private lemma spReg_sp {f : ℝ × ℝ → ℝ} (hf : SP f) : SP (spReg f) :=
  ((hf.sub (hf.pdw _)).sub (hf.pdw _)).add (hf.pdw _)

private lemma fourierCoeff_spReg {f : ℝ × ℝ → ℝ} (hf : SP f) (k : ℤ × ℤ) :
    fourierCoeff (fun x => (spReg f x : ℂ)) k =
      (1 + (k.1 : ℂ) ^ 2) * (1 + (k.2 : ℂ) ^ 2) * fourierCoeff (fun x => (f x : ℂ)) k := by
  unfold spReg
  simp only [Complex.ofReal_add, Complex.ofReal_sub]
  have c0 := hf.continuous_ofReal
  have c1 := (hf.pdw [true, true]).continuous_ofReal
  have c2 := (hf.pdw [false, false]).continuous_ofReal
  have c3 := (hf.pdw [false, false, true, true]).continuous_ofReal
  rw [fourierCoeff_add (f := fun x => (f x : ℂ) - (pdw [true, true] f x : ℂ) - (pdw [false, false] f x : ℂ))
      (g := fun x => (pdw [false, false, true, true] f x : ℂ)) ((c0.sub c1).sub c2) c3,
    fourierCoeff_sub (f := fun x => (f x : ℂ) - (pdw [true, true] f x : ℂ))
      (g := fun x => (pdw [false, false] f x : ℂ)) (c0.sub c1) c2,
    fourierCoeff_sub (f := fun x => (f x : ℂ)) (g := fun x => (pdw [true, true] f x : ℂ)) c0 c1,
    fourierCoeff_pdw hf, fourierCoeff_pdw hf, fourierCoeff_pdw hf]
  simp only [kw, kd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Bool.cond_true, Bool.cond_false, mul_one]
  linear_combination (fourierCoeff (fun x => (f x : ℂ)) k) *
    (-(k.1 : ℂ) ^ 2 - (k.2 : ℂ) ^ 2 + (Complex.I ^ 2 - 1) * (k.1 : ℂ) ^ 2 * (k.2 : ℂ) ^ 2) *
    Complex.I_sq

/-- Explicit convolution representation of an SQG velocity component in terms of `spReg f`. -/
private lemma vel_eq_conv_spReg {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : SP f) (hu : IsSQGVelocity f u) :
    (∀ x, (u x).1 = (conv (mult (fun k => -k.2)) (fun y => (spReg f y : ℂ)) x).re) ∧
    (∀ x, (u x).2 = (conv (mult (fun k => k.1)) (fun y => (spReg f y : ℂ)) x).re) := by
  have hG := spReg_sp hf
  have hν1 : ∀ k : ℤ × ℤ, ((-k.2 : ℤ) : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := fun k => by
    push_cast; nlinarith [sq_nonneg (k.1 : ℝ)]
  have hν2 : ∀ k : ℤ × ℤ, ((k.1 : ℤ) : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := fun k => by
    nlinarith [sq_nonneg (k.2 : ℝ)]
  have ha1 := summable_mult hν1
  have ha2 := summable_mult hν2
  have eq_of_fc : ∀ {g₁ g₂ : ℝ × ℝ → ℝ}, Continuous g₁ → Periodic2 g₁ → Continuous g₂ →
      Periodic2 g₂ →
      (∀ k, fourierCoeff (fun x => (g₁ x : ℂ)) k = fourierCoeff (fun x => (g₂ x : ℂ)) k) →
      ∀ x, g₁ x = g₂ x := by
    intro g₁ g₂ hc₁ hp₁ hc₂ hp₂ hfc x
    have hz : (fun y => ((g₁ y : ℂ) - (g₂ y : ℂ))) = 0 :=
      eq_zero_of_fourierCoeff_eq_zero ((Complex.continuous_ofReal.comp hc₁).sub
        (Complex.continuous_ofReal.comp hc₂))
        (fun a b => ⟨by simp only [(hp₁ a b).1, (hp₂ a b).1],
          by simp only [(hp₁ a b).2, (hp₂ a b).2]⟩)
        (fun k => by
          rw [fourierCoeff_sub (f := fun y => (g₁ y : ℂ)) (g := fun y => (g₂ y : ℂ))
            (Complex.continuous_ofReal.comp hc₁) (Complex.continuous_ofReal.comp hc₂), hfc k, sub_self])
    have h0 := congrFun hz x
    simp only [Pi.zero_apply, sub_eq_zero] at h0
    exact Complex.ofReal_injective h0
  constructor
  · refine eq_of_fc (continuous_fst.comp hu.1) (hu.2.1.comp Prod.fst)
      (Complex.continuous_re.comp (continuous_conv ha1 hG.continuous_ofReal hG.per.ofReal))
      ((periodic2_conv ha1 hG.continuous_ofReal hG.per.ofReal).comp Complex.re) (fun k => ?_)
    rw [fourierCoeff_re_conv ha1 (conj_mult (fun k => by simp)) hG.continuous hG.per k,
      fourierCoeff_spReg hf k, mult_mul]
    by_cases hk : k = 0
    · subst hk; simp [hu.2.2.1]
    · rw [(hu.2.2.2.2 k hk).1]; push_cast; rfl
  · refine eq_of_fc (continuous_snd.comp hu.1) (hu.2.1.comp Prod.snd)
      (Complex.continuous_re.comp (continuous_conv ha2 hG.continuous_ofReal hG.per.ofReal))
      ((periodic2_conv ha2 hG.continuous_ofReal hG.per.ofReal).comp Complex.re) (fun k => ?_)
    rw [fourierCoeff_re_conv ha2 (conj_mult (fun k => by simp)) hG.continuous hG.per k,
      fourierCoeff_spReg hf k, mult_mul]
    by_cases hk : k = 0
    · subst hk; simp [hu.2.2.2.1]
    · exact (hu.2.2.2.2 k hk).2

/-- Spatial differentiation commutes with the SQG velocity operator: `∂^w u` is the SQG
velocity of `∂^w θ`. -/
theorem isSQGVelocity_pdw {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hf : SP f) (hu : IsSQGVelocity f u) (w : List Bool) :
    IsSQGVelocity (pdw w f)
      (fun x => (pdw w (fun y => (u y).1) x, pdw w (fun y => (u y).2) x)) := by
  have hv := hu.velOf hf
  have h1 : SP (pdw w (fun y => (u y).1)) := hv.sp1.pdw w
  have h2 : SP (pdw w (fun y => (u y).2)) := hv.sp2.pdw w
  refine ⟨h1.continuous.prodMk h2.continuous,
    fun x y => ⟨Prod.ext (h1.per x y).1 (h2.per x y).1,
      Prod.ext (h1.per x y).2 (h2.per x y).2⟩, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [fourierCoeff_pdw hv.sp1, hu.2.2.1, mul_zero]
  · rw [fourierCoeff_pdw hv.sp2, hu.2.2.2.1, mul_zero]
  · rw [fourierCoeff_pdw hv.sp1, fourierCoeff_pdw hf, (hu.2.2.2.2 k hk).1]; ring
  · rw [fourierCoeff_pdw hv.sp2, fourierCoeff_pdw hf, (hu.2.2.2.2 k hk).2]; ring

/-- Velocity regularity transfer at finite order `k`: if all spatial derivatives of `θ` are
`C^k` on `Icc 0 T ×ˢ univ`, then all spatial derivatives of `u` are `C^k` on `Icc 0 T ×ˢ univ`. -/
private lemma contDiffOn_vel_of_scalar {T : ℝ} (hT : 0 < T) {k : ℕ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsp : ∀ t ∈ Icc 0 T, SP (θ t))
    (hvel : ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t))
    (hθk : ∀ w : List Bool,
      ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => pdw w (θ p.1) p.2) (Icc 0 T ×ˢ univ)) :
    ∀ w : List Bool,
      ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => pdw w (fun y => (u p.1 y).1) p.2) (Icc 0 T ×ˢ univ) ∧
      ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => pdw w (fun y => (u p.1 y).2) p.2) (Icc 0 T ×ˢ univ) := by
  intro w
  set G : ℝ × (ℝ × ℝ) → ℝ := fun p => spReg (pdw w (θ p.1)) p.2 with hGdef
  have hG_cd : ContDiffOn ℝ k G (Icc 0 T ×ˢ univ) := by
    have heq : G = fun p => pdw w (θ p.1) p.2 - pdw ([true, true] ++ w) (θ p.1) p.2 -
        pdw ([false, false] ++ w) (θ p.1) p.2 +
        pdw ([false, false, true, true] ++ w) (θ p.1) p.2 := by
      funext p; simp only [hGdef, spReg, pdw_append]
    rw [heq]
    exact (((hθk w).sub (hθk _)).sub (hθk _)).add (hθk _)
  have hGc : ContDiffOn ℝ k (fun p => (G p : ℂ)) (Icc 0 T ×ˢ univ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hG_cd
  have hν1 : ∀ m : ℤ × ℤ, ((-m.2 : ℤ) : ℝ) ^ 2 ≤ (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := fun m => by
    push_cast; nlinarith [sq_nonneg (m.1 : ℝ)]
  have hν2 : ∀ m : ℤ × ℤ, ((m.1 : ℤ) : ℝ) ^ 2 ≤ (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := fun m => by
    nlinarith [sq_nonneg (m.2 : ℝ)]
  have ha1 := summable_mult hν1
  have ha2 := summable_mult hν2
  have hS : Convex ℝ (Icc (0 : ℝ) T) := convex_Icc 0 T
  have hSu := uniqueDiffOn_Icc hT
  have hconv1 : ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) =>
      (conv (mult (fun m => -m.2)) (fun y => (G (p.1, y) : ℂ)) p.2).re) (Icc 0 T ×ˢ univ) := by
    have h1 := contDiffOn_conv_family_nat hS hSu (continuous_ker ha1) hGc
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul h1)
  have hconv2 : ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) =>
      (conv (mult (fun m => m.1)) (fun y => (G (p.1, y) : ℂ)) p.2).re) (Icc 0 T ×ˢ univ) := by
    have h1 := contDiffOn_conv_family_nat hS hSu (continuous_ker ha2) hGc
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul h1)
  constructor
  · refine hconv1.congr fun p hp => ?_
    have hv := isSQGVelocity_pdw (hsp p.1 hp.1) (hvel p.1 hp.1) w
    exact (vel_eq_conv_spReg ((hsp p.1 hp.1).pdw w) hv).1 p.2
  · refine hconv2.congr fun p hp => ?_
    have hv := isSQGVelocity_pdw (hsp p.1 hp.1) (hvel p.1 hp.1) w
    exact (vel_eq_conv_spReg ((hsp p.1 hp.1).pdw w) hv).2 p.2

/-! ### Part 3: Endpoint derivative extension & `C^k` partials ⇒ `C^{k+1}` -/

/-- Extend a derivative on `Ioo 0 T` with continuous extension `g` on `Icc 0 T` to
`HasDerivWithinAt` on `Icc 0 T` (including endpoints `0` and `T`). -/
private lemma hasDerivWithinAt_Icc_of_Ioo {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t := by
  intro t ht
  by_cases hlo : 0 < t
  · by_cases hhi : t < T
    · exact (hd t ⟨hlo, hhi⟩).hasDerivWithinAt
    · have htT : t = T := le_antisymm ht.2 (not_lt.mp hhi)
      subst t
      rw [hasDerivWithinAt_iff_tendsto_slope]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcg : ContinuousWithinAt g (Icc 0 T) T := hg T ⟨hT.le, le_rfl⟩
      obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.mp
        (hcg.eventually (Metric.ball_mem_nhds (g T) hε))
      refine Filter.eventually_of_mem (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩) ?_
      intro s hs
      have hsI : s ∈ Icc 0 T := hs.2.1
      have hs_ne : s ≠ T := hs.2.2
      have hs_lt : s < T := lt_of_le_of_ne hsI.2 hs_ne
      have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hsI.1
      have hsubo : Ioo s T ⊆ Ioo 0 T := fun r hr => ⟨lt_of_le_of_lt hsI.1 hr.1, hr.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hs_lt (hf.mono hsub)
        (fun r hr => hd r (hsubo hr))
      have hslope' : slope f T s = g c := by
        rw [slope_def_field, ← neg_sub T s, ← neg_sub (f T) (f s), neg_div_neg_eq, ← hslope]
      rw [hslope']
      have hc_ball : c ∈ ball T δ ∩ Icc 0 T := by
        refine ⟨?_, ⟨hsI.1.trans hc.1.le, hc.2.le⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
        have hs_ball : |s - T| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs.1
        rw [abs_of_neg (sub_neg.mpr hs_lt)] at hs_ball
        linarith [hc.1]
      exact hδg hc_ball
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hlo) ht.1
    subst ht0
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcg : ContinuousWithinAt g (Icc 0 T) 0 := hg 0 ⟨le_rfl, hT.le⟩
    obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcg.eventually (Metric.ball_mem_nhds (g 0) hε))
    refine Filter.eventually_of_mem (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩) ?_
    intro s hs
    have hsI : s ∈ Icc 0 T := hs.2.1
    have hs_ne : s ≠ 0 := hs.2.2
    have hs_pos : 0 < s := lt_of_le_of_ne hsI.1 hs_ne.symm
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hsI.2
    have hsubo : Ioo 0 s ⊆ Ioo 0 T := fun r hr => ⟨hr.1, lt_of_lt_of_le hr.2 hsI.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hs_pos (hf.mono hsub)
      (fun r hr => hd r (hsubo hr))
    have hslope' : slope f 0 s = g c := by
      rw [slope_def_field]; exact hslope.symm
    rw [hslope']
    have hc_ball : c ∈ ball 0 δ ∩ Icc 0 T := by
      refine ⟨?_, ⟨hc.1.le, hc.2.le.trans hsI.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      have hs_ball : |s - 0| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs.1
      rw [sub_zero, abs_of_pos hs_pos] at hs_ball
      linarith [hc.2]
    exact hδg hc_ball

/-- Joint `C^{k+1}` regularity on `Icc 0 T ×ˢ univ` from `C^k` partial derivatives in time and
both spatial directions. -/
private lemma contDiffOn_succ_of_partials {T : ℝ} (hT : 0 < T) {k : ℕ}
    {f ft fx fy : ℝ × (ℝ × ℝ) → ℝ}
    (hft : ContDiffOn ℝ k ft (Icc 0 T ×ˢ univ))
    (hfx : ContDiffOn ℝ k fx (Icc 0 T ×ˢ univ))
    (hfy : ContDiffOn ℝ k fy (Icc 0 T ×ˢ univ))
    (hdt : ∀ t ∈ Icc 0 T, ∀ x : ℝ × ℝ,
      HasDerivWithinAt (fun τ => f (τ, x)) (ft (t, x)) (Icc 0 T) t)
    (hdx : ∀ t ∈ Icc 0 T, ∀ x : ℝ × ℝ,
      HasFDerivAt (fun y => f (t, y))
        (fx (t, x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          fy (t, x) • ContinuousLinearMap.snd ℝ ℝ ℝ) x) :
    ContDiffOn ℝ (k + 1 : ℕ) f (Icc 0 T ×ˢ univ) := by
  set s : Set (ℝ × (ℝ × ℝ)) := Icc 0 T ×ˢ univ with hsdef
  have hsu : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let e_t : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let e_x : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let e_y : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) := fun p =>
    ft p • e_t + fx p • e_x + fy p • e_y
  have hL_cd : ContDiffOn ℝ k L s :=
    ((hft.smul contDiffOn_const).add (hfx.smul contDiffOn_const)).add
      (hfy.smul contDiffOn_const)
  have hfd : ∀ p₀ ∈ s, HasFDerivWithinAt f (L p₀) s p₀ := by
    rintro ⟨t₀, x₀⟩ hp₀
    have ht₀ : t₀ ∈ Icc 0 T := hp₀.1
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have hct := hft.continuousOn (t₀, x₀) hp₀
    have hcx := hfx.continuousOn (t₀, x₀) hp₀
    have hcy := hfy.continuousOn (t₀, x₀) hp₀
    obtain ⟨δt, hδt, hBt⟩ := Metric.mem_nhdsWithin_iff.mp
      (hct.eventually (Metric.ball_mem_nhds _ hε3))
    obtain ⟨δx, hδx, hBx⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcx.eventually (Metric.ball_mem_nhds _ hε3))
    obtain ⟨δy, hδy, hBy⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcy.eventually (Metric.ball_mem_nhds _ hε3))
    set δ := min δt (min δx δy)
    have hδ : 0 < δ := lt_min hδt (lt_min hδx hδy)
    refine Filter.eventually_of_mem
      (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩) ?_
    rintro ⟨t, x⟩ ⟨hp_ball, hp_s⟩
    have ht : t ∈ Icc 0 T := hp_s.1
    have hdist : ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    have hdt_norm : |t - t₀| ≤ ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ :=
      norm_fst_le (((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀))
    have hdx_norm : ‖x - x₀‖ ≤ ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ :=
      norm_snd_le (((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀))
    -- 1. Time increment via convex MVT on `Icc (min t₀ t) (max t₀ t)`
    have h1 : |f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀)| ≤ (ε / 3) * |t - t₀| := by
      let φ : ℝ → ℝ := fun τ => f (τ, x) - ft (t₀, x₀) * τ
      have hφ_eq : f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀) = φ t - φ t₀ := by
        dsimp [φ]; ring
      rw [hφ_eq, ← Real.norm_eq_abs]
      have hseg : Convex ℝ (Icc (min t₀ t) (max t₀ t)) := convex_Icc _ _
      have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Icc 0 T := by
        intro τ hτ
        exact ⟨le_trans (le_min ht₀.1 ht.1) hτ.1, le_trans hτ.2 (max_le ht₀.2 ht.2)⟩
      have key := hseg.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun τ => ft (τ, x) - ft (t₀, x₀))
        (fun τ hτ => ((hdt τ (hsub hτ) x).mono hsub).sub
          (((hasDerivAt_id τ).const_mul (ft (t₀, x₀))).hasDerivWithinAt.congr_deriv (by ring)))
        (fun τ hτ => by
          rw [Real.norm_eq_abs]
          have hτ_ball : (τ, x) ∈ ball (t₀, x₀) δt ∩ s := by
            refine ⟨?_, ⟨hsub hτ, mem_univ _⟩⟩
            rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
            have hτ1 : |τ - t₀| ≤ |t - t₀| := by
              rw [abs_le]
              rcases le_total t₀ t with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hτ
                rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                exact ⟨by linarith [hτ.1, hle], by linarith [hτ.2]⟩
              · rw [min_eq_right hle, max_eq_left hle] at hτ
                rw [abs_of_nonpos (sub_nonpos.mpr hle)]
                exact ⟨by linarith [hτ.1], by linarith [hτ.2, hle]⟩
            exact max_lt (lt_of_le_of_lt (hτ1.trans hdt_norm)
              (lt_of_lt_of_le hdist (min_le_left _ _)))
              (lt_of_le_of_lt hdx_norm (lt_of_lt_of_le hdist (min_le_left _ _)))
          exact (by simpa [Metric.mem_ball, Real.dist_eq] using hBt hτ_ball :
            |ft (τ, x) - ft (t₀, x₀)| < ε / 3).le)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      simpa [Real.norm_eq_abs] using key
    -- 2. Space increment via convex MVT on `closedBall x₀ ‖x - x₀‖`
    have h2 : |f (t₀, x) - f (t₀, x₀) -
        (fx (t₀, x₀) * (x.1 - x₀.1) + fy (t₀, x₀) * (x.2 - x₀.2))| ≤
        (2 * ε / 3) * ‖x - x₀‖ := by
      let Lx₀ : ℝ × ℝ →L[ℝ] ℝ := fx (t₀, x₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        fy (t₀, x₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
      let ψ : ℝ × ℝ → ℝ := fun y => f (t₀, y) - Lx₀ y
      have hψ_eq : f (t₀, x) - f (t₀, x₀) -
          (fx (t₀, x₀) * (x.1 - x₀.1) + fy (t₀, x₀) * (x.2 - x₀.2)) = ψ x - ψ x₀ := by
        simp only [ψ, Lx₀]; simp; ring
      rw [hψ_eq, ← Real.norm_eq_abs]
      have key := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le
        (f := ψ) (C := 2 * ε / 3) (x := x₀) (y := x)
        (fun y _ => ((hdx t₀ ht₀ y).sub Lx₀.hasFDerivAt).differentiableAt)
        (fun y hy => by
          have hdy : fderiv ℝ ψ y = (fx (t₀, y) - fx (t₀, x₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (fy (t₀, y) - fy (t₀, x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
            have hd1 : HasFDerivAt ψ
                ((fx (t₀, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                  fy (t₀, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) - Lx₀) y :=
              (hdx t₀ ht₀ y).sub Lx₀.hasFDerivAt
            rw [hd1.fderiv]
            refine ContinuousLinearMap.ext fun v => ?_
            simp [Lx₀]; ring
          rw [hdy]
          have hy_dist : ‖y - x₀‖ < min δx δy := by
            have hy1 : ‖y - x₀‖ ≤ ‖x - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
            exact lt_of_le_of_lt (hy1.trans hdx_norm) (lt_of_lt_of_le hdist (min_le_right _ _))
          have hyx : |fx (t₀, y) - fx (t₀, x₀)| < ε / 3 := by
            have hm : (t₀, y) ∈ ball (t₀, x₀) δx ∩ s := by
              refine ⟨?_, ⟨ht₀, mem_univ _⟩⟩
              rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
              simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
              exact max_lt hδx (lt_of_lt_of_le hy_dist (min_le_left _ _))
            simpa [Metric.mem_ball, Real.dist_eq] using hBx hm
          have hyy : |fy (t₀, y) - fy (t₀, x₀)| < ε / 3 := by
            have hm : (t₀, y) ∈ ball (t₀, x₀) δy ∩ s := by
              refine ⟨?_, ⟨ht₀, mem_univ _⟩⟩
              rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
              simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
              exact max_lt hδy (lt_of_lt_of_le hy_dist (min_le_right _ _))
            simpa [Metric.mem_ball, Real.dist_eq] using hBy hm
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          simp only [Real.norm_eq_abs]; simp
          calc |(fx (t₀, y) - fx (t₀, x₀)) * v.1 + (fy (t₀, y) - fy (t₀, x₀)) * v.2|
              ≤ |(fx (t₀, y) - fx (t₀, x₀)) * v.1| + |(fy (t₀, y) - fy (t₀, x₀)) * v.2| :=
                abs_add_le _ _
            _ = |fx (t₀, y) - fx (t₀, x₀)| * |v.1| + |fy (t₀, y) - fy (t₀, x₀)| * |v.2| := by
                rw [abs_mul, abs_mul]
            _ ≤ (ε / 3) * ‖v‖ + (ε / 3) * ‖v‖ := add_le_add
                (mul_le_mul hyx.le (norm_fst_le v) (abs_nonneg _) hε3.le)
                (mul_le_mul hyy.le (norm_snd_le v) (abs_nonneg _) hε3.le)
            _ = (2 * ε / 3) * ‖v‖ := by ring)
        (Metric.mem_closedBall_self (norm_nonneg _))
        (by simp [Metric.mem_closedBall, dist_eq_norm])
      simpa [Real.norm_eq_abs] using key
    -- 3. Combine the two increments
    have hsplit : f (t, x) - f (t₀, x₀) - L (t₀, x₀) ((t, x) - (t₀, x₀)) =
        (f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀)) +
        (f (t₀, x) - f (t₀, x₀) -
          (fx (t₀, x₀) * (x.1 - x₀.1) + fy (t₀, x₀) * (x.2 - x₀.2))) := by
      simp [L, e_t, e_x, e_y]; ring
    rw [Real.norm_eq_abs, hsplit]
    calc |(f (t, x) - f (t₀, x) - ft (t₀, x₀) * (t - t₀)) +
            (f (t₀, x) - f (t₀, x₀) -
              (fx (t₀, x₀) * (x.1 - x₀.1) + fy (t₀, x₀) * (x.2 - x₀.2)))|
        ≤ (ε / 3) * |t - t₀| + (2 * ε / 3) * ‖x - x₀‖ := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (ε / 3) * ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ +
            (2 * ε / 3) * ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ := add_le_add
          (mul_le_mul_of_nonneg_left hdt_norm hε3.le)
          (mul_le_mul_of_nonneg_left hdx_norm (by positivity))
      _ = ε * ‖((t, x) : ℝ × (ℝ × ℝ)) - (t₀, x₀)‖ := by ring
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hsu]
  refine ⟨fun p hp => (hfd p hp).differentiableWithinAt, ?_, ?_⟩
  · simp
  · exact hL_cd.congr fun p hp => (hfd p hp).fderivWithin (hsu p hp)

/-! ### Part 4: Main theorem `contDiffOn_of_eqn` -/

/-- **Joint smoothness from the equation.** Let `θ` be smooth and periodic in space at every
time of `[0, T]`, with every space derivative `∂^w θ` jointly continuous on `[0, T] × ℝ²`, let
`u t` be the SQG velocity of `θ t`, and suppose that every space derivative satisfies the
differentiated equation `∂ₜ ∂^w θ = -∂^w (u · ∇θ)` on `(0, T)`. Then `θ` is `C^∞` on
`[0, T] × ℝ²`. -/
theorem contDiffOn_of_eqn {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsm : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (θ t))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (θ t))
    (hcont : ∀ w : List Bool,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => pdw w (θ p.1) p.2) (Icc 0 T ×ˢ univ))
    (hvel : ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t))
    (heqn : ∀ w : List Bool, ∀ t ∈ Ioo 0 T, ∀ x : ℝ × ℝ,
      HasDerivAt (fun s => pdw w (θ s) x)
        (-pdw w (fun y => fderiv ℝ (θ t) y (u t y)) x) t) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hsp : ∀ t ∈ Icc 0 T, SP (θ t) := fun t ht => ⟨hsm t ht, hper t ht⟩
  have hmain : ∀ k : ℕ, ∀ w : List Bool,
      ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) => pdw w (θ p.1) p.2) (Icc 0 T ×ˢ univ) := by
    intro k
    induction k with
    | zero =>
      intro w
      exact contDiffOn_zero.mpr (hcont w)
    | succ k ih =>
      have hu_cd := contDiffOn_vel_of_scalar hT hsp hvel ih
      intro w
      -- Express `rhs (t, x) = -pdw w (u·∇θ) x` as a finite Leibniz sum of `C^k` functions!
      let rhs : ℝ × (ℝ × ℝ) → ℝ := fun p =>
        -(((splits w).map fun q =>
            pdw q.1 (fun y => (u p.1 y).1) p.2 * pdw (q.2 ++ [true]) (θ p.1) p.2).sum +
          ((splits w).map fun q =>
            pdw q.1 (fun y => (u p.1 y).2) p.2 * pdw (q.2 ++ [false]) (θ p.1) p.2).sum)
      have hrhs_eq : ∀ t ∈ Icc 0 T, ∀ x : ℝ × ℝ,
          -pdw w (fun y => fderiv ℝ (θ t) y (u t y)) x = rhs (t, x) := by
        intro t ht x
        have hθt := hsp t ht
        have hvt := (hvel t ht).velOf hθt
        have hadv : (fun y => fderiv ℝ (θ t) y (u t y)) =
            fun y => (u t y).1 * pd true (θ t) y + (u t y).2 * pd false (θ t) y := by
          funext y
          have hv : u t y = (u t y).1 • dir true + (u t y).2 • dir false := by ext <;> simp [dir]
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
        rw [hadv, pdw_add (hvt.sp1.mul (hθt.pd true)) (hvt.sp2.mul (hθt.pd false)),
          pdw_mul hvt.sp1 (hθt.pd true), pdw_mul hvt.sp2 (hθt.pd false)]
        dsimp only [rhs]
        congr 1; congr 1
        · congr 1; refine List.map_congr_left fun q _ => ?_
          rw [pdw_append]; rfl
        · congr 1; refine List.map_congr_left fun q _ => ?_
          rw [pdw_append]; rfl
      have hlist_cd : ∀ (l : List (List Bool × List Bool)) (b : Bool),
          ContDiffOn ℝ k (fun p : ℝ × (ℝ × ℝ) =>
            (l.map fun q => (if b then pdw q.1 (fun y => (u p.1 y).1) p.2
              else pdw q.1 (fun y => (u p.1 y).2) p.2) * pdw (q.2 ++ [b]) (θ p.1) p.2).sum)
            (Icc 0 T ×ˢ univ) := by
        intro l b
        induction l with
        | nil => simpa using contDiffOn_const
        | cons q l ihl =>
          simp only [List.map_cons, List.sum_cons]
          refine (ContDiffOn.mul ?_ (ih (q.2 ++ [b]))).add ihl
          cases b
          · simpa using (hu_cd q.1).2
          · simpa using (hu_cd q.1).1
      have hrhs_cd : ContDiffOn ℝ k rhs (Icc 0 T ×ˢ univ) := by
        have h1 := hlist_cd (splits w) true
        have h2 := hlist_cd (splits w) false
        simp only [ite_true] at h1
        simp only [Bool.false_eq_true, ite_false] at h2
        exact (h1.add h2).neg
      have hdt : ∀ t ∈ Icc 0 T, ∀ x : ℝ × ℝ,
          HasDerivWithinAt (fun τ => pdw w (θ τ) x) (rhs (t, x)) (Icc 0 T) t := by
        intro t ht x
        have hfx_c : ContinuousOn (fun τ => pdw w (θ τ) x) (Icc 0 T) :=
          (hcont w).comp (continuous_id.prodMk continuous_const).continuousOn
            (fun τ hτ => ⟨hτ, mem_univ _⟩)
        have hgx_c : ContinuousOn (fun τ => rhs (τ, x)) (Icc 0 T) :=
          hrhs_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun τ hτ => ⟨hτ, mem_univ _⟩)
        refine hasDerivWithinAt_Icc_of_Ioo hT hfx_c hgx_c (fun τ hτ => ?_) t ht
        rw [← hrhs_eq τ (Ioo_subset_Icc_self hτ) x]
        exact heqn w τ hτ x
      have hdx : ∀ t ∈ Icc 0 T, ∀ x : ℝ × ℝ,
          HasFDerivAt (fun y => pdw w (θ t) y)
            (pdw (true :: w) (θ t) x • ContinuousLinearMap.fst ℝ ℝ ℝ +
              pdw (false :: w) (θ t) x • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
        intro t ht x
        have h1 := ((hsp t ht).pdw w).hasFDerivAt x
        convert h1 using 1
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = v.1 • dir true + v.2 • dir false := by ext <;> simp [dir]
        conv_rhs => rw [hv]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp [pdw_cons, pd]; ring
      exact contDiffOn_succ_of_partials hT hrhs_cd (ih (true :: w)) (ih (false :: w)) hdt hdx
  rw [contDiffOn_infty]
  intro n
  simpa only [pdw_nil] using hmain n []

end SQG.CMT
