/-
Existence of the velocity `u = ∇^⊥(-Δ)^{-1/2}θ` for a family of smooth periodic scalars
depending smoothly on a parameter `t ∈ S ⊆ ℝ` (`S` convex with unique differentials).

The velocity is written as `u_j = Re (K_j * G)`, where `G = (1 - ∂₁²)(1 - ∂₂²)θ` and `K_j`
is the continuous kernel whose Fourier coefficients are the (summable) multiplier
`i k_j^⊥ / (|k| (1 + k₁²)(1 + k₂²))`. Smoothness then follows from differentiation under the
integral sign (`Sqg/Torus/ParamIntegral.lean`).

Everything in this file is proved (no `sorry`).
-/
import Sqg.Torus.Fourier
import Sqg.Torus.ParamIntegral

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate Pointwise

noncomputable section

namespace SQG

/-! ### Smooth dependence of the convolution on parameters -/

lemma contDiffOn_conv_family {S : Set ℝ} (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    {κ : ℝ × ℝ → ℂ} (hκ : Continuous κ) {G : ℝ × (ℝ × ℝ) → ℂ}
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => ∫ z in Q, κ z * G (p.1, p.2 + z))
      (S ×ˢ univ) := by
  set s : Set (ℝ × (ℝ × ℝ)) := S ×ˢ univ with hsdef
  have hs : Convex ℝ s := hS.prod convex_univ
  have hsu : UniqueDiffOn ℝ s := hSu.prod uniqueDiffOn_univ
  have htr : ∀ z : ℝ × ℝ, ((0, z) : ℝ × (ℝ × ℝ)) +ᵥ s = s := by
    intro z
    ext p
    simp [hsdef, Set.mem_vadd_set_iff_neg_vadd_mem]
  have hmaps : ∀ z : ℝ × ℝ, MapsTo (fun p : ℝ × (ℝ × ℝ) => p + (0, z)) s s := by
    intro z p hp
    exact ⟨by simpa using hp.1, mem_univ _⟩
  have hGz : ∀ z : ℝ × ℝ, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G (p + (0, z))) s :=
    fun z => hG.comp (contDiff_id.add contDiff_const).contDiffOn (hmaps z)
  have hF : ∀ z ∈ Q, ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) s :=
    fun z _ => contDiffOn_const.mul (hGz z)
  have hform : ∀ (m : ℕ) (z : ℝ × ℝ), ∀ p ∈ s,
      iteratedFDerivWithin ℝ m (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) s p =
        κ z • iteratedFDerivWithin ℝ m G s (p + (0, z)) := by
    intro m z p hp
    have h1 : (fun p : ℝ × (ℝ × ℝ) => κ z * G (p + (0, z))) =
        κ z • (fun p : ℝ × (ℝ × ℝ) => G (p + (0, z))) := by
      funext p
      simp [smul_eq_mul]
    rw [h1, iteratedFDerivWithin_const_smul_apply
      (((hGz z) p hp).of_le (by exact_mod_cast le_top)) hsu hp,
      iteratedFDerivWithin_comp_add_right, htr]
  have hc : ∀ m : ℕ, ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      iteratedFDerivWithin ℝ m (fun p : ℝ × (ℝ × ℝ) => κ q.2 * G (p + (0, q.2))) s q.1)
      (s ×ˢ Q) := by
    intro m
    have hcont : ContinuousOn (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
        κ q.2 • iteratedFDerivWithin ℝ m G s (q.1 + (0, q.2))) (s ×ˢ Q) := by
      refine ((hκ.comp continuous_snd).continuousOn).smul ?_
      refine (hG.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hsu).comp
        (by fun_prop : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
          q.1 + ((0, q.2) : ℝ × (ℝ × ℝ))).continuousOn ?_
      intro q hq
      exact hmaps q.2 hq.1
    exact hcont.congr (fun q hq => hform m q.2 q.1 hq.1)
  have key := contDiffOn_setIntegral (μ := volume) hs hsu isCompact_Q hF hc
  have he : ∀ (p : ℝ × (ℝ × ℝ)) (z : ℝ × ℝ), (p.1, p.2 + z) = p + (0, z) := by
    intro p z
    ext <;> simp
  simp_rw [he]
  exact key

/-! ### Families of smooth periodic functions -/

/-- The derivative of a family in the space direction `v`. -/
def Dv (S : Set ℝ) (v : ℝ × ℝ) (ψ : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  fderivWithin ℝ ψ (S ×ˢ univ) p (0, v)

/-- A family of periodic functions, smooth in time and space. -/
def Fam (S : Set ℝ) (ψ : ℝ × (ℝ × ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ψ (S ×ˢ univ) ∧ ∀ t ∈ S, Periodic2 (fun x => ψ (t, x))

variable {S : Set ℝ} {ψ ψ₁ ψ₂ : ℝ × (ℝ × ℝ) → ℝ} {t : ℝ}

lemma Fam.continuous_slice (h : Fam S ψ) (ht : t ∈ S) : Continuous (fun x => ψ (t, x)) :=
  h.1.continuousOn.comp_continuous (by fun_prop) (fun x => ⟨ht, mem_univ _⟩)

lemma Fam.continuous_slice' (h : Fam S ψ) (ht : t ∈ S) :
    Continuous (fun x => (ψ (t, x) : ℂ)) :=
  Complex.continuous_ofReal.comp (h.continuous_slice ht)

lemma Fam.add (h₁ : Fam S ψ₁) (h₂ : Fam S ψ₂) : Fam S (fun p => ψ₁ p + ψ₂ p) :=
  ⟨h₁.1.add h₂.1, fun t ht x y =>
    ⟨by simp only [(h₁.2 t ht x y).1, (h₂.2 t ht x y).1],
      by simp only [(h₁.2 t ht x y).2, (h₂.2 t ht x y).2]⟩⟩

lemma Fam.sub (h₁ : Fam S ψ₁) (h₂ : Fam S ψ₂) : Fam S (fun p => ψ₁ p - ψ₂ p) :=
  ⟨h₁.1.sub h₂.1, fun t ht x y =>
    ⟨by simp only [(h₁.2 t ht x y).1, (h₂.2 t ht x y).1],
      by simp only [(h₁.2 t ht x y).2, (h₂.2 t ht x y).2]⟩⟩

lemma Fam.Dv (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (v : ℝ × ℝ) : Fam S (Dv S v ψ) := by
  have hsu : UniqueDiffOn ℝ (S ×ˢ (univ : Set (ℝ × ℝ))) := hSu.prod uniqueDiffOn_univ
  refine ⟨(h.1.fderivWithin hsu (m := ∞) (by simp)).clm_apply contDiffOn_const, fun t ht => ?_⟩
  have key : ∀ a : ℝ × ℝ, (∀ t ∈ S, ∀ x, ψ (t, x + a) = ψ (t, x)) →
      ∀ x, SQG.Dv S v ψ (t, x + a) = SQG.Dv S v ψ (t, x) := by
    intro a ha x
    unfold SQG.Dv
    have htr : ((0, a) : ℝ × (ℝ × ℝ)) +ᵥ (S ×ˢ (univ : Set (ℝ × ℝ))) = S ×ˢ univ := by
      ext p
      simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    have h1 := fderivWithin_comp_add_right (𝕜 := ℝ) (f := ψ)
      (s := S ×ˢ (univ : Set (ℝ × ℝ))) (x := (t, x)) ((0, a) : ℝ × (ℝ × ℝ))
    rw [htr] at h1
    have h2 : ((t, x) : ℝ × (ℝ × ℝ)) + (0, a) = (t, x + a) := by simp
    rw [h2] at h1
    rw [← h1]
    have h3 : fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => ψ (p + (0, a))) (S ×ˢ univ) (t, x) =
        fderivWithin ℝ ψ (S ×ˢ univ) (t, x) := by
      refine fderivWithin_congr (fun p hp => ?_) ?_
      · have e : p + ((0, a) : ℝ × (ℝ × ℝ)) = (p.1, p.2 + a) := by ext <;> simp
        rw [e]
        exact ha p.1 hp.1 p.2
      · rw [h2]
        exact ha t ht x
    rw [h3]
  intro x y
  have k1 := key (2 * π, 0) (fun t ht x => by
    have e : x + ((2 * π, 0) : ℝ × ℝ) = (x.1 + 2 * π, x.2) := by ext <;> simp
    rw [e]
    exact (h.2 t ht x.1 x.2).1) (x, y)
  have k2 := key (0, 2 * π) (fun t ht x => by
    have e : x + ((0, 2 * π) : ℝ × ℝ) = (x.1, x.2 + 2 * π) := by ext <;> simp
    rw [e]
    exact (h.2 t ht x.1 x.2).2) (x, y)
  simp only [Prod.mk_add_mk, add_zero] at k1 k2
  exact ⟨k1, k2⟩

lemma Fam.hasDerivAt_fst (h : Fam S ψ) (ht : t ∈ S) (x y : ℝ) :
    HasDerivAt (fun r => ψ (t, (r, y))) (SQG.Dv S (1, 0) ψ (t, (x, y))) x := by
  have hmem : ((t, (x, y)) : ℝ × (ℝ × ℝ)) ∈ S ×ˢ (univ : Set (ℝ × ℝ)) := ⟨ht, mem_univ _⟩
  have h1 := ((h.1.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun r : ℝ => ((t, (r, y)) : ℝ × (ℝ × ℝ))) (0, (1, 0)) univ x :=
    ((hasDerivAt_const x t).prodMk
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).hasDerivWithinAt
  have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun r : ℝ => ((t, (r, y)) : ℝ × (ℝ × ℝ))) x h1 h2 (fun r _ => ⟨ht, mem_univ _⟩)
  exact hasDerivWithinAt_univ.mp h3

lemma Fam.hasDerivAt_snd (h : Fam S ψ) (ht : t ∈ S) (x y : ℝ) :
    HasDerivAt (fun r => ψ (t, (x, r))) (SQG.Dv S (0, 1) ψ (t, (x, y))) y := by
  have hmem : ((t, (x, y)) : ℝ × (ℝ × ℝ)) ∈ S ×ˢ (univ : Set (ℝ × ℝ)) := ⟨ht, mem_univ _⟩
  have h1 := ((h.1.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun r : ℝ => ((t, (x, r)) : ℝ × (ℝ × ℝ))) (0, (0, 1)) univ y :=
    ((hasDerivAt_const y t).prodMk
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).hasDerivWithinAt
  have h3 := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun r : ℝ => ((t, (x, r)) : ℝ × (ℝ × ℝ))) y h1 h2 (fun r _ => ⟨ht, mem_univ _⟩)
  exact hasDerivWithinAt_univ.mp h3

lemma Fam.fourierCoeff_D1 (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (ht : t ∈ S) (k : ℤ × ℤ) :
    fourierCoeff (fun x => (SQG.Dv S (1, 0) ψ (t, x) : ℂ)) k =
      Complex.I * k.1 * fourierCoeff (fun x => (ψ (t, x) : ℂ)) k :=
  fourierCoeff_deriv_fst (h.continuous_slice' ht) ((h.Dv hSu _).continuous_slice' ht)
    (h.2 t ht).ofReal (fun x y => (h.hasDerivAt_fst ht x y).ofReal_comp) k

lemma Fam.fourierCoeff_D2 (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (ht : t ∈ S) (k : ℤ × ℤ) :
    fourierCoeff (fun x => (SQG.Dv S (0, 1) ψ (t, x) : ℂ)) k =
      Complex.I * k.2 * fourierCoeff (fun x => (ψ (t, x) : ℂ)) k :=
  fourierCoeff_deriv_snd ((h.Dv hSu _).continuous_slice' ht)
    (h.2 t ht).ofReal (fun x y => (h.hasDerivAt_snd ht x y).ofReal_comp) k

/-- `(1 - ∂₁²)(1 - ∂₂²) ψ`. -/
def reg (S : Set ℝ) (ψ : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  ψ p - Dv S (1, 0) (Dv S (1, 0) ψ) p - Dv S (0, 1) (Dv S (0, 1) ψ) p +
    Dv S (0, 1) (Dv S (0, 1) (Dv S (1, 0) (Dv S (1, 0) ψ))) p

lemma Fam.reg (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) : Fam S (reg S ψ) :=
  ((h.sub ((h.Dv hSu _).Dv hSu _)).sub ((h.Dv hSu _).Dv hSu _)).add
    ((((h.Dv hSu _).Dv hSu _).Dv hSu _).Dv hSu _)

lemma Fam.fourierCoeff_reg (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (ht : t ∈ S) (k : ℤ × ℤ) :
    fourierCoeff (fun x => (SQG.reg S ψ (t, x) : ℂ)) k =
      (1 + (k.1 : ℂ) ^ 2) * (1 + (k.2 : ℂ) ^ 2) * fourierCoeff (fun x => (ψ (t, x) : ℂ)) k := by
  have h1 := h.Dv hSu (1, 0)
  have h11 := h1.Dv hSu (1, 0)
  have h2 := h.Dv hSu (0, 1)
  have h22 := h2.Dv hSu (0, 1)
  have h112 := h11.Dv hSu (0, 1)
  have h1122 := h112.Dv hSu (0, 1)
  unfold SQG.reg
  simp only [Complex.ofReal_add, Complex.ofReal_sub]
  have cA := h.continuous_slice' ht
  have cB := h11.continuous_slice' ht
  have cC := h22.continuous_slice' ht
  have cD := h1122.continuous_slice' ht
  rw [fourierCoeff_add
      (f := fun x => (ψ (t, x) : ℂ) - (SQG.Dv S (1, 0) (SQG.Dv S (1, 0) ψ) (t, x) : ℂ) -
        (SQG.Dv S (0, 1) (SQG.Dv S (0, 1) ψ) (t, x) : ℂ))
      (g := fun x =>
        (SQG.Dv S (0, 1) (SQG.Dv S (0, 1) (SQG.Dv S (1, 0) (SQG.Dv S (1, 0) ψ))) (t, x) : ℂ))
      ((cA.sub cB).sub cC) cD,
    fourierCoeff_sub
      (f := fun x => (ψ (t, x) : ℂ) - (SQG.Dv S (1, 0) (SQG.Dv S (1, 0) ψ) (t, x) : ℂ))
      (g := fun x => (SQG.Dv S (0, 1) (SQG.Dv S (0, 1) ψ) (t, x) : ℂ)) (cA.sub cB) cC,
    fourierCoeff_sub (f := fun x => (ψ (t, x) : ℂ))
      (g := fun x => (SQG.Dv S (1, 0) (SQG.Dv S (1, 0) ψ) (t, x) : ℂ)) cA cB,
    h112.fourierCoeff_D2 hSu ht, h11.fourierCoeff_D2 hSu ht, h1.fourierCoeff_D1 hSu ht,
    h.fourierCoeff_D1 hSu ht, h2.fourierCoeff_D2 hSu ht, h.fourierCoeff_D2 hSu ht]
  linear_combination (fourierCoeff (fun x => (ψ (t, x) : ℂ)) k) *
    (-(k.1 : ℂ) ^ 2 - (k.2 : ℂ) ^ 2 + (Complex.I ^ 2 - 1) * (k.1 : ℂ) ^ 2 * (k.2 : ℂ) ^ 2) *
    Complex.I_sq

/-! ### The multipliers -/

/-- The multiplier `i ν(k) / (|k| (1 + k₁²)(1 + k₂²))`. -/
def mult (ν : ℤ × ℤ → ℤ) (k : ℤ × ℤ) : ℂ :=
  Complex.I * (ν k : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) /
    ((1 + (k.1 : ℂ) ^ 2) * (1 + (k.2 : ℂ) ^ 2))

lemma summable_one_div_one_add_sq : Summable fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) := by
  have h1 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) := (hasSum_ite_eq 0 1).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ite_false, add_zero]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact one_div_le_one_div_of_le this (by linarith)

lemma summable_weight :
    Summable fun k : ℤ × ℤ => 1 / (1 + (k.1 : ℝ) ^ 2) * (1 / (1 + (k.2 : ℝ) ^ 2)) := by
  have h0 : (0 : ℤ → ℝ) ≤ fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2) := fun n => by
    show (0 : ℝ) ≤ 1 / (1 + (n : ℝ) ^ 2)
    positivity
  have key := Summable.mul_of_nonneg (f := fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2))
    (g := fun n : ℤ => 1 / (1 + (n : ℝ) ^ 2))
    summable_one_div_one_add_sq summable_one_div_one_add_sq h0 h0
  exact key

variable {ν : ℤ × ℤ → ℤ}

lemma norm_mult_le (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    (k : ℤ × ℤ) :
    ‖mult ν k‖ ≤ 1 / (1 + (k.1 : ℝ) ^ 2) * (1 / (1 + (k.2 : ℝ) ^ 2)) := by
  have hD : ((1 + (k.1 : ℂ) ^ 2) * (1 + (k.2 : ℂ) ^ 2)) =
      (((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  unfold mult
  rw [hD, norm_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  have h1 : |(ν k : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (Real.abs_le_sqrt (hν k)) (sqrt_nonneg _)
  calc |(ν k : ℝ)| / √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) /
        ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2))
      ≤ 1 / ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = 1 / (1 + (k.1 : ℝ) ^ 2) * (1 / (1 + (k.2 : ℝ) ^ 2)) := by
        rw [one_div_mul_one_div]

lemma summable_mult (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) :
    Summable fun k => ‖mult ν k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mult_le hν) summable_weight

lemma conj_mult (hν : ∀ k, ν (-k) = -ν k) (k : ℤ × ℤ) : conj (mult ν (-k)) = mult ν k := by
  unfold mult
  rw [hν]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq, map_div₀, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, map_add, map_one, map_pow, map_intCast]
  ring

lemma mult_mul (k : ℤ × ℤ) (c : ℂ) :
    mult ν k * ((1 + (k.1 : ℂ) ^ 2) * (1 + (k.2 : ℂ) ^ 2) * c) =
      Complex.I * (ν k : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) * c := by
  have h1 : (1 + (k.1 : ℂ) ^ 2) ≠ 0 := by
    have : (1 + (k.1 : ℂ) ^ 2) = ((1 + (k.1 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : (1 + (k.2 : ℂ) ^ 2) ≠ 0 := by
    have : (1 + (k.2 : ℂ) ^ 2) = ((1 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold mult
  field_simp

/-! ### Existence -/

/-- One component of the velocity. -/
lemma exists_component (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S) {φ : ℝ × (ℝ × ℝ) → ℝ}
    (hφ : Fam S φ) (hν : ∀ k : ℤ × ℤ, (ν k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    (hν' : ∀ k, ν (-k) = -ν k) :
    ∃ w : ℝ × (ℝ × ℝ) → ℝ, ContDiffOn ℝ ∞ w (S ×ˢ univ) ∧
      ∀ t ∈ S, Periodic2 (fun x => w (t, x)) ∧
        ∀ k : ℤ × ℤ, fourierCoeff (fun x => (w (t, x) : ℂ)) k =
          Complex.I * (ν k : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
            fourierCoeff (fun x => (φ (t, x) : ℂ)) k := by
  have hG : Fam S (reg S φ) := hφ.reg hSu
  have ha := summable_mult hν
  refine ⟨fun p => (conv (mult ν) (fun x => (reg S φ (p.1, x) : ℂ)) p.2).re, ?_,
    fun t ht => ⟨?_, fun k => ?_⟩⟩
  · have hGc : ContDiffOn ℝ ∞ (fun p => (reg S φ p : ℂ)) (S ×ˢ univ) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hG.1
    have h1 := contDiffOn_conv_family hS hSu (continuous_ker ha) hGc
    have h2 : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => conv (mult ν) (fun x => (reg S φ (p.1, x) : ℂ)) p.2)
        (S ×ˢ univ) := contDiffOn_const.mul h1
    exact Complex.reCLM.contDiff.comp_contDiffOn h2
  · exact (periodic2_conv ha (hG.continuous_slice' ht) (hG.2 t ht).ofReal).comp Complex.re
  · have h1 := fourierCoeff_re_conv ha (conj_mult hν') (hG.continuous_slice ht) (hG.2 t ht) k
    rw [hφ.fourierCoeff_reg hSu ht, mult_mul] at h1
    exact h1

/-- A family of smooth periodic scalars, depending smoothly on a parameter, has a velocity
depending smoothly on the parameter. -/
theorem exists_velocity_aux (hS : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)
    {φ : ℝ × (ℝ × ℝ) → ℝ} (hφ : Fam S φ) :
    ∃ w : ℝ × (ℝ × ℝ) → ℝ × ℝ, ContDiffOn ℝ ∞ w (S ×ˢ univ) ∧
      ∀ t ∈ S, IsSQGVelocity (fun x => φ (t, x)) (fun x => w (t, x)) := by
  obtain ⟨w₁, hw₁, hv₁⟩ := exists_component (ν := fun k => -k.2) hS hSu hφ
    (fun k => by
      push_cast
      nlinarith [sq_nonneg (k.1 : ℝ)])
    (fun k => by simp)
  obtain ⟨w₂, hw₂, hv₂⟩ := exists_component (ν := fun k => k.1) hS hSu hφ
    (fun k => by nlinarith [sq_nonneg (k.2 : ℝ)])
    (fun k => by simp)
  refine ⟨fun p => (w₁ p, w₂ p), hw₁.prodMk hw₂, fun t ht => ?_⟩
  obtain ⟨hp₁, hc₁⟩ := hv₁ t ht
  obtain ⟨hp₂, hc₂⟩ := hv₂ t ht
  refine ⟨(hw₁.prodMk hw₂).continuousOn.comp_continuous (by fun_prop)
      (fun x => ⟨ht, mem_univ _⟩),
    fun x y => ⟨Prod.ext (hp₁ x y).1 (hp₂ x y).1, Prod.ext (hp₁ x y).2 (hp₂ x y).2⟩,
    (hc₁ 0).trans (by simp), (hc₂ 0).trans (by simp), fun k _ => ⟨?_, ?_⟩⟩
  · refine (hc₁ k).trans ?_
    push_cast
    rfl
  · exact hc₂ k

end SQG
