/-
Basic facts about Fourier coefficients of periodic functions on `ℝ × ℝ` and about the
velocity `u = ∇^⊥(-Δ)^{-1/2}θ` of `Sqg/Defs.lean`. Standard material (Section 2.1 of
`sqg.tex` takes it for granted).

Everything in this file is proved (no `sorry`).
-/
import Sqg.Defs
import Sqg.Torus.Fourier
import Sqg.Torus.Existence

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-- A continuous periodic function is determined by its Fourier coefficients. -/
theorem fourierCoeff_ext {f g : ℝ × ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfp : Periodic2 f) (hgp : Periodic2 g) (h : ∀ k, fourierCoeff f k = fourierCoeff g k) :
    f = g := by
  have h0 : (fun z => f z - g z) = 0 :=
    eq_zero_of_fourierCoeff_eq_zero (hf.sub hg)
      (fun x y => ⟨by simp only [(hfp x y).1, (hgp x y).1],
        by simp only [(hfp x y).2, (hgp x y).2]⟩)
      (fun k => by rw [fourierCoeff_sub hf hg, h k, sub_self])
  funext z
  exact sub_eq_zero.mp (congrFun h0 z)

/-- The velocity of a given scalar is unique. -/
theorem IsSQGVelocity.unique {θ : ℝ × ℝ → ℝ} {u u' : ℝ × ℝ → ℝ × ℝ}
    (h : IsSQGVelocity θ u) (h' : IsSQGVelocity θ u') : u = u' := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  obtain ⟨hc', hp', h1', h2', h3'⟩ := h'
  have e1 : (fun x => ((u x).1 : ℂ)) = fun x => ((u' x).1 : ℂ) := by
    apply fourierCoeff_ext (by fun_prop) (by fun_prop)
      (hp.comp fun v => ((v.1 : ℝ) : ℂ)) (hp'.comp fun v => ((v.1 : ℝ) : ℂ))
    intro k
    by_cases hk : k = 0
    · subst hk; rw [h1, h1']
    · rw [(h3 k hk).1, (h3' k hk).1]
  have e2 : (fun x => ((u x).2 : ℂ)) = fun x => ((u' x).2 : ℂ) := by
    apply fourierCoeff_ext (by fun_prop) (by fun_prop)
      (hp.comp fun v => ((v.2 : ℝ) : ℂ)) (hp'.comp fun v => ((v.2 : ℝ) : ℂ))
    intro k
    by_cases hk : k = 0
    · subst hk; rw [h2, h2']
    · rw [(h3 k hk).2, (h3' k hk).2]
  funext x
  exact Prod.ext (by exact_mod_cast congrFun e1 x) (by exact_mod_cast congrFun e2 x)

/-- A smooth periodic scalar has a smooth velocity. -/
theorem exists_velocity {θ : ℝ × ℝ → ℝ} (hsm : ContDiff ℝ ∞ θ) (hper : Periodic2 θ) :
    ∃ u : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ u ∧ IsSQGVelocity θ u := by
  have hφ : Fam univ (fun p : ℝ × (ℝ × ℝ) => θ p.2) :=
    ⟨(hsm.comp contDiff_snd).contDiffOn, fun t _ => hper⟩
  obtain ⟨w, hw, hv⟩ := exists_velocity_aux convex_univ uniqueDiffOn_univ hφ
  refine ⟨fun x => w (0, x), ?_, hv 0 (mem_univ _)⟩
  exact contDiffOn_univ.mp (hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨mem_univ _, mem_univ _⟩))

/-- A scalar which is smooth in time and space has a velocity which is smooth in time and
space. -/
theorem exists_velocity_family {T : ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Icc 0 T ×ˢ univ))
    (hper : ∀ t ∈ Icc 0 T, Periodic2 (θ t)) :
    ∃ u : ℝ → ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t) := by
  rcases lt_trichotomy T 0 with hT | hT | hT
  · -- the interval is empty
    have he : Icc (0 : ℝ) T = ∅ := Icc_eq_empty (not_le.mpr hT)
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · rw [he, empty_prod]
      exact contDiffOn_empty
    · intro t ht
      rw [he] at ht
      exact absurd ht (notMem_empty _)
  · -- the interval is a point
    subst hT
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have hθ0 : ContDiff ℝ ∞ (θ 0) :=
      contDiffOn_univ.mp (hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨h0, mem_univ _⟩))
    obtain ⟨u, hu, hv⟩ := exists_velocity hθ0 (hper 0 h0)
    refine ⟨fun _ => u, (hu.comp contDiff_snd).contDiffOn, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hv
  · have hφ : Fam (Icc 0 T) (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) :=
      ⟨hsm, fun t ht => hper t ht⟩
    obtain ⟨w, hw, hv⟩ := exists_velocity_aux (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hφ
    exact ⟨fun t x => w (t, x), hw, hv⟩

set_option linter.unusedVariables false in
/-- The reflected velocity is the velocity of the reflected scalar. (The continuity of `θ`
is not actually needed.) -/
theorem IsSQGVelocity.reflect {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (h : IsSQGVelocity θ u)
    (hθ : Continuous θ) (hper : Periodic2 θ) :
    IsSQGVelocity (fun x => θ (-x)) (fun x => -u (-x)) := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  have hθ' : ∀ k, fourierCoeff (fun x => ((θ (-x) : ℝ) : ℂ)) k =
      fourierCoeff (fun x => (θ x : ℂ)) (-k) := fun k =>
    fourierCoeff_comp_neg (g := fun x => (θ x : ℂ)) hper.ofReal k
  have e1 : ∀ k, fourierCoeff (fun x => (((-u (-x)).1 : ℝ) : ℂ)) k =
      -fourierCoeff (fun x => ((u x).1 : ℂ)) (-k) := by
    intro k
    rw [← fourierCoeff_comp_neg (g := fun x => ((u x).1 : ℂ))
      (hp.comp fun v => ((v.1 : ℝ) : ℂ)), ← fourierCoeff_neg]
    simp only [Prod.fst_neg, Complex.ofReal_neg]
  have e2 : ∀ k, fourierCoeff (fun x => (((-u (-x)).2 : ℝ) : ℂ)) k =
      -fourierCoeff (fun x => ((u x).2 : ℂ)) (-k) := by
    intro k
    rw [← fourierCoeff_comp_neg (g := fun x => ((u x).2 : ℂ))
      (hp.comp fun v => ((v.2 : ℝ) : ℂ)), ← fourierCoeff_neg]
    simp only [Prod.snd_neg, Complex.ofReal_neg]
  refine ⟨(hc.comp continuous_neg).neg, (hp.comp_neg).comp fun v => -v, ?_, ?_, fun k hk => ?_⟩
  · rw [e1, neg_zero, h1, neg_zero]
  · rw [e2, neg_zero, h2, neg_zero]
  · have hk' : -k ≠ 0 := neg_ne_zero.mpr hk
    have hsq : √(((-k).1 : ℝ) ^ 2 + ((-k).2 : ℝ) ^ 2) = √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      simp [Prod.fst_neg, Prod.snd_neg]
    rw [e1, e2, (h3 (-k) hk').1, (h3 (-k) hk').2, hθ', hsq]
    constructor
    · simp only [Prod.snd_neg, Int.cast_neg]
      ring
    · simp only [Prod.fst_neg, Int.cast_neg]
      ring

/-- The velocity of an even scalar is odd. -/
theorem IsSQGVelocity.odd {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (h : IsSQGVelocity θ u)
    (hθ : Continuous θ) (hper : Periodic2 θ) (heven : ∀ x, θ (-x) = θ x) :
    ∀ x, u (-x) = -u x := by
  have h1 := h.reflect hθ hper
  have h2 : (fun x => θ (-x)) = θ := funext heven
  rw [h2] at h1
  have h3 := h1.unique h
  intro x
  have h4 : -u (-x) = u x := congrFun h3 x
  rw [← h4, neg_neg]

/-- The velocity is divergence free. -/
theorem IsSQGVelocity.div_free {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (h : IsSQGVelocity θ u)
    (hu : ContDiff ℝ 1 u) (x : ℝ × ℝ) :
    (fderiv ℝ u x (1, 0)).1 + (fderiv ℝ u x (0, 1)).2 = 0 := by
  obtain ⟨hc, hp, h1, h2, h3⟩ := h
  have hcf : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hd : ∀ z, HasFDerivAt u (fderiv ℝ u z) z := fun z =>
    ((hu.differentiable one_ne_zero) z).hasFDerivAt
  -- periodicity of the derivative
  have hper : ∀ a : ℝ × ℝ, (∀ z, u (z + a) = u z) → ∀ z, fderiv ℝ u (z + a) = fderiv ℝ u z := by
    intro a ha z
    rw [← fderiv_comp_add_right]
    congr 1
    funext w
    exact ha w
  have hfp : Periodic2 (fderiv ℝ u) := by
    intro x y
    have ha1 : ∀ z : ℝ × ℝ, u (z + (2 * π, 0)) = u z := fun z => by
      have e : z + (2 * π, 0) = (z.1 + 2 * π, z.2) := by ext <;> simp
      rw [e]
      exact (hp z.1 z.2).1
    have ha2 : ∀ z : ℝ × ℝ, u (z + (0, 2 * π)) = u z := fun z => by
      have e : z + (0, 2 * π) = (z.1, z.2 + 2 * π) := by ext <;> simp
      rw [e]
      exact (hp z.1 z.2).2
    have b1 := hper _ ha1 (x, y)
    have b2 := hper _ ha2 (x, y)
    simp only [Prod.mk_add_mk, add_zero] at b1 b2
    exact ⟨b1, b2⟩
  -- Fourier coefficients of the two derivatives
  have c1 : ∀ k : ℤ × ℤ, fourierCoeff (fun z => ((fderiv ℝ u z (1, 0)).1 : ℂ)) k =
      Complex.I * k.1 * fourierCoeff (fun z => ((u z).1 : ℂ)) k := by
    intro k
    refine fourierCoeff_deriv_fst (by fun_prop) (by fun_prop)
      (hp.comp fun v => ((v.1 : ℝ) : ℂ)) (fun x y => ?_) k
    have := ((hd (x, y)).fst.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).ofReal_comp
    simpa using this
  have c2 : ∀ k : ℤ × ℤ, fourierCoeff (fun z => ((fderiv ℝ u z (0, 1)).2 : ℂ)) k =
      Complex.I * k.2 * fourierCoeff (fun z => ((u z).2 : ℂ)) k := by
    intro k
    refine fourierCoeff_deriv_snd (by fun_prop)
      (hp.comp fun v => ((v.2 : ℝ) : ℂ)) (fun x y => ?_) k
    have := ((hd (x, y)).snd.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).ofReal_comp
    simpa using this
  have key : (fun z => (((fderiv ℝ u z (1, 0)).1 + (fderiv ℝ u z (0, 1)).2 : ℝ) : ℂ)) = 0 := by
    apply eq_zero_of_fourierCoeff_eq_zero (by fun_prop)
      (hfp.comp fun L => (((L (1, 0)).1 + (L (0, 1)).2 : ℝ) : ℂ))
    intro k
    simp only [Complex.ofReal_add]
    rw [fourierCoeff_add (by fun_prop) (by fun_prop), c1, c2]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [(h3 k hk).1, (h3 k hk).2]
      ring
  have hx := congrFun key x
  simp only [Pi.zero_apply] at hx
  exact_mod_cast hx

end SQG
