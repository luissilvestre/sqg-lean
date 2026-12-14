/-
Generic one-variable calculus tools for the proof of Lemma 3.1 (`SQG.stretch`):
comparison principles, an invariant sector for planar linear systems, a bootstrap
principle, and the derivative of `t ↦ -∫_t^T f`.

Everything is stated with derivatives *within* a closed interval `Icc a b`.
-/
import Mathlib

open Set Filter Topology

namespace SQG.Stretch

/-- A derivative within `Icc a b` at a point of `Ico a b` is a right derivative. -/
theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' a b x : ℝ}
    (h : HasDerivWithinAt f f' (Icc a b) x) (hx : x ∈ Ico a b) :
    HasDerivWithinAt f f' (Ici x) x :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)

/-- Restriction of a derivative within `Icc a b` to a subinterval. -/
theorem hasDerivWithinAt_Icc_mono {f : ℝ → ℝ} {f' a b a' b' x : ℝ}
    (h : HasDerivWithinAt f f' (Icc a b) x) (ha : a ≤ a') (hb : b' ≤ b) :
    HasDerivWithinAt f f' (Icc a' b') x :=
  h.mono (Icc_subset_Icc ha hb)

theorem continuousOn_of_hasDerivWithinAt {f f' : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) : ContinuousOn f s :=
  fun x hx => (hf x hx).continuousWithinAt

/-- Comparison principle: `f a ≤ B a` and `f' ≤ B'` imply `f ≤ B`. -/
theorem le_of_deriv_le {f f' B B' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hB : ∀ x ∈ Icc a b, HasDerivWithinAt B (B' x) (Icc a b) x)
    (ha : f a ≤ B a) (bound : ∀ x ∈ Ico a b, f' x ≤ B' x) :
    ∀ x ∈ Icc a b, f x ≤ B x := fun _ hx =>
  image_le_of_deriv_right_le_deriv_boundary (continuousOn_of_hasDerivWithinAt hf)
    (fun y hy => hasDerivWithinAt_Ici_of_Icc (hf y (Ico_subset_Icc_self hy)) hy) ha
    (continuousOn_of_hasDerivWithinAt hB)
    (fun y hy => hasDerivWithinAt_Ici_of_Icc (hB y (Ico_subset_Icc_self hy)) hy) bound hx

/-- Barrier principle: `f a ≤ B a` and `f' < B'` wherever `f = B` imply `f ≤ B`. -/
theorem le_of_deriv_lt_of_eq {f f' B B' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hB : ∀ x ∈ Icc a b, HasDerivWithinAt B (B' x) (Icc a b) x)
    (ha : f a ≤ B a) (bound : ∀ x ∈ Ico a b, f x = B x → f' x < B' x) :
    ∀ x ∈ Icc a b, f x ≤ B x := fun _ hx =>
  image_le_of_deriv_right_lt_deriv_boundary' (continuousOn_of_hasDerivWithinAt hf)
    (fun y hy => hasDerivWithinAt_Ici_of_Icc (hf y (Ico_subset_Icc_self hy)) hy) ha
    (continuousOn_of_hasDerivWithinAt hB)
    (fun y hy => hasDerivWithinAt_Ici_of_Icc (hB y (Ico_subset_Icc_self hy)) hy) bound hx

/-- A function with nonnegative derivative on `Icc a b` is nondecreasing there. -/
theorem mono_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, 0 ≤ f' x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f x ≤ f y := by
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have h1 : ∀ z ∈ Icc x y, HasDerivWithinAt (fun _ : ℝ => f x) 0 (Icc x y) z :=
    fun z _ => hasDerivWithinAt_const _ _ _
  have h2 : ∀ z ∈ Icc x y, HasDerivWithinAt f (f' z) (Icc x y) z :=
    fun z hz => (hf z (hsub hz)).mono hsub
  exact le_of_deriv_le (f := fun _ => f x) (B := f) h1 h2 le_rfl
    (fun z hz => h z (hsub (Ico_subset_Icc_self hz))) y ⟨hxy, le_rfl⟩

/-- A function with nonpositive derivative on `Icc a b` is nonincreasing there. -/
theorem anti_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, f' x ≤ 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f y ≤ f x := by
  intro x hx y hy hxy
  have := mono_of_deriv_nonneg (f := fun z => -f z) (f' := fun z => -f' z)
    (fun z hz => (hf z hz).neg) (fun z hz => by simpa using h z hz) x hx y hy hxy
  linarith

/-- Mean value inequality on an interval. -/
theorem abs_sub_le_of_deriv_bound {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (h : ∀ x ∈ Icc a b, |f' x| ≤ C) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ C * |x - y| := by
  intro x hx y hy
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
    (s := Icc a b) hf (fun z hz => by simpa [Real.norm_eq_abs] using h z hz) (convex_Icc a b) hy hx
  simpa [Real.norm_eq_abs] using this

/-- A continuous function on an interval which is positive at the left endpoint and never
vanishes is positive. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a)
    (hne : ∀ t ∈ Icc a b, f t ≠ 0) : ∀ t ∈ Icc a b, 0 < f t := by
  intro t ht
  by_contra hcon
  have hle : f t ≤ 0 := not_lt.mp hcon
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hle, ha.le⟩
  exact hne c (hsub hc) hc0

/-- **Invariant sector.** For a planar linear system `v' = (a_ij) v` whose solution does not
vanish, the sector `v₁ > 0`, `B_l v₁ ≤ v₂ ≤ B_u v₁` is invariant when the two barriers are a
strict sub- and supersolution of the Riccati equation for the slope `v₂ / v₁`. -/
theorem sector {v1 v2 a11 a12 a21 a22 Bl Bl' Bu Bu' : ℝ → ℝ} {a b : ℝ}
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt v1 (a11 t * v1 t + a12 t * v2 t) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt v2 (a21 t * v1 t + a22 t * v2 t) (Icc a b) t)
    (hne : ∀ t ∈ Icc a b, v1 t ≠ 0 ∨ v2 t ≠ 0)
    (hBl : ∀ t ∈ Icc a b, HasDerivWithinAt Bl (Bl' t) (Icc a b) t)
    (hBu : ∀ t ∈ Icc a b, HasDerivWithinAt Bu (Bu' t) (Icc a b) t)
    (hlt : ∀ t ∈ Icc a b, Bl t < Bu t)
    (hu : ∀ t ∈ Ico a b, a21 t + (a22 t - a11 t) * Bu t - a12 t * Bu t ^ 2 < Bu' t)
    (hl : ∀ t ∈ Ico a b, Bl' t < a21 t + (a22 t - a11 t) * Bl t - a12 t * Bl t ^ 2)
    (h0 : 0 < v1 a) (h0l : Bl a * v1 a ≤ v2 a) (h0u : v2 a ≤ Bu a * v1 a) :
    ∀ t ∈ Icc a b, 0 < v1 t ∧ Bl t * v1 t ≤ v2 t ∧ v2 t ≤ Bu t * v1 t := by
  -- the quadratic form which is nonpositive exactly on the (double) sector
  set q : ℝ → ℝ := fun t => (v2 t - Bu t * v1 t) * (v2 t - Bl t * v1 t) with hq
  set q' : ℝ → ℝ := fun t =>
    ((a21 t * v1 t + a22 t * v2 t) - (Bu' t * v1 t + Bu t * (a11 t * v1 t + a12 t * v2 t))) *
        (v2 t - Bl t * v1 t) +
      (v2 t - Bu t * v1 t) *
        ((a21 t * v1 t + a22 t * v2 t) - (Bl' t * v1 t + Bl t * (a11 t * v1 t + a12 t * v2 t)))
    with hq'
  have hqd : ∀ t ∈ Icc a b, HasDerivWithinAt q (q' t) (Icc a b) t := fun t ht =>
    ((h2 t ht).sub ((hBu t ht).mul (h1 t ht))).mul ((h2 t ht).sub ((hBl t ht).mul (h1 t ht)))
  have hq0 : ∀ t ∈ Icc a b, q t ≤ 0 := by
    refine le_of_deriv_lt_of_eq (B := fun _ => 0) (B' := fun _ => 0) hqd
      (fun t _ => hasDerivWithinAt_const _ _ _) ?_ ?_
    · have h3 : v2 a - Bu a * v1 a ≤ 0 := by linarith
      have h4 : 0 ≤ v2 a - Bl a * v1 a := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg h3 h4
    · intro t ht hqt
      have htI := Ico_subset_Icc_self ht
      have hv1 : v1 t ≠ 0 := by
        intro h0'
        rcases mul_eq_zero.mp hqt with h | h
        · rcases hne t htI with h' | h'
          · exact h' h0'
          · apply h'; rw [h0'] at h; linarith
        · rcases hne t htI with h' | h'
          · exact h' h0'
          · apply h'; rw [h0'] at h; linarith
      have hv1sq : 0 < v1 t ^ 2 := by positivity
      have hgap := hlt t htI
      rcases mul_eq_zero.mp hqt with h | h
      · have hv2 : v2 t = Bu t * v1 t := by linarith
        have : q' t = v1 t ^ 2 * (Bu t - Bl t) *
            (a21 t + (a22 t - a11 t) * Bu t - a12 t * Bu t ^ 2 - Bu' t) := by
          simp only [hq']; rw [hv2]; ring
        rw [this]
        exact mul_neg_of_pos_of_neg (mul_pos hv1sq (by linarith)) (by linarith [hu t ht])
      · have hv2 : v2 t = Bl t * v1 t := by linarith
        have : q' t = v1 t ^ 2 * (Bu t - Bl t) *
            (Bl' t - (a21 t + (a22 t - a11 t) * Bl t - a12 t * Bl t ^ 2)) := by
          simp only [hq']; rw [hv2]; ring
        rw [this]
        exact mul_neg_of_pos_of_neg (mul_pos hv1sq (by linarith)) (by linarith [hl t ht])
  have hv1ne : ∀ t ∈ Icc a b, v1 t ≠ 0 := by
    intro t ht h0'
    have hqt : (v2 t - Bu t * v1 t) * (v2 t - Bl t * v1 t) ≤ 0 := hq0 t ht
    simp only [h0', mul_zero, sub_zero] at hqt
    have hv2 : v2 t = 0 := by nlinarith [sq_nonneg (v2 t)]
    rcases hne t ht with h' | h'
    · exact h' h0'
    · exact h' hv2
  have hpos := pos_of_ne_zero (continuousOn_of_hasDerivWithinAt h1) h0 hv1ne
  intro t ht
  have hp := hpos t ht
  have hgap := hlt t ht
  have hqt : (v2 t - Bu t * v1 t) * (v2 t - Bl t * v1 t) ≤ 0 := hq0 t ht
  refine ⟨hp, ?_, ?_⟩
  · by_contra hcon
    have h3 : v2 t - Bl t * v1 t < 0 := by linarith
    have h4 : v2 t - Bu t * v1 t < 0 := by nlinarith
    nlinarith [mul_pos_of_neg_of_neg h4 h3]
  · by_contra hcon
    have h4 : 0 < v2 t - Bu t * v1 t := by linarith
    have h3 : 0 < v2 t - Bl t * v1 t := by nlinarith
    nlinarith [mul_pos h4 h3]

/-- **Lower barrier** when `v₁ > 0` is already known. -/
theorem lower_barrier {v1 v2 a11 a12 a21 a22 Bl Bl' : ℝ → ℝ} {a b : ℝ}
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt v1 (a11 t * v1 t + a12 t * v2 t) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt v2 (a21 t * v1 t + a22 t * v2 t) (Icc a b) t)
    (hpos : ∀ t ∈ Icc a b, 0 < v1 t)
    (hBl : ∀ t ∈ Icc a b, HasDerivWithinAt Bl (Bl' t) (Icc a b) t)
    (hl : ∀ t ∈ Ico a b, Bl' t < a21 t + (a22 t - a11 t) * Bl t - a12 t * Bl t ^ 2)
    (h0l : Bl a * v1 a ≤ v2 a) :
    ∀ t ∈ Icc a b, Bl t * v1 t ≤ v2 t := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => Bl t * v1 t - v2 t)
      ((Bl' t * v1 t + Bl t * (a11 t * v1 t + a12 t * v2 t)) - (a21 t * v1 t + a22 t * v2 t))
      (Icc a b) t := fun t ht => ((hBl t ht).mul (h1 t ht)).sub (h2 t ht)
  have := le_of_deriv_lt_of_eq (B := fun _ => 0) (B' := fun _ => 0) hd
    (fun t _ => hasDerivWithinAt_const _ _ _) (by simpa using h0l) (by
      intro t ht heq
      have heq' : Bl t * v1 t - v2 t = 0 := heq
      have hv2 : v2 t = Bl t * v1 t := by linarith
      have hp := hpos t (Ico_subset_Icc_self ht)
      have : (Bl' t * v1 t + Bl t * (a11 t * v1 t + a12 t * v2 t)) -
          (a21 t * v1 t + a22 t * v2 t) =
          v1 t * (Bl' t - (a21 t + (a22 t - a11 t) * Bl t - a12 t * Bl t ^ 2)) := by
        rw [hv2]; ring
      rw [this]
      exact mul_neg_of_pos_of_neg hp (by linarith [hl t ht]))
  intro t ht
  have h' : Bl t * v1 t - v2 t ≤ 0 := this t ht
  linarith

/-- **Bootstrap.** If `f < c` initially and `f ≤ c` on `[a, t]` always implies `f t < c`,
then `f < c` on the whole interval. -/
theorem bootstrap {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b)) (ha : f a < c)
    (h : ∀ t ∈ Icc a b, (∀ σ ∈ Icc a t, f σ ≤ c) → f t < c) : ∀ t ∈ Icc a b, f t < c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hft₁⟩ := hcon
  -- the closed set of bad times
  set S : Set ℝ := {t ∈ Icc a b | c ≤ f t} with hS
  have hSne : S.Nonempty := ⟨t₁, ht₁, hft₁⟩
  have hSclosed : IsClosed S := by
    have : S = Icc a b ∩ f ⁻¹' Ici c := by ext t; simp [hS]
    rw [this]
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
  set t₀ := sInf S with ht₀
  have ht₀I : t₀ ∈ Icc a b := hmem.1
  have hbelow : ∀ σ ∈ Icc a t₀, f σ ≤ c := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.2 with heq | hlt
    · -- at `t₀` itself use continuity from the left; `t₀ ≠ a` since `f a < c`
      by_contra hgt
      push Not at hgt
      have hσI : σ ∈ Icc a b := ⟨hσ.1, heq ▸ ht₀I.2⟩
      have hcw : ContinuousWithinAt f (Icc a b) σ := hf σ hσI
      have hev : ∀ᶠ x in 𝓝[Icc a b] σ, c < f x := hcw.eventually (lt_mem_nhds hgt)
      have haσ : a < σ := by
        rcases eq_or_lt_of_le hσ.1 with h' | h'
        · exfalso; rw [← h'] at hgt; linarith
        · exact h'
      -- points slightly to the left of `σ = t₀` are good, contradiction
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
      obtain ⟨x, hx1, hx2⟩ : ∃ x, max l a < x ∧ x < σ := exists_between (max_lt hlu.1 haσ)
      have hxI : x ∈ Icc a b := ⟨(lt_of_le_of_lt (le_max_right _ _) hx1).le, (hx2.trans_le hσI.2).le⟩
      have hx : c < f x := hsub ⟨lt_of_le_of_lt (le_max_left _ _) hx1, hx2.trans hlu.2⟩ hxI
      have hxS : x ∈ S := ⟨hxI, hx.le⟩
      have : t₀ ≤ x := csInf_le hSbdd hxS
      rw [heq] at hx2
      linarith
    · by_contra hgt
      push Not at hgt
      have hσS : σ ∈ S := ⟨⟨hσ.1, hlt.le.trans ht₀I.2⟩, hgt.le⟩
      have : t₀ ≤ σ := csInf_le hSbdd hσS
      linarith
  have := h t₀ ht₀I hbelow
  exact absurd hmem.2 (not_le.mpr this)

/-- The function `t ↦ -∫_t^T f` has derivative `f t` within `[0, T]` when `f` is continuous
on `[0, T]`. -/
theorem hasDerivWithinAt_neg_integral {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => -∫ u in t..T, f u) (f t) (Icc 0 T) t := by
  intro t ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  -- continuous extension of `f`
  set F : ℝ → ℝ := fun u => f (max 0 (min T u)) with hF
  have hproj : ∀ u : ℝ, max 0 (min T u) ∈ Icc (0 : ℝ) T := fun u =>
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hFc : Continuous F :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hproj
  have hFf : ∀ u ∈ Icc 0 T, F u = f u := by
    intro u hu
    simp only [hF]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hd : HasDerivAt (fun t => -∫ u in t..T, F u) (F t) t := by
    have := (intervalIntegral.integral_hasDerivAt_left (hFc.intervalIntegrable t T)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt).fun_neg
    simpa using this
  have hcongr : ∀ x ∈ Icc 0 T, (-∫ u in x..T, f u) = -∫ u in x..T, F u := by
    intro x hx
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx.2] at hu
    exact (hFf u ⟨hx.1.trans hu.1, hu.2⟩).symm
  have := hd.hasDerivWithinAt (s := Icc 0 T)
  rw [hFf t ht] at this
  exact this.congr hcongr (hcongr t ht)

end SQG.Stretch
