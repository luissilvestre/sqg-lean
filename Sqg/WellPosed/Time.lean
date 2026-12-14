/-
Time dependence of the Sobolev norms of a family of smooth periodic functions
`ψ : ℝ × (ℝ × ℝ) → ℝ`, `(t, x) ↦ ψ (t, x)`:

* `Fam.continuousOn_N2`, `Fam.continuousOn_Hs`: continuity in time on a set `S` (e.g. a closed
  interval) on which the family is smooth;
* `sliceD_time`: space derivatives commute with the time derivative on an open interval;
* `hasDerivAt_N2_slice`, `hasDerivAt_Hs_slice`: the time derivative of the Sobolev norms.

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Vel

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace SQG

variable {S : Set ℝ} {ψ : ℝ × (ℝ × ℝ) → ℝ}

/-- The iterated partial derivative along `w` in the space variables of a family. -/
def sliceD (w : List Bool) (ψ : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ :=
  pdw w (fun x => ψ (p.1, x)) p.2

/-- The slices of a smooth family are smooth and periodic. -/
lemma Fam.sp_slice (h : Fam S ψ) {t : ℝ} (ht : t ∈ S) : SP (fun x => ψ (t, x)) := by
  refine ⟨?_, h.2 t ht⟩
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (t, z)) := contDiff_prodMk_right t
  have h2 := h.1.comp h1.contDiffOn (s := univ) (fun z _ => ⟨ht, mem_univ _⟩)
  exact contDiffOn_univ.mp h2

lemma Fam.Dv_eq (h : Fam S ψ) {t : ℝ} (ht : t ∈ S) (v x : ℝ × ℝ) :
    SQG.Dv S v ψ (t, x) = fderiv ℝ (fun y => ψ (t, y)) x v := by
  have hmem : ((t, x) : ℝ × (ℝ × ℝ)) ∈ S ×ˢ (univ : Set (ℝ × ℝ)) := ⟨ht, mem_univ _⟩
  have h1 := ((h.1.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : ℝ × ℝ => ((t, y) : ℝ × (ℝ × ℝ)))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) univ x :=
    (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  have h3 := h1.comp x h2 (fun y _ => ⟨ht, mem_univ _⟩)
  have h4 := (hasFDerivWithinAt_univ.mp h3).fderiv
  unfold SQG.Dv
  rw [show (fun y => ψ (t, y)) = ψ ∘ (fun y => (t, y)) from rfl, h4]
  rfl

/-- The space derivatives of a smooth family form a smooth family. -/
lemma Fam.sliceD_fam (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (w : List Bool) :
    Fam S (sliceD w ψ) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    have h1 := ih.Dv hSu (dir b)
    have e : ∀ p ∈ S ×ˢ (univ : Set (ℝ × ℝ)),
        sliceD (b :: w) ψ p = SQG.Dv S (dir b) (sliceD w ψ) p := by
      rintro ⟨t, x⟩ hp
      rw [ih.Dv_eq hp.1]
      rfl
    refine ⟨h1.1.congr e, fun t ht => ?_⟩
    have e2 : (fun x => sliceD (b :: w) ψ (t, x)) =
        fun x => SQG.Dv S (dir b) (sliceD w ψ) (t, x) :=
      funext fun x => e (t, x) ⟨ht, mem_univ _⟩
    rw [e2]
    exact h1.2 t ht

/-- The `L²` norm of a space derivative of a smooth family is continuous in time. -/
lemma Fam.continuousOn_N2 (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (w : List Bool) :
    ContinuousOn (fun t => N2 (pdw w (fun x => ψ (t, x)))) S := by
  have h1 := (h.sliceD_fam hSu w).1.continuousOn
  have h2 : ContinuousOn (Function.uncurry fun (t : ℝ) (z : ℝ × ℝ) => sliceD w ψ (t, z) ^ 2)
      (S ×ˢ Q) :=
    (h1.mono (prod_mono subset_rfl (subset_univ _))).pow 2
  exact continuousOn_setIntegral (μ := volume) isCompact_Q h2

/-- The Sobolev norms of a smooth family are continuous in time. -/
lemma Fam.continuousOn_Hs (hSu : UniqueDiffOn ℝ S) (h : Fam S ψ) (s : ℕ) :
    ContinuousOn (fun t => Hs s (fun x => ψ (t, x))) S := by
  unfold Hs
  exact continuousOn_finsetSum _ fun w _ => h.continuousOn_N2 hSu w

/-! ### The time derivative on an open interval -/

/-- The time derivative of a family. -/
def Dt (ψ : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ := fderiv ℝ ψ p (1, 0)

variable {I : Set ℝ}

lemma contDiffOn_Dt (hI : IsOpen I) (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Dt ψ) (I ×ˢ univ) :=
  (h.fderiv_of_isOpen (hI.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const

lemma hasFDerivAt_of_contDiffOn (hI : IsOpen I) (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ))
    {p : ℝ × (ℝ × ℝ)} (hp : p ∈ I ×ˢ (univ : Set (ℝ × ℝ))) :
    HasFDerivAt ψ (fderiv ℝ ψ p) p :=
  ((h.contDiffAt ((hI.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt

lemma hasDerivAt_time (hI : IsOpen I) (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x : ℝ × ℝ) : HasDerivAt (fun s => ψ (s, x)) (Dt ψ (t, x)) t := by
  have h1 := hasFDerivAt_of_contDiffOn hI h (p := (t, x)) ⟨ht, mem_univ _⟩
  exact h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

lemma fderiv_slice (hI : IsOpen I) (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I)
    (x v : ℝ × ℝ) : fderiv ℝ (fun y => ψ (t, y)) x v = fderiv ℝ ψ (t, x) (0, v) := by
  have h1 := hasFDerivAt_of_contDiffOn hI h (p := (t, x)) ⟨ht, mem_univ _⟩
  have h3 := h1.comp x (hasFDerivAt_prodMk_right t x)
  rw [show (fun y => ψ (t, y)) = ψ ∘ (fun y => (t, y)) from rfl, h3.fderiv]
  rfl

/-- Space derivatives of a family which is smooth on an open time interval are smooth, and
commute with the time derivative. -/
lemma sliceD_time (hI : IsOpen I) (w : List Bool) :
    ∀ {ψ : ℝ × (ℝ × ℝ) → ℝ}, ContDiffOn ℝ ∞ ψ (I ×ˢ univ) →
      ContDiffOn ℝ ∞ (sliceD w ψ) (I ×ˢ univ) ∧
        ∀ p ∈ I ×ˢ (univ : Set (ℝ × ℝ)), Dt (sliceD w ψ) p = sliceD w (Dt ψ) p := by
  induction w with
  | nil =>
    intro ψ h
    exact ⟨h, fun p _ => rfl⟩
  | cons b w ih =>
    intro ψ h
    have hU : IsOpen (I ×ˢ (univ : Set (ℝ × ℝ))) := hI.prod isOpen_univ
    obtain ⟨hφ, hφt⟩ := ih h
    obtain ⟨hφ', -⟩ := ih (contDiffOn_Dt hI h)
    have e1 : ∀ {χ : ℝ × (ℝ × ℝ) → ℝ}, ContDiffOn ℝ ∞ (sliceD w χ) (I ×ˢ univ) →
        ∀ p ∈ I ×ˢ (univ : Set (ℝ × ℝ)),
          sliceD (b :: w) χ p = fderiv ℝ (sliceD w χ) p (0, dir b) := by
      intro χ hχ p hp
      obtain ⟨t, x⟩ := p
      exact fderiv_slice hI hχ hp.1 x (dir b)
    have hD : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (sliceD w ψ) p (0, dir b)) (I ×ˢ univ) :=
      (hφ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    refine ⟨hD.congr (e1 hφ), fun p hp => ?_⟩
    have hnhds : I ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 p := hU.mem_nhds hp
    have s1 : Dt (sliceD (b :: w) ψ) p =
        fderiv ℝ (fun q => fderiv ℝ (sliceD w ψ) q (0, dir b)) p (1, 0) := by
      unfold Dt
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem hnhds (e1 hφ))]
    have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ (sliceD w ψ)) (I ×ˢ univ) :=
      hφ.fderiv_of_isOpen hU (by simp)
    have hd2 : HasFDerivAt (fderiv ℝ (sliceD w ψ)) (fderiv ℝ (fderiv ℝ (sliceD w ψ)) p) p :=
      ((hf1.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
    have s2 : ∀ v, fderiv ℝ (fun q => fderiv ℝ (sliceD w ψ) q v) p =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (sliceD w ψ)) p) :=
      fun v => ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd2).fderiv
    have sym : fderiv ℝ (fderiv ℝ (sliceD w ψ)) p (1, 0) (0, dir b) =
        fderiv ℝ (fderiv ℝ (sliceD w ψ)) p (0, dir b) (1, 0) :=
      ((hφ.contDiffAt hnhds).isSymmSndFDerivAt (by simp)).eq _ _
    have s3 : sliceD (b :: w) (Dt ψ) p =
        fderiv ℝ (fun q => fderiv ℝ (sliceD w ψ) q (1, 0)) p (0, dir b) := by
      rw [e1 hφ' p hp, Filter.EventuallyEq.fderiv_eq
        (Filter.eventuallyEq_of_mem hnhds (fun q hq => (hφt q hq).symm))]
      rfl
    rw [s1, s3, s2, s2]
    exact sym

/-- The time derivative of the `L²` norm of a space derivative. -/
lemma hasDerivAt_N2_slice (hI : IsOpen I) (hIc : Convex ℝ I)
    (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ)) (w : List Bool) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => N2 (pdw w (fun x => ψ (t, x))))
      (2 * ∫ z in Q, pdw w (fun x => ψ (t, x)) z * pdw w (fun x => Dt ψ (t, x)) z) t := by
  obtain ⟨hφ, hφt⟩ := sliceD_time hI w h
  have hφd := contDiffOn_Dt hI hφ
  have hsub : I ×ˢ Q ⊆ I ×ˢ (univ : Set (ℝ × ℝ)) := prod_mono subset_rfl (subset_univ _)
  have c1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => sliceD w ψ p) (I ×ˢ Q) :=
    hφ.continuousOn.mono hsub
  have c2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => Dt (sliceD w ψ) p) (I ×ˢ Q) :=
    hφd.continuousOn.mono hsub
  have hΦ : ContinuousOn (Function.uncurry fun (t : ℝ) (z : ℝ × ℝ) => sliceD w ψ (t, z) ^ 2)
      (I ×ˢ Q) := c1.pow 2
  have hΦ' : ContinuousOn (Function.uncurry fun (t : ℝ) (z : ℝ × ℝ) =>
      (2 * sliceD w ψ (t, z) * Dt (sliceD w ψ) (t, z)) • (ContinuousLinearMap.id ℝ ℝ))
      (I ×ˢ Q) :=
    ((continuousOn_const.mul c1).mul c2).smul continuousOn_const
  have hd : ∀ p ∈ I, ∀ y ∈ Q, HasFDerivWithinAt (fun p => sliceD w ψ (p, y) ^ 2)
      ((2 * sliceD w ψ (p, y) * Dt (sliceD w ψ) (p, y)) • (ContinuousLinearMap.id ℝ ℝ)) I p := by
    intro p hp y _
    have h1 := (hasDerivAt_time hI hφ hp y).pow 2
    have h2 := h1.hasFDerivAt.hasFDerivWithinAt (s := I)
    convert h2 using 1
    ext
    simp
  have key := hasFDerivWithinAt_setIntegral (μ := volume) hIc isCompact_Q hΦ hd hΦ' ht
  have key2 := (key.hasFDerivAt (hI.mem_nhds ht)).hasDerivAt
  have hint : IntegrableOn (fun z => (2 * sliceD w ψ (t, z) * Dt (sliceD w ψ) (t, z)) •
      (ContinuousLinearMap.id ℝ ℝ)) Q :=
    integrableOn_slice isCompact_Q hΦ' ht
  have e : (∫ z in Q, (2 * sliceD w ψ (t, z) * Dt (sliceD w ψ) (t, z)) •
      (ContinuousLinearMap.id ℝ ℝ)) 1 =
      2 * ∫ z in Q, pdw w (fun x => ψ (t, x)) z * pdw w (fun x => Dt ψ (t, x)) z := by
    rw [ContinuousLinearMap.integral_apply hint, ← integral_const_mul]
    refine setIntegral_congr_fun isCompact_Q.measurableSet fun z _ => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_one]
    rw [hφt (t, z) ⟨ht, mem_univ _⟩]
    simp only [sliceD]
    ring
  rw [e] at key2
  exact key2

/-- The time derivative of the Sobolev norms. -/
lemma hasDerivAt_Hs_slice (hI : IsOpen I) (hIc : Convex ℝ I)
    (h : ContDiffOn ℝ ∞ ψ (I ×ˢ univ)) (s : ℕ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => Hs s (fun x => ψ (t, x)))
      (2 * ∑ w ∈ words s,
        ∫ z in Q, pdw w (fun x => ψ (t, x)) z * pdw w (fun x => Dt ψ (t, x)) z) t := by
  unfold Hs
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum fun w _ => hasDerivAt_N2_slice hI hIc h w ht

end SQG
