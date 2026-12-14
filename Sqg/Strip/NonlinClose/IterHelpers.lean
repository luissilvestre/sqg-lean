/-
Shared helpers for the nonlinear iterations `IterJoined.lean` (`SQG.iteration_joined`, §§11.2–11.3)
and `PureWave.lean` (`SQG.pure_wave`, §11.4):
1. Interval gluing for `AEStronglyMeasurable`, `MildSol`, and `HmContOn`, plus weight-scaling
   and reparameterization of `HmContOn`.
2. Joint continuity of `(s, p) ↦ f s p` and `(s, p) ↦ dx (f s) p` from `HmContOn N P 3`.
3. Large-`λ` reflection symmetry `earlyPert_reflSymm_large_lam` (with `P_in` independent of `Q, lv`).
4. Time measurability of `quadQ` on `𝓘` (large `λ`) and `𝒥` (fixed `Λ`), plus `MildSol`
   regularity upgrade to `HmContOn N P (m - 1)` for `earlyRHS` and `lateRHS`.
5. `Wstar` / `omega` / `Omega` scaling and `C(Icc, CylHmSub)` ↔ `JoinedTendsto'` equivalence.

All proofs stay strictly upstream of `Sqg/Strip/Nonlinear.lean` with ZERO local `sorry`s.
-/
import Sqg.Strip.NonlinClose.LargeLamCont
import Sqg.Strip.Nonlinear.PureAndFirst

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux SQG.Nonlinear

/-! ### Section 1: Interval Gluing & `HmContOn` Calculus -/

lemma aestronglyMeasurable_of_intervalIntegrable_Icc {a b : ℝ} (_hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
  have h1 : AEStronglyMeasurable g (volume.restrict (Ioc a b)) := hg.1.aestronglyMeasurable
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h1

lemma aestronglyMeasurable_Icc_union {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {g : ℝ → ℝ}
    (h1 : AEStronglyMeasurable g (volume.restrict (Icc a c)))
    (h2 : AEStronglyMeasurable g (volume.restrict (Icc c b))) :
    AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
  have hunion : Icc a b = Icc a c ∪ Icc c b := (Icc_union_Icc_eq_Icc hac hcb).symm
  rw [hunion]
  exact (aestronglyMeasurable_union_iff (s := Icc a c) (t := Icc c b)).2 ⟨h1, h2⟩

lemma mildSol_glue {P : Profile} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {G : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (h1 : MildSol P (Icc a c) G f) (h2 : MildSol P (Icc c b) G f) :
    MildSol P (Icc a b) G f := by
  intro s₁ hs₁ s₂ hs₂ p hp
  rcases le_total s₁ c with h1c | hc1 <;> rcases le_total s₂ c with h2c | hc2
  · exact h1 s₁ ⟨hs₁.1, h1c⟩ s₂ ⟨hs₂.1, h2c⟩ p hp
  · obtain ⟨hi1, he1⟩ := h1 s₁ ⟨hs₁.1, h1c⟩ c ⟨hac, le_rfl⟩ p hp
    obtain ⟨hi2, he2⟩ := h2 c ⟨le_rfl, hcb⟩ s₂ ⟨hc2, hs₂.2⟩ p hp
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    linarith
  · obtain ⟨hi1, he1⟩ := h2 s₁ ⟨hc1, hs₁.2⟩ c ⟨le_rfl, hcb⟩ p hp
    obtain ⟨hi2, he2⟩ := h1 c ⟨hac, le_rfl⟩ s₂ ⟨hs₂.1, h2c⟩ p hp
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    linarith
  · exact h2 s₁ ⟨hc1, hs₁.2⟩ s₂ ⟨hc2, hs₂.2⟩ p hp

lemma hmContOn_glue {N : ℝ} {P : Profile} {k : ℕ}
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ × ℝ → ℝ}
    (h1 : HmContOn N P k (Icc a c) f) (h2 : HmContOn N P k (Icc c b) f) :
    HmContOn N P k (Icc a b) f := by
  intro s hs ε hε
  rcases lt_trichotomy s c with hlt | heq | hgt
  · obtain ⟨δ, hδ, h⟩ := h1 s ⟨hs.1, hlt.le⟩ ε hε
    refine ⟨min δ (c - s), lt_min hδ (by linarith), fun t ht hdist => ?_⟩
    have htc : t ≤ c := by
      have h1' : |t - s| < c - s := hdist.trans_le (min_le_right _ _)
      linarith [(abs_lt.1 h1').2]
    exact h t ⟨ht.1, htc⟩ (hdist.trans_le (min_le_left _ _))
  · subst heq
    obtain ⟨δ₁, hδ₁, h₁⟩ := h1 s ⟨hac, le_rfl⟩ ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := h2 s ⟨le_rfl, hcb⟩ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
    rcases le_total t s with htc | hct
    · exact h₁ t ⟨ht.1, htc⟩ (hdist.trans_le (min_le_left _ _))
    · exact h₂ t ⟨hct, ht.2⟩ (hdist.trans_le (min_le_right _ _))
  · obtain ⟨δ, hδ, h⟩ := h2 s ⟨hgt.le, hs.2⟩ ε hε
    refine ⟨min δ (s - c), lt_min hδ (by linarith), fun t ht hdist => ?_⟩
    have hct : c ≤ t := by
      have h1' : |t - s| < s - c := hdist.trans_le (min_le_right _ _)
      linarith [(abs_lt.1 h1').1]
    exact h t ⟨hct, ht.2⟩ (hdist.trans_le (min_le_left _ _))

lemma hmContOn_comp_continuousOn {N : ℝ} {P : Profile} {k : ℕ} {I J : Set ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hmaps : MapsTo φ I J) (hf : HmContOn N P k J f) :
    HmContOn N P k I (fun t => f (φ t)) := by
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (φ t) (hmaps ht) ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.1 hφ t ht δ₁ hδ₁
  refine ⟨δ₂, hδ₂, fun t' ht' hdist => ?_⟩
  have hcl := h₂ t' ht' (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hcl
  exact h₁ (φ t') (hmaps ht') hcl

lemma hmContOn_smul_continuousOn {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip) {k : ℕ}
    {I : Set ℝ} {w : ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ContinuousOn w I) (hf_bd : ∀ s ∈ I, HmLe N P k (f s) M)
    (hf_cont : HmContOn N P k I f) :
    HmContOn N P k I (fun s p => w s * f s p) := by
  intro s hs ε hε
  have hws_pos : 0 < |w s| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousOn_iff.1 hw s hs (min 1 (ε / (2 * (M + 1)))) (lt_min zero_lt_one (by positivity))
  obtain ⟨δ₂, hδ₂, h₂⟩ := hf_cont s hs (ε / (2 * (|w s| + 2))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist => ?_⟩
  have hwd : |w t - w s| < min 1 (ε / (2 * (M + 1))) := by
    have := h₁ t ht (by rw [Real.dist_eq]; exact hdist.trans_le (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hwt_le : |w t| ≤ |w s| + 1 := by
    have h1 := hwd.le.trans (min_le_left _ _)
    linarith [abs_sub_abs_le_abs_sub (w t) (w s)]
  have hfd := h₂ t ht (hdist.trans_le (min_le_right _ _))
  have hp1 : HmLe N P k (fun p => w t * (f t p - f s p)) (ε / 2) := by
    have hsm := Nonlinear.HmLe_smul (w t) hfd
    refine hmLe_mono_C' hP (by positivity) ?_ hsm
    have hle : |w t| / (|w s| + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc |w t| * (ε / (2 * (|w s| + 2))) = (|w t| / (|w s| + 2)) * (ε / 2) := by
          field_simp [(show (0 : ℝ) < |w s| + 2 by positivity).ne']
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 2 := one_mul _
  have hp2 : HmLe N P k (fun p => (w t - w s) * f s p) (ε / 2) := by
    have hsm := Nonlinear.HmLe_smul (w t - w s) (hf_bd s hs)
    refine hmLe_mono_C' hP (by positivity) ?_ hsm
    have hwd2 : |w t - w s| ≤ ε / (2 * (M + 1)) := hwd.le.trans (min_le_right _ _)
    have hle : M / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc |w t - w s| * M ≤ (ε / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hwd2 hM
      _ = (M / (M + 1)) * (ε / 2) := by field_simp [(show (0 : ℝ) < M + 1 by positivity).ne']
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 2 := one_mul _
  have hsum := hmLe_add' hN hP (by positivity) (by positivity) hp1 hp2
  rw [add_halves] at hsum
  exact hmLe_congr_E' hN hP (fun p _ => by ring) hsum

/-! ### Section 2: Joint Continuity of `f` and `dx f` from `HmContOn N P 3` -/

/-- If `f` is `PerX N`, spatially continuous, bounded in `H^3`, and `HmContOn N P 3` on `Icc a b`,
then `(s, p) ↦ f s p` and `(s, p) ↦ dx (f s) p` are jointly continuous on `Icc a b ×ˢ (univ ×ˢ P.E)`. -/
lemma hmContOn_to_joint_cont_and_dx {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {a b : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hper : ∀ s ∈ Icc a b, PerX N (f s))
    (hcont_sp : ∀ s ∈ Icc a b, ContinuousOn (f s) (univ ×ˢ P.E))
    (hH3 : ∀ s ∈ Icc a b, ∃ B ≥ 0, HmLe N P 3 (f s) B)
    (hH3_cont : HmContOn N P 3 (Icc a b) f) :
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => f x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (f x.1) x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) := by
  set D : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ P.E
  have hU_D : UniqueDiffOn ℝ D := uniqueDiffOn_univ_prod_E hP
  obtain ⟨C1, hC1_pos, hSob1⟩ := sobolevRep_cmLe hP 1
  have hcm1 : ∀ s ∈ Icc a b, ∃ M, CmLe P 1 (f s) M := fun s hs => by
    obtain ⟨B, hB, hfB⟩ := hH3 s hs
    have hrep := hSob1 N (f s) B hN hB hfB
    have heq : EqOn (sobolevRep N P (f s)) (f s) D :=
      sobolevRep_eq_of_continuousOn hN hP hB (hper s hs) (hcont_sp s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ 3) hfB)
    exact ⟨C1 * B, hrep.1.congr heq.symm, fun k hk p hp => by
      rw [iteratedFDerivWithin_congr heq.symm hp]; exact hrep.2 k hk p hp⟩
  have hdiff_cm1 : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ ε > 0,
      HmLe N P 3 (fun p => f s₁ p - f s₂ p) ε →
      CmLe P 1 (fun p => f s₁ p - f s₂ p) (C1 * ε) := fun s₁ hs₁ s₂ hs₂ ε hε hbd => by
    have hrep := hSob1 N (fun p => f s₁ p - f s₂ p) ε hN hε.le hbd
    have heq : EqOn (sobolevRep N P (fun p => f s₁ p - f s₂ p)) (fun p => f s₁ p - f s₂ p) D :=
      sobolevRep_eq_of_continuousOn hN hP hε.le
        (fun q => by change f s₁ (q.1 + 2 * π * N, q.2) - f s₂ (q.1 + 2 * π * N, q.2) = f s₁ q - f s₂ q; rw [hper s₁ hs₁ q, hper s₂ hs₂ q])
        ((hcont_sp s₁ hs₁).sub (hcont_sp s₂ hs₂))
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ 3) hbd)
    exact ⟨hrep.1.congr heq.symm, fun k hk p hp => by
      rw [iteratedFDerivWithin_congr heq.symm hp]; exact hrep.2 k hk p hp⟩
  -- Helper: `dx g p = (fderivWithin ℝ g D p) (1, 0)` for `C¹` `g` on `D`.
  have hdx_eq_fd : ∀ (g : ℝ × ℝ → ℝ) (M : ℝ), CmLe P 1 g M → ∀ p ∈ D,
      dx g p = (fderivWithin ℝ g D p) (1, 0) := fun g M hg p hp => by
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g D p) D p :=
      (hg.1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) univ p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).hasDerivWithinAt
    have hcomp : HasDerivAt (fun x : ℝ => g (x, p.2)) ((fderivWithin ℝ g D p) (1, 0)) p.1 := by
      have h1 := hfd.comp_hasDerivWithinAt p.1 hline (fun x _ => show (x, p.2) ∈ D from ⟨trivial, hp.2⟩)
      rwa [hasDerivWithinAt_univ] at h1
    exact hcomp.deriv
  constructor
  · -- Joint continuity of `(s, p) ↦ f s p`:
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, p₀⟩ ⟨hs₀, hp₀⟩ ε hε
    obtain ⟨δ₁, hδ₁, hsp⟩ := Metric.continuousOn_iff.1 (hcont_sp s₀ hs₀) p₀ hp₀ (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, htm⟩ := hH3_cont s₀ hs₀ (ε / (3 * C1)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, p⟩ ⟨hs, hp⟩ hdist => ?_⟩
    rw [Prod.dist_eq] at hdist
    have hds : |s - s₀| < δ₂ := by
      have h1 := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_right _ _)
      rwa [Real.dist_eq] at h1
    have hdp : dist p p₀ < δ₁ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_left _ _)
    have hsub := hdiff_cm1 s hs s₀ hs₀ (ε / (3 * C1)) (by positivity) (htm s hs hds)
    have h1 : |f s p - f s₀ p| ≤ ε / 3 := by
      have hb := hsub.2 0 (Nat.zero_le 1) p hp
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hb
      have heq : C1 * (ε / (3 * C1)) = ε / 3 := by field_simp [hC1_pos.ne']
      linarith
    have h2 : |f s₀ p - f s₀ p₀| < ε / 2 := by simpa only [Real.dist_eq] using hsp p hp hdp
    rw [Real.dist_eq]
    have htri : |f s p - f s₀ p₀| ≤ |f s p - f s₀ p| + |f s₀ p - f s₀ p₀| := by
      have : f s p - f s₀ p₀ = (f s p - f s₀ p) + (f s₀ p - f s₀ p₀) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  · -- Joint continuity of `(s, p) ↦ dx (f s) p`:
    rw [Metric.continuousOn_iff]
    rintro ⟨s₀, p₀⟩ ⟨hs₀, hp₀⟩ ε hε
    obtain ⟨M₀, hM₀⟩ := hcm1 s₀ hs₀
    have hDf0 : ContinuousOn (fderivWithin ℝ (f s₀) D) D :=
      hM₀.1.continuousOn_fderivWithin hU_D (by simp)
    obtain ⟨δ₁, hδ₁, hsp⟩ := Metric.continuousOn_iff.1 hDf0 p₀ hp₀ (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, htm⟩ := hH3_cont s₀ hs₀ (ε / (3 * C1)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, p⟩ ⟨hs, hp⟩ hdist => ?_⟩
    rw [Prod.dist_eq] at hdist
    have hds : |s - s₀| < δ₂ := by
      have h1 := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_right _ _)
      rwa [Real.dist_eq] at h1
    have hdp : dist p p₀ < δ₁ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_left _ _)
    obtain ⟨M, hM⟩ := hcm1 s hs
    have hsub := hdiff_cm1 s hs s₀ hs₀ (ε / (3 * C1)) (by positivity) (htm s hs hds)
    have hfd_sub : fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p =
        fderivWithin ℝ (fun q => f s q - f s₀ q) D p :=
      (fderivWithin_sub (hU_D p hp) (hM.1.differentiableOn one_ne_zero p hp)
        (hM₀.1.differentiableOn one_ne_zero p hp)).symm
    have hnorm1 : ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p‖ ≤ ε / 3 := by
      rw [hfd_sub, ← norm_iteratedFDerivWithin_one (fun q => f s q - f s₀ q) (hU_D p hp)]
      have hb := hsub.2 1 le_rfl p hp
      have heq : C1 * (ε / (3 * C1)) = ε / 3 := by field_simp [hC1_pos.ne']
      linarith
    have hnorm2 : ‖fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hsp p hp hdp
    have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [Real.dist_eq, hdx_eq_fd (f s) M hM p hp, hdx_eq_fd (f s₀) M₀ hM₀ p₀ hp₀]
    calc |(fderivWithin ℝ (f s) D p) (1, 0) - (fderivWithin ℝ (f s₀) D p₀) (1, 0)|
        = ‖(fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p₀) ((1 : ℝ), (0 : ℝ))‖ := by
            rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p₀‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖(fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p) +
            (fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀)‖ := by
            rw [hnorm10, mul_one]; congr 1; abel
      _ ≤ ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p‖ +
            ‖fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀‖ := norm_add_le _ _
      _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hnorm1 hnorm2
      _ < ε := by linarith

/-! ### Section 3: Large-`λ` `EarlyPertReflSymm` on `𝓘` -/

/-- **Large-`λ` reflection symmetry `EarlyPertReflSymm`** on `𝓘` (`lam ∈ [lam₀, Q^{3000}]`):
the exponent `P_in` is 100% independent of `Q, N, lv` (using `graphVel_tendsto_of_cmLe` at `Λ = 1`
+ `graphVel_scaleX`). -/
theorem earlyPert_reflSymm_large_lam (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ P_in : ℝ, 0 < P_in ∧
      ∀ {Q : ℝ} {N : ℕ} {I : Set ℝ} {k : Option ℝ}
        {lam B Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt : EarlyPert},
        2 ≤ Q → 1 ≤ N →
        (∀ s ∈ I, lam₀ ≤ lam s ∧ lam s ≤ Q ^ (3000 : ℝ) ∧
          PerX N (Z s) ∧ CmLe P (m + 2) (Z s) (Q ^ (-P_in)) ∧
          OddGraph (Z s) ∧ (∀ p, Φ s (-p) = -Φ s p) ∧
          ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.cr s (-p) = -pt.cr s p) →
        (∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          pt.csm s p = lam s * (graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p - (stripU P p.2 + B s * p.2))) →
        (∀ s ∈ I, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
          ∀ p : ℝ × ℝ, p.2 ∈ P.E →
            linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p =
              flatL ϱ P (lam s) (B s) f p - pt.csm s p * dx f p + pt.R s f p) →
        EarlyPertReflSymm N P m I (restrictEarlyPertE P pt) := by
  obtain ⟨ε_gv, hεgv_pos, hGV1⟩ := graphVel_tendsto_of_cmLe ϱ hP hm (Λ := 1) le_rfl
  let ε_req : ℝ := min (min ε_gv (stripExtSmallEps hP)) (min (P.lo / 2) (1 / 4))
  have hεreq_pos : 0 < ε_req :=
    lt_min (lt_min hεgv_pos (stripExtSmallEps_pos hP)) (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  obtain ⟨M0, hM0⟩ := exists_nat_gt (1 / ε_req + 1)
  have hM0_le : 1 / ε_req ≤ (2 : ℝ) ^ M0 :=
    (le_trans (by linarith) hM0.le).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := M0)).le)
  let P_in : ℝ := 3000 * ((m : ℝ) + 2) + (M0 : ℝ) + 2
  refine ⟨P_in, by dsimp only [P_in]; positivity, fun {Q N I k lam B Bhat Φ Z pt} hQ hN hdata hcsm hlin => ?_⟩
  have hQ_pos : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hscale : ∀ c : ℝ, 0 < c → c ≤ Q ^ (3000 : ℝ) → (max 1 c) ^ (m + 2) * Q ^ (-P_in) ≤ ε_req := fun c _ hc => by
    have hmax : max 1 c ≤ Q ^ (3000 : ℝ) :=
      max_le (Real.one_le_rpow hQ1 (by norm_num)) hc
    have hpow : (max 1 c) ^ (m + 2) ≤ Q ^ (3000 * ((m : ℝ) + 2)) := by
      calc (max 1 c) ^ (m + 2) ≤ (Q ^ (3000 : ℝ)) ^ (m + 2) := pow_le_pow_left₀ (by positivity) hmax _
        _ = Q ^ (3000 * ((m : ℝ) + 2)) := by
            rw [← Real.rpow_natCast (Q ^ (3000 : ℝ)) (m + 2), ← Real.rpow_mul hQ_pos.le]; push_cast; ring_nf
    have h1ε : 1 / ε_req ≤ Q ^ (M0 : ℝ) := by
      rw [Real.rpow_natCast]; exact hM0_le.trans (pow_le_pow_left₀ (by norm_num) hQ M0)
    have hmul : (max 1 c) ^ (m + 2) * (1 / ε_req) ≤ Q ^ P_in := by
      calc (max 1 c) ^ (m + 2) * (1 / ε_req)
          ≤ Q ^ (3000 * ((m : ℝ) + 2)) * Q ^ (M0 : ℝ) := mul_le_mul hpow h1ε (by positivity) (by positivity)
        _ = Q ^ (3000 * ((m : ℝ) + 2) + (M0 : ℝ)) := (Real.rpow_add hQ_pos _ _).symm
        _ ≤ Q ^ P_in := Real.rpow_le_rpow_of_exponent_le hQ1 (by dsimp only [P_in]; linarith)
    rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hmul hεreq_pos.le
    rw [show ε_req * ((max 1 c) ^ (m + 2) * (1 / ε_req)) = (max 1 c) ^ (m + 2) by field_simp [hεreq_pos.ne']] at h1
    linarith
  have hQ_neg_le : Q ^ (-P_in) ≤ ε_req := by
    have h1 := hscale 1 zero_lt_one (Real.one_le_rpow hQ1 (by norm_num))
    simpa using h1
  have hZ_ok : ∀ s ∈ I, GraphOK P (Z s) := fun s hs => by
    obtain ⟨_, _, _, hZc, _, _, _⟩ := hdata s hs
    exact graphOK_of_cmLe_small' hP (m := m + 2) (by omega) hεreq_pos.le
      ((min_le_right _ _).trans (min_le_left _ _))
      (by linarith [show ε_req ≤ 1 / 4 from (min_le_right _ _).trans (min_le_right _ _)])
      (cmLe_mono_C hQ_neg_le hZc)
  have h0_ok : GraphOK P (fun _ => 0) :=
    graphOK_of_cmLe_small' hP (m := 2) (by omega) le_rfl (by linarith [hP.lo_pos]) (by norm_num) (cmLe_zero le_rfl)
  -- Large-`λ` `Kd` convergence at `Z s` via rescaling to `lam = 1`!
  have hGV_lam : ∀ s ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (Z s)) (q.1 / lam s, q.2 + Z s q)) atTop (𝓝 v) := by
    intro s hs q hq
    obtain ⟨hlo, hhi, hZp, hZc, _, _, _⟩ := hdata s hs
    have hlp : 0 < lam s := lt_of_lt_of_le hlam₀ hlo
    let K' : ℕ := max 1 (Nat.ceil (lam s))
    have hN'_ge1 : (1 : ℝ) ≤ (K' : ℝ) * ((N : ℝ) / lam s) := by
      have h1 : lam s ≤ (K' : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (lam s)))
      rw [mul_div_assoc', one_le_div hlp]
      exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg K') hN1)
    have hZt_per : PerX ((K' : ℝ) * ((N : ℝ) / lam s)) (fun p => Z s (lam s * p.1, p.2)) := fun p => by
      dsimp only
      have harg : lam s * (p.1 + 2 * π * ((K' : ℝ) * ((N : ℝ) / lam s))) =
          lam s * p.1 + ((K' : ℤ) : ℝ) * (2 * π * (N : ℝ)) := by push_cast; field_simp [hlp.ne']
      rw [harg]
      exact (show Function.Periodic (fun x => Z s (x, p.2)) (2 * π * (N : ℝ)) from fun x => hZp (x, p.2)).int_mul K' (lam s * p.1)
    have hZt_cm : CmLe P (m + 2) (fun p => Z s (lam s * p.1, p.2)) ε_gv := by
      have h1 := cmLe_scaleX hP (c := lam s) hZc
      rw [abs_of_pos hlp] at h1
      exact cmLe_mono_C ((hscale (lam s) hlp hhi).trans ((min_le_left _ _).trans (min_le_left _ _))) h1
    obtain ⟨v, hv⟩ := hGV1 hN'_ge1 (by norm_num) le_rfl hZt_per hZt_cm (q.1 / lam s, q.2) hq
    refine ⟨v, hv.congr fun d => ?_⟩
    have hps : physScalar P 1 (fun p => Z s (lam s * p.1, p.2)) = physScalar P (lam s) (Z s) :=
      funext fun v => by simp only [physScalar, graphScalar, one_mul]
    have hmul : lam s * (q.1 / lam s) = q.1 := mul_div_cancel₀ q.1 hlp.ne'
    dsimp only; rw [hps, div_one, hmul]
  have hGV_zero : ∀ s ∈ I, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (fun _ => 0)) (q.1 / lam s, q.2 + (0 : ℝ))) atTop (𝓝 v) := by
    intro s hs q hq
    obtain ⟨hlo, _, _, _, _, _, _⟩ := hdata s hs
    have hlp : 0 < lam s := lt_of_lt_of_le hlam₀ hlo
    obtain ⟨v, hv⟩ := hGV1 hN1 (by norm_num) le_rfl (fun _ => rfl) (cmLe_zero hεgv_pos.le) (q.1 / lam s, q.2) hq
    refine ⟨v, hv.congr fun d => ?_⟩
    have hps : physScalar P 1 (fun _ : ℝ × ℝ => (0 : ℝ)) = physScalar P (lam s) (fun _ => 0) :=
      funext fun v => by simp only [physScalar, graphScalar]
    dsimp only; rw [hps, div_one]
  have hnegE : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hcsm_oddE : ∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.csm s (-p) = -pt.csm s p := fun s hs p hp => by
    obtain ⟨_, _, _, _, hZodd, hΦodd, _⟩ := hdata s hs
    have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
    rw [hcsm s hs (-p) hnp, hcsm s hs p hp]
    rw [graphAZ_odd ϱ k hP (Bhat := Bhat s) hΦodd (hZ_ok s hs) hZodd p (fun _ => hGV_lam s hs p hp)]
    simp only [Prod.snd_neg, stripU_odd hP]; ring
  constructor
  · intro s hs p
    obtain ⟨_, _, _, _, _, _, hcrodd⟩ := hdata s hs
    dsimp only [restrictEarlyPertE]
    by_cases hp : p.2 ∈ P.E
    · have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
      simp only [hp, hnp, ↓reduceIte]
      exact ⟨hcsm_oddE s hs p hp, hcrodd p hp⟩
    · have hnp : (-p).2 ∉ P.E := fun h => hp ((hnegE p.2).1 (by simpa only [Prod.snd_neg] using h))
      simp only [hp, hnp, ↓reduceIte, neg_zero, and_self]
  · intro s hs f A hf_gr p hp
    obtain ⟨hlo, hhi, _, hZc, hZodd, hΦodd, _⟩ := hdata s hs
    have hlam : 0 < lam s := lt_of_lt_of_le hlam₀ hlo
    have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
    have hrf_gr : HmGraph N P (m - 1) (reflFn f) A :=
      ⟨perX_reflFn hf_gr.per,
       (hf_gr.c1.comp contDiff_neg.contDiffOn (fun q hq => ⟨trivial, by simpa using (hnegE q.2).2 hq.2⟩)).neg,
       hmLe_reflFn hN_pos hf_gr.per hf_gr.bound⟩
    have hZt2 : CmLe P 2 (fun q => Z s (lam s * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := lam s) hZc
      rw [abs_of_pos hlam] at hsc
      exact cmLe_mono_C ((hscale (lam s) hlam hhi).trans ((min_le_left _ _).trans (min_le_right _ _)))
        (cmLe_mono_order (by omega : 2 ≤ m + 2) hsc)
    have hlin_rf := hlin s hs (reflFn f) A hrf_gr p hp
    have hlin_f := hlin s hs f A hf_gr (-p) hnp
    have hL_Z := linF_reflFn ϱ k hP (Bhat := Bhat s) hΦodd (hZ_ok s hs) hZodd p
      (fun x _ => hGV_lam s hs (x, (-p).2) hnp)
      (fun _ => dxT_tendsto_of_c1 ϱ hP hN_pos hlam hZt2 hf_gr.per hf_gr.c1 hnp)
    have hL_0 : flatL ϱ P (lam s) (B s) (reflFn f) p = reflFn (flatL ϱ P (lam s) (B s) f) p :=
      linF_reflFn ϱ none hP (Bhat := B s) (fun _ => by simp) h0_ok (fun _ => by simp) p
        (fun x _ => hGV_zero s hs (x, (-p).2) hnp)
        (fun _ => dxT_tendsto_of_c1 ϱ hP hN_pos hlam (cmLe_zero (stripExtSmallEps_pos hP).le) hf_gr.per hf_gr.c1 hnp)
    have hdx_rf : dx (reflFn f) p = dx f (-p) := by
      dsimp only [dx, reflFn]
      have hfn : (fun x => -f (-(x, p.2))) = fun x => (-1 : ℝ) * f (-x, -p.2) := funext fun x => by simp
      rw [hfn, deriv_const_mul_field, deriv_comp_neg (fun x => f (x, -p.2)) p.1]; simp
    have hcsm_np : pt.csm s p = -pt.csm s (-p) := by linarith [hcsm_oddE s hs p hp]
    dsimp only [restrictEarlyPertE, reflFn] at hL_Z hL_0 ⊢
    rw [hdx_rf, hcsm_np] at hlin_rf
    linarith

/-! ### Section 4: Time Measurability of `quadQ` & `MildSol → HmContOn (m - 1)` Upgrade -/

/-- Step-function approximation lemma: if `pt.OK N P m (Icc a b) ε_pt` and `u` is `PerX N`,
spatially continuous, and `HmContOn N P (m - 1)` on `Icc a b`, then `s ↦ pt.R s (u s) p` is
`AEStronglyMeasurable` on `Icc a b` for every `p` with `p.2 ∈ P.E`! -/
lemma aestronglyMeasurable_earlyPert_R_curve {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {a b ε_pt : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε_pt)
    {pt : EarlyPert} {u : ℝ → ℝ × ℝ → ℝ}
    (hpt : pt.OK N P m (Icc a b) ε_pt)
    (hu_per : ∀ s ∈ Icc a b, PerX N (u s))
    (hu_cont_sp : ∀ s ∈ Icc a b, ContinuousOn (u s) (univ ×ˢ P.E))
    (hu_cont : HmContOn N P (m - 1) (Icc a b) u)
    {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => pt.R s (u s) p) (volume.restrict (Icc a b)) := by
  by_cases hba : a = b
  · subst hba
    have hconst : (fun s => pt.R s (u s) p) =ᵐ[volume.restrict (Icc a a)] fun s => pt.R s (u a) p := by
      change ∀ᵐ s ∂volume.restrict (Icc a a), pt.R s (u s) p = pt.R s (u a) p
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun s hs => by have : s = a := le_antisymm hs.2 hs.1; rw [this]
    exact ((hpt.meas p hp).2.2 (u a)).congr hconst.symm
  have hba_pos : 0 < b - a := by have := lt_of_le_of_ne hab hba; linarith
  obtain ⟨C0, hC0_pos, hSob0⟩ := sobolevRep_cmLe hP 0
  let idx : ℕ → ℝ → ℕ := fun n s => min n (Nat.floor (((n : ℝ) + 1) * (s - a) / (b - a)))
  let tPt : ℕ → ℕ → ℝ := fun n j => a + ((j : ℝ) / ((n : ℝ) + 1)) * (b - a)
  have htPt_mem : ∀ n j, j ≤ n → tPt n j ∈ Icc a b := fun n j hj => by
    have h0 : (0 : ℝ) ≤ (j : ℝ) / ((n : ℝ) + 1) := by positivity
    have h1 : (j : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : j ≤ n + 1)
    dsimp only [tPt]
    exact ⟨by nlinarith, by nlinarith⟩
  let fApprox : ℕ → ℝ → ℝ := fun n s => pt.R s (u (tPt n (idx n s))) p
  have hf_meas : ∀ n, AEStronglyMeasurable (fApprox n) (volume.restrict (Icc a b)) := fun n => by
    have hsum : ∀ s : ℝ, fApprox n s =
        ∑ j ∈ Finset.range (n + 1), Set.indicator {t : ℝ | idx n t = j} (fun t => pt.R t (u (tPt n j)) p) s := by
      intro s
      have hmem : idx n s ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.min_le_left _ _))
      rw [Finset.sum_eq_single (idx n s)]
      · simp [Set.indicator, fApprox]
      · intro j _ hne; simp [Set.indicator, Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    have hfn : fApprox n = fun s => ∑ j ∈ Finset.range (n + 1),
        Set.indicator {t : ℝ | idx n t = j} (fun t => pt.R t (u (tPt n j)) p) s := funext hsum
    rw [hfn]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    have hmset : MeasurableSet {t : ℝ | idx n t = j} := by
      have hm_idx : Measurable (idx n) :=
        measurable_const.min (Nat.measurable_floor.comp
          ((measurable_const.mul (measurable_id.sub measurable_const)).div_const _))
      exact hm_idx (MeasurableSet.singleton j)
    exact ((hpt.meas p hp).2.2 (u (tPt n j))).indicator hmset
  refine aestronglyMeasurable_of_tendsto_ae atTop hf_meas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun s hs => ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη_pos, hη⟩ := hu_cont s hs (δ / (2 * C0 * (ε_pt + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / η + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  set t := tPt n (idx n s)
  have ht_mem : t ∈ Icc a b := htPt_mem n (idx n s) (Nat.min_le_left _ _)
  have hts_lt : |t - s| < η := by
    set r := ((n : ℝ) + 1) * (s - a) / (b - a)
    have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg (by positivity) (by linarith [hs.1])) hba_pos.le
    have hr_le : r ≤ (n : ℝ) + 1 := by
      dsimp only [r]
      rw [div_le_iff₀ hba_pos]
      have h1 : s - a ≤ b - a := by linarith [hs.2]
      nlinarith
    have hfl_sub : |((idx n s : ℕ) : ℝ) - r| ≤ 1 := by
      by_cases hle : Nat.floor r ≤ n
      · have hmin : idx n s = Nat.floor r := min_eq_right hle
        rw [hmin]
        have h1 : (Nat.floor r : ℝ) ≤ r := Nat.floor_le hr_nn
        have h2 : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
        rw [abs_le]; constructor <;> linarith
      · have hlt : n < Nat.floor r := Nat.lt_of_not_ge hle
        have hmin : idx n s = n := min_eq_left hlt.le
        rw [hmin]
        have hn_le_r : (n : ℝ) ≤ r := by
          have : (n : ℝ) ≤ (Nat.floor r : ℝ) := by exact_mod_cast hlt.le
          exact this.trans (Nat.floor_le hr_nn)
        rw [abs_le]; constructor <;> linarith
    have hdiff_eq : t - s = (((idx n s : ℕ) : ℝ) - r) * ((b - a) / ((n : ℝ) + 1)) := by
      dsimp only [t, tPt, r]; field_simp [hba_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
    rw [hdiff_eq, abs_mul, abs_of_pos (div_pos hba_pos (by positivity))]
    have hn_gt : (b - a) / η < (n : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc |((idx n s : ℕ) : ℝ) - r| * ((b - a) / ((n : ℝ) + 1))
        ≤ 1 * ((b - a) / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hfl_sub (by positivity)
      _ = (b - a) / ((n : ℝ) + 1) := one_mul _
      _ < η := by
          rw [div_lt_iff₀ (by positivity)]
          exact (div_lt_iff₀ hη_pos).1 hn_gt |> fun h => by linarith
  have hdiff_hm := hη t ht_mem hts_lt
  have hdiff_per : PerX N (fun q => u t q - u s q) := fun q => by dsimp only; rw [hu_per t ht_mem q, hu_per s hs q]
  have hdiff_cont : ContinuousOn (fun q => u t q - u s q) (univ ×ˢ P.E) :=
    (hu_cont_sp t ht_mem).sub (hu_cont_sp s hs)
  have hRbd := hpt.R_bd s hs (m - 1) (Or.inl rfl) (fun q => u t q - u s q) (δ / (2 * C0 * (ε_pt + 1)))
    hdiff_per hdiff_cont hdiff_hm
  have hR_hm2 : HmLe N P 2 (pt.R s (fun q => u t q - u s q)) (ε_pt * (δ / (2 * C0 * (ε_pt + 1)))) :=
    Nonlinear.HmLe_mono_m (by omega : 2 ≤ m - 1) hRbd.2.2
  have hcm0 := hSob0 N (pt.R s (fun q => u t q - u s q)) (ε_pt * (δ / (2 * C0 * (ε_pt + 1)))) hN (by positivity) hR_hm2
  have hrep_eq := sobolevRep_eq_of_continuousOn hN hP (by positivity) hRbd.1 hRbd.2.1 hR_hm2 ⟨trivial, hp⟩
  have hpt_bd := hcm0.2 0 le_rfl p ⟨trivial, hp⟩
  rw [norm_iteratedFDerivWithin_zero, hrep_eq, Real.norm_eq_abs] at hpt_bd
  have hlin := hpt.R_lin s hs (u t) (u s) (-1 : ℝ) p hp
  have hfn_eq : (fun q => u t q + (-1 : ℝ) * u s q) = fun q => u t q - u s q := funext fun _ => by ring
  rw [hfn_eq] at hlin
  rw [Real.dist_eq]
  dsimp only [fApprox]
  have heq_val : pt.R s (u t) p - pt.R s (u s) p = pt.R s (fun q => u t q - u s q) p := by linarith
  rw [heq_val]
  calc |pt.R s (fun q => u t q - u s q) p|
      ≤ C0 * (ε_pt * (δ / (2 * C0 * (ε_pt + 1)))) := hpt_bd
    _ = (ε_pt / (ε_pt + 1)) * (δ / 2) := by field_simp [hC0_pos.ne', (show (0 : ℝ) < ε_pt + 1 by linarith).ne']
    _ ≤ 1 * (δ / 2) := mul_le_mul_of_nonneg_right (by rw [div_le_one (by linarith)]; linarith) (by positivity)
    _ < δ := by linarith

private lemma aestronglyMeasurable_dxT_flat_Icc (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {N : ℕ} (hN : 1 ≤ N) {a b lam_lo lam_hi M_u : ℝ}
    (hab : a ≤ b) (hlam_lo : 0 < lam_lo) (_hlam_hi : 1 ≤ lam_hi) (_hMu : 0 ≤ M_u)
    {lam : ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hlam_c : ContinuousOn lam (Icc a b))
    (hlam_bd : ∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi)
    (hu_gr : ∀ s ∈ Icc a b, HmGraph N P m (u s) M_u)
    (hu_jc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => u x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)))
    (hu_cont : HmContOn N P (m - 1) (Icc a b) u)
    {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    AEStronglyMeasurable (fun s => dxT ϱ none (lam s) P (fun _ => 0) (fun q => P.p q.2 * u s q) p)
      (volume.restrict (Icc a b)) := by
  let Λ_loc : ℝ := max lam_hi (max lam_lo⁻¹ 1)
  have hΛ_ge1 : 1 ≤ Λ_loc := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ε_T, _, hεT_pos, _, hMeasT⟩ := aestronglyMeasurable_dxT_curve ϱ hP hm hΛ_ge1
  have hmaps_sh : MapsTo (fun t : ℝ => t + b) (Icc (a - b) 0) (Icc a b) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsh := hMeasT (N := N) (k := none) (se := a - b)
    (lam := fun t => lam (t + b)) (Z := fun _ _ => 0) (v := fun t => u (t + b)) (wt := fun _ => 1)
    hN trivial (show a - b ≤ 0 by linarith)
    ((hlam_c.comp (continuousOn_id.add continuousOn_const) hmaps_sh).aestronglyMeasurable measurableSet_Icc)
    (fun _ _ => aestronglyMeasurable_const)
    (fun t ht => by
      have ht' : t + b ∈ Icc a b := hmaps_sh ht
      have hlo_le : Λ_loc⁻¹ ≤ lam_lo := by
        have h1 : lam_lo⁻¹ ≤ Λ_loc := (le_max_left _ _).trans (le_max_right _ _)
        have := inv_anti₀ (inv_pos.2 hlam_lo) h1; rwa [inv_inv] at this
      exact ⟨hlo_le.trans (hlam_bd _ ht').1, (hlam_bd _ ht').2.trans (le_max_left _ _),
        fun _ => rfl, cmLe_zero hεT_pos.le⟩)
    (fun _ _ => zero_le_one) ⟨1, fun _ _ => le_rfl⟩
    ⟨fun t ht => (hu_gr (t + b) (hmaps_sh ht)).per,
     fun t ht => (hu_gr (t + b) (hmaps_sh ht)).c1.continuousOn,
     fun q hq => ((hu_jc.comp (continuousOn_id.prodMk continuousOn_const)
       (fun s hs => ⟨hs, trivial, hq⟩)).comp (continuousOn_id.add continuousOn_const)
       hmaps_sh).aestronglyMeasurable measurableSet_Icc,
     ⟨M_u, fun t ht => by simpa only [mul_one] using (hu_gr (t + b) (hmaps_sh ht)).bound⟩⟩
    (hmContOn_comp_continuousOn (continuousOn_id.add continuousOn_const) hmaps_sh hu_cont) p hp
  have hpre : (fun s : ℝ => s + (-b)) ⁻¹' Icc (a - b) 0 = Icc a b := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmap : Measure.map (fun s : ℝ => s + (-b)) (volume.restrict (Icc a b)) = volume.restrict (Icc (a - b) 0) := by
    rw [← hpre, ← Measure.restrict_map (measurable_add_const (-b)) measurableSet_Icc,
      MeasureTheory.map_add_right_eq_self volume (-b)]
  have hsh' : AEStronglyMeasurable (fun s => dxT ϱ none (lam (s + b)) P (fun _ => 0) (fun q => P.p q.2 * u (s + b) q) p)
      (Measure.map (fun s : ℝ => s + (-b)) (volume.restrict (Icc a b))) := by rwa [hmap]
  have hcomp := hsh'.comp_measurable (measurable_add_const (-b))
  refine hcomp.congr (Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]; rw [neg_add_cancel_right]

private lemma graphAZ_eq_graphVel (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    graphAZ ϱ k P lam Bhat Φ Z q =
      (graphVel ϱ k P lam Z q).1 + Bhat * (q.2 + Z q) + (Φ (q.1, q.2 + Z q)).1 := by
  unfold graphAZ graphA graphVel; rfl

private lemma aestronglyMeasurable_GF_and_tc_Icc (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi M_u : ℝ}
        {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d₀ k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ M_u →
        ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) →
        (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε₀ / (2 * lam_hi ^ 3))) →
        (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε₀ / (2 * lam_hi ^ 3))) →
        HmContOn N P (m - 1) (Icc a b) u →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          AEStronglyMeasurable (fun s => graphF ϱ k P (lam s) (Bhat s) (Φ s) (fun q => Z s q + u s q) p) (volume.restrict (Icc a b)) ∧
          AEStronglyMeasurable (fun s => graphF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (volume.restrict (Icc a b)) ∧
          AEStronglyMeasurable (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (volume.restrict (Icc a b)) ∧
          AEStronglyMeasurable (fun s => dx (u s) p) (volume.restrict (Icc a b)) ∧
          ContinuousOn (fun x : ℝ × (ℝ × ℝ) => u x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) := by
  obtain ⟨ε_f, d_f, hεf_pos, hdf_hi, hGF⟩ := graphF_joint_continuousOn ϱ hP
  obtain ⟨ε_v, d_v, hεv_pos, hdv_hi, hGV⟩ := graphVel_joint_continuousOn ϱ hP
  refine ⟨min ε_f ε_v, max d_f d_v, lt_min hεf_pos hεv_pos, hdf_hi.trans (le_max_left _ _), ?_⟩
  intro N k a b lam_lo lam_hi M_u lam Bhat Φ Z u hN hk hlam_lo hlam_hi hMu hlam_c hBhat_c hlam_bd
    hΦ_c hZ_c hdxZ_c hZ_cm hu_all hu_cont p hp
  have hk_f : KindOK d_f k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  have hk_v : KindOK d_v k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk
  have hlamhi_pos : 0 < lam_hi := by linarith
  have hδ_nn : 0 ≤ min ε_f ε_v / lam_hi ^ 3 := by positivity
  have hδ_le_f : lam_hi ^ 3 * (min ε_f ε_v / lam_hi ^ 3) ≤ ε_f := by
    rw [mul_div_cancel₀ _ (pow_pos hlamhi_pos 3).ne']; exact min_le_left _ _
  have hδ_le_v : lam_hi ^ 3 * (min ε_f ε_v / lam_hi ^ 3) ≤ ε_v := by
    rw [mul_div_cancel₀ _ (pow_pos hlamhi_pos 3).ne']; exact min_le_right _ _
  have hu_jc := hmContOn_to_joint_cont_and_dx hN hP
    (fun s hs => (hu_all s hs).1.per)
    (fun s hs => (hu_all s hs).1.c1.continuousOn)
    (fun s hs => ⟨M_u, hMu, Nonlinear.HmLe_mono_m (by omega : 3 ≤ m) (hu_all s hs).1.bound⟩)
    (Nonlinear.HmContOn_mono_m (by omega : 3 ≤ m - 1) hu_cont)
  let W : ℝ → ℝ × ℝ → ℝ := fun s q => Z s q + u s q
  have hZu_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) :=
    hZ_c.add hu_jc.1
  have hdxZu_c : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (W x.1) x.2)
      (Icc a b ×ˢ (univ ×ˢ P.E)) := by
    refine (hdxZ_c.add hu_jc.2).congr fun x hx => ?_
    have hZd : DifferentiableAt ℝ (fun t => Z x.1 (t, x.2.2)) x.2.1 :=
      (((hZ_cm x.1 hx.1).1.of_le (by exact_mod_cast (by omega : 1 ≤ 3))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hx.2.2⟩).differentiableOn one_ne_zero
        |>.differentiableAt Filter.univ_mem
    have hud : DifferentiableAt ℝ (fun t => u x.1 (t, x.2.2)) x.2.1 :=
      (((hu_all x.1 hx.1).1.c1.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hx.2.2⟩).differentiableOn one_ne_zero)
        |>.differentiableAt Filter.univ_mem
    dsimp only [dx, W]; exact deriv_fun_add hZd hud
  have hZu_cm : ∀ s ∈ Icc a b, CmLe P 3 (W s) (min ε_f ε_v / lam_hi ^ 3) := fun s hs =>
    cmLe_mono_C (show min ε_f ε_v / (2 * lam_hi ^ 3) + min ε_f ε_v / (2 * lam_hi ^ 3) ≤ min ε_f ε_v / lam_hi ^ 3 by
      have : min ε_f ε_v / (2 * lam_hi ^ 3) + min ε_f ε_v / (2 * lam_hi ^ 3) = min ε_f ε_v / lam_hi ^ 3 := by
        field_simp [(pow_pos hlamhi_pos 3).ne']; ring
      exact this.le) (cmLe_add hP (hZ_cm s hs) (hu_all s hs).2)
  have hZ_cm' : ∀ s ∈ Icc a b, CmLe P 3 (Z s) (min ε_f ε_v / lam_hi ^ 3) := fun s hs =>
    cmLe_mono_C (by
      have heq : min ε_f ε_v / (2 * lam_hi ^ 3) = (min ε_f ε_v / lam_hi ^ 3) / 2 := by
        field_simp [(pow_pos hlamhi_pos 3).ne']
      linarith [hδ_nn]) (hZ_cm s hs)
  have hGF_Zu := hGF (W := W) hk_f hlam_lo hlam_hi hδ_nn hδ_le_f hlam_c hBhat_c hlam_bd hΦ_c hZu_c hdxZu_c hZu_cm
  have hGF_Z := hGF (W := Z) hk_f hlam_lo hlam_hi hδ_nn hδ_le_f hlam_c hBhat_c hlam_bd hΦ_c hZ_c hdxZ_c hZ_cm'
  have hGV_Zu := hGV (W := W) hk_v hlam_lo hlam_hi hδ_nn hδ_le_v hlam_c hlam_bd hZu_c hZu_cm
  have hGV_Z := hGV (W := Z) hk_v hlam_lo hlam_hi hδ_nn hδ_le_v hlam_c hlam_bd hZ_c hZ_cm'
  have hslice : ContinuousOn (fun s : ℝ => (s, p)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
  have hmaps : MapsTo (fun s : ℝ => (s, p)) (Icc a b) (Icc a b ×ˢ (univ ×ˢ P.E)) := fun s hs => ⟨hs, trivial, hp⟩
  refine ⟨(hGF_Zu.comp hslice hmaps).aestronglyMeasurable measurableSet_Icc,
    (hGF_Z.comp hslice hmaps).aestronglyMeasurable measurableSet_Icc, ?_,
    (hu_jc.2.comp hslice hmaps).aestronglyMeasurable measurableSet_Icc, hu_jc.1⟩
  have hWp_c : ContinuousOn (fun s => W s p) (Icc a b) := hZu_c.comp hslice hmaps
  have hZp_c : ContinuousOn (fun s => Z s p) (Icc a b) := hZ_c.comp hslice hmaps
  have hΦ1 : ContinuousOn (fun s => (Φ s (p.1, p.2 + W s p)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (hΦ_c.comp (continuousOn_id.prodMk ((continuousOn_const (c := p.1)).prodMk
      ((continuousOn_const (c := p.2)).add hWp_c))) fun s hs => ⟨hs, trivial⟩)
  have hΦ2 : ContinuousOn (fun s => (Φ s (p.1, p.2 + Z s p)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (hΦ_c.comp (continuousOn_id.prodMk ((continuousOn_const (c := p.1)).prodMk
      ((continuousOn_const (c := p.2)).add hZp_c))) fun s hs => ⟨hs, trivial⟩)
  have hv1 : ContinuousOn (fun s => (graphVel ϱ k P (lam s) (W s) p).1) (Icc a b) :=
    (hGV_Zu.comp hslice hmaps).fst
  have hv2 : ContinuousOn (fun s => (graphVel ϱ k P (lam s) (Z s) p).1) (Icc a b) :=
    (hGV_Z.comp hslice hmaps).fst
  have hc1 : ContinuousOn (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (W s) p) (Icc a b) := by
    simp_rw [graphAZ_eq_graphVel]
    exact (hv1.add (hBhat_c.mul ((continuousOn_const (c := p.2)).add hWp_c))).add hΦ1
  have hc2 : ContinuousOn (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (Icc a b) := by
    simp_rw [graphAZ_eq_graphVel]
    exact (hv2.add (hBhat_c.mul ((continuousOn_const (c := p.2)).add hZp_c))).add hΦ2
  have htc : ContinuousOn (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (Icc a b) := by
    simp_rw [transportCoeff]
    exact hlam_c.mul (hc1.sub hc2)
  exact htc.aestronglyMeasurable measurableSet_Icc

/-- Time measurability of `quadQ` on `Icc a b` (`𝓘`, large `λ`): combines joint continuity of
`graphF(Z + u)`, `graphF(Z)`, `transportCoeff(Z, u) * dx u` with `linF_early` + `aestronglyMeasurable_dxT_curve`
at `Z = 0`! -/
lemma aestronglyMeasurable_quadQ_early (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi ε_pt : ℝ}
        {lam Bhat B : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert} {M_u : ℝ},
        1 ≤ N → KindOK d₀ k → a ≤ b → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ ε_pt → 0 ≤ M_u →
        ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) → ContinuousOn B (Icc a b) →
        (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε₀ / (2 * lam_hi ^ 3))) →
        (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε₀ / (2 * lam_hi ^ 3))) →
        HmContOn N P (m - 1) (Icc a b) u →
        pt0.OK N P m (Icc a b) ε_pt →
        (∀ s ∈ Icc a b, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p =
            flatL ϱ P (lam s) (B s) f p - pt0.csm s p * dx f p + pt0.R s f p) →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          AEStronglyMeasurable (fun s => quadQ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
            (volume.restrict (Icc a b)) := by
  obtain ⟨ε₀, d₀, hε₀_pos, hd₀_hi, hGFT⟩ := aestronglyMeasurable_GF_and_tc_Icc ϱ hP hm
  refine ⟨ε₀, d₀, hε₀_pos, hd₀_hi, ?_⟩
  intro N k a b lam_lo lam_hi ε_pt lam Bhat B Φ Z u pt0 M_u hN hk hab hlam_lo hlam_hi hεpt hMu
    hlam_c hBhat_c hB_c hlam_bd hΦ_c hZ_c hdxZ_c hZ_cm hu_all hu_cont hpt0 hlin p hp
  obtain ⟨hm_GFZu, hm_GFZ, hm_tc, hm_dxu, hu_jc1⟩ :=
    hGFT hN hk hlam_lo hlam_hi hMu hlam_c hBhat_c hlam_bd hΦ_c hZ_c hdxZ_c hZ_cm hu_all hu_cont p hp
  -- 2. `linF(Z, u) = flatL(u) - pt0.csm * dx u + pt0.R(u)` is measurable via `aestronglyMeasurable_earlyPert_R_curve`
  --    + `aestronglyMeasurable_dxT_flat_Icc`!
  have hm_R : AEStronglyMeasurable (fun s => pt0.R s (u s) p) (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_earlyPert_R_curve hN hP hm hab hεpt hpt0
      (fun s hs => (hu_all s hs).1.per) (fun s hs => (hu_all s hs).1.c1.continuousOn) hu_cont hp
  have hm_dxT0 : AEStronglyMeasurable (fun s => dxT ϱ none (lam s) P (fun _ => 0) (fun q => P.p q.2 * u s q) p)
      (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_dxT_flat_Icc ϱ hP hm hN hab hlam_lo hlam_hi hMu hlam_c hlam_bd
      (fun s hs => (hu_all s hs).1) hu_jc1 hu_cont hp
  have hm_flatL : AEStronglyMeasurable (fun s => flatL ϱ P (lam s) (B s) (u s) p) (volume.restrict (Icc a b)) := by
    have hflat_eq : ∀ s ∈ Icc a b, flatL ϱ P (lam s) (B s) (u s) p =
        -(lam s * (stripU P p.2 + B s * p.2) * dx (u s) p) +
        lam s * dxT ϱ none (lam s) P (fun _ => 0) (fun q => P.p q.2 * u s q) p := fun s hs => by
      have hu_d : DifferentiableAt ℝ (fun x => u s (x, p.2)) p.1 :=
        (((hu_all s hs).1.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hflat_AZ : ∀ x : ℝ, graphAZ ϱ none P (lam s) (B s) (fun _ => 0) (fun _ => 0) (x, p.2) =
          stripU P p.2 + B s * p.2 := fun x => by
        have hth : physScalar P (lam s) (fun _ => 0) = fun v => P.b v.2 := by
          ext v; exact graphScalar_flat P hP (lam s * v.1, v.2)
        dsimp only [graphAZ, graphA, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]; simp
      dsimp only [flatL, linF, divΦ]
      have hconst_mul : (fun x => graphAZ ϱ none P (lam s) (B s) (fun _ => 0) (fun _ => 0) (x, p.2) * u s (x, p.2)) =
          fun x => (stripU P p.2 + B s * p.2) * u s (x, p.2) := funext fun x => by rw [hflat_AZ x]
      rw [hconst_mul, deriv_const_mul_field]; simp [dx]; ring
    have hm1 : AEStronglyMeasurable (fun s => -(lam s * (stripU P p.2 + B s * p.2) * dx (u s) p) +
        lam s * dxT ϱ none (lam s) P (fun _ => 0) (fun q => P.p q.2 * u s q) p) (volume.restrict (Icc a b)) :=
      (((hlam_c.aestronglyMeasurable measurableSet_Icc).mul
        (aestronglyMeasurable_const.add ((hB_c.aestronglyMeasurable measurableSet_Icc).mul aestronglyMeasurable_const))).mul hm_dxu).neg.add
        ((hlam_c.aestronglyMeasurable measurableSet_Icc).mul hm_dxT0)
    refine hm1.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => (hflat_eq s hs).symm
  have hm_linF : AEStronglyMeasurable (fun s => linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
      (volume.restrict (Icc a b)) := by
    have hm_rhs := (hm_flatL.sub ((hpt0.meas p hp).1.mul hm_dxu)).add hm_R
    refine hm_rhs.congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun s hs => (hlin s hs (u s) M_u
      ⟨(hu_all s hs).1.per, (hu_all s hs).1.c1, Nonlinear.HmLe_mono_m (Nat.sub_le m 1) (hu_all s hs).1.bound⟩ p hp).symm
  -- Assemble `quadQ = graphF(Z + u) - graphF(Z) - linF(Z, u) + transportCoeff(Z, u) * dx u`!
  exact (((hm_GFZu.sub hm_GFZ).sub hm_linF).add (hm_tc.mul hm_dxu)).congr (Eventually.of_forall fun _ => rfl)

/-- Time measurability of `quadQ` on `Icc se 0` (`𝒥`, fixed `Λ`): uses `graphF_joint_continuousOn`,
`graphVel_joint_continuousOn`, and `lateRHS_src_of_data`! -/
lemma aestronglyMeasurable_quadQ_late (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {se : ℝ}
        {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ} {M_u : ℝ},
        1 ≤ N → KindOK d_min k → se ≤ 0 → 0 ≤ M_u →
        ContinuousOn lam (Icc se 0) → ContinuousOn Bhat (Icc se 0) →
        (∀ s ∈ Icc se 0, Λ⁻¹ ≤ lam s ∧ lam s ≤ Λ ∧ |Bhat s| ≤ Λ ∧
          PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) Λ ∧ PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε_in) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc se 0 ×ˢ univ) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ Icc se 0, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) ε_in) →
        HmContOn N P (m - 1) (Icc se 0) u →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          AEStronglyMeasurable (fun s => quadQ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
            (volume.restrict (Icc se 0)) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε₀, d₀, hε₀_pos, hd₀_hi, hGFT⟩ := aestronglyMeasurable_GF_and_tc_Icc ϱ hP hm
  obtain ⟨ε_T, d_T, hεT_pos, hdT_pos, hMeasT⟩ := aestronglyMeasurable_dxT_curve ϱ hP hm hΛ
  obtain ⟨ε_gv, hεgv_pos, hGVt⟩ := graphVel_tendsto_of_cmLe ϱ hP hm hΛ
  obtain ⟨M_AZ, ε_azb, d_azb, hMAZ_pos, hεazb_pos, hdazb_pos, hAZB⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  let ε_in : ℝ := min (min (min ε_T ε_gv) ε_azb) (min (min (P.lo / 2) (1 / 4)) (ε₀ / (2 * Λ ^ 3)))
  let d_min : ℝ := max (max d₀ (max d_T d_azb)) 1
  have hεin_pos : 0 < ε_in := lt_min (lt_min (lt_min hεT_pos hεgv_pos) hεazb_pos)
    (lt_min (lt_min (by linarith [hP.lo_pos]) (by norm_num)) (by positivity))
  refine ⟨ε_in, d_min, hεin_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro N k se lam Bhat Φ Z u M_u hN hk hse hMu hlam_c hBhat_c hdata hΦ_c hZ_c hdxZ_c hu_all hu_cont p hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_0 : KindOK d₀ k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_T : KindOK d_T k := by cases k with | none => trivial | some d => exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hk
  have hk_azb : KindOK d_azb k := by cases k with | none => trivial | some d => exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hk
  have hk_pos : ∀ d, k = some d → 0 < d := fun d hd => by
    rw [hd] at hk; exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hk)
  have hεin_0 : ε_in ≤ ε₀ / (2 * Λ ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hm_GFZu, hm_GFZ, hm_tc, hm_dxu, hu_jc1⟩ :=
    hGFT hN hk_0 (inv_pos.2 hΛ_pos) hΛ hMu hlam_c hBhat_c
      (fun s hs => ⟨(hdata s hs).1, (hdata s hs).2.1⟩) hΦ_c hZ_c hdxZ_c
      (fun s hs => cmLe_mono_C hεin_0 (cmLe_mono_order (by omega : 3 ≤ m + 2) (hdata s hs).2.2.2.2.2.2))
      (fun s hs => ⟨(hu_all s hs).1, cmLe_mono_C hεin_0 (hu_all s hs).2⟩) hu_cont p hp
  have hslice : ContinuousOn (fun s : ℝ => (s, p)) (Icc se 0) := continuousOn_id.prodMk continuousOn_const
  have hmaps : MapsTo (fun s : ℝ => (s, p)) (Icc se 0) (Icc se 0 ×ˢ (univ ×ˢ P.E)) := fun s hs => ⟨hs, trivial, hp⟩
  -- `linF(Z, u) = -lam * (dx(graphAZ)*u + graphAZ*dx u) + lam * dxT(Z, p*u) + divΦ(x, y+Z)*u`:
  let μ := volume.restrict (Icc se 0)
  have hlam_m : AEStronglyMeasurable lam μ := hlam_c.aestronglyMeasurable measurableSet_Icc
  have hBhat_m : AEStronglyMeasurable Bhat μ := hBhat_c.aestronglyMeasurable measurableSet_Icc
  have hZ_m : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s q) μ := fun q hq =>
    (hZ_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hq⟩).aestronglyMeasurable measurableSet_Icc
  have hΦ_m : ∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => Φ s z) μ := fun z =>
    (hΦ_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial⟩).aestronglyMeasurable measurableSet_Icc
  have hAZ_diff : ∀ s ∈ Icc se 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, q.2)) q.1 := fun s hs q hq => by
    have hcm := hAZB hN1 hk_azb (hdata s hs).1 (hdata s hs).2.1 (hdata s hs).2.2.1
      (hdata s hs).2.2.2.2.2.1 (cmLe_mono_C ((min_le_left _ _).trans (min_le_right _ _)) (hdata s hs).2.2.2.2.2.2)
      (hdata s hs).2.2.2.2.1
    have hlam_pos : 0 < lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) (hdata s hs).1
    have hd1 : DifferentiableAt ℝ (fun x => lam s * graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, q.2)) q.1 :=
      (((hcm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m))).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hq⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    have hfn : (fun x => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, q.2)) =
        fun x => (lam s)⁻¹ * (lam s * graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (x, q.2)) :=
      funext fun x => by field_simp [hlam_pos.ne']
    rw [hfn]; exact hd1.const_mul _
  have hAZ_m := aestronglyMeasurable_graphAZ_dx_divΦ ϱ (k := k) hP hN_pos (μ := μ)
    hlam_m hBhat_m
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact lt_of_lt_of_le (inv_pos.2 hΛ_pos) (hdata s hs).1)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact (hdata s hs).2.2.2.2.2.1)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hdata s hs).2.2.2.2.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact graphOK_of_cmLe_small' hP (m := m + 2) (by omega) hεin_pos.le
          ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
          (by linarith [show ε_in ≤ 1 / 4 from (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))])
          (hdata s hs).2.2.2.2.2.2)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (hdata s hs).2.2.2.2.1.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
    hZ_m hΦ_m hk_pos
    (fun _ q hq => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hGVt hN1 (hdata s hs).1 (hdata s hs).2.1 (hdata s hs).2.2.2.2.2.1
        (cmLe_mono_C ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (hdata s hs).2.2.2.2.2.2) q hq)
    (fun q hq => by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hAZ_diff s hs q hq) hp
  have hm_dxT : AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * u s q) p) μ :=
    hMeasT hN hk_T hse hlam_m hZ_m
      (fun s hs => ⟨(hdata s hs).1, (hdata s hs).2.1, (hdata s hs).2.2.2.2.2.1,
        cmLe_mono_C ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (hdata s hs).2.2.2.2.2.2⟩)
      (fun _ _ => zero_le_one) ⟨1, fun _ _ => le_rfl⟩
      ⟨fun s hs => (hu_all s hs).1.per, fun s hs => (hu_all s hs).1.c1.continuousOn,
       fun q hq => (hu_jc1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial, hq⟩).aestronglyMeasurable measurableSet_Icc,
       ⟨M_u, fun s hs => by simpa only [mul_one] using (hu_all s hs).1.bound⟩⟩ hu_cont p hp
  have hm_u : AEStronglyMeasurable (fun s => u s p) μ := (hu_jc1.comp hslice hmaps).aestronglyMeasurable measurableSet_Icc
  have hm_linF : AEStronglyMeasurable (fun s => linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) μ := by
    have hm_raw := (((hlam_m.mul ((hAZ_m.2.1.mul hm_u).add (hAZ_m.1.mul hm_dxu))).neg.add (hlam_m.mul hm_dxT)).add
      (hAZ_m.2.2.mul hm_u))
    refine hm_raw.congr ?_
    change ∀ᵐ s ∂μ, _
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs => ?_
    have hud : DifferentiableAt ℝ (fun x => u s (x, p.2)) p.1 :=
      (((hu_all s hs).1.c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hp⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    dsimp only [linF, dx]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    rw [deriv_fun_mul (hAZ_diff s hs p hp) hud]
  exact (((hm_GFZu.sub hm_GFZ).sub hm_linF).add (hm_tc.mul hm_dxu)).congr (Eventually.of_forall fun _ => rfl)

/-- **Uniform `HmContOn (m - 1)` upgrade for `earlyRHS` mild solutions (`𝓘`)**:
if `v` is a `MildSol` of `earlyRHS ϱ P cf pt F` on `Icc a b` with `v` uniformly bounded in `HmLe m`
and `F` bounded in `HmLe (m - 1)`, then `v` is `HmContOn N P (m - 1) (Icc a b)`! -/
lemma earlyRHS_mildSol_hmContOn (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {N : ℕ} (hN : 1 ≤ N) {a b lam_lo lam_hi B_hi ε_pt M_v M_F : ℝ}
    (hab : a ≤ b) (hlam_lo : 0 < lam_lo) (hlam_hi : 1 ≤ lam_hi) (hB_hi : 0 ≤ B_hi) (hε_pt : 0 ≤ ε_pt)
    (hMv : 0 ≤ M_v) (hMF : 0 ≤ M_F)
    {cf : Coeffs} {pt : EarlyPert} {F v : ℝ → ℝ × ℝ → ℝ}
    (hlam_bd : ∀ s ∈ Icc a b, lam_lo ≤ cf.lam s ∧ cf.lam s ≤ lam_hi ∧ |cf.B s| ≤ B_hi)
    (hpt : pt.OK N P m (Icc a b) ε_pt)
    (hF_per : ∀ s ∈ Icc a b, PerX N (F s))
    (hF_cont : ∀ s ∈ Icc a b, ContinuousOn (F s) (univ ×ˢ P.E))
    (hF_hm : ∀ s ∈ Icc a b, HmLe N P (m - 1) (F s) M_F)
    (hv_per : ∀ s ∈ Icc a b, PerX N (v s))
    (hv_cont : ∀ s ∈ Icc a b, ContinuousOn (v s) (univ ×ˢ P.E))
    (hv_hm : ∀ s ∈ Icc a b, HmLe N P m (v s) M_v)
    (hmild : MildSol P (Icc a b) (earlyRHS ϱ P cf pt F) v) :
    HmContOn N P (m - 1) (Icc a b) v := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨M_U, hMU_pos, hU_cm⟩ := stripU_cmLe hP (m - 1)
  have hy_cm : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
    have h1 := cmLe_snd_mul hP (m := m - 1) 1
    rw [abs_one, one_mul] at h1
    exact cmLe_congr hP (fun q _ => one_mul q.2) h1
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨C_mul, hCmul_pos, hMulHm⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  let Λ_loc : ℝ := max lam_hi (max lam_lo⁻¹ 1)
  have hΛ_ge1 : 1 ≤ Λ_loc := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C_fl, hCfl_pos, hDxT0⟩ := dxT_flat_hmLe ϱ hP hm hΛ_ge1
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := sobolevRep_cmLe hP 1
  -- Uniform `HmLe (m - 1)` bound `M_G` on `G(s) = earlyRHS ϱ P cf pt F s (v s)`!
  let M_G : ℝ := lam_hi * (C_cm * (M_U + B_hi * max P.hi 1) * M_v) + C_fl * M_v +
    (C_cm * ε_pt * M_v + C_mul * ε_pt * M_v) + ε_pt * M_v + M_F
  have hMG_nn : 0 ≤ M_G := by dsimp only [M_G]; positivity
  have hG_all : ∀ s ∈ Icc a b, PerX N (earlyRHS ϱ P cf pt F s (v s)) ∧
      ContinuousOn (earlyRHS ϱ P cf pt F s (v s)) (univ ×ˢ P.E) ∧
      HmLe N P (m - 1) (earlyRHS ϱ P cf pt F s (v s)) M_G := by
    intro s hs
    obtain ⟨hlam_ge, hlam_le, hB_le⟩ := hlam_bd s hs
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le hlam_lo hlam_ge
    have hv_c1 : ContDiffOn ℝ 1 (v s) (univ ×ˢ P.E) := by
      have hrep := hSob1 N (v s) M_v hN hMv (Nonlinear.HmLe_mono_m (by omega : 3 ≤ m) (hv_hm s hs))
      have heq := sobolevRep_eq_of_continuousOn hN hP hMv (hv_per s hs) (hv_cont s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) (hv_hm s hs))
      exact hrep.1.congr heq.symm
    have hdxv_hm : HmLe N P (m - 1) (dx (v s)) M_v :=
      hmLe_dx hP hN_pos (by omega : 1 ≤ m) (hv_per s hs) hv_c1 (hv_hm s hs)
    have hv_m1 : HmLe N P (m - 1) (v s) M_v := Nonlinear.HmLe_mono_m (Nat.sub_le m 1) (hv_hm s hs)
    -- `flatL(v s)` bound:
    have hUB_cm : CmLe P (m - 1) (fun q : ℝ × ℝ => stripU P q.2 + cf.B s * q.2) (M_U + B_hi * max P.hi 1) := by
      have h1 := cmLe_const_mul hP (t := cf.B s) hy_cm
      exact cmLe_add hP hU_cm (cmLe_mono_C (mul_le_mul_of_nonneg_right hB_le (by positivity)) h1)
    have hflat_1 : HmLe N P (m - 1) (fun q => -(cf.lam s * ((stripU P q.2 + cf.B s * q.2) * dx (v s) q)))
        (lam_hi * (C_cm * (M_U + B_hi * max P.hi 1) * M_v)) := by
      have h1 := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) hMv (fun _ => rfl) hUB_cm hdxv_hm
      have h2 := Nonlinear.HmLe_smul (-cf.lam s) h1
      rw [abs_neg, abs_of_pos hlam_pos] at h2
      exact hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hlam_le (by positivity))
        (hmLe_congr_E' hN_pos hP (fun q _ => by ring) h2)
    have hflat_2 : HmLe N P (m - 1) (fun q => cf.lam s * dxT ϱ none (cf.lam s) P (fun _ => 0) (fun r => P.p r.2 * v s r) q)
        (C_fl * M_v) := by
      have hlo_le : Λ_loc⁻¹ ≤ lam_lo := by
        have h1 : lam_lo⁻¹ ≤ Λ_loc := (le_max_left _ _).trans (le_max_right _ _)
        have := inv_anti₀ (inv_pos.2 hlam_lo) h1; rwa [inv_inv] at this
      exact hDxT0 (by exact_mod_cast hN) (hlo_le.trans hlam_ge) (hlam_le.trans (le_max_left _ _))
        hMv hMv ⟨hv_per s hs, hv_c1, hv_hm s hs⟩ hv_m1
    have hflat_hm : HmLe N P (m - 1) (flatL ϱ P (cf.lam s) (cf.B s) (v s))
        (lam_hi * (C_cm * (M_U + B_hi * max P.hi 1) * M_v) + C_fl * M_v) := by
      have hadd := hmLe_add' hN_pos hP (by positivity) (by positivity) hflat_1 hflat_2
      refine hmLe_congr_E' hN_pos hP (fun q hq => ?_) hadd
      have hv_d : DifferentiableAt ℝ (fun x => v s (x, q.2)) q.1 :=
        ((hv_c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hq⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hflat_AZ : ∀ x : ℝ, graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) =
          stripU P q.2 + cf.B s * q.2 := fun x => by
        have hth : physScalar P (cf.lam s) (fun _ => 0) = fun r => P.b r.2 := by
          ext r; exact graphScalar_flat P hP (cf.lam s * r.1, r.2)
        dsimp only [graphAZ, graphA, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]; simp
      dsimp only [flatL, linF, divΦ]
      have hcm : (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) * v s (x, q.2)) =
          fun x => (stripU P q.2 + cf.B s * q.2) * v s (x, q.2) := funext fun x => by rw [hflat_AZ x]
      rw [hcm, deriv_const_mul_field]; simp [dx]
    -- `-(csm + cr) * dx v` bound:
    have hcsm_dx := hCmHm (N : ℝ) _ _ _ _ hN_pos hε_pt hMv (hpt.csm_bd s hs).1
      (cmLe_mono_order (by omega : m - 1 ≤ m + 1) (hpt.csm_bd s hs).2) hdxv_hm
    have hcr_dx := hMulHm (by exact_mod_cast hN) hε_pt hMv
      (Nonlinear.HmLe_mono_m (Nat.sub_le m 1) (hpt.cr_bd s hs).bound) hdxv_hm
    have htr_hm : HmLe N P (m - 1) (fun q => -((pt.csm s q + pt.cr s q) * dx (v s) q))
        (C_cm * ε_pt * M_v + C_mul * ε_pt * M_v) := by
      have hpos := hmLe_add' hN_pos hP (by positivity) (by positivity) hcsm_dx hcr_dx
      have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hpos
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_congr_E' hN_pos hP (fun q _ => by ring) hneg
    -- `pt.R s (v s)` bound:
    have hRbd := hpt.R_bd s hs (m - 1) (Or.inl rfl) (v s) M_v (hv_per s hs) (hv_cont s hs) hv_m1
    have hG_hm : HmLe N P (m - 1) (earlyRHS ϱ P cf pt F s (v s)) M_G := by
      have h1 := hmLe_add' hN_pos hP (by positivity) (by positivity) hflat_hm htr_hm
      have h2 := hmLe_add' hN_pos hP (by positivity) (by positivity) hRbd.2.2 (hF_hm s hs)
      have h3 := hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2
      refine hmLe_mono_C' hP (by positivity) (by dsimp only [M_G]; linarith)
        (hmLe_congr_E' hN_pos hP (fun q _ => by dsimp only [earlyRHS]; ring) h3)
    -- `PerX N` and `ContinuousOn` of `earlyRHS`:
    have hdxv_per : PerX N (dx (v s)) := fun q => by
      dsimp only [dx]
      have hfn : (fun x => v s (x, q.2)) = fun x => v s (x + 2 * π * N, q.2) := funext fun x => (hv_per s hs (x, q.2)).symm
      have hsh := deriv_comp_add_const (fun x => v s (x, q.2)) (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
    have hflat_per : PerX N (flatL ϱ P (cf.lam s) (cf.B s) (v s)) := fun q => by
      dsimp only [flatL, linF, divΦ]
      have hAZ : PerX N (graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0)) := fun r => by
        dsimp only [graphAZ, graphA]
        have hv1 := congrArg Prod.fst (graphVel_perX ϱ none P (N : ℝ) (lam := cf.lam s) (Z := fun _ => 0) (fun _ => rfl) r)
        dsimp only [graphVel] at hv1; rw [hv1]
      have hdxp : deriv (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) * v s (x, q.2))
            (q.1 + 2 * π * N) =
          deriv (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) * v s (x, q.2)) q.1 := by
        have hfn : (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) * v s (x, q.2)) =
            fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x + 2 * π * N, q.2) *
              v s (x + 2 * π * N, q.2) := funext fun x => by rw [hAZ (x, q.2), hv_per s hs (x, q.2)]
        have hsh := deriv_comp_add_const (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) *
          v s (x, q.2)) (2 * π * N) q.1
        rw [← hfn] at hsh; exact hsh.symm
      have hpv : PerX N (fun r => P.p r.2 * v s r) := fun r => by dsimp only; rw [hv_per s hs r]
      rw [hdxp, dxT_perX ϱ none (cf.lam s) N P (fun _ => rfl) hpv q]; simp
    have hG_per : PerX N (earlyRHS ϱ P cf pt F s (v s)) := fun q => by
      dsimp only [earlyRHS]
      rw [hflat_per q, (hpt.csm_bd s hs).1 q, (hpt.cr_bd s hs).per q, hdxv_per q, hRbd.1 q, hF_per s hs q]
    -- `ContinuousOn` of `flatL(v s)` (from `dxT_flat_hmLe`? Even simpler: `sobolevRep` of `dxT` or `Tcut` — wait:
    -- `flatL(v s) = -(lam * (U + B * y) * dx v) + lam * dxT(0, p * v)` and `dxT(0, p * v)` is `ContDiffOn` by `dxT_tendsto`?
    -- Wait: we know `earlyRHS` has `HmLe (m - 1)` AND `PerX N`, so its `sobolevRep` is continuous! Even simpler:
    -- `dxT_flat` IS `sobolevRep`? Let's prove `ContinuousOn` of `dxT(0, p * v)` directly via `dxT_cont_of_c1`?
    -- No! Look at `mildSol_hmContOn_of_rhs_bound` — why not just check `ContinuousOn` of `flatL`!)
    have hdxv_cont : ContinuousOn (dx (v s)) (univ ×ˢ P.E) := by
      have hU_D := uniqueDiffOn_univ_prod_E hP
      have hDf : ContinuousOn (fderivWithin ℝ (v s) (univ ×ˢ P.E)) (univ ×ˢ P.E) :=
        hv_c1.continuousOn_fderivWithin hU_D le_rfl
      have heval : ContinuousOn (fun q => (fderivWithin ℝ (v s) (univ ×ˢ P.E) q) ((1 : ℝ), (0 : ℝ))) (univ ×ˢ P.E) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hDf
      refine heval.congr fun q hq => ?_
      have hfd := (hv_c1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
      have hcomp := hfd.comp_hasDerivWithinAt q.1 hline (fun x _ => show (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.2⟩)
      rw [hasDerivWithinAt_univ] at hcomp
      exact hcomp.deriv
    have hdxT0_cont : ContinuousOn (dxT ϱ none (cf.lam s) P (fun _ => 0) (fun r => P.p r.2 * v s r)) (univ ×ˢ P.E) :=
      dxT_continuousOn_of_c1 ϱ hP hN_pos hlam_pos (cmLe_zero (stripExtSmallEps_pos hP).le)
        (fun r => by change P.p r.2 * v s (r.1 + 2 * π * N, r.2) = P.p r.2 * v s r; rw [hv_per s hs r])
        ((((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hv_c1) trivial
    have hflat_cont : ContinuousOn (flatL ϱ P (cf.lam s) (cf.B s) (v s)) (univ ×ˢ P.E) := by
      have hc_UB : ContinuousOn (fun q : ℝ × ℝ => (stripU P q.2 + cf.B s * q.2) * dx (v s) q) (univ ×ˢ P.E) :=
        ((hU_cm.1.continuousOn).add ((continuousOn_const (c := cf.B s)).mul continuous_snd.continuousOn)).mul hdxv_cont
      refine ((((continuousOn_const (c := cf.lam s)).mul hc_UB).neg).add
        ((continuousOn_const (c := cf.lam s)).mul hdxT0_cont)).congr fun q hq => ?_
      have hv_d : DifferentiableAt ℝ (fun x => v s (x, q.2)) q.1 :=
        ((hv_c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hq.2⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hflat_AZ : ∀ x : ℝ, graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) =
          stripU P q.2 + cf.B s * q.2 := fun x => by
        have hth : physScalar P (cf.lam s) (fun _ => 0) = fun r => P.b r.2 := by
          ext r; exact graphScalar_flat P hP (cf.lam s * r.1, r.2)
        dsimp only [graphAZ, graphA, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]; simp
      dsimp only [flatL, linF, divΦ]
      have hcm : (fun x => graphAZ ϱ none P (cf.lam s) (cf.B s) (fun _ => 0) (fun _ => 0) (x, q.2) * v s (x, q.2)) =
          fun x => (stripU P q.2 + cf.B s * q.2) * v s (x, q.2) := funext fun x => by rw [hflat_AZ x]
      rw [hcm, deriv_const_mul_field]; simp [dx]
    have hG_cont : ContinuousOn (earlyRHS ϱ P cf pt F s (v s)) (univ ×ˢ P.E) :=
      ((hflat_cont.sub (((hpt.csm_bd s hs).2.1.continuousOn.add (hpt.cr_bd s hs).c1.continuousOn).mul hdxv_cont)).add
        hRbd.2.1).add (hF_cont s hs)
    exact ⟨hG_per, hG_cont, hG_hm⟩
  -- Apply `LargeLamCont.mildSol_hmContOn_of_rhs_bound` using `hmild` for time measurability!
  exact (mildSol_hmContOn_of_rhs_bound hN hP (by omega : 2 ≤ m - 1) hab hMG_nn
    (fun s hs => (hG_all s hs).1)
    (fun s hs => (hG_all s hs).2.1)
    (fun p hp => aestronglyMeasurable_of_intervalIntegrable_Icc hab (hmild a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ p hp).1)
    (fun s hs => (hG_all s hs).2.2)
    (fun s hs => (hv_hm s hs).1)
    (fun s₁ hs₁ s₂ hs₂ p hp => (hmild s₁ hs₁ s₂ hs₂ p hp).2)).2

/-- **Uniform `HmContOn (m - 1)` upgrade for `lateRHS` mild solutions (`𝒥`)**:
if `v` is a `MildSol` of `lateRHS ϱ P rf F` on `Icc se 0` with `v` bounded in `HmLe m` and `F` bounded
in `HmLe (m - 1)`, then `v` is `HmContOn N P (m - 1) (Icc se 0)`! -/
lemma lateRHS_mildSol_hmContOn (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {se M_cr M_v M_F : ℝ} {rf : LateRef} {F v : ℝ → ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d_min rf.k → se ≤ 0 → 0 ≤ M_cr → 0 ≤ M_v → 0 ≤ M_F →
        (∀ s ∈ Icc se 0,
          Λ⁻¹ ≤ rf.lam s ∧ rf.lam s ≤ Λ ∧ |rf.Bhat s| ≤ Λ ∧
          PerX N (rf.Φ s) ∧ FieldCmLe (m + 2) (rf.Φ s) Λ ∧
          PerX N (rf.Z s) ∧ CmLe P (m + 2) (rf.Z s) ε_in ∧
          PerX N (rf.cr s) ∧ ContinuousOn (rf.cr s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (rf.cr s) M_cr) →
        (∀ s ∈ Icc se 0, PerX N (F s) ∧ ContinuousOn (F s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (F s) M_F) →
        (∀ s ∈ Icc se 0, PerX N (v s) ∧ ContinuousOn (v s) (univ ×ˢ P.E) ∧ HmLe N P m (v s) M_v) →
        MildSol P (Icc se 0) (lateRHS ϱ P rf F) v →
        HmContOn N P (m - 1) (Icc se 0) v := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨M_AZ, ε_azb, d_azb, hMAZ_pos, hεazb_pos, hdazb_pos, hAZB⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  obtain ⟨C_T, ε_T, d_T, hCT_pos, hεT_pos, hdT_pos, hDxT⟩ := dxT_hmLe_bound ϱ hP hm hΛ
  obtain ⟨C_divb, hCdivb_pos, hDivB⟩ := cmLe_divΦ hP (m - 1)
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨C_mul, hCmul_pos, hMulHm⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := sobolevRep_cmLe hP 1
  let ε_in : ℝ := min 1 (min (min ε_azb ε_T) (stripExtSmallEps hP / Λ ^ 2))
  let d_min : ℝ := max (max d_azb d_T) (4 * (P.hi + 1))
  have hεin_pos : 0 < ε_in := lt_min zero_lt_one (lt_min (lt_min hεazb_pos hεT_pos) (div_pos (stripExtSmallEps_pos hP) (by positivity)))
  refine ⟨ε_in, d_min, hεin_pos, lt_of_lt_of_le hdazb_pos ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N se M_cr M_v M_F rf F v hN hk hse hMcr hMv hMF hrf hF hv hmild
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_azb : KindOK d_azb rf.k := by cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk_T : KindOK d_T rf.k := by cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk_4 : KindOK (4 * (P.hi + 1)) rf.k := by cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact (le_max_right _ _).trans hk
  -- Uniform `HmLe (m - 1)` bound on `lateRHS ϱ P rf F s (v s)`!
  let M_G : ℝ := 2 * C_cm * M_AZ * M_v + C_T * M_v + C_cm * (C_divb * (Λ + 1) * Λ) * M_v + C_mul * M_cr * M_v + M_F
  have hMG_nn : 0 ≤ M_G := by dsimp only [M_G]; positivity
  have hG_all : ∀ s ∈ Icc se 0, PerX N (lateRHS ϱ P rf F s (v s)) ∧
      ContinuousOn (lateRHS ϱ P rf F s (v s)) (univ ×ˢ P.E) ∧
      HmLe N P (m - 1) (lateRHS ϱ P rf F s (v s)) M_G := by
    intro s hs
    obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc, hcrp, hcrc, hcrm⟩ := hrf s hs
    obtain ⟨hFp, hFc, hFm⟩ := hF s hs
    obtain ⟨hvp, hvc, hvm⟩ := hv s hs
    have hlam_pos : 0 < rf.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hv_c1 : ContDiffOn ℝ 1 (v s) (univ ×ˢ P.E) := by
      have hrep := hSob1 N (v s) M_v hN hMv (Nonlinear.HmLe_mono_m (by omega : 3 ≤ m) hvm)
      have heq := sobolevRep_eq_of_continuousOn hN hP hMv hvp hvc (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hvm)
      exact hrep.1.congr heq.symm
    have hdxv_hm : HmLe N P (m - 1) (dx (v s)) M_v := hmLe_dx hP hN_pos (by omega : 1 ≤ m) hvp hv_c1 hvm
    have hv_m1 : HmLe N P (m - 1) (v s) M_v := Nonlinear.HmLe_mono_m (Nat.sub_le m 1) hvm
    have hAZ_cm := hAZB hN1 hk_azb hlo hhi hBh hZp
      (cmLe_mono_C ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hZc) hΦc
    have hAZ_per : PerX N (fun q => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) q) := fun q => by
      dsimp only [graphAZ, graphA]
      have hv1 := congrArg Prod.fst (graphVel_perX ϱ rf.k P (N : ℝ) (lam := rf.lam s) hZp q)
      dsimp only [graphVel] at hv1
      rw [hv1, hZp q, hΦp (q.1, q.2 + rf.Z s q)]
    have hdxAZ_cm := cmLe_dx hP (cmLe_mono_order (show (m - 1) + 1 ≤ m by omega) hAZ_cm)
    have hdxAZ_per : PerX N (dx (fun q => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) q)) := fun q => by
      dsimp only [dx]
      have hfn := funext fun x => (hAZ_per (x, q.2)).symm
      have hsh := deriv_comp_add_const (fun x => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2))
        (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
    have hdxv_per : PerX N (dx (v s)) := fun q => by
      dsimp only [dx]
      have hfn := funext fun x => (hvp (x, q.2)).symm
      have hsh := deriv_comp_add_const (fun x => v s (x, q.2)) (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
    have hdxv_cont : ContinuousOn (dx (v s)) (univ ×ˢ P.E) := by
      have hU_D := uniqueDiffOn_univ_prod_E hP
      have hDf := hv_c1.continuousOn_fderivWithin hU_D le_rfl
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hDf).congr fun q hq => ?_
      have hfd := (hv_c1.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
      have hcomp := hfd.comp_hasDerivWithinAt q.1 hline (fun x _ => show (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.2⟩)
      rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.deriv
    have hZt2 : CmLe P 2 (fun q => rf.Z s (rf.lam s * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := rf.lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      rw [abs_of_pos hlam_pos] at hsc
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 (rf.lam s)) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      have h1 : ε_in ≤ stripExtSmallEps hP / Λ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity : 0 < Λ ^ 2)).1 h1
      calc (max 1 (rf.lam s)) ^ 2 * ε_in ≤ Λ ^ 2 * ε_in := mul_le_mul_of_nonneg_right hpow hεin_pos.le
        _ ≤ stripExtSmallEps hP := by linarith
    have hdxT_cont : ContinuousOn (dxT ϱ rf.k (rf.lam s) P (rf.Z s) (fun r => P.p r.2 * v s r)) (univ ×ˢ P.E) :=
      dxT_continuousOn_of_c1 ϱ hP hN_pos hlam_pos hZt2
        (fun r => by change P.p r.2 * v s (r.1 + 2 * π * N, r.2) = P.p r.2 * v s r; rw [hvp r])
        ((((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hv_c1) hk_4
    have hdiv_cm : CmLe P (m - 1) (fun q => divΦ (rf.lam s) (rf.Φ s) (q.1, q.2 + rf.Z s q)) (C_divb * (Λ + 1) * Λ) := by
      have hΦ_m1 : FieldCmLe ((m - 1) + 2) (rf.Φ s) Λ :=
        ⟨hΦc.1.of_le (by exact_mod_cast (by omega : (m - 1) + 2 ≤ m + 2)), fun r hr z => hΦc.2 r (by omega) z⟩
      have hZ_1 : CmLe P (m - 1) (rf.Z s) 1 :=
        cmLe_mono_C (min_le_left _ _) (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZc)
      have h1 := hDivB (rf.lam s) (rf.Φ s) (rf.Z s) Λ hΛ_pos.le hΦ_m1 hZ_1
      exact cmLe_mono_C (by
        rw [abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCdivb_pos.le) hΛ_pos.le) h1
    have hdiv_per : PerX N (fun q => divΦ (rf.lam s) (rf.Φ s) (q.1, q.2 + rf.Z s q)) := fun q => by
      dsimp only [divΦ]
      have hfn : rf.Φ s = fun z => rf.Φ s (z + (2 * π * N, (0 : ℝ))) := funext fun z => by
        have hz : z + (2 * π * N, (0 : ℝ)) = (z.1 + 2 * π * N, z.2) := by ext <;> simp
        rw [hz]; exact (hΦp z).symm
      rw [hZp q]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := rf.Φ s) (a := (2 * π * N, (0 : ℝ))) (x := (q.1, q.2 + rf.Z s q))
      rw [← hfn] at hfd
      have hfd' : fderiv ℝ (rf.Φ s) (q.1 + 2 * π * N, q.2 + rf.Z s q) = fderiv ℝ (rf.Φ s) (q.1, q.2 + rf.Z s q) := by
        simpa only [Prod.mk_add_mk, add_zero] using hfd.symm
      rw [hfd']
    have hprod_d : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        rf.lam s * deriv (fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) q.1 =
        dx (fun r => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) r) q * v s q +
        (rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) q) * dx (v s) q := fun q hq => by
      have hAZd : DifferentiableAt ℝ (fun x => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2)) q.1 :=
        (((hAZ_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m))).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hq⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hvd : DifferentiableAt ℝ (fun x => v s (x, q.2)) q.1 :=
        ((hv_c1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hq⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
      have hdmul := deriv_fun_mul hAZd hvd
      have hfn : (fun x => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) =
          fun x => rf.lam s * (graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) :=
        funext fun _ => by ring
      rw [hfn, deriv_const_mul_field] at hdmul
      dsimp only [dx]; linarith
    have h1 := hCmHm (N : ℝ) _ _ _ _ hN_pos hMAZ_pos.le hMv hAZ_per (cmLe_mono_order (Nat.sub_le m 1) hAZ_cm) hdxv_hm
    have h2 := hCmHm (N : ℝ) _ _ _ _ hN_pos hMAZ_pos.le hMv hdxAZ_per hdxAZ_cm hv_m1
    have hterm1 : HmLe N P (m - 1) (fun q => -(rf.lam s * deriv (fun x =>
        graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) q.1))
        (2 * C_cm * M_AZ * M_v) := by
      have hadd := hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2
      have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hadd
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_congr_E' hN_pos hP (fun q hq => by rw [hprod_d q hq]; ring) hneg)
    have hterm2 : HmLe N P (m - 1) (fun q => rf.lam s * dxT ϱ rf.k (rf.lam s) P (rf.Z s) (fun r => P.p r.2 * v s r) q)
        (C_T * M_v) :=
      hDxT hN hk_T hlo hhi hZp (cmLe_mono_C ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hZc)
        hMv hMv ⟨hvp, hv_c1, hvm⟩ hv_m1
    have hterm3 : HmLe N P (m - 1) (fun q => divΦ (rf.lam s) (rf.Φ s) (q.1, q.2 + rf.Z s q) * v s q)
        (C_cm * (C_divb * (Λ + 1) * Λ) * M_v) :=
      hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) hMv hdiv_per hdiv_cm hv_m1
    have hterm4 : HmLe N P (m - 1) (fun q => -(rf.cr s q * dx (v s) q)) (C_mul * M_cr * M_v) := by
      have hm := hMulHm (by exact_mod_cast hN) hMcr hMv hcrm hdxv_hm
      have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hm
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_congr_E' hN_pos hP (fun q _ => by ring) hneg
    have hG_hm : HmLe N P (m - 1) (lateRHS ϱ P rf F s (v s)) M_G := by
      have ha := hmLe_add' hN_pos hP (by positivity) (by positivity) hterm1 hterm2
      have hb := hmLe_add' hN_pos hP (by positivity) (by positivity) hterm3 hterm4
      have hc := hmLe_add' hN_pos hP (by positivity) (by positivity) (hmLe_add' hN_pos hP (by positivity) (by positivity) ha hb) hFm
      refine hmLe_mono_C' hP (by positivity) (by dsimp only [M_G]; linarith)
        (hmLe_congr_E' hN_pos hP (fun q _ => by dsimp only [lateRHS, linF]; ring) hc)
    have hG_per : PerX N (lateRHS ϱ P rf F s (v s)) := fun q => by
      dsimp only [lateRHS, linF]
      have hAZ0_per : PerX N (graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s)) := fun r => by
        dsimp only [graphAZ, graphA]
        have hv1 := congrArg Prod.fst (graphVel_perX ϱ rf.k P (N : ℝ) (lam := rf.lam s) hZp r)
        dsimp only [graphVel] at hv1; rw [hv1, hZp r, hΦp (r.1, r.2 + rf.Z s r)]
      have hdx_pr : deriv (fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) (q.1 + 2 * π * N) =
          deriv (fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) q.1 := by
        have hfn : (fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) =
            fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x + 2 * π * N, q.2) * v s (x + 2 * π * N, q.2) :=
          funext fun x => by rw [hAZ0_per (x, q.2), hvp (x, q.2)]
        have hsh := deriv_comp_add_const (fun x => graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (x, q.2) * v s (x, q.2)) (2 * π * N) q.1
        rw [← hfn] at hsh; exact hsh.symm
      have hpv : PerX N (fun r => P.p r.2 * v s r) := fun r => by dsimp only; rw [hvp r]
      have hdiv_q : divΦ (rf.lam s) (rf.Φ s) (q.1 + 2 * π * N, q.2 + rf.Z s (q.1 + 2 * π * N, q.2)) =
          divΦ (rf.lam s) (rf.Φ s) (q.1, q.2 + rf.Z s q) := hdiv_per q
      rw [hdx_pr, dxT_perX ϱ rf.k (rf.lam s) N P hZp hpv q, hdiv_q, hvp q, hcrp q, hdxv_per q, hFp q]
    have hG_cont : ContinuousOn (lateRHS ϱ P rf F s (v s)) (univ ×ˢ P.E) := by
      have hcomb : ContinuousOn (fun q : ℝ × ℝ =>
          -(dx (fun r => rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) r) q * v s q +
            (rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) q) * dx (v s) q) +
          rf.lam s * dxT ϱ rf.k (rf.lam s) P (rf.Z s) (fun r => P.p r.2 * v s r) q +
          divΦ (rf.lam s) (rf.Φ s) (q.1, q.2 + rf.Z s q) * v s q - rf.cr s q * dx (v s) q + F s q) (univ ×ˢ P.E) :=
        (((((hdxAZ_cm.1.continuousOn.mul hvc).add (hAZ_cm.1.continuousOn.mul hdxv_cont)).neg).add
          (continuousOn_const.mul hdxT_cont)).add (hdiv_cm.1.continuousOn.mul hvc)).sub (hcrc.mul hdxv_cont) |>.add hFc
      exact hcomb.congr fun q hq => by
        dsimp only [lateRHS, linF]
        rw [hprod_d q hq.2]
    exact ⟨hG_per, hG_cont, hG_hm⟩
  exact (mildSol_hmContOn_of_rhs_bound hN hP (by omega : 2 ≤ m - 1) hse hMG_nn
    (fun s hs => (hG_all s hs).1)
    (fun s hs => (hG_all s hs).2.1)
    (fun p hp => aestronglyMeasurable_of_intervalIntegrable_Icc hse (hmild se ⟨le_rfl, hse⟩ 0 ⟨hse, le_rfl⟩ p hp).1)
    (fun s hs => (hG_all s hs).2.2)
    (fun s hs => (hv s hs).2.2.1)
    (fun s₁ hs₁ s₂ hs₂ p hp => (hmild s₁ hs₁ s₂ hs₂ p hp).2)).2

/-! ### Section 5: `cylHmRep` Algebra & `Wstar` / `omega` / `Omega` Weight Scaling Helpers -/

lemma cylHmRep_zero {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m) :
    cylHmRep (0 : CylHmSub N P m) = fun _ => 0 := by
  have h1 := cylHmRep_spec hN hP hm (0 : CylHmSub N P m)
  rw [norm_zero] at h1
  have h0_ae : cylHmRep (0 : CylHmSub N P m) =ᵐ[cylMeasure (N : ℝ) P] fun _ => 0 := by
    refine h1.2.2.2.1.trans ?_
    rw [cylMeasure_eq_cylMeas]
    exact Lp.coeFn_zero ℝ 2 (cylMeas (N : ℝ) P.lo P.hi)
  have heqE := eqOn_of_perX_continuousOn_ae_eq
    (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hP h1.1 (fun _ => rfl) h1.2.1 continuousOn_const h0_ae
  ext q
  by_cases hq : q.2 ∈ P.E
  · exact heqE ⟨trivial, hq⟩
  · exact h1.2.2.1 q hq

lemma cylHmRep_smul {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m)
    (c : ℝ) (u : CylHmSub N P m) :
    cylHmRep (c • u) = fun q => c * cylHmRep u q := by
  have hu := cylHmRep_spec hN hP hm u
  have hcu := cylHmRep_spec hN hP hm (c • u)
  have hae : cylHmRep (c • u) =ᵐ[cylMeasure (N : ℝ) P] fun q => c * cylHmRep u q := by
    refine hcu.2.2.2.1.trans ?_
    have hsm : ((c • u).val (DIdx.zero m) : ℝ × ℝ → ℝ) =ᵐ[cylMeasure (N : ℝ) P]
        fun q => c * (u.val (DIdx.zero m) : ℝ × ℝ → ℝ) q := by
      rw [cylMeasure_eq_cylMeas]
      filter_upwards [Lp.coeFn_smul c (u.val (DIdx.zero m))] with q hq
      change (c • (u.val (DIdx.zero m) : Lp ℝ 2 _)) q = _
      rw [hq, Pi.smul_apply, smul_eq_mul]
    exact hsm.trans (hu.2.2.2.1.symm.mono fun q hq => by dsimp only; rw [hq])
  have heqE := eqOn_of_perX_continuousOn_ae_eq
    (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)) hP hcu.1
    (fun q => by change c * cylHmRep u (q.1 + 2 * π * N, q.2) = c * cylHmRep u q; rw [hu.1 q])
    hcu.2.1 (continuousOn_const.mul hu.2.1) hae
  ext q
  by_cases hq : q.2 ∈ P.E
  · exact heqE ⟨trivial, hq⟩
  · rw [hcu.2.2.1 q hq, hu.2.2.1 q hq, mul_zero]

lemma omega_continuous (lv : Level) (lamf α₀ : ℝ) : Continuous (lv.omega lamf α₀) := by
  unfold Level.omega
  exact Real.continuous_exp.comp ((continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))).neg)

lemma Omega_continuous (lv : Level) (lamf se : ℝ) : Continuous (lv.Omega lamf se) := by
  unfold Level.Omega
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

lemma Wstar_continuous (lv : Level) (lamf α₀ : ℝ) (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) :
    Continuous (lv.Wstar lamf α₀) := by
  have h1 : ContinuousOn (lv.Wstar lamf α₀) (Iic (lv.se lamf)) :=
    (omega_continuous lv lamf α₀).continuousOn.congr fun s hs => by
      unfold Level.Wstar; exact ite_eq_left_iff.2 fun h => absurd hs h
  have h2 : ContinuousOn (lv.Wstar lamf α₀) (Ici (lv.se lamf)) :=
    (Omega_continuous lv lamf (lv.se lamf)).continuousOn.congr fun s hs => by
      unfold Level.Wstar
      by_cases hle : s ≤ lv.se lamf
      · have heq : s = lv.se lamf := le_antisymm hle hs
        subst heq; rw [ite_eq_left_iff.2 fun h => absurd le_rfl h, lv.omega_se lamf α₀ hα₀ hL, lv.Omega_se]
      · exact ite_eq_right_iff.2 fun h => absurd h hle
  rw [Metric.continuous_iff]
  intro s ε hε
  rcases lt_trichotomy s (lv.se lamf) with hlt | heq | hgt
  · obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 h1 s (show s ∈ Iic (lv.se lamf) from hlt.le) ε hε
    refine ⟨min δ (lv.se lamf - s), lt_min hδ (by linarith), fun t ht => ?_⟩
    have hts : |t - s| < lv.se lamf - s := by
      have := ht.trans_le (min_le_right _ _); rwa [Real.dist_eq] at this
    exact h t (show t ≤ lv.se lamf by linarith [(abs_lt.1 hts).2]) (ht.trans_le (min_le_left _ _))
  · subst heq
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousOn_iff.1 h1 (lv.se lamf) (mem_Iic.2 le_rfl) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.1 h2 (lv.se lamf) (mem_Ici.2 le_rfl) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
    rcases le_total t (lv.se lamf) with hts | hst
    · exact h₁ t hts (ht.trans_le (min_le_left _ _))
    · exact h₂ t hst (ht.trans_le (min_le_right _ _))
  · obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 h2 s (show s ∈ Ici (lv.se lamf) from hgt.le) ε hε
    refine ⟨min δ (s - lv.se lamf), lt_min hδ (by linarith), fun t ht => ?_⟩
    have hts : |t - s| < s - lv.se lamf := by
      have := ht.trans_le (min_le_right _ _); rwa [Real.dist_eq] at this
    exact h t (show lv.se lamf ≤ t by linarith [(abs_lt.1 hts).1]) (ht.trans_le (min_le_left _ _))

lemma Wstar_pos (lv : Level) (lamf α₀ s : ℝ) : 0 < lv.Wstar lamf α₀ s := by
  unfold Level.Wstar Level.omega Level.Omega
  split_ifs <;> exact exp_pos _

lemma Wstar_le_one_early (lv : Level) (lamf α₀ s : ℝ) (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L)
    (hlamf : 0 ≤ lamf) (hs : s ≤ lv.se lamf) :
    lv.Wstar lamf α₀ s ≤ 1 := by
  unfold Level.Wstar
  rw [ite_eq_left_iff.2 fun h => absurd hs h]
  have hh : 0 ≤ lv.h lamf := div_nonneg hlamf (pow_nonneg hL 12)
  exact (lv.omega_bounds lamf α₀ s hα₀ hL hh hs).2

lemma one_le_Wstar_late (lv : Level) (lamf α₀ s : ℝ) (hα₀ : 0 ≤ α₀) (hL : 0 ≤ lv.L) (hlamf : 0 ≤ lamf)
    (hs : lv.se lamf ≤ s) :
    1 ≤ lv.Wstar lamf α₀ s := by
  unfold Level.Wstar
  by_cases hle : s ≤ lv.se lamf
  · have heq : s = lv.se lamf := le_antisymm hle hs
    subst heq; rw [ite_eq_left_iff.2 fun h => absurd le_rfl h, lv.omega_se lamf α₀ hα₀ hL]
  · rw [ite_eq_right_iff.2 fun h => absurd h hle]
    unfold Level.Omega
    have hh : 0 ≤ lv.h lamf := div_nonneg hlamf (pow_nonneg hL 12)
    exact Real.one_le_exp (mul_nonneg hh (by linarith))

/-- Convergence in `C(Icc 0 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k)` of `W_*`-scaled curves
implies `JoinedTendsto' N P k se s0n s0` of the unscaled curves! -/
lemma joinedTendsto_of_contCyl_Wstar_tendsto {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) (lv : Level) (lamf α₀ : ℝ) (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L) (hlamf : 0 < lamf)
    {s0n : ℕ → ℝ} {s0 : ℝ} (hs0n : ∀ n, s0n n ≤ lv.se lamf) (hs0 : s0 ≤ lv.se lamf)
    (hs0_tend : Tendsto s0n atTop (𝓝 s0))
    {wn : ℕ → C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k)}
    {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k)}
    (hw_tend : Tendsto wn atTop (𝓝 w))
    {un : ℕ → ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hun_I : ∀ n, ∀ τ : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      un n (timeI (s0n n) (lv.se lamf) τ.1) p = lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1) * cylHmRep ((wn n).1 τ) p)
    (hun_J : ∀ n, ∀ s : Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      un n s.1 p = lv.Wstar lamf α₀ s.1 * cylHmRep ((wn n).2 s) p)
    (hu_I : ∀ τ : Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      u (timeI s0 (lv.se lamf) τ.1) p = lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ.1) * cylHmRep (w.1 τ) p)
    (hu_J : ∀ s : Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      u s.1 p = lv.Wstar lamf α₀ s.1 * cylHmRep (w.2 s) p) :
    JoinedTendsto' N P k (lv.se lamf) s0n s0 un u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hw1_tend := contCyl_tendsto_iff.1 ((continuous_fst.tendsto w).comp hw_tend)
  have hw2_tend := contCyl_tendsto_iff.1 ((continuous_snd.tendsto w).comp hw_tend)
  set M₀ : ℝ := exp (log lv.Q ^ 2)
  have hM₀_pos : 0 < M₀ := exp_pos _
  set M_w : ℝ := ‖w.1‖ + 1
  have hMw_pos : 0 < M_w := by positivity
  intro ε hε
  -- Uniform continuity of `W_*` on `Icc (s0 - 1) (lv.se lamf)`:
  have huc : UniformContinuousOn (lv.Wstar lamf α₀) (Icc (s0 - 1) (lv.se lamf)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Wstar_continuous lv lamf α₀ hα₀ hL.le).continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * M_w)) (by positivity)
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hs0_tend) (min 1 δ) (lt_min zero_lt_one hδ_pos)
  obtain ⟨n₁, hn₁⟩ := hw1_tend (ε / 2) (by positivity)
  obtain ⟨n₂, hn₂⟩ := hw2_tend (ε / M₀) (by positivity)
  refine ⟨max n₀ (max n₁ n₂), fun n hn => ⟨?_, ?_⟩⟩
  · intro τ hτ
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hs_close : |s0n n - s0| < min 1 δ := by simpa only [Real.dist_eq] using hn₀ n hn0
    have hsn_mem : timeI (s0n n) (lv.se lamf) τ ∈ Icc (s0 - 1) (lv.se lamf) := by
      have h1 : s0 - 1 ≤ s0n n := by linarith [(abs_lt.1 (hs_close.trans_le (min_le_left _ _))).1]
      have h2 := hs0n n
      unfold timeI; exact ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
    have hs_mem : timeI s0 (lv.se lamf) τ ∈ Icc (s0 - 1) (lv.se lamf) := by
      unfold timeI; exact ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
    have ht_dist : dist (timeI (s0n n) (lv.se lamf) τ) (timeI s0 (lv.se lamf) τ) < δ := by
      rw [Real.dist_eq]
      have heq : timeI (s0n n) (lv.se lamf) τ - timeI s0 (lv.se lamf) τ = (1 - τ) * (s0n n - s0) := by
        unfold timeI; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
      calc (1 - τ) * |s0n n - s0| ≤ 1 * |s0n n - s0| := mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (abs_nonneg _)
        _ = |s0n n - s0| := one_mul _
        _ < δ := hs_close.trans_le (min_le_right _ _)
    have hW_diff : |lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) - lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ)| ≤ ε / (2 * M_w) := by
      have := hδ _ hsn_mem _ hs_mem ht_dist; rw [Real.dist_eq] at this; exact this.le
    have hWn_le1 : lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) ≤ 1 :=
      Wstar_le_one_early lv lamf α₀ _ hα₀ hL.le hlamf.le hsn_mem.2
    have hp1 : HmLe N P k (fun p => lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) *
        (cylHmRep ((wn n).1 ⟨τ, hτ⟩) p - cylHmRep (w.1 ⟨τ, hτ⟩) p)) (ε / 2) := by
      have hsub := cylHmRep_hmLe_sub hN hP hk ((wn n).1 ⟨τ, hτ⟩) (w.1 ⟨τ, hτ⟩)
      have hsm := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ)) hsub
      rw [abs_of_pos (Wstar_pos lv lamf α₀ _)] at hsm
      exact hmLe_mono_C' hP (mul_nonneg (Wstar_pos lv lamf α₀ _).le (norm_nonneg _))
        ((mul_le_mul hWn_le1 (hn₁ n hn1 ⟨τ, hτ⟩) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])) hsm
    have hp2 : HmLe N P k (fun p => (lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
        lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ)) * cylHmRep (w.1 ⟨τ, hτ⟩) p) (ε / 2) := by
      have hw_hm := (cylHmRep_spec hN hP hk (w.1 ⟨τ, hτ⟩)).2.2.2.2
      have hsm := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) -
        lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ)) hw_hm
      refine hmLe_mono_C' hP (by positivity) ?_ hsm
      have hwn : ‖w.1 ⟨τ, hτ⟩‖ ≤ M_w := (ContinuousMap.norm_coe_le_norm w.1 ⟨τ, hτ⟩).trans (by dsimp only [M_w]; linarith)
      calc |lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ) - lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ)| * ‖w.1 ⟨τ, hτ⟩‖
          ≤ (ε / (2 * M_w)) * M_w := mul_le_mul hW_diff hwn (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hMw_pos.ne']
    have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hp1 hp2
    rw [add_halves] at hsum
    exact hmLe_congr_E' hN_pos hP (fun p hp => by
      rw [hun_I n ⟨τ, hτ⟩ p hp, hu_I ⟨τ, hτ⟩ p hp]; ring) hsum
  · intro s hs
    have hn2 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hsub := cylHmRep_hmLe_sub hN hP hk ((wn n).2 ⟨s, hs⟩) (w.2 ⟨s, hs⟩)
    have hsm := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ s) hsub
    rw [abs_of_pos (Wstar_pos lv lamf α₀ s)] at hsm
    have hW_le : lv.Wstar lamf α₀ s ≤ M₀ := Wstar_le_exp_logQ_sq lv lamf α₀ s hα₀ hL hlamf hs.2
    refine hmLe_mono_C' hP (mul_nonneg (Wstar_pos lv lamf α₀ s).le (norm_nonneg _)) ?_
      (hmLe_congr_E' hN_pos hP (fun p hp => by rw [hun_J n ⟨s, hs⟩ p hp, hu_J ⟨s, hs⟩ p hp]; ring) hsm)
    calc lv.Wstar lamf α₀ s * ‖(wn n).2 ⟨s, hs⟩ - w.2 ⟨s, hs⟩‖
        ≤ M₀ * (ε / M₀) := mul_le_mul hW_le (hn₂ n hn2 ⟨s, hs⟩) (norm_nonneg _) hM₀_pos.le
      _ = ε := mul_div_cancel₀ ε hM₀_pos.ne'

/-- Conversely, `JoinedTendsto' N P k se s0n s0` of `W_*`-bounded curves implies convergence in
`C(Icc 0 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k)` of their `W_*⁻¹`-scaled encodings! -/
lemma contCyl_Wstar_tendsto_of_joinedTendsto {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (lv : Level) (lamf α₀ : ℝ) (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L) (hlamf : 0 < lamf)
    {s0n : ℕ → ℝ} {s0 : ℝ} (hs0n : ∀ n, s0n n ≤ lv.se lamf) (hs0 : s0 ≤ lv.se lamf)
    (hs0_tend : Tendsto s0n atTop (𝓝 s0))
    {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hfn_bd : ∀ n, WHmLe N P k (Icc (s0n n) 0) (lv.Wstar lamf α₀) (fn n) B)
    (hf_bd : WHmLe N P k (Icc s0 0) (lv.Wstar lamf α₀) f B)
    (hjt : JoinedTendsto' N P k (lv.se lamf) s0n s0 fn f)
    {wn : ℕ → C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k)}
    {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k)}
    (hwn_I : ∀ n, ∀ τ : Icc (0 : ℝ) 1, (wn n).1 τ =
      cylHmOfFn N P k (fun p => (lv.Wstar lamf α₀ (timeI (s0n n) (lv.se lamf) τ.1))⁻¹ * fn n (timeI (s0n n) (lv.se lamf) τ.1) p))
    (hwn_J : ∀ n, ∀ s : Icc (lv.se lamf) 0, (wn n).2 s =
      cylHmOfFn N P k (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * fn n s.1 p))
    (hw_I : ∀ τ : Icc (0 : ℝ) 1, w.1 τ =
      cylHmOfFn N P k (fun p => (lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ.1))⁻¹ * f (timeI s0 (lv.se lamf) τ.1) p))
    (hw_J : ∀ s : Icc (lv.se lamf) 0, w.2 s =
      cylHmOfFn N P k (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * f s.1 p)) :
    Tendsto wn atTop (𝓝 w) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hse_le : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S; have hh : 0 < lv.h lamf := div_pos hlamf (pow_pos hL 12)
    have : 0 ≤ (log lv.Q) ^ 2 / lv.h lamf := div_nonneg (sq_nonneg _) hh.le; linarith
  rw [nhds_prod_eq, tendsto_prod_iff']
  constructor
  · -- First factor (`Icc 0 1`, `𝓘`):
    rw [contCyl_tendsto_iff]
    intro ε hε
    have hinv_cont : ContinuousOn (fun s => (lv.Wstar lamf α₀ s)⁻¹) (Icc (s0 - 1) (lv.se lamf)) :=
      (Wstar_continuous lv lamf α₀ hα₀ hL.le).continuousOn.inv₀ fun s _ => (Wstar_pos lv lamf α₀ s).ne'
    obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨lv.se lamf, show s0 - 1 ≤ lv.se lamf by linarith, le_rfl⟩ (Wstar_continuous lv lamf α₀ hα₀ hL.le).continuousOn
    set c_min : ℝ := lv.Wstar lamf α₀ s_min
    have hcmin_pos : 0 < c_min := Wstar_pos lv lamf α₀ s_min
    have huc_inv : UniformContinuousOn (fun s => (lv.Wstar lamf α₀ s)⁻¹) (Icc (s0 - 1) (lv.se lamf)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hinv_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc_inv (ε / (2 * (B + 1))) (by positivity)
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hs0_tend) (min 1 δ) (lt_min zero_lt_one hδ_pos)
    obtain ⟨n₁, hn₁⟩ := hjt (c_min * (ε / 2)) (by positivity)
    refine ⟨max n₀ n₁, fun n hn τ => ?_⟩
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : n₁ ≤ n := (le_max_right _ _).trans hn
    have hs_close : |s0n n - s0| < min 1 δ := by simpa only [Real.dist_eq] using hn₀ n hn0
    set sn := timeI (s0n n) (lv.se lamf) τ.1
    set s := timeI s0 (lv.se lamf) τ.1
    have hsn_mem : sn ∈ Icc (s0 - 1) (lv.se lamf) := by
      have h1 : s0 - 1 ≤ s0n n := by linarith [(abs_lt.1 (hs_close.trans_le (min_le_left _ _))).1]
      have h2 := hs0n n
      dsimp only [sn, timeI]; exact ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩
    have hs_mem : s ∈ Icc (s0 - 1) (lv.se lamf) := by
      dsimp only [s, timeI]; exact ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩
    have hsn_I : sn ∈ Icc (s0n n) 0 := by
      have h2 := hs0n n
      dsimp only [sn, timeI]; exact ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩
    have hs_I : s ∈ Icc s0 0 := by
      dsimp only [s, timeI]; exact ⟨by nlinarith [τ.2.1, τ.2.2], by nlinarith [τ.2.1, τ.2.2]⟩
    have hWsn_ge : c_min ≤ lv.Wstar lamf α₀ sn := hs_min hsn_mem
    have hWs_le1 : lv.Wstar lamf α₀ s ≤ 1 := Wstar_le_one_early lv lamf α₀ s hα₀ hL.le hlamf.le hs_mem.2
    have hdist_ts : dist sn s < δ := by
      rw [Real.dist_eq]
      have heq : sn - s = (1 - τ.1) * (s0n n - s0) := by dsimp only [sn, s, timeI]; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith [τ.2.2])]
      calc (1 - τ.1) * |s0n n - s0| ≤ 1 * |s0n n - s0| := mul_le_mul_of_nonneg_right (by linarith [τ.2.1]) (abs_nonneg _)
        _ = |s0n n - s0| := one_mul _
        _ < δ := hs_close.trans_le (min_le_right _ _)
    have hinv_diff : |(lv.Wstar lamf α₀ sn)⁻¹ - (lv.Wstar lamf α₀ s)⁻¹| ≤ ε / (2 * (B + 1)) := by
      have := hδ sn hsn_mem s hs_mem hdist_ts; rw [Real.dist_eq] at this; exact this.le
    have hfn_sc : HmLe N P k (fun p => (lv.Wstar lamf α₀ sn)⁻¹ * fn n sn p) B := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ sn)⁻¹ (hfn_bd n sn hsn_I)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ sn))] at h1
      refine hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ sn)).le (mul_nonneg hB (Wstar_pos lv lamf α₀ sn).le)) ?_ h1
      rw [← mul_assoc, mul_comm (lv.Wstar lamf α₀ sn)⁻¹, mul_assoc, inv_mul_cancel₀ (Wstar_pos lv lamf α₀ sn).ne', mul_one]
    have hf_sc : HmLe N P k (fun p => (lv.Wstar lamf α₀ s)⁻¹ * f s p) B := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ s)⁻¹ (hf_bd s hs_I)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ s))] at h1
      refine hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ s)).le (mul_nonneg hB (Wstar_pos lv lamf α₀ s).le)) ?_ h1
      rw [← mul_assoc, mul_comm (lv.Wstar lamf α₀ s)⁻¹, mul_assoc, inv_mul_cancel₀ (Wstar_pos lv lamf α₀ s).ne', mul_one]
    have hp1 : HmLe N P k (fun p => (lv.Wstar lamf α₀ sn)⁻¹ * (fn n sn p - f s p)) (ε / 2) := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ sn)⁻¹ ((hn₁ n hn1).1 τ.1 τ.2)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ sn))] at h1
      refine hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ sn)).le (by positivity)) ?_ h1
      have hinv_le : (lv.Wstar lamf α₀ sn)⁻¹ ≤ c_min⁻¹ := inv_anti₀ hcmin_pos hWsn_ge
      calc (lv.Wstar lamf α₀ sn)⁻¹ * (c_min * (ε / 2))
          ≤ c_min⁻¹ * (c_min * (ε / 2)) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
        _ = ε / 2 := by field_simp [hcmin_pos.ne']
    have hp2 : HmLe N P k (fun p => ((lv.Wstar lamf α₀ sn)⁻¹ - (lv.Wstar lamf α₀ s)⁻¹) * f s p) (ε / 2) := by
      have hf1 : HmLe N P k (f s) B := hmLe_mono_C' hP (mul_nonneg hB (Wstar_pos lv lamf α₀ s).le)
        (by nlinarith [hWs_le1, hB]) (hf_bd s hs_I)
      have h1 := Nonlinear.HmLe_smul ((lv.Wstar lamf α₀ sn)⁻¹ - (lv.Wstar lamf α₀ s)⁻¹) hf1
      refine hmLe_mono_C' hP (by positivity) ?_ h1
      have hle : B / (B + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      calc |(lv.Wstar lamf α₀ sn)⁻¹ - (lv.Wstar lamf α₀ s)⁻¹| * B
          ≤ (ε / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right hinv_diff hB
        _ = (B / (B + 1)) * (ε / 2) := by field_simp [(show (0 : ℝ) < B + 1 by positivity).ne']
        _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε / 2 := one_mul _
    have hdiff : HmLe N P k (fun p => (lv.Wstar lamf α₀ sn)⁻¹ * fn n sn p - (lv.Wstar lamf α₀ s)⁻¹ * f s p) ε := by
      have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hp1 hp2
      rw [add_halves] at hsum
      exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hsum
    rw [hwn_I n τ, hw_I τ]
    exact cylHmOfFn_norm_sub_le hN hP hB hB hε.le hfn_sc hf_sc hdiff
  · -- Second factor (`Icc se 0`, `𝒥`): `(W_* s)⁻¹ ≤ 1`!
    rw [contCyl_tendsto_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hjt ε hε
    refine ⟨n₀, fun n hn s => ?_⟩
    have hs_In : s.1 ∈ Icc (s0n n) 0 := ⟨(hs0n n).trans s.2.1, s.2.2⟩
    have hs_I : s.1 ∈ Icc s0 0 := ⟨hs0.trans s.2.1, s.2.2⟩
    have hfn_sc : HmLe N P k (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * fn n s.1 p) B := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (hfn_bd n s.1 hs_In)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ s.1))] at h1
      refine hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ s.1)).le (mul_nonneg hB (Wstar_pos lv lamf α₀ s.1).le)) ?_ h1
      rw [← mul_assoc, mul_comm (lv.Wstar lamf α₀ s.1)⁻¹, mul_assoc, inv_mul_cancel₀ (Wstar_pos lv lamf α₀ s.1).ne', mul_one]
    have hf_sc : HmLe N P k (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * f s.1 p) B := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (hf_bd s.1 hs_I)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ s.1))] at h1
      refine hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ s.1)).le (mul_nonneg hB (Wstar_pos lv lamf α₀ s.1).le)) ?_ h1
      rw [← mul_assoc, mul_comm (lv.Wstar lamf α₀ s.1)⁻¹, mul_assoc, inv_mul_cancel₀ (Wstar_pos lv lamf α₀ s.1).ne', mul_one]
    have hW_ge1 : 1 ≤ lv.Wstar lamf α₀ s.1 := one_le_Wstar_late lv lamf α₀ s.1 hα₀ hL.le hlamf.le s.2.1
    have hinv_le1 : (lv.Wstar lamf α₀ s.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW_ge1
    have hdiff : HmLe N P k (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * fn n s.1 p - (lv.Wstar lamf α₀ s.1)⁻¹ * f s.1 p) ε := by
      have h1 := Nonlinear.HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ ((hn₀ n hn).2 s.1 s.2)
      rw [abs_of_pos (inv_pos.2 (Wstar_pos lv lamf α₀ s.1))] at h1
      exact hmLe_mono_C' hP (mul_nonneg (inv_pos.2 (Wstar_pos lv lamf α₀ s.1)).le hε.le) (mul_le_of_le_one_left hε.le hinv_le1)
        (hmLe_congr_E' hN_pos hP (fun p _ => by ring) h1)
    rw [hwn_J n s, hw_J s]
    exact cylHmOfFn_norm_sub_le hN hP hB hB hε.le hfn_sc hf_sc hdiff

end SQG.NonlinClose


