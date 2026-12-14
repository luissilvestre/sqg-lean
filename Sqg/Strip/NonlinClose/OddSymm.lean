/-
Reflection symmetry (`OddGraph` / `reflFn`), weighted `H^m` ball closedness in
`Disc I →ᵇ CylHmSub N P (m - 1)`, and `MildSol + HmContOn → ContDiffOn ℝ 1 + HasDerivWithinAt`
regularity upgrade for the cylinder nonlinear iterations (`IterJoined`, `PureWave`, `FirstGraph`).

All results here are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.CylBanach
import Sqg.Strip.Passage

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.PassageAux

/-! ### Section 0: Derivative-under-Negation Helpers -/

lemma fderiv_comp_neg_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (z : E) :
    fderiv ℝ (fun w => g (-w)) z = -(fderiv ℝ g (-z)) := by
  by_cases hd : DifferentiableAt ℝ g (-z)
  · have hcomp : HasFDerivAt (fun w => g (-w)) ((fderiv ℝ g (-z)).comp (-ContinuousLinearMap.id ℝ E)) z :=
      hd.hasFDerivAt.comp z (hasFDerivAt_id z).neg
    rw [hcomp.fderiv]
    ext v; simp
  · have hnd : ¬ DifferentiableAt ℝ (fun w => g (-w)) z := by
      intro hd'
      have hd'' : DifferentiableAt ℝ (fun w => g (-w)) (-(-z)) := by simpa using hd'
      have h1 : DifferentiableAt ℝ (fun w => (fun u => g (-u)) (-w)) (-z) :=
        hd''.comp (-z) (hasFDerivAt_id (-z)).neg.differentiableAt
      have hfun : (fun w => (fun u => g (-u)) (-w)) = g := funext fun w => by simp
      rw [hfun] at h1
      exact hd h1
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd, neg_zero]

lemma iteratedFDeriv_comp_neg_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ∀ (k : ℕ) (z : E) (v : Fin k → E),
      iteratedFDeriv ℝ k (fun w => g (-w)) z v = (-1 : ℝ) ^ k • iteratedFDeriv ℝ k g (-z) v := by
  intro k
  induction k with
  | zero =>
    intro z v
    simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro z v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
    have hfun : iteratedFDeriv ℝ k (fun w => g (-w)) =
        fun w => (-1 : ℝ) ^ k • iteratedFDeriv ℝ k g (-w) := by
      ext w u; exact ih w u
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (fun w => iteratedFDeriv ℝ k g (-w)) z := by
      have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedFDeriv ℝ k g) :=
        hg.iteratedFDeriv_right (by simp)
      exact (h1.differentiable one_ne_zero (-z)).comp z (hasFDerivAt_id z).neg.differentiableAt
    change ((fderiv ℝ (((-1 : ℝ) ^ k) • fun w => iteratedFDeriv ℝ k g (-w)) z) (v 0)) (Fin.tail v) = _
    rw [fderiv_const_smul hdiff, fderiv_comp_neg_eq]
    simp only [smul_apply, neg_apply, pow_succ', neg_one_mul, neg_smul, smul_neg]

lemma stripU_odd {P : Profile} (hP : P.IsStrip) (y : ℝ) : stripU P (-y) = -stripU P y := by
  unfold stripU
  rw [← integral_neg_eq_self]
  have hfn : (fun z => log |-y - -z| * P.p (-z)) = fun z => -(log |y - z| * P.p z) := by
    ext z
    have hp : P.p (-z) = -P.p z := by unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
    have hab : |-y - -z| = |y - z| := by rw [show -y - -z = -(y - z) by ring, abs_neg]
    rw [hab, hp]; ring
  rw [hfn, integral_neg]
  ring

/-! ### Section 1: Reflection Operator `reflFn` & Sobolev Invariance -/

/-- Simultaneous reflection `(x, y) ↦ -f(-x, -y)`. `OddGraph f` is `reflFn f = f`. -/
def reflFn (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -f (-p)

lemma reflFn_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : reflFn f p = -f (-p) := rfl

lemma reflFn_involutive (f : ℝ × ℝ → ℝ) : reflFn (reflFn f) = f := by
  ext p; simp [reflFn]

lemma oddGraph_iff_reflFn {f : ℝ × ℝ → ℝ} : OddGraph f ↔ reflFn f = f := by
  constructor
  · intro h; ext p; simp [reflFn, h p]
  · intro h p; have hp := congrFun h p; simp only [reflFn] at hp; linarith

lemma reflFn_add (f g : ℝ × ℝ → ℝ) :
    reflFn (fun p => f p + g p) = fun p => reflFn f p + reflFn g p := by
  ext p; simp [reflFn]; ring

lemma reflFn_sub (f g : ℝ × ℝ → ℝ) :
    reflFn (fun p => f p - g p) = fun p => reflFn f p - reflFn g p := by
  ext p; simp [reflFn]; ring

lemma reflFn_const_mul (t : ℝ) (f : ℝ × ℝ → ℝ) :
    reflFn (fun p => t * f p) = fun p => t * reflFn f p := by
  ext p; simp [reflFn]

lemma perX_reflFn {N : ℝ} {f : ℝ × ℝ → ℝ} (hf : PerX N f) : PerX N (reflFn f) := by
  rintro ⟨x, y⟩
  simp only [reflFn, Prod.neg_mk]
  have hper := hf (-x - 2 * π * N, -y)
  have heq : -(x + 2 * π * N) = -x - 2 * π * N := by ring
  have h2 : (-x - 2 * π * N) + 2 * π * N = -x := by ring
  dsimp only at hper
  rw [h2] at hper
  rw [heq, hper]

lemma continuousOn_reflFn {P : Profile} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ P.E)) : ContinuousOn (reflFn f) (univ ×ˢ P.E) := by
  refine (hf.comp continuous_neg.continuousOn ?_).neg
  intro q hq
  exact ⟨trivial, by simpa [Profile.E] using hq.2⟩

lemma aestronglyMeasurable_reflFn_time {I : Set ℝ} {P : Profile} {F : ℝ → ℝ × ℝ → ℝ}
    (hF : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => F s p) (volume.restrict I)) :
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => reflFn (F s) p) (volume.restrict I) := by
  intro p hp
  have hnp : (-p).2 ∈ P.E := by simpa [Profile.E] using hp
  exact (hF (-p) hnp).neg

/-- The period-shifted reflection `(x, y) ↦ (2πN - x, -y)` is a measurable equivalence on `ℝ × ℝ`. -/
def cylReflEquiv (N : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.subLeft (2 * π * N)).prodCongr (MeasurableEquiv.neg ℝ)

lemma cylReflEquiv_apply (N : ℝ) (q : ℝ × ℝ) :
    cylReflEquiv N q = (2 * π * N - q.1, -q.2) := rfl

lemma cylReflEquiv_measurePreserving {N : ℝ} (hN : 0 < N) (P : Profile) :
    MeasurePreserving (cylReflEquiv N) (cylMeasure N P) (cylMeasure N P) := by
  have h2πN : 0 < 2 * π * N := by positivity
  have hmp_x : MeasurePreserving (fun x : ℝ => 2 * π * N - x)
      (volume.restrict (Ioc 0 (2 * π * N))) (volume.restrict (Ioc 0 (2 * π * N))) := by
    have hmp0 : MeasurePreserving (fun x : ℝ => 2 * π * N - x) volume volume :=
      Measure.measurePreserving_sub_left volume (2 * π * N)
    have hpre : (fun x : ℝ => 2 * π * N - x) ⁻¹' Ioo 0 (2 * π * N) = Ioo 0 (2 * π * N) := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hres := hmp0.restrict_preimage_emb (MeasurableEquiv.subLeft (2 * π * N)).measurableEmbedding
      (Ioo 0 (2 * π * N))
    rw [hpre] at hres
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hmp_y : MeasurePreserving (fun y : ℝ => -y)
      (volume.restrict P.E) (volume.restrict P.E) := by
    have hmp0 : MeasurePreserving (fun y : ℝ => -y) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun y : ℝ => -y) ⁻¹' P.E = P.E := by
      ext y; simp [Profile.E]
    have hres := hmp0.restrict_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding P.E
    rwa [hpre] at hres
  exact hmp_x.prod hmp_y

lemma perX_cylReflEquiv {N : ℝ} {g : ℝ × ℝ → ℝ} (hper : PerX N g) (q : ℝ × ℝ) :
    g (cylReflEquiv N q) = g (-q) := by
  rw [cylReflEquiv_apply, show 2 * π * N - q.1 = -q.1 + 2 * π * N by ring]
  exact hper (-q)

lemma integrable_neg_cylMeasure {N : ℝ} (hN : 0 < N) {P : Profile}
    {g : ℝ × ℝ → ℝ} (hper : PerX N g) :
    Integrable (fun q => g (-q)) (cylMeasure N P) ↔ Integrable g (cylMeasure N P) := by
  have heq : (fun q => g (-q)) = g ∘ cylReflEquiv N := funext fun q => (perX_cylReflEquiv hper q).symm
  rw [heq]
  exact (cylReflEquiv_measurePreserving hN P).integrable_comp_emb (cylReflEquiv N).measurableEmbedding

lemma integral_neg_cylMeasure {N : ℝ} (hN : 0 < N) {P : Profile}
    {g : ℝ × ℝ → ℝ} (hper : PerX N g) :
    ∫ q, g (-q) ∂(cylMeasure N P) = ∫ q, g q ∂(cylMeasure N P) := by
  have heq : (fun q => g (-q)) = g ∘ cylReflEquiv N := funext fun q => (perX_cylReflEquiv hper q).symm
  rw [heq]
  exact (cylReflEquiv_measurePreserving hN P).integral_comp' g

lemma isTest_reflFn {N : ℝ} {P : Profile} {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) :
    IsTest N P (reflFn ψ) := by
  obtain ⟨hcd, hper, δ, hδ, hzero⟩ := hψ
  refine ⟨(hcd.comp contDiff_neg).neg, perX_reflFn hper, δ, hδ, ?_⟩
  rintro ⟨x, y⟩ hq
  simp only [reflFn, Prod.neg_mk]
  rw [hzero (-x, -y) (by simpa using hq), neg_zero]

lemma dxy_reflFn (i j : ℕ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dxy i j (reflFn ψ) q = -((-1 : ℝ) ^ (i + j) * dxy i j ψ (-q)) := by
  unfold dxy reflFn
  change iteratedFDeriv ℝ (i + j) (-(fun p => ψ (-p))) q _ = _
  rw [iteratedFDeriv_neg_apply, neg_apply,
    iteratedFDeriv_comp_neg_eq hψ (i + j) q]
  simp only [smul_eq_mul]

lemma weakL2_reflFn {N : ℝ} (hN : 0 < N) {P : Profile} (i j : ℕ)
    {f : ℝ × ℝ → ℝ} (hper : PerX N f) :
    weakL2 N P i j (reflFn f) = weakL2 N P i j f := by
  have hle : ∀ g : ℝ × ℝ → ℝ, PerX N g → weakL2 N P i j (reflFn g) ≤ weakL2 N P i j g := by
    intro g hg
    unfold weakL2
    refine iSup_le fun ⟨ψ, hψ, hψL2⟩ => ?_
    have hψ' : IsTest N P (reflFn ψ) := isTest_reflFn hψ
    have hψ'L2 : ∫ q, (reflFn ψ q) ^ 2 ∂(cylMeasure N P) ≤ 1 := by
      have hper2 : PerX N (fun q => ψ q ^ 2) := fun q => by simp [hψ.2.1 q]
      have heq : (fun q => (reflFn ψ q) ^ 2) = fun q => (fun p => ψ p ^ 2) (-q) := by
        ext q; simp [reflFn]
      rw [heq, integral_neg_cylMeasure hN hper2]
      exact hψL2
    have hper_prod : PerX N (fun q => g q * dxy i j (reflFn ψ) q) :=
      fun q => by simp [hg q, (Nonlinear.isTest_dxy hψ' i j).2.1 q]
    have hint_eq : |∫ q, reflFn g q * dxy i j ψ q ∂(cylMeasure N P)| =
        |∫ q, g q * dxy i j (reflFn ψ) q ∂(cylMeasure N P)| := by
      rw [← integral_neg_cylMeasure hN hper_prod]
      have hfn : (fun q => g (-q) * dxy i j (reflFn ψ) (-q)) =
          fun q => (-1 : ℝ) ^ (i + j) * (reflFn g q * dxy i j ψ q) := by
        ext q
        rw [dxy_reflFn i j hψ.1 (-q), neg_neg, reflFn_apply]
        ring
      rw [hfn, integral_const_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hint_eq]
    exact le_iSup_of_le ⟨reflFn ψ, hψ', hψ'L2⟩ le_rfl
  exact le_antisymm (hle f hper) (by
    have h1 := hle (reflFn f) (perX_reflFn hper)
    rwa [reflFn_involutive] at h1)

lemma hmLeJ_reflFn {N : ℝ} (hN : 0 < N) {P : Profile} {m J : ℕ}
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hper : PerX N f) (hf : HmLeJ N P m J f C) :
    HmLeJ N P m J (reflFn f) C := by
  refine ⟨?_, ?_⟩
  · exact ((integrable_neg_cylMeasure hN hper).mpr hf.1).neg
  · unfold hmSq
    have hcongr : ∀ i j, weakL2 N P i j (reflFn f) ^ 2 = weakL2 N P i j f ^ 2 :=
      fun i j => congrArg (· ^ 2) (weakL2_reflFn hN i j hper)
    simp_rw [hcongr]
    exact hf.2

lemma hmLe_reflFn {N : ℝ} (hN : 0 < N) {P : Profile} {m : ℕ}
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hper : PerX N f) (hf : HmLe N P m f C) :
    HmLe N P m (reflFn f) C :=
  hmLeJ_reflFn hN hper hf

lemma whmLe_reflFn {N : ℝ} (hN : 0 < N) {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} {A : ℝ}
    (hper : ∀ s ∈ I, PerX N (F s)) (hF : WHmLe N P m I wt F A) :
    WHmLe N P m I wt (fun s => reflFn (F s)) A :=
  fun s hs => hmLe_reflFn hN (hper s hs) (hF s hs)

lemma src_reflFn {N : ℕ} (hN : 1 ≤ N) {P : Profile} {m : ℕ} {I : Set ℝ} {wt : ℝ → ℝ}
    {F : ℝ → ℝ × ℝ → ℝ} (hF : Src N P m I wt F) :
    Src N P m I wt (fun s => reflFn (F s)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨A, hA⟩ := hF.bdd
  exact ⟨fun s hs => perX_reflFn (hF.per s hs),
    fun s hs => continuousOn_reflFn (hF.cont s hs),
    aestronglyMeasurable_reflFn_time hF.meas,
    A, whmLe_reflFn hNpos hF.per hA⟩

lemma hmContOn_reflFn {N : ℝ} (hN : 0 < N) {P : Profile} {i : ℕ} {I : Set ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (hper : ∀ s ∈ I, PerX N (f s)) (hf : HmContOn N P i I f) :
    HmContOn N P i I (fun s => reflFn (f s)) := by
  intro s hs ε hε
  obtain ⟨δ, hδ, hbd⟩ := hf s hs ε hε
  refine ⟨δ, hδ, fun s' hs' hdist => ?_⟩
  have hper_sub : PerX N (fun p => f s' p - f s p) :=
    fun q => by simp [hper s' hs' q, hper s hs q]
  have h1 := hmLe_reflFn hN hper_sub (hbd s' hs' hdist)
  rwa [reflFn_sub] at h1

/-! ### Section 2: Reflection Covariance of Cylinder Graph Operators -/

lemma limUnder_atTop_neg {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddGroup E] [ContinuousNeg E]
    {u : ℝ → E} (h : ∃ x, Tendsto u atTop (𝓝 x)) :
    limUnder atTop (fun d => -u d) = -(limUnder atTop u) := by
  obtain ⟨x, hx⟩ := h
  rw [hx.limUnder_eq, hx.neg.limUnder_eq]

lemma Gcut_even (ϱ : GevreyBump) (d : ℝ) (w : ℝ × ℝ) : Gcut ϱ d (-w) = Gcut ϱ d w := by
  unfold Gcut
  simp only [Prod.fst_neg, Prod.snd_neg, neg_div, ϱ.even, neg_sq]

lemma nearPotential_even (ϱ : GevreyBump) (d : ℝ) {θ : ℝ × ℝ → ℝ}
    (heven : ∀ z, θ (-z) = θ z) (z : ℝ × ℝ) :
    nearPotential ϱ d θ (-z) = nearPotential ϱ d θ z := by
  unfold nearPotential
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hsub : -z - -w = -(z - w) := by abel
  rw [hsub, Gcut_even, heven]

lemma Kd_odd (ϱ : GevreyBump) (d : ℝ) {θ : ℝ × ℝ → ℝ}
    (heven : ∀ z, θ (-z) = θ z) (z : ℝ × ℝ) :
    Kd ϱ d θ (-z) = -Kd ϱ d θ z := by
  have hfn : (fun w => nearPotential ϱ d θ (-w)) = nearPotential ϱ d θ :=
    funext (nearPotential_even ϱ d heven)
  have hfd : fderiv ℝ (nearPotential ϱ d θ) (-z) = -(fderiv ℝ (nearPotential ϱ d θ) z) := by
    have h1 := fderiv_comp_neg_eq (nearPotential ϱ d θ) z
    rw [hfn] at h1
    rw [← neg_neg (fderiv ℝ (nearPotential ϱ d θ) (-z)), ← h1]
  unfold Kd
  ext <;> simp [hfd]

lemma fullVel_odd (ϱ : GevreyBump) {θ : ℝ × ℝ → ℝ}
    (heven : ∀ z, θ (-z) = θ z) {z : ℝ × ℝ}
    (hconv : ∃ v, Tendsto (fun d : ℝ => Kd ϱ d θ z) atTop (𝓝 v)) :
    fullVel ϱ θ (-z) = -fullVel ϱ θ z := by
  unfold fullVel
  have hfun : (fun d => Kd ϱ d θ (-z)) = fun d => -Kd ϱ d θ z :=
    funext fun d => Kd_odd ϱ d heven z
  rw [hfun, limUnder_atTop_neg hconv]

lemma selfVel_odd (ϱ : GevreyBump) (k : Option ℝ) {θ : ℝ × ℝ → ℝ}
    (heven : ∀ z, θ (-z) = θ z) {z : ℝ × ℝ}
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d θ z) atTop (𝓝 v)) :
    selfVel ϱ k θ (-z) = -selfVel ϱ k θ z := by
  cases k with
  | none => exact fullVel_odd ϱ heven (hconv rfl)
  | some d => exact Kd_odd ϱ d heven z

lemma physScalar_even {P : Profile} (hP : P.IsStrip) {lam : ℝ} {Z : ℝ × ℝ → ℝ}
    (hZ : GraphOK P Z) (hodd : OddGraph Z) (z : ℝ × ℝ) :
    physScalar P lam Z (-z) = physScalar P lam Z z := by
  unfold physScalar
  have harg : (lam * (-z).1, (-z).2) = -(lam * z.1, z.2) := by ext <;> simp
  rw [harg]
  exact graphScalar_even P hP Z hZ hodd (lam * z.1, z.2)

lemma graphVel_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam : ℝ} {Z : ℝ × ℝ → ℝ} (hZ : GraphOK P Z) (hodd : OddGraph Z) (q : ℝ × ℝ)
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v)) :
    graphVel ϱ k P lam Z (-q) = -graphVel ϱ k P lam Z q := by
  unfold graphVel
  have harg : ((-q).1 / lam, (-q).2 + Z (-q)) = -(q.1 / lam, q.2 + Z q) := by
    rw [hodd q]; ext <;> simp [neg_div]; ring
  rw [harg]
  exact selfVel_odd ϱ k (physScalar_even hP hZ hodd) hconv

lemma graphA_odd {lam Bhat : ℝ} {Φ u : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : OddGraph Z) (q : ℝ × ℝ)
    (hu : u (-(q.1 / lam, q.2 + Z q)) = -u (q.1 / lam, q.2 + Z q)) :
    graphA lam Bhat Φ u Z (-q) = -graphA lam Bhat Φ u Z q := by
  unfold graphA
  have h1 : ((-q).1 / lam, (-q).2 + Z (-q)) = -(q.1 / lam, q.2 + Z q) := by
    rw [hZ q]; ext <;> simp [neg_div]; ring
  have h2 : ((-q).1, (-q).2 + Z (-q)) = -(q.1, q.2 + Z q) := by
    rw [hZ q]; ext <;> simp; ring
  rw [h1, h2, hu, hΦ, hZ q]
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

lemma graphC_odd {lam : ℝ} {Φ u : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : OddGraph Z) (q : ℝ × ℝ)
    (hu : u (-(q.1 / lam, q.2 + Z q)) = -u (q.1 / lam, q.2 + Z q)) :
    graphC lam Φ u Z (-q) = -graphC lam Φ u Z q := by
  unfold graphC
  have h1 : ((-q).1 / lam, (-q).2 + Z (-q)) = -(q.1 / lam, q.2 + Z q) := by
    rw [hZ q]; ext <;> simp [neg_div]; ring
  have h2 : ((-q).1, (-q).2 + Z (-q)) = -(q.1, q.2 + Z q) := by
    rw [hZ q]; ext <;> simp; ring
  rw [h1, h2, hu, hΦ]
  simp only [Prod.snd_neg]
  ring

lemma deriv_x_oddGraph {f : ℝ × ℝ → ℝ} (hodd : OddGraph f) (q : ℝ × ℝ) :
    deriv (fun x => f (x, (-q).2)) (-q).1 = deriv (fun x => f (x, q.2)) q.1 := by
  have hfn : (fun x => f (x, -q.2)) = fun x => -f (-x, q.2) := by
    ext x
    have h := hodd (-x, q.2)
    simp only [Prod.neg_mk, neg_neg] at h
    linarith
  simp only [Prod.fst_neg, Prod.snd_neg]
  rw [hfn]
  have h1 : deriv (fun x => -f (-x, q.2)) (-q.1) = -deriv (fun x => f (-x, q.2)) (-q.1) :=
    deriv.neg
  rw [h1, deriv_comp_neg (fun x => f (x, q.2)) (-q.1), neg_neg, neg_neg]

lemma graphAZ_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : GraphOK P Z) (hodd : OddGraph Z) (q : ℝ × ℝ)
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v)) :
    graphAZ ϱ k P lam Bhat Φ Z (-q) = -graphAZ ϱ k P lam Bhat Φ Z q :=
  graphA_odd hΦ hodd q (selfVel_odd ϱ k (physScalar_even hP hZ hodd) hconv)

lemma graphF_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : GraphOK P Z) (hodd : OddGraph Z) (q : ℝ × ℝ)
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v)) :
    graphF ϱ k P lam Bhat Φ Z (-q) = -graphF ϱ k P lam Bhat Φ Z q := by
  unfold graphF graphRHS
  have hu := selfVel_odd ϱ k (physScalar_even hP hZ hodd) hconv
  rw [graphC_odd hΦ hodd q hu, graphA_odd hΦ hodd q hu, deriv_x_oddGraph hodd q]
  ring

lemma Tcut_even_of_odd_even (ϱ : GevreyBump) (d lam : ℝ) (P : Profile)
    {Z h : ℝ × ℝ → ℝ} (hZ : OddGraph Z) (hh : ∀ r, h (-r) = h r) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z h (-a) = Tcut ϱ d lam P Z h a := by
  unfold Tcut
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict P.E) (volume.restrict P.E) := by
    have hpre : Neg.neg ⁻¹' P.E = P.E := by ext y; simp [Profile.E]
    have hres := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding P.E
    rwa [hpre] at hres
  rw [← hmp.integral_comp' (fun y' =>
    Gcut ϱ d (((-a).1 - -x') / lam, (-a).2 - y' + Z (-a) - Z (-x', y')) * h (-x', y') / lam)]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E P) fun y' _ => ?_
  change Gcut ϱ d (((-a).1 - -x') / lam, (-a).2 - -y' + Z (-a) - Z (-x', -y')) * h (-x', -y') / lam = _
  have harg : (((-a).1 - -x') / lam, (-a).2 - -y' + Z (-a) - Z (-x', -y')) =
      -((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) := by
    have h1 := hZ a
    have h2 := hZ (x', y')
    simp only [Prod.neg_mk] at h2
    ext <;> simp [h1, h2] <;> ring
  rw [harg, Gcut_even]
  have hh' := hh (x', y')
  simp only [Prod.neg_mk] at hh'
  rw [hh']

lemma dxT_odd (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile)
    {Z h : ℝ × ℝ → ℝ} (hZ : OddGraph Z) (hh : ∀ r, h (-r) = h r) (a : ℝ × ℝ)
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z h (x, a.2)) a.1) atTop (𝓝 v)) :
    dxT ϱ k lam P Z h (-a) = -dxT ϱ k lam P Z h a := by
  have hstep : ∀ d : ℝ, ∀ b : ℝ × ℝ,
      deriv (fun x => Tcut ϱ d lam P Z h (x, (-b).2)) (-b).1 =
        -deriv (fun x => Tcut ϱ d lam P Z h (x, b.2)) b.1 := fun d b => by
    have hfn : (fun x => Tcut ϱ d lam P Z h (x, -b.2)) = fun x => Tcut ϱ d lam P Z h (-x, b.2) := by
      ext x
      have h1 := Tcut_even_of_odd_even ϱ d lam P hZ hh (-x, b.2)
      simpa only [Prod.neg_mk, neg_neg] using h1
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [hfn, deriv_comp_neg (fun x => Tcut ϱ d lam P Z h (x, b.2)) (-b.1), neg_neg]
  cases k with
  | some d => exact hstep d a
  | none =>
    unfold dxT
    dsimp only
    have hfun : (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z h (x, (-a).2)) (-a).1) =
        fun d : ℝ => -deriv (fun x => Tcut ϱ d lam P Z h (x, a.2)) a.1 :=
      funext fun d => hstep d a
    rw [hfun, limUnder_atTop_neg (hconv rfl)]

lemma divΦ_even_of_odd {lam : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (z : ℝ × ℝ) :
    divΦ lam Φ (-z) = divΦ lam Φ z := by
  have hfn : (fun w => -Φ (-w)) = Φ := funext fun w => by rw [hΦ w, neg_neg]
  have hfd : fderiv ℝ Φ (-z) = fderiv ℝ Φ z := by
    have h1 : fderiv ℝ (fun w => -Φ (-w)) z = -(fderiv ℝ (fun w => Φ (-w)) z) :=
      fderiv_neg
    rw [fderiv_comp_neg_eq, neg_neg, hfn] at h1
    exact h1.symm
  unfold divΦ
  rw [hfd]

lemma linF_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : GraphOK P Z) (hZodd : OddGraph Z) (hfodd : OddGraph f)
    (a : ℝ × ℝ)
    (hconvA : ∀ x : ℝ, k = none → ∃ v,
      Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (x / lam, a.2 + Z (x, a.2))) atTop (𝓝 v))
    (hconvT : k = none → ∃ v,
      Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, a.2)) a.1) atTop (𝓝 v)) :
    linF ϱ k P lam Bhat Φ Z f (-a) = -linF ϱ k P lam Bhat Φ Z f a := by
  unfold linF
  have hAf_deriv : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, (-a).2) * f (x, (-a).2)) (-a).1 =
      -deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * f (x, a.2)) a.1 := by
    have hfn : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, -a.2) * f (x, -a.2)) =
        fun x => graphAZ ϱ k P lam Bhat Φ Z (-x, a.2) * f (-x, a.2) := by
      ext x
      have h1 := graphAZ_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZodd (-x, a.2) (hconvA (-x))
      have h2 := hfodd (-x, a.2)
      simp only [Prod.neg_mk, neg_neg] at h1 h2
      rw [h1, h2]; ring
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [hfn, deriv_comp_neg (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * f (x, a.2)) (-a.1),
      neg_neg]
  have hpf_even : ∀ r : ℝ × ℝ, P.p (-r).2 * f (-r) = P.p r.2 * f r := fun r => by
    have hp : P.p (-r.2) = -P.p r.2 := by
      unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
    simp only [Prod.snd_neg, hp, hfodd r]; ring
  have hdxT := dxT_odd ϱ k lam P hZodd hpf_even a hconvT
  have hdiv : divΦ lam Φ ((-a).1, (-a).2 + Z (-a)) = divΦ lam Φ (a.1, a.2 + Z a) := by
    have harg : ((-a).1, (-a).2 + Z (-a)) = -(a.1, a.2 + Z a) := by
      rw [hZodd a]; ext <;> simp; ring
    rw [harg]
    exact divΦ_even_of_odd hΦ _
  rw [hAf_deriv, hdxT, hdiv, hfodd a]
  ring

lemma transportCoeff_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p)
    (hZ : GraphOK P Z) (hZu : GraphOK P (fun a => Z a + u a))
    (hZodd : OddGraph Z) (huodd : OddGraph u) (q : ℝ × ℝ)
    (hconvZ : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (q.1 / lam, q.2 + Z q)) atTop (𝓝 v))
    (hconvZu : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam (fun a => Z a + u a))
      (q.1 / lam, q.2 + (Z q + u q))) atTop (𝓝 v)) :
    transportCoeff ϱ k P lam Bhat Φ Z u (-q) = -transportCoeff ϱ k P lam Bhat Φ Z u q := by
  unfold transportCoeff
  have hodd_sum : OddGraph (fun a => Z a + u a) := fun a => by dsimp only; rw [hZodd a, huodd a]; ring
  rw [graphAZ_odd ϱ k hP (Bhat := Bhat) hΦ hZu hodd_sum q hconvZu,
    graphAZ_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZodd q hconvZ]
  ring

lemma quadQ_odd (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p)
    (hZ : GraphOK P Z) (hZf : GraphOK P (fun a => Z a + f a))
    (hZodd : OddGraph Z) (hfodd : OddGraph f) (q : ℝ × ℝ)
    (hconvZ : ∀ x : ℝ, k = none → ∃ v,
      Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (x / lam, q.2 + Z (x, q.2))) atTop (𝓝 v))
    (hconvZf : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam (fun a => Z a + f a))
      (q.1 / lam, q.2 + (Z q + f q))) atTop (𝓝 v))
    (hconvT : k = none → ∃ v,
      Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * f r) (x, q.2)) q.1) atTop (𝓝 v)) :
    quadQ ϱ k P lam Bhat Φ Z f (-q) = -quadQ ϱ k P lam Bhat Φ Z f q := by
  unfold quadQ
  have hodd_sum : OddGraph (fun a => Z a + f a) := fun a => by dsimp only; rw [hZodd a, hfodd a]; ring
  rw [graphF_odd ϱ k hP (Bhat := Bhat) hΦ hZf hodd_sum q hconvZf,
    graphF_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZodd q (hconvZ q.1),
    linF_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZodd hfodd q hconvZ hconvT,
    transportCoeff_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZf hZodd hfodd q (hconvZ q.1) hconvZf,
    deriv_x_oddGraph hfodd q]
  ring

/-! ### Section 3: Reflection Covariance of `fcos`, `fsin`, `ProjEq`, `ranP`, `liftZ`, `LowFreq` -/

lemma fcos_reflFn {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hper : PerX N f) (y : ℝ) :
    fcos N n (reflFn f) y = -fcos N n f (-y) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  unfold fcos reflFn
  simp only [Prod.neg_mk]
  have hchg := intervalIntegral.integral_comp_sub_left
    (fun x => -f (-x, -y) * cos (n * x / N)) (2 * π * N) (a := 0) (b := 2 * π * N)
  simp only [sub_zero, sub_self] at hchg
  rw [← hchg]
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hf_eq : f (-(2 * π * N - x), -y) = f (x, -y) := by
    have h := hper (x - 2 * π * N, -y)
    have h1 : -(2 * π * N - x) = x - 2 * π * N := by ring
    have h2 : x - 2 * π * N + 2 * π * N = x := by ring
    dsimp only at h
    rw [h2] at h; rw [h1, h]
  have hcos_eq : cos (n * (2 * π * N - x) / N) = cos (n * x / N) := by
    have h1 : (n : ℝ) * (2 * π * N - x) / N = -(n * x / N) + (n : ℕ) * (2 * π) := by
      field_simp [hNpos.ne']; ring
    rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
  simp only [hf_eq, hcos_eq]
  ring

lemma fsin_reflFn {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hper : PerX N f) (y : ℝ) :
    fsin N n (reflFn f) y = fsin N n f (-y) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  unfold fsin reflFn
  simp only [Prod.neg_mk]
  have hchg := intervalIntegral.integral_comp_sub_left
    (fun x => -f (-x, -y) * sin (n * x / N)) (2 * π * N) (a := 0) (b := 2 * π * N)
  simp only [sub_zero, sub_self] at hchg
  rw [← hchg]
  apply congrArg ((π * N)⁻¹ * ·)
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hf_eq : f (-(2 * π * N - x), -y) = f (x, -y) := by
    have h := hper (x - 2 * π * N, -y)
    have h1 : -(2 * π * N - x) = x - 2 * π * N := by ring
    have h2 : x - 2 * π * N + 2 * π * N = x := by ring
    dsimp only at h
    rw [h2] at h; rw [h1, h]
  have hsin_eq : sin (n * (2 * π * N - x) / N) = -sin (n * x / N) := by
    have h1 : (n : ℝ) * (2 * π * N - x) / N = -(n * x / N) + (n : ℕ) * (2 * π) := by
      field_simp [hNpos.ne']; ring
    rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_neg]
  simp only [hf_eq, hsin_eq]
  ring

lemma pairP_comp_neg {S : Shear} (hφ : ∀ y, S.P.φ (-y) = S.P.φ y) (Pv w : ℝ → ℝ) :
    S.pairP Pv (fun y => w (-y)) = -S.pairP Pv w := by
  unfold Shear.pairP
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict S.P.E) (volume.restrict S.P.E) := by
    have hpre : Neg.neg ⁻¹' S.P.E = S.P.E := by ext y; simp [Profile.E]
    have hres := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding S.P.E
    rwa [hpre] at hres
  rw [← hmp.integral_comp' (fun y => Pv |y| * Real.sign y * S.P.φ y * w (-y)), ← integral_neg]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E S.P) fun y _ => ?_
  change Pv |-y| * Real.sign (-y) * S.P.φ (-y) * w (- -y) = _
  simp only [abs_neg, Real.sign_neg, hφ y, neg_neg]
  ring

lemma pairQ_comp_neg {S : Shear} (hφ : ∀ y, S.P.φ (-y) = S.P.φ y) (q w : ℝ → ℝ) :
    S.pairQ q (fun y => w (-y)) = S.pairQ q w := by
  unfold Shear.pairQ
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict S.P.E) (volume.restrict S.P.E) := by
    have hpre : Neg.neg ⁻¹' S.P.E = S.P.E := by ext y; simp [Profile.E]
    have hres := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding S.P.E
    rwa [hpre] at hres
  rw [← hmp.integral_comp' (fun y => q |y| * S.P.φ y * w (-y))]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E S.P) fun y _ => ?_
  change q |-y| * S.P.φ (-y) * w (- -y) = _
  simp only [abs_neg, hφ y, neg_neg]

lemma pairP_neg_fun {S : Shear} (Pv w : ℝ → ℝ) :
    S.pairP Pv (fun y => -w y) = -S.pairP Pv w := by
  unfold Shear.pairP
  rw [← integral_neg]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E S.P) fun y _ => by ring

lemma pairQ_neg_fun {S : Shear} (q w : ℝ → ℝ) :
    S.pairQ q (fun y => -w y) = -S.pairQ q w := by
  unfold Shear.pairQ
  rw [← integral_neg]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E S.P) fun y _ => by ring

lemma projEq_reflFn {S : Shear} (hφ : ∀ y, S.P.φ (-y) = S.P.φ y)
    {lamf : ℝ} {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ}
    {f : ℝ × ℝ → ℝ} (hper : PerX N f) (α β : ℕ → ℝ) :
    ProjEq S lamf N Ap (reflFn f) α (fun n => -β n) ↔ ProjEq S lamf N Ap f α β := by
  unfold ProjEq Shear.growRe Shear.growIm
  refine forall₂_congr fun n _ => ?_
  have hc : fcos N n (reflFn f) = fun y => -(fun t => fcos N n f (-t)) y :=
    funext (fcos_reflFn hN n hper)
  have hs : fsin N n (reflFn f) = fun y => fsin N n f (-y) :=
    funext (fsin_reflFn hN n hper)
  rw [hc, hs, pairP_neg_fun, pairP_comp_neg hφ, pairQ_neg_fun, pairQ_comp_neg hφ,
    pairP_comp_neg hφ, pairQ_comp_neg hφ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma projEq_zero_reflFn {S : Shear} (hφ : ∀ y, S.P.φ (-y) = S.P.φ y)
    {lamf : ℝ} {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ}
    {f : ℝ × ℝ → ℝ} (hper : PerX N f) :
    ProjEq S lamf N Ap (reflFn f) (fun _ => 0) (fun _ => 0) ↔
      ProjEq S lamf N Ap f (fun _ => 0) (fun _ => 0) := by
  have h := projEq_reflFn hφ (lamf := lamf) hN (Ap := Ap) hper (fun _ => 0) (fun _ => 0)
  simpa only [neg_zero] using h

lemma liftZ_reflFn {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ) :
    reflFn (liftZ S lamf N Ap α β) = liftZ S lamf N Ap α (fun n => -β n) := by
  ext p
  unfold reflFn liftZ
  simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, neg_div, Real.cos_neg, Real.sin_neg]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hUodd : ∀ y, S.U (-y) = -S.U y := fun y => by rw [hS.hU]; exact stripU_odd hS.strip y
  have hre : waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
      (S.pOf (lamf * n / N) 0) (-p.2) =
      -waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) p.2 := by
    unfold waveFre
    rw [hUodd, Real.sign_neg, abs_neg]; ring
  have him : waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
      (S.pOf (lamf * n / N) 0) (-p.2) =
      waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
        (S.pOf (lamf * n / N) 0) p.2 := by
    unfold waveFim
    rw [hUodd, Real.sign_neg, abs_neg]; ring
  rw [hre, him]; ring

lemma lowFreq_reflFn {N : ℕ} (hN : 1 ≤ N) {P : Profile} {f : ℝ × ℝ → ℝ}
    (hper : PerX N f) (hf : LowFreq N P f) :
    LowFreq N P (reflFn f) := by
  intro n hn y hy
  have hny : -y ∈ P.E := by simpa [Profile.E] using hy
  rw [fcos_reflFn hN n hper y, fsin_reflFn hN n hper y, (hf n hn (-y) hny).1, (hf n hn (-y) hny).2]
  simp

/-! ### Section 4: Closedness of Weighted `H^m` Balls in `Disc I →ᵇ CylHmSub N P (m - 1)` -/

/-- The weighted `H^m` ball `{u | ∀ s, HmLe N P m (cylHmRep (u ⟨s⟩)) (B * wt s)}` is closed
in the sup-norm Banach space `Disc I →ᵇ CylHmSub N P k` (`k ≥ 2`). -/
theorem isClosed_disc_whmLe {I : Set ℝ} {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k m : ℕ} (hk : 2 ≤ k) (wt : ℝ → ℝ) (B : ℝ) :
    IsClosed {F : BoundedContinuousFunction (Disc I) (CylHmSub N P k) |
      ∀ s : I, HmLe N P m (cylHmRep (F ⟨s⟩)) (B * wt s.1)} := by
  have heq : {F : BoundedContinuousFunction (Disc I) (CylHmSub N P k) |
        ∀ s : I, HmLe N P m (cylHmRep (F ⟨s⟩)) (B * wt s.1)} =
      ⋂ s : I, (fun F : BoundedContinuousFunction (Disc I) (CylHmSub N P k) => F ⟨s⟩) ⁻¹'
        {w : CylHmSub N P k | HmLe N P m (cylHmRep w) (B * wt s.1)} := by
    ext F; simp
  rw [heq]
  refine isClosed_iInter fun s => ?_
  have heval : Continuous (fun F : BoundedContinuousFunction (Disc I) (CylHmSub N P k) => F ⟨s⟩) :=
    LipschitzWith.continuous (K := 1) fun F₁ F₂ => by
      have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := F₁) (g := F₂) (⟨s⟩ : Disc I)
      simpa [edist_dist] using h1
  exact (isClosed_cylHmSub_hmLe hN hP hk).preimage heval

/-! ### Section 5: Regularity Upgrade (`MildSol + HmContOn 3 + WHmLe m → ContDiffOn ℝ 1 + HasDerivWithinAt`) -/

/-- `UniqueDiffOn ℝ (Icc a b ×ˢ (univ ×ˢ P.E))` for `a < b` and `P.IsStrip`. -/
lemma uniqueDiffOn_time_strip {P : Profile} (hP : P.IsStrip) {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
  have hPE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
    rw [hE]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  exact (uniqueDiffOn_Icc hab).prod hPE

/-- Fundamental Theorem of Calculus on a closed interval `Icc a b` (`a < b`) for a continuous function. -/
lemma integral_hasDerivWithinAt_Icc {a b s : ℝ} (_hab : a < b) (hs : s ∈ Icc a b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    HasDerivWithinAt (fun σ => ∫ τ in a..σ, g τ) (g s) (Icc a b) s := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hg s hs c hc
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine ⟨δ, hδ, fun σ ⟨hσ_ball, hσ_I⟩ => ?_⟩
  have hInt_as : IntervalIntegrable g volume a s :=
    (hg.mono (uIcc_subset_Icc ⟨le_rfl, _hab.le⟩ hs)).intervalIntegrable
  have hInt_sσ : IntervalIntegrable g volume s σ :=
    (hg.mono (uIcc_subset_Icc hs hσ_I)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hInt_as hInt_sσ
  have hsub : (∫ τ in a..σ, g τ) - (∫ τ in a..s, g τ) - (σ - s) * g s =
      ∫ τ in s..σ, (g τ - g s) := by
    rw [← hadd, add_sub_cancel_left,
      intervalIntegral.integral_sub hInt_sσ intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  change ‖(∫ τ in a..σ, g τ) - (∫ τ in a..s, g τ) - (σ - s) * g s‖ ≤ c * ‖σ - s‖
  rw [hsub]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := c) (fun τ hτ => by
    have hτ_mem : τ ∈ uIcc s σ := Ioc_subset_Icc_self hτ
    have hτ_I : τ ∈ Icc a b := uIcc_subset_Icc hs hσ_I hτ_mem
    have hτ_d : dist τ s < δ := by
      have h1 : |τ - s| ≤ |σ - s| := by
        rcases le_total s σ with hle | hle
        · rw [uIcc_of_le hle] at hτ_mem
          rw [abs_of_nonneg (by linarith [hτ_mem.1]), abs_of_nonneg (by linarith)]
          linarith [hτ_mem.2]
        · rw [uIcc_of_ge hle] at hτ_mem
          rw [abs_of_nonpos (by linarith [hτ_mem.2]), abs_of_nonpos (by linarith)]
          linarith [hτ_mem.1]
      have hσ_d : |σ - s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hσ_ball
      rw [Real.dist_eq]; exact h1.trans_lt hσ_d
    have hcl := (hclose τ hτ_I hτ_d).le
    rwa [Real.dist_eq, ← Real.norm_eq_abs] at hcl)
  simpa [Real.norm_eq_abs] using hbd

/-- **Regularity upgrade for mild solutions** (`sqg.tex` §§11.2, 11.4, 11.5):
If `f(s, p)` is a mild solution of `∂_s f = G(s, p)` on `I = Icc a b` (`a < b`),
with `f(s)` periodic and continuous on `univ ×ˢ P.E`, uniformly bounded in `H^3` (or `H^m` for `m ≥ 3`),
continuous in time in `H^3` (`HmContOn N P 3 I f`), and `G(s, p)` jointly continuous on
`I ×ˢ (univ ×ˢ P.E)`, then:
1. `HasDerivWithinAt (fun σ => f σ p) (G s p) I s` for every `s ∈ I`, `p.2 ∈ P.E`;
2. `ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => f x.1 x.2) (I ×ˢ (univ ×ˢ P.E))`! -/
theorem mildSol_to_contDiffOn1_hasDeriv {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {a b : ℝ} (hab : a < b) {f G : ℝ → ℝ × ℝ → ℝ}
    (hper : ∀ s ∈ Icc a b, PerX N (f s))
    (hcont_sp : ∀ s ∈ Icc a b, ContinuousOn (f s) ((univ : Set ℝ) ×ˢ P.E))
    (hH3 : ∀ s ∈ Icc a b, ∃ B, HmLe N P 3 (f s) B)
    (hH3_cont : HmContOn N P 3 (Icc a b) f)
    (hG_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) (Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E)))
    (hmild : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      f s₂ p - f s₁ p = ∫ σ in s₁..s₂, G σ p) :
    (∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      HasDerivWithinAt (fun σ => f σ p) (G s p) (Icc a b) s) ∧
    ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => f x.1 x.2) (Icc a b ×ˢ ((univ : Set ℝ) ×ˢ P.E)) := by
  set I : Set ℝ := Icc a b
  set D : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ P.E
  have hU_D : UniqueDiffOn ℝ D := by
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := symE_eq_union hP.lo_pos
    change UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E)
    rw [hE]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  have hU_ID : UniqueDiffOn ℝ (I ×ˢ D) := uniqueDiffOn_time_strip hP hab
  -- Part 1: `HasDerivWithinAt` in `s` via FTC on `f(s, p) = f(a, p) + ∫_a^s G(σ, p) dσ`!
  have hderiv_s : ∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      HasDerivWithinAt (fun σ => f σ p) (G s p) I s := by
    intro s hs p hp
    have hGp_cont : ContinuousOn (fun σ => G σ p) I :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ => ⟨hσ, trivial, hp⟩
    have hint_deriv := integral_hasDerivWithinAt_Icc hab hs hGp_cont
    have heq_on : EqOn (fun σ => f σ p) (fun σ => f a p + ∫ τ in a..σ, G τ p) I := by
      intro σ hσ
      have hm := hmild a ⟨le_rfl, hab.le⟩ σ hσ p hp
      linarith
    have hadd : HasDerivWithinAt (fun σ => f a p + ∫ τ in a..σ, G τ p) (0 + G s p) I s :=
      (hasDerivWithinAt_const s I (f a p)).add hint_deriv
    rw [zero_add] at hadd
    exact hadd.congr heq_on (heq_on hs)
  -- Part 2: Spatial `C¹` and uniform continuity of `s ↦ fderivWithin ℝ (f s) D p` via `sobolevRep_cmLe`!
  obtain ⟨Csob, hCsob_pos, hsob⟩ := sobolevRep_cmLe hP 1
  have hcm1 : ∀ s ∈ I, ∃ M, CmLe P 1 (f s) M := fun s hs => by
    obtain ⟨B, hB⟩ := hH3 s hs
    have hB_abs : HmLe N P 3 (f s) |B| :=
      ⟨hB.1, hB.2.trans (by rw [sq_abs])⟩
    have hrep := hsob N (f s) |B| hN (abs_nonneg B) hB_abs
    have heq : EqOn (sobolevRep N P (f s)) (f s) D :=
      sobolevRep_eq_of_continuousOn hN hP (abs_nonneg B) (hper s hs) (hcont_sp s hs)
        (hmLe_mono_order (by omega : 2 ≤ 3) hB_abs)
    refine ⟨Csob * |B|, hrep.1.congr heq.symm, fun k hk p hp => ?_⟩
    rw [iteratedFDerivWithin_congr heq.symm hp]
    exact hrep.2 k hk p hp
  have hdiff_cm1 : ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ ε > 0, HmLe N P 3 (fun p => f s₁ p - f s₂ p) ε →
      CmLe P 1 (fun p => f s₁ p - f s₂ p) (Csob * ε) := fun s₁ hs₁ s₂ hs₂ ε hε hbd => by
    have hrep := hsob N (fun p => f s₁ p - f s₂ p) ε hN hε.le hbd
    have hper_sub : PerX N (fun p => f s₁ p - f s₂ p) :=
      fun q => by simp [hper s₁ hs₁ q, hper s₂ hs₂ q]
    have hcont_sub : ContinuousOn (fun p => f s₁ p - f s₂ p) D :=
      (hcont_sp s₁ hs₁).sub (hcont_sp s₂ hs₂)
    have heq : EqOn (sobolevRep N P (fun p => f s₁ p - f s₂ p)) (fun p => f s₁ p - f s₂ p) D :=
      sobolevRep_eq_of_continuousOn hN hP hε.le hper_sub hcont_sub
        (hmLe_mono_order (by omega : 2 ≤ 3) hbd)
    refine ⟨hrep.1.congr heq.symm, fun k hk p hp => ?_⟩
    rw [iteratedFDerivWithin_congr heq.symm hp]
    exact hrep.2 k hk p hp
  -- Candidate total Fréchet derivative `L(s, p)(ds, dp) = ds * G(s, p) + fderivWithin ℝ (f s) D p dp`!
  let L : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ) →L[ℝ] ℝ) := fun x =>
    (G x.1 x.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      (fderivWithin ℝ (f x.1) D x.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  -- Joint continuity of `x ↦ fderivWithin ℝ (f x.1) D x.2` on `I ×ˢ D`!
  have hDf_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => fderivWithin ℝ (f x.1) D x.2) (I ×ˢ D) := by
    rw [Metric.continuousOn_iff]
    intro ⟨s₀, p₀⟩ ⟨hs₀, hp₀⟩ ε hε
    obtain ⟨M₀, hM₀⟩ := hcm1 s₀ hs₀
    have hDf0_cont : ContinuousOn (fderivWithin ℝ (f s₀) D) D :=
      hM₀.1.continuousOn_fderivWithin hU_D (by simp)
    obtain ⟨δ₁, hδ₁, hsp_close⟩ := Metric.continuousOn_iff.mp hDf0_cont p₀ hp₀ (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, htime_close⟩ := hH3_cont s₀ hs₀ (ε / (3 * Csob)) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, p⟩ ⟨hs, hp⟩ hdist => ?_⟩
    rw [Prod.dist_eq] at hdist
    have hds : |s - s₀| < δ₂ := by
      have h1 : dist s s₀ < min δ₁ δ₂ := lt_of_le_of_lt (le_max_left _ _) hdist
      rw [Real.dist_eq] at h1
      exact h1.trans_le (min_le_right _ _)
    have hdp : dist p p₀ < δ₁ :=
      (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_left _ _)
    have hsub_cm1 := hdiff_cm1 s hs s₀ hs₀ (ε / (3 * Csob)) (by positivity) (htime_close s hs hds)
    obtain ⟨M, hM⟩ := hcm1 s hs
    have hfd_sub : fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p =
        fderivWithin ℝ (fun q => f s q - f s₀ q) D p := by
      have hd1 : DifferentiableWithinAt ℝ (f s) D p := (hM.1.differentiableOn (by simp)) p hp
      have hd0 : DifferentiableWithinAt ℝ (f s₀) D p := (hM₀.1.differentiableOn (by simp)) p hp
      exact (fderivWithin_sub (hU_D p hp) hd1 hd0).symm
    have hnorm1 : ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p‖ ≤ ε / 3 := by
      rw [hfd_sub, ← norm_iteratedFDerivWithin_one (fun q => f s q - f s₀ q) (hU_D p hp)]
      calc ‖iteratedFDerivWithin ℝ 1 (fun q => f s q - f s₀ q) D p‖
          ≤ Csob * (ε / (3 * Csob)) := hsub_cm1.2 1 le_rfl p hp
        _ = ε / 3 := by field_simp [hCsob_pos.ne']
    have hnorm2 : ‖fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hsp_close p hp hdp
    rw [dist_eq_norm]
    calc ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p₀‖
        = ‖(fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p) +
            (fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀)‖ := by abel_nf
      _ ≤ ‖fderivWithin ℝ (f s) D p - fderivWithin ℝ (f s₀) D p‖ +
            ‖fderivWithin ℝ (f s₀) D p - fderivWithin ℝ (f s₀) D p₀‖ := norm_add_le _ _
      _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hnorm1 hnorm2
      _ < ε := by linarith
  have hL_cont : ContinuousOn L (I ×ˢ D) := by
    have h1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => G x.1 x.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (I ×ˢ D) :=
      hG_cont.smul continuousOn_const
    have h2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        (fderivWithin ℝ (f x.1) D x.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (I ×ˢ D) :=
      (ContinuousLinearMap.compL ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) |>.continuous.comp_continuousOn hDf_cont
    exact h1.add h2
  -- Verify `HasFDerivWithinAt (fun x => f x.1 x.2) (L x₀) (I ×ˢ D) x₀` at every `x₀ ∈ I ×ˢ D`!
  have hfd_joint : ∀ x₀ ∈ I ×ˢ D,
      HasFDerivWithinAt (fun x : ℝ × (ℝ × ℝ) => f x.1 x.2) (L x₀) (I ×ˢ D) x₀ := by
    rintro ⟨s₀, p₀⟩ ⟨hs₀, hp₀⟩
    obtain ⟨M₀, hM₀⟩ := hcm1 s₀ hs₀
    have hfd_sp : HasFDerivWithinAt (f s₀) (fderivWithin ℝ (f s₀) D p₀) D p₀ :=
      ((hM₀.1.differentiableOn (by simp)) p₀ hp₀).hasFDerivWithinAt
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hsp_o := (Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hfd_sp))
      (c := c / 2) (by linarith)
    obtain ⟨δ₁, hδ₁, hsp_bd⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hsp_o
    obtain ⟨δ₂, hδ₂, hG_close⟩ := Metric.continuousOn_iff.mp hG_cont (s₀, p₀) ⟨hs₀, hp₀⟩ (c / 2) (by linarith)
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨s, p⟩ ⟨hdist, ⟨hs, hp⟩⟩ => ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq] at hdist
    have hdp1 : dist p p₀ < δ₁ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_left _ _)
    have hdp2 : dist p p₀ < δ₂ := (lt_of_le_of_lt (le_max_right _ _) hdist).trans_le (min_le_right _ _)
    have hds2 : |s - s₀| < δ₂ := by
      have h1 := (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_right _ _)
      rwa [Real.dist_eq] at h1
    have htime_err : |f s p - f s₀ p - (s - s₀) * G s₀ p₀| ≤ (c / 2) * |s - s₀| := by
      rw [hmild s₀ hs₀ s hs p hp.2]
      have hconst : (s - s₀) * G s₀ p₀ = ∫ _σ in s₀..s, G s₀ p₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      have hGp_cont : ContinuousOn (fun σ => G σ p) I :=
        hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ => ⟨hσ, hp⟩
      have hInt1 : IntervalIntegrable (fun σ => G σ p) volume s₀ s :=
        (hGp_cont.mono (uIcc_subset_Icc hs₀ hs)).intervalIntegrable
      rw [← intervalIntegral.integral_sub hInt1 intervalIntegrable_const]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2) (fun σ hσ => by
        have hσ_mem : σ ∈ uIcc s₀ s := Ioc_subset_Icc_self hσ
        have hσ_I : σ ∈ I := uIcc_subset_Icc hs₀ hs hσ_mem
        have hσ_d : dist σ s₀ < δ₂ := by
          rw [Real.dist_eq]
          have h1 : |σ - s₀| ≤ |s - s₀| := by
            rcases le_total s₀ s with hle | hle
            · rw [uIcc_of_le hle] at hσ_mem
              rw [abs_of_nonneg (by linarith [hσ_mem.1]), abs_of_nonneg (by linarith)]
              linarith [hσ_mem.2]
            · rw [uIcc_of_ge hle] at hσ_mem
              rw [abs_of_nonpos (by linarith [hσ_mem.2]), abs_of_nonpos (by linarith)]
              linarith [hσ_mem.1]
          exact h1.trans_lt hds2
        have hσp_dist : dist (σ, p) (s₀, p₀) < δ₂ := by
          rw [Prod.dist_eq]; exact max_lt hσ_d hdp2
        have hcl := (hG_close (σ, p) ⟨hσ_I, hp⟩ hσp_dist).le
        rwa [Real.dist_eq, ← Real.norm_eq_abs] at hcl)
      rwa [Real.norm_eq_abs] at hbd
    have hsp_err : |f s₀ p - f s₀ p₀ - (fderivWithin ℝ (f s₀) D p₀) (p - p₀)| ≤ (c / 2) * ‖p - p₀‖ := by
      have h1 := hsp_bd ⟨hdp1, hp⟩
      rwa [Real.norm_eq_abs] at h1
    have hL_eval : L (s₀, p₀) ((s, p) - (s₀, p₀)) =
        (s - s₀) * G s₀ p₀ + (fderivWithin ℝ (f s₀) D p₀) (p - p₀) := by
      dsimp only [L]
      simp [mul_comm]
    rw [Real.norm_eq_abs, hL_eval]
    have hsplit : f s p - f s₀ p₀ - ((s - s₀) * G s₀ p₀ + (fderivWithin ℝ (f s₀) D p₀) (p - p₀)) =
        (f s p - f s₀ p - (s - s₀) * G s₀ p₀) +
        (f s₀ p - f s₀ p₀ - (fderivWithin ℝ (f s₀) D p₀) (p - p₀)) := by ring
    rw [hsplit]
    have hns : |s - s₀| ≤ ‖(s, p) - (s₀, p₀)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le ((s, p) - (s₀, p₀))
    have hnp : ‖p - p₀‖ ≤ ‖(s, p) - (s₀, p₀)‖ := norm_snd_le ((s, p) - (s₀, p₀))
    calc |(f s p - f s₀ p - (s - s₀) * G s₀ p₀) +
            (f s₀ p - f s₀ p₀ - (fderivWithin ℝ (f s₀) D p₀) (p - p₀))|
        ≤ |f s p - f s₀ p - (s - s₀) * G s₀ p₀| +
            |f s₀ p - f s₀ p₀ - (fderivWithin ℝ (f s₀) D p₀) (p - p₀)| := abs_add_le _ _
      _ ≤ (c / 2) * |s - s₀| + (c / 2) * ‖p - p₀‖ := add_le_add htime_err hsp_err
      _ ≤ (c / 2) * ‖(s, p) - (s₀, p₀)‖ + (c / 2) * ‖(s, p) - (s₀, p₀)‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hns (by linarith))
              (mul_le_mul_of_nonneg_left hnp (by linarith))
      _ = c * ‖(s, p) - (s₀, p₀)‖ := by ring
  refine ⟨hderiv_s, ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hU_ID]
  refine ⟨fun x hx => (hfd_joint x hx).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hL_cont.congr fun x hx => (hfd_joint x hx).fderivWithin (hU_ID x hx)

end SQG.NonlinClose
