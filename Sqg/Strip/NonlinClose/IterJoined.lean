/-
`sqg.tex`, Sections 11.2–11.3 (lines 2143–2191): the joined nonlinear iteration on `𝓘 ∪ 𝒥`
with oddness preservation and sequential continuous dependence (`SQG.iteration_joined`),
parameterized by `EarlyAllFamilyType` (matching `JoinFamily.lean`).

Exports:
- `SQG.NonlinClose.refRes`: `rfl`-equal to `SQG.RefData.res` (`Sqg/Strip/Nonlinear.lean:142`).
- `SQG.NonlinClose.EarlyRef'`, `RefData'`, `RefData'.res`, `RefData'.Tendsto`, `RefData'.OK`:
  exact upstream mirrors of `SQG.EarlyRef` / `SQG.RefData`.
- `SQG.NonlinClose.iteration_joined_core`: polymorphic over `{ι : Type*}` (`cfOf`, `ΦOf`, `ZOf`)
  with `@coordinator`-approved (#311) nonnegativity hypothesis `0 ≤ d₀ →`, so `SQG.iteration_joined`
  wires directly at `ι := SQG.RefData` in ~8 lines with zero boilerplate.
- `SQG.NonlinClose.iteration_joined_of_earlyall`: specialized to `RefData'`.

All proofs stay strictly upstream of `Sqg/Strip/Nonlinear.lean` with ZERO local `sorry`s.
-/
import Sqg.Strip.NonlinClose.IterHelpers
import Sqg.Strip.NonlinClose.QuadLargeLam
import Sqg.Strip.NonlinClose.LinFEarly
import Sqg.Strip.Nonlinear.Iteration
import Sqg.Strip.Nonlinear.PureAndFirst

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.Nonlinear

/-! ### Section 1: `P.E` Masking, `congr_E` Identities, and `HmGraph` Upgrade via `sobolevRep` -/

/-- Restrict a scalar function on `ℝ × ℝ` to `univ ×ˢ P.E`, setting it to `0` outside `P.E`. -/
def maskE (P : Profile) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ P.E then f p else 0

lemma maskE_eq_of_mem {P : Profile} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    maskE P f p = f p := by
  simp only [maskE, hp, ↓reduceIte]

lemma maskE_eq_zero_of_not_mem {P : Profile} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 ∉ P.E) :
    maskE P f p = 0 := by
  simp only [maskE, hp, ↓reduceIte]

lemma mem_E_neg_iff {P : Profile} {y : ℝ} : -y ∈ P.E ↔ y ∈ P.E := by
  simp only [Profile.E, mem_ofPred_eq, abs_neg]

lemma maskE_perX {N : ℝ} {P : Profile} {f : ℝ × ℝ → ℝ} (hf : PerX N f) :
    PerX N (maskE P f) := fun q => by
  dsimp only [maskE]
  split_ifs with h
  · exact hf q
  · rfl

lemma maskE_cmLe {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : CmLe P m f C) : CmLe P m (maskE P f) C :=
  cmLe_congr hP (fun _ hp => (maskE_eq_of_mem hp.2).symm) hf

lemma maskE_oddGraph {P : Profile} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, p.2 ∈ P.E → f (-p) = -f p) : OddGraph (maskE P f) := fun p => by
  dsimp only [maskE]
  have hmem : (-p).2 ∈ P.E ↔ p.2 ∈ P.E := by
    change -p.2 ∈ P.E ↔ p.2 ∈ P.E
    exact mem_E_neg_iff
  by_cases hp : p.2 ∈ P.E
  · simp only [hmem.2 hp, hp, ↓reduceIte]; exact hf p hp
  · simp only [mt hmem.1 hp, hp, ↓reduceIte, neg_zero]

lemma maskE_hmLe {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : HmLe N P m f A) : HmLe N P m (maskE P f) A :=
  HmLe_congr_E (fun _ hp => (maskE_eq_of_mem hp).symm) hf

lemma maskE_aestronglyMeasurable {P : Profile} {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => f s p) (volume.restrict I))
    (p : ℝ × ℝ) :
    AEStronglyMeasurable (fun s => maskE P (f s) p) (volume.restrict I) := by
  by_cases hp : p.2 ∈ P.E
  · exact (hf p hp).congr (Eventually.of_forall fun s => (maskE_eq_of_mem hp).symm)
  · exact aestronglyMeasurable_const.congr (Eventually.of_forall fun s => (maskE_eq_zero_of_not_mem hp).symm)

/-- Any `PerX N`, `ContinuousOn (univ ×ˢ P.E)` function with `HmLe N P m f A` (`4 ≤ m`, `0 ≤ A`)
has `maskE P f` automatically in `HmGraph N P m` (in fact `ContDiffOn ℝ 1` on `univ ×ˢ P.E`),
via `sobolevRep_eq_of_continuousOn` + `sobolevRep_cmLe`! -/
lemma maskE_hmGraph_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 4 ≤ m) {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerX (N : ℝ) f) (hcont : ContinuousOn f (univ ×ˢ P.E)) (hf : HmLe (N : ℝ) P m f A) :
    HmGraph N P m (maskE P f) A := by
  have hf2 : HmLe (N : ℝ) P 2 f A := HmLe_mono_m (by omega : 2 ≤ m) hf
  have hrep_eq : EqOn (sobolevRep N P f) (maskE P f) (univ ×ˢ P.E) := fun q hq => by
    rw [maskE_eq_of_mem hq.2]
    exact sobolevRep_eq_of_continuousOn hN hP hA hper hcont hf2 hq
  obtain ⟨C₁, _, hSob1⟩ := sobolevRep_cmLe hP 1
  have hcm1 := hSob1 N f A hN hA (HmLe_mono_m (by omega : 3 ≤ m) hf)
  have hc1 : ContDiffOn ℝ 1 (maskE P f) (univ ×ˢ P.E) :=
    hcm1.1.congr fun q hq => (hrep_eq hq).symm
  exact ⟨maskE_perX hper, hc1, maskE_hmLe hf⟩

lemma graphScalar_congr_E (P : Profile) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q) (q : ℝ × ℝ) :
    graphScalar P Z₁ q = graphScalar P Z₂ q := by
  unfold graphScalar
  have hset : {y | y ∈ P.E ∧ y + Z₁ (q.1, y) ≤ q.2} = {y | y ∈ P.E ∧ y + Z₂ (q.1, y) ≤ q.2} := by
    ext y; exact and_congr_right fun hy => by rw [hZ (q.1, y) hy]
  have hex : (∃ y ∈ P.E, y + Z₁ (q.1, y) ≤ q.2) ↔ (∃ y ∈ P.E, y + Z₂ (q.1, y) ≤ q.2) :=
    exists_congr fun y => and_congr_right fun hy => by rw [hZ (q.1, y) hy]
  by_cases h : ∃ y ∈ P.E, y + Z₁ (q.1, y) ≤ q.2
  · simp only [h, hex.1 h, ↓reduceIte, hset]
  · simp only [h, mt hex.2 h, ↓reduceIte]

lemma physScalar_congr_E (P : Profile) (lam : ℝ) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q) :
    physScalar P lam Z₁ = physScalar P lam Z₂ :=
  funext fun z => graphScalar_congr_E P hZ (lam * z.1, z.2)

lemma graphVel_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam : ℝ)
    {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphVel ϱ k P lam Z₁ q = graphVel ϱ k P lam Z₂ q := by
  unfold graphVel
  rw [physScalar_congr_E P lam hZ, hZ q hq]

lemma graphAZ_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphAZ ϱ k P lam Bhat Φ Z₁ q = graphAZ ϱ k P lam Bhat Φ Z₂ q := by
  unfold graphAZ graphA
  rw [physScalar_congr_E P lam hZ, hZ q hq]

lemma graphF_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    graphF ϱ k P lam Bhat Φ Z₁ q = graphF ϱ k P lam Bhat Φ Z₂ q := by
  unfold graphF graphRHS graphC graphA
  have hfun : (fun x => Z₁ (x, q.2)) = (fun x => Z₂ (x, q.2)) := funext fun x => hZ (x, q.2) hq
  rw [physScalar_congr_E P lam hZ, hZ q hq, hfun]

lemma Tcut_congr_E (ϱ : GevreyBump) (d lam : ℝ) (P : Profile)
    {Z₁ Z₂ g₁ g₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    (hg : ∀ q : ℝ × ℝ, q.2 ∈ P.E → g₁ q = g₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    Tcut ϱ d lam P Z₁ g₁ q = Tcut ϱ d lam P Z₂ g₂ q := by
  unfold Tcut
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  refine setIntegral_congr_fun (measurableSet_E P) fun y' hy' => ?_
  rw [hZ q hq, hZ (x', y') hy', hg (x', y') hy']

lemma dxT_congr_E_pt (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile)
    {Z₁ Z₂ g₁ g₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    (hg : ∀ q : ℝ × ℝ, q.2 ∈ P.E → g₁ q = g₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    dxT ϱ k lam P Z₁ g₁ q = dxT ϱ k lam P Z₂ g₂ q := by
  cases k with
  | some d =>
    dsimp only [dxT]
    have hfun : (fun x => Tcut ϱ d lam P Z₁ g₁ (x, q.2)) = fun x => Tcut ϱ d lam P Z₂ g₂ (x, q.2) :=
      funext fun x => Tcut_congr_E ϱ d lam P hZ hg hq
    rw [hfun]
  | none =>
    dsimp only [dxT]
    have hfun : (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z₁ g₁ (x, q.2)) q.1) =
        fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z₂ g₂ (x, q.2)) q.1 := by
      ext d
      have hx : (fun x => Tcut ϱ d lam P Z₁ g₁ (x, q.2)) = fun x => Tcut ϱ d lam P Z₂ g₂ (x, q.2) :=
        funext fun x => Tcut_congr_E ϱ d lam P hZ hg hq
      rw [hx]
    rw [hfun]

lemma linF_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z₁ Z₂ f₁ f₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    (hf : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f₁ q = f₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    linF ϱ k P lam Bhat Φ Z₁ f₁ q = linF ϱ k P lam Bhat Φ Z₂ f₂ q := by
  unfold linF
  have h1 : (fun x => graphAZ ϱ k P lam Bhat Φ Z₁ (x, q.2) * f₁ (x, q.2)) =
      fun x => graphAZ ϱ k P lam Bhat Φ Z₂ (x, q.2) * f₂ (x, q.2) :=
    funext fun x => by
      have ha : graphAZ ϱ k P lam Bhat Φ Z₁ (x, q.2) = graphAZ ϱ k P lam Bhat Φ Z₂ (x, q.2) :=
        graphAZ_congr_E ϱ k P lam Bhat Φ hZ (q := (x, q.2)) hq
      rw [ha, hf (x, q.2) hq]
  have h2 := dxT_congr_E_pt ϱ k lam P hZ (g₁ := fun r => P.p r.2 * f₁ r) (g₂ := fun r => P.p r.2 * f₂ r)
    (fun r hr => by rw [hf r hr]) hq
  rw [h1, h2, hZ q hq, hf q hq]

lemma transportCoeff_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z₁ Z₂ u₁ u₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    (hu : ∀ q : ℝ × ℝ, q.2 ∈ P.E → u₁ q = u₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    transportCoeff ϱ k P lam Bhat Φ Z₁ u₁ q = transportCoeff ϱ k P lam Bhat Φ Z₂ u₂ q := by
  unfold transportCoeff
  rw [graphAZ_congr_E ϱ k P lam Bhat Φ (fun r hr => by rw [hZ r hr, hu r hr]) hq,
    graphAZ_congr_E ϱ k P lam Bhat Φ hZ hq]

lemma quadQ_congr_E (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) {Z₁ Z₂ u₁ u₂ : ℝ × ℝ → ℝ}
    (hZ : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z₁ q = Z₂ q)
    (hu : ∀ q : ℝ × ℝ, q.2 ∈ P.E → u₁ q = u₂ q)
    {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    quadQ ϱ k P lam Bhat Φ Z₁ u₁ q = quadQ ϱ k P lam Bhat Φ Z₂ u₂ q := by
  unfold quadQ
  have hdx : deriv (fun x => u₁ (x, q.2)) q.1 = deriv (fun x => u₂ (x, q.2)) q.1 := by
    have hfun : (fun x => u₁ (x, q.2)) = fun x => u₂ (x, q.2) := funext fun x => hu (x, q.2) hq
    rw [hfun]
  rw [graphF_congr_E ϱ k P lam Bhat Φ (fun r hr => by rw [hZ r hr, hu r hr]) hq,
    graphF_congr_E ϱ k P lam Bhat Φ hZ hq,
    linF_congr_E ϱ k P lam Bhat Φ hZ hu hq,
    transportCoeff_congr_E ϱ k P lam Bhat Φ hZ hu hq, hdx]

lemma projEq_congr_E {S : Shear} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ}
    {f g : ℝ × ℝ → ℝ} {α β : ℕ → ℝ}
    (hfg : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → f q = g q)
    (h : ProjEq S lamf N Ap f α β) : ProjEq S lamf N Ap g α β := by
  intro n hn
  have hcos : ∀ y ∈ S.P.E, fcos N n f y = fcos N n g y := fun y hy => by
    unfold fcos; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [hfg (x, y) hy]
  have hsin : ∀ y ∈ S.P.E, fsin N n f y = fsin N n g y := fun y hy => by
    unfold fsin; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [hfg (x, y) hy]
  have hpairP : ∀ w₁ w₂ : ℝ → ℝ, (∀ y ∈ S.P.E, w₁ y = w₂ y) →
      ∀ Pv, S.pairP Pv w₁ = S.pairP Pv w₂ := fun w₁ w₂ hw Pv => by
    unfold Shear.pairP
    exact setIntegral_congr_fun (measurableSet_E S.P) fun y hy => by rw [hw y hy]
  have hpairQ : ∀ w₁ w₂ : ℝ → ℝ, (∀ y ∈ S.P.E, w₁ y = w₂ y) →
      ∀ qv, S.pairQ qv w₁ = S.pairQ qv w₂ := fun w₁ w₂ hw qv => by
    unfold Shear.pairQ
    exact setIntegral_congr_fun (measurableSet_E S.P) fun y hy => by rw [hw y hy]
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨?_, ?_⟩
  · unfold Shear.growRe at h1 ⊢
    rw [← hpairP _ _ hcos, ← hpairQ _ _ hsin]; exact h1
  · unfold Shear.growIm at h2 ⊢
    rw [← hpairP _ _ hsin, ← hpairQ _ _ hcos]; exact h2

lemma mildSol_congr_E {P : Profile} {a b : ℝ}
    {G₁ G₂ : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {f₁ f₂ : ℝ → ℝ × ℝ → ℝ}
    (hf : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → f₁ s p = f₂ s p)
    (hG : ∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E → G₁ s (f₁ s) p = G₂ s (f₂ s) p)
    (hmild : MildSol P (Icc a b) G₁ f₁) : MildSol P (Icc a b) G₂ f₂ := by
  intro s₁ hs₁ s₂ hs₂ p hp
  have hI_sub : uIcc s₁ s₂ ⊆ Icc a b := uIcc_subset_Icc hs₁ hs₂
  obtain ⟨hint, heq⟩ := hmild s₁ hs₁ s₂ hs₂ p hp
  have hcongr : EqOn (fun σ => G₁ σ (f₁ σ) p) (fun σ => G₂ σ (f₂ σ) p) (uIcc s₁ s₂) :=
    fun σ hσ => hG σ (hI_sub hσ) p hp
  refine ⟨⟨hint.1.congr_fun (fun σ hσ => hcongr ⟨le_trans (min_le_left s₁ s₂) hσ.1.le, le_trans hσ.2 (le_max_right s₁ s₂)⟩) measurableSet_Ioc,
    hint.2.congr_fun (fun σ hσ => hcongr ⟨le_trans (min_le_right s₁ s₂) hσ.1.le, le_trans hσ.2 (le_max_left s₁ s₂)⟩) measurableSet_Ioc⟩, ?_⟩
  rw [← hf s₂ hs₂ p hp, ← hf s₁ hs₁ p hp, heq]
  exact intervalIntegral.integral_congr hcongr

lemma lateRef_OK_maskE {N : ℕ} {P : Profile} {m : ℕ} {J : Set ℝ} {lv : Level} {lamf C₀ ε : ℝ}
    {k : Option ℝ} {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z cr : ℝ → ℝ × ℝ → ℝ}
    (hZ_ok : LateRef.OK ⟨k, lam, Bhat, Φ, Z, fun _ _ => 0⟩ N P m J lv lamf C₀ 0)
    (hcr_bd : ∀ s ∈ J, HmGraph N P m (cr s) ε)
    (hcr_meas : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => cr s p) (volume.restrict J)) :
    LateRef.OK ⟨k, lam, Bhat, Φ, fun s => maskE P (Z s), cr⟩ N P m J lv lamf C₀ ε where
  kind := hZ_ok.kind
  split := by
    obtain ⟨Z₁, Z₂, hsp⟩ := hZ_ok.split
    refine ⟨Z₁, Z₂, fun s hs => ?_⟩
    obtain ⟨heq, h1, h2, h3, h4⟩ := hsp s hs
    exact ⟨fun p hp => by dsimp only; rw [maskE_eq_of_mem hp]; exact heq p hp, h1, h2, h3, h4⟩
  coef := hZ_ok.coef
  cr_bd := hcr_bd
  meas := ⟨hZ_ok.meas.1, hZ_ok.meas.2.1, fun p =>
    ⟨maskE_aestronglyMeasurable (fun q _ => (hZ_ok.meas.2.2 q).1) p, hcr_meas p,
      (hZ_ok.meas.2.2 p).2.2⟩⟩

/-! ### Section 2: Spatial Regularity of `transportCoeff` / `quadQ` & `C¹` Time-Derivative Helper -/

lemma transportCoeff_perX_spatial (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {N lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ}
    (hΦ : PerX N Φ) (hZ : PerX N Z) (hu : PerX N u) :
    PerX N (transportCoeff ϱ k P lam Bhat Φ Z u) := fun q => by
  dsimp only [transportCoeff, graphAZ, graphA]
  have hZu : PerX N (fun a => Z a + u a) := fun a => by dsimp only; rw [hZ a, hu a]
  have hv1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZu q)
  have hv2 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZ q)
  dsimp only [graphVel] at hv1 hv2
  rw [hv1, hv2, hZ q, hu q, hΦ (q.1, q.2 + (Z q + u q)), hΦ (q.1, q.2 + Z q)]

lemma quadQ_perX_spatial (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {N lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ}
    (hΦ : PerX N Φ) (hZ : PerX N Z) (hu : PerX N u) :
    PerX N (quadQ ϱ k P lam Bhat Φ Z u) := fun q => by
  have hZu : PerX N (fun a => Z a + u a) := fun a => by dsimp only; rw [hZ a, hu a]
  have hdx_per : ∀ W : ℝ × ℝ → ℝ, PerX N W →
      deriv (fun x => W (x, q.2)) (q.1 + 2 * π * N) = deriv (fun x => W (x, q.2)) q.1 := fun W hW => by
    have hfn : (fun x => W (x, q.2)) = fun x => W (x + 2 * π * N, q.2) := funext fun x => (hW (x, q.2)).symm
    have hsh := deriv_comp_add_const (fun x => W (x, q.2)) (2 * π * N) q.1
    rw [← hfn] at hsh; exact hsh.symm
  have hgf_per : ∀ W : ℝ × ℝ → ℝ, PerX N W →
      graphF ϱ k P lam Bhat Φ W (q.1 + 2 * π * N, q.2) = graphF ϱ k P lam Bhat Φ W q := fun W hW => by
    dsimp only [graphF, graphRHS, graphC, graphA]
    have hv := graphVel_perX ϱ k P N (lam := lam) hW q
    dsimp only [graphVel] at hv
    rw [congrArg Prod.fst hv, congrArg Prod.snd hv, hW q, hΦ (q.1, q.2 + W q), hdx_per W hW]
  have hlin_per : linF ϱ k P lam Bhat Φ Z u (q.1 + 2 * π * N, q.2) = linF ϱ k P lam Bhat Φ Z u q := by
    unfold linF
    have hAZ_per : PerX N (graphAZ ϱ k P lam Bhat Φ Z) := fun r => by
      dsimp only [graphAZ, graphA]
      have hv := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZ r)
      dsimp only [graphVel] at hv
      rw [hv, hZ r, hΦ (r.1, r.2 + Z r)]
    have hprod_per : PerX N (fun r => graphAZ ϱ k P lam Bhat Φ Z r * u r) := fun r => by
      dsimp only; rw [hAZ_per r, hu r]
    have hdxT_per : dxT ϱ k lam P Z (fun r => P.p r.2 * u r) (q.1 + 2 * π * N, q.2) =
        dxT ϱ k lam P Z (fun r => P.p r.2 * u r) q := by
      have hTcut : ∀ d, PerX N (Tcut ϱ d lam P Z (fun r => P.p r.2 * u r)) := fun d r => by
        unfold Tcut
        have hch := integral_add_right_eq_self (μ := volume)
          (fun x' => ∫ y' in P.E, Gcut ϱ d ((r.1 + 2 * π * N - x') / lam,
            r.2 - y' + Z (r.1 + 2 * π * N, r.2) - Z (x', y')) * (P.p y' * u (x', y')) / lam) (2 * π * N)
        rw [← hch]
        refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
        refine setIntegral_congr_fun (measurableSet_E P) fun y' _ => ?_
        rw [hZ r, hZ (x', y'), hu (x', y')]; ring_nf
      cases k with
      | some d => exact hdx_per _ (hTcut d)
      | none =>
        dsimp only [dxT]
        have hfn : (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * u r) (x, q.2)) (q.1 + 2 * π * N)) =
            fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun r => P.p r.2 * u r) (x, q.2)) q.1 :=
          funext fun d => hdx_per _ (hTcut d)
        rw [hfn]
    have hdiv_per : divΦ lam Φ (q.1 + 2 * π * N, q.2 + Z (q.1 + 2 * π * N, q.2)) =
        divΦ lam Φ (q.1, q.2 + Z q) := by
      unfold divΦ
      have hfn : Φ = fun z => Φ (z + (2 * π * N, (0 : ℝ))) := funext fun z => by
        have hz : z + (2 * π * N, (0 : ℝ)) = (z.1 + 2 * π * N, z.2) := by ext <;> simp
        rw [hz]; exact (hΦ z).symm
      rw [hZ q]
      have hfd := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (a := (2 * π * N, (0 : ℝ))) (x := (q.1, q.2 + Z q))
      rw [← hfn] at hfd
      have hfd' : fderiv ℝ Φ (q.1 + 2 * π * N, q.2 + Z q) = fderiv ℝ Φ (q.1, q.2 + Z q) := by
        simpa only [Prod.mk_add_mk, add_zero] using hfd.symm
      rw [hfd']
    rw [hdx_per _ hprod_per, hdxT_per, hdiv_per, hu q]
  unfold quadQ
  rw [hgf_per _ hZu, hgf_per _ hZ, hlin_per,
    transportCoeff_perX_spatial ϱ k P hΦ hZ hu q, hdx_per u hu]

/-- Spatial continuity on `univ ×ˢ P.E` of `transportCoeff` and `quadQ` at a single time slice,
given `C¹` regularity of `graphAZ(Z)` on `univ ×ˢ P.E` and `CmLe P 2` smallness of `Z` / `u`. -/
lemma transportCoeff_and_quadQ_continuousOn_spatial (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {lam lam_hi Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d₀ k → 0 < lam → 1 ≤ lam_hi → lam ≤ lam_hi →
        ContDiff ℝ 2 Φ → PerX (N : ℝ) Z → PerX (N : ℝ) u →
        CmLe P 3 Z (ε₀ / (2 * lam_hi ^ 3)) →
        ContDiffOn ℝ 1 u (univ ×ˢ P.E) → CmLe P 3 u (ε₀ / (2 * lam_hi ^ 3)) →
        ContDiffOn ℝ 1 (graphAZ ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E) →
        ContinuousOn (transportCoeff ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) ∧
        ContinuousOn (quadQ ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) := by
  obtain ⟨ε_f, d_f, hεf_pos, hdf_hi, hGF⟩ := graphF_joint_continuousOn ϱ hP
  obtain ⟨ε_v, d_v, hεv_pos, hdv_hi, hGV⟩ := graphVel_joint_continuousOn ϱ hP
  let ε₀ : ℝ := min (min ε_f ε_v) (stripExtSmallEps hP)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hεf_pos hεv_pos) (stripExtSmallEps_pos hP)
  refine ⟨ε₀, max d_f d_v, hε₀_pos, hdf_hi.trans (le_max_left _ _), ?_⟩
  intro N k lam lam_hi Bhat Φ Z u hN hk hlam_pos hlamhi_ge1 hlam_le hΦ_c2 hZ_per hu_per
    hZ_cm hu_c1 hu_cm hAZ_c1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlamhi_pos : 0 < lam_hi := by linarith
  have hk_f : KindOK d_f k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans hk
  have hk_v : KindOK d_v k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans hk
  have hk_4 : KindOK (4 * (P.hi + 1)) k := by
    cases k with
    | none => trivial
    | some d => exact (hdf_hi.trans (le_max_left _ _)).trans hk
  have hδ_nn : 0 ≤ ε₀ / lam_hi ^ 3 := by positivity
  have hδ_le_f : lam_hi ^ 3 * (ε₀ / lam_hi ^ 3) ≤ ε_f := by
    rw [mul_div_cancel₀ _ (pow_pos hlamhi_pos 3).ne']
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_v : lam_hi ^ 3 * (ε₀ / lam_hi ^ 3) ≤ ε_v := by
    rw [mul_div_cancel₀ _ (pow_pos hlamhi_pos 3).ne']
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hZ_c1 : ContDiffOn ℝ 1 Z (univ ×ˢ P.E) := hZ_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ 3))
  have hZu_c1 : ContDiffOn ℝ 1 (fun q => Z q + u q) (univ ×ˢ P.E) := hZ_c1.add hu_c1
  have hdx_cont : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 g (univ ×ˢ P.E) → ContinuousOn (dx g) (univ ×ˢ P.E) := by
    intro g hg
    have hU := uniqueDiffOn_univ_prod_E hP
    have hDf := hg.continuousOn_fderivWithin hU le_rfl
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hDf).congr fun q hq => ?_
    have hfd := (hg.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt q.1 hline fun x _ => show (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.2⟩
    rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.deriv
  have hZu_cm : CmLe P 3 (fun q => Z q + u q) (ε₀ / lam_hi ^ 3) :=
    cmLe_mono_C (by
      have heq : ε₀ / (2 * lam_hi ^ 3) + ε₀ / (2 * lam_hi ^ 3) = ε₀ / lam_hi ^ 3 := by
        field_simp [(pow_pos hlamhi_pos 3).ne']; ring
      exact heq.le) (cmLe_add hP hZ_cm hu_cm)
  have hZ_cm' : CmLe P 3 Z (ε₀ / lam_hi ^ 3) :=
    cmLe_mono_C (by
      have heq : ε₀ / (2 * lam_hi ^ 3) = (ε₀ / lam_hi ^ 3) / 2 := by field_simp [(pow_pos hlamhi_pos 3).ne']
      linarith [hδ_nn]) hZ_cm
  -- Lift constant-time slices to `Icc 0 0 ×ˢ (univ ×ˢ P.E)` to invoke `graphF_joint_continuousOn` & `graphVel_joint_continuousOn`:
  have hslice : ContinuousOn (fun q : ℝ × ℝ => ((0 : ℝ), q)) (univ ×ˢ P.E) :=
    continuousOn_const.prodMk continuousOn_id
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((0 : ℝ), q)) (univ ×ˢ P.E) (Icc (0 : ℝ) 0 ×ˢ (univ ×ˢ P.E)) :=
    fun q hq => ⟨⟨le_rfl, le_rfl⟩, hq⟩
  have hGF_Zu : ContinuousOn (graphF ϱ k P lam Bhat Φ (fun q => Z q + u q)) (univ ×ˢ P.E) := by
    have h := hGF (I := Icc (0 : ℝ) 0) (k := k) (lam_lo := lam) (lam_hi := lam_hi) (δ := ε₀ / lam_hi ^ 3)
      (lam := fun _ => lam) (Bhat := fun _ => Bhat) (Φ := fun _ => Φ) (W := fun _ q => Z q + u q)
      hk_f hlam_pos hlamhi_ge1 hδ_nn hδ_le_f continuousOn_const continuousOn_const
      (fun _ _ => ⟨le_rfl, hlam_le⟩) (hΦ_c2.continuous.comp continuous_snd).continuousOn
      (hZu_c1.continuousOn.comp continuousOn_snd fun x hx => hx.2)
      ((hdx_cont hZu_c1).comp continuousOn_snd fun x hx => hx.2) (fun _ _ => hZu_cm)
    exact (h.comp hslice hmaps).congr fun q _ => rfl
  have hGF_Z : ContinuousOn (graphF ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E) := by
    have h := hGF (I := Icc (0 : ℝ) 0) (k := k) (lam_lo := lam) (lam_hi := lam_hi) (δ := ε₀ / lam_hi ^ 3)
      (lam := fun _ => lam) (Bhat := fun _ => Bhat) (Φ := fun _ => Φ) (W := fun _ => Z)
      hk_f hlam_pos hlamhi_ge1 hδ_nn hδ_le_f continuousOn_const continuousOn_const
      (fun _ _ => ⟨le_rfl, hlam_le⟩) (hΦ_c2.continuous.comp continuous_snd).continuousOn
      (hZ_c1.continuousOn.comp continuousOn_snd fun x hx => hx.2)
      ((hdx_cont hZ_c1).comp continuousOn_snd fun x hx => hx.2) (fun _ _ => hZ_cm')
    exact (h.comp hslice hmaps).congr fun q _ => rfl
  have hGV_Zu : ContinuousOn (graphVel ϱ k P lam (fun q => Z q + u q)) (univ ×ˢ P.E) := by
    have h := hGV (I := Icc (0 : ℝ) 0) (k := k) (lam_lo := lam) (lam_hi := lam_hi) (δ := ε₀ / lam_hi ^ 3)
      (lam := fun _ => lam) (W := fun _ q => Z q + u q)
      hk_v hlam_pos hlamhi_ge1 hδ_nn hδ_le_v continuousOn_const
      (fun _ _ => ⟨le_rfl, hlam_le⟩)
      (hZu_c1.continuousOn.comp continuousOn_snd fun x hx => hx.2) (fun _ _ => hZu_cm)
    exact (h.comp hslice hmaps).congr fun q _ => rfl
  have hgraphAZ_eq : ∀ W : ℝ × ℝ → ℝ, ∀ q : ℝ × ℝ,
      graphAZ ϱ k P lam Bhat Φ W q = (graphVel ϱ k P lam W q).1 + Bhat * (q.2 + W q) + (Φ (q.1, q.2 + W q)).1 := by
    intro W q; unfold graphAZ graphA graphVel; rfl
  have hAZ_Zu_cont : ContinuousOn (graphAZ ϱ k P lam Bhat Φ (fun q => Z q + u q)) (univ ×ˢ P.E) := by
    have hfun : graphAZ ϱ k P lam Bhat Φ (fun q => Z q + u q) =
        fun q => (graphVel ϱ k P lam (fun r => Z r + u r) q).1 + Bhat * (q.2 + (Z q + u q)) +
          (Φ (q.1, q.2 + (Z q + u q))).1 := funext (hgraphAZ_eq _)
    rw [hfun]
    have h1 : ContinuousOn (fun q => (graphVel ϱ k P lam (fun r => Z r + u r) q).1) (univ ×ˢ P.E) :=
      hGV_Zu.fst
    have h2 : ContinuousOn (fun q : ℝ × ℝ => Bhat * (q.2 + (Z q + u q))) (univ ×ˢ P.E) :=
      continuousOn_const.mul (continuousOn_snd.add hZu_c1.continuousOn)
    have h3 : ContinuousOn (fun q : ℝ × ℝ => (Φ (q.1, q.2 + (Z q + u q))).1) (univ ×ˢ P.E) :=
      (hΦ_c2.continuous.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.add hZu_c1.continuousOn))).fst
    exact (h1.add h2).add h3
  have htc_cont : ContinuousOn (transportCoeff ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) := by
    have hfun : transportCoeff ϱ k P lam Bhat Φ Z u =
        fun q => lam * (graphAZ ϱ k P lam Bhat Φ (fun r => Z r + u r) q - graphAZ ϱ k P lam Bhat Φ Z q) :=
      funext fun q => rfl
    rw [hfun]
    exact continuousOn_const.mul (hAZ_Zu_cont.sub hAZ_c1.continuousOn)
  refine ⟨htc_cont, ?_⟩
  -- Continuity of `linF`:
  have hlin_cont : ContinuousOn (linF ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) := by
    have hprod_c1 : ContDiffOn ℝ 1 (fun q => graphAZ ϱ k P lam Bhat Φ Z q * u q) (univ ×ˢ P.E) :=
      hAZ_c1.mul hu_c1
    have h1 : ContinuousOn (fun q => -(lam * dx (fun r => graphAZ ϱ k P lam Bhat Φ Z r * u r) q)) (univ ×ˢ P.E) :=
      (continuousOn_const.mul (hdx_cont hprod_c1)).neg
    have hZt2 : CmLe P 2 (fun q => Z (lam * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : 2 ≤ 3) hZ_cm)
      rw [abs_of_pos hlam_pos] at hsc
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 lam) ^ 2 ≤ lam_hi ^ 2 := pow_le_pow_left₀ (by positivity) (max_le hlamhi_ge1 hlam_le) 2
      have hle_eps : ε₀ ≤ stripExtSmallEps hP := min_le_right _ _
      have hlam_ge1 : 1 ≤ lam_hi ^ 2 := by nlinarith
      calc (max 1 lam) ^ 2 * (ε₀ / (2 * lam_hi ^ 3))
          ≤ lam_hi ^ 2 * (ε₀ / (2 * lam_hi ^ 3)) := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = ε₀ / (2 * lam_hi) := by field_simp [hlamhi_pos.ne']
        _ ≤ ε₀ := div_le_self hε₀_pos.le (by linarith)
        _ ≤ stripExtSmallEps hP := hle_eps
    have h2 : ContinuousOn (fun q => lam * dxT ϱ k lam P Z (fun r => P.p r.2 * u r) q) (univ ×ˢ P.E) :=
      continuousOn_const.mul (dxT_continuousOn_of_c1 ϱ hP hN_pos hlam_pos hZt2
        (fun r => by show P.p r.2 * u (r.1 + 2 * π * N, r.2) = P.p r.2 * u r; rw [hu_per r])
        ((((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hu_c1) hk_4)
    have hdiv_cont : ContinuousOn (fun q => divΦ lam Φ (q.1, q.2 + Z q)) (univ ×ˢ P.E) := by
      have hfderiv_c : Continuous (fderiv ℝ Φ) := hΦ_c2.continuous_fderiv (by norm_num)
      have hmap_c : ContinuousOn (fun q : ℝ × ℝ => (q.1, q.2 + Z q)) (univ ×ˢ P.E) :=
        continuousOn_fst.prodMk (continuousOn_snd.add hZ_c1.continuousOn)
      have h1_c : ContinuousOn (fun q => (fderiv ℝ Φ (q.1, q.2 + Z q) (1, 0)).1) (univ ×ˢ P.E) :=
        (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp hfderiv_c).comp_continuousOn hmap_c).fst
      have h2_c : ContinuousOn (fun q => (fderiv ℝ Φ (q.1, q.2 + Z q) (0, 1)).2) (univ ×ˢ P.E) :=
        (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp hfderiv_c).comp_continuousOn hmap_c).snd
      exact (continuousOn_const.mul h1_c).add h2_c
    have h3 : ContinuousOn (fun q => divΦ lam Φ (q.1, q.2 + Z q) * u q) (univ ×ˢ P.E) :=
      hdiv_cont.mul hu_c1.continuousOn
    exact (h1.add h2).add h3
  have hdxu_cont : ContinuousOn (dx u) (univ ×ˢ P.E) := hdx_cont hu_c1
  exact ((hGF_Zu.sub hGF_Z).sub hlin_cont).add (htc_cont.mul hdxu_cont)

/-- Time measurability (in fact continuity) of `s ↦ transportCoeff ... (Z s) (u s) p` on `Icc a b`
from `graphVel_joint_continuousOn`. -/
lemma aestronglyMeasurable_transportCoeff_Icc (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) :
    ∃ ε₀ d₀ : ℝ, 0 < ε₀ ∧ 4 * (P.hi + 1) ≤ d₀ ∧
      ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi M_u : ℝ}
        {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d₀ k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ M_u →
        ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) →
        (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
        ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
        (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε₀ / (2 * lam_hi ^ 3))) →
        (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε₀ / (2 * lam_hi ^ 3))) →
        HmContOn N P (m - 1) (Icc a b) u →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          AEStronglyMeasurable (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
            (volume.restrict (Icc a b)) := by
  obtain ⟨ε_v, d_v, hεv_pos, hdv_hi, hGV⟩ := graphVel_joint_continuousOn ϱ hP
  refine ⟨ε_v, d_v, hεv_pos, hdv_hi, ?_⟩
  intro N k a b lam_lo lam_hi M_u lam Bhat Φ Z u hN hk hlam_lo hlam_hi hMu hlam_c hBhat_c
    hlam_bd hΦ_c hZ_c hZ_cm hu_all hu_cont p hp
  have hlamhi_pos : 0 < lam_hi := by linarith
  have hδ_nn : 0 ≤ ε_v / lam_hi ^ 3 := by positivity
  have hδ_le : lam_hi ^ 3 * (ε_v / lam_hi ^ 3) ≤ ε_v := by
    rw [mul_div_cancel₀ _ (pow_pos hlamhi_pos 3).ne']
  have hu_jc := hmContOn_to_joint_cont_and_dx hN hP
    (fun s hs => (hu_all s hs).1.per) (fun s hs => (hu_all s hs).1.c1.continuousOn)
    (fun s hs => ⟨M_u, hMu, HmLe_mono_m (by omega : 3 ≤ m) (hu_all s hs).1.bound⟩)
    (HmContOn_mono_m (by omega : 3 ≤ m - 1) hu_cont)
  let W : ℝ → ℝ × ℝ → ℝ := fun s q => Z s q + u s q
  have hZu_cm : ∀ s ∈ Icc a b, CmLe P 3 (W s) (ε_v / lam_hi ^ 3) := fun s hs =>
    cmLe_mono_C (by
      have heq : ε_v / (2 * lam_hi ^ 3) + ε_v / (2 * lam_hi ^ 3) = ε_v / lam_hi ^ 3 := by
        field_simp [(pow_pos hlamhi_pos 3).ne']; ring
      exact heq.le) (cmLe_add hP (hZ_cm s hs) (hu_all s hs).2)
  have hZ_cm' : ∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε_v / lam_hi ^ 3) := fun s hs =>
    cmLe_mono_C (by
      have heq : ε_v / (2 * lam_hi ^ 3) = (ε_v / lam_hi ^ 3) / 2 := by field_simp [(pow_pos hlamhi_pos 3).ne']
      linarith [hδ_nn]) (hZ_cm s hs)
  have hGV_Zu := hGV (W := W) hk hlam_lo hlam_hi hδ_nn hδ_le hlam_c hlam_bd (hZ_c.add hu_jc.1) hZu_cm
  have hGV_Z := hGV (W := Z) hk hlam_lo hlam_hi hδ_nn hδ_le hlam_c hlam_bd hZ_c hZ_cm'
  have hslice : ContinuousOn (fun s : ℝ => (s, p)) (Icc a b) := continuousOn_id.prodMk continuousOn_const
  have hmaps : MapsTo (fun s : ℝ => (s, p)) (Icc a b) (Icc a b ×ˢ (univ ×ˢ P.E)) := fun s hs => ⟨hs, trivial, hp⟩
  have hv1 : ContinuousOn (fun s => (graphVel ϱ k P (lam s) (W s) p).1) (Icc a b) := (hGV_Zu.comp hslice hmaps).fst
  have hv2 : ContinuousOn (fun s => (graphVel ϱ k P (lam s) (Z s) p).1) (Icc a b) := (hGV_Z.comp hslice hmaps).fst
  have hWp_c : ContinuousOn (fun s => W s p) (Icc a b) := (hZ_c.add hu_jc.1).comp hslice hmaps
  have hZp_c : ContinuousOn (fun s => Z s p) (Icc a b) := hZ_c.comp hslice hmaps
  have hΦ1 : ContinuousOn (fun s => (Φ s (p.1, p.2 + W s p)).1) (Icc a b) :=
    (hΦ_c.comp (continuousOn_id.prodMk ((continuousOn_const (c := p.1)).prodMk
      ((continuousOn_const (c := p.2)).add hWp_c))) fun s hs => ⟨hs, trivial⟩).fst
  have hΦ2 : ContinuousOn (fun s => (Φ s (p.1, p.2 + Z s p)).1) (Icc a b) :=
    (hΦ_c.comp (continuousOn_id.prodMk ((continuousOn_const (c := p.1)).prodMk
      ((continuousOn_const (c := p.2)).add hZp_c))) fun s hs => ⟨hs, trivial⟩).fst
  have hgraphAZ_eq : ∀ (s : ℝ) (Y : ℝ × ℝ → ℝ),
      graphAZ ϱ k P (lam s) (Bhat s) (Φ s) Y p =
        (graphVel ϱ k P (lam s) Y p).1 + Bhat s * (p.2 + Y p) + (Φ s (p.1, p.2 + Y p)).1 := by
    intro s Y; unfold graphAZ graphA graphVel; rfl
  have hc1 : ContinuousOn (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (W s) p) (Icc a b) := by
    simp_rw [hgraphAZ_eq]; exact (hv1.add (hBhat_c.mul ((continuousOn_const (c := p.2)).add hWp_c))).add hΦ1
  have hc2 : ContinuousOn (fun s => graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p) (Icc a b) := by
    simp_rw [hgraphAZ_eq]; exact (hv2.add (hBhat_c.mul ((continuousOn_const (c := p.2)).add hZp_c))).add hΦ2
  have htc : ContinuousOn (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (Icc a b) := by
    simp_rw [transportCoeff]; exact hlam_c.mul (hc1.sub hc2)
  exact htc.aestronglyMeasurable measurableSet_Icc

/-- From `ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc a b ×ˢ (univ ×ˢ P.E))` with `a < b`:
joint continuity of `Z`, `dx Z`, and `∂_s Z`, plus `HasDerivWithinAt` in time and oddness of `∂_s Z`. -/
lemma c1_time_space_props {P : Profile} (hP : P.IsStrip) {a b : ℝ} (hab : a < b)
    {Z : ℝ → ℝ × ℝ → ℝ}
    (hZ : ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E))) :
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) ∧
    ContinuousOn (fun x : ℝ × (ℝ × ℝ) => derivWithin (fun σ => Z σ x.2) (Icc a b) x.1)
      (Icc a b ×ˢ (univ ×ˢ P.E)) ∧
    (∀ s ∈ Icc a b, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      HasDerivWithinAt (fun σ => Z σ p) (derivWithin (fun σ => Z σ p) (Icc a b) s) (Icc a b) s) := by
  have hU := uniqueDiffOn_time_strip hP hab
  have hDf := hZ.continuousOn_fderivWithin hU le_rfl
  refine ⟨hZ.continuousOn, ?_, ?_, ?_⟩
  · refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hDf).congr
      fun x hx => ?_
    have hfd := (hZ.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ => (x.1, (t, x.2.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) univ x.2.1 :=
      ((hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))).hasDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt x.2.1 hline
      (fun t _ => show (x.1, (t, x.2.2)) ∈ Icc a b ×ˢ (univ ×ˢ P.E) from ⟨hx.1, trivial, hx.2.2⟩)
    rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.deriv
  · refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ)))).continuous.comp_continuousOn hDf).congr
      fun x hx => ?_
    have hfd := (hZ.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun σ : ℝ => (σ, x.2)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) (Icc a b) x.1 :=
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)).hasDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt x.1 hline
      (fun σ hσ => show (σ, x.2) ∈ Icc a b ×ˢ (univ ×ˢ P.E) from ⟨hσ, hx.2⟩)
    exact hcomp.derivWithin (uniqueDiffOn_Icc hab x.1 hx.1)
  · intro s hs p hp
    have hfd := (hZ.differentiableOn one_ne_zero (s, p) ⟨hs, trivial, hp⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun σ : ℝ => (σ, p)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) (Icc a b) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s p)).hasDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt s hline
      (fun σ hσ => show (σ, p) ∈ Icc a b ×ˢ (univ ×ˢ P.E) from ⟨hσ, trivial, hp⟩)
    have hdeq := hcomp.derivWithin (uniqueDiffOn_Icc hab s hs)
    exact hdeq.symm ▸ hcomp

/-! ### Section 3: `W_*`-Scaled Banach Space `X`, Decoding, Closed Ball `B`, Odd Subspace `S_odd` -/

/-- Clamp a real number into `Icc (0 : ℝ) 1`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Decode a `W_*`-scaled pair `w : C(Icc 0 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k)`
into a function `ℝ → ℝ × ℝ → ℝ` on `Icc s0 0`. -/
def decodeWstar {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k))
    (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  if hs : s ≤ lv.se lamf then
    lv.Wstar lamf α₀ s * cylHmRep (w.1 ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩) p
  else if hs0 : s ≤ 0 then
    lv.Wstar lamf α₀ s * cylHmRep (w.2 ⟨s, (lt_of_not_ge hs).le, hs0⟩) p
  else 0

lemma decodeWstar_timeI {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (hs0 : s0 < lv.se lamf)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k))
    (τ : Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    decodeWstar lv lamf α₀ s0 w (timeI s0 (lv.se lamf) τ.1) p =
      lv.Wstar lamf α₀ (timeI s0 (lv.se lamf) τ.1) * cylHmRep (w.1 τ) p := by
  have hle : timeI s0 (lv.se lamf) τ.1 ≤ lv.se lamf := by
    unfold timeI; nlinarith [τ.2.2]
  have hdiv : (timeI s0 (lv.se lamf) τ.1 - s0) / (lv.se lamf - s0) = τ.1 := by
    unfold timeI
    have hne : lv.se lamf - s0 ≠ 0 := by linarith
    field_simp [hne]; ring
  dsimp only [decodeWstar]
  simp only [hle, ↓reduceDIte]
  have hsub : (⟨clamp01 ((timeI s0 (lv.se lamf) τ.1 - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ : Icc (0 : ℝ) 1) = τ :=
    Subtype.ext (by simp only [hdiv, clamp01_eq_self τ.2])
  rw [hsub]

lemma decodeWstar_Icc_I {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k))
    {s : ℝ} (hs : s ∈ Icc s0 (lv.se lamf)) (p : ℝ × ℝ) :
    decodeWstar lv lamf α₀ s0 w s p =
      lv.Wstar lamf α₀ s * cylHmRep (w.1 ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩) p := by
  dsimp only [decodeWstar]; simp only [hs.2, ↓reduceDIte]

lemma decodeWstar_Icc_J {N : ℕ} {P : Profile} {k : ℕ} (lv : Level) (lamf α₀ s0 : ℝ)
    (hs0 : s0 < lv.se lamf) (hse : lv.se lamf ≤ 0)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k))
    (hseam : w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse⟩)
    (s : Icc (lv.se lamf) 0) (p : ℝ × ℝ) :
    decodeWstar lv lamf α₀ s0 w s.1 p =
      lv.Wstar lamf α₀ s.1 * cylHmRep (w.2 s) p := by
  dsimp only [decodeWstar]
  by_cases hle : s.1 ≤ lv.se lamf
  · simp only [hle, ↓reduceDIte]
    have hseq : s.1 = lv.se lamf := le_antisymm hle s.2.1
    have hdiv : (s.1 - s0) / (lv.se lamf - s0) = 1 := by
      rw [hseq, div_self (by linarith)]
    have h1 : (⟨clamp01 ((s.1 - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ : Icc (0 : ℝ) 1) =
        ⟨1, zero_le_one, le_rfl⟩ :=
      Subtype.ext (by simp only [hdiv, clamp01_eq_self (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)])
    have h2 : (⟨lv.se lamf, le_rfl, hse⟩ : Icc (lv.se lamf) 0) = s := Subtype.ext hseq.symm
    rw [h1, hseam, h2]
  · simp only [hle, s.2.2, ↓reduceDIte]

lemma isClosed_joinedBall {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k m : ℕ} (hk : 2 ≤ k) {se b : ℝ} (hse : se ≤ 0) :
    IsClosed {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k) |
      w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨se, le_rfl, hse⟩ ∧
      (∀ τ : Icc (0 : ℝ) 1, HmLe (N : ℝ) P m (cylHmRep (w.1 τ)) b) ∧
      (∀ s : Icc se 0, HmLe (N : ℝ) P m (cylHmRep (w.2 s)) b)} := by
  have h1 : IsClosed {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k) |
      w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨se, le_rfl, hse⟩} :=
    isClosed_eq ((continuous_contCyl_eval (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)).comp continuous_fst)
      ((continuous_contCyl_eval (⟨se, le_rfl, hse⟩ : Icc se 0)).comp continuous_snd)
  have h2 : IsClosed {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k) |
      ∀ τ : Icc (0 : ℝ) 1, HmLe (N : ℝ) P m (cylHmRep (w.1 τ)) b} :=
    (isClosed_contCyl_hmLe hN hP hk (m' := m) (B := b)).preimage continuous_fst
  have h3 : IsClosed {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k) |
      ∀ s : Icc se 0, HmLe (N : ℝ) P m (cylHmRep (w.2 s)) b} :=
    (isClosed_contCyl_hmLe hN hP hk (m' := m) (B := b)).preimage continuous_snd
  exact h1.inter (h2.inter h3)

lemma isClosed_joinedOdd {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) {se : ℝ} :
    IsClosed {w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc se 0, CylHmSub N P k) |
      (∀ τ : Icc (0 : ℝ) 1, OddGraph (cylHmRep (w.1 τ))) ∧
      (∀ s : Icc se 0, OddGraph (cylHmRep (w.2 s)))} :=
  ((isClosed_contCyl_oddGraph hN hP hk).preimage continuous_fst).inter
    ((isClosed_contCyl_oddGraph hN hP hk).preimage continuous_snd)

lemma decodeWstar_hmContOn_I {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) (lv : Level) (lamf α₀ s0 : ℝ)
    (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k)) :
    HmContOn N P k (Icc s0 (lv.se lamf)) (decodeWstar lv lamf α₀ s0 w) := by
  have h1 : HmContOn N P k (Icc s0 (lv.se lamf))
      (fun s p => cylHmRep (w.1 ⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩) p) := by
    intro s₁ hs₁ ε hε
    have hphi_cont : ContinuousOn (fun s : ℝ => (⟨clamp01 ((s - s0) / (lv.se lamf - s0)), clamp01_mem _⟩ : Icc (0 : ℝ) 1))
        (Icc s0 (lv.se lamf)) :=
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min
        ((continuous_id.sub continuous_const).div_const _))) _).continuousOn
    have hw_cont := (w.1.continuous.comp_continuousOn hphi_cont) s₁ hs₁
    rw [Metric.continuousWithinAt_iff] at hw_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := hw_cont ε hε
    refine ⟨δ, hδ_pos, fun s₂ hs₂ hdist => ?_⟩
    have hlt := hδ hs₂ (by simpa only [Real.dist_eq] using hdist)
    rw [dist_eq_norm] at hlt
    exact HmLe_mono_C (norm_nonneg _) hlt.le (cylHmRep_hmLe_sub hN hP hk _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h2 := hmContOn_smul_continuousOn hN_pos hP (norm_nonneg w.1)
    (Wstar_continuous lv lamf α₀ hα₀ hL.le).continuousOn
    (fun s _ => HmLe_mono_C (norm_nonneg _) (ContinuousMap.norm_coe_le_norm w.1 _)
      (cylHmRep_spec hN hP hk _).2.2.2.2) h1
  intro s₁ hs₁ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := h2 s₁ hs₁ ε hε
  refine ⟨δ, hδ_pos, fun s₂ hs₂ hdist => ?_⟩
  refine HmLe_congr_E (fun p _ => ?_) (hδ s₂ hs₂ hdist)
  rw [decodeWstar_Icc_I lv lamf α₀ s0 w hs₁, decodeWstar_Icc_I lv lamf α₀ s0 w hs₂]

lemma decodeWstar_hmContOn_J {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip)
    {k : ℕ} (hk : 2 ≤ k) (lv : Level) (lamf α₀ s0 : ℝ)
    (hα₀ : 0 ≤ α₀) (hL : 0 < lv.L) (hs0 : s0 < lv.se lamf) (hse : lv.se lamf ≤ 0)
    (w : C(Icc (0 : ℝ) 1, CylHmSub N P k) × C(Icc (lv.se lamf) 0, CylHmSub N P k))
    (hseam : w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse⟩) :
    HmContOn N P k (Icc (lv.se lamf) 0) (decodeWstar lv lamf α₀ s0 w) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have h1 : HmContOn N P k (Icc (lv.se lamf) 0)
      (fun s p => if hs : s ∈ Icc (lv.se lamf) 0 then cylHmRep (w.2 ⟨s, hs⟩) p else 0) := by
    intro s₁ hs₁ ε hε
    have hw_cont := Metric.continuous_iff.1 w.2.continuous ⟨s₁, hs₁⟩ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hw_cont
    refine ⟨δ, hδ_pos, fun s₂ hs₂ hdist => ?_⟩
    have hlt := hδ ⟨s₂, hs₂⟩ (by simpa only [Subtype.dist_eq, Real.dist_eq] using hdist)
    rw [dist_eq_norm] at hlt
    exact HmLe_congr_E (fun p _ => by simp only [hs₁, hs₂, ↓reduceDIte])
      (HmLe_mono_C (norm_nonneg _) hlt.le (cylHmRep_hmLe_sub hN hP hk (w.2 ⟨s₂, hs₂⟩) (w.2 ⟨s₁, hs₁⟩)))
  have h2 := hmContOn_smul_continuousOn hN_pos hP (norm_nonneg w.2)
    (Wstar_continuous lv lamf α₀ hα₀ hL.le).continuousOn
    (fun s hs => by
      simp only [hs, ↓reduceDIte]
      exact HmLe_mono_C (norm_nonneg _) (ContinuousMap.norm_coe_le_norm w.2 ⟨s, hs⟩)
        (cylHmRep_spec hN hP hk _).2.2.2.2) h1
  intro s₁ hs₁ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := h2 s₁ hs₁ ε hε
  refine ⟨δ, hδ_pos, fun s₂ hs₂ hdist => ?_⟩
  refine HmLe_congr_E (fun p _ => ?_) (hδ s₂ hs₂ hdist)
  dsimp only
  simp only [hs₁, hs₂, ↓reduceDIte]
  rw [decodeWstar_Icc_J lv lamf α₀ s0 hs0 hse w hseam ⟨s₁, hs₁⟩,
    decodeWstar_Icc_J lv lamf α₀ s0 hs0 hse w hseam ⟨s₂, hs₂⟩]

/-! ### Section 4: Interfaces (`refRes`, `EarlyRef'`, `RefData'`) & Quantitative Helpers -/

/-- Exact `rfl`-compatible copy of `SQG.RefData.res` (`Sqg/Strip/Nonlinear.lean:142`). -/
def refRes (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (cf : Coeffs)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  graphF ϱ k P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p -
    derivWithin (fun σ => Z σ p) (Icc cf.s0 0) s

/-- Exact upstream copy of `SQG.EarlyRef` (`Sqg/Strip/Nonlinear.lean:90`). -/
structure EarlyRef' (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (cf : Coeffs) (k : Option ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (Z : ℝ → ℝ × ℝ → ℝ) (ε : ℝ) : Prop where
  Z_bd : ∀ s ∈ I, PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε
  Φ_bd : ∀ s ∈ I, PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) ε
  B_bd : ∀ s ∈ I, |cf.Bhat s - cf.B s| ≤ ε
  kind : KindOK (1 / ε) k

/-- Exact upstream copy of `SQG.RefData` (`Sqg/Strip/Nonlinear.lean:136`). -/
structure RefData' where
  cf : Coeffs
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  Z : ℝ → ℝ × ℝ → ℝ

def RefData'.res (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (x : RefData') (s : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  refRes ϱ k P x.cf x.Φ x.Z s p

def RefData'.Tendsto (ϱ : GevreyBump) (k : Option ℝ) (N : ℝ) (P : Profile) (m : ℕ) (se : ℝ)
    (xn : ℕ → RefData') (x : RefData') : Prop :=
  Coeffs.Tendsto se (fun n => (xn n).cf) x.cf ∧
  JoinedTendsto' N P (m - 1) se (fun n => (xn n).cf.s0) x.cf.s0
    (fun n => (xn n).res ϱ k P) (x.res ϱ k P) ∧
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m + 2) (fun p => (xn n).Z (timeI (xn n).cf.s0 se τ) p -
        x.Z (timeI x.cf.s0 se τ) p) ε ∧
      FieldCmLe (m + 2) (fun p => (xn n).Φ (timeI (xn n).cf.s0 se τ) p -
        x.Φ (timeI x.cf.s0 se τ) p) ε) ∧
    ∀ s ∈ Icc se 0, CmLe P (m + 2) (fun p => (xn n).Z s p - x.Z s p) ε ∧
      FieldCmLe (m + 2) (fun p => (xn n).Φ s p - x.Φ s p) ε

structure RefData'.OK (ϱ : GevreyBump) (S : Shear) (lv : Level) (lamf cr Cr α₀ : ℝ) (N : ℕ)
    (m : ℕ) (k : Option ℝ) (C₀ Pm d₀ : ℝ) (x : RefData') : Prop where
  rates : x.cf.OK cr Cr lv lamf
  early : EarlyRef' N S.P m (Icc x.cf.s0 (lv.se lamf)) x.cf k x.Φ x.Z (lv.Q ^ (-Pm))
  late : LateRef.OK ⟨k, x.cf.lam, x.cf.Bhat, x.Φ, x.Z, fun _ _ => 0⟩ N S.P m
    (Icc (lv.se lamf) 0) lv lamf C₀ 0
  Z_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => x.Z a.1 a.2) (Icc x.cf.s0 0 ×ˢ (univ ×ˢ S.P.E))
  Φ_cont : ∀ i ≤ m + 2, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (x.Φ a.1) a.2)
  res_src : Src N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ k S.P)
  res_bd : WHmLe N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (x.res ϱ k S.P) d₀

private lemma level_se_neg {lv : Level} {lamf : ℝ} (hL : exp 1 ≤ lv.L) (hlv : LevelOK lv)
    (hlamf : 0 < lamf) : lv.se lamf < 0 := by
  have hL_gt1 : 1 < lv.L := lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (one_ne_zero)]) hL
  have hlogL : 1 ≤ log lv.L := by
    have := Real.log_le_log (exp_pos 1) hL; rwa [Real.log_exp] at this
  have hlogQ : 1 ≤ log lv.Q := by rw [hlv.Q_eq, Real.log_exp]; nlinarith
  have hh_pos : 0 < lv.h lamf := by
    unfold Level.h; positivity
  unfold Level.se Level.S
  have hdiv : 0 < (log lv.Q) ^ 2 / lv.h lamf := div_pos (by positivity) hh_pos
  linarith

private lemma Q_ge_of_L_ge {L Q K : ℝ} (hQ : Q = exp (log L ^ 2)) (hK : 0 < K)
    (hL : exp (max 1 (log K + 1)) ≤ L) : K ≤ Q := by
  have hlogL : max 1 (log K + 1) ≤ log L := by
    have := Real.log_le_log (exp_pos _) hL; rwa [Real.log_exp] at this
  have h1 : 1 ≤ log L := (le_max_left _ _).trans hlogL
  have h2 : log K + 1 ≤ log L := (le_max_right _ _).trans hlogL
  have hsq : log K ≤ log L ^ 2 := by nlinarith
  rw [hQ, ← Real.exp_log hK]
  exact Real.exp_le_exp.2 hsq

private lemma timeI_mem_Icc {s0 se τ : ℝ} (hs0 : s0 ≤ se) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    timeI s0 se τ ∈ Icc s0 se := by
  unfold timeI; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩

private lemma timeI_mem_Icc_zero {s0 se τ : ℝ} (hs0 : s0 ≤ se) (hse : se ≤ 0) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    timeI s0 se τ ∈ Icc s0 0 :=
  let h := timeI_mem_Icc hs0 hτ; ⟨h.1, h.2.trans hse⟩

private lemma hmLe_abs_mul {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {C A : ℝ}
    (h : HmLe N P m f (C * A)) : HmLe N P m f (|C| * A) := by
  refine ⟨h.1, ?_⟩
  have hsq : (|C| * A) ^ 2 = (C * A) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
  rw [hsq]
  exact h.2

private lemma continuous_of_iteratedFDeriv_zero {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h0 : Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 0 (Φ a.1) a.2)) :
    Continuous (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2) := by
  have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) => L 0) := by
    rw [Metric.continuous_iff]
    intro L ε hε
    refine ⟨ε, hε, fun M hM => ?_⟩
    rw [dist_eq_norm] at hM ⊢
    have hle := (M - L).le_opNorm (0 : Fin 0 → ℝ × ℝ)
    simp only [sub_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hle
    exact hle.trans_lt hM
  exact (heval.comp h0).congr fun a => by simp [iteratedFDeriv_zero_apply]

private lemma stripU_contDiff_strip {P : Profile} (hP : P.IsStrip) : ContDiff ℝ ∞ (stripU P) := by
  have hφ_supp : ∀ y : ℝ, |y| ∉ Icc P.lo P.hi → P.φ y = 0 := fun y hy => by
    rcases le_or_gt 0 y with h0 | h0
    · apply hP.φ_zero y h0
      intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
    · rw [← hP.φ_even y]
      apply hP.φ_zero (-y) (by linarith)
      intro hmem; exact hy ⟨by rw [abs_of_nonpos h0.le]; exact hmem.1.le, by rw [abs_of_nonpos h0.le]; exact hmem.2.le⟩
  unfold stripU Profile.p
  exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp

private lemma contDiffOn1_dx_continuousOn {P : Profile} (hP : P.IsStrip) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (univ ×ˢ P.E)) : ContinuousOn (dx f) (univ ×ˢ P.E) := by
  have hU := uniqueDiffOn_univ_prod_E hP
  have hDf := hf.continuousOn_fderivWithin hU le_rfl
  refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn hDf).congr fun q hq => ?_
  have hfd := (hf.differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
  have hcomp := hfd.comp_hasDerivWithinAt q.1 hline fun x _ => show (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hq.2⟩
  rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.deriv

/-- Upgrade a fixed-point solution `f` (satisfying `MildSol` for `earlyRHS` on `𝓘` and `lateRHS`
on `𝒥`, with `HmContOn (m - 1)` on both) to `ContDiffOn ℝ 1` and `IsGraphSol` for `Z + f` on `[s0, 0]`. -/
lemma fixed_point_regularity {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {k : Option ℝ} {s0 se lam_lo_I lam_hi_I lam_lo_J lam_hi_J δ_I δ_J ε_f d_f M_f : ℝ}
    (hs0_lt_se : s0 < se) (hse_lt_0 : se < 0)
    (hlamloI : 0 < lam_lo_I) (hlamhiI : 1 ≤ lam_hi_I) (hδI_nn : 0 ≤ δ_I) (hδI_le : lam_hi_I ^ 3 * δ_I ≤ ε_f)
    (hlamloJ : 0 < lam_lo_J) (hlamhiJ : 1 ≤ lam_hi_J) (hδJ_nn : 0 ≤ δ_J) (hδJ_le : lam_hi_J ^ 3 * δ_J ≤ ε_f)
    (hMf_nn : 0 ≤ M_f)
    (hk_f : KindOK d_f k)
    (hGF : ∀ {I : Set ℝ} {k' : Option ℝ} {lam_lo lam_hi δ : ℝ} {lam Bhat : ℝ → ℝ}
      {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ},
      KindOK d_f k' → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε_f →
      ContinuousOn lam I → ContinuousOn Bhat I → (∀ s ∈ I, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2) (I ×ˢ univ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ (univ ×ˢ S.P.E)) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (W a.1) a.2) (I ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ I, CmLe S.P 3 (W s) δ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphF ϱ k' S.P (lam a.1) (Bhat a.1) (Φ a.1) (W a.1) a.2)
        (I ×ˢ (univ ×ˢ S.P.E)))
    {cf : Coeffs} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z f : ℝ → ℝ × ℝ → ℝ}
    (hcf_s0 : cf.s0 = s0)
    (hlam_c : ContinuousOn cf.lam (Icc s0 0)) (hBhat_c : ContinuousOn cf.Bhat (Icc s0 0))
    (hlam_I : ∀ s ∈ Icc s0 se, lam_lo_I ≤ cf.lam s ∧ cf.lam s ≤ lam_hi_I)
    (hlam_J : ∀ s ∈ Icc se 0, lam_lo_J ≤ cf.lam s ∧ cf.lam s ≤ lam_hi_J)
    (hΦ_c : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2))
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hZf_cmI : ∀ s ∈ Icc s0 se, CmLe S.P 3 (fun q => Z s q + f s q) δ_I)
    (hZf_cmJ : ∀ s ∈ Icc se 0, CmLe S.P 3 (fun q => Z s q + f s q) δ_J)
    (hf_per : ∀ s ∈ Icc s0 0, PerX (N : ℝ) (f s))
    (hf_cont : ∀ s ∈ Icc s0 0, ContinuousOn (f s) (univ ×ˢ S.P.E))
    (hf_hm : ∀ s ∈ Icc s0 0, HmLe (N : ℝ) S.P m (f s) M_f)
    (hf_hcI : HmContOn (N : ℝ) S.P (m - 1) (Icc s0 se) f)
    (hf_hcJ : HmContOn (N : ℝ) S.P (m - 1) (Icc se 0) f)
    (hmildI : MildSol S.P (Icc s0 se)
      (fun s _ p => graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q => Z s q + f s q) p -
        derivWithin (fun σ => Z σ p) (Icc s0 0) s) f)
    (hmildJ : MildSol S.P (Icc se 0)
      (fun s _ p => graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q => Z s q + f s q) p -
        derivWithin (fun σ => Z σ p) (Icc s0 0) s) f) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
    IsGraphSol ϱ k S.P (Icc s0 0) cf.lam cf.Bhat Φ (fun s p => Z s p + f s p) := by
  have _ := hcf_s0
  have hs0_lt_0 : s0 < 0 := hs0_lt_se.trans hse_lt_0
  have hf_hc : HmContOn (N : ℝ) S.P (m - 1) (Icc s0 0) f :=
    hmContOn_glue hs0_lt_se.le hse_lt_0.le hf_hcI hf_hcJ
  have hf_jc := hmContOn_to_joint_cont_and_dx hN hP hf_per hf_cont
    (fun s hs => ⟨M_f, hMf_nn, HmLe_mono_m (by omega : 3 ≤ m) (hf_hm s hs)⟩)
    (HmContOn_mono_m (by omega : 3 ≤ m - 1) hf_hc)
  obtain ⟨hZ_jc, hdxZ_jc, hdtZ_jc, hZ_deriv⟩ := c1_time_space_props hP hs0_lt_0 hZ_c1
  let W : ℝ → ℝ × ℝ → ℝ := fun s q => Z s q + f s q
  have hW_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)) :=
    hZ_jc.add hf_jc.1
  have hdxW_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (W a.1) a.2) (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)) := by
    refine (hdxZ_jc.add hf_jc.2).congr fun x hx => ?_
    have hZd : DifferentiableAt ℝ (fun t => Z x.1 (t, x.2.2)) x.2.1 := by
      have hfd := (hZ_c1.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun t : ℝ => (x.1, (t, x.2.2))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) univ x.2.1 :=
        ((hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id x.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2))).hasDerivWithinAt
      have hcomp := hfd.comp_hasDerivWithinAt x.2.1 hline
        (fun t _ => show (x.1, (t, x.2.2)) ∈ Icc s0 0 ×ˢ (univ ×ˢ S.P.E) from ⟨hx.1, trivial, hx.2.2⟩)
      rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.differentiableAt
    have hfd_f : DifferentiableAt ℝ (fun t => f x.1 (t, x.2.2)) x.2.1 := by
      have hgr := (maskE_hmGraph_of_continuousOn hN hP (by omega : 4 ≤ m) hMf_nn
        (hf_per x.1 hx.1) (hf_cont x.1 hx.1) (hf_hm x.1 hx.1)).c1
      have hc1 : ContDiffOn ℝ 1 (f x.1) (univ ×ˢ S.P.E) :=
        hgr.congr fun q hq => (maskE_eq_of_mem hq.2).symm
      exact ((hc1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, hx.2.2⟩).differentiableOn one_ne_zero).differentiableAt Filter.univ_mem
    dsimp only [dx, W]; exact deriv_fun_add hZd hfd_f
  have hGF_I := hGF (I := Icc s0 se) hk_f hlamloI hlamhiI hδI_nn hδI_le
    (hlam_c.mono (Icc_subset_Icc_right hse_lt_0.le))
    (hBhat_c.mono (Icc_subset_Icc_right hse_lt_0.le)) hlam_I
    hΦ_c.continuousOn
    (hW_jc.mono (Set.prod_mono (Icc_subset_Icc_right hse_lt_0.le) Subset.rfl))
    (hdxW_jc.mono (Set.prod_mono (Icc_subset_Icc_right hse_lt_0.le) Subset.rfl)) hZf_cmI
  have hGF_J := hGF (I := Icc se 0) hk_f hlamloJ hlamhiJ hδJ_nn hδJ_le
    (hlam_c.mono (Icc_subset_Icc_left hs0_lt_se.le))
    (hBhat_c.mono (Icc_subset_Icc_left hs0_lt_se.le)) hlam_J
    hΦ_c.continuousOn
    (hW_jc.mono (Set.prod_mono (Icc_subset_Icc_left hs0_lt_se.le) Subset.rfl))
    (hdxW_jc.mono (Set.prod_mono (Icc_subset_Icc_left hs0_lt_se.le) Subset.rfl)) hZf_cmJ
  have hE_cl : IsClosed S.P.E := by
    have heq : S.P.E = Icc S.P.lo S.P.hi ∪ Icc (-S.P.hi) (-S.P.lo) := by
      ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; constructor
        · intro h; exact Or.inl h
        · rintro (h | h); exact h; linarith [hP.lo_pos]
      · rw [abs_of_nonpos hy]; constructor
        · intro h; exact Or.inr ⟨by linarith, by linarith⟩
        · rintro (h | h); linarith [hP.lo_pos]; exact ⟨by linarith, by linarith⟩
    rw [heq]; exact isClosed_Icc.union isClosed_Icc
  have hGF_all : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphF ϱ k S.P (cf.lam a.1) (cf.Bhat a.1) (Φ a.1) (W a.1) a.2)
      (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)) := by
    have hunion : Icc s0 0 ×ˢ ((univ : Set ℝ) ×ˢ S.P.E) =
        (Icc s0 se ×ˢ ((univ : Set ℝ) ×ˢ S.P.E)) ∪ (Icc se 0 ×ˢ ((univ : Set ℝ) ×ˢ S.P.E)) := by
      rw [← Set.union_prod, Icc_union_Icc_eq_Icc hs0_lt_se.le hse_lt_0.le]
    rw [hunion]
    exact hGF_I.union_of_isClosed hGF_J (isClosed_Icc.prod (isClosed_univ.prod hE_cl))
      (isClosed_Icc.prod (isClosed_univ.prod hE_cl))
  let G : ℝ → ℝ × ℝ → ℝ := fun s p =>
    graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (W s) p - derivWithin (fun σ => Z σ p) (Icc s0 0) s
  have hG_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => G a.1 a.2) (Icc s0 0 ×ˢ (univ ×ˢ S.P.E)) :=
    hGF_all.sub hdtZ_jc
  have hmild_all : MildSol S.P (Icc s0 0) (fun s _ p => G s p) f :=
    mildSol_glue hs0_lt_se.le hse_lt_0.le hmildI hmildJ
  obtain ⟨hf_deriv, hf_c1⟩ := mildSol_to_contDiffOn1_hasDeriv hN hP hs0_lt_0 hf_per hf_cont
    (fun s hs => ⟨M_f, HmLe_mono_m (by omega : 3 ≤ m) (hf_hm s hs)⟩)
    (HmContOn_mono_m (by omega : 3 ≤ m - 1) hf_hc) hG_jc
    (fun s₁ hs₁ s₂ hs₂ p hp => (hmild_all s₁ hs₁ s₂ hs₂ p hp).2)
  refine ⟨hf_c1, fun s hs p hp => ?_⟩
  have hsum := (hZ_deriv s hs p hp).add (hf_deriv s hs p hp)
  have hval : derivWithin (fun σ => Z σ p) (Icc s0 0) s + G s p =
      graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q => Z s q + f s q) p := by
    dsimp only [G, W]; ring
  rwa [hval] at hsum

/-! ### Section 4b: Modular Single-Slice Step Lemmas (Contraction, Continuity, Oddness) -/

/-- Contraction step `‖Tw₁ - Tw₂‖ ≤ (1 / 2) * ‖w₁ - w₂‖` at a single fixed reference `(cf, Φ, Z, pt0)`. -/
private lemma joined_contraction_one {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ C₀ Pm_j Cm_j C_lin C_diff Cq_e Pq_e Λ_J C_qd ε_qd C_alg b M₀ : ℝ}
    {k : Option ℝ}
    (hα₀ : 0 < α₀) (hL_pos : 0 < lv.L) (hQ_ge2 : 2 ≤ lv.Q) (hlamf_pos : 0 < lamf)
    (hse_neg : lv.se lamf < 0) (hb_nn : 0 ≤ b) (hM0_eq : M₀ = exp (log lv.Q ^ 2))
    (hΛJ_ge1 : 1 ≤ Λ_J) (hC_lin : Cm_j ≤ C_lin)
    (hC_diff_eq : C_diff = max Cq_e 0 + 3)
    (hQ_ge_Cqd : |C_qd| ≤ lv.Q) (hCalg_nn : 0 ≤ C_alg) (hQ_ge_alg : 1 + C_alg ≤ lv.Q)
    (hM0b_le_Pq : M₀ * b ≤ lv.Q ^ (-Pq_e)) (hM0b_le_qd : M₀ * b ≤ ε_qd)
    (hQP_diff : lv.Q ^ C_lin * (lv.Q ^ C_diff * M₀ * b) ≤ 1 / 2)
    (hQuadE_diff : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      S.lamC / 2 ≤ lam → lam ≤ lv.Q ^ (3000 : ℝ) → |Bhat| ≤ lv.Q ^ (2000 : ℝ) →
      PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ (lv.Q ^ (-Pq_e)) →
      PerX (N : ℝ) Z → CmLe S.P (m + 2) Z (lv.Q ^ (-Pq_e)) →
      ∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ lv.Q ^ (-Pq_e) → 0 ≤ ζ →
        HmGraph N S.P m f η → HmGraph N S.P m g η → HmLe (N : ℝ) S.P (m - 1) (fun q => f q - g q) ζ →
        HmLe (N : ℝ) S.P (m - 1) (fun q => transportCoeff ϱ k S.P lam Bhat Φ Z f q -
          transportCoeff ϱ k S.P lam Bhat Φ Z g q) (lv.Q ^ Cq_e * ζ) ∧
        HmLe (N : ℝ) S.P (m - 1) (fun q => quadQ ϱ k S.P lam Bhat Φ Z f q -
          quadQ ϱ k S.P lam Bhat Φ Z g q) (lv.Q ^ Cq_e * η * ζ))
    (hQuadJ_diff : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      RefOK S.P m Λ_J ε_qd N lam Bhat Φ Z →
      ∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ ε_qd →
        HmGraph N S.P m f η → HmGraph N S.P m g η → HmLe (N : ℝ) S.P (m - 1) (fun q => f q - g q) ζ →
        HmLe (N : ℝ) S.P (m - 1) (fun q => transportCoeff ϱ k S.P lam Bhat Φ Z f q -
          transportCoeff ϱ k S.P lam Bhat Φ Z g q) (C_qd * ζ) ∧
        HmLe (N : ℝ) S.P (m - 1) (fun q => quadQ ϱ k S.P lam Bhat Φ Z f q -
          quadQ ϱ k S.P lam Bhat Φ Z g q) (C_qd * η * ζ))
    (hAlg : ∀ {g f : ℝ × ℝ → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      HmLe (N : ℝ) S.P (m - 1) g A → HmLe (N : ℝ) S.P (m - 1) f B →
      HmLe (N : ℝ) S.P (m - 1) (fun q => g q * f q) (C_alg * A * B))
    {cf : Coeffs} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert}
    {Sol : EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ}
    (hs0_lt_se : cf.s0 < lv.se lamf)
    (hlam_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ))
    (hΦZ_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-Pq_e)) ∧
      PerX (N : ℝ) (maskE S.P (Z s)) ∧ CmLe S.P (m + 2) (maskE S.P (Z s)) (lv.Q ^ (-Pq_e)))
    (href_J : ∀ s ∈ Icc (lv.se lamf) 0, RefOK S.P m Λ_J ε_qd N (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)))
    (hSol_std : ∀ (pt : EarlyPert) (rf : LateRef),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      ∀ F : ℝ → ℝ × ℝ → ℝ, Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
        Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) ∧
        ∀ (A : ℝ), WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
          WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) (lv.Q ^ Cm_j * A))
    (hSol_diff : ∀ (pt₁ pt₂ : EarlyPert) (rf₁ rf₂ : LateRef) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ),
      pt₁.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      pt₂.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf₁.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      rf₂.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₁ →
      Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂ →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) ΔF →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        ΔF s p = (F₁ s p - F₂ s p) - ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) * dx (Sol pt₂ rf₂ F₂ s) p +
          (pt₁.R s (Sol pt₂ rf₂ F₂ s) p - pt₂.R s (Sol pt₂ rf₂ F₂ s) p)) →
      (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        ΔF s p = (F₁ s p - F₂ s p) + (lateRHS ϱ S.P rf₁ (fun _ _ => 0) s (Sol pt₂ rf₂ F₂ s) p -
          lateRHS ϱ S.P rf₂ (fun _ _ => 0) s (Sol pt₂ rf₂ F₂ s) p)) →
      ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        Sol pt₁ rf₁ F₁ s p - Sol pt₂ rf₂ F₂ s p = Sol pt₁ rf₁ ΔF s p)
    {w₁ w₂ Tw₁ Tw₂ : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    (hseam₁ : w₁.1 ⟨1, zero_le_one, le_rfl⟩ = w₁.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩)
    (hseam₂ : w₂.1 ⟨1, zero_le_one, le_rfl⟩ = w₂.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩)
    (hu₁ : ∀ s ∈ Icc cf.s0 0, HmGraph N S.P m (decodeWstar lv lamf α₀ cf.s0 w₁ s) (M₀ * b))
    (hu₂ : ∀ s ∈ Icc cf.s0 0, HmGraph N S.P m (decodeWstar lv lamf α₀ cf.s0 w₂ s) (M₀ * b))
    (hpt₁ : (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)), pt0.R⟩).OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hpt₂ : (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩).OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hrf₁ : LateRef.OK ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s))⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)))
    (hrf₂ : LateRef.OK ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)))
    (hF₁_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)) p))
    (hF₂_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p))
    (hv₁_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)) p)) b)
    (hv₂_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p)) b)
    (hv₂_hcI : HmContOn (N : ℝ) S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (Sol
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p)))
    (hv₂_hcJ : HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) (Sol
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p)))
    (hTw₁ : (∀ τ : Icc (0 : ℝ) 1, Tw₁.1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)) p)
          (timeI cf.s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, Tw₁.2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₁ s)) p)
          s.1 p)))
    (hTw₂ : (∀ τ : Icc (0 : ℝ) 1, Tw₂.1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p)
          (timeI cf.s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, Tw₂.2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w₂ s)) p)
          s.1 p))) :
    ‖Tw₁ - Tw₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
  have _ := hΛJ_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hQ_pos : 0 < lv.Q := by linarith
  have hQ_ge1 : 1 ≤ lv.Q := by linarith
  have hM0_pos : 0 < M₀ := by rw [hM0_eq]; exact exp_pos _
  have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
  have hW_le_M0 : ∀ s ∈ Icc cf.s0 0, lv.Wstar lamf α₀ s ≤ M₀ := fun s hs => by
    rw [hM0_eq]; exact Wstar_le_exp_logQ_sq lv lamf α₀ s hα₀.le hL_pos hlamf_pos hs.2
  let Zm : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (Z s)
  let u₁ := decodeWstar lv lamf α₀ cf.s0 w₁
  let u₂ := decodeWstar lv lamf α₀ cf.s0 w₂
  let tc₁ : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₁ s))
  let tc₂ : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₂ s))
  let pt₁ : EarlyPert := restrictEarlyPertE S.P ⟨pt0.csm, tc₁, pt0.R⟩
  let pt₂ : EarlyPert := restrictEarlyPertE S.P ⟨pt0.csm, tc₂, pt0.R⟩
  let rf₁ : LateRef := ⟨k, cf.lam, cf.Bhat, Φ, Zm, tc₁⟩
  let rf₂ : LateRef := ⟨k, cf.lam, cf.Bhat, Φ, Zm, tc₂⟩
  let F₁ : ℝ → ℝ × ℝ → ℝ := fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₁ s)) p
  let F₂ : ℝ → ℝ × ℝ → ℝ := fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₂ s)) p
  let v₁ := Sol pt₁ rf₁ F₁
  let v₂ := Sol pt₂ rf₂ F₂
  let ζ : ℝ := ‖w₁ - w₂‖
  have hζ_nn : 0 ≤ ζ := norm_nonneg _
  have hMb_nn : 0 ≤ M₀ * b := mul_nonneg hM0_pos.le hb_nn
  have hdu_hm : ∀ s ∈ Icc cf.s0 0, HmLe (N : ℝ) S.P (m - 1) (fun p => u₁ s p - u₂ s p) (lv.Wstar lamf α₀ s * ζ) := by
    intro s hs
    by_cases hle : s ≤ lv.se lamf
    · set τ : Icc (0 : ℝ) 1 := ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩
      have h1 : ‖w₁.1 τ - w₂.1 τ‖ ≤ ζ := (ContinuousMap.norm_coe_le_norm (w₁.1 - w₂.1) τ).trans (le_max_left _ _)
      have hsub := HmLe_mono_C (norm_nonneg _) h1 (cylHmRep_hmLe_sub hN hP (by omega : 2 ≤ m - 1) (w₁.1 τ) (w₂.1 τ))
      have hsm := HmLe_smul (lv.Wstar lamf α₀ s) hsub
      rw [abs_of_pos (hW_pos s)] at hsm
      exact HmLe_congr_E (fun p _ => by
        dsimp only [u₁, u₂]; rw [decodeWstar_Icc_I lv lamf α₀ cf.s0 w₁ ⟨hs.1, hle⟩,
          decodeWstar_Icc_I lv lamf α₀ cf.s0 w₂ ⟨hs.1, hle⟩]; ring) hsm
    · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
      have h1 : ‖w₁.2 ⟨s, hsJ⟩ - w₂.2 ⟨s, hsJ⟩‖ ≤ ζ := (ContinuousMap.norm_coe_le_norm (w₁.2 - w₂.2) ⟨s, hsJ⟩).trans (le_max_right _ _)
      have hsub := HmLe_mono_C (norm_nonneg _) h1 (cylHmRep_hmLe_sub hN hP (by omega : 2 ≤ m - 1) (w₁.2 ⟨s, hsJ⟩) (w₂.2 ⟨s, hsJ⟩))
      have hsm := HmLe_smul (lv.Wstar lamf α₀ s) hsub
      rw [abs_of_pos (hW_pos s)] at hsm
      exact HmLe_congr_E (fun p _ => by
        dsimp only [u₁, u₂]; rw [decodeWstar_Icc_J lv lamf α₀ cf.s0 hs0_lt_se hse_neg.le w₁ hseam₁ ⟨s, hsJ⟩,
          decodeWstar_Icc_J lv lamf α₀ cf.s0 hs0_lt_se hse_neg.le w₂ hseam₂ ⟨s, hsJ⟩]; ring) hsm
  have hsol₂ := hSol_std pt₂ rf₂ hpt₂ hrf₂ F₂ (Src_mono_m (Nat.sub_le m 1) hF₂_src)
  have hv₂_jcI := hmContOn_to_joint_cont_and_dx hN hP
    (fun s hs => hsol₂.1.per s ⟨hs.1, hs.2.trans hse_neg.le⟩)
    (fun s hs => hsol₂.1.cont s ⟨hs.1, hs.2.trans hse_neg.le⟩)
    (fun s hs => ⟨M₀ * b, hMb_nn, HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
      (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs.1, hs.2.trans hse_neg.le⟩) hb_nn)
      (HmLe_mono_m (by omega : 3 ≤ m) (hv₂_whm s ⟨hs.1, hs.2.trans hse_neg.le⟩))⟩)
    (HmContOn_mono_m (by omega : 3 ≤ m - 1) hv₂_hcI)
  have hv₂_jcJ := hmContOn_to_joint_cont_and_dx hN hP
    (fun s hs => hsol₂.1.per s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩)
    (fun s hs => hsol₂.1.cont s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩)
    (fun s hs => ⟨M₀ * b, hMb_nn, HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
      (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩) hb_nn)
      (HmLe_mono_m (by omega : 3 ≤ m) (hv₂_whm s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩))⟩)
    (HmContOn_mono_m (by omega : 3 ≤ m - 1) hv₂_hcJ)
  have hdxv₂_all : ∀ s ∈ Icc cf.s0 0,
      PerX (N : ℝ) (dx (v₂ s)) ∧ ContinuousOn (dx (v₂ s)) (univ ×ˢ S.P.E) ∧
      HmLe (N : ℝ) S.P (m - 1) (dx (v₂ s)) (M₀ * b) := by
    intro s hs
    have hv₂_hmM : HmLe (N : ℝ) S.P m (v₂ s) (M₀ * b) :=
      HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
        (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s hs) hb_nn) (hv₂_whm s hs)
    have hv₂_gr := maskE_hmGraph_of_continuousOn hN hP (by omega : 4 ≤ m) hMb_nn
      (hsol₂.1.per s hs) (hsol₂.1.cont s hs) hv₂_hmM
    have hv₂_c1 : ContDiffOn ℝ 1 (v₂ s) (univ ×ˢ S.P.E) := hv₂_gr.c1.congr fun q hq => (maskE_eq_of_mem hq.2).symm
    have hdx_per : PerX (N : ℝ) (dx (v₂ s)) := fun q => by
      dsimp only [dx]
      have hfn := funext fun t => (hsol₂.1.per s hs (t, q.2)).symm
      have hsh := deriv_comp_add_const (fun t => v₂ s (t, q.2)) (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
    exact ⟨hdx_per, contDiffOn1_dx_continuousOn hP hv₂_c1, hmLe_dx hP hN_pos (by omega : 1 ≤ m) (hsol₂.1.per s hs) hv₂_c1 hv₂_hmM⟩
  let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p => (F₁ s p - F₂ s p) - (tc₁ s p - tc₂ s p) * dx (v₂ s) p
  have hΔF_whm : WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) ΔF (lv.Q ^ C_diff * M₀ * b * ζ) := by
    intro s hs
    have hWs_nn : 0 ≤ lv.Wstar lamf α₀ s := (hW_pos s).le
    have hWζ_nn : 0 ≤ lv.Wstar lamf α₀ s * ζ := mul_nonneg hWs_nn hζ_nn
    have hQ1_nn : 0 ≤ lv.Q ^ (max Cq_e 0 + 1) := (Real.rpow_pos_of_pos hQ_pos _).le
    have hqdiff : HmLe (N : ℝ) S.P (m - 1) (fun p => transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₁ s) p -
        transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₂ s) p) (lv.Q ^ (max Cq_e 0 + 1) * (lv.Wstar lamf α₀ s * ζ)) ∧
      HmLe (N : ℝ) S.P (m - 1) (fun p => quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₁ s) p -
        quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u₂ s) p) (lv.Q ^ (max Cq_e 0 + 1) * (M₀ * b) * (lv.Wstar lamf α₀ s * ζ)) := by
      by_cases hle : s ≤ lv.se lamf
      · have hsI : s ∈ Icc cf.s0 (lv.se lamf) := ⟨hs.1, hle⟩
        have hd := hQuadE_diff (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (hlam_I s hsI).1 (hlam_I s hsI).2.1 (hlam_I s hsI).2.2
          (hΦZ_I s hsI).1 (hΦZ_I s hsI).2.1 (hΦZ_I s hsI).2.2.1 (hΦZ_I s hsI).2.2.2
          (u₁ s) (u₂ s) (M₀ * b) (lv.Wstar lamf α₀ s * ζ) hMb_nn hM0b_le_Pq hWζ_nn (hu₁ s hs) (hu₂ s hs) (hdu_hm s hs)
        have hC_le : lv.Q ^ Cq_e ≤ lv.Q ^ (max Cq_e 0 + 1) :=
          Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_left Cq_e 0])
        have hQce_nn : 0 ≤ lv.Q ^ Cq_e := (Real.rpow_pos_of_pos hQ_pos _).le
        exact ⟨HmLe_mono_C (mul_nonneg hQce_nn hWζ_nn) (mul_le_mul_of_nonneg_right hC_le hWζ_nn) hd.1,
          HmLe_mono_C (mul_nonneg (mul_nonneg hQce_nn hMb_nn) hWζ_nn)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hMb_nn) hWζ_nn) hd.2⟩
      · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
        have hd := hQuadJ_diff (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (href_J s hsJ)
          (u₁ s) (u₂ s) (M₀ * b) (lv.Wstar lamf α₀ s * ζ) hMb_nn hM0b_le_qd (hu₁ s hs) (hu₂ s hs) (hdu_hm s hs)
        have hC_le : |C_qd| ≤ lv.Q ^ (max Cq_e 0 + 1) := by
          calc |C_qd| ≤ lv.Q := hQ_ge_Cqd
            _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ lv.Q ^ (max Cq_e 0 + 1) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [le_max_right Cq_e 0])
        have hmul_assoc : C_qd * (M₀ * b) * (lv.Wstar lamf α₀ s * ζ) = C_qd * (M₀ * b * (lv.Wstar lamf α₀ s * ζ)) := by ring
        have hd2' := hmLe_abs_mul (hmul_assoc ▸ hd.2)
        rw [← mul_assoc] at hd2'
        exact ⟨HmLe_mono_C (mul_nonneg (abs_nonneg _) hWζ_nn) (mul_le_mul_of_nonneg_right hC_le hWζ_nn) (hmLe_abs_mul hd.1),
          HmLe_mono_C (mul_nonneg (mul_nonneg (abs_nonneg _) hMb_nn) hWζ_nn)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hMb_nn) hWζ_nn) hd2'⟩
    have hterm1 : HmLe (N : ℝ) S.P (m - 1) (fun p => F₁ s p - F₂ s p) (lv.Q ^ (max Cq_e 0 + 1) * (M₀ * b) * (lv.Wstar lamf α₀ s * ζ)) :=
      HmLe_congr_E (fun p hp => by dsimp only [F₁, F₂]; rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp]; ring) hqdiff.2
    have htc_diff : HmLe (N : ℝ) S.P (m - 1) (fun p => tc₁ s p - tc₂ s p) (lv.Q ^ (max Cq_e 0 + 1) * (lv.Wstar lamf α₀ s * ζ)) :=
      HmLe_congr_E (fun p hp => by dsimp only [tc₁, tc₂]; rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp]) hqdiff.1
    have hterm2 := hAlg (mul_nonneg hQ1_nn hWζ_nn) hMb_nn htc_diff (hdxv₂_all s hs).2.2
    have hsub := HmLe_sub (mul_nonneg (mul_nonneg hQ1_nn hMb_nn) hWζ_nn)
      (mul_nonneg (mul_nonneg hCalg_nn (mul_nonneg hQ1_nn hWζ_nn)) hMb_nn) hterm1 hterm2
    refine HmLe_mono_C (add_nonneg (mul_nonneg (mul_nonneg hQ1_nn hMb_nn) hWζ_nn)
      (mul_nonneg (mul_nonneg hCalg_nn (mul_nonneg hQ1_nn hWζ_nn)) hMb_nn)) ?_ hsub
    have hQ2 : 1 + C_alg ≤ lv.Q ^ (2 : ℝ) := by
      calc 1 + C_alg ≤ lv.Q := hQ_ge_alg
        _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ lv.Q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
    have hQdiff_eq : lv.Q ^ C_diff = lv.Q ^ (max Cq_e 0 + 1) * lv.Q ^ (2 : ℝ) := by
      rw [hC_diff_eq, ← Real.rpow_add hQ_pos]; congr 1; ring
    rw [hQdiff_eq]
    have hfactor : lv.Q ^ (max Cq_e 0 + 1) * (M₀ * b) * (lv.Wstar lamf α₀ s * ζ) +
        C_alg * (lv.Q ^ (max Cq_e 0 + 1) * (lv.Wstar lamf α₀ s * ζ)) * (M₀ * b) =
        (1 + C_alg) * (lv.Q ^ (max Cq_e 0 + 1) * M₀ * b * ζ * lv.Wstar lamf α₀ s) := by ring
    have hR : lv.Q ^ (max Cq_e 0 + 1) * lv.Q ^ (2 : ℝ) * M₀ * b * ζ * lv.Wstar lamf α₀ s =
        lv.Q ^ (2 : ℝ) * (lv.Q ^ (max Cq_e 0 + 1) * M₀ * b * ζ * lv.Wstar lamf α₀ s) := by ring
    rw [hfactor, hR]
    exact mul_le_mul_of_nonneg_right hQ2 (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hQ1_nn hM0_pos.le) hb_nn) hζ_nn) hWs_nn)
  have hpt1_cr : ∀ s q, pt₁.cr s q = tc₁ s q := fun s q => by
    dsimp only [pt₁, restrictEarlyPertE, tc₁, maskE]; split_ifs <;> rfl
  have hpt2_cr : ∀ s q, pt₂.cr s q = tc₂ s q := fun s q => by
    dsimp only [pt₂, restrictEarlyPertE, tc₂, maskE]; split_ifs <;> rfl
  have hΔF_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) ΔF := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun p hp => ?_, ⟨lv.Q ^ C_diff * M₀ * b * ζ, hΔF_whm⟩⟩
    · intro q
      have hp1 : tc₁ s (q.1 + 2 * π * (N : ℝ), q.2) = tc₁ s q := by
        by_cases hle : s ≤ lv.se lamf
        · rw [← hpt1_cr, ← hpt1_cr]; exact (hpt₁.cr_bd s ⟨hs.1, hle⟩).per q
        · exact (hrf₁.cr_bd s ⟨(lt_of_not_ge hle).le, hs.2⟩).per q
      have hp2 : tc₂ s (q.1 + 2 * π * (N : ℝ), q.2) = tc₂ s q := by
        by_cases hle : s ≤ lv.se lamf
        · rw [← hpt2_cr, ← hpt2_cr]; exact (hpt₂.cr_bd s ⟨hs.1, hle⟩).per q
        · exact (hrf₂.cr_bd s ⟨(lt_of_not_ge hle).le, hs.2⟩).per q
      dsimp only [ΔF]; rw [show F₁ s (q.1 + 2 * π * (N : ℝ), q.2) = F₁ s q from hF₁_src.per s hs q,
        show F₂ s (q.1 + 2 * π * (N : ℝ), q.2) = F₂ s q from hF₂_src.per s hs q, hp1, hp2, (hdxv₂_all s hs).1 q]
    · have hc1 : ContinuousOn (tc₁ s) (univ ×ˢ S.P.E) := by
        by_cases hle : s ≤ lv.se lamf
        · exact (hpt₁.cr_bd s ⟨hs.1, hle⟩).c1.continuousOn.congr fun q _ => (hpt1_cr s q).symm
        · exact (hrf₁.cr_bd s ⟨(lt_of_not_ge hle).le, hs.2⟩).c1.continuousOn
      have hc2 : ContinuousOn (tc₂ s) (univ ×ˢ S.P.E) := by
        by_cases hle : s ≤ lv.se lamf
        · exact (hpt₂.cr_bd s ⟨hs.1, hle⟩).c1.continuousOn.congr fun q _ => (hpt2_cr s q).symm
        · exact (hrf₂.cr_bd s ⟨(lt_of_not_ge hle).le, hs.2⟩).c1.continuousOn
      exact ((hF₁_src.cont s hs).sub (hF₂_src.cont s hs)).sub ((hc1.sub hc2).mul (hdxv₂_all s hs).2.1)
    · have htc_m1 : AEStronglyMeasurable (fun s => tc₁ s p) (volume.restrict (Icc cf.s0 0)) :=
        aestronglyMeasurable_Icc_union hs0_lt_se.le hse_neg.le
          ((hpt₁.meas p hp).2.1.congr (Eventually.of_forall fun s => hpt1_cr s p))
          (hrf₁.meas.2.2 p).2.1
      have htc_m2 : AEStronglyMeasurable (fun s => tc₂ s p) (volume.restrict (Icc cf.s0 0)) :=
        aestronglyMeasurable_Icc_union hs0_lt_se.le hse_neg.le
          ((hpt₂.meas p hp).2.1.congr (Eventually.of_forall fun s => hpt2_cr s p))
          (hrf₂.meas.2.2 p).2.1
      have hdxv₂_m : AEStronglyMeasurable (fun s => dx (v₂ s) p) (volume.restrict (Icc cf.s0 0)) :=
        aestronglyMeasurable_Icc_union hs0_lt_se.le hse_neg.le
          ((hv₂_jcI.2.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial, hp⟩).aestronglyMeasurable measurableSet_Icc)
          ((hv₂_jcJ.2.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, trivial, hp⟩).aestronglyMeasurable measurableSet_Icc)
      exact ((hF₁_src.meas p hp).sub (hF₂_src.meas p hp)).sub ((htc_m1.sub htc_m2).mul hdxv₂_m)
  have hdiff_eq := hSol_diff pt₁ pt₂ rf₁ rf₂ F₁ F₂ ΔF hpt₁ hpt₂ hrf₁ hrf₂ (Src_mono_m (Nat.sub_le m 1) hF₁_src) hF₂_src hΔF_src
    (fun s _ p hp => by
      dsimp only [ΔF]; rw [hpt1_cr s p, hpt2_cr s p]
      have hcsm : pt₁.csm s p = pt₂.csm s p := rfl
      have hR : pt₁.R s (Sol pt₂ rf₂ F₂ s) p = pt₂.R s (Sol pt₂ rf₂ F₂ s) p := rfl
      rw [hcsm, hR]; ring)
    (fun s _ p _ => by dsimp only [ΔF, lateRHS, rf₁, rf₂]; ring)
  have hsol_Δ := hSol_std pt₁ rf₁ hpt₁ hrf₁ ΔF hΔF_src
  have hv_diff_whm : WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => v₁ s p - v₂ s p) ((1 / 2 : ℝ) * ζ) := by
    have h1 := hsol_Δ.2 (lv.Q ^ C_diff * M₀ * b * ζ) hΔF_whm
    intro s hs
    have hWs_nn : 0 ≤ lv.Wstar lamf α₀ s := (hW_pos s).le
    have hcongr := HmLe_congr_E (fun p hp => (hdiff_eq s hs p hp).symm) (h1 s hs)
    have hQdiff_nn : 0 ≤ lv.Q ^ C_diff * M₀ * b := mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hM0_pos.le) hb_nn
    refine HmLe_mono_C (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (mul_nonneg hQdiff_nn hζ_nn)) hWs_nn) ?_ hcongr
    have hCm_le : lv.Q ^ Cm_j ≤ lv.Q ^ C_lin := Real.rpow_le_rpow_of_exponent_le hQ_ge1 hC_lin
    have hstep : lv.Q ^ Cm_j * (lv.Q ^ C_diff * M₀ * b * ζ) ≤ (1 / 2 : ℝ) * ζ := by
      calc lv.Q ^ Cm_j * (lv.Q ^ C_diff * M₀ * b * ζ)
          = (lv.Q ^ Cm_j * (lv.Q ^ C_diff * M₀ * b)) * ζ := by ring
        _ ≤ (lv.Q ^ C_lin * (lv.Q ^ C_diff * M₀ * b)) * ζ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm_le hQdiff_nn) hζ_nn
        _ ≤ (1 / 2 : ℝ) * ζ := mul_le_mul_of_nonneg_right hQP_diff hζ_nn
    exact mul_le_mul_of_nonneg_right hstep hWs_nn
  rw [Prod.norm_def]
  refine max_le ((contCyl_norm_le_iff (mul_nonneg (by norm_num) hζ_nn) _).2 fun τ => ?_)
    ((contCyl_norm_le_iff (mul_nonneg (by norm_num) hζ_nn) _).2 fun s => ?_)
  · change ‖Tw₁.1 τ - Tw₂.1 τ‖ ≤ (1 / 2 : ℝ) * ζ
    rw [hTw₁.1 τ, hTw₂.1 τ]
    have ht : timeI cf.s0 (lv.se lamf) τ.1 ∈ Icc cf.s0 0 := timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le τ.2
    have hhm₁ := HmLe_smul (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv₁_whm _ ht))
    rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at hhm₁
    have hhm₂ := HmLe_smul (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv₂_whm _ ht))
    rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at hhm₂
    have hhm_d := HmLe_smul (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ (hv_diff_whm _ ht)
    rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at hhm_d
    exact cylHmOfFn_norm_sub_le hN hP hb_nn hb_nn (mul_nonneg (by norm_num) hζ_nn) hhm₁ hhm₂ (HmLe_congr_E (fun p _ => by ring) hhm_d)
  · change ‖Tw₁.2 s - Tw₂.2 s‖ ≤ (1 / 2 : ℝ) * ζ
    rw [hTw₁.2 s, hTw₂.2 s]
    have hs : s.1 ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans s.2.1, s.2.2⟩
    have hhm₁ := HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv₁_whm s.1 hs))
    rw [abs_of_pos (inv_pos.2 (hW_pos s.1)), mul_left_comm, inv_mul_cancel₀ (hW_pos s.1).ne', mul_one] at hhm₁
    have hhm₂ := HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv₂_whm s.1 hs))
    rw [abs_of_pos (inv_pos.2 (hW_pos s.1)), mul_left_comm, inv_mul_cancel₀ (hW_pos s.1).ne', mul_one] at hhm₂
    have hhm_d := HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (hv_diff_whm s.1 hs)
    rw [abs_of_pos (inv_pos.2 (hW_pos s.1)), mul_left_comm, inv_mul_cancel₀ (hW_pos s.1).ne', mul_one] at hhm_d
    exact cylHmOfFn_norm_sub_le hN hP hb_nn hb_nn (mul_nonneg (by norm_num) hζ_nn) hhm₁ hhm₂ (HmLe_congr_E (fun p _ => by ring) hhm_d)

/-- Convenience wrapper around `odd_ops_of_cmLe2`: given `C^3` smallness scaled by `1 / (2 * M^3)`
with `1 ≤ M` and `0 < lam ≤ M`, `graphF`, `transportCoeff`, and `quadQ` are all odd on `P.E`. -/
lemma odd_ops_from_cm3 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {ε_odd : ℝ} (hε : 0 < ε_odd)
    (hOddOps : ∀ {N lam Bhat : ℝ} (k : Option ℝ) {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ},
      0 < N → 0 < lam → PerX N Z → CmLe P 2 (fun p => Z (lam * p.1, p.2)) ε_odd →
      CmLe P 2 (fun p => Z (lam * p.1, p.2) + f (lam * p.1, p.2)) ε_odd →
      PerX N f → ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ P.E) →
      (∀ p, Φ (-p) = -Φ p) → GraphOK P Z → GraphOK P (fun q => Z q + f q) →
      OddGraph Z → OddGraph f →
      ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        graphAZ ϱ k P lam Bhat Φ Z (-q) = -graphAZ ϱ k P lam Bhat Φ Z q ∧
        graphF ϱ k P lam Bhat Φ Z (-q) = -graphF ϱ k P lam Bhat Φ Z q ∧
        linF ϱ k P lam Bhat Φ Z f (-q) = -linF ϱ k P lam Bhat Φ Z f q ∧
        transportCoeff ϱ k P lam Bhat Φ Z f (-q) = -transportCoeff ϱ k P lam Bhat Φ Z f q ∧
        quadQ ϱ k P lam Bhat Φ Z f (-q) = -quadQ ϱ k P lam Bhat Φ Z f q)
    {N lam Bhat M : ℝ} (k : Option ℝ) {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hN : 0 < N) (hlam_pos : 0 < lam) (hM_ge1 : 1 ≤ M) (hlam_le : lam ≤ M)
    (hZ_per : PerX N Z) (hf_per : PerX N f) (hf_c1 : ContDiffOn ℝ 1 f (univ ×ˢ P.E))
    (hZ_cm3 : CmLe P 3 Z (min ε_odd (min (P.lo / 4) (1 / 4)) / (2 * M ^ 3)))
    (hf_cm3 : CmLe P 3 f (min ε_odd (min (P.lo / 4) (1 / 4)) / (2 * M ^ 3)))
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZodd : OddGraph Z) (hfodd : OddGraph f) :
    ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      graphF ϱ k P lam Bhat Φ Z (-q) = -graphF ϱ k P lam Bhat Φ Z q ∧
      transportCoeff ϱ k P lam Bhat Φ Z f (-q) = -transportCoeff ϱ k P lam Bhat Φ Z f q ∧
      quadQ ϱ k P lam Bhat Φ Z f (-q) = -quadQ ϱ k P lam Bhat Φ Z f q := by
  let εs : ℝ := min ε_odd (min (P.lo / 4) (1 / 4))
  have hεs_pos : 0 < εs := lt_min hε (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM3_ge1 : 1 ≤ M ^ 3 := one_le_pow₀ hM_ge1
  have hmax_le : max 1 |lam| ≤ M := max_le hM_ge1 (by rwa [abs_of_pos hlam_pos])
  have hpow2_le : (max 1 |lam|) ^ 2 ≤ M ^ 3 := by
    calc (max 1 |lam|) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hmax_le 2
      _ = M ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * M := mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
      _ = M ^ 3 := by ring
  have hsc_le : (max 1 |lam|) ^ 2 * (εs / (2 * M ^ 3)) ≤ εs / 2 := by
    calc (max 1 |lam|) ^ 2 * (εs / (2 * M ^ 3))
        ≤ M ^ 3 * (εs / (2 * M ^ 3)) := mul_le_mul_of_nonneg_right hpow2_le (by positivity)
      _ = εs / 2 := by field_simp [(pow_pos hM_pos 3).ne']
  have hZ2_sc : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (εs / 2) :=
    cmLe_mono_C hsc_le (cmLe_scaleX hP (cmLe_mono_order (by omega : 2 ≤ 3) hZ_cm3))
  have hf2_sc : CmLe P 2 (fun p => f (lam * p.1, p.2)) (εs / 2) :=
    cmLe_mono_C hsc_le (cmLe_scaleX hP (cmLe_mono_order (by omega : 2 ≤ 3) hf_cm3))
  have hZf2_sc : CmLe P 2 (fun p => Z (lam * p.1, p.2) + f (lam * p.1, p.2)) εs := by
    have := cmLe_add hP hZ2_sc hf2_sc; rwa [add_halves] at this
  have hdiv_le : εs / (2 * M ^ 3) ≤ εs / 2 :=
    div_le_div_of_nonneg_left hεs_pos.le (by positivity) (by linarith)
  have hZ_ok : GraphOK P Z := graphOK_of_cmLe_small' hP (m := 3) (by omega) (by positivity)
    (hdiv_le.trans (by have : εs ≤ P.lo / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith))
    (hdiv_le.trans (by have : εs ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith)) hZ_cm3
  have hZf_cm3 : CmLe P 3 (fun q => Z q + f q) εs :=
    cmLe_mono_C (by linarith) (cmLe_add hP (cmLe_mono_C hdiv_le hZ_cm3) (cmLe_mono_C hdiv_le hf_cm3))
  have hZf_ok : GraphOK P (fun q => Z q + f q) := graphOK_of_cmLe_small' hP (m := 3) (by omega) hεs_pos.le
    (by have : εs ≤ P.lo / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith [hP.lo_pos])
    (by have : εs ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith) hZf_cm3
  intro q hq
  have h := hOddOps (Bhat := Bhat) k hN hlam_pos hZ_per
    (cmLe_mono_C (by linarith [min_le_left ε_odd (min (P.lo / 4) (1 / 4))]) hZ2_sc)
    (cmLe_mono_C (min_le_left _ _) hZf2_sc) hf_per (by exact_mod_cast hf_c1) hΦ hZ_ok hZf_ok hZodd hfodd q hq
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Oddness invariance step at a single odd reference `(cf, Φ, Z, pt0)` and `w ∈ B ∩ S_odd`. -/
private lemma joined_odd_one {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ C₀ Pm_j b : ℝ} {k : Option ℝ}
    (hse_neg : lv.se lamf < 0) (hb_nn : 0 ≤ b)
    {cf : Coeffs} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert}
    {Sol : EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ}
    (hs0_lt_se : cf.s0 < lv.se lamf)
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hodd : ∀ s ∈ Icc cf.s0 0, OddGraph (Z s) ∧ ∀ p, Φ s (-p) = -Φ s p)
    {w Tw : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    (hOddFq : ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (-p) =
        -graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) p ∧
      quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s) (-p) =
        -quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s) p)
    (hpt_ok : (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩).OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hrf_ok : LateRef.OK ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)))
    (hpt_refl : EarlyPertReflSymm N S.P m (Icc cf.s0 (lv.se lamf)) (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩))
    (hrf_refl : LateRefReflSymm ϱ N S.P m (Icc (lv.se lamf) 0) ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩)
    (hF_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p))
    (hSol_std : ∀ (pt : EarlyPert) (rf : LateRef),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      ∀ F : ℝ → ℝ × ℝ → ℝ, Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
        Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) ∧
        (WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F 0 →
          WHmLe (N : ℝ) S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) 0))
    (hSol_diff0 : ∀ (pt : EarlyPert) (rf : LateRef) (F₁ F₂ : ℝ → ℝ × ℝ → ℝ),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F₁ →
      Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F₂ →
      (∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → F₁ s p = F₂ s p) →
      ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        Sol pt rf F₁ s p - Sol pt rf F₂ s p = Sol pt rf (fun _ _ => 0) s p)
    (hSol_refl : ∀ (pt : EarlyPert) (rf : LateRef) (F : ℝ → ℝ × ℝ → ℝ),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      EarlyPertReflSymm N S.P m (Icc cf.s0 (lv.se lamf)) pt →
      LateRefReflSymm ϱ N S.P m (Icc (lv.se lamf) 0) rf →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
      (∀ s ∈ Icc cf.s0 0, OddGraph (F s)) →
      ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → Sol pt rf F s (-p) = -Sol pt rf F s p)
    (hv_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)) b)
    (hTw : (∀ τ : Icc (0 : ℝ) 1, Tw.1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)
          (timeI cf.s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, Tw.2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ *
        Sol (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)
          s.1 p))) :
    (∀ τ : Icc (0 : ℝ) 1, OddGraph (cylHmRep (Tw.1 τ))) ∧
    (∀ s : Icc (lv.se lamf) 0, OddGraph (cylHmRep (Tw.2 s))) := by
  have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
  let Zm : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (Z s)
  let u := decodeWstar lv lamf α₀ cf.s0 w
  let tc : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s))
  let pt : EarlyPert := restrictEarlyPertE S.P ⟨pt0.csm, tc, pt0.R⟩
  let rf : LateRef := ⟨k, cf.lam, cf.Bhat, Φ, Zm, tc⟩
  let F : ℝ → ℝ × ℝ → ℝ := fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) p
  let v := Sol pt rf F
  have hF_odd : ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → reflFn (F s) p = F s p := by
    intro s hs p hp
    have hp_neg : (-p).2 ∈ S.P.E := mem_E_neg_iff.2 hp
    have hgf_Zm : graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (-p) =
        -graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p := by
      rw [← graphF_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q hq => maskE_eq_of_mem hq) hp_neg,
        ← graphF_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q hq => maskE_eq_of_mem hq) hp]
      exact (hOddFq s hs p hp).1
    have hdt_odd : derivWithin (fun σ => Z σ (-p)) (Icc cf.s0 0) s = -derivWithin (fun σ => Z σ p) (Icc cf.s0 0) s := by
      obtain ⟨_, _, _, hZd⟩ := c1_time_space_props hP (hs0_lt_se.trans hse_neg) hZ_c1
      have hd1 := (hZd s hs p hp).neg
      have hd2 := hd1.congr (fun σ hσ => (hodd σ hσ).1 p) ((hodd s hs).1 p)
      exact hd2.derivWithin (uniqueDiffOn_Icc (hs0_lt_se.trans hse_neg) s hs)
    have hqQ_odd := (hOddFq s hs p hp).2
    dsimp only [reflFn, F, refRes]
    rw [maskE_eq_of_mem hp_neg, maskE_eq_of_mem hp, hgf_Zm, hdt_odd, hqQ_odd]; ring
  let Fm : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (F s)
  have hFm_src : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) Fm := by
    have hF1 := Src_mono_m (Nat.sub_le m 1) hF_src
    obtain ⟨A, hA⟩ := hF1.bdd
    refine ⟨fun s hs => maskE_perX (hF1.per s hs),
      fun s hs => (hF1.cont s hs).congr fun q hq => maskE_eq_of_mem hq.2,
      fun p hp => (hF1.meas p hp).congr (Eventually.of_forall fun s => by dsimp only [Fm]; exact (maskE_eq_of_mem (f := F s) hp).symm),
      ⟨A, fun s hs => maskE_hmLe (hA s hs)⟩⟩
  have hFm_odd : ∀ s ∈ Icc cf.s0 0, OddGraph (Fm s) := fun s hs =>
    maskE_oddGraph fun p hp => by
      have h1 := hF_odd s hs p hp
      dsimp only [reflFn] at h1; linarith
  have hv_m_odd := hSol_refl pt rf Fm hpt_ok hrf_ok hpt_refl hrf_refl hFm_src hFm_odd
  have hv_odd_E : ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → v s (-p) = -v s p := by
    have hSol0 : ∀ s ∈ Icc cf.s0 0, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → Sol pt rf (fun _ _ => 0) s q = 0 := by
      intro s hs q hq
      have hstd0 := hSol_std pt rf hpt_ok hrf_ok (fun _ _ => 0) (Src_zero_fun N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀))
      have hbd0 := hstd0.2 (fun _ _ => HmLe_zero_fun _ _ _ _) s hs
      rw [zero_mul] at hbd0
      have hrep0 := sobolevRep_eq_of_continuousOn hN hP le_rfl (hstd0.1.per s hs) (hstd0.1.cont s hs)
        (HmLe_mono_m (by omega : 2 ≤ m - 1) hbd0) ⟨trivial, hq⟩
      obtain ⟨C0, _, hSob0⟩ := sobolevRep_cmLe hP 0
      have hcm0 := (hSob0 N _ 0 hN le_rfl (HmLe_mono_m (by omega : 2 ≤ m - 1) hbd0)).2 0 le_rfl q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_zero, hrep0, Real.norm_eq_abs, mul_zero] at hcm0
      exact abs_nonpos_iff.1 hcm0
    have hEq_m : ∀ s ∈ Icc cf.s0 0, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → Sol pt rf Fm s q = v s q := fun s hs q hq => by
      have hd := hSol_diff0 pt rf Fm F hpt_ok hrf_ok hFm_src hF_src
        (fun σ _ r hr => maskE_eq_of_mem hr) s hs q hq
      rw [hSol0 s hs q hq] at hd; dsimp only [v]; linarith
    intro s hs p hp
    rw [← hEq_m s hs (-p) (mem_E_neg_iff.2 hp), ← hEq_m s hs p hp]
    exact hv_m_odd s hs p hp
  have hsol_w := (hSol_std pt rf hpt_ok hrf_ok F (Src_mono_m (Nat.sub_le m 1) hF_src)).1
  refine ⟨fun τ q => ?_, fun s q => ?_⟩
  · by_cases hq : q.2 ∈ S.P.E
    · have hq_neg : (-q).2 ∈ S.P.E := mem_E_neg_iff.2 hq
      have ht : timeI cf.s0 (lv.se lamf) τ.1 ∈ Icc cf.s0 0 := timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le τ.2
      have hhm := HmLe_smul (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ht))
      rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at hhm
      have hcont_sc : ContinuousOn (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ * v (timeI cf.s0 (lv.se lamf) τ.1) p) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hsol_w.cont _ ht)
      have hrep := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun r => congrArg ((lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ * ·) (hsol_w.per _ ht r)) hcont_sc hhm
      dsimp only [v, pt, rf, F, tc, Zm, u] at hrep
      rw [hTw.1 τ, hrep ⟨trivial, hq_neg⟩, hrep ⟨trivial, hq⟩]
      dsimp only
      have h := hv_odd_E _ ht q hq; dsimp only [v, pt, rf, F, tc, Zm, u] at h; rw [h]; ring
    · have hq_neg : (-q).2 ∉ S.P.E := mt mem_E_neg_iff.1 hq
      rw [(cylHmRep_spec hN hP (by omega : 2 ≤ m - 1) _).2.2.1 (-q) hq_neg,
        (cylHmRep_spec hN hP (by omega : 2 ≤ m - 1) _).2.2.1 q hq, neg_zero]
  · by_cases hq : q.2 ∈ S.P.E
    · have hq_neg : (-q).2 ∈ S.P.E := mem_E_neg_iff.2 hq
      have hs : s.1 ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans s.2.1, s.2.2⟩
      have hhm := HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s.1 hs))
      rw [abs_of_pos (inv_pos.2 (hW_pos s.1)), mul_left_comm, inv_mul_cancel₀ (hW_pos s.1).ne', mul_one] at hhm
      have hcont_sc : ContinuousOn (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * v s.1 p) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hsol_w.cont s.1 hs)
      have hrep := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun r => congrArg ((lv.Wstar lamf α₀ s.1)⁻¹ * ·) (hsol_w.per s.1 hs r)) hcont_sc hhm
      dsimp only [v, pt, rf, F, tc, Zm, u] at hrep
      rw [hTw.2 s, hrep ⟨trivial, hq_neg⟩, hrep ⟨trivial, hq⟩]
      dsimp only
      have h := hv_odd_E s.1 hs q hq; dsimp only [v, pt, rf, F, tc, Zm, u] at h; rw [h]; ring
    · have hq_neg : (-q).2 ∉ S.P.E := mt mem_E_neg_iff.1 hq
      rw [(cylHmRep_spec hN hP (by omega : 2 ≤ m - 1) _).2.2.1 (-q) hq_neg,
        (cylHmRep_spec hN hP (by omega : 2 ≤ m - 1) _).2.2.1 q hq, neg_zero]

/-- Fixed-`w` sequential continuity step `Tendsto Tn atTop (𝓝 Tx)` for converging reference data. -/
private lemma joined_seq_cont_one {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ C₀ Pm_j Cq_e Pq_e P_tcE P_epE Λ_J ε_tcJ η_tcJ ε_lrJ A_F b M₀ : ℝ}
    {k : Option ℝ}
    (hα₀ : 0 < α₀) (hL_pos : 0 < lv.L) (hQ_ge2 : 2 ≤ lv.Q) (hlamf_pos : 0 < lamf)
    (hse_neg : lv.se lamf < 0) (hb_nn : 0 ≤ b) (hM0_eq : M₀ = exp (log lv.Q ^ 2))
    (hM0b_le_Pq : M₀ * b ≤ lv.Q ^ (-Pq_e)) (hM0b_le_PtcE : M₀ * b ≤ lv.Q ^ (-P_tcE)) (hM0b_le_tcJ : M₀ * b ≤ η_tcJ)
    (hQuadE_diff : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      S.lamC / 2 ≤ lam → lam ≤ lv.Q ^ (3000 : ℝ) → |Bhat| ≤ lv.Q ^ (2000 : ℝ) →
      PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ (lv.Q ^ (-Pq_e)) →
      PerX (N : ℝ) Z → CmLe S.P (m + 2) Z (lv.Q ^ (-Pq_e)) →
      ∀ (f g : ℝ × ℝ → ℝ) (η ζ : ℝ), 0 ≤ η → η ≤ lv.Q ^ (-Pq_e) → 0 ≤ ζ →
        HmGraph N S.P m f η → HmGraph N S.P m g η → HmLe (N : ℝ) S.P (m - 1) (fun q => f q - g q) ζ →
        HmLe (N : ℝ) S.P (m - 1) (fun q => transportCoeff ϱ k S.P lam Bhat Φ Z f q -
          transportCoeff ϱ k S.P lam Bhat Φ Z g q) (lv.Q ^ Cq_e * ζ) ∧
        HmLe (N : ℝ) S.P (m - 1) (fun q => quadQ ϱ k S.P lam Bhat Φ Z f q -
          quadQ ϱ k S.P lam Bhat Φ Z g q) (lv.Q ^ Cq_e * η * ζ))
    (hTcE_cont : ∀ {lam Bhat : ℝ → ℝ} {lamn Bhatn : ℕ → ℝ → ℝ}
      {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
      {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ},
      ContinuousOn lam (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, HmGraph N S.P m (u t) (lv.Q ^ (-P_tcE))) →
      HmContOn (N : ℝ) S.P (m - 1) (Icc (0 : ℝ) 1) u →
      (∀ t ∈ Icc (0 : ℝ) 1, S.lamC / 2 ≤ lam t ∧ lam t ≤ lv.Q ^ (3000 : ℝ) ∧ |Bhat t| ≤ lv.Q ^ (2000 : ℝ) ∧
        PerX (N : ℝ) (Φ t) ∧ FieldCmLe (m + 2) (Φ t) (lv.Q ^ (-P_tcE)) ∧
        PerX (N : ℝ) (Z t) ∧ CmLe S.P (m + 2) (Z t) (lv.Q ^ (-P_tcE))) →
      (∀ n, ∀ t ∈ Icc (0 : ℝ) 1, S.lamC / 2 ≤ lamn n t ∧ lamn n t ≤ lv.Q ^ (3000 : ℝ) ∧ |Bhatn n t| ≤ lv.Q ^ (2000 : ℝ) ∧
        PerX (N : ℝ) (Φn n t) ∧ FieldCmLe (m + 2) (Φn n t) (lv.Q ^ (-P_tcE)) ∧
        PerX (N : ℝ) (Zn n t) ∧ CmLe S.P (m + 2) (Zn n t) (lv.Q ^ (-P_tcE))) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, |lamn n t - lam t| ≤ ε ∧ |Bhatn n t - Bhat t| ≤ ε ∧
        FieldCmLe (m + 2) (fun p => Φn n t p - Φ t p) ε ∧ CmLe S.P (m + 2) (fun p => Zn n t p - Z t p) ε) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P (m - 1) (fun p =>
        transportCoeff ϱ k S.P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
        transportCoeff ϱ k S.P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) ∧
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P (m - 1) (fun p =>
        quadQ ϱ k S.P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
        quadQ ϱ k S.P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε))
    (hEpE_cont : ∀ {cf : Coeffs} {cfn : ℕ → Coeffs}
      {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
      {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
      {pt : EarlyPert} {ptn : ℕ → EarlyPert},
      cf.s0 ≤ lv.se lamf → (∀ n, (cfn n).s0 ≤ lv.se lamf) → ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)) →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      (∀ n, (ptn n).OK N S.P m (Icc (cfn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ lv.Q ^ (2000 : ℝ) ∧
        PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-P_epE)) ∧ PerX (N : ℝ) (Z s) ∧ CmLe S.P (m + 2) (Z s) (lv.Q ^ (-P_epE))) →
      (∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), S.lamC / 2 ≤ (cfn n).lam s ∧ (cfn n).lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |(cfn n).Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |(cfn n).B s| ≤ lv.Q ^ (2000 : ℝ) ∧
        PerX (N : ℝ) (Φn n s) ∧ FieldCmLe (m + 2) (Φn n s) (lv.Q ^ (-P_epE)) ∧ PerX (N : ℝ) (Zn n s) ∧ CmLe S.P (m + 2) (Zn n s) (lv.Q ^ (-P_epE))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → pt.csm s p = cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) p - (stripU S.P p.2 + cf.B s * p.2))) →
      (∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → (ptn n).csm s p = (cfn n).lam s * (graphAZ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zn n s) p - (stripU S.P p.2 + (cfn n).B s * p.2))) →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) f p = flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt.csm s p * dx f p + pt.R s f p) →
      (∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        linF ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zn n s) f p = flatL ϱ S.P ((cfn n).lam s) ((cfn n).B s) f p - (ptn n).csm s p * dx f p + (ptn n).R s f p) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
        |(cfn n).lam (timeI (cfn n).s0 (lv.se lamf) τ) - cf.lam (timeI cf.s0 (lv.se lamf) τ)| ≤ ε ∧
        |(cfn n).Bhat (timeI (cfn n).s0 (lv.se lamf) τ) - cf.Bhat (timeI cf.s0 (lv.se lamf) τ)| ≤ ε ∧
        |(cfn n).B (timeI (cfn n).s0 (lv.se lamf) τ) - cf.B (timeI cf.s0 (lv.se lamf) τ)| ≤ ε ∧
        FieldCmLe (m + 2) (fun p => Φn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Φ (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
        CmLe S.P (m + 2) (fun p => Zn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Z (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
        HmLe (N : ℝ) S.P (m - 1) (fun p => (ptn n).cr (timeI (cfn n).s0 (lv.se lamf) τ) p - pt.cr (timeI cf.s0 (lv.se lamf) τ) p) ε) →
      EarlyPertTendsto N S.P m (lv.se lamf) (fun n => (cfn n).s0) cf.s0 ptn pt)
    (hTcJ_cont : ∀ {lam Bhat : ℝ → ℝ} {lamn Bhatn : ℕ → ℝ → ℝ}
      {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
      {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ},
      (∀ t ∈ Icc (lv.se lamf) 0, HmGraph N S.P m (u t) η_tcJ) →
      HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) u →
      (∀ t ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ lam t ∧ lam t ≤ Λ_J ∧ |Bhat t| ≤ Λ_J ∧
        PerX (N : ℝ) (Φ t) ∧ FieldCmLe (m + 2) (Φ t) Λ_J ∧ PerX (N : ℝ) (Z t) ∧ CmLe S.P (m + 2) (Z t) ε_tcJ) →
      (∀ n, ∀ t ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ lamn n t ∧ lamn n t ≤ Λ_J ∧ |Bhatn n t| ≤ Λ_J ∧
        PerX (N : ℝ) (Φn n t) ∧ FieldCmLe (m + 2) (Φn n t) Λ_J ∧ PerX (N : ℝ) (Zn n t) ∧ CmLe S.P (m + 2) (Zn n t) ε_tcJ) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (lv.se lamf) 0, |lamn n t - lam t| ≤ ε ∧ |Bhatn n t - Bhat t| ≤ ε ∧
        FieldCmLe (m + 2) (fun p => Φn n t p - Φ t p) ε ∧ CmLe S.P (m + 2) (fun p => Zn n t p - Z t p) ε) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P (m - 1) (fun p =>
        transportCoeff ϱ k S.P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
        transportCoeff ϱ k S.P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) ∧
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P (m - 1) (fun p =>
        quadQ ϱ k S.P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
        quadQ ϱ k S.P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε))
    (hLrJ_cont : ∀ {rfn : ℕ → LateRef} {rf : LateRef},
      (∀ n, (rfn n).k = rf.k) → rf.k = k →
      (∀ r : LateRef, (r = rf ∨ ∃ n, r = rfn n) →
        AEStronglyMeasurable r.lam (volume.restrict (Icc (lv.se lamf) 0)) ∧
        AEStronglyMeasurable r.Bhat (volume.restrict (Icc (lv.se lamf) 0)) ∧
        (∀ p ∈ (univ : Set ℝ) ×ˢ S.P.E, AEStronglyMeasurable (fun s => r.Z s p) (volume.restrict (Icc (lv.se lamf) 0)) ∧
          AEStronglyMeasurable (fun s => r.cr s p) (volume.restrict (Icc (lv.se lamf) 0))) ∧
        (∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => r.Φ s z) (volume.restrict (Icc (lv.se lamf) 0))) ∧
        ∀ s ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ r.lam s ∧ r.lam s ≤ Λ_J ∧ |r.Bhat s| ≤ Λ_J ∧
          PerX (N : ℝ) (r.Φ s) ∧ FieldCmLe (m + 2) (r.Φ s) Λ_J ∧ PerX (N : ℝ) (r.Z s) ∧ CmLe S.P (m + 2) (r.Z s) ε_lrJ ∧
          PerX (N : ℝ) (r.cr s) ∧ ContinuousOn (r.cr s) (univ ×ˢ S.P.E) ∧ HmLe (N : ℝ) S.P (m - 1) (r.cr s) (lv.L ^ (-Pm_j))) →
      (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
        |(rfn n).lam s - rf.lam s| ≤ ε ∧ |(rfn n).Bhat s - rf.Bhat s| ≤ ε ∧
        FieldCmLe (m + 2) (fun p => (rfn n).Φ s p - rf.Φ s p) ε ∧
        CmLe S.P (m + 2) (fun p => (rfn n).Z s p - rf.Z s p) ε ∧
        HmLe (N : ℝ) S.P (m - 1) (fun p => (rfn n).cr s p - rf.cr s p) ε) →
      LateRefTendsto ϱ N S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf)) rfn rf)
    {cfn : ℕ → Coeffs} {cf : Coeffs}
    {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    {Zn : ℕ → ℝ → ℝ × ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
    {pt0n : ℕ → EarlyPert} {pt0 : EarlyPert}
    {Sol : Coeffs → EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ}
    {w : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    {Tn : ℕ → C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    {Tx : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    (hseam : w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩)
    (hw_I : ∀ τ : Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P m (cylHmRep (w.1 τ)) b)
    (hs0_lt_se : cf.s0 < lv.se lamf) (hs0n_lt_se : ∀ n, (cfn n).s0 < lv.se lamf)
    (hlam_c : ContinuousOn cf.lam (Icc cf.s0 0))
    (hcf_tend : Coeffs.Tendsto (lv.se lamf) cfn cf)
    (hres_tend : JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfn n).s0) cf.s0
      (fun n => refRes ϱ k S.P (cfn n) (Φn n) (Zn n)) (refRes ϱ k S.P cf Φ Z))
    (hZΦ_tend : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
      (∀ τ ∈ Icc (0 : ℝ) 1, CmLe S.P (m + 2) (fun p => Zn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Z (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
        FieldCmLe (m + 2) (fun p => Φn n (timeI (cfn n).s0 (lv.se lamf) τ) p - Φ (timeI cf.s0 (lv.se lamf) τ) p) ε) ∧
      ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (fun p => Zn n s p - Z s p) ε ∧
        FieldCmLe (m + 2) (fun p => Φn n s p - Φ s p) ε)
    (hdata_I_x : ∀ s ∈ Icc cf.s0 (lv.se lamf), S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |cf.B s| ≤ lv.Q ^ (2000 : ℝ) ∧
      PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-max Pq_e (max P_tcE P_epE))) ∧
      PerX (N : ℝ) (maskE S.P (Z s)) ∧ CmLe S.P (m + 2) (maskE S.P (Z s)) (lv.Q ^ (-max Pq_e (max P_tcE P_epE))))
    (hdata_I_n : ∀ n, ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), S.lamC / 2 ≤ (cfn n).lam s ∧ (cfn n).lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |(cfn n).Bhat s| ≤ lv.Q ^ (2000 : ℝ) ∧ |(cfn n).B s| ≤ lv.Q ^ (2000 : ℝ) ∧
      PerX (N : ℝ) (Φn n s) ∧ FieldCmLe (m + 2) (Φn n s) (lv.Q ^ (-max Pq_e (max P_tcE P_epE))) ∧
      PerX (N : ℝ) (maskE S.P (Zn n s)) ∧ CmLe S.P (m + 2) (maskE S.P (Zn n s)) (lv.Q ^ (-max Pq_e (max P_tcE P_epE))))
    (hdata_J_x : ∀ s ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ_J ∧ |cf.Bhat s| ≤ Λ_J ∧
      PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) Λ_J ∧ PerX (N : ℝ) (maskE S.P (Z s)) ∧ CmLe S.P (m + 2) (maskE S.P (Z s)) (min ε_tcJ ε_lrJ))
    (hdata_J_n : ∀ n, ∀ s ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ (cfn n).lam s ∧ (cfn n).lam s ≤ Λ_J ∧ |(cfn n).Bhat s| ≤ Λ_J ∧
      PerX (N : ℝ) (Φn n s) ∧ FieldCmLe (m + 2) (Φn n s) Λ_J ∧ PerX (N : ℝ) (maskE S.P (Zn n s)) ∧ CmLe S.P (m + 2) (maskE S.P (Zn n s)) (min ε_tcJ ε_lrJ))
    (hpt0_x : (∀ s p, pt0.csm s p = cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) p - (stripU S.P p.2 + cf.B s * p.2))) ∧
      (∀ s p, pt0.cr s p = 0) ∧
      pt0.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
      ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) f p = flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt0.csm s p * dx f p + pt0.R s f p)
    (hpt0_n : ∀ n, (∀ s p, (pt0n n).csm s p = (cfn n).lam s * (graphAZ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) p - (stripU S.P p.2 + (cfn n).B s * p.2))) ∧
      (∀ s p, (pt0n n).cr s p = 0) ∧
      (pt0n n).OK N S.P m (Icc (cfn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
      ∀ s ∈ Icc (cfn n).s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        linF ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) f p = flatL ϱ S.P ((cfn n).lam s) ((cfn n).B s) f p - (pt0n n).csm s p * dx f p + (pt0n n).R s f p)
    (hu_x : ∀ s ∈ Icc cf.s0 0, HmGraph N S.P m (decodeWstar lv lamf α₀ cf.s0 w s) (M₀ * b))
    (hu_n : ∀ n, ∀ s ∈ Icc (cfn n).s0 0, HmGraph N S.P m (decodeWstar lv lamf α₀ (cfn n).s0 w s) (M₀ * b))
    (hpt_x : (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩).OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hpt_n : ∀ n, (restrictEarlyPertE S.P ⟨(pt0n n).csm, fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)), (pt0n n).R⟩).OK N S.P m (Icc (cfn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hrf_x : LateRef.OK ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)))
    (hrf_n : ∀ n, LateRef.OK ⟨k, (cfn n).lam, (cfn n).Bhat, Φn n, fun s => maskE S.P (Zn n s), fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s))⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)))
    (hF_x : Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p) ∧
      WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p) A_F)
    (hF_n : ∀ n, Src N S.P (m - 1) (Icc (cfn n).s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)) p) ∧
      WHmLe (N : ℝ) S.P m (Icc (cfn n).s0 0) (lv.Wstar lamf α₀) (fun s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)) p) A_F)
    (hv_x_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol cf
      (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
      ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
      (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)) b)
    (hv_n_whm : ∀ n, WHmLe (N : ℝ) S.P m (Icc (cfn n).s0 0) (lv.Wstar lamf α₀) (Sol (cfn n)
      (restrictEarlyPertE S.P ⟨(pt0n n).csm, fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)), (pt0n n).R⟩)
      ⟨k, (cfn n).lam, (cfn n).Bhat, Φn n, fun s => maskE S.P (Zn n s), fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s))⟩
      (fun s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)) p)) b)
    (hSol_cont : ∀ (ptn : ℕ → EarlyPert) (pt : EarlyPert) (rfn : ℕ → LateRef) (rf : LateRef)
      (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ),
      (∀ n, (ptn n).OK N S.P m (Icc (cfn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j))) →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      EarlyPertTendsto N S.P m (lv.se lamf) (fun n => (cfn n).s0) cf.s0 ptn pt →
      (∀ n, (rfn n).OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j))) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      LateRefTendsto ϱ N S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf)) rfn rf →
      (∀ n, Src N S.P (m - 1) (Icc (cfn n).s0 0) (lv.Wstar lamf α₀) (Fn n) ∧ WHmLe (N : ℝ) S.P m (Icc (cfn n).s0 0) (lv.Wstar lamf α₀) (Fn n) A_F) →
      Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F → WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F A_F →
      JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfn n).s0) cf.s0 Fn F →
      JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfn n).s0) cf.s0
        (fun n => Sol (cfn n) (ptn n) (rfn n) (Fn n)) (Sol cf pt rf F))
    (hTn : ∀ n, (∀ τ : Icc (0 : ℝ) 1, (Tn n).1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI (cfn n).s0 (lv.se lamf) τ.1))⁻¹ *
        Sol (cfn n) (restrictEarlyPertE S.P ⟨(pt0n n).csm, fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)), (pt0n n).R⟩)
          ⟨k, (cfn n).lam, (cfn n).Bhat, Φn n, fun s => maskE S.P (Zn n s), fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s))⟩
          (fun s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)) p)
          (timeI (cfn n).s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, (Tn n).2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ *
        Sol (cfn n) (restrictEarlyPertE S.P ⟨(pt0n n).csm, fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)), (pt0n n).R⟩)
          ⟨k, (cfn n).lam, (cfn n).Bhat, Φn n, fun s => maskE S.P (Zn n s), fun s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s))⟩
          (fun s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (maskE S.P (Zn n s)) (decodeWstar lv lamf α₀ (cfn n).s0 w s)) p)
          s.1 p)))
    (hTx : (∀ τ : Icc (0 : ℝ) 1, Tx.1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ *
        Sol cf (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)
          (timeI cf.s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, Tx.2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ *
        Sol cf (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
          ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
          (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)
          s.1 p))) :
    Tendsto Tn atTop (𝓝 Tx) := by
  have hQ_pos : 0 < lv.Q := by linarith
  have hQ_ge1 : 1 ≤ lv.Q := by linarith
  have hM0_pos : 0 < M₀ := by rw [hM0_eq]; exact exp_pos _
  have hMb_nn : 0 ≤ M₀ * b := mul_nonneg hM0_pos.le hb_nn
  let Zm : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (Z s)
  let Zmn : ℕ → ℝ → ℝ × ℝ → ℝ := fun n s => maskE S.P (Zn n s)
  let ux := decodeWstar lv lamf α₀ cf.s0 w
  let un : ℕ → ℝ → ℝ × ℝ → ℝ := fun n => decodeWstar lv lamf α₀ (cfn n).s0 w
  let tcx : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (ux s))
  let tcn : ℕ → ℝ → ℝ × ℝ → ℝ := fun n s => maskE S.P (transportCoeff ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zmn n s) (un n s))
  let ptx : EarlyPert := restrictEarlyPertE S.P ⟨pt0.csm, tcx, pt0.R⟩
  let ptn : ℕ → EarlyPert := fun n => restrictEarlyPertE S.P ⟨(pt0n n).csm, tcn n, (pt0n n).R⟩
  let rfx : LateRef := ⟨k, cf.lam, cf.Bhat, Φ, Zm, tcx⟩
  let rfn : ℕ → LateRef := fun n => ⟨k, (cfn n).lam, (cfn n).Bhat, Φn n, Zmn n, tcn n⟩
  let Fx : ℝ → ℝ × ℝ → ℝ := fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (ux s)) p
  let Fn : ℕ → ℝ → ℝ × ℝ → ℝ := fun n s p => refRes ϱ k S.P (cfn n) (Φn n) (Zn n) s p + maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zmn n s) (un n s)) p
  have hQ_negPq : lv.Q ^ (-max Pq_e (max P_tcE P_epE)) ≤ lv.Q ^ (-Pq_e) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg (le_max_left _ _))
  have hQ_negPtcE : lv.Q ^ (-max Pq_e (max P_tcE P_epE)) ≤ lv.Q ^ (-P_tcE) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _)))
  have hQ_negPepE : lv.Q ^ (-max Pq_e (max P_tcE P_epE)) ≤ lv.Q ^ (-P_epE) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _)))
  let uFix : ℝ → ℝ × ℝ → ℝ := fun τ p => lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ) * cylHmRep (w.1 ⟨clamp01 τ, clamp01_mem _⟩) p
  have huFix_eq_all : ∀ τ ∈ Icc (0 : ℝ) 1, uFix τ = ux (timeI cf.s0 (lv.se lamf) τ) := fun τ hτ => funext fun p => by
    have h1 := decodeWstar_timeI lv lamf α₀ cf.s0 hs0_lt_se w ⟨τ, hτ⟩ p
    have hsub : (⟨clamp01 τ, clamp01_mem _⟩ : Icc (0 : ℝ) 1) = ⟨τ, hτ⟩ := Subtype.ext (clamp01_eq_self hτ)
    dsimp only [ux, uFix]; rw [h1, hsub]
  have huFix_gr : ∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N S.P m (uFix τ) (lv.Q ^ (-P_tcE)) := fun τ hτ => by
    rw [huFix_eq_all τ hτ]
    have hgr := hu_x _ (timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le hτ)
    exact ⟨hgr.per, hgr.c1, HmLe_mono_C hMb_nn hM0b_le_PtcE hgr.bound⟩
  have huFix_hc : HmContOn (N : ℝ) S.P (m - 1) (Icc (0 : ℝ) 1) uFix := by
    have h1 := hmContOn_comp_continuousOn (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      (fun τ hτ => timeI_mem_Icc hs0_lt_se.le hτ)
      (decodeWstar_hmContOn_I hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos w)
    intro τ₁ hτ₁ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := h1 τ₁ hτ₁ ε hε
    refine ⟨δ, hδ_pos, fun τ₂ hτ₂ hd => HmLe_congr_E (fun p _ => ?_) (hδ τ₂ hτ₂ hd)⟩
    rw [huFix_eq_all τ₁ hτ₁, huFix_eq_all τ₂ hτ₂]; rfl
  have hTcE_fix := hTcE_cont
    (lam := fun τ => cf.lam (timeI cf.s0 (lv.se lamf) τ)) (Bhat := fun τ => cf.Bhat (timeI cf.s0 (lv.se lamf) τ))
    (lamn := fun n τ => (cfn n).lam (timeI (cfn n).s0 (lv.se lamf) τ)) (Bhatn := fun n τ => (cfn n).Bhat (timeI (cfn n).s0 (lv.se lamf) τ))
    (Φ := fun τ => Φ (timeI cf.s0 (lv.se lamf) τ)) (Φn := fun n τ => Φn n (timeI (cfn n).s0 (lv.se lamf) τ))
    (Z := fun τ => Zm (timeI cf.s0 (lv.se lamf) τ)) (Zn := fun n τ => Zmn n (timeI (cfn n).s0 (lv.se lamf) τ))
    (u := uFix)
    (hlam_c.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn fun τ hτ => timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le hτ)
    huFix_gr huFix_hc
    (fun τ hτ => by
      have h := hdata_I_x _ (timeI_mem_Icc hs0_lt_se.le hτ)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, ⟨h.2.2.2.2.2.1.1, fun r hr z => (h.2.2.2.2.2.1.2 r hr z).trans hQ_negPtcE⟩,
        h.2.2.2.2.2.2.1, cmLe_mono_C hQ_negPtcE h.2.2.2.2.2.2.2⟩)
    (fun n τ hτ => by
      have h := hdata_I_n n _ (timeI_mem_Icc (hs0n_lt_se n).le hτ)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, ⟨h.2.2.2.2.2.1.1, fun r hr z => (h.2.2.2.2.2.1.2 r hr z).trans hQ_negPtcE⟩,
        h.2.2.2.2.2.2.1, cmLe_mono_C hQ_negPtcE h.2.2.2.2.2.2.2⟩)
    (fun ε hε => by
      obtain ⟨n₁, hn₁⟩ := hcf_tend.2 ε hε
      obtain ⟨n₂, hn₂⟩ := hZΦ_tend ε hε
      refine ⟨max n₁ n₂, fun n hn τ hτ => ?_⟩
      have h1 := (hn₁ n ((le_max_left _ _).trans hn)).1 τ hτ
      have h2 := (hn₂ n ((le_max_right _ _).trans hn)).1 τ hτ
      exact ⟨h1.1, h1.2.2, h2.2, cmLe_congr hP (fun q hq => by dsimp only [Zm, Zmn]; rw [maskE_eq_of_mem hq.2, maskE_eq_of_mem hq.2]) h2.1⟩)
  have hW_unif : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      |lv.Wstar lamf α₀ (timeI (cfn n).s0 (lv.se lamf) τ) - lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ)| ≤ ε := by
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.1 hcf_tend.1) 1 zero_lt_one
    let M_s0 : ℝ := |cf.s0| + 1 + ∑ j ∈ Finset.range n₁, |(cfn j).s0|
    have hMs0 : ∀ n, |(cfn n).s0| ≤ M_s0 := fun n => by
      by_cases hlt : n < n₁
      · have hle : |(cfn n).s0| ≤ ∑ j ∈ Finset.range n₁, |(cfn j).s0| :=
          Finset.single_le_sum (f := fun j => |(cfn j).s0|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 hlt)
        linarith [abs_nonneg cf.s0]
      · have hdist := hn₁ n (not_lt.1 hlt); rw [Real.dist_eq] at hdist
        have htri : |(cfn n).s0| ≤ |cf.s0| + |(cfn n).s0 - cf.s0| := by simpa using abs_add_le cf.s0 ((cfn n).s0 - cf.s0)
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n₁, |(cfn j).s0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    let a_lo : ℝ := min (-M_s0 - 1) (cf.s0 - 1)
    have huc := (isCompact_Icc (a := a_lo) (b := 0)).uniformContinuousOn_of_continuous (Wstar_continuous lv lamf α₀ hα₀.le hL_pos.le).continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hcf_tend.1) δ hδ_pos
    refine ⟨n₀, fun n hn τ hτ => ?_⟩
    have ht1 : timeI (cfn n).s0 (lv.se lamf) τ ∈ Icc a_lo 0 := by
      have htm := timeI_mem_Icc (hs0n_lt_se n).le hτ
      exact ⟨le_trans ((min_le_left _ _).trans (by linarith [(abs_le.1 (hMs0 n)).1])) htm.1, htm.2.trans hse_neg.le⟩
    have ht2 : timeI cf.s0 (lv.se lamf) τ ∈ Icc a_lo 0 := by
      have htm := timeI_mem_Icc hs0_lt_se.le hτ
      exact ⟨le_trans ((min_le_right _ _).trans (by linarith)) htm.1, htm.2.trans hse_neg.le⟩
    have hdist : dist (timeI (cfn n).s0 (lv.se lamf) τ) (timeI cf.s0 (lv.se lamf) τ) < δ := by
      rw [Real.dist_eq]
      have hdiff : timeI (cfn n).s0 (lv.se lamf) τ - timeI cf.s0 (lv.se lamf) τ = (1 - τ) * ((cfn n).s0 - cf.s0) := by unfold timeI; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by linarith [hτ.2])]
      have hlt := hn₀ n hn; rw [Real.dist_eq] at hlt
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])).trans_lt hlt
    exact (hδ _ ht1 _ ht2 hdist).le
  have htc_qQ_I_step : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe (N : ℝ) S.P (m - 1) (fun p => tcn n (timeI (cfn n).s0 (lv.se lamf) τ) p - tcx (timeI cf.s0 (lv.se lamf) τ) p) ε ∧
      HmLe (N : ℝ) S.P (m - 1) (fun p =>
        maskE S.P (quadQ ϱ k S.P ((cfn n).lam (timeI (cfn n).s0 (lv.se lamf) τ)) ((cfn n).Bhat (timeI (cfn n).s0 (lv.se lamf) τ))
          (Φn n (timeI (cfn n).s0 (lv.se lamf) τ)) (Zmn n (timeI (cfn n).s0 (lv.se lamf) τ)) (un n (timeI (cfn n).s0 (lv.se lamf) τ))) p -
        maskE S.P (quadQ ϱ k S.P (cf.lam (timeI cf.s0 (lv.se lamf) τ)) (cf.Bhat (timeI cf.s0 (lv.se lamf) τ))
          (Φ (timeI cf.s0 (lv.se lamf) τ)) (Zm (timeI cf.s0 (lv.se lamf) τ)) (ux (timeI cf.s0 (lv.se lamf) τ))) p) ε := by
    intro ε hε
    let C_w : ℝ := lv.Q ^ Cq_e * (1 + M₀ * b) * (b + 1)
    have hCw_pos : 0 < C_w := mul_pos (mul_pos (Real.rpow_pos_of_pos hQ_pos _) (by linarith [hMb_nn])) (by linarith [hb_nn])
    obtain ⟨n₁, hn₁⟩ := hW_unif (ε / (2 * C_w)) (by positivity)
    obtain ⟨n₂, hn₂⟩ := hTcE_fix.1 (ε / 2) (by positivity)
    obtain ⟨n₃, hn₃⟩ := hTcE_fix.2 (ε / 2) (by positivity)
    refine ⟨max n₁ (max n₂ n₃), fun n hn τ hτ => ?_⟩
    have hle1 : n₁ ≤ n := (le_max_left _ _).trans hn
    have hle2 : n₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hle3 : n₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have htnI := timeI_mem_Icc (hs0n_lt_se n).le hτ
    have htn0 := timeI_mem_Icc_zero (hs0n_lt_se n).le hse_neg.le hτ
    have ht0 := timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le hτ
    have huFix_eq := huFix_eq_all τ hτ
    have hdu : HmLe (N : ℝ) S.P (m - 1) (fun p => un n (timeI (cfn n).s0 (lv.se lamf) τ) p - uFix τ p) (ε / (2 * C_w) * b) := by
      have hdiff_eq : (fun p => un n (timeI (cfn n).s0 (lv.se lamf) τ) p - uFix τ p) =
          fun p => (lv.Wstar lamf α₀ (timeI (cfn n).s0 (lv.se lamf) τ) - lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ)) *
            cylHmRep (w.1 ⟨τ, hτ⟩) p := by
        ext p; rw [huFix_eq]; dsimp only [un, ux]
        rw [decodeWstar_timeI lv lamf α₀ (cfn n).s0 (hs0n_lt_se n) w ⟨τ, hτ⟩ p,
          decodeWstar_timeI lv lamf α₀ cf.s0 hs0_lt_se w ⟨τ, hτ⟩ p]; ring
      rw [hdiff_eq]
      exact HmLe_mono_C (mul_nonneg (abs_nonneg _) hb_nn) (mul_le_mul_of_nonneg_right (hn₁ n hle1 τ hτ) hb_nn)
        (HmLe_smul _ (HmLe_mono_m (Nat.sub_le m 1) (hw_I ⟨τ, hτ⟩)))
    have hdI := hdata_I_n n _ htnI
    have hqdiff := hQuadE_diff ((cfn n).lam _) ((cfn n).Bhat _) (Φn n _) (Zmn n _) hdI.1 hdI.2.1 hdI.2.2.1
      hdI.2.2.2.2.1 ⟨hdI.2.2.2.2.2.1.1, fun r hr z => (hdI.2.2.2.2.2.1.2 r hr z).trans hQ_negPq⟩
      hdI.2.2.2.2.2.2.1 (cmLe_mono_C hQ_negPq hdI.2.2.2.2.2.2.2)
      (un n (timeI (cfn n).s0 (lv.se lamf) τ)) (uFix τ) (M₀ * b) (ε / (2 * C_w) * b)
      hMb_nn hM0b_le_Pq (mul_nonneg (div_nonneg hε.le (by positivity)) hb_nn) (hu_n n _ htn0) (huFix_eq ▸ hu_x _ ht0) hdu
    have hbd1 : lv.Q ^ Cq_e * (ε / (2 * C_w) * b) ≤ ε / 2 := by
      have h1 : lv.Q ^ Cq_e * b ≤ C_w := by
        dsimp only [C_w]
        calc lv.Q ^ Cq_e * b = lv.Q ^ Cq_e * 1 * b := by ring
          _ ≤ lv.Q ^ Cq_e * (1 + M₀ * b) * (b + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hMb_nn]) (Real.rpow_pos_of_pos hQ_pos _).le)
                (by linarith) hb_nn (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (by linarith [hMb_nn]))
      calc lv.Q ^ Cq_e * (ε / (2 * C_w) * b) = (lv.Q ^ Cq_e * b) * (ε / (2 * C_w)) := by ring
        _ ≤ C_w * (ε / (2 * C_w)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp [hCw_pos.ne']
    have hbd2 : lv.Q ^ Cq_e * (M₀ * b) * (ε / (2 * C_w) * b) ≤ ε / 2 := by
      have h1 : lv.Q ^ Cq_e * (M₀ * b) * b ≤ C_w := by
        dsimp only [C_w]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hQ_pos _).le)
          (by linarith) hb_nn (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (by linarith [hMb_nn]))
      calc lv.Q ^ Cq_e * (M₀ * b) * (ε / (2 * C_w) * b) = (lv.Q ^ Cq_e * (M₀ * b) * b) * (ε / (2 * C_w)) := by ring
        _ ≤ C_w * (ε / (2 * C_w)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 2 := by field_simp [hCw_pos.ne']
    have htc_sum := HmLe_add (by positivity) (by positivity)
      (HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (mul_nonneg (by positivity) hb_nn)) hbd1 hqdiff.1) (hn₂ n hle2 τ hτ)
    have hq_sum := HmLe_add (by positivity) (by positivity)
      (HmLe_mono_C (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hMb_nn) (mul_nonneg (by positivity) hb_nn)) hbd2 hqdiff.2) (hn₃ n hle3 τ hτ)
    rw [add_halves] at htc_sum hq_sum
    exact ⟨HmLe_congr_E (fun p hp => by dsimp only [tcn, tcx]; rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp, huFix_eq]; ring) htc_sum,
      HmLe_congr_E (fun p hp => by rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp, huFix_eq]; ring) hq_sum⟩
  have hpt0_tend := hEpE_cont (cf := cf) (cfn := cfn) (Φ := Φ) (Φn := Φn) (Z := Zm) (Zn := Zmn) (pt := pt0) (ptn := pt0n)
    hs0_lt_se.le (fun n => (hs0n_lt_se n).le) (hlam_c.mono (Icc_subset_Icc_right hse_neg.le)) hpt0_x.2.2.1 (fun n => (hpt0_n n).2.2.1)
    (fun s hs => by
      have h := hdata_I_x s hs
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        ⟨h.2.2.2.2.2.1.1, fun r hr z => (h.2.2.2.2.2.1.2 r hr z).trans hQ_negPepE⟩,
        h.2.2.2.2.2.2.1, cmLe_mono_C hQ_negPepE h.2.2.2.2.2.2.2⟩)
    (fun n s hs => by
      have h := hdata_I_n n s hs
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        ⟨h.2.2.2.2.2.1.1, fun r hr z => (h.2.2.2.2.2.1.2 r hr z).trans hQ_negPepE⟩,
        h.2.2.2.2.2.2.1, cmLe_mono_C hQ_negPepE h.2.2.2.2.2.2.2⟩)
    (fun s _ p _ => hpt0_x.1 s p) (fun n s _ p _ => (hpt0_n n).1 s p) hpt0_x.2.2.2 (fun n => (hpt0_n n).2.2.2)
    (fun ε hε => by
      obtain ⟨n₁, hn₁⟩ := hcf_tend.2 ε hε
      obtain ⟨n₂, hn₂⟩ := hZΦ_tend ε hε
      refine ⟨max n₁ n₂, fun n hn τ hτ => ?_⟩
      have h1 := (hn₁ n ((le_max_left _ _).trans hn)).1 τ hτ
      have h2 := (hn₂ n ((le_max_right _ _).trans hn)).1 τ hτ
      exact ⟨h1.1, h1.2.2, h1.2.1, h2.2,
        cmLe_congr hP (fun q hq => by dsimp only [Zm, Zmn]; rw [maskE_eq_of_mem hq.2, maskE_eq_of_mem hq.2]) h2.1,
        HmLe_congr_E (fun p _ => by rw [(hpt0_n n).2.1, hpt0_x.2.1, sub_self]) (HmLe_zero_fun _ _ _ _)⟩)
  have hpt_tend : EarlyPertTendsto N S.P m (lv.se lamf) (fun n => (cfn n).s0) cf.s0 ptn ptx := by
    refine ⟨fun ε hε => ?_, hpt0_tend.2⟩
    obtain ⟨n₁, hn₁⟩ := hpt0_tend.1 ε hε
    obtain ⟨n₂, hn₂⟩ := htc_qQ_I_step ε hε
    refine ⟨max n₁ n₂, fun n hn τ hτ => ⟨?_, ?_⟩⟩
    · exact cmLe_congr hP (fun q hq => by dsimp only [ptn, ptx, restrictEarlyPertE]; simp only [hq.2, ↓reduceIte])
        (hn₁ n ((le_max_left _ _).trans hn) τ hτ).1
    · exact HmLe_congr_E (fun q hq => by dsimp only [ptn, ptx, restrictEarlyPertE]; simp only [hq, ↓reduceIte])
        (hn₂ n ((le_max_right _ _).trans hn) τ hτ).1
  have huJ_eq_n : ∀ n, ∀ s ∈ Icc (lv.se lamf) 0, un n s = ux s := fun n s hs => funext fun p => by
    dsimp only [un, ux]
    rw [decodeWstar_Icc_J lv lamf α₀ (cfn n).s0 (hs0n_lt_se n) hse_neg.le w hseam ⟨s, hs⟩ p,
      decodeWstar_Icc_J lv lamf α₀ cf.s0 hs0_lt_se hse_neg.le w hseam ⟨s, hs⟩ p]
  have hTcJ_tend := hTcJ_cont (lam := cf.lam) (Bhat := cf.Bhat) (lamn := fun n => (cfn n).lam) (Bhatn := fun n => (cfn n).Bhat)
    (Φ := Φ) (Φn := Φn) (Z := Zm) (Zn := Zmn) (u := ux)
    (fun s hs => let hgr := hu_x s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩; ⟨hgr.per, hgr.c1, HmLe_mono_C hMb_nn hM0b_le_tcJ hgr.bound⟩)
    (decodeWstar_hmContOn_J hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos hs0_lt_se hse_neg.le w hseam)
    (fun s hs => by obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdata_J_x s hs; exact ⟨a1, a2, a3, a4, a5, a6, cmLe_mono_C (min_le_left _ _) a7⟩)
    (fun n s hs => by obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdata_J_n n s hs; exact ⟨a1, a2, a3, a4, a5, a6, cmLe_mono_C (min_le_left _ _) a7⟩)
    (fun ε hε => by
      obtain ⟨n₁, hn₁⟩ := hcf_tend.2 ε hε
      obtain ⟨n₂, hn₂⟩ := hZΦ_tend ε hε
      refine ⟨max n₁ n₂, fun n hn s hs => ?_⟩
      have h1 := (hn₁ n ((le_max_left _ _).trans hn)).2 s hs
      have h2 := (hn₂ n ((le_max_right _ _).trans hn)).2 s hs
      exact ⟨h1.1, h1.2.2, h2.2, cmLe_congr hP (fun q hq => by dsimp only [Zm, Zmn]; rw [maskE_eq_of_mem hq.2, maskE_eq_of_mem hq.2]) h2.1⟩)
  have hrf_tend : LateRefTendsto ϱ N S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf)) rfn rfx := by
    refine hLrJ_cont (fun _ => rfl) rfl ?_ ?_
    · rintro r (rfl | ⟨n, rfl⟩)
      · refine ⟨hrf_x.meas.1, hrf_x.meas.2.1, fun p _ => ⟨(hrf_x.meas.2.2 p).1, (hrf_x.meas.2.2 p).2.1⟩,
          fun p => (hrf_x.meas.2.2 p).2.2, fun s hs => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdata_J_x s hs
        exact ⟨a1, a2, a3, a4, a5, a6, cmLe_mono_C (min_le_right _ _) a7,
          (hrf_x.cr_bd s hs).per, (hrf_x.cr_bd s hs).c1.continuousOn, HmLe_mono_m (Nat.sub_le m 1) (hrf_x.cr_bd s hs).bound⟩
      · refine ⟨(hrf_n n).meas.1, (hrf_n n).meas.2.1, fun p _ => ⟨((hrf_n n).meas.2.2 p).1, ((hrf_n n).meas.2.2 p).2.1⟩,
          fun p => ((hrf_n n).meas.2.2 p).2.2, fun s hs => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hdata_J_n n s hs
        exact ⟨a1, a2, a3, a4, a5, a6, cmLe_mono_C (min_le_right _ _) a7,
          ((hrf_n n).cr_bd s hs).per, ((hrf_n n).cr_bd s hs).c1.continuousOn, HmLe_mono_m (Nat.sub_le m 1) ((hrf_n n).cr_bd s hs).bound⟩
    · intro ε hε
      obtain ⟨n₁, hn₁⟩ := hcf_tend.2 ε hε
      obtain ⟨n₂, hn₂⟩ := hZΦ_tend ε hε
      obtain ⟨n₃, hn₃⟩ := hTcJ_tend.1 ε hε
      refine ⟨max n₁ (max n₂ n₃), fun n hn s hs => ?_⟩
      have h1 := (hn₁ n ((le_max_left _ _).trans hn)).2 s hs
      have h2 := (hn₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)).2 s hs
      have h3 := hn₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) s hs
      exact ⟨h1.1, h1.2.2, h2.2,
        cmLe_congr hP (fun q hq => by dsimp only [rfn, rfx, Zmn, Zm]; rw [maskE_eq_of_mem hq.2, maskE_eq_of_mem hq.2]) h2.1,
        HmLe_congr_E (fun q hq => by dsimp only [rfn, rfx, tcn, tcx]; rw [maskE_eq_of_mem hq, maskE_eq_of_mem hq, huJ_eq_n n s hs]) h3⟩
  have hF_tend : JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfn n).s0) cf.s0 Fn Fx := by
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hres_tend (ε / 2) (by positivity)
    obtain ⟨n₂, hn₂⟩ := htc_qQ_I_step (ε / 2) (by positivity)
    obtain ⟨n₃, hn₃⟩ := hTcJ_tend.2 (ε / 2) (by positivity)
    refine ⟨max n₁ (max n₂ n₃), fun n hn => ⟨fun τ hτ => ?_, fun s hs => ?_⟩⟩
    · have h1 := (hn₁ n ((le_max_left _ _).trans hn)).1 τ hτ
      have h2 := (hn₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) τ hτ).2
      have hsum := HmLe_add (by positivity) (by positivity) h1 h2
      rw [add_halves] at hsum
      exact HmLe_congr_E (fun p _ => by dsimp only [Fn, Fx]; ring) hsum
    · have h1 := (hn₁ n ((le_max_left _ _).trans hn)).2 s hs
      have h2 := hn₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) s hs
      have h2m : HmLe (N : ℝ) S.P (m - 1) (fun p =>
          maskE S.P (quadQ ϱ k S.P ((cfn n).lam s) ((cfn n).Bhat s) (Φn n s) (Zmn n s) (un n s)) p -
          maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (ux s)) p) (ε / 2) :=
        HmLe_congr_E (fun p hp => by rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp, huJ_eq_n n s hs]) h2
      have hsum := HmLe_add (by positivity) (by positivity) h1 h2m
      rw [add_halves] at hsum
      exact HmLe_congr_E (fun p _ => by dsimp only [Fn, Fx]; ring) hsum
  have hv_jt := hSol_cont ptn ptx rfn rfx Fn Fx hpt_n hpt_x hpt_tend hrf_n hrf_x hrf_tend hF_n hF_x.1 hF_x.2 hF_tend
  exact contCyl_Wstar_tendsto_of_joinedTendsto hN hP lv lamf α₀ hα₀.le hL_pos hlamf_pos
    (fun n => (hs0n_lt_se n).le) hs0_lt_se.le hcf_tend.1 hb_nn
    (fun n => WHmLe_mono_m (Nat.sub_le m 1) (hv_n_whm n)) (WHmLe_mono_m (Nat.sub_le m 1) hv_x_whm) hv_jt
    (fun n => (hTn n).1) (fun n => (hTn n).2) hTx.1 hTx.2

/-- Single-slice ball properties (`u`, `pt`, `rf`, `F`, and `v = Sol pt rf F`) for `w ∈ B`. -/
private lemma joined_ball_props_one {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ C₀ Pm_j Cm_j C_lin C_nl P_e P_t Cq_e Pq_e Λ_J C_qb ε_qb ε_sp ε_tcM ε_mqE ε_mqJ ε_mcJ ε_azJ C_sob3 d₀ b M₀ : ℝ}
    {k : Option ℝ}
    (hα₀ : 0 < α₀) (hL_ge1 : 1 ≤ lv.L) (hQ_ge2 : 2 ≤ lv.Q) (hlamf_pos : 0 < lamf)
    (hse_neg : lv.se lamf < 0) (hlamC : 0 < S.lamC) (hd0_nn : 0 ≤ d₀) (hb_nn : 0 ≤ b)
    (hM0_eq : M₀ = exp (log lv.Q ^ 2)) (hΛJ_ge1 : 1 ≤ Λ_J)
    (hC_lin : Cm_j ≤ C_lin) (hC_nl_eq : C_nl = max Cq_e 0 + 1)
    (hPe_ge : Pm_j ≤ P_e) (hPt_ge : Pm_j ≤ P_t)
    (hQ_ge_Cqb : |C_qb| ≤ lv.Q) (hQP_e : lv.Q ^ C_nl * M₀ * b ≤ lv.Q ^ (-P_e))
    (hQP_t : lv.Q ^ C_nl * M₀ * b ≤ lv.L ^ (-P_t))
    (hQP_self : lv.Q ^ C_lin * (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) ≤ b)
    (hM0b_le_Pq : M₀ * b ≤ lv.Q ^ (-Pq_e)) (hM0b_qb : M₀ * b ≤ ε_qb)
    (hM0b_spJ : C_sob3 * (M₀ * b) ≤ ε_sp / (2 * Λ_J ^ 3))
    (hM0b_tcMJ : C_sob3 * (M₀ * b) ≤ ε_tcM / (2 * Λ_J ^ 3))
    (hM0b_mqJ : C_sob3 * (M₀ * b) ≤ ε_mqJ)
    (hu_E_sp : C_sob3 * (M₀ * b) ≤ ε_sp / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3))
    (hu_E_tcM : C_sob3 * (M₀ * b) ≤ ε_tcM / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3))
    (hu_E_mqE : C_sob3 * (M₀ * b) ≤ ε_mqE / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3))
    (hSob3 : ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → HmLe (N : ℝ) S.P 5 f A → CmLe S.P 3 (sobolevRep N S.P f) (C_sob3 * A))
    (hQuadE_bd : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      S.lamC / 2 ≤ lam → lam ≤ lv.Q ^ (3000 : ℝ) → |Bhat| ≤ lv.Q ^ (2000 : ℝ) →
      PerX (N : ℝ) Φ → FieldCmLe (m + 2) Φ (lv.Q ^ (-Pq_e)) →
      PerX (N : ℝ) Z → CmLe S.P (m + 2) Z (lv.Q ^ (-Pq_e)) →
      ∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ lv.Q ^ (-Pq_e) → HmGraph N S.P m f η →
        HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P lam Bhat Φ Z f) (lv.Q ^ Cq_e * η) ∧
        HmLe (N : ℝ) S.P m (quadQ ϱ k S.P lam Bhat Φ Z f) (lv.Q ^ Cq_e * η ^ 2))
    (hQuadJ_bd : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      RefOK S.P m Λ_J ε_qb N lam Bhat Φ Z →
      ∀ (f : ℝ × ℝ → ℝ) (η : ℝ), 0 ≤ η → η ≤ ε_qb → HmGraph N S.P m f η →
        HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P lam Bhat Φ Z f) (C_qb * η) ∧
        HmLe (N : ℝ) S.P m (quadQ ϱ k S.P lam Bhat Φ Z f) (C_qb * η ^ 2))
    (hSpCont : ∀ {lam Bhat M : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ},
      0 < lam → 1 ≤ M → lam ≤ M → ContDiff ℝ (2 : ℕ) Φ → PerX (N : ℝ) Z → PerX (N : ℝ) u →
      CmLe S.P 3 Z (ε_sp / (2 * M ^ 3)) → ContDiffOn ℝ 1 u (univ ×ˢ S.P.E) →
      CmLe S.P 3 u (ε_sp / (2 * M ^ 3)) → ContDiffOn ℝ 1 (graphAZ ϱ k S.P lam Bhat Φ Z) (univ ×ˢ S.P.E) →
      ContinuousOn (transportCoeff ϱ k S.P lam Bhat Φ Z u) (univ ×ˢ S.P.E) ∧
      ContinuousOn (quadQ ϱ k S.P lam Bhat Φ Z u) (univ ×ˢ S.P.E))
    (hAzJ : ∀ {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ},
      Λ_J⁻¹ ≤ lam → lam ≤ Λ_J → |Bhat| ≤ Λ_J → PerX (N : ℝ) Z → CmLe S.P (m + 2) Z ε_azJ → FieldCmLe (m + 2) Φ Λ_J →
      ContDiffOn ℝ (m : ℕ) (fun q => lam * graphAZ ϱ k S.P lam Bhat Φ Z q) (univ ×ˢ S.P.E))
    (hTcM : ∀ {a b_t lam_lo M_hi A_u : ℝ} {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
      0 < lam_lo → 1 ≤ M_hi → 0 ≤ A_u →
      ContinuousOn lam (Icc a b_t) → ContinuousOn Bhat (Icc a b_t) →
      (∀ s ∈ Icc a b_t, lam_lo ≤ lam s ∧ lam s ≤ M_hi) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Φ q.1 q.2) (Icc a b_t ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Z q.1 q.2) (Icc a b_t ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ Icc a b_t, CmLe S.P 3 (Z s) (ε_tcM / (2 * M_hi ^ 3))) →
      (∀ s ∈ Icc a b_t, HmGraph N S.P m (u s) A_u ∧ CmLe S.P 3 (u s) (ε_tcM / (2 * M_hi ^ 3))) →
      HmContOn (N : ℝ) S.P (m - 1) (Icc a b_t) u →
      ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => transportCoeff ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (volume.restrict (Icc a b_t)))
    (hMqE : ∀ {a b_t lam_lo M_hi δ_pt A_u : ℝ} {lam Bhat B : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
      {Z u : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert},
      a ≤ b_t → 0 < lam_lo → 1 ≤ M_hi → 0 ≤ δ_pt → 0 ≤ A_u →
      ContinuousOn lam (Icc a b_t) → ContinuousOn Bhat (Icc a b_t) → ContinuousOn B (Icc a b_t) →
      (∀ s ∈ Icc a b_t, lam_lo ≤ lam s ∧ lam s ≤ M_hi) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Φ q.1 q.2) (Icc a b_t ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Z q.1 q.2) (Icc a b_t ×ˢ (univ ×ˢ S.P.E)) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dx (Z q.1) q.2) (Icc a b_t ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ Icc a b_t, CmLe S.P 3 (Z s) (ε_mqE / (2 * M_hi ^ 3))) →
      (∀ s ∈ Icc a b_t, HmGraph N S.P m (u s) A_u ∧ CmLe S.P 3 (u s) (ε_mqE / (2 * M_hi ^ 3))) →
      HmContOn (N : ℝ) S.P (m - 1) (Icc a b_t) u →
      pt0.OK N S.P m (Icc a b_t) δ_pt →
      (∀ s ∈ Icc a b_t, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        linF ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) f p = flatL ϱ S.P (lam s) (B s) f p - pt0.csm s p * dx f p + pt0.R s f p) →
      ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => quadQ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (volume.restrict (Icc a b_t)))
    (hMqJ : ∀ {se A_u : ℝ} {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
      se ≤ 0 → 0 ≤ A_u →
      ContinuousOn lam (Icc se 0) → ContinuousOn Bhat (Icc se 0) →
      (∀ s ∈ Icc se 0, Λ_J⁻¹ ≤ lam s ∧ lam s ≤ Λ_J ∧ |Bhat s| ≤ Λ_J ∧
        PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) Λ_J ∧ PerX (N : ℝ) (Z s) ∧ CmLe S.P (m + 2) (Z s) ε_mqJ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Φ q.1 q.2) (Icc se 0 ×ˢ univ) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => Z q.1 q.2) (Icc se 0 ×ˢ (univ ×ˢ S.P.E)) →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) => dx (Z q.1) q.2) (Icc se 0 ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ Icc se 0, HmGraph N S.P m (u s) A_u ∧ CmLe S.P 3 (u s) ε_mqJ) →
      HmContOn (N : ℝ) S.P (m - 1) (Icc se 0) u →
      ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => quadQ ϱ k S.P (lam s) (Bhat s) (Φ s) (Z s) (u s) p) (volume.restrict (Icc se 0)))
    (hMcJ : ∀ {se M_cr M_g M_F : ℝ} {rf : LateRef} {F g : ℝ → ℝ × ℝ → ℝ},
      rf.k = k → se ≤ 0 → 0 ≤ M_cr → 0 ≤ M_g → 0 ≤ M_F →
      (∀ s ∈ Icc se 0, Λ_J⁻¹ ≤ rf.lam s ∧ rf.lam s ≤ Λ_J ∧ |rf.Bhat s| ≤ Λ_J ∧
        PerX (N : ℝ) (rf.Φ s) ∧ FieldCmLe (m + 2) (rf.Φ s) Λ_J ∧ PerX (N : ℝ) (rf.Z s) ∧ CmLe S.P (m + 2) (rf.Z s) ε_mcJ ∧
        PerX (N : ℝ) (rf.cr s) ∧ ContinuousOn (rf.cr s) (univ ×ˢ S.P.E) ∧ HmLe (N : ℝ) S.P (m - 1) (rf.cr s) M_cr) →
      (∀ s ∈ Icc se 0, PerX (N : ℝ) (F s) ∧ ContinuousOn (F s) (univ ×ˢ S.P.E) ∧ HmLe (N : ℝ) S.P (m - 1) (F s) M_F) →
      (∀ s ∈ Icc se 0, PerX (N : ℝ) (g s) ∧ ContinuousOn (g s) (univ ×ˢ S.P.E) ∧ HmLe (N : ℝ) S.P m (g s) M_g) →
      MildSol S.P (Icc se 0) (lateRHS ϱ S.P rf F) g →
      HmContOn (N : ℝ) S.P (m - 1) (Icc se 0) g)
    {cf : Coeffs} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert}
    {Sol : EarlyPert → LateRef → (ℝ → ℝ × ℝ → ℝ) → ℝ → ℝ × ℝ → ℝ}
    (hs0_lt_se : cf.s0 < lv.se lamf)
    (hlam_c : ContinuousOn cf.lam (Icc cf.s0 0))
    (hBhat_c : ContinuousOn cf.Bhat (Icc cf.s0 0))
    (hB_c : ContinuousOn cf.B (Icc cf.s0 0))
    (hlam_B_all : ∀ s ∈ Icc cf.s0 0, S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) ∧ |cf.B s| ≤ lv.Q ^ (2000 : ℝ) ∧ |cf.Bhat s| ≤ lv.Q ^ (2000 : ℝ))
    (hΦZ_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) (lv.Q ^ (-Pq_e)) ∧
      PerX (N : ℝ) (maskE S.P (Z s)) ∧ CmLe S.P (m + 2) (maskE S.P (Z s)) (lv.Q ^ (-Pq_e)) ∧
      CmLe S.P 3 (maskE S.P (Z s)) (min (min ε_sp ε_tcM) ε_mqE / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3)))
    (hJ_all : ∀ s ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ_J ∧ |cf.Bhat s| ≤ Λ_J ∧
      PerX (N : ℝ) (Φ s) ∧ FieldCmLe (m + 2) (Φ s) Λ_J ∧ PerX (N : ℝ) (maskE S.P (Z s)) ∧
      CmLe S.P (m + 2) (maskE S.P (Z s)) (min (min ε_qb ε_azJ) (min (min ε_mqJ ε_mcJ) (min ε_sp ε_tcM / (2 * Λ_J ^ 3)))))
    (hLate : LateRef.OK ⟨k, cf.lam, cf.Bhat, Φ, Z, fun _ _ => 0⟩ N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ 0)
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hΦ_cont0 : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2))
    (hres_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (refRes ϱ k S.P cf Φ Z))
    (hres_bd : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (refRes ϱ k S.P cf Φ Z) d₀)
    (hpt0_csm : ∀ s p, pt0.csm s p = cf.lam s * (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) p - (stripU S.P p.2 + cf.B s * p.2)))
    (hpt0_ok : pt0.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)))
    (hpt0_lin : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) f p = flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt0.csm s p * dx f p + pt0.R s f p)
    (hSol_std : ∀ (pt : EarlyPert) (rf : LateRef),
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) →
      rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) →
      ∀ F : ℝ → ℝ × ℝ → ℝ, Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) F →
        Src N S.P (m - 1) (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) ∧
        MildSol S.P (Icc cf.s0 (lv.se lamf)) (earlyRHS ϱ S.P cf pt F) (Sol pt rf F) ∧
        MildSol S.P (Icc (lv.se lamf) 0) (lateRHS ϱ S.P rf F) (Sol pt rf F) ∧
        ∀ A : ℝ, WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F A →
          WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) (Sol pt rf F) (lv.Q ^ Cm_j * A))
    {w : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    (hseam : w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩)
    (hw_I : ∀ τ : Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P m (cylHmRep (w.1 τ)) b)
    (hw_J : ∀ s : Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P m (cylHmRep (w.2 s)) b) :
    let Zm : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (Z s)
    let u := decodeWstar lv lamf α₀ cf.s0 w
    let tc : ℝ → ℝ × ℝ → ℝ := fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s))
    let pt : EarlyPert := restrictEarlyPertE S.P ⟨pt0.csm, tc, pt0.R⟩
    let rf : LateRef := ⟨k, cf.lam, cf.Bhat, Φ, Zm, tc⟩
    let F : ℝ → ℝ × ℝ → ℝ := fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) p
    let v := Sol pt rf F
    (∀ s ∈ Icc cf.s0 0, HmGraph N S.P m (u s) (lv.Wstar lamf α₀ s * b) ∧ HmGraph N S.P m (u s) (M₀ * b) ∧ CmLe S.P 3 (u s) (C_sob3 * (M₀ * b))) ∧
    pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
    rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) ∧
    Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F ∧
    WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) ∧
    WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) v b ∧
    HmContOn (N : ℝ) S.P (m - 1) (Icc cf.s0 (lv.se lamf)) v ∧
    HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) v := by
  intro Zm u tc pt rf F v
  have hL_pos : 0 < lv.L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hQ_ge1 : 1 ≤ lv.Q := by linarith
  have hQ_pos : 0 < lv.Q := by linarith
  have hM0_pos : 0 < M₀ := by rw [hM0_eq]; exact exp_pos _
  have hMb_nn : 0 ≤ M₀ * b := mul_nonneg hM0_pos.le hb_nn
  have hΛJ_pos : 0 < Λ_J := lt_of_lt_of_le zero_lt_one hΛJ_ge1
  have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
  have hW_le_M0 : ∀ s ∈ Icc cf.s0 0, lv.Wstar lamf α₀ s ≤ M₀ := fun s hs => by
    rw [hM0_eq]; exact Wstar_le_exp_logQ_sq lv lamf α₀ s hα₀.le hL_pos hlamf_pos hs.2
  have hu_slice : ∀ s ∈ Icc cf.s0 0,
      HmGraph N S.P m (u s) (lv.Wstar lamf α₀ s * b) ∧ HmGraph N S.P m (u s) (M₀ * b) ∧ CmLe S.P 3 (u s) (C_sob3 * (M₀ * b)) := by
    intro s hs
    have hrep_slice : ∃ c : CylHmSub N S.P (m - 1), (u s = fun p => lv.Wstar lamf α₀ s * cylHmRep c p) ∧ HmLe (N : ℝ) S.P m (cylHmRep c) b := by
      by_cases hle : s ≤ lv.se lamf
      · exact ⟨w.1 ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩,
          funext fun p => decodeWstar_Icc_I lv lamf α₀ cf.s0 w ⟨hs.1, hle⟩ p, hw_I _⟩
      · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
        exact ⟨w.2 ⟨s, hsJ⟩, funext fun p => decodeWstar_Icc_J lv lamf α₀ cf.s0 hs0_lt_se hse_neg.le w hseam ⟨s, hsJ⟩ p, hw_J ⟨s, hsJ⟩⟩
    obtain ⟨c, hc_eq, hc_hm⟩ := hrep_slice
    have hc_sp := cylHmRep_spec hN hP (by omega : 2 ≤ m - 1) c
    have hu_per : PerX (N : ℝ) (u s) := fun q => by rw [hc_eq]; dsimp only; rw [hc_sp.1 q]
    have hu_cont : ContinuousOn (u s) (univ ×ˢ S.P.E) := by rw [hc_eq]; exact continuousOn_const.mul hc_sp.2.1
    have hu_hm : HmLe (N : ℝ) S.P m (u s) (lv.Wstar lamf α₀ s * b) := by
      rw [hc_eq]; simpa only [abs_of_pos (hW_pos s)] using HmLe_smul (lv.Wstar lamf α₀ s) hc_hm
    have hu_hmM : HmLe (N : ℝ) S.P m (u s) (M₀ * b) :=
      HmLe_mono_C (mul_nonneg (hW_pos s).le hb_nn) (mul_le_mul_of_nonneg_right (hW_le_M0 s hs) hb_nn) hu_hm
    have hu_cm3 : CmLe S.P 3 (u s) (C_sob3 * (M₀ * b)) :=
      cmLe_congr hP (sobolevRep_eq_of_continuousOn hN hP hMb_nn hu_per hu_cont (HmLe_mono_m (by omega : 2 ≤ m) hu_hmM))
        (hSob3 (u s) (M₀ * b) hMb_nn (HmLe_mono_m (by omega : 5 ≤ m) hu_hmM))
    have hu_c1 : ContDiffOn ℝ 1 (u s) (univ ×ˢ S.P.E) := hu_cm3.1.of_le (by exact_mod_cast (by omega : 1 ≤ 3))
    exact ⟨⟨hu_per, hu_c1, hu_hm⟩, ⟨hu_per, hu_c1, hu_hmM⟩, hu_cm3⟩
  have hu_hcI : HmContOn (N : ℝ) S.P (m - 1) (Icc cf.s0 (lv.se lamf)) u :=
    decodeWstar_hmContOn_I hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos w
  have hu_hcJ : HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) u :=
    decodeWstar_hmContOn_J hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos hs0_lt_se hse_neg.le w hseam
  have htc_qQ_I : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b)) ∧
      HmLe (N : ℝ) S.P m (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b) ^ 2) := by
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_neg.le⟩
    have hlam_s := hlam_B_all s hs00
    have hη_le : lv.Wstar lamf α₀ s * b ≤ lv.Q ^ (-Pq_e) := (mul_le_mul_of_nonneg_right (hW_le_M0 s hs00) hb_nn).trans hM0b_le_Pq
    have hq := hQuadE_bd (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) hlam_s.1 hlam_s.2.1 hlam_s.2.2.2
      (hΦZ_I s hs).1 (hΦZ_I s hs).2.1 (hΦZ_I s hs).2.2.1 (hΦZ_I s hs).2.2.2.1
      (u s) (lv.Wstar lamf α₀ s * b) (mul_nonneg (hW_pos s).le hb_nn) hη_le (hu_slice s hs00).1
    have hC_le : lv.Q ^ Cq_e ≤ lv.Q ^ C_nl := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by rw [hC_nl_eq]; linarith [le_max_left Cq_e 0])
    exact ⟨HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (mul_nonneg (hW_pos s).le hb_nn))
        (mul_le_mul_of_nonneg_right hC_le (mul_nonneg (hW_pos s).le hb_nn)) hq.1,
      HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) hq.2⟩
  have htc_qQ_J : ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b)) ∧
      HmLe (N : ℝ) S.P m (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b) ^ 2) := by
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
    obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, hZmc⟩ := hJ_all s hs
    have href : RefOK S.P m Λ_J ε_qb N (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) :=
      ⟨hlo, hhi, hBh, hΦc, hΦp, hZmp, cmLe_mono_C (min_le_of_left_le (min_le_left _ _)) hZmc⟩
    have hη_le : lv.Wstar lamf α₀ s * b ≤ ε_qb := (mul_le_mul_of_nonneg_right (hW_le_M0 s hs00) hb_nn).trans hM0b_qb
    have hq := hQuadJ_bd (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) href (u s) (lv.Wstar lamf α₀ s * b) (mul_nonneg (hW_pos s).le hb_nn) hη_le (hu_slice s hs00).1
    have hC_le : |C_qb| ≤ lv.Q ^ C_nl := by
      calc |C_qb| ≤ lv.Q := hQ_ge_Cqb
        _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ lv.Q ^ C_nl := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by rw [hC_nl_eq]; linarith [le_max_right Cq_e 0])
    exact ⟨HmLe_mono_C (mul_nonneg (abs_nonneg _) (mul_nonneg (hW_pos s).le hb_nn))
        (mul_le_mul_of_nonneg_right hC_le (mul_nonneg (hW_pos s).le hb_nn)) (hmLe_abs_mul hq.1),
      HmLe_mono_C (mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) (hmLe_abs_mul hq.2)⟩
  have hsp_I : ∀ s ∈ Icc cf.s0 (lv.se lamf),
      ContinuousOn (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (univ ×ˢ S.P.E) ∧
      ContinuousOn (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (univ ×ˢ S.P.E) := by
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_neg.le⟩
    have hlam_s := hlam_B_all s hs00
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le (half_pos hlamC) hlam_s.1
    have hAZ_c1 : ContDiffOn ℝ 1 (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s)) (univ ×ˢ S.P.E) := by
      have hcsm_c1 : ContDiffOn ℝ 1 (pt0.csm s) (univ ×ˢ S.P.E) := ((hpt0_ok.csm_bd s hs).2.1).of_le (by norm_cast; omega)
      have hU_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => stripU S.P q.2 + cf.B s * q.2) (univ ×ˢ S.P.E) :=
        (((stripU_contDiff_strip hP).comp contDiff_snd).of_le (by simp)).contDiffOn.add (contDiffOn_const.mul contDiffOn_snd)
      have heq : EqOn (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s))
          (fun q => (cf.lam s)⁻¹ * pt0.csm s q + (stripU S.P q.2 + cf.B s * q.2)) (univ ×ˢ S.P.E) := fun q _ => by
        dsimp only; rw [hpt0_csm s q]; field_simp [hlam_pos.ne']; ring
      exact ((contDiffOn_const.mul hcsm_c1).add hU_c1).congr heq
    have hZ_cm3 : CmLe S.P 3 (Zm s) (ε_sp / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3)) :=
      cmLe_mono_C (div_le_div_of_nonneg_right (min_le_of_left_le (min_le_left _ _)) (by positivity)) (hΦZ_I s hs).2.2.2.2
    exact hSpCont hlam_pos (Real.one_le_rpow hQ_ge1 (by norm_num)) hlam_s.2.1
      ((hΦZ_I s hs).2.1.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
      (hΦZ_I s hs).2.2.1 (hu_slice s hs00).1.per hZ_cm3 (hu_slice s hs00).1.c1 (cmLe_mono_C hu_E_sp (hu_slice s hs00).2.2) hAZ_c1
  have hsp_J : ∀ s ∈ Icc (lv.se lamf) 0,
      ContinuousOn (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (univ ×ˢ S.P.E) ∧
      ContinuousOn (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (univ ×ˢ S.P.E) := by
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
    obtain ⟨hlo, hhi, hBh, _, hΦc, hZmp, hZmc⟩ := hJ_all s hs
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le (inv_pos.2 hΛJ_pos) hlo
    have hAZ_cm := hAzJ hlo hhi hBh hZmp (cmLe_mono_C (min_le_of_left_le (min_le_right _ _)) hZmc) hΦc
    have hAZ_c1 : ContDiffOn ℝ 1 (graphAZ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s)) (univ ×ˢ S.P.E) :=
      (contDiffOn_const (c := (cf.lam s)⁻¹).mul (hAZ_cm.of_le (by exact_mod_cast (by omega : 1 ≤ m)))).congr fun q _ => by
        rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
    have hZ_cm3 : CmLe S.P 3 (Zm s) (ε_sp / (2 * Λ_J ^ 3)) :=
      cmLe_mono_C ((min_le_of_right_le (min_le_right _ _)).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
        (cmLe_mono_order (by omega : 3 ≤ m + 2) hZmc)
    exact hSpCont hlam_pos hΛJ_ge1 hhi (hΦc.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
      hZmp (hu_slice s hs00).1.per hZ_cm3 (hu_slice s hs00).1.c1 (cmLe_mono_C hM0b_spJ (hu_slice s hs00).2.2) hAZ_c1
  obtain ⟨hZ_jc, hdxZ_jc, _, _⟩ := c1_time_space_props hP (hs0_lt_se.trans hse_neg) hZ_c1
  have hZm_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Zm a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) :=
    hZ_jc.congr fun a ha => maskE_eq_of_mem ha.2.2
  have hdxZm_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (Zm a.1) a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) :=
    hdxZ_jc.congr fun a ha => by dsimp only [dx]; congr 1; funext t; exact maskE_eq_of_mem ha.2.2
  have htc_meas_I : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => tc s p) (volume.restrict (Icc cf.s0 (lv.se lamf))) :=
    fun p => maskE_aestronglyMeasurable (fun q hq =>
      hTcM (half_pos hlamC) (Real.one_le_rpow hQ_ge1 (by norm_num)) hMb_nn
        (hlam_c.mono (Icc_subset_Icc_right hse_neg.le)) (hBhat_c.mono (Icc_subset_Icc_right hse_neg.le))
        (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1, (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1⟩)
        hΦ_cont0.continuousOn (hZm_jc.mono (Set.prod_mono (Icc_subset_Icc_right hse_neg.le) Subset.rfl))
        (fun s hs => cmLe_mono_C (div_le_div_of_nonneg_right (min_le_of_left_le (min_le_right _ _)) (by positivity)) (hΦZ_I s hs).2.2.2.2)
        (fun s hs => ⟨(hu_slice s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1, cmLe_mono_C hu_E_tcM (hu_slice s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.2⟩)
        hu_hcI q hq) p
  have htc_meas_J : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun s => tc s p) (volume.restrict (Icc (lv.se lamf) 0)) :=
    fun p => maskE_aestronglyMeasurable (fun q hq =>
      hTcM (inv_pos.2 hΛJ_pos) hΛJ_ge1 hMb_nn
        (hlam_c.mono (Icc_subset_Icc_left hs0_lt_se.le)) (hBhat_c.mono (Icc_subset_Icc_left hs0_lt_se.le))
        (fun s hs => ⟨(hJ_all s hs).1, (hJ_all s hs).2.1⟩)
        hΦ_cont0.continuousOn (hZm_jc.mono (Set.prod_mono (Icc_subset_Icc_left hs0_lt_se.le) Subset.rfl))
        (fun s hs => cmLe_mono_C ((min_le_of_right_le (min_le_right _ _)).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
          (cmLe_mono_order (by omega : 3 ≤ m + 2) (hJ_all s hs).2.2.2.2.2.2))
        (fun s hs => ⟨(hu_slice s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.1, cmLe_mono_C hM0b_tcMJ (hu_slice s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.2⟩)
        hu_hcJ q hq) p
  have hqQ_meas_I : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) p)
        (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun p hp =>
    (hMqE hs0_lt_se.le (half_pos hlamC) (Real.one_le_rpow hQ_ge1 (by norm_num)) (Real.rpow_pos_of_pos hQ_pos _).le hMb_nn
      (hlam_c.mono (Icc_subset_Icc_right hse_neg.le)) (hBhat_c.mono (Icc_subset_Icc_right hse_neg.le)) (hB_c.mono (Icc_subset_Icc_right hse_neg.le))
      (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1, (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1⟩)
      hΦ_cont0.continuousOn (hZm_jc.mono (Set.prod_mono (Icc_subset_Icc_right hse_neg.le) Subset.rfl))
      (hdxZm_jc.mono (Set.prod_mono (Icc_subset_Icc_right hse_neg.le) Subset.rfl))
      (fun s hs => cmLe_mono_C (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) (hΦZ_I s hs).2.2.2.2)
      (fun s hs => ⟨(hu_slice s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1, cmLe_mono_C hu_E_mqE (hu_slice s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.2⟩)
      hu_hcI hpt0_ok hpt0_lin p hp).congr (Eventually.of_forall fun s => (maskE_eq_of_mem hp).symm)
  have hqQ_meas_J : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) p)
        (volume.restrict (Icc (lv.se lamf) 0)) := fun p hp =>
    (hMqJ hse_neg.le hMb_nn (hlam_c.mono (Icc_subset_Icc_left hs0_lt_se.le)) (hBhat_c.mono (Icc_subset_Icc_left hs0_lt_se.le))
      (fun s hs => ⟨(hJ_all s hs).1, (hJ_all s hs).2.1, (hJ_all s hs).2.2.1, (hJ_all s hs).2.2.2.1, (hJ_all s hs).2.2.2.2.1,
        (hJ_all s hs).2.2.2.2.2.1, cmLe_mono_C (min_le_of_right_le (min_le_of_left_le (min_le_left _ _))) (hJ_all s hs).2.2.2.2.2.2⟩)
      hΦ_cont0.continuousOn (hZm_jc.mono (Set.prod_mono (Icc_subset_Icc_left hs0_lt_se.le) Subset.rfl))
      (hdxZm_jc.mono (Set.prod_mono (Icc_subset_Icc_left hs0_lt_se.le) Subset.rfl))
      (fun s hs => ⟨(hu_slice s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.1, cmLe_mono_C hM0b_mqJ (hu_slice s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.2⟩)
      hu_hcJ p hp).congr (Eventually.of_forall fun s => (maskE_eq_of_mem hp).symm)
  have hpt_ok : pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) := by
    refine restrictEarlyPertE_ok hN hP ⟨hpt0_ok.csm_bd, ?_, hpt0_ok.R_lin, hpt0_ok.R_bd,
      fun p hp => ⟨(hpt0_ok.meas p hp).1, htc_meas_I p, (hpt0_ok.meas p hp).2.2⟩⟩
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_neg.le⟩
    have hbd' : HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ (-Pm_j)) := by
      refine HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (mul_nonneg (hW_pos s).le hb_nn)) ?_ (htc_qQ_I s hs).1
      calc lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b)
          ≤ lv.Q ^ C_nl * (M₀ * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW_le_M0 s hs00) hb_nn) (Real.rpow_pos_of_pos hQ_pos _).le
        _ = lv.Q ^ C_nl * M₀ * b := by ring
        _ ≤ lv.Q ^ (-P_e) := hQP_e
        _ ≤ lv.Q ^ (-Pm_j) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg hPe_ge)
    exact maskE_hmGraph_of_continuousOn hN hP (by omega : 4 ≤ m) (Real.rpow_pos_of_pos hQ_pos _).le
      (transportCoeff_perX_spatial ϱ k S.P (hΦZ_I s hs).1 (hΦZ_I s hs).2.2.1 (hu_slice s hs00).1.per) (hsp_I s hs).1 hbd'
  have hrf_ok : rf.OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) := by
    refine lateRef_OK_maskE hLate ?_ htc_meas_J
    intro s hs
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
    have hbd' : HmLe (N : ℝ) S.P m (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.L ^ (-Pm_j)) := by
      refine HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (mul_nonneg (hW_pos s).le hb_nn)) ?_ (htc_qQ_J s hs).1
      calc lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b)
          ≤ lv.Q ^ C_nl * (M₀ * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hW_le_M0 s hs00) hb_nn) (Real.rpow_pos_of_pos hQ_pos _).le
        _ = lv.Q ^ C_nl * M₀ * b := by ring
        _ ≤ lv.L ^ (-P_t) := hQP_t
        _ ≤ lv.L ^ (-Pm_j) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (neg_le_neg hPt_ge)
    exact maskE_hmGraph_of_continuousOn hN hP (by omega : 4 ≤ m) (Real.rpow_pos_of_pos hL_pos _).le
      (transportCoeff_perX_spatial ϱ k S.P (hJ_all s hs).2.2.2.1 (hJ_all s hs).2.2.2.2.2.1 (hu_slice s hs00).1.per) (hsp_J s hs).1 hbd'
  have hqQ_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀)
      (fun s => maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s))) (lv.Q ^ C_nl * M₀ * b ^ 2) := by
    intro s hs
    have hbd : HmLe (N : ℝ) S.P m (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s)) (lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b) ^ 2) := by
      by_cases hle : s ≤ lv.se lamf
      · exact (htc_qQ_I s ⟨hs.1, hle⟩).2
      · exact (htc_qQ_J s ⟨(lt_of_not_ge hle).le, hs.2⟩).2
    refine maskE_hmLe (HmLe_mono_C (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (sq_nonneg _)) ?_ hbd)
    calc lv.Q ^ C_nl * (lv.Wstar lamf α₀ s * b) ^ 2
        = lv.Q ^ C_nl * lv.Wstar lamf α₀ s * b ^ 2 * lv.Wstar lamf α₀ s := by ring
      _ ≤ lv.Q ^ C_nl * M₀ * b ^ 2 * lv.Wstar lamf α₀ s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hW_le_M0 s hs) (Real.rpow_pos_of_pos hQ_pos _).le) (sq_nonneg b)) (hW_pos s).le
  have hF_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) := fun s hs => by
    have hsum := HmLe_add (mul_nonneg hd0_nn (hW_pos s).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hM0_pos.le) (sq_nonneg b)) (hW_pos s).le)
      (hres_bd s hs) (hqQ_whm s hs)
    rwa [← add_mul] at hsum
  have hF_src : Src N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) F := by
    refine ⟨fun s hs q => ?_, fun s hs => ?_, fun p hp => ?_, ⟨d₀ + lv.Q ^ C_nl * M₀ * b ^ 2, hF_whm⟩⟩
    · have h2 : PerX (N : ℝ) (maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s))) := by
        by_cases hle : s ≤ lv.se lamf
        · exact maskE_perX (quadQ_perX_spatial ϱ k S.P (hΦZ_I s ⟨hs.1, hle⟩).1 (hΦZ_I s ⟨hs.1, hle⟩).2.2.1 (hu_slice s hs).1.per)
        · exact maskE_perX (quadQ_perX_spatial ϱ k S.P (hJ_all s ⟨(lt_of_not_ge hle).le, hs.2⟩).2.2.2.1
            (hJ_all s ⟨(lt_of_not_ge hle).le, hs.2⟩).2.2.2.2.2.1 (hu_slice s hs).1.per)
      dsimp only [F]; rw [hres_src.per s hs q, h2 q]
    · have hq_c : ContinuousOn (maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Zm s) (u s))) (univ ×ˢ S.P.E) := by
        by_cases hle : s ≤ lv.se lamf
        · exact (hsp_I s ⟨hs.1, hle⟩).2.congr fun q hq => maskE_eq_of_mem hq.2
        · exact (hsp_J s ⟨(lt_of_not_ge hle).le, hs.2⟩).2.congr fun q hq => maskE_eq_of_mem hq.2
      exact (hres_src.cont s hs).add hq_c
    · exact (hres_src.meas p hp).add (aestronglyMeasurable_Icc_union hs0_lt_se.le hse_neg.le (hqQ_meas_I p hp) (hqQ_meas_J p hp))
  have hsol := hSol_std pt rf hpt_ok hrf_ok F (Src_mono_m (Nat.sub_le m 1) hF_src)
  have hF_bd_nn : 0 ≤ d₀ + lv.Q ^ C_nl * M₀ * b ^ 2 :=
    add_nonneg hd0_nn (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hM0_pos.le) (sq_nonneg b))
  have hv_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) v b := by
    have h1 := hsol.2.2.2 (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) hF_whm
    intro s hs
    refine HmLe_mono_C (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hF_bd_nn) (hW_pos s).le) ?_ (h1 s hs)
    have hstep : lv.Q ^ Cm_j * (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) ≤ b :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hC_lin) hF_bd_nn).trans hQP_self
    exact mul_le_mul_of_nonneg_right hstep (hW_pos s).le
  have hv_hcI : HmContOn (N : ℝ) S.P (m - 1) (Icc cf.s0 (lv.se lamf)) v :=
    earlyRHS_mildSol_hmContOn ϱ hP hm hN hs0_lt_se.le (half_pos hlamC) (Real.one_le_rpow hQ_ge1 (by norm_num))
      (Real.rpow_pos_of_pos hQ_pos _).le (Real.rpow_pos_of_pos hQ_pos _).le hMb_nn (mul_nonneg hF_bd_nn hM0_pos.le)
      (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1, (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1,
        (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.2.1⟩)
      hpt_ok (fun s hs => hF_src.per s ⟨hs.1, hs.2.trans hse_neg.le⟩) (fun s hs => hF_src.cont s ⟨hs.1, hs.2.trans hse_neg.le⟩)
      (fun s hs => HmLe_mono_C (mul_nonneg hF_bd_nn (hW_pos s).le) (mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs.1, hs.2.trans hse_neg.le⟩) hF_bd_nn)
        (HmLe_mono_m (Nat.sub_le m 1) (hF_whm s ⟨hs.1, hs.2.trans hse_neg.le⟩)))
      (fun s hs => hsol.1.per s ⟨hs.1, hs.2.trans hse_neg.le⟩) (fun s hs => hsol.1.cont s ⟨hs.1, hs.2.trans hse_neg.le⟩)
      (fun s hs => HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
        (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs.1, hs.2.trans hse_neg.le⟩) hb_nn)
        (hv_whm s ⟨hs.1, hs.2.trans hse_neg.le⟩))
      hsol.2.1
  have hv_hcJ : HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) v :=
    hMcJ rfl hse_neg.le (Real.rpow_pos_of_pos hL_pos _).le hMb_nn (mul_nonneg hF_bd_nn hM0_pos.le)
      (fun s hs => ⟨(hJ_all s hs).1, (hJ_all s hs).2.1, (hJ_all s hs).2.2.1, (hJ_all s hs).2.2.2.1, (hJ_all s hs).2.2.2.2.1,
        (hJ_all s hs).2.2.2.2.2.1, cmLe_mono_C (min_le_of_right_le (min_le_of_left_le (min_le_right _ _))) (hJ_all s hs).2.2.2.2.2.2,
        (hrf_ok.cr_bd s hs).per, (hrf_ok.cr_bd s hs).c1.continuousOn, HmLe_mono_m (Nat.sub_le m 1) (hrf_ok.cr_bd s hs).bound⟩)
      (fun s hs => ⟨hF_src.per s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩, hF_src.cont s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩,
        HmLe_mono_C (mul_nonneg hF_bd_nn (hW_pos s).le) (mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩) hF_bd_nn)
          (HmLe_mono_m (Nat.sub_le m 1) (hF_whm s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩))⟩)
      (fun s hs => ⟨hsol.1.per s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩, hsol.1.cont s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩,
        HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
          (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩) hb_nn)
          (hv_whm s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩)⟩)
      hsol.2.2.1
  exact ⟨hu_slice, hpt_ok, hrf_ok, hF_src, hF_whm, hv_whm, hv_hcI, hv_hcJ⟩

/-- Post-fixed-point pointwise identification `sol = v`, `ContDiffOn ℝ 1`, and `IsGraphSol` upgrade. -/
private lemma joined_fixed_point_reg_one {ϱ : GevreyBump} {S : Shear} (hP : S.P.IsStrip)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {lv : Level} {lamf α₀ Λ_J ε_gf d_gf C_sob3 b M₀ : ℝ} {k : Option ℝ}
    (hα₀ : 0 < α₀) (hL_pos : 0 < lv.L) (hQ_ge2 : 2 ≤ lv.Q) (hlamf_pos : 0 < lamf)
    (hse_neg : lv.se lamf < 0) (hlamC : 0 < S.lamC) (hb_nn : 0 ≤ b)
    (hM0_eq : M₀ = exp (log lv.Q ^ 2)) (hΛJ_ge1 : 1 ≤ Λ_J) (hεgf_pos : 0 < ε_gf)
    (hk_dgf : KindOK d_gf k)
    (hGF_jc : ∀ {I : Set ℝ} {k' : Option ℝ} {lam_lo lam_hi δ : ℝ}
      {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ},
      KindOK d_gf k' → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ δ → lam_hi ^ 3 * δ ≤ ε_gf →
      ContinuousOn lam I → ContinuousOn Bhat I →
      (∀ s ∈ I, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2) (I ×ˢ univ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (I ×ˢ (univ ×ˢ S.P.E)) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (W a.1) a.2) (I ×ˢ (univ ×ˢ S.P.E)) →
      (∀ s ∈ I, CmLe S.P 3 (W s) δ) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => graphF ϱ k' S.P (lam a.1) (Bhat a.1) (Φ a.1) (W a.1) a.2)
        (I ×ˢ (univ ×ˢ S.P.E)))
    {cf : Coeffs} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt0 : EarlyPert}
    {v : ℝ → ℝ × ℝ → ℝ}
    {w : C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))}
    (hs0_lt_se : cf.s0 < lv.se lamf)
    (hlam_c : ContinuousOn cf.lam (Icc cf.s0 0)) (hBhat_c : ContinuousOn cf.Bhat (Icc cf.s0 0))
    (hlam_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ))
    (hlam_J : ∀ s ∈ Icc (lv.se lamf) 0, Λ_J⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ_J)
    (hΦ_cont0 : Continuous (fun a : ℝ × (ℝ × ℝ) => Φ a.1 a.2))
    (hZ_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Z a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)))
    (hZ_I_gf : ∀ s ∈ Icc cf.s0 (lv.se lamf), CmLe S.P 3 (Z s) (ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3)))
    (hZ_J_gf : ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P 3 (Z s) (ε_gf / (2 * Λ_J ^ 3)))
    (hu_E_gf : C_sob3 * (M₀ * b) ≤ ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3))
    (hM0b_gfJ : C_sob3 * (M₀ * b) ≤ ε_gf / (2 * Λ_J ^ 3))
    (hseam : w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩)
    (hu_slice : ∀ s ∈ Icc cf.s0 0,
      HmGraph N S.P m (decodeWstar lv lamf α₀ cf.s0 w s) (lv.Wstar lamf α₀ s * b) ∧
      HmGraph N S.P m (decodeWstar lv lamf α₀ cf.s0 w s) (M₀ * b) ∧
      CmLe S.P 3 (decodeWstar lv lamf α₀ cf.s0 w s) (C_sob3 * (M₀ * b)))
    (hpt0_lin : ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) f p = flatL ϱ S.P (cf.lam s) (cf.B s) f p - pt0.csm s p * dx f p + pt0.R s f p)
    (hv_per : ∀ s ∈ Icc cf.s0 0, PerX (N : ℝ) (v s))
    (hv_cont : ∀ s ∈ Icc cf.s0 0, ContinuousOn (v s) (univ ×ˢ S.P.E))
    (hv_whm : WHmLe (N : ℝ) S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀) v b)
    (hw_eq1 : ∀ τ : Icc (0 : ℝ) 1, w.1 τ = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ (timeI cf.s0 (lv.se lamf) τ.1))⁻¹ * v (timeI cf.s0 (lv.se lamf) τ.1) p))
    (hw_eq2 : ∀ s : Icc (lv.se lamf) 0, w.2 s = cylHmOfFn N S.P (m - 1) (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * v s.1 p))
    (hv_mild_I : MildSol S.P (Icc cf.s0 (lv.se lamf))
      (earlyRHS ϱ S.P cf (restrictEarlyPertE S.P ⟨pt0.csm, fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)), pt0.R⟩)
        (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)) v)
    (hv_mild_J : MildSol S.P (Icc (lv.se lamf) 0)
      (lateRHS ϱ S.P ⟨k, cf.lam, cf.Bhat, Φ, fun s => maskE S.P (Z s), fun s => maskE S.P (transportCoeff ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s))⟩
        (fun s p => refRes ϱ k S.P cf Φ Z s p + maskE S.P (quadQ ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (maskE S.P (Z s)) (decodeWstar lv lamf α₀ cf.s0 w s)) p)) v) :
    (∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → decodeWstar lv lamf α₀ cf.s0 w s p = v s p) ∧
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => decodeWstar lv lamf α₀ cf.s0 w a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
    IsGraphSol ϱ k S.P (Icc cf.s0 0) cf.lam cf.Bhat Φ (fun s p => Z s p + decodeWstar lv lamf α₀ cf.s0 w s p) := by
  have hQ_ge1 : 1 ≤ lv.Q := by linarith
  have hQ_pos : 0 < lv.Q := by linarith
  have hM0_pos : 0 < M₀ := by rw [hM0_eq]; exact exp_pos _
  have hΛJ_pos : 0 < Λ_J := lt_of_lt_of_le zero_lt_one hΛJ_ge1
  have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
  have hW_le_M0 : ∀ s ∈ Icc cf.s0 0, lv.Wstar lamf α₀ s ≤ M₀ := fun s hs => by
    rw [hM0_eq]; exact Wstar_le_exp_logQ_sq lv lamf α₀ s hα₀.le hL_pos hlamf_pos hs.2
  let sol := decodeWstar lv lamf α₀ cf.s0 w
  have hsol_eq_v : ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → sol s p = v s p := by
    intro s hs p hp
    by_cases hle : s ≤ lv.se lamf
    · set τ : Icc (0 : ℝ) 1 := ⟨clamp01 ((s - cf.s0) / (lv.se lamf - cf.s0)), clamp01_mem _⟩
      have hτ_eq : timeI cf.s0 (lv.se lamf) τ.1 = s := by
        have hmem : (s - cf.s0) / (lv.se lamf - cf.s0) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        have hc : τ.1 = (s - cf.s0) / (lv.se lamf - cf.s0) := clamp01_eq_self hmem
        unfold timeI; rw [hc]
        have hne : lv.se lamf - cf.s0 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hw1 : w.1 τ = cylHmOfFn N S.P (m - 1) (fun q => (lv.Wstar lamf α₀ s)⁻¹ * v s q) := by
        rw [hw_eq1 τ, hτ_eq]
      have hhm := HmLe_smul (lv.Wstar lamf α₀ s)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s hs))
      rw [abs_of_pos (inv_pos.2 (hW_pos s)), mul_left_comm, inv_mul_cancel₀ (hW_pos s).ne', mul_one] at hhm
      have hcont_sc : ContinuousOn (fun q => (lv.Wstar lamf α₀ s)⁻¹ * v s q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hv_cont s hs)
      have hrep := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun q => congrArg ((lv.Wstar lamf α₀ s)⁻¹ * ·) (hv_per s hs q)) hcont_sc hhm ⟨trivial, hp⟩
      dsimp only [sol]
      rw [decodeWstar_Icc_I lv lamf α₀ cf.s0 w ⟨hs.1, hle⟩ p, hw1, hrep]
      field_simp [(hW_pos s).ne']
    · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
      have hhm := HmLe_smul (lv.Wstar lamf α₀ s)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s hs))
      rw [abs_of_pos (inv_pos.2 (hW_pos s)), mul_left_comm, inv_mul_cancel₀ (hW_pos s).ne', mul_one] at hhm
      have hcont_sc : ContinuousOn (fun q => (lv.Wstar lamf α₀ s)⁻¹ * v s q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hv_cont s hs)
      have hrep := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun q => congrArg ((lv.Wstar lamf α₀ s)⁻¹ * ·) (hv_per s hs q)) hcont_sc hhm ⟨trivial, hp⟩
      dsimp only [sol]
      rw [decodeWstar_Icc_J lv lamf α₀ cf.s0 hs0_lt_se hse_neg.le w hseam ⟨s, hsJ⟩ p, hw_eq2 ⟨s, hsJ⟩, hrep]
      field_simp [(hW_pos s).ne']
  have hdx_sol_eq_v : ∀ s ∈ Icc cf.s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → dx (v s) p = dx (sol s) p := by
    intro s hs p hp; dsimp only [dx]; congr 1; funext t; exact (hsol_eq_v s hs (t, p.2) hp).symm
  have hmild_I_G : MildSol S.P (Icc cf.s0 (lv.se lamf))
      (fun s _ p => graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q => Z s q + sol s q) p -
        derivWithin (fun σ => Z σ p) (Icc cf.s0 0) s) sol := by
    refine mildSol_congr_E (fun s hs p hp => (hsol_eq_v s ⟨hs.1, hs.2.trans hse_neg.le⟩ p hp).symm)
      (fun s hs p hp => ?_) hv_mild_I
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_neg.le⟩
    have hv_gr : HmGraph N S.P (m - 1) (v s) (M₀ * b) := by
      have hv_hmM : HmLe (N : ℝ) S.P m (v s) (M₀ * b) :=
        HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
          (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left (hW_le_M0 s hs00) hb_nn) (hv_whm s hs00)
      have hgr := maskE_hmGraph_of_continuousOn hN hP (by omega : 4 ≤ m) (mul_nonneg hM0_pos.le hb_nn)
        (hv_per s hs00) (hv_cont s hs00) hv_hmM
      exact ⟨hv_per s hs00, hgr.c1.congr fun q hq => (maskE_eq_of_mem hq.2).symm, HmLe_mono_m (Nat.sub_le m 1) hv_hmM⟩
    have hlin_eq := hpt0_lin s hs (v s) (M₀ * b) hv_gr p hp
    have hlin_congr := linF_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (fun q hq => maskE_eq_of_mem hq) (fun q hq => (hsol_eq_v s hs00 q hq).symm) hp
    have htc_congr := transportCoeff_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (u₁ := sol s) (u₂ := sol s) (fun q hq => maskE_eq_of_mem hq) (fun _ _ => rfl) hp
    have hqQ_congr := quadQ_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (u₁ := sol s) (u₂ := sol s) (fun q hq => maskE_eq_of_mem hq) (fun _ _ => rfl) hp
    dsimp only [sol] at htc_congr hqQ_congr
    dsimp only [earlyRHS, restrictEarlyPertE, refRes]
    simp only [hp, ↓reduceIte]
    rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp, hqQ_congr, htc_congr, hdx_sol_eq_v s hs00 p hp]
    unfold quadQ
    have hlin_sub : flatL ϱ S.P (cf.lam s) (cf.B s) (v s) p - pt0.csm s p * dx (sol s) p + pt0.R s (v s) p =
        linF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (Z s) (sol s) p := by
      rw [← hdx_sol_eq_v s hs00 p hp, ← hlin_eq, hlin_congr]
    dsimp only [dx, sol] at hlin_sub ⊢; linarith
  have hmild_J_G : MildSol S.P (Icc (lv.se lamf) 0)
      (fun s _ p => graphF ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s) (fun q => Z s q + sol s q) p -
        derivWithin (fun σ => Z σ p) (Icc cf.s0 0) s) sol := by
    refine mildSol_congr_E (fun s hs p hp => (hsol_eq_v s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩ p hp).symm)
      (fun s hs p hp => ?_) hv_mild_J
    have hs00 : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
    have hlin_congr := linF_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (fun q hq => maskE_eq_of_mem hq) (fun q hq => (hsol_eq_v s hs00 q hq).symm) hp
    have htc_congr := transportCoeff_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (u₁ := sol s) (u₂ := sol s) (fun q hq => maskE_eq_of_mem hq) (fun _ _ => rfl) hp
    have hqQ_congr := quadQ_congr_E ϱ k S.P (cf.lam s) (cf.Bhat s) (Φ s)
      (Z₁ := maskE S.P (Z s)) (Z₂ := Z s) (u₁ := sol s) (u₂ := sol s) (fun q hq => maskE_eq_of_mem hq) (fun _ _ => rfl) hp
    dsimp only [sol] at hlin_congr htc_congr hqQ_congr
    dsimp only [lateRHS, refRes]
    rw [hlin_congr, maskE_eq_of_mem hp, maskE_eq_of_mem hp, htc_congr, hqQ_congr, hdx_sol_eq_v s hs00 p hp]
    unfold quadQ dx; dsimp only [sol]; ring
  have hreg := fixed_point_regularity hP hN hm hs0_lt_se hse_neg
    (half_pos hlamC) (Real.one_le_rpow hQ_ge1 (by norm_num))
    (by positivity : 0 ≤ ε_gf / (lv.Q ^ (3000 : ℝ)) ^ 3) (by rw [mul_div_cancel₀ _ (by positivity)])
    (inv_pos.2 hΛJ_pos) hΛJ_ge1 (by positivity : 0 ≤ ε_gf / Λ_J ^ 3) (by rw [mul_div_cancel₀ _ (by positivity)])
    (mul_nonneg hM0_pos.le hb_nn) hk_dgf hGF_jc rfl hlam_c hBhat_c hlam_I hlam_J hΦ_cont0 hZ_c1
    (fun s hs => by
      have hf3 : CmLe S.P 3 (sol s) (ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3)) :=
        cmLe_mono_C hu_E_gf (hu_slice s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.2
      refine cmLe_mono_C ?_ (cmLe_add hP (hZ_I_gf s hs) hf3)
      have heq : ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) + ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) =
          ε_gf / (lv.Q ^ (3000 : ℝ)) ^ 3 := by field_simp [(by positivity : (lv.Q ^ (3000 : ℝ)) ^ 3 ≠ 0)]; ring
      exact heq.le)
    (fun s hs => by
      have hf3 : CmLe S.P 3 (sol s) (ε_gf / (2 * Λ_J ^ 3)) :=
        cmLe_mono_C hM0b_gfJ (hu_slice s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.2
      refine cmLe_mono_C ?_ (cmLe_add hP (hZ_J_gf s hs) hf3)
      have heq : ε_gf / (2 * Λ_J ^ 3) + ε_gf / (2 * Λ_J ^ 3) = ε_gf / Λ_J ^ 3 := by
        field_simp [(pow_pos hΛJ_pos 3).ne']; ring
      exact heq.le)
    (fun s hs => (hu_slice s hs).1.per) (fun s hs => (hu_slice s hs).1.c1.continuousOn) (fun s hs => (hu_slice s hs).2.1.bound)
    (decodeWstar_hmContOn_I hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos w)
    (decodeWstar_hmContOn_J hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ cf.s0 hα₀.le hL_pos hs0_lt_se hse_neg.le w hseam)
    hmild_I_G hmild_J_G
  exact ⟨hsol_eq_v, hreg.1, hreg.2⟩

/-! ### Section 5: Main Theorems (`iteration_joined_core` and `iteration_joined_of_earlyall`) -/

/-- **Polymorphic joined nonlinear iteration (`sqg.tex` §§11.2–11.3, lines 2143–2191):**
Proved unconditionally from `hEA : EarlyAllFamilyType` (matching `JoinFamily.lean`), with the
`@coordinator`-approved (#311) nonnegativity hypothesis `0 ≤ d₀`. Parameterized over an arbitrary
data index type `ι` so `SQG.iteration_joined` (`Sqg/Strip/Nonlinear.lean`) specializes directly
at `ι := SQG.RefData` with zero boilerplate. -/
theorem iteration_joined_core (hEA : EarlyAllFamilyType) (ϱ : GevreyBump)
    {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm L₀ : ℝ, ∀ {ι : Type*} (cfOf : ι → Coeffs) (ΦOf : ι → ℝ → ℝ × ℝ → ℝ × ℝ)
      (ZOf : ι → ℝ → ℝ × ℝ → ℝ)
      (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (k : Option ℝ) (d₀ b : ℝ) (𝒦 : Set ι),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      0 ≤ d₀ → lv.Q ^ Cm * d₀ ≤ b → lv.Q ^ Cm * exp (log lv.Q ^ 2) * b ≤ 1 →
      (∀ x ∈ 𝒦,
        (cfOf x).OK cr Cr lv lamf ∧
        (∀ s ∈ Icc (cfOf x).s0 (lv.se lamf), PerX N (ZOf x s) ∧ CmLe S.P (m + 2) (ZOf x s) (lv.Q ^ (-Pm))) ∧
        (∀ s ∈ Icc (cfOf x).s0 (lv.se lamf), PerX N (ΦOf x s) ∧ FieldCmLe (m + 2) (ΦOf x s) (lv.Q ^ (-Pm))) ∧
        (∀ s ∈ Icc (cfOf x).s0 (lv.se lamf), |(cfOf x).Bhat s - (cfOf x).B s| ≤ lv.Q ^ (-Pm)) ∧
        KindOK (1 / lv.Q ^ (-Pm)) k ∧
        LateRef.OK ⟨k, (cfOf x).lam, (cfOf x).Bhat, ΦOf x, ZOf x, fun _ _ => 0⟩ N S.P m
          (Icc (lv.se lamf) 0) lv lamf C₀ 0 ∧
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => ZOf x a.1 a.2) (Icc (cfOf x).s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
        (∀ i ≤ m + 2, Continuous (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (ΦOf x a.1) a.2)) ∧
        Src N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x)) ∧
        WHmLe N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x)) d₀) →
      (∀ xn : ℕ → ι, (∀ n, xn n ∈ 𝒦) → ∃ x ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Coeffs.Tendsto (lv.se lamf) (fun n => cfOf (xn (φ n))) (cfOf x) ∧
        JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfOf (xn (φ n))).s0) (cfOf x).s0
          (fun n => refRes ϱ k S.P (cfOf (xn (φ n))) (ΦOf (xn (φ n))) (ZOf (xn (φ n))))
          (refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x)) ∧
        ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
          (∀ τ ∈ Icc (0 : ℝ) 1,
            CmLe S.P (m + 2) (fun p => ZOf (xn (φ n)) (timeI (cfOf (xn (φ n))).s0 (lv.se lamf) τ) p -
              ZOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε ∧
            FieldCmLe (m + 2) (fun p => ΦOf (xn (φ n)) (timeI (cfOf (xn (φ n))).s0 (lv.se lamf) τ) p -
              ΦOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε) ∧
          ∀ s ∈ Icc (lv.se lamf) 0,
            CmLe S.P (m + 2) (fun p => ZOf (xn (φ n)) s p - ZOf x s p) ε ∧
            FieldCmLe (m + 2) (fun p => ΦOf (xn (φ n)) s p - ΦOf x s p) ε) →
      ∃ sol : ι → ℝ → ℝ × ℝ → ℝ,
        (∀ x ∈ 𝒦,
          (∀ s ∈ Icc (cfOf x).s0 0, PerX N (sol x s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => sol x a.1 a.2)
            (Icc (cfOf x).s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          WHmLe N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (sol x) b ∧
          IsGraphSol ϱ k S.P (Icc (cfOf x).s0 0) (cfOf x).lam (cfOf x).Bhat (ΦOf x)
            (fun s p => ZOf x s p + sol x s p) ∧
          ProjEq S lamf N Ap (sol x 0) (fun _ => 0) (fun _ => 0) ∧
          ((∀ s ∈ Icc (cfOf x).s0 0, OddGraph (ZOf x s) ∧ ∀ p, ΦOf x s (-p) = -ΦOf x s p) →
            ∀ s ∈ Icc (cfOf x).s0 0, OddGraph (sol x s))) ∧
        ∀ (xn : ℕ → ι) (x : ι), (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 →
          (Coeffs.Tendsto (lv.se lamf) (fun n => cfOf (xn n)) (cfOf x) ∧
           JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfOf (xn n)).s0) (cfOf x).s0
             (fun n => refRes ϱ k S.P (cfOf (xn n)) (ΦOf (xn n)) (ZOf (xn n)))
             (refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x)) ∧
           ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
             (∀ τ ∈ Icc (0 : ℝ) 1,
               CmLe S.P (m + 2) (fun p => ZOf (xn n) (timeI (cfOf (xn n)).s0 (lv.se lamf) τ) p -
                 ZOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε ∧
               FieldCmLe (m + 2) (fun p => ΦOf (xn n) (timeI (cfOf (xn n)).s0 (lv.se lamf) τ) p -
                 ΦOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε) ∧
             ∀ s ∈ Icc (lv.se lamf) 0,
               CmLe S.P (m + 2) (fun p => ZOf (xn n) s p - ZOf x s p) ε ∧
               FieldCmLe (m + 2) (fun p => ΦOf (xn n) s p - ΦOf x s p) ε) →
          JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfOf (xn n)).s0) (cfOf x).s0
            (fun n => sol (xn n)) (sol x) := by
  have hP : S.P.IsStrip := hS.strip
  have hlamC : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  -- Fixed late-interval constant `Λ_J` depending only on `S`:
  let Λ_J : ℝ := max (4 / S.lamC) (max (S.lamC + 1) 2)
  have hΛJ_ge2 : 2 ≤ Λ_J := (le_max_right _ _).trans (le_max_right _ _)
  have hΛJ_ge1 : 1 ≤ Λ_J := by linarith
  have hΛJ_pos : 0 < Λ_J := by linarith
  have hΛJ_inv : Λ_J⁻¹ ≤ S.lamC / 4 := by
    have h4 : 4 / S.lamC ≤ Λ_J := le_max_left _ _
    have hinv := inv_anti₀ (div_pos (by norm_num) hlamC) h4
    rwa [inv_div] at hinv
  -- Gather all upstream parameter packages (independent of `L, Q, lv, N, 𝒦`):
  obtain ⟨Pm_j, Cm_j, L₀_j, hJoin⟩ := join_family hEA ϱ hS cr Cr α₀ hcr hα₀ m hm C₀
  obtain ⟨P2_lin, L₀_lin, hLinE⟩ := linF_early_explicit ϱ hS cr Cr hcr m hm Pm_j
  obtain ⟨_, L₀_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr (half_pos hlamC) 1
  obtain ⟨Pq_e, Cq_e, dq_e, hdqe_pos, hQuadE⟩ := quadratic_large_lam ϱ hP m hm (S.lamC / 2) (half_pos hlamC)
  obtain ⟨C_qb, ε_qb, d_qb, hεqb_pos, hQuadJb⟩ := SQG.quadratic_bounds ϱ S.P hP m (by omega) Λ_J hΛJ_ge1
  obtain ⟨C_qd, ε_qd, d_qd, hεqd_pos, hQuadJd⟩ := SQG.quadratic_differences ϱ S.P hP m hm Λ_J hΛJ_ge1
  obtain ⟨P_tcE, d_tcE, hPtcE_pos, hdtcE_pos, hTcE_cont⟩ :=
    transportCoeff_and_quadQ_unif_tendsto_large_lam ϱ hP hm (half_pos hlamC)
  obtain ⟨P_epE, d_epE, hPepE_pos, hdepE_pos, hEpE_cont⟩ :=
    earlyPert_tendsto_large_lam ϱ hP hm (half_pos hlamC)
  obtain ⟨ε_tcJ, η_tcJ, d_tcJ, hεtcJ_pos, hηtcJ_pos, hdtcJ_pos, hTcJ_cont⟩ :=
    transportCoeff_and_quadQ_unif_tendsto_Hm ϱ hP hm hΛJ_ge1
  obtain ⟨ε_lrJ, d_lrJ, hεlrJ_pos, hdlrJ_pos, hLrJ_cont⟩ :=
    lateRef_tendsto_of_data ϱ hP hm hΛJ_ge1
  obtain ⟨ε_oddJ, hεoddJ_pos, hOddJ⟩ := lateRef_reflSymm_of_odd ϱ hP hm hΛJ_ge1
  obtain ⟨P_oddE, hPoddE_pos, hOddE⟩ := earlyPert_reflSymm_large_lam ϱ hP hm (half_pos hlamC)
  obtain ⟨ε_mqE, d_mqE, hεmqE_pos, hdmqE_hi, hMqE⟩ := aestronglyMeasurable_quadQ_early ϱ hP hm
  obtain ⟨ε_mqJ, d_mqJ, hεmqJ_pos, hdmqJ_pos, hMqJ⟩ := aestronglyMeasurable_quadQ_late ϱ hP hm hΛJ_ge1
  obtain ⟨ε_mcJ, d_mcJ, hεmcJ_pos, hdmcJ_pos, hMcJ⟩ := lateRHS_mildSol_hmContOn ϱ hP hm hΛJ_ge1
  obtain ⟨ε_gf, d_gf, hεgf_pos, hdgf_hi, hGF_jc⟩ := graphF_joint_continuousOn ϱ hP
  obtain ⟨ε_sp0, d_sp, hεsp0_pos, hdsp_hi, hSpCont⟩ := transportCoeff_and_quadQ_continuousOn_spatial ϱ hP
  obtain ⟨ε_odd, hεodd_pos, hOddOps⟩ := odd_ops_of_cmLe2 ϱ hP
  let ε_sp : ℝ := min ε_sp0 (min ε_odd (min (S.P.lo / 4) (1 / 4)))
  have hεsp_pos : 0 < ε_sp := lt_min hεsp0_pos (lt_min hεodd_pos (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num)))
  obtain ⟨ε_tcM, d_tcM, hεtcM_pos, hdtcM_hi, hTcM⟩ := aestronglyMeasurable_transportCoeff_Icc ϱ hP hm
  obtain ⟨M_azJ, ε_azJ, d_azJ, hMazJ_pos, hεazJ_pos, hdazJ_pos, hAzJ⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛJ_ge1
  obtain ⟨C_sob3, hCsob3_pos, hSob3⟩ := sobolevRep_cmLe hP 3
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  -- Unified nonlinear / difference exponents for `quasilinear_params_joined`:
  let C_lin : ℝ := max Cm_j 0
  let C_nl : ℝ := max Cq_e 0 + 1
  let C_diff : ℝ := max Cq_e 0 + 3
  let P_e : ℝ := max Pm_j (max Pq_e (max P_tcE (max P_epE (max P_oddE 9002))))
  let P_t : ℝ := max Pm_j 0
  obtain ⟨Cm_q, L₀_q, hL₀q_ge, hQParams⟩ := quasilinear_params_joined C_lin C_nl C_diff P_e P_t
  let Pm : ℝ := max P2_lin P_e
  let Cm : ℝ := max Cm_q (P_e + 1)
  -- Positive smallness / threshold bundles for choosing `L₀`:
  let ε_E_small : ℝ := min (min ε_mqE ε_gf) (min ε_sp ε_tcM)
  have hεE_pos : 0 < ε_E_small := lt_min (lt_min hεmqE_pos hεgf_pos) (lt_min hεsp_pos hεtcM_pos)
  let ε_J_Z : ℝ := min (min (min ε_qb ε_qd) (min ε_tcJ ε_lrJ))
    (min (min ε_oddJ ε_mqJ) (min (min ε_mcJ ε_azJ) (min (min ε_gf ε_sp) ε_tcM / (2 * Λ_J ^ 3))))
  have hεJZ_pos : 0 < ε_J_Z :=
    lt_min (lt_min (lt_min hεqb_pos hεqd_pos) (lt_min hεtcJ_pos hεlrJ_pos))
      (lt_min (lt_min hεoddJ_pos hεmqJ_pos) (lt_min (lt_min hεmcJ_pos hεazJ_pos)
        (div_pos (lt_min (lt_min hεgf_pos hεsp_pos) hεtcM_pos) (by positivity))))
  let ε_J_u : ℝ := min (min (min ε_qb ε_qd) (min η_tcJ (ε_mqJ / C_sob3)))
    (min (min ε_gf ε_sp) ε_tcM / (2 * C_sob3 * Λ_J ^ 3))
  have hεJu_pos : 0 < ε_J_u :=
    lt_min (lt_min (lt_min hεqb_pos hεqd_pos) (lt_min hηtcJ_pos (div_pos hεmqJ_pos hCsob3_pos)))
      (div_pos (lt_min (lt_min hεgf_pos hεsp_pos) hεtcM_pos) (by positivity))
  let d_req : ℝ := max (max (max dq_e d_qb) (max d_qd d_tcE))
    (max (max (max d_epE d_tcJ) (max d_lrJ d_mqE))
      (max (max d_mqJ d_mcJ) (max (max d_gf d_sp) (max d_azJ d_tcM))))
  let K_Q : ℝ := max (max 2 (max |C_qb| |C_qd| + 1))
    (max (max (1 + C_alg) (max Cr 0 + 2))
      (max (2 * (C_sob3 + 1) / ε_E_small + 1) (1 / ε_J_u + 1)))
  have hKQ_pos : 0 < K_Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left _ _).trans (le_max_left _ _))
  let K_L : ℝ := max (max ((max C₀ 0 + 1) / ε_J_Z + 1) (max (4 / S.lamC + 1) 2)) (max d_req 1 + 1)
  have hKL_pos : 0 < K_L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_right (4 / S.lamC + 1) 2).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let L₀ : ℝ := max (max (max L₀_j L₀_lin) (max L₀_fr L₀_q))
    (max (exp (max 1 (log K_Q + 1))) (max K_L (exp 1)))
  refine ⟨Pm, Cm, L₀, ?_⟩
  intro ι cfOf ΦOf ZOf lv lamf q Pv N Ap k d₀ b 𝒦 hL hlv htuned hN hAp hd0_nn hd0_b hM0_b hOK hComp
  -- Basic level and parameter inequalities:
  have hL_ge_j : L₀_j ≤ lv.L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_ge_lin : L₀_lin ≤ lv.L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_ge_fr : L₀_fr ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_ge_q : L₀_q ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_ge_expQ : exp (max 1 (log K_Q + 1)) ≤ lv.L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_ge_KL : K_L ≤ lv.L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL_ge_e : exp 1 ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL_ge1 : 1 ≤ lv.L := (by linarith [Real.add_one_lt_exp (one_ne_zero)] : (1 : ℝ) ≤ exp 1).trans hL_ge_e
  have hL_pos : 0 < lv.L := by linarith
  have hQ_ge_KQ : K_Q ≤ lv.Q := Q_ge_of_L_ge hlv.Q_eq hKQ_pos hL_ge_expQ
  have hQ_ge2 : 2 ≤ lv.Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ_ge_KQ
  have hQ_pos : 0 < lv.Q := by linarith
  have hQ_ge1 : 1 ≤ lv.Q := by linarith
  have hlamf_lo : S.lamC / 2 ≤ lamf := htuned.near
  have hlamf_hi : lamf < S.lamC := htuned.lt
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le (half_pos hlamC) hlamf_lo
  have hse_neg : lv.se lamf < 0 := level_se_neg hL_ge_e hlv hlamf_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hb_nn : 0 ≤ b := le_trans (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le hd0_nn) hd0_b
  let M₀ : ℝ := exp (log lv.Q ^ 2)
  have hM0_ge1 : 1 ≤ M₀ := Real.one_le_exp (sq_nonneg _)
  have hM0_pos : 0 < M₀ := by linarith
  -- Apply `quasilinear_params_joined`:
  have hCm_ge_Cmq : Cm_q ≤ Cm := le_max_left _ _
  have hCm_ge_Pe1 : P_e + 1 ≤ Cm := le_max_right _ _
  have hd0_b_q : lv.Q ^ Cm_q * d₀ ≤ b :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hCm_ge_Cmq) hd0_nn).trans hd0_b
  have hM0_b_q : lv.Q ^ Cm_q * M₀ * b ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hCm_ge_Cmq) hM0_pos.le) hb_nn).trans hM0_b
  obtain ⟨hQP_e, hQP_t, hQP_self, hQP_diff⟩ :=
    hQParams lv.L lv.Q d₀ b hL_ge_q hlv.Q_eq hd0_nn hb_nn hd0_b_q hM0_b_q
  -- Key smallness bounds for `M₀ * b`, `Q^(-Pm)`, `1 / L^22`, `1 / L^28`, `d_req`:
  have hM0b_le_QPe1 : M₀ * b ≤ lv.Q ^ (-(P_e + 1)) := by
    have h1 : M₀ * b * lv.Q ^ (P_e + 1) ≤ 1 := by
      have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hQ_ge1 hCm_ge_Pe1) hM0_pos.le) hb_nn).trans hM0_b
      linarith
    rw [Real.rpow_neg hQ_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
    exact h1
  have hM0b_le_QPe : M₀ * b ≤ lv.Q ^ (-P_e) :=
    hM0b_le_QPe1.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith))
  have hQ_negPm_le_Pe : lv.Q ^ (-Pm) ≤ lv.Q ^ (-P_e) :=
    Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg (le_max_right _ _))
  have hPe_ge_9002 : (9002 : ℝ) ≤ P_e :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hQ_ge_epsE : 2 * (C_sob3 + 1) / ε_E_small ≤ lv.Q :=
    le_trans (by linarith) (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ_ge_KQ)
  have hQ_ge_epsJu : 1 / ε_J_u ≤ lv.Q :=
    le_trans (by linarith) (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQ_ge_KQ)
  have hQ_ge_Cqb : |C_qb| ≤ lv.Q := by
    have h1 : max |C_qb| |C_qd| + 1 ≤ lv.Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ_ge_KQ
    exact (le_max_left |C_qb| |C_qd|).trans (by linarith)
  have hQ_ge_Cqd : |C_qd| ≤ lv.Q := by
    have h1 : max |C_qb| |C_qd| + 1 ≤ lv.Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ_ge_KQ
    exact (le_max_right |C_qb| |C_qd|).trans (by linarith)
  have hQ_ge_alg : 1 + C_alg ≤ lv.Q :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hQ_ge_KQ
  have hQ_ge_Cr : max Cr 0 + 2 ≤ lv.Q :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hQ_ge_KQ
  have hQ_negPe_le_epsE : (C_sob3 + 1) * lv.Q ^ (-P_e) ≤ ε_E_small / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
    have hQ3_eq : (lv.Q ^ (3000 : ℝ)) ^ 3 = lv.Q ^ (9000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]; norm_num
    rw [hQ3_eq, le_div_iff₀ (by positivity)]
    have hmul : (C_sob3 + 1) * lv.Q ^ (-P_e) * (2 * lv.Q ^ (9000 : ℝ)) =
        2 * (C_sob3 + 1) * lv.Q ^ (9000 - P_e) := by
      rw [show 9000 - P_e = (9000 : ℝ) + (-P_e) by ring, Real.rpow_add hQ_pos]; ring
    rw [hmul]
    have hpow : lv.Q ^ (9000 - P_e) ≤ lv.Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [hPe_ge_9002])
    have hinv : 2 * (C_sob3 + 1) * lv.Q ^ (-1 : ℝ) ≤ ε_E_small := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hQ_pos]
      have := (div_le_iff₀ hεE_pos).1 hQ_ge_epsE; linarith
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hinv
  have hQ_negPe_le_epsE_plain : lv.Q ^ (-P_e) ≤ ε_E_small / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hQ_pos _).le (by linarith [hCsob3_pos])) hQ_negPe_le_epsE
  have hM0b_le_epsJu : M₀ * b ≤ ε_J_u := by
    have h1 : lv.Q ^ (-P_e) ≤ lv.Q ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by linarith [hPe_ge_9002])
    have h2 : lv.Q ^ (-1 : ℝ) ≤ ε_J_u := by
      rw [Real.rpow_neg_one, inv_le_comm₀ hQ_pos hεJu_pos]; simpa [one_div] using hQ_ge_epsJu
    exact (hM0b_le_QPe.trans h1).trans h2
  have hL_ge_2 : 2 ≤ lv.L :=
    ((le_max_right (4 / S.lamC + 1) 2).trans ((le_max_right ((max C₀ 0 + 1) / ε_J_Z + 1) _).trans
      (le_max_left _ (max d_req 1 + 1)))).trans hL_ge_KL
  have hL22_le : (max C₀ 0 + 1) / lv.L ^ 22 ≤ ε_J_Z := by
    have h1 : (max C₀ 0 + 1) / ε_J_Z ≤ lv.L :=
      le_trans (by linarith) (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge_KL)
    have hpow : lv.L ≤ lv.L ^ 22 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by omega : 1 ≤ 22)
    rw [div_le_iff₀ (by positivity)]
    have h2 : max C₀ 0 + 1 ≤ lv.L * ε_J_Z := (div_le_iff₀ hεJZ_pos).1 h1
    exact h2.trans (mul_le_mul_of_nonneg_right hpow hεJZ_pos.le) |> fun h => by rwa [mul_comm] at h
  have hL28_le_lam : 1 / lv.L ^ 28 ≤ min (S.lamC / 4) 1 := by
    have hpow : lv.L ≤ lv.L ^ 28 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by omega : 1 ≤ 28)
    refine le_min ?_ ?_
    · have h1 : 4 / S.lamC ≤ lv.L :=
        le_trans (by linarith) (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge_KL)
      rw [div_le_iff₀ (by positivity)]
      have h2 : (4 : ℝ) ≤ lv.L * S.lamC := (div_le_iff₀ hlamC).1 h1
      have h3 : (1 : ℝ) ≤ (S.lamC / 4) * lv.L := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    · rw [div_le_one (by positivity)]; exact hL_ge1.trans hpow
  have hdreq_le : d_req ≤ lv.L ^ 28 := by
    have h1 : d_req ≤ lv.L :=
      le_trans (by linarith [le_max_left d_req 1]) ((le_max_right _ _).trans hL_ge_KL)
    have hpow : lv.L ≤ lv.L ^ 28 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by omega : 1 ≤ 28)
    exact h1.trans hpow
  have hk_dreq : ∀ {d : ℝ}, d ≤ d_req → (∃ x ∈ 𝒦, True) → KindOK d k := by
    intro d hd ⟨x, hx, _⟩
    have hk28 := (hOK x hx).2.2.2.2.2.1.kind
    cases k with
    | none => trivial
    | some dk => exact (hd.trans hdreq_le).trans hk28
  -- If `𝒦` is empty, return the trivial map:
  by_cases h𝒦_ne : 𝒦.Nonempty
  swap
  · refine ⟨fun _ _ _ => 0, fun x hx => False.elim (h𝒦_ne ⟨x, hx⟩),
      fun _ x _ hx _ => False.elim (h𝒦_ne ⟨x, hx⟩)⟩
  obtain ⟨x_wit, hx_wit⟩ := h𝒦_ne
  have hk_all : ∀ {d : ℝ}, d ≤ d_req → KindOK d k := fun hd => hk_dreq hd ⟨x_wit, hx_wit, trivial⟩
  have hk_dqe : KindOK dq_e k := hk_all (by dsimp only [d_req]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have hk_dqb : KindOK d_qb k := hk_all (by dsimp only [d_req]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  have hk_dqd : KindOK d_qd k := hk_all (by dsimp only [d_req]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  have hk_dtcE : KindOK d_tcE k := hk_all (by dsimp only [d_req]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have hk_depE : KindOK d_epE k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
  have hk_dtcJ : KindOK d_tcJ k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
  have hk_dlrJ : KindOK d_lrJ k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))))
  have hk_dmqE : KindOK d_mqE k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))))
  have hk_dmqJ : KindOK d_mqJ k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))))
  have hk_dmcJ : KindOK d_mcJ k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))
  have hk_dgf : KindOK d_gf k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))))
  have hk_dsp : KindOK d_sp k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))))
  have hk_dazJ : KindOK d_azJ k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hk_dtcM : KindOK d_tcM k := hk_all (by dsimp only [d_req]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))
  -- Pre-extracted `ε_J_Z`, `ε_J_u`, `ε_E_small`, `P_e` inequalities (avoids repeated nested `min`/`max` unification):
  have hεJZ_qb : ε_J_Z ≤ ε_qb := by dsimp only [ε_J_Z]; exact min_le_of_left_le (min_le_of_left_le (min_le_left _ _))
  have hεJZ_qd : ε_J_Z ≤ ε_qd := by dsimp only [ε_J_Z]; exact min_le_of_left_le (min_le_of_left_le (min_le_right _ _))
  have hεJZ_tcJ : ε_J_Z ≤ ε_tcJ := by dsimp only [ε_J_Z]; exact min_le_of_left_le (min_le_of_right_le (min_le_left _ _))
  have hεJZ_lrJ : ε_J_Z ≤ ε_lrJ := by dsimp only [ε_J_Z]; exact min_le_of_left_le (min_le_of_right_le (min_le_right _ _))
  have hεJZ_oddJ : ε_J_Z ≤ ε_oddJ := by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_left_le (min_le_left _ _))
  have hεJZ_mqJ : ε_J_Z ≤ ε_mqJ := by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_left_le (min_le_right _ _))
  have hεJZ_mcJ : ε_J_Z ≤ ε_mcJ := by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (min_le_left _ _)))
  have hεJZ_azJ : ε_J_Z ≤ ε_azJ := by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (min_le_right _ _)))
  have hεJZ_gf : ε_J_Z ≤ ε_gf / (2 * Λ_J ^ 3) := by
    refine le_trans (by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) ?_
    exact div_le_div_of_nonneg_right (min_le_of_left_le (min_le_left _ _)) (by positivity)
  have hεJZ_sp : ε_J_Z ≤ ε_sp / (2 * Λ_J ^ 3) := by
    refine le_trans (by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) ?_
    exact div_le_div_of_nonneg_right (min_le_of_left_le (min_le_right _ _)) (by positivity)
  have hεJZ_tcM : ε_J_Z ≤ ε_tcM / (2 * Λ_J ^ 3) := by
    refine le_trans (by dsimp only [ε_J_Z]; exact min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) ?_
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hM0b_qb : M₀ * b ≤ ε_qb := hM0b_le_epsJu.trans (by dsimp only [ε_J_u]; exact min_le_of_left_le (min_le_of_left_le (min_le_left _ _)))
  have hM0b_qd : M₀ * b ≤ ε_qd := hM0b_le_epsJu.trans (by dsimp only [ε_J_u]; exact min_le_of_left_le (min_le_of_left_le (min_le_right _ _)))
  have hM0b_tcJ : M₀ * b ≤ η_tcJ := hM0b_le_epsJu.trans (by dsimp only [ε_J_u]; exact min_le_of_left_le (min_le_of_right_le (min_le_left _ _)))
  have hM0b_mqJ : C_sob3 * (M₀ * b) ≤ ε_mqJ := by
    have h1 : M₀ * b ≤ ε_mqJ / C_sob3 :=
      hM0b_le_epsJu.trans (by dsimp only [ε_J_u]; exact min_le_of_left_le (min_le_of_right_le (min_le_right _ _)))
    calc C_sob3 * (M₀ * b) ≤ C_sob3 * (ε_mqJ / C_sob3) := mul_le_mul_of_nonneg_left h1 hCsob3_pos.le
      _ = ε_mqJ := mul_div_cancel₀ _ hCsob3_pos.ne'
  have hM0b_sobJ : C_sob3 * (M₀ * b) ≤ min (min ε_gf ε_sp) ε_tcM / (2 * Λ_J ^ 3) := by
    have h1 : M₀ * b ≤ min (min ε_gf ε_sp) ε_tcM / (2 * C_sob3 * Λ_J ^ 3) := hM0b_le_epsJu.trans (min_le_right _ _)
    calc C_sob3 * (M₀ * b) ≤ C_sob3 * (min (min ε_gf ε_sp) ε_tcM / (2 * C_sob3 * Λ_J ^ 3)) :=
          mul_le_mul_of_nonneg_left h1 hCsob3_pos.le
      _ = min (min ε_gf ε_sp) ε_tcM / (2 * Λ_J ^ 3) := by field_simp [hCsob3_pos.ne']
  have hM0b_gfJ : C_sob3 * (M₀ * b) ≤ ε_gf / (2 * Λ_J ^ 3) :=
    hM0b_sobJ.trans (div_le_div_of_nonneg_right (min_le_of_left_le (min_le_left _ _)) (by positivity))
  have hM0b_spJ : C_sob3 * (M₀ * b) ≤ ε_sp / (2 * Λ_J ^ 3) :=
    hM0b_sobJ.trans (div_le_div_of_nonneg_right (min_le_of_left_le (min_le_right _ _)) (by positivity))
  have hM0b_tcMJ : C_sob3 * (M₀ * b) ≤ ε_tcM / (2 * Λ_J ^ 3) :=
    hM0b_sobJ.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have hZ_E_mqE : lv.Q ^ (-Pm) ≤ ε_mqE / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hQ_negPm_le_Pe.trans (hQ_negPe_le_epsE_plain.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_left_le (min_le_left _ _)) (by positivity)))
  have hZ_E_gf : lv.Q ^ (-Pm) ≤ ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hQ_negPm_le_Pe.trans (hQ_negPe_le_epsE_plain.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_left_le (min_le_right _ _)) (by positivity)))
  have hZ_E_sp : lv.Q ^ (-Pm) ≤ ε_sp / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hQ_negPm_le_Pe.trans (hQ_negPe_le_epsE_plain.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_right_le (min_le_left _ _)) (by positivity)))
  have hZ_E_tcM : lv.Q ^ (-Pm) ≤ ε_tcM / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hQ_negPm_le_Pe.trans (hQ_negPe_le_epsE_plain.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_right_le (min_le_right _ _)) (by positivity)))
  have hu_E_base : C_sob3 * (M₀ * b) ≤ ε_E_small / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    (mul_le_mul_of_nonneg_left hM0b_le_QPe hCsob3_pos.le).trans
      ((mul_le_mul_of_nonneg_right (by linarith : C_sob3 ≤ C_sob3 + 1) (Real.rpow_pos_of_pos hQ_pos _).le).trans hQ_negPe_le_epsE)
  have hu_E_mqE : C_sob3 * (M₀ * b) ≤ ε_mqE / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hu_E_base.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_left_le (min_le_left _ _)) (by positivity))
  have hu_E_gf : C_sob3 * (M₀ * b) ≤ ε_gf / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hu_E_base.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_left_le (min_le_right _ _)) (by positivity))
  have hu_E_sp : C_sob3 * (M₀ * b) ≤ ε_sp / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hu_E_base.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_right_le (min_le_left _ _)) (by positivity))
  have hu_E_tcM : C_sob3 * (M₀ * b) ≤ ε_tcM / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) :=
    hu_E_base.trans (div_le_div_of_nonneg_right (by dsimp only [ε_E_small]; exact min_le_of_right_le (min_le_right _ _)) (by positivity))
  -- Coefficient compactness on `𝒦_cf := cfOf '' 𝒦` for `join_family`:
  let 𝒦_cf : Set Coeffs := cfOf '' 𝒦
  have h𝒦cf_ok : ∀ cf ∈ 𝒦_cf, cf.OK cr Cr lv lamf := by
    rintro _ ⟨x, hx, rfl⟩; exact (hOK x hx).1
  have h𝒦cf_comp : Coeffs.Compact (lv.se lamf) 𝒦_cf := by
    intro cn hcn
    choose xn hxn hcfn using hcn
    obtain ⟨x, hx, φ, hφ, hcf_t, _, _⟩ := hComp xn hxn
    refine ⟨cfOf x, ⟨x, hx, rfl⟩, φ, hφ, ?_⟩
    have heq : cn ∘ φ = fun n => cfOf (xn (φ n)) := funext fun n => (hcfn (φ n)).symm
    rwa [heq]
  -- Obtain the linear joined-solution family from `JoinFamily.join_family`:
  obtain ⟨Sol, hSol_std, hSol_diff, hSol_refl, hSol_cont⟩ :=
    hJoin lv lamf q Pv N Ap 𝒦_cf hL_ge_j hlv htuned hN hAp h𝒦cf_ok h𝒦cf_comp
  -- Mask `Z` to `univ ×ˢ S.P.E` so every `x ∈ 𝒦` has `Z_mask` periodic on `𝒥` and measurable everywhere:
  let Zm : ι → ℝ → ℝ × ℝ → ℝ := fun x s => maskE S.P (ZOf x s)
  -- Per-element basic facts for every `x ∈ 𝒦`:
  have hx_facts : ∀ x ∈ 𝒦,
      (cfOf x).s0 < lv.se lamf ∧
      ContinuousOn (cfOf x).lam (Icc (cfOf x).s0 0) ∧
      (∀ s ∈ Icc (cfOf x).s0 0,
        S.lamC / 2 ≤ (cfOf x).lam s ∧ (cfOf x).lam s ≤ lv.Q ^ (3000 : ℝ) ∧
        |(cfOf x).B s| ≤ lv.Q ^ (2000 : ℝ) ∧ |(cfOf x).Bhat s| ≤ lv.Q ^ (2000 : ℝ)) ∧
      (∀ s ∈ Icc (lv.se lamf) 0,
        Λ_J⁻¹ ≤ (cfOf x).lam s ∧ (cfOf x).lam s ≤ Λ_J ∧ |(cfOf x).Bhat s| ≤ Λ_J ∧
        PerX (N : ℝ) (ΦOf x s) ∧ FieldCmLe (m + 2) (ΦOf x s) Λ_J ∧
        PerX (N : ℝ) (Zm x s) ∧ CmLe S.P (m + 2) (Zm x s) ε_J_Z) ∧
      (∀ s ∈ Icc (cfOf x).s0 (lv.se lamf),
        PerX (N : ℝ) (Zm x s) ∧ CmLe S.P (m + 2) (Zm x s) (lv.Q ^ (-Pm))) ∧
      (∀ s ∈ Icc (cfOf x).s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        refRes ϱ k S.P (cfOf x) (ΦOf x) (Zm x) s p = refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x) s p) := by
    intro x hx
    obtain ⟨hcf, hZ_I, hΦ_I, hB_I, hk_I, hLate, hZ_c1, hΦ_c, hres_src, hres_bd⟩ := hOK x hx
    have hfr := hFreeze lv lamf (cfOf x) hL_ge_fr hlv hlamf_lo hlamf_hi.le hcf
    have hs0_lt_se : (cfOf x).s0 < lv.se lamf := by
      have hL1 : 0 < lv.L ^ (1 : ℝ) := Real.rpow_pos_of_pos hL_pos 1
      exact lt_trans hfr.2.2.2 (sub_lt_self _ hL1)
    obtain ⟨hs0_le0, hlam_c, hlam_bd⟩ := coeffs_lam_bounds hcr hlamf_pos hL_pos hlv hcf
    have hlam_B_all : ∀ s ∈ Icc (cfOf x).s0 0,
        S.lamC / 2 ≤ (cfOf x).lam s ∧ (cfOf x).lam s ≤ lv.Q ^ (3000 : ℝ) ∧
        |(cfOf x).B s| ≤ lv.Q ^ (2000 : ℝ) ∧ |(cfOf x).Bhat s| ≤ lv.Q ^ (2000 : ℝ) := by
      intro s hs
      obtain ⟨hlo, hhi⟩ := hlam_bd s hs
      have hhi' : (cfOf x).lam s ≤ lv.Q ^ (3000 : ℝ) := by
        rw [show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hhi
      have hB_s := hcf.B_bd s hs
      have hB_nn : 0 ≤ (cfOf x).B s := le_trans (by positivity) hB_s.1
      have hsqrt_le : √((cfOf x).lam s) ≤ lv.Q ^ (1500 : ℝ) := by
        have h1 : √((cfOf x).lam s) ≤ √(lv.Q ^ (3000 : ℝ)) := Real.sqrt_le_sqrt hhi'
        have h2 : √(lv.Q ^ (3000 : ℝ)) = lv.Q ^ (1500 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_pos.le]; norm_num
        linarith
      have hB_abs : |(cfOf x).B s| ≤ lv.Q ^ (1500 : ℝ) := by
        rw [abs_of_nonneg hB_nn]
        calc (cfOf x).B s ≤ Cr * √((cfOf x).lam s) / lv.Q := hB_s.2
          _ ≤ max Cr 0 * lv.Q ^ (1500 : ℝ) / lv.Q := by
              gcongr; exact le_max_left _ _
          _ ≤ lv.Q * lv.Q ^ (1500 : ℝ) / lv.Q := by gcongr; linarith [hQ_ge_Cr]
          _ = lv.Q ^ (1500 : ℝ) := by field_simp [hQ_pos.ne']
      have hB_2000 : |(cfOf x).B s| ≤ lv.Q ^ (2000 : ℝ) :=
        hB_abs.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num))
      have hBhat_2000 : |(cfOf x).Bhat s| ≤ lv.Q ^ (2000 : ℝ) := by
        have hcl := hcf.Bhat_close s hs
        have hexp1 : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ 1 := by
          have hl_pos : 0 < lv.l := by rw [hlv.l_eq]; positivity
          have hr_nn : 0 ≤ lv.l ^ (1 / 10 : ℝ) := Real.rpow_nonneg hl_pos.le _
          exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr_nn) (by norm_num))
        have h1500_le : lv.Q ^ (1500 : ℝ) + 1 ≤ lv.Q ^ (2000 : ℝ) := by
          have hq1 : lv.Q ^ (1500 : ℝ) * 2 ≤ lv.Q ^ (2000 : ℝ) := by
            calc lv.Q ^ (1500 : ℝ) * 2 ≤ lv.Q ^ (1500 : ℝ) * lv.Q ^ (500 : ℝ) := by
                  gcongr
                  calc (2 : ℝ) ≤ lv.Q := hQ_ge2
                    _ = lv.Q ^ (1 : ℝ) := (Real.rpow_one _).symm
                    _ ≤ lv.Q ^ (500 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ_ge1 (by norm_num)
              _ = lv.Q ^ (2000 : ℝ) := by rw [← Real.rpow_add hQ_pos]; norm_num
          have h15_ge1 : 1 ≤ lv.Q ^ (1500 : ℝ) := Real.one_le_rpow hQ_ge1 (by norm_num)
          linarith
        have htri : |(cfOf x).Bhat s| ≤ |(cfOf x).B s| + |(cfOf x).Bhat s - (cfOf x).B s| := by
          have := abs_add_le ((cfOf x).B s) ((cfOf x).Bhat s - (cfOf x).B s); simpa using this
        linarith
      exact ⟨hlamf_lo.trans hlo, hhi', hB_2000, hBhat_2000⟩
    have hJ_all : ∀ s ∈ Icc (lv.se lamf) 0,
        Λ_J⁻¹ ≤ (cfOf x).lam s ∧ (cfOf x).lam s ≤ Λ_J ∧ |(cfOf x).Bhat s| ≤ Λ_J ∧
        PerX (N : ℝ) (ΦOf x s) ∧ FieldCmLe (m + 2) (ΦOf x s) Λ_J ∧
        PerX (N : ℝ) (Zm x s) ∧ CmLe S.P (m + 2) (Zm x s) ε_J_Z := by
      intro s hs
      obtain ⟨hΦ_per, bΦ, hΦ_cm, hcoef⟩ := hLate.coef s hs
      have hbΦ_nn : 0 ≤ bΦ := by
        have h0 := hΦ_cm.2 0 (Nat.zero_le _) (0, 0)
        exact le_trans (norm_nonneg _) h0
      have hlam_diff : |(cfOf x).lam s - lamf| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg ((cfOf x).Bhat s)]
      have hBh_bd : |(cfOf x).Bhat s| ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg ((cfOf x).lam s - lamf)]
      have hbΦ_bd : bΦ ≤ 1 / lv.L ^ 28 := by linarith [abs_nonneg ((cfOf x).lam s - lamf), abs_nonneg ((cfOf x).Bhat s)]
      have hlam_loJ : Λ_J⁻¹ ≤ (cfOf x).lam s := by
        have h1 : S.lamC / 4 ≤ (cfOf x).lam s := by
          have := (abs_le.1 (hlam_diff.trans (hL28_le_lam.trans (min_le_left _ _)))).1; linarith
        exact hΛJ_inv.trans h1
      have hlam_hiJ : (cfOf x).lam s ≤ Λ_J := by
        have h1 : (cfOf x).lam s ≤ S.lamC + 1 := by
          have := (abs_le.1 (hlam_diff.trans (hL28_le_lam.trans (min_le_right _ _)))).2; linarith
        exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      have hBh_J : |(cfOf x).Bhat s| ≤ Λ_J :=
        hBh_bd.trans ((hL28_le_lam.trans (min_le_right _ _)).trans hΛJ_ge1)
      have hΦ_J : FieldCmLe (m + 2) (ΦOf x s) Λ_J :=
        ⟨hΦ_cm.1, fun r hr z => (hΦ_cm.2 r hr z).trans
          (hbΦ_bd.trans ((hL28_le_lam.trans (min_le_right _ _)).trans hΛJ_ge1))⟩
      obtain ⟨Z₁, Z₂, hsp⟩ := hLate.split
      obtain ⟨heq, ⟨a₁, b₁, hZ₁_form⟩, hZ₁_cm, hZ₂_per, hZ₂_cm⟩ := hsp s hs
      have hZ₁_per : PerX (N : ℝ) (Z₁ s) := fun q => by
        rw [hZ₁_form, hZ₁_form]
        have h2πN : q.1 + 2 * π * (N : ℝ) = q.1 + (N : ℕ) * (2 * π) := by ring
        rw [h2πN, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      have hZm_per : PerX (N : ℝ) (Zm x s) := fun q => by
        dsimp only [Zm, maskE]
        by_cases h : q.2 ∈ S.P.E
        · simp only [h, ↓reduceIte]
          have h1 := heq (q.1 + 2 * π * (N : ℝ), q.2) h
          have h2 := heq q h
          have hp1 := hZ₁_per q
          have hp2 := hZ₂_per q
          linarith
        · simp only [h, ↓reduceIte]
      have hZm_cm : CmLe S.P (m + 2) (Zm x s) ε_J_Z := by
        have hsum := cmLe_add hP hZ₁_cm hZ₂_cm
        have hcongr : CmLe S.P (m + 2) (Zm x s) (C₀ / lv.L ^ 22 + 1 / lv.L ^ 28) :=
          cmLe_congr hP (fun q hq => by dsimp only [Zm]; rw [maskE_eq_of_mem hq.2]; exact (heq q hq.2).symm) hsum
        refine cmLe_mono_C ?_ hcongr
        have h22_le_28 : lv.L ^ 22 ≤ lv.L ^ 28 := pow_le_pow_right₀ hL_ge1 (by omega)
        have h1 : 1 / lv.L ^ 28 ≤ 1 / lv.L ^ 22 := one_div_le_one_div_of_le (by positivity) h22_le_28
        have h2 : C₀ / lv.L ^ 22 ≤ max C₀ 0 / lv.L ^ 22 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        calc C₀ / lv.L ^ 22 + 1 / lv.L ^ 28
            ≤ max C₀ 0 / lv.L ^ 22 + 1 / lv.L ^ 22 := add_le_add h2 h1
          _ = (max C₀ 0 + 1) / lv.L ^ 22 := by ring
          _ ≤ ε_J_Z := hL22_le
      exact ⟨hlam_loJ, hlam_hiJ, hBh_J, hΦ_per, hΦ_J, hZm_per, hZm_cm⟩
    have hZ_I_m : ∀ s ∈ Icc (cfOf x).s0 (lv.se lamf),
        PerX (N : ℝ) (Zm x s) ∧ CmLe S.P (m + 2) (Zm x s) (lv.Q ^ (-Pm)) := fun s hs =>
      ⟨maskE_perX (hZ_I s hs).1, maskE_cmLe hP (hZ_I s hs).2⟩
    have hres_eq : ∀ s ∈ Icc (cfOf x).s0 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        refRes ϱ k S.P (cfOf x) (ΦOf x) (Zm x) s p = refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x) s p := by
      intro s _ p hp
      unfold refRes
      have hgf := graphF_congr_E ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s)
        (Z₁ := Zm x s) (Z₂ := ZOf x s) (fun q hq => maskE_eq_of_mem hq) hp
      have hfun : (fun σ => Zm x σ p) = fun σ => ZOf x σ p := funext fun σ => maskE_eq_of_mem hp
      rw [hgf, hfun]
    exact ⟨hs0_lt_se, hlam_c, hlam_B_all, hJ_all, hZ_I_m, hres_eq⟩
  -- For each `x ∈ 𝒦`, obtain `pt0 x : EarlyPert` from `linF_early_explicit` on `Zm x`:
  have hpt0_ex : ∀ x ∈ 𝒦, ∃ pt0 : EarlyPert,
      (∀ s p, pt0.csm s p = (cfOf x).lam s *
        (graphAZ ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) p -
          (stripU S.P p.2 + (cfOf x).B s * p.2))) ∧
      (∀ s p, pt0.cr s p = 0) ∧
      pt0.OK N S.P m (Icc (cfOf x).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
      ∀ s ∈ Icc (cfOf x).s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
        ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          linF ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) f p =
            flatL ϱ S.P ((cfOf x).lam s) ((cfOf x).B s) f p - pt0.csm s p * dx f p + pt0.R s f p := by
    intro x hx
    obtain ⟨hcf, _, hΦ_I, hB_I, hk_I, _, hZ_c1, hΦ_c, _, _⟩ := hOK x hx
    obtain ⟨hs0_lt_se, _, _, _, hZm_I, _⟩ := hx_facts x hx
    have hPm_ge : P2_lin ≤ Pm := le_max_left _ _
    have hQ_mono : lv.Q ^ (-Pm) ≤ lv.Q ^ (-P2_lin) :=
      Real.rpow_le_rpow_of_exponent_le hQ_ge1 (neg_le_neg hPm_ge)
    have hkind2 : KindOK (1 / lv.Q ^ (-P2_lin)) k := by
      cases k with
      | none => trivial
      | some d =>
        have hdiv : 1 / lv.Q ^ (-P2_lin) ≤ 1 / lv.Q ^ (-Pm) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hQ_pos _) hQ_mono
        exact hdiv.trans hk_I
    have hΦ_cont0 : Continuous (fun a : ℝ × (ℝ × ℝ) => ΦOf x a.1 a.2) :=
      continuous_of_iteratedFDeriv_zero (hΦ_c 0 (Nat.zero_le _))
    have hmeas : ∀ p : ℝ × ℝ,
        AEStronglyMeasurable (fun s => Zm x s p) (volume.restrict (Icc (cfOf x).s0 (lv.se lamf))) ∧
        AEStronglyMeasurable (fun s => ΦOf x s p) (volume.restrict (Icc (cfOf x).s0 (lv.se lamf))) := by
      intro p
      refine ⟨maskE_aestronglyMeasurable (fun q hq => ?_) p,
        (hΦ_cont0.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable⟩
      have hsub : Icc (cfOf x).s0 (lv.se lamf) ⊆ Icc (cfOf x).s0 0 := Icc_subset_Icc_right hse_neg.le
      exact (hZ_c1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨hsub hs, trivial, hq⟩).aestronglyMeasurable measurableSet_Icc
    exact hLinE lv lamf N (cfOf x) k (ΦOf x) (Zm x) hL_ge_lin hlv hlamf_lo hlamf_hi hN hcf
      (fun s hs => ⟨(hZm_I s hs).1, cmLe_mono_C hQ_mono (hZm_I s hs).2⟩)
      (fun s hs => ⟨(hΦ_I s hs).1, ⟨(hΦ_I s hs).2.1, fun r hr z => ((hΦ_I s hs).2.2 r hr z).trans hQ_mono⟩⟩)
      (fun s hs => (hB_I s hs).trans hQ_mono) hkind2 hmeas
  let pt0Of : ι → EarlyPert := fun x =>
    if hx : x ∈ 𝒦 then (hpt0_ex x hx).choose else ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  have hpt0_spec : ∀ x ∈ 𝒦,
      (∀ s p, (pt0Of x).csm s p = (cfOf x).lam s *
        (graphAZ ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) p -
          (stripU S.P p.2 + (cfOf x).B s * p.2))) ∧
      (∀ s p, (pt0Of x).cr s p = 0) ∧
      (pt0Of x).OK N S.P m (Icc (cfOf x).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
      ∀ s ∈ Icc (cfOf x).s0 (lv.se lamf), ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N S.P (m - 1) f A →
        ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          linF ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) f p =
            flatL ϱ S.P ((cfOf x).lam s) ((cfOf x).B s) f p - (pt0Of x).csm s p * dx f p + (pt0Of x).R s f p := by
    intro x hx; simp only [pt0Of, hx, ↓reduceDIte]; exact (hpt0_ex x hx).choose_spec
  -- Banach space `X`, closed invariant ball `B`, and closed oddness set `S_odd`:
  let X := C(Icc (0 : ℝ) 1, CylHmSub N S.P (m - 1)) × C(Icc (lv.se lamf) 0, CylHmSub N S.P (m - 1))
  let B : Set X := {w : X |
    w.1 ⟨1, zero_le_one, le_rfl⟩ = w.2 ⟨lv.se lamf, le_rfl, hse_neg.le⟩ ∧
    (∀ τ : Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P m (cylHmRep (w.1 τ)) b) ∧
    (∀ s : Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P m (cylHmRep (w.2 s)) b)}
  let S_odd : Set X := {w : X |
    (∀ τ : Icc (0 : ℝ) 1, OddGraph (cylHmRep (w.1 τ))) ∧
    (∀ s : Icc (lv.se lamf) 0, OddGraph (cylHmRep (w.2 s)))}
  have hB_closed : IsClosed B := isClosed_joinedBall hN hP (by omega : 2 ≤ m - 1) hse_neg.le
  have h0B : (0 : X) ∈ B := by
    refine ⟨rfl, fun τ => ?_, fun s => ?_⟩
    · show HmLe (N : ℝ) S.P m (cylHmRep (0 : CylHmSub N S.P (m - 1))) b
      rw [cylHmRep_zero hN hP (by omega : 2 ≤ m - 1)]; exact HmLe_zero_fun _ _ _ _
    · show HmLe (N : ℝ) S.P m (cylHmRep (0 : CylHmSub N S.P (m - 1))) b
      rw [cylHmRep_zero hN hP (by omega : 2 ≤ m - 1)]; exact HmLe_zero_fun _ _ _ _
  have hSodd_closed : IsClosed S_odd := isClosed_joinedOdd hN hP (by omega : 2 ≤ m - 1)
  have h0Sodd : (0 : X) ∈ S_odd := by
    refine ⟨fun τ => ?_, fun s => ?_⟩
    · show OddGraph (cylHmRep (0 : CylHmSub N S.P (m - 1)))
      rw [cylHmRep_zero hN hP (by omega : 2 ≤ m - 1)]; intro q; simp
    · show OddGraph (cylHmRep (0 : CylHmSub N S.P (m - 1)))
      rw [cylHmRep_zero hN hP (by omega : 2 ≤ m - 1)]; intro q; simp
  -- Decoded curve `uOf x w` and associated masked transport / nonlinear source:
  let uOf : ι → X → ℝ → ℝ × ℝ → ℝ := fun x w => decodeWstar lv lamf α₀ (cfOf x).s0 w
  let tcOf : ι → X → ℝ → ℝ × ℝ → ℝ := fun x w s =>
    maskE S.P (transportCoeff ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s))
  let ptOf : ι → X → EarlyPert := fun x w =>
    restrictEarlyPertE S.P ⟨(pt0Of x).csm, tcOf x w, (pt0Of x).R⟩
  let rfOf : ι → X → LateRef := fun x w =>
    ⟨k, (cfOf x).lam, (cfOf x).Bhat, ΦOf x, Zm x, tcOf x w⟩
  let FOf : ι → X → ℝ → ℝ × ℝ → ℝ := fun x w s p =>
    refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x) s p +
      maskE S.P (quadQ ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s)) p
  let vOf : ι → X → ℝ → ℝ × ℝ → ℝ := fun x w => Sol (cfOf x) (ptOf x w) (rfOf x w) (FOf x w)
  -- Helper: properties of `uOf x w`, `ptOf x w`, `rfOf x w`, `FOf x w`, and `vOf x w` for `x ∈ 𝒦`, `w ∈ B`
  -- via `joined_ball_props_one`:
  have hQ_negPm_le_Pq0 : lv.Q ^ (-Pm) ≤ lv.Q ^ (-Pq_e) :=
    hQ_negPm_le_Pe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))
  have hM0b_le_Pq0 : M₀ * b ≤ lv.Q ^ (-Pq_e) :=
    hM0b_le_QPe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))
  have hB_props : ∀ x ∈ 𝒦, ∀ w ∈ B,
      (∀ s ∈ Icc (cfOf x).s0 0,
        HmGraph N S.P m (uOf x w s) (lv.Wstar lamf α₀ s * b) ∧
        HmGraph N S.P m (uOf x w s) (M₀ * b) ∧
        CmLe S.P 3 (uOf x w s) (C_sob3 * (M₀ * b))) ∧
      (ptOf x w).OK N S.P m (Icc (cfOf x).s0 (lv.se lamf)) (lv.Q ^ (-Pm_j)) ∧
      (rfOf x w).OK N S.P m (Icc (lv.se lamf) 0) lv lamf C₀ (lv.L ^ (-Pm_j)) ∧
      Src N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (FOf x w) ∧
      WHmLe N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (FOf x w) (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2) ∧
      WHmLe N S.P m (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀) (vOf x w) b ∧
      HmContOn (N : ℝ) S.P (m - 1) (Icc (cfOf x).s0 (lv.se lamf)) (vOf x w) ∧
      HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0) (vOf x w) := by
    intro x hx w hw
    obtain ⟨hcf, _, hΦ_I, _, _, hLate, hZ_c1, hΦ_c, hres_src, hres_bd⟩ := hOK x hx
    obtain ⟨hs0_lt_se, hlam_c, hlam_B_all, hJ_all, hZm_I, _⟩ := hx_facts x hx
    obtain ⟨hpt0_csm, _, hpt0_ok, hpt0_lin⟩ := hpt0_spec x hx
    exact joined_ball_props_one hP hN hm hα₀ hL_ge1 hQ_ge2 hlamf_pos hse_neg hlamC hd0_nn hb_nn rfl
      hΛJ_ge1 (le_max_left _ _) rfl (le_max_left _ _) (le_max_left _ _) hQ_ge_Cqb hQP_e hQP_t hQP_self
      hM0b_le_Pq0 hM0b_qb hM0b_spJ hM0b_tcMJ hM0b_mqJ hu_E_sp hu_E_tcM hu_E_mqE
      (fun f A hA hf => hSob3 N f A hN hA hf)
      (fun lam Bhat Φ Z hlo hhi hBh hΦp hΦc hZp hZc =>
        (hQuadE lv.Q N lam Bhat k Φ Z hQ_ge2 hN hlo hhi hBh hk_dqe hΦp hΦc hZp hZc).1)
      (fun lam Bhat Φ Z href f η hη_nn hη_le hf =>
        hQuadJb N lam Bhat k Φ Z f η hN1 hk_dqb href hη_nn hη_le hf)
      (fun hlp hM hlM hΦ hZp hup hZc huc1 huc hAZ =>
        hSpCont hN hk_dsp hlp hM hlM hΦ hZp hup
          (cmLe_mono_C (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) hZc) huc1
          (cmLe_mono_C (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) huc) hAZ)
      (fun hlo hhi hBh hZp hZc hΦc => (hAzJ hN1 hk_dazJ hlo hhi hBh hZp hZc hΦc).1)
      (fun hlo hhi hAu hlc hBc hlb hΦc hZc hZ3 hu3 huhc p hp =>
        hTcM hN hk_dtcM hlo hhi hAu hlc hBc hlb hΦc hZc hZ3 hu3 huhc p hp)
      (fun hab hlo hhi hδ hAu hlc hBhc hBc hlb hΦc hZc hdxZc hZ3 hu3 huhc hpt hlin p hp =>
        hMqE hN hk_dmqE hab hlo hhi hδ hAu hlc hBhc hBc hlb hΦc hZc hdxZc hZ3 hu3 huhc hpt hlin p hp)
      (fun hab hAu hlc hBhc hall hΦc hZc hdxZc hu3 huhc p hp =>
        hMqJ hN hk_dmqJ hab hAu hlc hBhc hall hΦc hZc hdxZc hu3 huhc p hp)
      (fun hkeq hab hcr hg hF hall hFall hgall hmild =>
        hMcJ hN (by rw [hkeq]; exact hk_dmcJ) hab hcr hg hF hall hFall hgall hmild)
      (Sol := Sol (cfOf x)) hs0_lt_se hlam_c hcf.Bhat_cont hcf.B_cont hlam_B_all
      (fun s hs => ⟨(hΦ_I s hs).1, ⟨(hΦ_I s hs).2.1, fun r hr z => ((hΦ_I s hs).2.2 r hr z).trans hQ_negPm_le_Pq0⟩,
        (hZm_I s hs).1, cmLe_mono_C hQ_negPm_le_Pq0 (hZm_I s hs).2,
        cmLe_mono_C (by
          have h1 : lv.Q ^ (-Pm) ≤ min (min ε_sp ε_tcM) ε_mqE / (2 * (lv.Q ^ (3000 : ℝ)) ^ 3) := by
            rw [le_div_iff₀ (by positivity)]
            exact le_min (le_min ((le_div_iff₀ (by positivity)).1 hZ_E_sp) ((le_div_iff₀ (by positivity)).1 hZ_E_tcM))
              ((le_div_iff₀ (by positivity)).1 hZ_E_mqE)
          exact h1) (cmLe_mono_order (by omega : 3 ≤ m + 2) (hZm_I s hs).2)⟩)
      (fun s hs => by
        obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, hZmc⟩ := hJ_all s hs
        refine ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, cmLe_mono_C ?_ hZmc⟩
        refine le_min (le_min hεJZ_qb hεJZ_azJ) (le_min (le_min hεJZ_mqJ hεJZ_mcJ) ?_)
        rw [le_div_iff₀ (by positivity)]
        exact le_min ((le_div_iff₀ (by positivity)).1 hεJZ_sp) ((le_div_iff₀ (by positivity)).1 hεJZ_tcM))
      hLate hZ_c1 (continuous_of_iteratedFDeriv_zero (hΦ_c 0 (Nat.zero_le _)))
      hres_src hres_bd hpt0_csm hpt0_ok hpt0_lin
      (fun pt rf hpt hrf F hF =>
        let hs := hSol_std (cfOf x) ⟨x, hx, rfl⟩ pt rf hpt hrf F F hF hF
        ⟨hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun A hA => hs.2.2.2.2.2.2 m A (Or.inr rfl) hA⟩)
      hw.1 hw.2.1 hw.2.2
  -- Define the iteration map `T : ι → X → X` on `𝒦 × B`:
  have hT_mk : ∀ x ∈ 𝒦, ∀ w ∈ B,
      (∀ τ ∈ Icc (0 : ℝ) 1, ∃ A ≥ 0, HmLe (N : ℝ) S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ) p) A) ∧
      HmContOn (N : ℝ) S.P (m - 1) (Icc (0 : ℝ) 1)
        (fun τ p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ) p) ∧
      (∀ s ∈ Icc (lv.se lamf) 0, ∃ A ≥ 0, HmLe (N : ℝ) S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ s)⁻¹ * vOf x w s p) A) ∧
      HmContOn (N : ℝ) S.P (m - 1) (Icc (lv.se lamf) 0)
        (fun s p => (lv.Wstar lamf α₀ s)⁻¹ * vOf x w s p) := by
    intro x hx w hw
    obtain ⟨_, _, _, _, _, hv_whm, hv_hcI, hv_hcJ⟩ := hB_props x hx w hw
    have hs0_lt_se := (hx_facts x hx).1
    have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
    have hW_inv_c : Continuous (fun s => (lv.Wstar lamf α₀ s)⁻¹) :=
      (Wstar_continuous lv lamf α₀ hα₀.le hL_pos.le).inv₀ fun s => (hW_pos s).ne'
    have htimeI_mem : ∀ τ ∈ Icc (0 : ℝ) 1, timeI (cfOf x).s0 (lv.se lamf) τ ∈ Icc (cfOf x).s0 (lv.se lamf) :=
      fun _ hτ => timeI_mem_Icc hs0_lt_se.le hτ
    have htimeI_cont : ContinuousOn (timeI (cfOf x).s0 (lv.se lamf)) (Icc (0 : ℝ) 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    have hv_I_bd : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ) p) b := by
      intro τ hτ
      have ht := htimeI_mem τ hτ
      have h1 := HmLe_smul (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ))⁻¹
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ⟨ht.1, ht.2.trans hse_neg.le⟩))
      rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at h1
      exact h1
    have hv_J_bd : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ s)⁻¹ * vOf x w s p) b := by
      intro s hs
      have h1 := HmLe_smul (lv.Wstar lamf α₀ s)⁻¹
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩))
      rw [abs_of_pos (inv_pos.2 (hW_pos s)), mul_left_comm, inv_mul_cancel₀ (hW_pos s).ne', mul_one] at h1
      exact h1
    have hM0_bd_I : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P (m - 1)
        (vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ)) (M₀ * b) := by
      intro τ hτ
      have ht := htimeI_mem τ hτ
      have hW_le := Wstar_le_exp_logQ_sq lv lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ) hα₀.le hL_pos hlamf_pos (ht.2.trans hse_neg.le)
      exact HmLe_mono_C (mul_nonneg hb_nn (hW_pos _).le)
        (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left hW_le hb_nn)
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm _ ⟨ht.1, ht.2.trans hse_neg.le⟩))
    have hM0_bd_J : ∀ s ∈ Icc (lv.se lamf) 0, HmLe (N : ℝ) S.P (m - 1) (vOf x w s) (M₀ * b) := by
      intro s hs
      have hW_le := Wstar_le_exp_logQ_sq lv lamf α₀ s hα₀.le hL_pos hlamf_pos hs.2
      exact HmLe_mono_C (mul_nonneg hb_nn (hW_pos s).le)
        (by rw [mul_comm M₀ b]; exact mul_le_mul_of_nonneg_left hW_le hb_nn)
        (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩))
    refine ⟨fun τ hτ => ⟨b, hb_nn, hv_I_bd τ hτ⟩,
      hmContOn_smul_continuousOn hN_pos hP (mul_nonneg hM0_pos.le hb_nn)
        (hW_inv_c.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn hM0_bd_I
        (hmContOn_comp_continuousOn htimeI_cont htimeI_mem hv_hcI),
      fun s hs => ⟨b, hb_nn, hv_J_bd s hs⟩,
      hmContOn_smul_continuousOn hN_pos hP (mul_nonneg hM0_pos.le hb_nn)
        hW_inv_c.continuousOn hM0_bd_J hv_hcJ⟩
  let T : ι → X → X := fun x w =>
    if h : x ∈ 𝒦 ∧ w ∈ B then
      (contCylMk hN hP _ (hT_mk x h.1 w h.2).1 (hT_mk x h.1 w h.2).2.1,
       contCylMk hN hP _ (hT_mk x h.1 w h.2).2.2.1 (hT_mk x h.1 w h.2).2.2.2)
    else 0
  have hT_eval : ∀ x ∈ 𝒦, ∀ w ∈ B,
      (∀ τ : Icc (0 : ℝ) 1, (T x w).1 τ = cylHmOfFn N S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ.1))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ.1) p)) ∧
      (∀ s : Icc (lv.se lamf) 0, (T x w).2 s = cylHmOfFn N S.P (m - 1)
        (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * vOf x w s.1 p)) := by
    intro x hx w hw
    have h : x ∈ 𝒦 ∧ w ∈ B := ⟨hx, hw⟩
    simp only [T, h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  -- (1) Self-map `T x w ∈ B` and first-step bound `‖T x 0‖ ≤ b`:
  have hself : ∀ x ∈ 𝒦, ∀ w ∈ B, T x w ∈ B := by
    intro x hx w hw
    obtain ⟨_, hpt_ok, hrf_ok, hF_src, _, hv_whm, _, _⟩ := hB_props x hx w hw
    have hs0_lt_se := (hx_facts x hx).1
    have hF_src_m1 := Src_mono_m (Nat.sub_le m 1) hF_src
    have hsol := hSol_std (cfOf x) ⟨x, hx, rfl⟩ (ptOf x w) (rfOf x w) hpt_ok hrf_ok (FOf x w) (FOf x w) hF_src_m1 hF_src_m1
    have hW_pos : ∀ s, 0 < lv.Wstar lamf α₀ s := fun s => Wstar_pos lv lamf α₀ s
    obtain ⟨hT1, hT2⟩ := hT_eval x hx w hw
    refine ⟨?_, ?_, ?_⟩
    · rw [hT1, hT2]
      have h1 : timeI (cfOf x).s0 (lv.se lamf) 1 = lv.se lamf := by unfold timeI; ring
      simp only [h1]
    · intro τ
      rw [hT1 τ]
      have ht : timeI (cfOf x).s0 (lv.se lamf) τ.1 ∈ Icc (cfOf x).s0 0 :=
        timeI_mem_Icc_zero hs0_lt_se.le hse_neg.le τ.2
      have hhm : HmLe (N : ℝ) S.P m
          (fun p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ.1))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ.1) p) b := by
        have h1 := HmLe_smul (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ.1))⁻¹ (hv_whm _ ht)
        rw [abs_of_pos (inv_pos.2 (hW_pos _)), mul_left_comm, inv_mul_cancel₀ (hW_pos _).ne', mul_one] at h1
        exact h1
      have hcont_sc : ContinuousOn (fun p => (lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ.1))⁻¹ * vOf x w (timeI (cfOf x).s0 (lv.se lamf) τ.1) p) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hsol.2.1.cont _ ht)
      have heq := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun q => congrArg ((lv.Wstar lamf α₀ (timeI (cfOf x).s0 (lv.se lamf) τ.1))⁻¹ * ·) (hsol.2.1.per _ ht q))
        hcont_sc (HmLe_mono_m (Nat.sub_le m 1) hhm)
      exact HmLe_congr_E (fun p hp => (heq ⟨trivial, hp⟩).symm) hhm
    · intro s
      rw [hT2 s]
      have hs : s.1 ∈ Icc (cfOf x).s0 0 := ⟨hs0_lt_se.le.trans s.2.1, s.2.2⟩
      have hhm : HmLe (N : ℝ) S.P m (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * vOf x w s.1 p) b := by
        have h1 := HmLe_smul (lv.Wstar lamf α₀ s.1)⁻¹ (hv_whm s.1 hs)
        rw [abs_of_pos (inv_pos.2 (hW_pos s.1)), mul_left_comm, inv_mul_cancel₀ (hW_pos s.1).ne', mul_one] at h1
        exact h1
      have hcont_sc : ContinuousOn (fun p => (lv.Wstar lamf α₀ s.1)⁻¹ * vOf x w s.1 p) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hsol.2.1.cont s.1 hs)
      have heq := cylHmRep_ofFn_eq_of_continuousOn hN hP (by omega : 2 ≤ m - 1) hb_nn
        (fun q => congrArg ((lv.Wstar lamf α₀ s.1)⁻¹ * ·) (hsol.2.1.per s.1 hs q))
        hcont_sc (HmLe_mono_m (Nat.sub_le m 1) hhm)
      exact HmLe_congr_E (fun p hp => (heq ⟨trivial, hp⟩).symm) hhm
  have hfirst : ∀ x ∈ 𝒦, ‖T x 0‖ ≤ b := by
    intro x hx
    have hmem := hself x hx 0 h0B
    rw [Prod.norm_def]
    refine max_le ((contCyl_norm_le_iff hb_nn _).2 fun τ => ?_) ((contCyl_norm_le_iff hb_nn _).2 fun s => ?_)
    · rw [← cylHmOfFn_rep hN hP (by omega : 2 ≤ m - 1) ((T x 0).1 τ)]
      exact (cylHmOfFn_spec hN hP hb_nn (HmLe_mono_m (Nat.sub_le m 1) (hmem.2.1 τ))).2
    · rw [← cylHmOfFn_rep hN hP (by omega : 2 ≤ m - 1) ((T x 0).2 s)]
      exact (cylHmOfFn_spec hN hP hb_nn (HmLe_mono_m (Nat.sub_le m 1) (hmem.2.2 s))).2
  -- (2) `1/2`-contraction in `X` (`H^{m-1}` norm) via `joined_contraction_one`:
  have hQ_negPm_le_Pq : lv.Q ^ (-Pm) ≤ lv.Q ^ (-Pq_e) :=
    hQ_negPm_le_Pe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))
  have hQ_negPm_le_PtcE : lv.Q ^ (-Pm) ≤ lv.Q ^ (-P_tcE) :=
    hQ_negPm_le_Pe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hQ_negPm_le_PepE : lv.Q ^ (-Pm) ≤ lv.Q ^ (-P_epE) :=
    hQ_negPm_le_Pe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hQ_negPm_le_PoddE : lv.Q ^ (-Pm) ≤ lv.Q ^ (-P_oddE) :=
    hQ_negPm_le_Pe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hM0b_le_Pq : M₀ * b ≤ lv.Q ^ (-Pq_e) :=
    hM0b_le_QPe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg ((le_max_left _ _).trans (le_max_right _ _))))
  have hM0b_le_PtcE : M₀ * b ≤ lv.Q ^ (-P_tcE) :=
    hM0b_le_QPe.trans (Real.rpow_le_rpow_of_exponent_le hQ_ge1
      (neg_le_neg (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))))
  have hcontr : ∀ x ∈ 𝒦, ∀ w₁ ∈ B, ∀ w₂ ∈ B, ‖T x w₁ - T x w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
    intro x hx w₁ hw₁ w₂ hw₂
    obtain ⟨hu₁, hpt₁, hrf₁, hF₁_src, _, hv₁_whm, _, _⟩ := hB_props x hx w₁ hw₁
    obtain ⟨hu₂, hpt₂, hrf₂, hF₂_src, _, hv₂_whm, hv₂_hcI, hv₂_hcJ⟩ := hB_props x hx w₂ hw₂
    obtain ⟨hs0_lt_se, _, hlam_B_all, hJ_all, hZm_I, _⟩ := hx_facts x hx
    exact joined_contraction_one hP hN hm hα₀ hL_pos hQ_ge2 hlamf_pos hse_neg hb_nn rfl
      hΛJ_ge1 (le_max_left _ _) rfl hQ_ge_Cqd hCalg_pos.le hQ_ge_alg hM0b_le_Pq hM0b_qd hQP_diff
      (fun lam Bhat Φ Z hlo hhi hBh hΦp hΦc hZp hZc =>
        (hQuadE lv.Q N lam Bhat k Φ Z hQ_ge2 hN hlo hhi hBh hk_dqe hΦp hΦc hZp hZc).2)
      (fun lam Bhat Φ Z href f g η ζ hη_nn hη_le hf hg hfg =>
        hQuadJd N lam Bhat k Φ Z f g η ζ hN1 hk_dqd href hη_nn hη_le hf hg hfg)
      (fun hA hB hg hf => hAlg hN hA hB hg hf)
      (Sol := Sol (cfOf x)) hs0_lt_se
      (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1,
        (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1, (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.2.2⟩)
      (fun s hs => ⟨((hOK x hx).2.2.1 s hs).1,
        ⟨((hOK x hx).2.2.1 s hs).2.1, fun r hr z => (((hOK x hx).2.2.1 s hs).2.2 r hr z).trans hQ_negPm_le_Pq⟩,
        (hZm_I s hs).1, cmLe_mono_C hQ_negPm_le_Pq (hZm_I s hs).2⟩)
      (fun s hs => by
        obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, hZmc⟩ := hJ_all s hs
        exact ⟨hlo, hhi, hBh, hΦc, hΦp, hZmp, cmLe_mono_C hεJZ_qd hZmc⟩)
      (fun pt rf hpt hrf F hF =>
        let hs := hSol_std (cfOf x) ⟨x, hx, rfl⟩ pt rf hpt hrf F F hF hF
        ⟨hs.2.1, fun A hA => hs.2.2.2.2.2.2 (m - 1) A (Or.inl rfl) hA⟩)
      (fun pt₁ pt₂ rf₁ rf₂ F₁ F₂ ΔF hpt₁' hpt₂' hrf₁' hrf₂' hF₁' hF₂' hΔF' =>
        hSol_diff (cfOf x) ⟨x, hx, rfl⟩ pt₁ pt₂ rf₁ rf₂ F₁ F₂ ΔF hpt₁' hpt₂' hrf₁' hrf₂' hF₁' hF₂' hΔF')
      hw₁.1 hw₂.1 (fun s hs => (hu₁ s hs).2.1) (fun s hs => (hu₂ s hs).2.1)
      hpt₁ hpt₂ hrf₁ hrf₂ hF₁_src hF₂_src hv₁_whm hv₂_whm hv₂_hcI hv₂_hcJ
      (hT_eval x hx w₁ hw₁) (hT_eval x hx w₂ hw₂)
  -- (3) Sequential continuity of `(x, w) ↦ T x w` on `𝒦 × B`:
  let Conv : (ℕ → ι) → ι → Prop := fun xn x =>
    Coeffs.Tendsto (lv.se lamf) (fun n => cfOf (xn n)) (cfOf x) ∧
    JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (cfOf (xn n)).s0) (cfOf x).s0
      (fun n => refRes ϱ k S.P (cfOf (xn n)) (ΦOf (xn n)) (ZOf (xn n)))
      (refRes ϱ k S.P (cfOf x) (ΦOf x) (ZOf x)) ∧
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
      (∀ τ ∈ Icc (0 : ℝ) 1,
        CmLe S.P (m + 2) (fun p => ZOf (xn n) (timeI (cfOf (xn n)).s0 (lv.se lamf) τ) p -
          ZOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε ∧
        FieldCmLe (m + 2) (fun p => ΦOf (xn n) (timeI (cfOf (xn n)).s0 (lv.se lamf) τ) p -
          ΦOf x (timeI (cfOf x).s0 (lv.se lamf) τ) p) ε) ∧
      ∀ s ∈ Icc (lv.se lamf) 0,
        CmLe S.P (m + 2) (fun p => ZOf (xn n) s p - ZOf x s p) ε ∧
        FieldCmLe (m + 2) (fun p => ΦOf (xn n) s p - ΦOf x s p) ε
  have hcont : ∀ (xn : ℕ → ι) (x : ι) (wn : ℕ → X) (w : X),
      (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 → Conv xn x → (∀ n, wn n ∈ B) → w ∈ B →
      Tendsto wn atTop (𝓝 w) → Tendsto (fun n => T (xn n) (wn n)) atTop (𝓝 (T x w)) := by
    intro xn x wn w hxn hx hconv hwn hw hwn_tend
    -- By the uniform `1/2`-contraction, reduce to fixed `w ∈ B` via `joined_seq_cont_one`:
    have hfix_w : Tendsto (fun n => T (xn n) w) atTop (𝓝 (T x w)) := by
      obtain ⟨hcf_tend, hres_tend, hZΦ_tend⟩ := hconv
      obtain ⟨hu_x, hpt_x, hrf_x, hF_src_x, hF_whm_x, hv_whm_x, _, _⟩ := hB_props x hx w hw
      have hQ_negPmax : lv.Q ^ (-Pm) ≤ lv.Q ^ (-max Pq_e (max P_tcE P_epE)) := by
        rcases le_total Pq_e (max P_tcE P_epE) with h1 | h1
        · rw [max_eq_right h1]
          rcases le_total P_tcE P_epE with h2 | h2
          · rw [max_eq_right h2]; exact hQ_negPm_le_PepE
          · rw [max_eq_left h2]; exact hQ_negPm_le_PtcE
        · rw [max_eq_left h1]; exact hQ_negPm_le_Pq
      exact joined_seq_cont_one hP hN hm hα₀ hL_pos hQ_ge2 hlamf_pos hse_neg hb_nn rfl
        hM0b_le_Pq hM0b_le_PtcE hM0b_tcJ
        (fun lam Bhat Φ Z hlo hhi hBh hΦp hΦc hZp hZc =>
          (hQuadE lv.Q N lam Bhat k Φ Z hQ_ge2 hN hlo hhi hBh hk_dqe hΦp hΦc hZp hZc).2)
        (fun hlc hu hc h1 h2 ht => hTcE_cont hQ_ge2 hN hk_dtcE hlc hu hc h1 h2 ht)
        (fun hs0 hs0n hlc hpt hptn h1 h2 hc1 hc2 hl1 hl2 ht =>
          hEpE_cont hQ_ge2 hN hk_depE hs0 hs0n hlc (Real.rpow_pos_of_pos hQ_pos _).le hpt hptn h1 h2 hc1 hc2 hl1 hl2 ht)
        (fun hu hc h1 h2 ht => hTcJ_cont hN hk_dtcJ hse_neg.le hu hc h1 h2 ht)
        (fun hkeq hkx hmeas ht =>
          hLrJ_cont (M_cr := lv.L ^ (-Pm_j)) hN hse_neg.le (by rw [hkx]; exact hk_dlrJ) hkeq
            (Real.rpow_pos_of_pos hL_pos _).le (fun s _ => (exp_pos _).le)
            ⟨exp (max (lv.h lamf) 0 * (-lv.se lamf)), fun s hs => exp_le_exp.2 (by
              have h1 : 0 ≤ s - lv.se lamf := by linarith [hs.1]
              have h2 : s - lv.se lamf ≤ -lv.se lamf := by linarith [hs.2]
              calc lv.h lamf * (s - lv.se lamf)
                  ≤ max (lv.h lamf) 0 * (s - lv.se lamf) := mul_le_mul_of_nonneg_right (le_max_left _ _) h1
                _ ≤ max (lv.h lamf) 0 * (-lv.se lamf) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _))⟩ hmeas ht)
        (Sol := Sol) (pt0n := fun n => pt0Of (xn n)) (pt0 := pt0Of x)
        hw.1 hw.2.1 (hx_facts x hx).1 (fun n => (hx_facts (xn n) (hxn n)).1) (hx_facts x hx).2.1
        hcf_tend hres_tend hZΦ_tend
        (fun s hs => by
          have hlb := (hx_facts x hx).2.2.1 s ⟨hs.1, hs.2.trans hse_neg.le⟩
          have hΦI := (hOK x hx).2.2.1 s hs
          have hZmI := (hx_facts x hx).2.2.2.2.1 s hs
          exact ⟨hlb.1, hlb.2.1, hlb.2.2.2, hlb.2.2.1, hΦI.1,
            ⟨hΦI.2.1, fun r hr z => (hΦI.2.2 r hr z).trans hQ_negPmax⟩,
            hZmI.1, cmLe_mono_C hQ_negPmax hZmI.2⟩)
        (fun n s hs => by
          have hlb := (hx_facts (xn n) (hxn n)).2.2.1 s ⟨hs.1, hs.2.trans hse_neg.le⟩
          have hΦI := (hOK (xn n) (hxn n)).2.2.1 s hs
          have hZmI := (hx_facts (xn n) (hxn n)).2.2.2.2.1 s hs
          exact ⟨hlb.1, hlb.2.1, hlb.2.2.2, hlb.2.2.1, hΦI.1,
            ⟨hΦI.2.1, fun r hr z => (hΦI.2.2 r hr z).trans hQ_negPmax⟩,
            hZmI.1, cmLe_mono_C hQ_negPmax hZmI.2⟩)
        (fun s hs => by
          obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, hZmc⟩ := (hx_facts x hx).2.2.2.1 s hs
          exact ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, cmLe_mono_C (le_min hεJZ_tcJ hεJZ_lrJ) hZmc⟩)
        (fun n s hs => by
          obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, hZmc⟩ := (hx_facts (xn n) (hxn n)).2.2.2.1 s hs
          exact ⟨hlo, hhi, hBh, hΦp, hΦc, hZmp, cmLe_mono_C (le_min hεJZ_tcJ hεJZ_lrJ) hZmc⟩)
        (hpt0_spec x hx) (fun n => hpt0_spec (xn n) (hxn n))
        (fun s hs => (hu_x s hs).2.1)
        (fun n s hs => ((hB_props (xn n) (hxn n) w hw).1 s hs).2.1)
        hpt_x (fun n => (hB_props (xn n) (hxn n) w hw).2.1)
        hrf_x (fun n => (hB_props (xn n) (hxn n) w hw).2.2.1)
        ⟨Src_mono_m (Nat.sub_le m 1) hF_src_x, hF_whm_x⟩
        (fun n => ⟨Src_mono_m (Nat.sub_le m 1) (hB_props (xn n) (hxn n) w hw).2.2.2.1,
          (hB_props (xn n) (hxn n) w hw).2.2.2.2.1⟩)
        hv_whm_x (fun n => (hB_props (xn n) (hxn n) w hw).2.2.2.2.2.1)
        (fun ptn pt rfn rf Fn F hptn' hpt' hptt' hrfn' hrf' hrft' hFn' hF' hFw' hFt' =>
          hSol_cont (fun n => cfOf (xn n)) (cfOf x) ptn pt rfn rf Fn F (d₀ + lv.Q ^ C_nl * M₀ * b ^ 2)
            (fun n => ⟨xn n, hxn n, rfl⟩) ⟨x, hx, rfl⟩ hcf_tend
            hptn' hpt' hptt' hrfn' hrf' hrft' hFn' hF' hFw' hFt')
        (fun n => hT_eval (xn n) (hxn n) w hw) (hT_eval x hx w hw)
    -- Combine `hcontr` with `hfix_w`:
    rw [Metric.tendsto_atTop] at hfix_w hwn_tend ⊢
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := hwn_tend ε hε
    obtain ⟨n₂, hn₂⟩ := hfix_w (ε / 2) (by positivity)
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have h1 : dist (T (xn n) (wn n)) (T (xn n) w) ≤ (1 / 2 : ℝ) * dist (wn n) w := by
      rw [dist_eq_norm, dist_eq_norm]; exact hcontr (xn n) (hxn n) (wn n) (hwn n) w hw
    have h2 : dist (wn n) w < ε := hn₁ n ((le_max_left _ _).trans hn)
    have h3 : dist (T (xn n) w) (T x w) < ε / 2 := hn₂ n ((le_max_right _ _).trans hn)
    have htri := dist_triangle (T (xn n) (wn n)) (T (xn n) w) (T x w)
    linarith
  -- (4) Apply `two_norm_quasilinear_iteration` on `(X, B, T)`!
  obtain ⟨wStar, hwStar_props, hwStar_cont⟩ := two_norm_quasilinear_iteration (Conv := Conv)
    hB_closed h0B (θ := 1 / 2) (M := b) (by norm_num) (by norm_num) hb_nn
    hself hcontr hfirst hcont
  -- (5) Decode `sol x := uOf x (wStar x)` and verify all conclusions:
  let sol : ι → ℝ → ℝ × ℝ → ℝ := fun x => uOf x (wStar x)
  refine ⟨sol, fun x hx => ?_, fun xn x hxn hx hconv => ?_⟩
  · obtain ⟨hw_B, hw_fix, _, _, hw_sym⟩ := hwStar_props x hx
    obtain ⟨hcf, _, hΦ_I, _, _, _, hZ_c1, hΦ_c, hres_src, _⟩ := hOK x hx
    obtain ⟨hs0_lt_se, hlam_c, hlam_B_all, hJ_all, hZm_I, _⟩ := hx_facts x hx
    obtain ⟨hpt0_csm, _, hpt0_ok, hpt0_lin⟩ := hpt0_spec x hx
    obtain ⟨hu_x, hpt_x, hrf_x, hF_src_x, _, hv_whm_x, hv_hcI, hv_hcJ⟩ := hB_props x hx (wStar x) hw_B
    have hsol_x := hSol_std (cfOf x) ⟨x, hx, rfl⟩ (ptOf x (wStar x)) (rfOf x (wStar x))
      hpt_x hrf_x (FOf x (wStar x)) (FOf x (wStar x))
      (Src_mono_m (Nat.sub_le m 1) hF_src_x) (Src_mono_m (Nat.sub_le m 1) hF_src_x)
    obtain ⟨hsol_eq_v, hsol_c1, hsol_gsol⟩ := joined_fixed_point_reg_one hP hN hm hα₀ hL_pos hQ_ge2 hlamf_pos hse_neg
      hlamC hb_nn rfl hΛJ_ge1 hεgf_pos hk_dgf hGF_jc hs0_lt_se hlam_c hcf.Bhat_cont
      (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1, (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1⟩)
      (fun s hs => ⟨(hJ_all s hs).1, (hJ_all s hs).2.1⟩)
      (continuous_of_iteratedFDeriv_zero (hΦ_c 0 (Nat.zero_le _))) hZ_c1
      (fun s hs => cmLe_mono_C hZ_E_gf (cmLe_mono_order (by omega : 3 ≤ m + 2) ((hOK x hx).2.1 s hs).2))
      (fun s hs => cmLe_congr hP (fun q hq => maskE_eq_of_mem hq.2)
        (cmLe_mono_C hεJZ_gf (cmLe_mono_order (by omega : 3 ≤ m + 2) (hJ_all s hs).2.2.2.2.2.2)))
      hu_E_gf hM0b_gfJ hw_B.1 hu_x hpt0_lin hsol_x.2.1.per hsol_x.2.1.cont hv_whm_x
      (fun τ => by have := congrArg (fun z : X => z.1 τ) hw_fix.symm; rw [(hT_eval x hx (wStar x) hw_B).1 τ] at this; exact this)
      (fun s => by have := congrArg (fun z : X => z.2 s) hw_fix.symm; rw [(hT_eval x hx (wStar x) hw_B).2 s] at this; exact this)
      hsol_x.2.2.2.1 hsol_x.2.2.2.2.1
    -- Oddness preservation via `joined_odd_one`:
    have hodd_imp : (∀ s ∈ Icc (cfOf x).s0 0, OddGraph (ZOf x s) ∧ ∀ p, ΦOf x s (-p) = -ΦOf x s p) →
        ∀ s ∈ Icc (cfOf x).s0 0, OddGraph (sol x s) := by
      intro hodd
      have hw_odd : wStar x ∈ S_odd := by
        refine hw_sym S_odd hSodd_closed h0Sodd fun w ⟨hwB, hwS⟩ => ?_
        have hu_odd : ∀ s ∈ Icc (cfOf x).s0 0, OddGraph (uOf x w s) := fun s hs p => by
          by_cases hle : s ≤ lv.se lamf
          · dsimp only [uOf]
            rw [decodeWstar_Icc_I lv lamf α₀ (cfOf x).s0 w ⟨hs.1, hle⟩,
              decodeWstar_Icc_I lv lamf α₀ (cfOf x).s0 w ⟨hs.1, hle⟩, hwS.1 _ p]; ring
          · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
            dsimp only [uOf]
            rw [decodeWstar_Icc_J lv lamf α₀ (cfOf x).s0 hs0_lt_se hse_neg.le w hwB.1 ⟨s, hsJ⟩,
              decodeWstar_Icc_J lv lamf α₀ (cfOf x).s0 hs0_lt_se hse_neg.le w hwB.1 ⟨s, hsJ⟩, hwS.2 ⟨s, hsJ⟩ p]; ring
        have hZm_odd : ∀ s ∈ Icc (cfOf x).s0 0, OddGraph (Zm x s) := fun s hs =>
          maskE_oddGraph fun p _ => (hodd s hs).1 p
        have hodd_ops_all : ∀ s ∈ Icc (cfOf x).s0 0, ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
            graphF ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (-q) =
              -graphF ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) q ∧
            transportCoeff ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s) (-q) =
              -transportCoeff ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s) q ∧
            quadQ ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s) (-q) =
              -quadQ ϱ k S.P ((cfOf x).lam s) ((cfOf x).Bhat s) (ΦOf x s) (Zm x s) (uOf x w s) q := by
          intro s hs
          have hu_w := (hB_props x hx w hwB).1 s hs
          by_cases hle : s ≤ lv.se lamf
          · have hsI : s ∈ Icc (cfOf x).s0 (lv.se lamf) := ⟨hs.1, hle⟩
            have hlb := hlam_B_all s hs
            exact odd_ops_from_cm3 ϱ hP hεodd_pos hOddOps k hN_pos (lt_of_lt_of_le (half_pos hlamC) hlb.1)
              (Real.one_le_rpow hQ_ge1 (by norm_num)) hlb.2.1 (hZm_I s hsI).1 hu_w.1.per hu_w.1.c1
              (cmLe_mono_C (hZ_E_sp.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
                (cmLe_mono_order (by omega : 3 ≤ m + 2) (hZm_I s hsI).2))
              (cmLe_mono_C (hu_E_sp.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hu_w.2.2)
              (hodd s hs).2 (hZm_odd s hs) (hu_odd s hs)
          · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
            obtain ⟨hlo, hhi, _, _, _, hZmp, hZmc⟩ := hJ_all s hsJ
            exact odd_ops_from_cm3 ϱ hP hεodd_pos hOddOps k hN_pos (lt_of_lt_of_le (inv_pos.2 hΛJ_pos) hlo)
              hΛJ_ge1 hhi hZmp hu_w.1.per hu_w.1.c1
              (cmLe_mono_C (hεJZ_sp.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
                (cmLe_mono_order (by omega : 3 ≤ m + 2) hZmc))
              (cmLe_mono_C (hM0b_spJ.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) hu_w.2.2)
              (hodd s hs).2 (hZm_odd s hs) (hu_odd s hs)
        have htc_odd : ∀ s ∈ Icc (cfOf x).s0 0, OddGraph (tcOf x w s) := fun s hs =>
          maskE_oddGraph fun p hp => (hodd_ops_all s hs p hp).2.1
        have hpt_refl : EarlyPertReflSymm N S.P m (Icc (cfOf x).s0 (lv.se lamf)) (ptOf x w) :=
          hOddE hQ_ge2 hN
            (fun s hs => ⟨(hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).1,
              (hlam_B_all s ⟨hs.1, hs.2.trans hse_neg.le⟩).2.1,
              (hZm_I s hs).1, cmLe_mono_C hQ_negPm_le_PoddE (hZm_I s hs).2,
              hZm_odd s ⟨hs.1, hs.2.trans hse_neg.le⟩, (hodd s ⟨hs.1, hs.2.trans hse_neg.le⟩).2,
              fun p _ => htc_odd s ⟨hs.1, hs.2.trans hse_neg.le⟩ p⟩)
            (fun s _ p _ => hpt0_csm s p) hpt0_lin
        have hrf_refl : LateRefReflSymm ϱ N S.P m (Icc (lv.se lamf) 0) (rfOf x w) :=
          hOddJ hN fun s hs => ⟨(hJ_all s hs).1, (hJ_all s hs).2.1, (hJ_all s hs).2.2.2.2.2.1,
            cmLe_mono_C hεJZ_oddJ (hJ_all s hs).2.2.2.2.2.2,
            hZm_odd s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩, (hodd s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2,
            fun p _ => htc_odd s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩ p⟩
        exact joined_odd_one hP hN hm hse_neg hb_nn (Sol := Sol (cfOf x)) hs0_lt_se hZ_c1 hodd
          (fun s hs p hp => ⟨(hodd_ops_all s hs p hp).1, (hodd_ops_all s hs p hp).2.2⟩)
          (hB_props x hx w hwB).2.1 (hB_props x hx w hwB).2.2.1 hpt_refl hrf_refl
          (hB_props x hx w hwB).2.2.2.1
          (fun pt rf hpt hrf F hF =>
            let hs := hSol_std (cfOf x) ⟨x, hx, rfl⟩ pt rf hpt hrf F F hF hF
            ⟨hs.2.1, fun h0 => by simpa using hs.2.2.2.2.2.2 (m - 1) 0 (Or.inl rfl) h0⟩)
          (fun pt rf F₁ F₂ hpt hrf hF₁ hF₂ heq =>
            hSol_diff (cfOf x) ⟨x, hx, rfl⟩ pt pt rf rf F₁ F₂ (fun _ _ => 0) hpt hpt hrf hrf hF₁ hF₂
              (Src_zero_fun N S.P (m - 1) (Icc (cfOf x).s0 0) (lv.Wstar lamf α₀))
              (fun σ hσ q hq => by rw [heq σ ⟨hσ.1, hσ.2.trans hse_neg.le⟩ q hq]; ring)
              (fun σ hσ q hq => by rw [heq σ ⟨hs0_lt_se.le.trans hσ.1, hσ.2⟩ q hq]; ring))
          (fun pt rf F hpt hrf hpr hrr hF =>
            hSol_refl (cfOf x) ⟨x, hx, rfl⟩ pt rf F hpt hrf hpr hrr hF)
          (hB_props x hx w hwB).2.2.2.2.2.1 (hT_eval x hx w hwB)
      intro s hs p
      by_cases hle : s ≤ lv.se lamf
      · dsimp only [sol, uOf]
        rw [decodeWstar_Icc_I lv lamf α₀ (cfOf x).s0 (wStar x) ⟨hs.1, hle⟩,
          decodeWstar_Icc_I lv lamf α₀ (cfOf x).s0 (wStar x) ⟨hs.1, hle⟩, hw_odd.1 _ p]; ring
      · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨(lt_of_not_ge hle).le, hs.2⟩
        dsimp only [sol, uOf]
        rw [decodeWstar_Icc_J lv lamf α₀ (cfOf x).s0 hs0_lt_se hse_neg.le (wStar x) hw_B.1 ⟨s, hsJ⟩,
          decodeWstar_Icc_J lv lamf α₀ (cfOf x).s0 hs0_lt_se hse_neg.le (wStar x) hw_B.1 ⟨s, hsJ⟩, hw_odd.2 ⟨s, hsJ⟩ p]; ring
    exact ⟨fun s hs => (hu_x s hs).1.per, hsol_c1, fun s hs => mul_comm (lv.Wstar lamf α₀ s) b ▸ (hu_x s hs).1.bound, hsol_gsol,
      projEq_congr_E (fun p hp => (hsol_eq_v 0 ⟨(hs0_lt_se.trans hse_neg).le, le_rfl⟩ p hp).symm)
        hsol_x.2.2.2.2.2.1, hodd_imp⟩
  · -- Sequential continuous dependence of `sol` in `JoinedTendsto' N S.P (m - 1)`:
    have hw_lim := hwStar_cont xn x hxn hx hconv
    exact joinedTendsto_of_contCyl_Wstar_tendsto hN hP (by omega : 2 ≤ m - 1) lv lamf α₀ hα₀.le hL_pos hlamf_pos
      (fun n => (hx_facts (xn n) (hxn n)).1.le) (hx_facts x hx).1.le hconv.1.1 hw_lim
      (fun n τ p _ => decodeWstar_timeI lv lamf α₀ (cfOf (xn n)).s0 (hx_facts (xn n) (hxn n)).1 (wStar (xn n)) τ p)
      (fun n s p _ => decodeWstar_Icc_J lv lamf α₀ (cfOf (xn n)).s0 (hx_facts (xn n) (hxn n)).1 hse_neg.le
        (wStar (xn n)) (hwStar_props (xn n) (hxn n)).1.1 s p)
      (fun τ p _ => decodeWstar_timeI lv lamf α₀ (cfOf x).s0 (hx_facts x hx).1 (wStar x) τ p)
      (fun s p _ => decodeWstar_Icc_J lv lamf α₀ (cfOf x).s0 (hx_facts x hx).1 hse_neg.le
        (wStar x) (hwStar_props x hx).1.1 s p)

/-- Specialized version of `iteration_joined_core` for `RefData'`. -/
theorem iteration_joined_of_earlyall (hEA : EarlyAllFamilyType) (ϱ : GevreyBump)
    {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀)
    (m : ℕ) (hm : 8 ≤ m) (C₀ : ℝ) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (k : Option ℝ) (d₀ b : ℝ) (𝒦 : Set RefData'),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApStrict S lv lamf N Ap →
      0 ≤ d₀ → lv.Q ^ Cm * d₀ ≤ b → lv.Q ^ Cm * exp (log lv.Q ^ 2) * b ≤ 1 →
      (∀ x ∈ 𝒦, x.OK ϱ S lv lamf cr Cr α₀ N m k C₀ Pm d₀) →
      (∀ xn : ℕ → RefData', (∀ n, xn n ∈ 𝒦) → ∃ x ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        RefData'.Tendsto ϱ k N S.P m (lv.se lamf) (xn ∘ φ) x) →
      ∃ sol : RefData' → ℝ → ℝ × ℝ → ℝ,
        (∀ x ∈ 𝒦,
          (∀ s ∈ Icc x.cf.s0 0, PerX N (sol x s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => sol x a.1 a.2)
            (Icc x.cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          WHmLe N S.P m (Icc x.cf.s0 0) (lv.Wstar lamf α₀) (sol x) b ∧
          IsGraphSol ϱ k S.P (Icc x.cf.s0 0) x.cf.lam x.cf.Bhat x.Φ
            (fun s p => x.Z s p + sol x s p) ∧
          ProjEq S lamf N Ap (sol x 0) (fun _ => 0) (fun _ => 0) ∧
          ((∀ s ∈ Icc x.cf.s0 0, OddGraph (x.Z s) ∧ ∀ p, x.Φ s (-p) = -x.Φ s p) →
            ∀ s ∈ Icc x.cf.s0 0, OddGraph (sol x s))) ∧
        ∀ (xn : ℕ → RefData') (x : RefData'), (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 →
          RefData'.Tendsto ϱ k N S.P m (lv.se lamf) xn x →
          JoinedTendsto' N S.P (m - 1) (lv.se lamf) (fun n => (xn n).cf.s0) x.cf.s0
            (fun n => sol (xn n)) (sol x) := by
  obtain ⟨Pm, Cm, L₀, hcore⟩ := iteration_joined_core hEA ϱ hS cr Cr α₀ hcr hα₀ m hm C₀
  refine ⟨Pm, Cm, L₀, fun lv lamf q Pv N Ap k d₀ b 𝒦 hL hlv htuned hN hAp hd0 hd0b hM0b hOK hComp => ?_⟩
  exact hcore RefData'.cf RefData'.Φ RefData'.Z lv lamf q Pv N Ap k d₀ b 𝒦
    hL hlv htuned hN hAp hd0 hd0b hM0b
    (fun x hx => ⟨(hOK x hx).rates, (hOK x hx).early.Z_bd, (hOK x hx).early.Φ_bd,
      (hOK x hx).early.B_bd, (hOK x hx).early.kind, (hOK x hx).late, (hOK x hx).Z_c1,
      (hOK x hx).Φ_cont, (hOK x hx).res_src, (hOK x hx).res_bd⟩)
    (fun xn hxn => hComp xn hxn)

end SQG.NonlinClose
