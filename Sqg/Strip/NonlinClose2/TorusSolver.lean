import Sqg.Strip.NonlinClose2.TorusApriori

/-!
# Linear Torus PDE Solver, Galerkin `K → ∞` Limit, and Two-Data Difference Bounds

This file closes the Galerkin `K → ∞` limit of the odd linear torus PDE on `[-T, 0]` (`8 ≤ r`)
using the `K`-uniform 4-stage a priori bound `torusGalSol_apriori_bound` from `TorusApriori.lean`:

1. **Section 1 — Galerkin Mode Embedding & Tail Estimates:**
   - `torusGalEmbedCLM`: zero-padding embedding `TorusGal a K₁ r₂ →L[ℝ] TorusGal a K₂ r₁` (`K₁ ≤ K₂`, `r₁ ≤ r₂`).
   - Exact commutation `torusGalEmbedCLM_flatLT` with the flat torus operator `flatLTGalCLM`.
   - Quantitative projection tail bound `torusGalEmbedCLM_proj_sub_tail`:
     `√(torusGalNormSq m (embed (P_{K₁, r} h) - P_{K₂, m} h)) ≤ ((m + 1) / (K₁ + 1)) * M_{m+1}`.
   - Pointwise Fourier convergence `torusGalSynth_proj_sub_abs_le`:
     `|torusGalSynth (P_{K, r} h) q - h q| ≤ (C_pt / (K + 1)) * M` for `h ∈ H^{max r 3}`.
   - Pointwise continuity and `C¹` bound `flatLT_continuousOn_and_abs_le` for `flatLT ϱ d₀ P g`.
2. **Section 2 — Linear Torus PDE Solver (`torusLinearSol_exists`):**
   - `TorusLinData.weaken`: regularity restriction `r → m` (`m ≤ r`).
   - `torusGal_cauchy_bound`: `O(1 / (K₁ + 1))` Cauchy convergence of Galerkin solutions `U_K`
     in `C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))` (`8 ≤ r`).
   - Limit `f : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))` with `f(-T) = 0`,
     `HmLe 1 P r (cylHmRep (f s)) (C_sol * T ^ (3 + r) * M_F)`, `OddGraph`, and exact
     pointwise mild integral equation on `Icc (-T) 0 ×ˢ (univ ×ˢ P.E)`.
3. **Section 3 — Two-Data Difference Bound (`torusLinearSol_diff_bound`):**
   - Difference estimate between two linear solutions `(D₁, F₁)` and `(D₂, F₂)` sharing `(Z, Z1)`,
     controlling both quasilinear contraction (`Δ_Φ = 0`) and continuous dependence on `V` (`Δ_Φ → 0`).
-/

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.Cyl SQG.CylWeak SQG.CylSobolev
  SQG.CylAlgebra SQG.Legendre SQG.PassageAux SQG.NonlinClose

/-! ### Section 1: Galerkin Mode Embedding, `flatLT` Commutation, and Tail Estimates -/

/-- Zero-padding + Sobolev-inclusion embedding `TorusGal a K₁ r₂ →L[ℝ] TorusGal a K₂ r₁`
for `K₁ ≤ K₂` and `r₁ ≤ r₂`. -/
def torusGalEmbedCLM {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (_hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    TorusGal a K₁ r₂ →L[ℝ] TorusGal a K₂ r₁ :=
  ((H1D.inclCLM hlo hlt hr).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi fun k : Fin K₂ =>
      if hk : k.1 < K₁ then
        let pk := (ContinuousLinearMap.proj (⟨k.1, hk⟩ : Fin K₁)).comp
          (ContinuousLinearMap.snd ℝ (H1D a (π - a) r₂) _)
        ((H1D.inclCLM hlo hlt hr).comp ((ContinuousLinearMap.fst ℝ _ _).comp pk)).prod
          ((H1D.inclCLM hlo hlt hr).comp ((ContinuousLinearMap.snd ℝ _ _).comp pk))
      else 0)

lemma torusGalEmbedCLM_apply_zero {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (U : TorusGal a K₁ r₂) :
    (torusGalEmbedCLM hlo hlt hK hr U).1 = H1D.inclCLM hlo hlt hr U.1 := rfl

lemma torusGalEmbedCLM_apply_mode_lt {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (U : TorusGal a K₁ r₂)
    {k : Fin K₂} (hk : k.1 < K₁) :
    (torusGalEmbedCLM hlo hlt hK hr U).2 k =
      (H1D.inclCLM hlo hlt hr (U.2 ⟨k.1, hk⟩).1,
       H1D.inclCLM hlo hlt hr (U.2 ⟨k.1, hk⟩).2) := by
  simp [torusGalEmbedCLM, hk]

lemma torusGalEmbedCLM_apply_mode_ge {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (U : TorusGal a K₁ r₂)
    {k : Fin K₂} (hk : ¬ k.1 < K₁) :
    (torusGalEmbedCLM hlo hlt hK hr U).2 k = 0 := by
  simp [torusGalEmbedCLM, hk]

private lemma h1d_derivRep_zero_pt {a : ℝ} (hlo : 0 < a) {r : ℕ} (hr : 1 ≤ r)
    {y : ℝ} (hy : y ∈ symE a (π - a)) :
    H1D.derivRep a (π - a) r (0 : H1D a (π - a) r) 0 y = 0 := by
  have h := H1D.derivRep_smul_pt hlo r 0 (0 : H1D a (π - a) r) hr hy
  simpa using h

private lemma h1d_ext_of_derivRep0 {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {r : ℕ}
    {u v : H1D a (π - a) r}
    (h : ∀ y ∈ symE a (π - a), H1D.derivRep a (π - a) r u 0 y = H1D.derivRep a (π - a) r v 0 y) :
    u = v := by
  apply H1D.ext_of_derivL2_zero hlo hlt r
  refine Lp.ext ?_
  filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
    H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) v,
    ae_restrict_mem (measurableSet_symE hlo)] with y hu hv hy
  rw [hu, hv]; exact h y hy

/-- `torusGalEmbedCLM` preserves `torusGalSynth` identically everywhere on `ℝ × ℝ`. -/
lemma torusGalSynth_embed {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr : r₁ ≤ r₂)
    (U : TorusGal a K₁ r₂) (q : ℝ × ℝ) :
    torusGalSynth a K₂ r₁ (torusGalEmbedCLM hlo hlt hK hr U) q = torusGalSynth a K₁ r₂ U q := by
  by_cases hq : q.2 ∈ symE a (π - a)
  · rw [torusGalSynth_of_mem _ _ _ _ hq, torusGalSynth_of_mem _ _ _ _ hq]
    have h0 := (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
    rw [torusGalEmbedCLM_apply_zero, h0]
    congr 1
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin K₂ => k.1 < K₁)]
    · symm
      refine Finset.sum_nbij (fun k : Fin K₁ => (⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩ : Fin K₂))
        ?_ ?_ ?_ ?_
      · intro k _; simp [k.2]
      · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k hk
        have hk' : k.1 < K₁ := (Finset.mem_filter.1 hk).2
        exact ⟨⟨k.1, hk'⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro k _
        have hlt_k : (⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩ : Fin K₂).1 < K₁ := k.2
        rw [torusGalEmbedCLM_apply_mode_lt hlo hlt hK hr U hlt_k]
        unfold WaveMode.modeFun
        have h1 := (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).1 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
        have h2 := (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).2 0 (Nat.zero_le r₁)).2 hr1 q.2 hq
        dsimp only
        rw [h1, h2]
    · intro k _ hne
      by_contra hge
      rw [torusGalEmbedCLM_apply_mode_ge hlo hlt hK hr U hge] at hne
      unfold WaveMode.modeFun at hne
      simp only [Prod.fst_zero, Prod.snd_zero] at hne
      rw [h1d_derivRep_zero_pt hlo hr1 hq] at hne
      exact hne (by ring)
  · simp [torusGalSynth_of_not_mem _ _ _ _ hq]

lemma torusGalEmbedCLM_odd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr : r₁ ≤ r₂)
    {U : TorusGal a K₁ r₂} (hU : IsOddTorusGal a K₁ r₂ U) :
    IsOddTorusGal a K₂ r₁ (torusGalEmbedCLM hlo hlt hK hr U) := by
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  refine ⟨fun y hy => ?_, fun k => ?_⟩
  · rw [torusGalEmbedCLM_apply_zero,
      (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
      (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 y hy]
    exact hU.1 y hy
  · by_cases hk : k.1 < K₁
    · rw [torusGalEmbedCLM_apply_mode_lt hlo hlt hK hr U hk]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · dsimp only
        rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
            (H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 y hy]
        exact (hU.2 ⟨k.1, hk⟩).1 y hy
      · dsimp only
        rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
            (H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 y hy]
        exact (hU.2 ⟨k.1, hk⟩).2 y hy
    · rw [torusGalEmbedCLM_apply_mode_ge hlo hlt hK hr U hk]
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · simp only [Prod.fst_zero]; rw [h1d_derivRep_zero_pt hlo hr1 (hneg y hy), h1d_derivRep_zero_pt hlo hr1 hy, neg_zero]
      · simp only [Prod.snd_zero]; rw [h1d_derivRep_zero_pt hlo hr1 (hneg y hy), h1d_derivRep_zero_pt hlo hr1 hy]

lemma torusGalInclCLM_odd {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ)
    {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr : r₁ ≤ r₂)
    {U : TorusGal a K r₂} (hU : IsOddTorusGal a K r₂ U) :
    IsOddTorusGal a K r₁ (torusGalInclCLM hlo hlt K hr U) := by
  have hneg : ∀ y ∈ symE a (π - a), -y ∈ symE a (π - a) := fun y hy => by simpa [symE, abs_neg] using hy
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr U.1) 0 (-y) =
      -H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr U.1) 0 y
    rw [(H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
        (H1D.inclCLM_derivRep hlo hlt hr U.1 0 (Nat.zero_le r₁)).2 hr1 y hy]
    exact hU.1 y hy
  · change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).1) 0 (-y) =
      -H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).1) 0 y
    rw [(H1D.inclCLM_derivRep hlo hlt hr (U.2 k).1 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
        (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).1 0 (Nat.zero_le r₁)).2 hr1 y hy]
    exact (hU.2 k).1 y hy
  · change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).2) 0 (-y) =
      H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (U.2 k).2) 0 y
    rw [(H1D.inclCLM_derivRep hlo hlt hr (U.2 k).2 0 (Nat.zero_le r₁)).2 hr1 (-y) (hneg y hy),
        (H1D.inclCLM_derivRep hlo hlt hr (U.2 k).2 0 (Nat.zero_le r₁)).2 hr1 y hy]
    exact (hU.2 k).2 y hy

/-- Exact commutation of `torusGalEmbedCLM` with `flatLTGalCLM` on odd elements (zero mode-truncation defect!). -/
lemma torusGalEmbedCLM_flatLT (ϱ : GevreyBump) {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {r₁ r₂ : ℕ} (hr1 : 2 ≤ r₁) (hr : r₁ ≤ r₂)
    {U : TorusGal a K₁ r₂} (hU : IsOddTorusGal a K₁ r₂ U) :
    torusGalEmbedCLM hlo hlt hK hr (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₁ r₂ (by omega) U) =
      flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₂ r₁ (by omega) (torusGalEmbedCLM hlo hlt hK hr U) := by
  let d₀ := torusD0 a
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd₀_hi : d₀ ≤ (π - P.hi) / 4 := by
    rw [hhi_eq, show π - (π - a) = a by ring]; exact min_le_right _ _
  have hE_eq : P.E = symE a (π - a) := by
    ext y; simp only [Profile.E, symE, hlo_eq, hhi_eq, mem_ofPred_eq]
  have hU_emb_odd : IsOddTorusGal a K₂ r₁ (torusGalEmbedCLM hlo hlt hK hr U) :=
    torusGalEmbedCLM_odd hlo hlt hK (by omega) hr hU
  have hsynth_eq : torusGalSynth a K₂ r₁ (torusGalEmbedCLM hlo hlt hK hr
        (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₁ r₂ (by omega) U)) =
      torusGalSynth a K₂ r₁ (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₂ r₁ (by omega)
        (torusGalEmbedCLM hlo hlt hK hr U)) := by
    funext q
    by_cases hq : q.2 ∈ symE a (π - a)
    · have hqP : q.2 ∈ P.E := hE_eq.symm ▸ hq
      rw [torusGalSynth_embed hlo hlt hK (by omega) hr _ q,
          flatLT_torusGalSynth_eq ϱ hd₀ hd₀' hlo hlt hP hlo_eq hhi_eq hd₀_hi (by omega) hU hqP,
          flatLT_torusGalSynth_eq ϱ hd₀ hd₀' hlo hlt hP hlo_eq hhi_eq hd₀_hi hr1 hU_emb_odd hqP]
      have hfn : torusGalSynth a K₁ r₂ U = torusGalSynth a K₂ r₁ (torusGalEmbedCLM hlo hlt hK hr U) :=
        funext fun p => (torusGalSynth_embed hlo hlt hK (by omega) hr U p).symm
      rw [hfn]
    · rw [torusGalSynth_of_not_mem _ _ _ _ hq, torusGalSynth_of_not_mem _ _ _ _ hq]
  rw [← torusGalProj_torusGalSynth hlo hlt (by omega : 1 ≤ r₁)
        (torusGalEmbedCLM hlo hlt hK hr (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₁ r₂ (by omega) U)),
      ← torusGalProj_torusGalSynth hlo hlt (by omega : 1 ≤ r₁)
        (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K₂ r₁ (by omega) (torusGalEmbedCLM hlo hlt hK hr U)),
      hsynth_eq]

/-- Exact commutation of `torusGalInclCLM` with `flatLTGalCLM` on odd elements. -/
lemma torusGalInclCLM_flatLT (ϱ : GevreyBump) {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    (K : ℕ) {r₁ r₂ : ℕ} (hr1 : 2 ≤ r₁) (hr : r₁ ≤ r₂)
    {U : TorusGal a K r₂} (hU : IsOddTorusGal a K r₂ U) :
    torusGalInclCLM hlo hlt K hr (flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r₂ (by omega) U) =
      flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r₁ (by omega) (torusGalInclCLM hlo hlt K hr U) := by
  have heq : ∀ W : TorusGal a K r₂, torusGalInclCLM hlo hlt K hr W = torusGalEmbedCLM hlo hlt le_rfl hr W := fun W => by
    apply Prod.ext
    · rfl
    · funext k; rw [torusGalEmbedCLM_apply_mode_lt hlo hlt le_rfl hr W k.2]; rfl
  rw [heq, heq]
  exact torusGalEmbedCLM_flatLT ϱ hlo hlt hP hlo_eq hhi_eq le_rfl hr1 hr hU

private lemma hmLeJRaw_mono {N lo hi : ℝ} {m₁ m₂ J₁ J₂ : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hm : m₁ ≤ m₂) (hJ : J₁ ≤ J₂) (hf : HmLeJRaw N lo hi m₂ J₂ f A) :
    HmLeJRaw N lo hi m₁ J₁ f A := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  unfold hmSqRaw
  refine Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hm)) |>.trans' ?_
  refine Finset.sum_le_sum fun i hi => ?_
  refine Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ ?_))
  exact le_min ((min_le_left _ _).trans hJ) ((min_le_right _ _).trans (Nat.sub_le_sub_right hm i))

/-- `torusGalInclCLM` commutes with `torusGalProj`. -/
lemma torusGalInclCLM_proj {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ)
    {r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr : r₁ ≤ r₂) {h : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm : HmLeRaw 1 a (π - a) r₂ h M) :
    torusGalInclCLM hlo hlt K hr (torusGalProj a K r₂ h) = torusGalProj a K r₁ h := by
  have hh_hm1 : HmLeRaw 1 a (π - a) r₁ h M := hmLeJRaw_mono hr hr hh_hm
  have hsp2 := torusGalProj_spec hlo hlt (K := K) (by omega : 1 ≤ r₂) (min_self r₂).symm hM hh_cont hh_hm
  have hsp1 := torusGalProj_spec hlo hlt (K := K) hr1 (min_self r₁).symm hM hh_cont hh_hm1
  apply Prod.ext
  · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
    change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr (torusGalProj a K r₂ h).1) 0 y = _
    rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 y hy, hsp2.1 y hy, hsp1.1 y hy]
  · funext k
    apply Prod.ext
    · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
      change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr ((torusGalProj a K r₂ h).2 k).1) 0 y = _
      rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 y hy, (hsp2.2.1 k y hy).1, (hsp1.2.1 k y hy).1]
    · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
      change H1D.derivRep a (π - a) r₁ (H1D.inclCLM hlo hlt hr ((torusGalProj a K r₂ h).2 k).2) 0 y = _
      rw [(H1D.inclCLM_derivRep hlo hlt hr _ 0 (Nat.zero_le r₁)).2 hr1 y hy, (hsp2.2.1 k y hy).2, (hsp1.2.1 k y hy).2]

/-- **Quantitative Galerkin Projection Tail Bound:**
For `1 ≤ m`, `m + 1 ≤ r`, `K₁ ≤ K₂`, and `h` continuous on `univ ×ˢ symE a (π - a)` with
`HmLeRaw 1 a (π - a) r h M_r` and `HmLeRaw 1 a (π - a) (m + 1) h M`,
`√(torusGalNormSq m (embed (P_{K₁, r} h) - P_{K₂, m} h)) ≤ ((m + 1) / (K₁ + 1)) * M`! -/
theorem torusGalEmbedCLM_proj_sub_tail {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {K₁ K₂ m r : ℕ} (hK : K₁ ≤ K₂) (hm : 1 ≤ m) (hmr : m + 1 ≤ r)
    {h : ℝ × ℝ → ℝ} {M_r M : ℝ} (hMr : 0 ≤ M_r) (hM : 0 ≤ M)
    (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)))
    (hh_hm_r : HmLeRaw 1 a (π - a) r h M_r)
    (hh_hm_m1 : HmLeRaw 1 a (π - a) (m + 1) h M) :
    √(torusGalNormSq hlo hlt K₂ m m
        (torusGalEmbedCLM hlo hlt hK (by omega : m ≤ r) (torusGalProj a K₁ r h) -
          torusGalProj a K₂ m h)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M := by
  set D : TorusGal a K₂ m :=
    torusGalEmbedCLM hlo hlt hK (by omega : m ≤ r) (torusGalProj a K₁ r h) - torusGalProj a K₂ m h
  have hsp1 := torusGalProj_spec hlo hlt (K := K₁) (by omega : 1 ≤ r) (min_self r).symm hMr hh_cont hh_hm_r
  have hh_hm_mJ : HmLeJRaw 1 a (π - a) (m + 1) m h M := hmLeJRaw_mono le_rfl (Nat.le_succ m) hh_hm_m1
  have hsp2 := torusGalProj_spec hlo hlt (K := K₂) (m := m + 1) (J := m) (r := m) hm (by omega) hM hh_cont hh_hm_mJ
  have hD0 : D.1 = 0 := by
    apply sub_eq_zero.2
    refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
    rw [torusGalEmbedCLM_apply_zero,
        (H1D.inclCLM_derivRep hlo hlt (by omega : m ≤ r) _ 0 (Nat.zero_le m)).2 hm y hy,
        hsp1.1 y hy, hsp2.1 y hy]
  have hDk_lt : ∀ k : Fin K₂, k.1 < K₁ → D.2 k = 0 := fun k hk => by
    apply sub_eq_zero.2
    rw [torusGalEmbedCLM_apply_mode_lt hlo hlt hK (by omega : m ≤ r) _ hk]
    apply Prod.ext
    · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
      dsimp only
      rw [(H1D.inclCLM_derivRep hlo hlt (by omega : m ≤ r) _ 0 (Nat.zero_le m)).2 hm y hy,
          (hsp1.2.1 ⟨k.1, hk⟩ y hy).1, (hsp2.2.1 k y hy).1]
    · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
      dsimp only
      rw [(H1D.inclCLM_derivRep hlo hlt (by omega : m ≤ r) _ 0 (Nat.zero_le m)).2 hm y hy,
          (hsp1.2.1 ⟨k.1, hk⟩ y hy).2, (hsp2.2.1 k y hy).2]
  have hDk_ge : ∀ k : Fin K₂, ¬ k.1 < K₁ → D.2 k = -((torusGalProj a K₂ m h).2 k) := fun k hk => by
    change (torusGalEmbedCLM hlo hlt hK (by omega : m ≤ r) (torusGalProj a K₁ r h)).2 k -
      (torusGalProj a K₂ m h).2 k = _
    rw [torusGalEmbedCLM_apply_mode_ge hlo hlt hK (by omega : m ≤ r) _ hk, zero_sub]
  have hterm : ∀ i j : ℕ, i + j ≤ m →
      torusGalDerivSq hlo hlt K₂ m i j D ≤ (1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) * M ^ 2 := fun i j hij => by
    rw [torusGalDerivSq_formula, hD0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, ite_self, zero_add]
    have hK1_pos : (0 : ℝ) < ((K₁ + 1 : ℕ) : ℝ) := by positivity
    have hsum_le : ∑ k : Fin K₂, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt m j (D.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (D.2 k).2‖ ^ 2) ≤
        (1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) *
          ∑ k : Fin K₂, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) *
            (‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).1‖ ^ 2 +
             ‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).2‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k.1 < K₁
      · rw [hDk_lt k hk]; simp only [Prod.fst_zero, Prod.snd_zero, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero]
        positivity
      · rw [hDk_ge k hk]; simp only [Prod.fst_neg, Prod.snd_neg, map_neg, norm_neg]
        have hk_le : ((K₁ + 1 : ℕ) : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show K₁ + 1 ≤ k.1 + 1 by omega)
        have hpow_le : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) ≤
            (1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) * ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) := by
          rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add, one_div_mul_eq_div,
              le_div_iff₀ (by positivity)]
          have hsq : ((K₁ + 1 : ℕ) : ℝ) ^ 2 ≤ ((k.1 + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ hK1_pos.le hk_le 2
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    calc π * ∑ k : Fin K₂, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt m j (D.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (D.2 k).2‖ ^ 2)
        ≤ π * ((1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) *
            ∑ k : Fin K₂, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le pi_pos.le
      _ = (1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) *
            (π * ∑ k : Fin K₂, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * (i + 1)) *
              (‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).1‖ ^ 2 +
               ‖H1D.derivL2CLM hlo hlt m j ((torusGalProj a K₂ m h).2 k).2‖ ^ 2)) := by ring
      _ ≤ (1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (hsp2.2.2.2 (i + 1) j (Nat.succ_pos i) (by omega) (by omega)) (by positivity)
  have hnorm_sq : torusGalNormSq hlo hlt K₂ m m D ≤ (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M) ^ 2 := by
    unfold torusGalNormSq torusGalNormSqJ
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), torusGalDerivSq hlo hlt K₂ m i j D
        ≤ ∑ i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (min m (m - i) + 1),
            ((1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) * M ^ 2) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          exact hterm i j (by omega)
      _ ≤ ∑ _i ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) * ((1 / ((K₁ + 1 : ℕ) : ℝ) ^ 2) * M ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.succ_le_succ (min_le_left m (m - i))
      _ = (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hnorm_sq⟩

/-- Fourier completeness for continuous `2π`-periodic real functions: if all `1, cos(kx), sin(kx)`
integrals on `[0, 2π]` vanish, then the function is identically `0`. -/
lemma eq_zero_of_fourier_modes_zero {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : ∀ x : ℝ, g (x + 2 * π) = g x)
    (h0 : ∫ x in (0 : ℝ)..(2 * π), g x = 0)
    (hk : ∀ k : ℕ, 1 ≤ k →
      (∫ x in (0 : ℝ)..(2 * π), g x * Real.cos ((k : ℝ) * x) = 0) ∧
      (∫ x in (0 : ℝ)..(2 * π), g x * Real.sin ((k : ℝ) * x) = 0)) :
    ∀ x : ℝ, g x = 0 := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hper_g : Function.Periodic g (2 * π) := hg_per
  let fC : C(AddCircle (2 * π), ℂ) :=
    ⟨AddCircle.liftIco (2 * π) 0 (fun x => (g x : ℂ)),
     AddCircle.liftIco_continuous (by rw [zero_add, ← hg_per 0, zero_add]) (Complex.continuous_ofReal.comp hg_cont).continuousOn⟩
  have hfC_coe : ∀ x : ℝ, fC (x : AddCircle (2 * π)) = (g x : ℂ) := fun x => by
    let x' : ℝ := toIcoMod Real.two_pi_pos 0 x
    have hsub : x' = x - (toIcoDiv Real.two_pi_pos 0 x) • (2 * π) :=
      eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x)
    have hx'_eq : (x' : AddCircle (2 * π)) = (x : AddCircle (2 * π)) := by
      rw [hsub, QuotientAddGroup.eq]
      refine ⟨toIcoDiv Real.two_pi_pos 0 x, ?_⟩
      simp [sub_eq_add_neg, zsmul_eq_mul]
    have hg_eq : g x' = g x := by
      rw [hsub]; exact hper_g.sub_zsmul_eq _
    rw [← hx'_eq, ← hg_eq]
    change AddCircle.liftIco (2 * π) 0 (fun t => (g t : ℂ)) (x' : AddCircle (2 * π)) = (g x' : ℂ)
    exact AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico Real.two_pi_pos 0 x)
  have hfc_zero : ∀ n : ℤ, AddCircle.fourierCoeff fC n = 0 := fun n => by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (f := fC) (n := n) (a := (0 : ℝ)), zero_add]
    have hcongr : ∀ x : ℝ,
        AddCircle.fourier (-n) (x : AddCircle (2 * π)) • fC (x : AddCircle (2 * π)) =
        ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ) -
          Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ) := fun x => by
      rw [hfC_coe x, smul_eq_mul, mul_comm, AddCircle.fourier_coe_apply]
      have harg : (2 * π * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ)) / ((2 * π : ℝ) : ℂ) =
          (((-((n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
        have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
        push_cast; field_simp [h2π]
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_mul]
      ring
    simp_rw [hcongr]
    have hic : IntervalIntegrable (fun x : ℝ => ((g x * Real.cos ((n : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * π) :=
      (Complex.continuous_ofReal.comp (hg_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have his : IntervalIntegrable (fun x : ℝ => Complex.I * ((g x * Real.sin ((n : ℝ) * x) : ℝ) : ℂ)) volume 0 (2 * π) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (hg_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hic his, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hcos_z : ∫ x in (0 : ℝ)..(2 * π), g x * Real.cos ((n : ℝ) * x) = 0 := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa using h0
        · exact (hk k hk_pos).1
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa using h0
        · simpa [neg_mul, Real.cos_neg] using (hk k hk_pos).1
    have hsin_z : ∫ x in (0 : ℝ)..(2 * π), g x * Real.sin ((n : ℝ) * x) = 0 := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · exact (hk k hk_pos).2
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · have h1 := (hk k hk_pos).2
          have hneg : (fun x : ℝ => g x * Real.sin ((-((k : ℕ) : ℝ)) * x)) =
              fun x : ℝ => -(g x * Real.sin ((k : ℝ) * x)) := funext fun x => by
            rw [neg_mul, Real.sin_neg]; ring
          push_cast; rw [hneg, intervalIntegral.integral_neg, h1, neg_zero]
    rw [hcos_z, hsin_z]; simp
  have hsum : HasSum (fun n : ℤ => AddCircle.fourierCoeff fC n • AddCircle.fourier n) fC :=
    AddCircle.hasSum_fourier_series_of_summable (by
      have h0fn : AddCircle.fourierCoeff fC = 0 := funext hfc_zero
      rw [h0fn]; exact summable_zero)
  have hsum0 : HasSum (fun n : ℤ => AddCircle.fourierCoeff fC n • (AddCircle.fourier n : C(AddCircle (2 * π), ℂ)))
      (0 : C(AddCircle (2 * π), ℂ)) := by
    simp only [hfc_zero, zero_smul]; exact hasSum_zero
  have hfC0 : fC = 0 := hsum.unique hsum0
  intro x
  have hval : fC (x : AddCircle (2 * π)) = 0 := by rw [hfC0]; rfl
  rw [hfC_coe x] at hval
  exact Complex.ofReal_eq_zero.1 hval

/-- **Quantitative Pointwise Convergence of Galerkin Fourier Projections:**
Uniform over a `SquareFam`, for any `2 ≤ r`, `K : ℕ`, and `h` with `PerX 1 h`, `ContinuousOn h`,
`HmLe 1 P (max r 3) h M` (`0 ≤ M`),
`|torusGalSynth a K r (torusGalProj a K r h) q - h q| ≤ (C_pt / (K + 1)) * M` on `univ ×ˢ P.E`! -/
theorem torusGalSynth_proj_sub_abs_le {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) :
    ∃ C_pt > 0, ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      ∀ (K r : ℕ), 2 ≤ r → ∀ (h : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
        PerX 1 h → ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) →
        HmLe 1 P (max r 3) h M →
        ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          |torusGalSynth a_f K r (torusGalProj a_f K r h) q - h q| ≤
            C_pt / ((K + 1 : ℕ) : ℝ) * M := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  obtain ⟨C_sob0, hCsob0_pos, hSob0⟩ := squareFam_CmLe_of_HmLe hF 0
  refine ⟨3 * C_sob0, by positivity, fun μ hμ K r hr h M hM hh_per hh_cont hh_hm q hq => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hh_contE : ContinuousOn h ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := hE_eq ▸ hh_cont
  have hh_raw_max : HmLeRaw 1 a_f (π - a_f) (max r 3) h M := by
    refine ⟨?_, ?_⟩
    · have hi := hh_hm.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
    · have hs := hh_hm.2; change hmSqRaw 1 P.lo P.hi (max r 3) (max r 3) h ≤ _ at hs
      rwa [hlo_eq, hhi_eq] at hs
  have hh_raw_3 : HmLeRaw 1 a_f (π - a_f) 3 h M := hmLeJRaw_mono (le_max_right r 3) (le_max_right r 3) hh_raw_max
  have hh_raw_r : HmLeRaw 1 a_f (π - a_f) r h M := hmLeJRaw_mono (le_max_left r 3) (le_max_left r 3) hh_raw_max
  -- Note `torusGalSynth a_f n r (P_{n, r} h) = torusGalSynth a_f n 2 (P_{n, 2} h)`:
  let S : ℕ → ℝ × ℝ → ℝ := fun n => torusGalSynth a_f n 2 (torusGalProj a_f n 2 h)
  have hSr_eq : torusGalSynth a_f K r (torusGalProj a_f K r h) = S K := by
    ext p
    have h1 := torusGalInclCLM_proj hlo hlt K (r₁ := 2) (r₂ := r) (by omega) hr hM hh_contE hh_raw_r
    rw [← torusGalSynth_inclCLM hlo hlt K (by omega : 1 ≤ 2) hr (torusGalProj a_f K r h) p, h1]
  -- Pairwise uniform bound on `S K₁ - S K₂` for `K₁ ≤ K₂`:
  have hpair : ∀ K₁ K₂ : ℕ, K₁ ≤ K₂ → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      |S K₁ p - S K₂ p| ≤ (3 * C_sob0) / ((K₁ + 1 : ℕ) : ℝ) * M := fun K₁ K₂ hK p hp => by
    set D := torusGalEmbedCLM hlo hlt hK (le_rfl : 2 ≤ 2) (torusGalProj a_f K₁ 2 h) - torusGalProj a_f K₂ 2 h
    have hS_sub : ∀ w : ℝ × ℝ, S K₁ w - S K₂ w = torusGalSynth a_f K₂ 2 D w := fun w => by
      dsimp only [S, D]
      rw [torusGalSynth_sub hlo hlt K₂ (by omega), torusGalSynth_embed hlo hlt hK (by omega) le_rfl]
    have htail : √(torusGalNormSq hlo hlt K₂ 2 2 D) ≤ (3 : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M := by
      have h1 := torusGalEmbedCLM_proj_sub_tail hlo hlt hK (m := 2) (r := 3) (by omega) (by omega) hM hM hh_contE hh_raw_3 hh_raw_3
      have hinc : torusGalEmbedCLM hlo hlt hK (by omega : 2 ≤ 3) (torusGalProj a_f K₁ 3 h) =
          torusGalEmbedCLM hlo hlt hK le_rfl (torusGalProj a_f K₁ 2 h) := by
        have hproj2 := torusGalInclCLM_proj hlo hlt K₁ (r₁ := 2) (r₂ := 3) (by omega) (by omega) hM hh_contE hh_raw_3
        apply Prod.ext
        · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
          rw [torusGalEmbedCLM_apply_zero, torusGalEmbedCLM_apply_zero, ← hproj2]
          change H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) (torusGalProj a_f K₁ 3 h).1) 0 y =
            H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt le_rfl (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) (torusGalProj a_f K₁ 3 h).1)) 0 y
          rw [(H1D.inclCLM_derivRep hlo hlt le_rfl _ 0 (Nat.zero_le 2)).2 (by omega) y hy]
        · funext k
          by_cases hk : k.1 < K₁
          · rw [torusGalEmbedCLM_apply_mode_lt hlo hlt hK (by omega) _ hk,
                torusGalEmbedCLM_apply_mode_lt hlo hlt hK le_rfl _ hk, ← hproj2]
            apply Prod.ext
            · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
              change H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) ((torusGalProj a_f K₁ 3 h).2 ⟨k.1, hk⟩).1) 0 y =
                H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt le_rfl (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) ((torusGalProj a_f K₁ 3 h).2 ⟨k.1, hk⟩).1)) 0 y
              rw [(H1D.inclCLM_derivRep hlo hlt le_rfl _ 0 (Nat.zero_le 2)).2 (by omega) y hy]
            · refine h1d_ext_of_derivRep0 hlo hlt fun y hy => ?_
              change H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) ((torusGalProj a_f K₁ 3 h).2 ⟨k.1, hk⟩).2) 0 y =
                H1D.derivRep a_f (π - a_f) 2 (H1D.inclCLM hlo hlt le_rfl (H1D.inclCLM hlo hlt (by omega : 2 ≤ 3) ((torusGalProj a_f K₁ 3 h).2 ⟨k.1, hk⟩).2)) 0 y
              rw [(H1D.inclCLM_derivRep hlo hlt le_rfl _ 0 (Nat.zero_le 2)).2 (by omega) y hy]
          · rw [torusGalEmbedCLM_apply_mode_ge hlo hlt hK (by omega) _ hk,
                torusGalEmbedCLM_apply_mode_ge hlo hlt hK le_rfl _ hk]
      have hD_eq : torusGalEmbedCLM hlo hlt hK (by omega : 2 ≤ 3) (torusGalProj a_f K₁ 3 h) - torusGalProj a_f K₂ 2 h = D := by
        rw [hinc]
      rw [hD_eq] at h1
      simpa only [show ((2 + 1 : ℕ) : ℝ) = (3 : ℝ) by norm_num] using h1
    have hD_hm : HmLe 1 P 2 (torusGalSynth a_f K₂ 2 D) ((3 : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M) := by
      have hraw := torusGalSynth_hmLeJRaw hlo hlt (by omega : 1 ≤ 2) (m := 2) (J := 2) (by omega) D
      refine ⟨?_, ?_⟩
      · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1
      · change hmSqRaw 1 P.lo P.hi 2 2 _ ≤ _
        rw [hlo_eq, hhi_eq]
        exact hraw.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) htail 2))
    have hcm0 := hSob0 μ hμ (torusGalSynth a_f K₂ 2 D) ((3 : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M) (by positivity)
      (torusGalSynth_perX a_f K₂ 2 D) (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K₂ (by omega) D) hD_hm
    have h0 := hcm0.2 0 le_rfl p ⟨trivial, hp⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, ← hS_sub p] at h0
    calc |S K₁ p - S K₂ p| ≤ C_sob0 * ((3 : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M) := h0
      _ = 3 * C_sob0 / ((K₁ + 1 : ℕ) : ℝ) * M := by ring
  -- Fix `y := q.2 ∈ P.E`; `x ↦ S n (x, y)` converges uniformly on `ℝ` to a continuous `2π`-periodic `g : ℝ → ℝ`:
  have hyE : q.2 ∈ symE a_f (π - a_f) := hE_eq ▸ hq
  have hS_cauchy : ∀ x : ℝ, CauchySeq (fun n => S n (x, q.2)) := fun x => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 * C_sob0 * M) / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    wlog hmn : m ≤ n generalizing m n
    · rw [abs_sub_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h1 := hpair m n hmn (x, q.2) hq
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlt_ε : 3 * C_sob0 / ((m + 1 : ℕ) : ℝ) * M < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
      have hN_le : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hgt : 3 * C_sob0 * M < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
      nlinarith
    exact h1.trans_lt hlt_ε
  have hg_ex : ∀ x : ℝ, ∃ y : ℝ, Tendsto (fun n => S n (x, q.2)) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hS_cauchy x)
  let g : ℝ → ℝ := fun x => (hg_ex x).choose
  have hg_lim : ∀ x : ℝ, Tendsto (fun n => S n (x, q.2)) atTop (𝓝 (g x)) := fun x => (hg_ex x).choose_spec
  have hS_to_g : ∀ n : ℕ, ∀ x : ℝ, |S n (x, q.2) - g x| ≤ 3 * C_sob0 / ((n + 1 : ℕ) : ℝ) * M := fun n x => by
    have ht : Tendsto (fun k => |S n (x, q.2) - S k (x, q.2)|) atTop (𝓝 |S n (x, q.2) - g x|) :=
      ((tendsto_const_nhds.sub (hg_lim x)).abs)
    exact le_of_tendsto ht (eventually_atTop.2 ⟨n, fun k hk => hpair n k hk (x, q.2) hq⟩)
  -- `g` is continuous and `2π`-periodic:
  have hg_unif : TendstoUniformly (fun n x => S n (x, q.2)) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 * C_sob0 * M) / ε)
    refine eventually_atTop.2 ⟨N, fun n hn x => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt_ε : 3 * C_sob0 / ((n + 1 : ℕ) : ℝ) * M < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hgt : 3 * C_sob0 * M < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
      nlinarith
    exact (hS_to_g n x).trans_lt hlt_ε
  have hg_cont : Continuous g :=
    hg_unif.continuous (Eventually.of_forall fun n =>
      show Continuous (fun x : ℝ => S n (x, q.2)) from
        (torusGalSynth_continuousOn hlo hlt n (by omega : 1 ≤ 2) (torusGalProj a_f n 2 h)).comp_continuous
          (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hyE⟩).frequently
  have hg_per : ∀ x : ℝ, g (x + 2 * π) = g x := fun x => by
    have h1 := hg_lim (x + 2 * π)
    have h2 : Tendsto (fun n => S n (x + 2 * π, q.2)) atTop (𝓝 (g x)) := by
      have heq : (fun n => S n (x + 2 * π, q.2)) = fun n => S n (x, q.2) := funext fun n => by
        simpa [PerX] using torusGalSynth_perX a_f n 2 (torusGalProj a_f n 2 h) (x, q.2)
      rw [heq]; exact hg_lim x
    exact tendsto_nhds_unique h1 h2
  -- `g x = h (x, q.2)` by `eq_zero_of_fourier_modes_zero`:
  have hh_cont_x : Continuous (fun x : ℝ => h (x, q.2)) :=
    hh_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hq⟩
  have hmode_lim : ∀ (w : ℝ → ℝ), Continuous w →
      Tendsto (fun n => ∫ x in (0 : ℝ)..(2 * π), S n (x, q.2) * w x) atTop
        (𝓝 (∫ x in (0 : ℝ)..(2 * π), g x * w x)) := fun w hw => by
    have hK_w : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ x ∈ Icc (0 : ℝ) (2 * π), |w x| ≤ Mw := by
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
      refine ⟨max Mw 0, le_max_right _ _, fun x hx => ?_⟩
      have h1 : |w x| ≤ Mw := by simpa [Real.norm_eq_abs] using hMw x hx
      exact h1.trans (le_max_left _ _)
    obtain ⟨Mw, hMw0, hMw⟩ := hK_w
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * π * Mw * (3 * C_sob0 * M)) / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hSn_c : Continuous (fun x : ℝ => S n (x, q.2)) :=
      (torusGalSynth_continuousOn hlo hlt n (by omega : 1 ≤ 2) (torusGalProj a_f n 2 h)).comp_continuous
        (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hyE⟩
    rw [← intervalIntegral.integral_sub
      ((show Continuous (fun x => S n (x, q.2) * w x) from hSn_c.mul hw).intervalIntegrable _ _)
      ((show Continuous (fun x => g x * w x) from hg_cont.mul hw).intervalIntegrable _ _)]
    have hbd : ∀ x ∈ uIoc (0 : ℝ) (2 * π), ‖S n (x, q.2) * w x - g x * w x‖ ≤
        (3 * C_sob0 / ((n + 1 : ℕ) : ℝ) * M) * Mw := fun x hx => by
      rw [uIoc_of_le Real.two_pi_pos.le] at hx
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hS_to_g n x) (hMw x (Ioc_subset_Icc_self hx)) (abs_nonneg _) (by positivity)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hle
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlt_ε : (3 * C_sob0 / ((n + 1 : ℕ) : ℝ) * M) * Mw * (2 * π) < ε := by
      have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hgt : 2 * π * Mw * (3 * C_sob0 * M) < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
      have heq : (3 * C_sob0 / ((n + 1 : ℕ) : ℝ) * M) * Mw * (2 * π) =
          (2 * π * Mw * (3 * C_sob0 * M)) / ((n + 1 : ℕ) : ℝ) := by ring
      rw [heq, div_lt_iff₀ hn_pos]; nlinarith
    exact hle.trans_lt hlt_ε
  have hh_raw_2 : HmLeRaw 1 a_f (π - a_f) 2 h M := hmLeJRaw_mono (by omega) (by omega) hh_raw_3
  have hmode0_eq : ∀ n : ℕ, ∫ x in (0 : ℝ)..(2 * π), S n (x, q.2) = ∫ x in (0 : ℝ)..(2 * π), h (x, q.2) := fun n => by
    have hsp := torusGalProj_spec hlo hlt (K := n) (by omega : 1 ≤ 2) (min_self 2).symm hM hh_contE hh_raw_2
    have hSn_hm : HmLeRaw 1 a_f (π - a_f) 2 (S n) (√(torusGalNormSq hlo hlt n 2 2 (torusGalProj a_f n 2 h))) :=
      torusGalSynth_hmLeJRaw hlo hlt (by omega : 1 ≤ 2) (by omega) _
    have hspS := torusGalProj_spec hlo hlt (K := n) (by omega : 1 ≤ 2) (min_self 2).symm (Real.sqrt_nonneg _)
      (torusGalSynth_continuousOn hlo hlt n (by omega) _) hSn_hm
    have hproj_eq : torusGalProj a_f n 2 (S n) = torusGalProj a_f n 2 h :=
      torusGalProj_torusGalSynth hlo hlt (by omega : 1 ≤ 2) _
    have h0 : cylMode0 1 (S n) q.2 = cylMode0 1 h q.2 := by
      rw [← hspS.1 q.2 hyE, hproj_eq, hsp.1 q.2 hyE]
    unfold cylMode0 at h0
    simp only [Nat.cast_one, mul_one] at h0
    exact mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') h0
  have hmodeCS_eq : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, k ≤ n →
      (∫ x in (0 : ℝ)..(2 * π), S n (x, q.2) * Real.cos ((k : ℝ) * x) =
        ∫ x in (0 : ℝ)..(2 * π), h (x, q.2) * Real.cos ((k : ℝ) * x)) ∧
      (∫ x in (0 : ℝ)..(2 * π), S n (x, q.2) * Real.sin ((k : ℝ) * x) =
        ∫ x in (0 : ℝ)..(2 * π), h (x, q.2) * Real.sin ((k : ℝ) * x)) := fun k hk n hkn => by
    have hsp := torusGalProj_spec hlo hlt (K := n) (by omega : 1 ≤ 2) (min_self 2).symm hM hh_contE hh_raw_2
    have hSn_hm : HmLeRaw 1 a_f (π - a_f) 2 (S n) (√(torusGalNormSq hlo hlt n 2 2 (torusGalProj a_f n 2 h))) :=
      torusGalSynth_hmLeJRaw hlo hlt (by omega : 1 ≤ 2) (by omega) _
    have hspS := torusGalProj_spec hlo hlt (K := n) (by omega : 1 ≤ 2) (min_self 2).symm (Real.sqrt_nonneg _)
      (torusGalSynth_continuousOn hlo hlt n (by omega) _) hSn_hm
    have hproj_eq : torusGalProj a_f n 2 (S n) = torusGalProj a_f n 2 h :=
      torusGalProj_torusGalSynth hlo hlt (by omega : 1 ≤ 2) _
    let kf : Fin n := ⟨k - 1, by omega⟩
    have hkf : kf.1 + 1 = k := by show k - 1 + 1 = k; omega
    constructor
    · have hc : -cylModeC 1 (S n) (kf.1 + 1) q.2 = -cylModeC 1 h (kf.1 + 1) q.2 := by
        rw [← (hspS.2.1 kf q.2 hyE).1, hproj_eq, (hsp.2.1 kf q.2 hyE).1]
      have hc' : cylModeC 1 (S n) k q.2 = cylModeC 1 h k q.2 := by rw [← hkf]; linarith
      unfold cylModeC at hc'
      simp only [Nat.cast_one, mul_one, div_one] at hc'
      exact mul_left_cancel₀ (inv_ne_zero pi_pos.ne') hc'
    · have hs : cylModeS 1 (S n) (kf.1 + 1) q.2 = cylModeS 1 h (kf.1 + 1) q.2 := by
        rw [← (hspS.2.1 kf q.2 hyE).2, hproj_eq, (hsp.2.1 kf q.2 hyE).2]
      rw [hkf] at hs
      unfold cylModeS at hs
      simp only [Nat.cast_one, mul_one, div_one] at hs
      exact mul_left_cancel₀ (inv_ne_zero pi_pos.ne') hs
  have hg_eq_h : ∀ x : ℝ, g x = h (x, q.2) := fun x => sub_eq_zero.1 <|
    eq_zero_of_fourier_modes_zero (g := fun t => g t - h (t, q.2)) (hg_cont.sub hh_cont_x)
      (fun t => by rw [hg_per t]; have := hh_per (t, q.2); simpa [PerX] using this)
      (by
        rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _) (hh_cont_x.intervalIntegrable _ _), sub_eq_zero]
        have h1 : Tendsto (fun n => ∫ t in (0 : ℝ)..(2 * π), S n (t, q.2)) atTop
            (𝓝 (∫ t in (0 : ℝ)..(2 * π), g t)) := by
          simpa using hmode_lim (fun _ => 1) continuous_const
        have h2 : Tendsto (fun n => ∫ t in (0 : ℝ)..(2 * π), S n (t, q.2)) atTop
            (𝓝 (∫ t in (0 : ℝ)..(2 * π), h (t, q.2))) := by
          simp_rw [hmode0_eq]; exact tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2)
      (fun k hk => by
        constructor
        · have hsub : (fun t => (g t - h (t, q.2)) * Real.cos ((k : ℝ) * t)) =
              fun t => g t * Real.cos ((k : ℝ) * t) - h (t, q.2) * Real.cos ((k : ℝ) * t) := funext fun _ => sub_mul _ _ _
          rw [hsub, intervalIntegral.integral_sub
              ((show Continuous (fun t => g t * Real.cos ((k : ℝ) * t)) from
                hg_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
              ((show Continuous (fun t => h (t, q.2) * Real.cos ((k : ℝ) * t)) from
                hh_cont_x.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
              sub_eq_zero]
          have h1 := hmode_lim (fun t => Real.cos ((k : ℝ) * t)) (Real.continuous_cos.comp (continuous_const.mul continuous_id))
          have h2 : Tendsto (fun n => ∫ t in (0 : ℝ)..(2 * π), S n (t, q.2) * Real.cos ((k : ℝ) * t)) atTop
              (𝓝 (∫ t in (0 : ℝ)..(2 * π), h (t, q.2) * Real.cos ((k : ℝ) * t))) :=
            tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => (hmodeCS_eq k hk n hn).1.symm⟩)
          exact tendsto_nhds_unique h1 h2
        · have hsub : (fun t => (g t - h (t, q.2)) * Real.sin ((k : ℝ) * t)) =
              fun t => g t * Real.sin ((k : ℝ) * t) - h (t, q.2) * Real.sin ((k : ℝ) * t) := funext fun _ => sub_mul _ _ _
          rw [hsub, intervalIntegral.integral_sub
              ((show Continuous (fun t => g t * Real.sin ((k : ℝ) * t)) from
                hg_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
              ((show Continuous (fun t => h (t, q.2) * Real.sin ((k : ℝ) * t)) from
                hh_cont_x.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _),
              sub_eq_zero]
          have h1 := hmode_lim (fun t => Real.sin ((k : ℝ) * t)) (Real.continuous_sin.comp (continuous_const.mul continuous_id))
          have h2 : Tendsto (fun n => ∫ t in (0 : ℝ)..(2 * π), S n (t, q.2) * Real.sin ((k : ℝ) * t)) atTop
              (𝓝 (∫ t in (0 : ℝ)..(2 * π), h (t, q.2) * Real.sin ((k : ℝ) * t))) :=
            tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => (hmodeCS_eq k hk n hn).2.symm⟩)
          exact tendsto_nhds_unique h1 h2) x
  rw [hSr_eq, ← hg_eq_h q.1]
  exact hS_to_g K q.1

/-- **Uniform `C¹ → C⁰` bound and continuity of `flatLT ϱ d₀ P g` on `univ ×ˢ P.E`:**
Uniform over `SquareFam`, for any `g` with `PerX 1 g` and `CmLe P 1 g M` (`0 ≤ M`),
`flatLT ϱ d₀ P g` is `ContinuousOn (univ ×ˢ P.E)` and `|flatLT ϱ d₀ P g q| ≤ C_fl * M`! -/
theorem flatLT_continuousOn_and_abs_le (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) :
    ∃ C_fl > 0, ∀ μ ∈ Ioc 0 μ₀,
      let P := fam μ
      let d₀ := torusD0 a_f
      ∀ (g : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M → PerX 1 g → CmLe P 1 g M →
        ContinuousOn (flatLT ϱ d₀ P g) ((univ : Set ℝ) ×ˢ P.E) ∧
        ∀ q : ℝ × ℝ, q.2 ∈ P.E → |flatLT ϱ d₀ P g q| ≤ C_fl * M := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  let d₀ := torusD0 a_f
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨CU, Cp, hCU_pos, hCp_pos, hUp_bd⟩ := squareFam_torusU_and_pStrip_bounds hF 0
  obtain ⟨hKfar_cd, hKfar_all⟩ := WaveTorusVel.Kfar_contDiff_and_bound ϱ hd₀ hd₀'
  obtain ⟨CK, hCK0, hKfar_bd0⟩ := hKfar_all 0
  have hKfar_bd : ∀ z : ℝ × ℝ, ‖WaveTorusVel.Kfar ϱ d₀ z‖ ≤ CK := fun z => by
    have h := hKfar_bd0 0 le_rfl z; rwa [norm_iteratedFDeriv_zero] at h
  have hCK_pos : 0 ≤ CK := hCK0
  have hGcut_int : Integrable (Gcut ϱ d₀) volume := by
    have hGcell : IntegrableOn (Gcut ϱ d₀) cell volume := FarKernelAux.integrableOn_Gcut_cell ϱ (d := d₀)
    have hind : Gcut ϱ d₀ = cell.indicator (Gcut ϱ d₀) := by
      ext y; by_cases hy : y ∈ cell
      · simp [hy]
      · simp [hy, FarKernelAux.Gcut_zero_of_not_mem_cell ϱ hd₀ hd₀' hy]
    rw [hind]
    exact hGcell.integrable_indicator (by unfold cell; exact measurableSet_Icc.prod measurableSet_Icc)
  let IG : ℝ := ∫ z : ℝ × ℝ, ‖Gcut ϱ d₀ z‖
  have hIG_nn : 0 ≤ IG := integral_nonneg fun _ => norm_nonneg _
  let C_fl : ℝ := Cp * IG + Cp * 2 * CK * (2 * π * (2 * π)) + CU + 1
  have hCfl_pos : 0 < C_fl := by dsimp only [C_fl]; positivity
  refine ⟨C_fl, hCfl_pos, fun μ hμ g M hM hg_per hg_cm => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hE_meas : MeasurableSet P.E := hE_eq ▸ measurableSet_symE hlo
  have hE_comp : IsCompact P.E := hE_eq ▸ isCompact_symE hlo
  have hU_bd : ∀ y, |torusU P y| ≤ CU := fun y => by
    have h := (hUp_bd μ hμ 0 le_rfl).1 y
    rwa [iteratedDeriv_zero] at h
  have hp_bd : ∀ y ∈ P.E, |P.p y| ≤ Cp := fun y hy => by
    have h := (hUp_bd μ hμ 0 le_rfl).2 y
    rw [iteratedDeriv_zero] at h
    have hpe : pStrip P y = P.p y := by
      have hy_hi : |y| ≤ P.hi := by simp only [Profile.E, mem_ofPred_eq] at hy; exact hy.2
      have hy_pi : |y| ≤ π := hy_hi.trans hP.hi_lt_pi.le
      unfold pStrip; rw [ite_eq_left hy_pi]
    rwa [← hpe]
  have hp_cont : ContinuousOn P.p P.E := by
    refine (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => ?_
    have hy_hi : |y| ≤ P.hi := by simp only [Profile.E, mem_ofPred_eq] at hy; exact hy.2
    unfold pStrip; rw [ite_eq_left (hy_hi.trans hP.hi_lt_pi.le)]
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  have hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) := hg_cm.1.continuousOn
  have hg_abs : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |g p| ≤ M := fun p hp => by
    have h := hg_cm.2 0 (Nat.zero_le 1) p hp
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h
  have hg_dx_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
      deriv (fun x => g (x, p.2)) p.1 = fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p (1, 0) := fun p hp => by
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p) ((univ : Set ℝ) ×ˢ P.E) p :=
      (hg_cm.1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp : HasDerivAt (fun x : ℝ => g (x, p.2)) (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) p.1 := by
      have h1 := hfd.comp p.1 (hline.hasFDerivAt.hasFDerivWithinAt (s := univ))
        (show MapsTo (fun x : ℝ => (x, p.2)) univ ((univ : Set ℝ) ×ˢ P.E) from fun x _ => ⟨trivial, hp.2⟩)
      change HasDerivAt (g ∘ fun x : ℝ => (x, p.2)) (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) p.1
      simpa using h1.hasDerivWithinAt.hasDerivAt Filter.univ_mem
    exact hcomp.deriv
  have hg_dx_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => g (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) := by
    have hfd_c : ContinuousOn (fun p => fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) ((univ : Set ℝ) ×ˢ P.E) :=
      (((contDiffOn_succ_iff_fderivWithin (n := 0) hU_D).1 hg_cm.1).2.2.continuousOn).clm_apply continuousOn_const
    exact hfd_c.congr fun p hp => hg_dx_eq p hp
  have hg_dx_abs : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |deriv (fun x => g (x, p.2)) p.1| ≤ M := fun p hp => by
    rw [hg_dx_eq p hp, ← Real.norm_eq_abs]
    calc ‖fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p (1, 0)‖
        ≤ ‖fderivWithin ℝ g ((univ : Set ℝ) ×ˢ P.E) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDerivWithin ℝ 1 g ((univ : Set ℝ) ×ˢ P.E) p‖ := by
          rw [norm_iteratedFDerivWithin_one (f := g) (hU_D p hp)]; simp [Prod.norm_def]
      _ ≤ M := hg_cm.2 1 le_rfl p hp
  -- Change of variables in `Tcut`: `Tcut = ∫ z, Gcut z * (1_{P.E}(q.2 - z.2) * P.p (q.2 - z.2) * ∂_x g (q - z))`:
  classical
  let H : ℝ × ℝ → ℝ := fun r => if r.2 ∈ P.E then P.p r.2 * deriv (fun x => g (x, r.2)) r.1 else 0
  have hH_bd : ∀ r : ℝ × ℝ, |H r| ≤ Cp * M := fun r => by
    dsimp only [H]; split_ifs with hr
    · rw [abs_mul]; exact mul_le_mul (hp_bd r.2 hr) (hg_dx_abs r ⟨trivial, hr⟩) (abs_nonneg _) hCp_pos.le
    · rw [abs_zero]; positivity
  have hH_cont_ae : ∀ q : ℝ × ℝ, ∀ᵐ z : ℝ × ℝ ∂volume,
      ContinuousAt (fun a : ℝ × ℝ => Gcut ϱ d₀ z * H (a - z)) q := fun q => by
    have hbdry : volume {z : ℝ × ℝ | (q - z).2 ∈ frontier P.E} = 0 := by
      have hfr_sub : frontier P.E ⊆ ({-(π - a_f), -a_f, a_f, π - a_f} : Set ℝ) := by
        rw [hE_eq, symE_eq_union hlo]
        refine (frontier_union_subset _ _).trans ?_
        rw [frontier_Icc (show -(π - a_f) ≤ -a_f by linarith), frontier_Icc hlt.le]
        intro y hy
        rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
        · rcases h1 with rfl | rfl <;> simp
        · rcases h2 with rfl | rfl <;> simp
      have hfin : ({-(π - a_f), -a_f, a_f, π - a_f} : Set ℝ).Finite := by simp
      have hmeas_zero : volume (frontier P.E) = 0 := measure_mono_null hfr_sub (hfin.measure_zero volume)
      have hpre : {z : ℝ × ℝ | (q - z).2 ∈ frontier P.E} = (univ : Set ℝ) ×ˢ ((fun y => q.2 - y) ⁻¹' frontier P.E) := by
        ext z; simp [Prod.snd_sub]
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
      have hsub_zero : volume ((fun y : ℝ => q.2 - y) ⁻¹' frontier P.E) = 0 := by
        have heq : ((fun y : ℝ => q.2 - y) ⁻¹' frontier P.E) = (fun y : ℝ => -y) ⁻¹' ((fun y : ℝ => y + q.2) ⁻¹' frontier P.E) := by
          ext y; simp [sub_eq_add_neg, add_comm]
        rw [heq, Measure.measure_preimage_neg, measure_preimage_add_right, hmeas_zero]
      rw [hsub_zero, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) hbdry
    by_contra hnot_fr
    apply hz
    refine continuousAt_const.mul ?_
    by_cases hmem : (q - z).2 ∈ interior P.E
    · have hopen : IsOpen ((univ : Set ℝ) ×ˢ interior P.E) := isOpen_univ.prod isOpen_interior
      have hnhds : (univ : Set ℝ) ×ˢ interior P.E ∈ 𝓝 (q - z) := hopen.mem_nhds ⟨trivial, hmem⟩
      have hsub : (univ : Set ℝ) ×ˢ interior P.E ⊆ (univ : Set ℝ) ×ˢ P.E := prod_mono subset_rfl interior_subset
      have hH_eq : H =ᶠ[𝓝 (q - z)] fun w : ℝ × ℝ => P.p w.2 * deriv (fun x => g (x, w.2)) w.1 :=
        Filter.mem_of_superset hnhds fun w hw => show H w = _ by dsimp only [H]; rw [ite_eq_left (interior_subset hw.2)]
      have hc_at : ContinuousAt (fun w : ℝ × ℝ => P.p w.2 * deriv (fun x => g (x, w.2)) w.1) (q - z) :=
        ((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul hg_dx_cont).continuousAt
          (Filter.mem_of_superset hnhds hsub)
      exact ContinuousAt.comp (g := H) (f := fun a : ℝ × ℝ => a - z) (hc_at.congr hH_eq.symm)
        (continuousAt_id.sub continuousAt_const)
    · have hout : (q - z).2 ∉ P.E := fun h => hnot_fr ⟨subset_closure h, hmem⟩
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ (P.E)ᶜ) := isOpen_univ.prod hE_comp.isClosed.isOpen_compl
      have hnhds : (univ : Set ℝ) ×ˢ (P.E)ᶜ ∈ 𝓝 (q - z) := hopen.mem_nhds ⟨trivial, hout⟩
      have hH_eq : H =ᶠ[𝓝 (q - z)] fun _ : ℝ × ℝ => (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw => show H w = _ by dsimp only [H]; rw [ite_eq_right hw.2]
      exact ContinuousAt.comp (g := H) (f := fun a : ℝ × ℝ => a - z) (continuousAt_const.congr hH_eq.symm)
        (continuousAt_id.sub continuousAt_const)
  have hTcut_eq : ∀ q : ℝ × ℝ,
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q =
        ∫ z : ℝ × ℝ, Gcut ϱ d₀ z * H (q - z) := fun q => by
    unfold Tcut
    simp only [div_one, Pi.zero_apply, sub_zero, add_zero]
    have h1 : ∀ x' : ℝ, (∫ y' in P.E, Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun x => g (x, y')) x')) =
        ∫ y' : ℝ, Gcut ϱ d₀ (q.1 - x', q.2 - y') * H (x', y') := fun x' => by
      rw [← integral_indicator hE_meas]
      congr 1; funext y'; by_cases hy : y' ∈ P.E <;> simp [H, hy]
    simp_rw [h1]
    have hshift_int : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q - p) * H p) volume := by
      have hG_s : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q - p)) volume := by
        simpa [sub_eq_add_neg] using hGcut_int.comp_sub_left q
      have hH_am : AEStronglyMeasurable H volume := by
        have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ => P.p r.2 * deriv (fun x => g (x, r.2)) r.1)
            (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) :=
          ((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul hg_dx_cont).aestronglyMeasurable
            (MeasurableSet.univ.prod hE_meas)
        have h3 : Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun r : ℝ × ℝ => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) = H := by
          ext r; by_cases hr : r.2 ∈ P.E <;> simp [H, hr]
        have h2 := (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2 h1
        rwa [h3] at h2
      exact (hG_s.norm.const_mul (Cp * M)).mono' (hG_s.aestronglyMeasurable.mul hH_am)
        (Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_eq_abs (H p), mul_comm (Cp * M)]
          exact mul_le_mul_of_nonneg_left (hH_bd p) (norm_nonneg _))
    have hpair_eq : ∀ x' y' : ℝ, Gcut ϱ d₀ (q.1 - x', q.2 - y') * H (x', y') = Gcut ϱ d₀ (q - (x', y')) * H (x', y') :=
      fun _ _ => rfl
    simp_rw [hpair_eq]
    rw [Measure.volume_eq_prod] at hshift_int ⊢
    rw [← integral_prod _ hshift_int]
    rw [← Measure.volume_eq_prod]
    simpa [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self (fun z : ℝ × ℝ => Gcut ϱ d₀ z * H (q - z)) volume q
  have hTcut_cont : Continuous (fun q : ℝ × ℝ => Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q) := by
    simp_rw [hTcut_eq]
    have hH_am : AEStronglyMeasurable H volume := by
      have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ => P.p r.2 * deriv (fun x => g (x, r.2)) r.1)
          (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) :=
        ((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul hg_dx_cont).aestronglyMeasurable
          (MeasurableSet.univ.prod hE_meas)
      have h3 : Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun r : ℝ × ℝ => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) = H := by
        ext r; by_cases hr : r.2 ∈ P.E <;> simp [H, hr]
      simpa [h3] using (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2 h1
    refine continuous_iff_continuousAt.2 fun q₀ => continuousAt_of_dominated
      (bound := fun z : ℝ × ℝ => (Cp * M) * ‖Gcut ϱ d₀ z‖)
      (Eventually.of_forall fun q => hGcut_int.aestronglyMeasurable.mul
        (hH_am.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving))
      (Eventually.of_forall fun q => Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_eq_abs (H (q - z)), mul_comm (Cp * M)]
        exact mul_le_mul_of_nonneg_left (hH_bd (q - z)) (norm_nonneg _))
      (hGcut_int.norm.const_mul (Cp * M)) (hH_cont_ae q₀)
  have hTcut_abs : ∀ q : ℝ × ℝ, |Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q| ≤ Cp * IG * M := fun q => by
    rw [hTcut_eq q, ← Real.norm_eq_abs]
    calc ‖∫ z : ℝ × ℝ, Gcut ϱ d₀ z * H (q - z)‖
        ≤ ∫ z : ℝ × ℝ, ‖Gcut ϱ d₀ z * H (q - z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℝ × ℝ, (Cp * M) * ‖Gcut ϱ d₀ z‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hGcut_int.norm.const_mul (Cp * M)) (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs (H (q - z)), mul_comm (Cp * M)]
          exact mul_le_mul_of_nonneg_left (hH_bd (q - z)) (norm_nonneg _)
      _ = Cp * IG * M := by rw [integral_const_mul]; dsimp only [IG]; ring
  -- Far term `∫ x' in -π..π, ∫ y' in P.E, P.p y' * (g q - g (x', y')) * (Kfar (q - (x', y'))).2`:
  let KfarTerm : ℝ × ℝ → ℝ := fun q =>
    ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (g q - g (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2
  have hKfar_cont : ContinuousOn KfarTerm ((univ : Set ℝ) ×ˢ P.E) := by
    let μK : Measure (ℝ × ℝ) := (volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)
    have hμK_eq : μK = volume.restrict (Icc (-π) π ×ˢ P.E) := by
      dsimp only [μK]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hK_c2 : Continuous (fun z : ℝ × ℝ => (WaveTorusVel.Kfar ϱ d₀ z).2) := continuous_snd.comp hKfar_cd.continuous
    have hKfar_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, KfarTerm q =
        ∫ p : ℝ × ℝ, P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2 ∂μK := fun q _ => by
      dsimp only [KfarTerm]
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hint : Integrable (fun p : ℝ × ℝ => P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2) μK := by
        rw [hμK_eq]
        exact (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
          (continuousOn_const.sub (hg_cont.mono (prod_mono (subset_univ _) subset_rfl)))).mul
          (hK_c2.comp (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact (isCompact_Icc.prod hE_comp)
      exact (integral_prod _ hint).symm
    have hcont_int : ContinuousOn (fun q => ∫ p : ℝ × ℝ, P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2 ∂μK)
        ((univ : Set ℝ) ×ˢ P.E) := by
      refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun ⟨q₀, hq₀⟩ => ?_)
      refine continuousAt_of_dominated (bound := fun _ : ℝ × ℝ => Cp * (2 * M) * CK)
        (Eventually.of_forall fun ⟨q, hq⟩ => by
          rw [hμK_eq]
          exact ((((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
            (continuousOn_const.sub (hg_cont.mono (prod_mono (subset_univ _) subset_rfl)))).mul
            (hK_c2.comp (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact
            (isCompact_Icc.prod hE_comp)).aestronglyMeasurable)
        (Eventually.of_forall fun ⟨q, hq⟩ => by
          rw [hμK_eq]
          filter_upwards [ae_restrict_mem (measurableSet_Icc.prod hE_meas)] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hsub : |g q - g p| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hg_abs q hq, hg_abs p ⟨trivial, hp.2⟩])
          have hk2 : |(WaveTorusVel.Kfar ϱ d₀ (q - p)).2| ≤ CK := by
            have h1 := hKfar_bd (q - p)
            exact (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
          exact mul_le_mul (mul_le_mul (hp_bd p.2 hp.2) hsub (abs_nonneg _) hCp_pos.le) hk2 (abs_nonneg _) (by positivity))
        (by
          rw [hμK_eq]
          exact integrableOn_const (hs := (isCompact_Icc.prod hE_comp).measure_lt_top.ne))
        (by
          filter_upwards with p
          have h1 : Continuous (fun q : ((univ : Set ℝ) ×ˢ P.E) => g q.1) := continuousOn_iff_continuous_domRestrict.1 hg_cont
          have h2 : Continuous (fun q : ((univ : Set ℝ) ×ˢ P.E) => (WaveTorusVel.Kfar ϱ d₀ (q.1 - p)).2) :=
            hK_c2.comp (continuous_subtypeVal.sub continuous_const)
          exact ((continuous_const.mul (h1.sub continuous_const)).mul h2).continuousAt)
    exact hcont_int.congr hKfar_eq
  have hKfar_abs : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |KfarTerm q| ≤ Cp * 2 * CK * (2 * π * (2 * π)) * M := fun q hq => by
    let μK : Measure (ℝ × ℝ) := (volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)
    have hμK_eq : μK = volume.restrict (Icc (-π) π ×ˢ P.E) := by
      dsimp only [μK]; rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hK_c2 : Continuous (fun z : ℝ × ℝ => (WaveTorusVel.Kfar ϱ d₀ z).2) := continuous_snd.comp hKfar_cd.continuous
    have hKfar_eq : KfarTerm q = ∫ p : ℝ × ℝ, P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2 ∂μK := by
      dsimp only [KfarTerm]
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hint : Integrable (fun p : ℝ × ℝ => P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2) μK := by
        rw [hμK_eq]
        exact (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
          (continuousOn_const.sub (hg_cont.mono (prod_mono (subset_univ _) subset_rfl)))).mul
          (hK_c2.comp (continuous_const.sub continuous_id)).continuousOn).integrableOn_compact (isCompact_Icc.prod hE_comp)
      exact (integral_prod _ hint).symm
    rw [hKfar_eq, hμK_eq, ← Real.norm_eq_abs]
    have hvol : (volume (Icc (-π) π ×ˢ P.E)).toReal ≤ 2 * π * (2 * π) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [pi_pos])]
      have hsub : P.E ⊆ Icc (-π) π := fun y hy => by
        rw [hE_eq] at hy; simp only [symE, mem_ofPred_eq] at hy
        exact abs_le.1 (hy.2.trans (by linarith))
      have hE_le : (volume P.E).toReal ≤ 2 * π := by
        calc (volume P.E).toReal ≤ (volume (Icc (-π) π)).toReal :=
              ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (measure_mono hsub)
          _ = 2 * π := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring
      have h2π_eq : π - -π = 2 * π := by ring
      rw [h2π_eq]
      exact mul_le_mul_of_nonneg_left hE_le (by linarith [pi_pos])
    calc ‖∫ p in Icc (-π) π ×ˢ P.E, P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q - p)).2‖
        ≤ (Cp * (2 * M) * CK) * (volume (Icc (-π) π ×ˢ P.E)).toReal := by
          refine norm_setIntegral_le_of_norm_le_const (isCompact_Icc.prod hE_comp).measure_lt_top fun p hp => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hsub : |g q - g p| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hg_abs q hq, hg_abs p ⟨trivial, hp.2⟩])
          have hk2 : |(WaveTorusVel.Kfar ϱ d₀ (q - p)).2| ≤ CK := by
            have h1 := hKfar_bd (q - p)
            exact (le_max_right _ _).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using h1)
          exact mul_le_mul (mul_le_mul (hp_bd p.2 hp.2) hsub (abs_nonneg _) hCp_pos.le) hk2 (abs_nonneg _) (by positivity)
      _ ≤ (Cp * (2 * M) * CK) * (2 * π * (2 * π)) := mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = Cp * 2 * CK * (2 * π * (2 * π)) * M := by ring
  constructor
  · have heq : flatLT ϱ d₀ P g = fun q =>
        (Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q - KfarTerm q) -
          torusU P q.2 * deriv (fun x => g (x, q.2)) q.1 := by
      ext q; unfold flatLT flatT0; rfl
    rw [heq]
    have hU_c : ContinuousOn (fun q : ℝ × ℝ => torusU P q.2) ((univ : Set ℝ) ×ˢ P.E) :=
      ((torusU_contDiff_and_periodic hP).1.continuous.comp continuous_snd).continuousOn
    exact (hTcut_cont.continuousOn.sub hKfar_cont).sub (hU_c.mul hg_dx_cont)
  · intro q hq
    unfold flatLT flatT0
    have h1 := hTcut_abs q
    have h2 := hKfar_abs q ⟨trivial, hq⟩
    have h3 : |torusU P q.2 * deriv (fun x => g (x, q.2)) q.1| ≤ CU * M := by
      rw [abs_mul]; exact mul_le_mul (hU_bd q.2) (hg_dx_abs q ⟨trivial, hq⟩) (abs_nonneg _) hCU_pos.le
    have htri : |(Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q - KfarTerm q) -
          torusU P q.2 * deriv (fun x => g (x, q.2)) q.1| ≤
        |Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q| +
        |KfarTerm q| + |torusU P q.2 * deriv (fun x => g (x, q.2)) q.1| := by
      calc _ ≤ |Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q - KfarTerm q| +
                |torusU P q.2 * deriv (fun x => g (x, q.2)) q.1| := abs_sub _ _
        _ ≤ (|Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q| + |KfarTerm q|) +
            |torusU P q.2 * deriv (fun x => g (x, q.2)) q.1| := add_le_add (abs_sub _ _) le_rfl
    calc |(Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q - KfarTerm q) -
            torusU P q.2 * deriv (fun x => g (x, q.2)) q.1|
        ≤ Cp * IG * M + Cp * 2 * CK * (2 * π * (2 * π)) * M + CU * M :=
          htri.trans (add_le_add (add_le_add h1 h2) h3)
      _ ≤ C_fl * M := by dsimp only [C_fl]; nlinarith

/-! ### Section 2A: Regularity Weakening, `∂_x` Norm Bound, Minkowski Inequality, and Cauchy Tail Defect -/

/-- Restrict a `TorusLinData` at order `r` to a lower order `m ≤ r`, supplying the
pointwise measurability of `R1Op` and `R2Op` on `H^m` functions. -/
def TorusLinData.weaken {ϱ : GevreyBump} {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    {hF : SquareFam a_f c_f C_f μ₀ fam} {r m : ℕ} {μ : ℝ} {hμ : μ ∈ Ioc 0 μ₀} {T : ℝ}
    (D : TorusLinData ϱ hF r μ hμ T) (hm : m ≤ r)
    (hR1_m : ∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∃ B, HmLe 1 (fam μ) m f B) →
      ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
        AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R1Op ϱ (torusD0 a_f) torusD1 (fam μ) (D.Z1 s) f) q)
          (volume.restrict (Icc (-T) 0)))
    (hR2_m : ∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
      (∃ B, HmLe 1 (fam μ) m f B) →
      ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
        AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R2Op ϱ (torusD0 a_f) torusD1 (fam μ) (D.Φ s) (D.Z s) (D.Z1 s) f) q)
          (volume.restrict (Icc (-T) 0))) :
    TorusLinData ϱ hF m μ hμ T where
  Z := D.Z
  Z1 := D.Z1
  Φ := D.Φ
  cr := D.cr
  δ := D.δ
  δ_rem := D.δ_rem
  Λ := D.Λ
  M_cr := D.M_cr
  hδ0 := D.hδ0
  hδr0 := D.hδr0
  hδr1 := D.hδr1
  hΛ0 := D.hΛ0
  hMcr0 := D.hMcr0
  hZ := fun s hs =>
    ⟨(D.hZ s hs).1.of_le (by exact_mod_cast (show m + 4 ≤ r + 4 by omega)),
     fun l hl => (D.hZ s hs).2.1 l (by omega), (D.hZ s hs).2.2.1, (D.hZ s hs).2.2.2⟩
  hZ1 := fun s hs =>
    ⟨(D.hZ1 s hs).1.of_le (by exact_mod_cast (show m + 4 ≤ r + 4 by omega)),
     fun l hl => (D.hZ1 s hs).2.1 l (by omega), (D.hZ1 s hs).2.2.1, (D.hZ1 s hs).2.2.2.1, (D.hZ1 s hs).2.2.2.2⟩
  hZZ1 := fun s hs l hl => D.hZZ1 s hs l (by omega)
  hΦ := fun s hs =>
    ⟨(D.hΦ s hs).1.of_le (by exact_mod_cast (show m + 3 ≤ r + 3 by omega)),
     fun l hl => (D.hΦ s hs).2.1 l (by omega), (D.hΦ s hs).2.2.1, (D.hΦ s hs).2.2.2⟩
  hcr := fun s hs =>
    ⟨(D.hcr s hs).1, (D.hcr s hs).2.1,
     ⟨(D.hcr s hs).2.2.1.1.of_le (by exact_mod_cast (show m - 2 ≤ r - 2 by omega)),
      fun l hl => (D.hcr s hs).2.2.1.2 l (by omega)⟩,
     Nonlinear.HmLe_mono_m hm (D.hcr s hs).2.2.2⟩
  hc1_meas := D.hc1_meas
  hc2_meas := D.hc2_meas
  hcr_meas := D.hcr_meas
  hR1_meas := hR1_m
  hR2_meas := hR2_m

/-- **Exact `K`-free `H^{r-1}` norm bound for `∂_x` on `TorusGal a K r`:**
`torusGalNormSq (r - 1) (torusGalDxCLM U) ≤ torusGalNormSq r U`! -/
lemma torusGal_dx_normSq_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (U : TorusGal a K r) :
    torusGalNormSq hlo hlt K r (r - 1) (torusGalDxCLM a K r U) ≤ torusGalNormSq hlo hlt K r r U := by
  have hderiv_eq : ∀ i j : ℕ,
      torusGalDerivSq hlo hlt K r i j (torusGalDxCLM a K r U) = torusGalDerivSq hlo hlt K r (i + 1) j U := fun i j => by
    rw [torusGalDerivSq_formula, torusGalDerivSq_formula, torusGalDxCLM_apply_zero, map_zero, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, ite_self, zero_add]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [torusGalDxCLM_apply_mode]
    simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (k.1 + 1) : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ))]
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]; ring
  unfold torusGalNormSq torusGalNormSqJ
  calc ∑ i ∈ Finset.range (r - 1 + 1), ∑ j ∈ Finset.range (min (r - 1) (r - 1 - i) + 1),
        torusGalDerivSq hlo hlt K r i j (torusGalDxCLM a K r U)
      = ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (min (r - 1) (r - 1 - i) + 1),
          torusGalDerivSq hlo hlt K r (i + 1) j U := by
        rw [Nat.sub_add_cancel hr]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hderiv_eq i j
    _ ≤ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (min r (r - (i + 1)) + 1),
          torusGalDerivSq hlo hlt K r (i + 1) j U := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (le_min ((min_le_left _ _).trans (Nat.sub_le r 1))
            (by have := min_le_right (r - 1) (r - 1 - i); omega))))
          (fun _ _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ U)
    _ ≤ ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
          torusGalDerivSq hlo hlt K r i j U := by
        rw [Finset.sum_range_succ']
        have h0_nn : 0 ≤ ∑ j ∈ Finset.range (min r (r - 0) + 1), torusGalDerivSq hlo hlt K r 0 j U :=
          Finset.sum_nonneg fun _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ U
        linarith

/-- Triangle inequality for `√(torusGalNormSq m ·)`. -/
lemma sqrt_torusGalNormSq_add_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m : ℕ)
    (U V : TorusGal a K r) :
    √(torusGalNormSq hlo hlt K r m (U + V)) ≤
      √(torusGalNormSq hlo hlt K r m U) + √(torusGalNormSq hlo hlt K r m V) := by
  have hderiv_add : ∀ i j : ℕ,
      torusGalDerivSq hlo hlt K r i j (U + V) ≤
        (√(torusGalDerivSq hlo hlt K r i j U) + √(torusGalDerivSq hlo hlt K r i j V)) ^ 2 := fun i j => by
    let α : Option (Fin K × Bool) → ℝ := fun idx => match idx with
      | none => if i = 0 then √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ else 0
      | some (k, false) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖
      | some (k, true) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖
    let β : Option (Fin K × Bool) → ℝ := fun idx => match idx with
      | none => if i = 0 then √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j V.1‖ else 0
      | some (k, false) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (V.2 k).1‖
      | some (k, true) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (V.2 k).2‖
    have hsum_sq : ∀ (W : TorusGal a K r),
        torusGalDerivSq hlo hlt K r i j W =
          ∑ idx : Option (Fin K × Bool), (match idx with
            | none => if i = 0 then √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j W.1‖ else 0
            | some (k, false) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (W.2 k).1‖
            | some (k, true) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (W.2 k).2‖) ^ 2 := fun W => by
      rw [torusGalDerivSq_formula, Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      congr 1
      · split_ifs
        · rw [mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
        · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt pi_pos.le,
            ← pow_mul, mul_comm i 2]
        ring
    have hterm_le : ∀ idx : Option (Fin K × Bool),
        (match idx with
          | none => if i = 0 then √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j (U + V).1‖ else 0
          | some (k, false) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j ((U + V).2 k).1‖
          | some (k, true) => √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j ((U + V).2 k).2‖) ^ 2 ≤
        (α idx + β idx) ^ 2 := fun idx => by
      rcases idx with _ | ⟨k, _ | _⟩
      · dsimp only [α, β]
        split_ifs
        · refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j (U.1 + V.1)‖
              = √(2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1 + H1D.derivL2CLM hlo hlt r j V.1‖ := by rw [map_add]
            _ ≤ √(2 * π) * (‖H1D.derivL2CLM hlo hlt r j U.1‖ + ‖H1D.derivL2CLM hlo hlt r j V.1‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
            _ = _ := by ring
        · simp
      · dsimp only [α, β]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j ((U.2 k).1 + (V.2 k).1)‖
            = √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (U.2 k).1 + H1D.derivL2CLM hlo hlt r j (V.2 k).1‖ := by
              rw [map_add]
          _ ≤ √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ + ‖H1D.derivL2CLM hlo hlt r j (V.2 k).1‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = _ := by ring
      · dsimp only [α, β]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j ((U.2 k).2 + (V.2 k).2)‖
            = √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2 + H1D.derivL2CLM hlo hlt r j (V.2 k).2‖ := by
              rw [map_add]
          _ ≤ √π * ((k.1 + 1 : ℕ) : ℝ) ^ i * (‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ + ‖H1D.derivL2CLM hlo hlt r j (V.2 k).2‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = _ := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Option (Fin K × Bool))) α β
    have hcross : ∑ idx, α idx * β idx ≤ √(∑ idx, α idx ^ 2) * √(∑ idx, β idx ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    rw [hsum_sq (U + V), hsum_sq U, hsum_sq V]
    have htot : ∑ idx, (α idx + β idx) ^ 2 = (∑ idx, α idx ^ 2) + 2 * (∑ idx, α idx * β idx) + (∑ idx, β idx ^ 2) := by
      have h1 : (∑ idx, (α idx + β idx) ^ 2) = ∑ idx, (α idx ^ 2 + 2 * (α idx * β idx) + β idx ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc _ ≤ ∑ idx, (α idx + β idx) ^ 2 := Finset.sum_le_sum fun idx _ => hterm_le idx
      _ = _ := htot
      _ ≤ _ := by linarith
  -- Flatten the double sum via `Sigma` and apply `Finset.sum_mul_sq_le_sq_mul_sq`:
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (m + 1)).sigma fun i => Finset.range (min m (m - i) + 1)
  have hsum_eq : ∀ W : TorusGal a K r,
      torusGalNormSq hlo hlt K r m W = ∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 W := fun W => by
    unfold torusGalNormSq torusGalNormSqJ; rw [Finset.sum_sigma]
  rw [hsum_eq (U + V), hsum_eq U, hsum_eq V]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => √(torusGalDerivSq hlo hlt K r p.1 p.2 U))
    (fun p => √(torusGalDerivSq hlo hlt K r p.1 p.2 V))
  have hsqU : ∑ p ∈ S, √(torusGalDerivSq hlo hlt K r p.1 p.2 U) ^ 2 =
      ∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 U :=
    Finset.sum_congr rfl fun p _ => Real.sq_sqrt (torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 U)
  have hsqV : ∑ p ∈ S, √(torusGalDerivSq hlo hlt K r p.1 p.2 V) ^ 2 =
      ∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 V :=
    Finset.sum_congr rfl fun p _ => Real.sq_sqrt (torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 V)
  rw [hsqU, hsqV] at hcs
  have hcross : ∑ p ∈ S, √(torusGalDerivSq hlo hlt K r p.1 p.2 U) * √(torusGalDerivSq hlo hlt K r p.1 p.2 V) ≤
      √(∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 U) * √(∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 V) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun p _ => torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 U)]
    exact Real.le_sqrt_of_sq_le hcs
  have htot : ∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 (U + V) ≤
      (∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 U) +
      2 * (∑ p ∈ S, √(torusGalDerivSq hlo hlt K r p.1 p.2 U) * √(torusGalDerivSq hlo hlt K r p.1 p.2 V)) +
      (∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 V) := by
    calc ∑ p ∈ S, torusGalDerivSq hlo hlt K r p.1 p.2 (U + V)
        ≤ ∑ p ∈ S, (√(torusGalDerivSq hlo hlt K r p.1 p.2 U) + √(torusGalDerivSq hlo hlt K r p.1 p.2 V)) ^ 2 :=
          Finset.sum_le_sum fun p _ => hderiv_add p.1 p.2
      _ = ∑ p ∈ S, (torusGalDerivSq hlo hlt K r p.1 p.2 U +
            2 * (√(torusGalDerivSq hlo hlt K r p.1 p.2 U) * √(torusGalDerivSq hlo hlt K r p.1 p.2 V)) +
            torusGalDerivSq hlo hlt K r p.1 p.2 V) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [add_sq, Real.sq_sqrt (torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 U),
              Real.sq_sqrt (torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 V)]
          ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun p _ => torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 U),
      Real.sq_sqrt (Finset.sum_nonneg fun p _ => torusGalDerivSq_nonneg hlo hlt K r p.1 p.2 V)]
  linarith

lemma sqrt_torusGalNormSq_neg {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m : ℕ)
    (U : TorusGal a K r) :
    √(torusGalNormSq hlo hlt K r m (-U)) = √(torusGalNormSq hlo hlt K r m U) := by
  congr 1; unfold torusGalNormSq torusGalNormSqJ
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [torusGalDerivSq_formula, torusGalDerivSq_formula]
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg, norm_neg]

lemma sqrt_torusGalNormSq_sub_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r m : ℕ)
    (U V : TorusGal a K r) :
    √(torusGalNormSq hlo hlt K r m (U - V)) ≤
      √(torusGalNormSq hlo hlt K r m U) + √(torusGalNormSq hlo hlt K r m V) := by
  rw [sub_eq_add_neg]
  exact (sqrt_torusGalNormSq_add_le hlo hlt K r m U (-V)).trans_eq (by rw [sqrt_torusGalNormSq_neg])

/-- Helper: `HmLe 1 P m` and `CylHmSub` norm bound from `√(torusGalNormSq m U) ≤ B`. -/
lemma torusGalSynth_hmLe_of_normSq {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ r) (U : TorusGal a K r) {B : ℝ}
    (hB : √(torusGalNormSq hlo hlt K r m U) ≤ B) :
    HmLe 1 P m (torusGalSynth a K r U) B := by
  have hraw := torusGalSynth_hmLeJRaw hlo hlt hr (m := m) (J := m) (by omega) U
  refine ⟨?_, ?_⟩
  · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1
  · change hmSqRaw 1 P.lo P.hi m m _ ≤ _
    rw [hlo_eq, hhi_eq]
    exact hraw.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2))

lemma cylHmOfFn_torusGalSynth_norm_le {a : ℝ} (hlo : 0 < a) (hlt : a < π - a)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a)
    {K r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ r) (U : TorusGal a K r) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : √(torusGalNormSq hlo hlt K r m U) ≤ B) :
    ‖cylHmOfFn 1 (stripOfTorus P) m (torusGalSynth a K r U)‖ ≤ B := by
  have hhm := torusGalSynth_hmLe_of_normSq hlo hlt hlo_eq hhi_eq hr hm U hB
  exact (cylHmOfFn_spec (N := 1) le_rfl (stripOfTorus_isStrip hP) hB0
    (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm)).2

/-! ### Section 2B: Cauchy Tail Defect Bound and Pointwise Mild Limit Equation -/

/-- Helper: `HmLe 1 P k` to `HmLeRaw 1 a_f (π - a_f) k` conversion. -/
private lemma hmLe_to_raw {a_f : ℝ} {P : Profile} (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {k : ℕ} {g : ℝ × ℝ → ℝ} {M : ℝ} (hg : HmLe 1 P k g M) :
    HmLeRaw 1 a_f (π - a_f) k g M := by
  refine ⟨?_, ?_⟩
  · have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
  · have hs := hg.2; change hmSqRaw 1 P.lo P.hi k k g ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs

/-- Helper: `HmLe 1 P k` of `-(c * ∂_x f)` from `CmLe P k c` and `HmLe 1 P k (∂_x f)`. -/
private lemma hmLe_neg_mul_dx_of_cm {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) (k : ℕ)
    {c f : ℝ × ℝ → ℝ} {Mc Mf : ℝ} (hMc : 0 ≤ Mc) (hMf : 0 ≤ Mf)
    (hc_per : PerX 1 c) (hc_cm : CmLe (fam μ) k c Mc)
    (hf_hm : HmLe 1 (fam μ) k f Mf) :
    HmLe 1 (fam μ) k (fun q => -(c q * f q))
      ((squareFam_HmLeJ_mul_of_Cm hF k k).choose * Mc * Mf) := by
  have hspec := (squareFam_HmLeJ_mul_of_Cm hF k k).choose_spec
  have h1 : HmLe 1 (fam μ) k (fun q => c q * f q) ((squareFam_HmLeJ_mul_of_Cm hF k k).choose * Mc * Mf) :=
    hspec.2 μ hμ c f Mc Mf hMc hMf hc_cm.1 hc_cm.2 (fun x y => by simpa [PerX] using hc_per (x, y)) hf_hm
  have h2 := Nonlinear.HmLe_smul (-1 : ℝ) (P := fam μ) (N := (1 : ℝ)) h1
  have heq : (fun q => (-1 : ℝ) * (c q * f q)) = fun q => -(c q * f q) := funext fun _ => by ring
  rw [heq, abs_neg, abs_one, one_mul] at h2
  exact h2

/-- Helper: `HmLe 1 P k` of `-(c * f)` from `HmLe 1 P k c` and `HmLe 1 P k f` (`3 ≤ k`). -/
private lemma hmLe_neg_mul_of_hm {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {k : ℕ} (hk : 3 ≤ k) {c f : ℝ × ℝ → ℝ} {Mc Mf : ℝ} (hMc : 0 ≤ Mc) (hMf : 0 ≤ Mf)
    (hc_per : PerX 1 c) (hc_cont : ContinuousOn c ((univ : Set ℝ) ×ˢ P.E)) (hc_hm : HmLe 1 P k c Mc)
    (hf_per : PerX 1 f) (hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ P.E)) (hf_hm : HmLe 1 P k f Mf)
    (hE_eq : P.E = symE a_f (π - a_f)) :
    HmLe 1 P k (fun q => -(c q * f q))
      ((hmLeRaw_mul_hm hlo hlt (m := k) hk).choose * Mc * Mf) := by
  have hspec := (hmLeRaw_mul_hm hlo hlt (m := k) hk).choose_spec
  have h1 := hspec.2 1 le_rfl c f Mc Mf hMc hMf
    (fun q => by simpa [PerXRaw, PerX] using hc_per q) (hE_eq ▸ hc_cont)
    (by simpa [Nat.cast_one] using hmLe_to_raw hlo_eq hhi_eq hc_hm)
    (fun q => by simpa [PerXRaw, PerX] using hf_per q) (hE_eq ▸ hf_cont)
    (by simpa [Nat.cast_one] using hmLe_to_raw hlo_eq hhi_eq hf_hm)
  simp only [Nat.cast_one] at h1
  have h1P : HmLe 1 P k (fun q => c q * f q) ((hmLeRaw_mul_hm hlo hlt (m := k) hk).choose * Mc * Mf) := by
    refine ⟨?_, ?_⟩
    · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact h1.1
    · change hmSqRaw 1 P.lo P.hi k k _ ≤ _; rw [hlo_eq, hhi_eq]; exact h1.2
  have h2 := Nonlinear.HmLe_smul (-1 : ℝ) (P := P) (N := (1 : ℝ)) h1P
  have heq : (fun q => (-1 : ℝ) * (c q * f q)) = fun q => -(c q * f q) := funext fun _ => by ring
  rw [heq, abs_neg, abs_one, one_mul] at h2
  exact h2

/-- **Quantitative Galerkin Mode-Truncation Defect Bound (Cauchy Step):**
For `8 ≤ r`, `m := r - 2`, `K₁ ≤ K₂`, `U₁ : TorusGal a_f K₁ r` odd with `√(torusGalNormSq r U₁) ≤ B`,
the defect between `embed (A_{K₁, r} s U₁ + P_{K₁, r} (sobolevRep F))` and
`A_{K₂, m} s (embed U₁) + P_{K₂, m} (sobolevRep F)` has `H^m` norm
`≤ ((m + 1) / (K₁ + 1)) * M_tail` where `M_tail` is **independent of `K₁, K₂`**! -/
lemma torusGal_tail_defect_bound (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {r : ℕ} (hr : 8 ≤ r)
    {C_lin : ℝ} (hClin_pos : 0 < C_lin)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (D : TorusLinData ϱ hF r μ hμ T)
    {s : ℝ} (hs : s ∈ Icc (-T) 0) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (A₁ : TorusGal a_f K₁ r →L[ℝ] TorusGal a_f K₁ r)
    (A₂ : TorusGal a_f K₂ (r - 2) →L[ℝ] TorusGal a_f K₂ (r - 2))
    (U₁ : TorusGal a_f K₁ r) (hU₁_odd : IsOddTorusGal a_f K₁ r U₁)
    {B : ℝ} (hB0 : 0 ≤ B) (hU₁_bd : √(torusGalNormSq hF.a_pos (by linarith [hF.a_lt, pi_pos]) K₁ r r U₁) ≤ B)
    (Fs : ℝ × ℝ → ℝ) {M_F : ℝ} (hMF : 0 ≤ M_F) (hFs_hm : HmLe 1 (fam μ) r Fs M_F)
    (hA₁_eq :
      let ha0 := hF.a_pos; let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ; let hP := hF.torus μ hμ; let d₀ := torusD0 a_f; let d₁ := torusD1
      let f₁ := torusGalSynth a_f K₁ r U₁
      A₁ U₁ =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K₁ r (by omega) U₁ +
        torusGalProj a_f K₁ r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f₁ (x, q.2)) q.1)) +
        torusGalProj a_f K₁ r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f₁ (x, q.2)) q.1)) +
        torusGalProj a_f K₁ r (fun q => -(D.cr s q * deriv (fun x => f₁ (x, q.2)) q.1)) +
        torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f₁)) +
        torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f₁)))
    (hA₂_eq :
      let ha0 := hF.a_pos; let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
      let P := fam μ; let hP := hF.torus μ hμ; let d₀ := torusD0 a_f; let d₁ := torusD1
      let U_emb := torusGalEmbedCLM ha0 hlt hK (by omega : r - 2 ≤ r) U₁
      let f_emb := torusGalSynth a_f K₂ (r - 2) U_emb
      A₂ U_emb =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K₂ (r - 2) (by omega) U_emb +
        torusGalProj a_f K₂ (r - 2) (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f_emb (x, q.2)) q.1)) +
        torusGalProj a_f K₂ (r - 2) (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f_emb (x, q.2)) q.1)) +
        torusGalProj a_f K₂ (r - 2) (fun q => -(D.cr s q * deriv (fun x => f_emb (x, q.2)) q.1)) +
        torusGalProj a_f K₂ (r - 2) (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f_emb)) +
        torusGalProj a_f K₂ (r - 2) (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f_emb)))
    (hlin_s :
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      ∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) :
    let ha0 := hF.a_pos
    let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
    let m := r - 2
    let C_mul := (squareFam_HmLeJ_mul_of_Cm hF (r - 1) (r - 1)).choose
    let C_alg := (hmLeRaw_mul_hm ha0 hlt (m := r - 1) (by omega)).choose
    let M_tail : ℝ :=
      (C_mul * (C_lin * D.δ) + C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) +
        C_alg * D.M_cr + C_lin * D.δ + C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B + M_F
    √(torusGalNormSq ha0 hlt K₂ m m
        (torusGalEmbedCLM ha0 hlt hK (by omega : m ≤ r) (A₁ U₁ + torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus (fam μ)) Fs)) -
          (A₂ (torusGalEmbedCLM ha0 hlt hK (by omega : m ≤ r) U₁) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus (fam μ)) Fs)))) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail := by
  intro ha0 hlt m C_mul C_alg M_tail
  set P := fam μ
  have hP := hF.torus μ hμ
  have hPs := stripOfTorus_isStrip hP
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  let d₀ := torusD0 a_f
  let d₁ := torusD1
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  let emb := torusGalEmbedCLM ha0 hlt hK (by omega : m ≤ r)
  let f₁ := torusGalSynth a_f K₁ r U₁
  have hf_emb_eq : torusGalSynth a_f K₂ m (emb U₁) = f₁ :=
    funext fun q => torusGalSynth_embed ha0 hlt hK (by omega) (by omega) U₁ q
  -- Expand the defect into 6 projection tails (exact cancellation of `flatLTGalCLM`!):
  have hflat := torusGalEmbedCLM_flatLT ϱ ha0 hlt hP hlo_eq hhi_eq hK (by omega : 2 ≤ m) (by omega : m ≤ r) hU₁_odd
  let h1 : ℝ × ℝ → ℝ := fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f₁ (x, q.2)) q.1)
  let h2 : ℝ × ℝ → ℝ := fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f₁ (x, q.2)) q.1)
  let h3 : ℝ × ℝ → ℝ := fun q => -(D.cr s q * deriv (fun x => f₁ (x, q.2)) q.1)
  let h4 : ℝ × ℝ → ℝ := sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f₁)
  let h5 : ℝ × ℝ → ℝ := sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f₁)
  let h6 : ℝ × ℝ → ℝ := sobolevRep 1 (stripOfTorus P) Fs
  let tail : (ℝ × ℝ → ℝ) → TorusGal a_f K₂ m := fun g => emb (torusGalProj a_f K₁ r g) - torusGalProj a_f K₂ m g
  have hdef_eq : emb (A₁ U₁ + torusGalProj a_f K₁ r h6) - (A₂ (emb U₁) + torusGalProj a_f K₂ m h6) =
      tail h1 + tail h2 + tail h3 + tail h4 + tail h5 + tail h6 := by
    rw [hA₁_eq, hA₂_eq]
    dsimp only [emb, f₁, h1, h2, h3, h4, h5, h6, tail] at hf_emb_eq hflat ⊢
    rw [hf_emb_eq]
    simp only [map_add]
    rw [hflat]
    abel
  -- `K₁`-dependent `H^r` and `K₁`-free `H^{r-1}` bounds for `∂_x f₁`:
  have hf1_hm_r : HmLe 1 P r f₁ B :=
    torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl U₁ hU₁_bd
  have hdx_eq : (fun q : ℝ × ℝ => deriv (fun x => f₁ (x, q.2)) q.1) =
      torusGalSynth a_f K₁ r (torusGalDxCLM a_f K₁ r U₁) :=
    funext (dx_torusGalSynth ha0 K₁ (by omega) U₁)
  have hdx_per : PerX 1 (fun q => deriv (fun x => f₁ (x, q.2)) q.1) := by
    rw [hdx_eq]; exact torusGalSynth_perX a_f K₁ r _
  have hdx_cont : ContinuousOn (fun q => deriv (fun x => f₁ (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hdx_eq, hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K₁ (by omega) _
  have hdx_hm_r : HmLe 1 P r (fun q => deriv (fun x => f₁ (x, q.2)) q.1) (((K₁ + 1 : ℕ) : ℝ) * B) := by
    rw [hdx_eq]
    refine torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl _ ?_
    exact (sqrt_torusGalNormSq_dx_le ha0 hlt K₁ r U₁).trans (mul_le_mul_of_nonneg_left hU₁_bd (by positivity))
  have hdx_hm_m1 : HmLe 1 P (r - 1) (fun q => deriv (fun x => f₁ (x, q.2)) q.1) B := by
    rw [hdx_eq]
    refine torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) (Nat.sub_le r 1) _ ?_
    exact (Real.sqrt_le_sqrt (torusGal_dx_normSq_le ha0 hlt K₁ (by omega) U₁)).trans hU₁_bd
  -- Tail bounds for each of the 6 terms (`m + 1 = r - 1`):
  have hm1_eq : m + 1 = r - 1 := by dsimp only [m]; omega
  have hCmul_r0 := (squareFam_HmLeJ_mul_of_Cm hF r r).choose_spec.1.le
  have hCmul_m1 := (squareFam_HmLeJ_mul_of_Cm hF (r - 1) (r - 1)).choose_spec.1.le
  have hCalg_r0 := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose_spec.1.le
  have hCalg_m1 := (hmLeRaw_mul_hm ha0 hlt (m := r - 1) (by omega)).choose_spec.1.le
  have hc1_cm_m1 : CmLe P (r - 1) (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ) :=
    ⟨hlin_s.1.2.1.of_le (by exact_mod_cast Nat.sub_le r 1), fun l hl => hlin_s.1.2.2 l (by omega)⟩
  have hc2_cm_m1 : CmLe P (r - 1) (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) :=
    ⟨hlin_s.2.1.2.1.of_le (by exact_mod_cast Nat.sub_le r 1), fun l hl => hlin_s.2.1.2.2 l (by omega)⟩
  have ht1 : √(torusGalNormSq ha0 hlt K₂ m m (tail h1)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_mul * (C_lin * D.δ) * B) := by
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_s.1.1 hlin_s.1.2 hdx_hm_r)
    have hm_bd := hmLeJRaw_mono (by omega : m + 1 ≤ r - 1) (by omega : m + 1 ≤ r - 1)
      (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ (r - 1) (by positivity) hB0 hlin_s.1.1 hc1_cm_m1 hdx_hm_m1))
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      (by positivity) (by positivity) ((hE_eq ▸ (hlin_s.1.2.1.continuousOn.mul hdx_cont)).neg) hr_bd hm_bd
  have ht2 : √(torusGalNormSq ha0 hlt K₂ m m (tail h2)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B) := by
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_s.2.1.1 hlin_s.2.1.2 hdx_hm_r)
    have hm_bd := hmLeJRaw_mono (by omega : m + 1 ≤ r - 1) (by omega : m + 1 ≤ r - 1)
      (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ (r - 1) (by positivity) hB0 hlin_s.2.1.1 hc2_cm_m1 hdx_hm_m1))
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      (by positivity) (by positivity) ((hE_eq ▸ (hlin_s.2.1.2.1.continuousOn.mul hdx_cont)).neg) hr_bd hm_bd
  have ht3 : √(torusGalNormSq ha0 hlt K₂ m m (tail h3)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_alg * D.M_cr * B) := by
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr0 (by positivity)
      (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2 hdx_per hdx_cont hdx_hm_r hE_eq)
    have hm_bd := hmLeJRaw_mono (by omega : m + 1 ≤ r - 1) (by omega : m + 1 ≤ r - 1)
      (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr0 hB0
        (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (Nonlinear.HmLe_mono_m (Nat.sub_le r 1) (D.hcr s hs).2.2.2) hdx_per hdx_cont hdx_hm_m1 hE_eq))
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      (by positivity) (by positivity) ((hE_eq ▸ ((D.hcr s hs).2.2.1.1.continuousOn.mul hdx_cont)).neg) hr_bd hm_bd
  have hR_bds := hlin_s.2.2 f₁ B hB0 (torusGalSynth_perX a_f K₁ r U₁)
    (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K₁ (by omega) U₁) hf1_hm_r
  have ht4 : √(torusGalNormSq ha0 hlt K₂ m m (tail h4)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_lin * D.δ * B) := by
    have h4_hm : HmLe 1 P r h4 (C_lin * D.δ * B) := by
      have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (A := C_lin * D.δ * B) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_bds.1)
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1
    have h4_cont : ContinuousOn h4 ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := by
      rw [← hE_eq]
      exact (sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * B) (by positivity)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_bds.1))).2.1
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq h4_hm
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      (by positivity) (by positivity) h4_cont hr_bd (hmLeJRaw_mono (by omega) (by omega) hr_bd)
  have ht5 : √(torusGalNormSq ha0 hlt K₂ m m (tail h5)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) := by
    have h5_hm : HmLe 1 P r h5 (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) := by
      have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_bds.2)
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1
    have h5_cont : ContinuousOn h5 ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := by
      rw [← hE_eq]
      exact (sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (by positivity)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_bds.2))).2.1
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq h5_hm
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      (by positivity) (by positivity) h5_cont hr_bd (hmLeJRaw_mono (by omega) (by omega) hr_bd)
  have ht6 : √(torusGalNormSq ha0 hlt K₂ m m (tail h6)) ≤
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_F := by
    have h6_hm : HmLe 1 P r h6 M_F := by
      have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) hMF
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hFs_hm)
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1
    have h6_cont : ContinuousOn h6 ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := by
      rw [← hE_eq]
      exact (sobolevRep_spec (N := 1) le_rfl hPs hMF
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hFs_hm))).2.1
    have hr_bd := hmLe_to_raw hlo_eq hhi_eq h6_hm
    exact torusGalEmbedCLM_proj_sub_tail ha0 hlt hK (by omega : 1 ≤ m) (by omega : m + 1 ≤ r)
      hMF hMF h6_cont hr_bd (hmLeJRaw_mono (by omega) (by omega) hr_bd)
  rw [hdef_eq]
  have hsum5 := sqrt_torusGalNormSq_add_le ha0 hlt K₂ m m (tail h1 + tail h2 + tail h3 + tail h4 + tail h5) (tail h6)
  have hsum4 := sqrt_torusGalNormSq_add_le ha0 hlt K₂ m m (tail h1 + tail h2 + tail h3 + tail h4) (tail h5)
  have hsum3 := sqrt_torusGalNormSq_add_le ha0 hlt K₂ m m (tail h1 + tail h2 + tail h3) (tail h4)
  have hsum2 := sqrt_torusGalNormSq_add_le ha0 hlt K₂ m m (tail h1 + tail h2) (tail h3)
  have hsum1 := sqrt_torusGalNormSq_add_le ha0 hlt K₂ m m (tail h1) (tail h2)
  have hring : ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_mul * (C_lin * D.δ) * B) +
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B) +
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_alg * D.M_cr * B) +
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_lin * D.δ * B) +
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) +
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_F =
      ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail := by dsimp only [M_tail]; ring
  linarith

/-- Helper: pointwise Fourier convergence at any `2 ≤ r` using ONLY an `H^3` bound `M_3`
(plus an arbitrary `H^r` bound `M_r` that does not enter the estimate!). -/
lemma torusGalSynth_proj_sub_abs_le_of_hm3 {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {K r : ℕ} (hr : 2 ≤ r) {h : ℝ × ℝ → ℝ} {M_r M_3 : ℝ} (hMr : 0 ≤ M_r) (hM3 : 0 ≤ M_3)
    (hh_per : PerX 1 h) (hh_cont : ContinuousOn h ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hh_hm_r : HmLe 1 (fam μ) r h M_r) (hh_hm_3 : HmLe 1 (fam μ) 3 h M_3)
    {q : ℝ × ℝ} (hq : q.2 ∈ (fam μ).E) :
    |torusGalSynth a_f K r (torusGalProj a_f K r h) q - h q| ≤
      (torusGalSynth_proj_sub_abs_le hF).choose / ((K + 1 : ℕ) : ℝ) * M_3 := by
  have ha0 := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hP := hF.torus μ hμ
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : (fam μ).E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hproj2 := torusGalInclCLM_proj ha0 hlt K (r₁ := 2) (r₂ := r) (by omega) hr hMr
    (hE_eq ▸ hh_cont) (hmLe_to_raw hlo_eq hhi_eq hh_hm_r)
  have hsynth_eq : torusGalSynth a_f K r (torusGalProj a_f K r h) q =
      torusGalSynth a_f K 2 (torusGalProj a_f K 2 h) q := by
    rw [← torusGalSynth_inclCLM ha0 hlt K (by omega : 1 ≤ 2) hr (torusGalProj a_f K r h) q, hproj2]
  rw [hsynth_eq]
  exact (torusGalSynth_proj_sub_abs_le hF).choose_spec.2 μ hμ K 2 le_rfl h M_3 hM3
    hh_per hh_cont (by simpa using hh_hm_3) q hq

/-- Helper: linearity `flatLT f - flatLT g = flatLT (f - g)` for `CmLe P 1` functions on `P.E`. -/
lemma flatLT_sub_of_cm1 (ϱ : GevreyBump) {d₀ : ℝ} (hd₀ : 0 < d₀) (hd₀' : d₀ < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {f g : ℝ × ℝ → ℝ} {Mf Mg : ℝ}
    (hf_cm : CmLe P 1 f Mf) (hg_cm : CmLe P 1 g Mg) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    flatLT ϱ d₀ P f q - flatLT ϱ d₀ P g q = flatLT ϱ d₀ P (fun p => f p - g p) q := by
  have hE_meas : MeasurableSet P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact measurableSet_Icc.union measurableSet_Icc
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact isCompact_Icc.union isCompact_Icc
  have hp_cont : ContinuousOn P.p P.E := by
    refine (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => ?_
    have hy_hi : |y| ≤ P.hi := by simp only [Profile.E, mem_ofPred_eq] at hy; exact hy.2
    unfold pStrip; rw [ite_eq_left (hy_hi.trans hP.hi_lt_pi.le)]
  obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn hp_cont
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  have hdx_props : ∀ {h : ℝ × ℝ → ℝ} {M : ℝ}, CmLe P 1 h M →
      (∀ y ∈ P.E, ∀ x : ℝ, DifferentiableAt ℝ (fun t => h (t, y)) x) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (fun x => h (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |deriv (fun x => h (x, p.2)) p.1| ≤ max M 0) := fun {h M} hcm => by
    have hda : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        HasDerivAt (fun x => h (x, p.2)) (fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) p.1 := fun p hp => by
      have hfd := (hcm.1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      have hline : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have h1 := hfd.comp p.1 (hline.hasFDerivAt.hasFDerivWithinAt (s := univ))
        (show MapsTo (fun x : ℝ => (x, p.2)) univ ((univ : Set ℝ) ×ˢ P.E) from fun x _ => ⟨trivial, hp.2⟩)
      change HasDerivAt (h ∘ fun x : ℝ => (x, p.2)) (fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) p.1
      simpa using h1.hasDerivWithinAt.hasDerivAt Filter.univ_mem
    refine ⟨fun y hy x => (hda (x, y) ⟨trivial, hy⟩).differentiableAt, ?_, fun p hp => ?_⟩
    · have hfd_c : ContinuousOn (fun p => fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) ((univ : Set ℝ) ×ˢ P.E) :=
        (((contDiffOn_succ_iff_fderivWithin (n := 0) hU_D).1 hcm.1).2.2.continuousOn).clm_apply continuousOn_const
      exact hfd_c.congr fun p hp => (hda p hp).deriv
    · rw [(hda p hp).deriv, ← Real.norm_eq_abs]
      calc ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) p (1, 0)‖
          ≤ ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDerivWithin ℝ 1 h ((univ : Set ℝ) ×ˢ P.E) p‖ := by
            rw [norm_iteratedFDerivWithin_one (f := h) (hU_D p hp)]; simp [Prod.norm_def]
        _ ≤ max M 0 := (hcm.2 1 le_rfl p hp).trans (le_max_left _ _)
  obtain ⟨hf_da, hf_dxc, hf_dxb⟩ := hdx_props hf_cm
  obtain ⟨hg_da, hg_dxc, hg_dxb⟩ := hdx_props hg_cm
  have hGcut_int : Integrable (Gcut ϱ d₀) volume := by
    have hGcell : IntegrableOn (Gcut ϱ d₀) cell volume := FarKernelAux.integrableOn_Gcut_cell ϱ (d := d₀)
    have hind : Gcut ϱ d₀ = cell.indicator (Gcut ϱ d₀) := by
      ext y; by_cases hy : y ∈ cell
      · simp [hy]
      · simp [hy, FarKernelAux.Gcut_zero_of_not_mem_cell ϱ hd₀ hd₀' hy]
    rw [hind]
    exact hGcell.integrable_indicator (by unfold cell; exact measurableSet_Icc.prod measurableSet_Icc)
  have hTcut_int : ∀ (h : ℝ × ℝ → ℝ) (Mh : ℝ),
      ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) → (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |h p| ≤ Mh) →
      Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * h p))
        (volume.prod (volume.restrict P.E)) := fun h Mh hh_c hh_b => by
    have hmeas_E : (volume : Measure ℝ).prod (volume.restrict P.E) = volume.restrict ((univ : Set ℝ) ×ˢ P.E) :=
      calc (volume : Measure ℝ).prod (volume.restrict P.E)
          = (volume.restrict univ).prod (volume.restrict P.E) := by rw [Measure.restrict_univ]
        _ = (volume.prod volume).restrict ((univ : Set ℝ) ×ˢ P.E) := Measure.prod_restrict univ P.E
        _ = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by rw [← Measure.volume_eq_prod]
    have hGshift : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q - p)) volume := by
      simpa [sub_eq_add_neg] using hGcut_int.comp_sub_left q
    have hGshift_E : Integrable (fun p : ℝ × ℝ => Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2))
        (volume.prod (volume.restrict P.E)) := by
      rw [hmeas_E]; exact hGshift.integrableOn
    refine (hGshift_E.norm.const_mul (max Mp 0 * max Mh 0)).mono' ?_ ?_
    · rw [hmeas_E]
      exact (hGshift.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).aestronglyMeasurable.mul
        (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul hh_c).aestronglyMeasurable
          (MeasurableSet.univ.prod hE_meas))
    · have hae : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict P.E)), p.2 ∈ P.E := by
        rw [hmeas_E]; exact (ae_restrict_mem (MeasurableSet.univ.prod hE_meas)).mono fun _ h => h.2
      filter_upwards [hae] with p hp
      rw [norm_mul, norm_mul, mul_comm (‖Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2)‖)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hhn : ‖h p‖ ≤ Mh := by simpa [Real.norm_eq_abs] using hh_b p ⟨trivial, hp⟩
      exact mul_le_mul ((hMp p.2 hp).trans (le_max_left _ _)) (hhn.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
  have hi_f := hTcut_int _ _ hf_dxc hf_dxb
  have hi_g := hTcut_int _ _ hg_dxc hg_dxb
  have hTcut_sub : Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2)) r.1) q -
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => g (x, r.2)) r.1) q =
      Tcut ϱ d₀ 1 P 0 (fun r => P.p r.2 * deriv (fun x => f (x, r.2) - g (x, r.2)) r.1) q := by
    unfold Tcut
    simp only [div_one, Pi.zero_apply, sub_zero, add_zero]
    have hcongr : ∀ x', (∫ y' in P.E, Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun x => f (x, y') - g (x, y')) x')) =
        ∫ y' in P.E, (Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun x => f (x, y')) x') -
          Gcut ϱ d₀ (q.1 - x', q.2 - y') * (P.p y' * deriv (fun x => g (x, y')) x')) := fun x' => by
      refine setIntegral_congr_fun hE_meas fun y' hy' => ?_
      rw [deriv_fun_sub (hf_da y' hy' x') (hg_da y' hy' x')]; ring
    simp_rw [hcongr]
    have hsub_i : Integrable (fun p : ℝ × ℝ =>
        Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * deriv (fun x => f (x, p.2)) p.1) -
        Gcut ϱ d₀ (q.1 - p.1, q.2 - p.2) * (P.p p.2 * deriv (fun x => g (x, p.2)) p.1))
        (volume.prod (volume.restrict P.E)) := hi_f.sub hi_g
    rw [← integral_prod _ hsub_i, ← integral_prod _ hi_f, ← integral_prod _ hi_g]
    exact (integral_sub hi_f hi_g).symm
  have hK_cd := (WaveTorusVel.Kfar_contDiff_and_bound ϱ hd₀ hd₀').1
  have hK2_cont : Continuous (fun z : ℝ × ℝ => (WaveTorusVel.Kfar ϱ d₀ z).2) := continuous_snd.comp hK_cd.continuous
  have hK_int : ∀ (h : ℝ × ℝ → ℝ), ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) →
      Integrable (fun p : ℝ × ℝ => P.p p.2 * (h q - h p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)) := fun h hh_c => by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (((hp_cont.comp continuousOn_snd fun _ (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
      (continuousOn_const.sub (hh_c.mono (prod_mono (subset_univ _) subset_rfl)))).mul
      (hK2_cont.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).continuousOn).integrableOn_compact
      (isCompact_Icc.prod hE_comp)
  have hKf := hK_int f hf_cm.1.continuousOn
  have hKg := hK_int g hg_cm.1.continuousOn
  have hK_sub : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (f q - f (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) -
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (g q - g (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2) =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * ((f q - g q) - (f (x', y') - g (x', y'))) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), intervalIntegral.integral_of_le (by linarith [pi_pos]),
      intervalIntegral.integral_of_le (by linarith [pi_pos]), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hcongr : ∀ x' y', P.p y' * ((f q - g q) - (f (x', y') - g (x', y'))) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 =
        P.p y' * (f q - f (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 -
        P.p y' * (g q - g (x', y')) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - x', q.2 - y')).2 := fun _ _ => by ring
    simp_rw [hcongr]
    have hsub_K : Integrable (fun p : ℝ × ℝ =>
        P.p p.2 * (f q - f p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2 -
        P.p p.2 * (g q - g p) * (WaveTorusVel.Kfar ϱ d₀ (q.1 - p.1, q.2 - p.2)).2)
        ((volume.restrict (Icc (-π) π)).prod (volume.restrict P.E)) := hKf.sub hKg
    rw [← integral_prod _ hsub_K, ← integral_prod _ hKf, ← integral_prod _ hKg]
    exact (integral_sub hKf hKg).symm
  unfold flatLT flatT0
  rw [deriv_fun_sub (hf_da q.2 hq q.1) (hg_da q.2 hq q.1), ← hTcut_sub, ← hK_sub]
  ring

/-- Helper: continuous embedding `C(Icc (-T) 0, TorusGal a_f K r) → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m)`
for `1 ≤ r` and `m ≤ r`. -/
def torusGalToCylHmCont {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {K r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ r) {T : ℝ}
    (U : C(Icc (-T) 0, TorusGal a_f K r)) :
    C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) :=
  ⟨fun s => cylHmOfFn 1 (stripOfTorus P) m (torusGalSynth a_f K r (U s)), by
    have hPs := stripOfTorus_isStrip hP
    have hmono : ∀ W : TorusGal a_f K r, torusGalNormSq hlo hlt K r m W ≤ torusGalNormSq hlo hlt K r r W := fun W => by
      unfold torusGalNormSq torusGalNormSqJ
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (le_min ((min_le_left _ _).trans hm)
          ((min_le_right _ _).trans (Nat.sub_le_sub_right hm i)))))
        (fun _ _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => torusGalDerivSq_nonneg hlo hlt K r _ _ _))
    refine Metric.continuous_iff.2 fun s₀ ε hε => ?_
    obtain ⟨C_n, hCn_pos, hCn⟩ := sqrt_torusGalNormSq_le_norm hlo hlt K r
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuous_iff.1 U.continuous) s₀ (ε / (C_n + 1)) (by positivity)
    refine ⟨δ, hδ_pos, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hsub : torusGalSynth a_f K r (U s - U s₀) =
        fun q => torusGalSynth a_f K r (U s) q - torusGalSynth a_f K r (U s₀) q :=
      funext fun q => torusGalSynth_sub hlo hlt K hr (U s) (U s₀) q
    have hhm_s := torusGalSynth_hmLe_of_normSq hlo hlt hlo_eq hhi_eq hr hm (U s) le_rfl
    have hhm_s0 := torusGalSynth_hmLe_of_normSq hlo hlt hlo_eq hhi_eq hr hm (U s₀) le_rfl
    have hdiff_bd : √(torusGalNormSq hlo hlt K r m (U s - U s₀)) ≤ C_n * ‖U s - U s₀‖ :=
      (Real.sqrt_le_sqrt (hmono (U s - U s₀))).trans (hCn (U s - U s₀))
    have hhm_d := torusGalSynth_hmLe_of_normSq hlo hlt hlo_eq hhi_eq hr hm (U s - U s₀) hdiff_bd
    rw [hsub] at hhm_d
    have hle := cylHmOfFn_norm_sub_le (N := 1) le_rfl hPs (B := C_n * ‖U s - U s₀‖)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm_s)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm_s0)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm_d)
    have hd_lt : ‖U s - U s₀‖ < ε / (C_n + 1) := by simpa only [dist_eq_norm] using hδ s hs
    have hmul : C_n * ‖U s - U s₀‖ < ε := by
      have h1 : C_n * ‖U s - U s₀‖ ≤ (C_n + 1) * ‖U s - U s₀‖ := by nlinarith [norm_nonneg (U s - U s₀)]
      have h2 : (C_n + 1) * ‖U s - U s₀‖ < ε := (lt_div_iff₀' (by linarith)).1 hd_lt
      linarith
    exact hle.trans_lt hmul⟩

/-- Helper: pointwise `∂_x` bound from `CmLe P 1`. -/
private lemma dx_abs_le_of_cm1 {P : Profile} (hP : P.IsTorus) {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hcm : CmLe P 1 h M) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    |deriv (fun x => h (x, q.2)) q.1| ≤ M := by
  have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]
    exact uniqueDiffOn_univ.prod fun y hy => hy.elim
      (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
      (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
  have hfd := (hcm.1.differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have h1 := hfd.comp q.1 (hline.hasFDerivAt.hasFDerivWithinAt (s := univ))
    (show MapsTo (fun x : ℝ => (x, q.2)) univ ((univ : Set ℝ) ×ˢ P.E) from fun x _ => ⟨trivial, hq⟩)
  have hd : HasDerivAt (fun x => h (x, q.2)) (fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) q (1, 0)) q.1 := by
    change HasDerivAt (h ∘ fun x : ℝ => (x, q.2)) _ q.1
    simpa using h1.hasDerivWithinAt.hasDerivAt Filter.univ_mem
  rw [hd.deriv, ← Real.norm_eq_abs]
  calc ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) q (1, 0)‖
      ≤ ‖fderivWithin ℝ h ((univ : Set ℝ) ×ˢ P.E) q‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖iteratedFDerivWithin ℝ 1 h ((univ : Set ℝ) ×ˢ P.E) q‖ := by
        rw [norm_iteratedFDerivWithin_one (f := h) (hU_D q ⟨trivial, hq⟩)]; simp [Prod.norm_def]
    _ ≤ M := hcm.2 1 le_rfl q ⟨trivial, hq⟩

private lemma dx_differentiableAt_of_cm2 {P : Profile} {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hcm : CmLe P 2 h M) {q : ℝ × ℝ} (hq : q.2 ∈ P.E) :
    DifferentiableAt ℝ (fun x => h (x, q.2)) q.1 := by
  have h1 : ContDiffOn ℝ (1 : ℕ) h ((univ : Set ℝ) ×ˢ P.E) := hcm.1.of_le (by norm_num)
  have hfd := (h1.differentiableOn one_ne_zero q ⟨trivial, hq⟩).hasFDerivWithinAt
  have hline : HasDerivAt (fun x : ℝ => (x, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hc := hfd.comp q.1 (hline.hasFDerivAt.hasFDerivWithinAt (s := univ))
    (show MapsTo (fun x : ℝ => (x, q.2)) univ ((univ : Set ℝ) ×ˢ P.E) from fun x _ => ⟨trivial, hq⟩)
  exact (hc.hasDerivWithinAt.hasDerivAt Filter.univ_mem).differentiableAt

/-- Helper: single-time pointwise integrand difference bound for the Galerkin `K → ∞` mild limit. -/
private lemma torusGal_mild_integrand_diff (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r : ℕ} (hr : 8 ≤ r)
    {C_lin C_lin_m : ℝ} (hClin_pos : 0 < C_lin) (hClinm_pos : 0 < C_lin_m)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (D : TorusLinData ϱ hF r μ hμ T)
    (hDδ_32 : D.δ ≤ 1 / 32)
    (hDδ_ext : D.δ ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose + 1)))
    {τ : ℝ} (hτ : τ ∈ Icc (-T) 0)
    (Fτ : ℝ × ℝ → ℝ) {M_F B Bg D_norm : ℝ} (hMF : 0 ≤ M_F) (hB0 : 0 ≤ B) (hBg0 : 0 ≤ Bg) (hDn0 : 0 ≤ D_norm)
    (hFτ_hm : HmLe 1 (fam μ) r Fτ M_F)
    (K : ℕ) (UK : TorusGal a_f K r)
    (hUK_bd : √(torusGalNormSq hF.a_pos hlt K r r UK) ≤ B)
    (g : ℝ × ℝ → ℝ) (hg_per : PerX 1 g) (hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ (fam μ).E))
    (hg_hm : HmLe 1 (fam μ) (r - 2) g Bg)
    (hdiff_hm : HmLe 1 (fam μ) (r - 2) (fun p => torusGalSynth a_f K r UK p - g p) D_norm)
    (hlin_τ :
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 τ)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 τ)) (C_lin * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      (∀ (h : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 h →
        ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r h B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 τ) h) (C_lin * D.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) h) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
      (∀ (h : ℝ × ℝ → ℝ) (B_m : ℝ), 0 ≤ B_m → PerX 1 h →
        ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P (r - 2) h B_m →
        HmLe 1 P (r - 2) (R1Op ϱ d₀ d₁ P (D.Z1 τ) h) (C_lin_m * D.δ * B_m) ∧
        HmLe 1 P (r - 2) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) h) (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_m)))
    {q : ℝ × ℝ} (hq : q.2 ∈ (fam μ).E) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let gK := torusGalSynth a_f K r UK
    let C_sob0 := (squareFam_CmLe_of_HmLe hF 0).choose
    let C_sob1 := (squareFam_CmLe_of_HmLe hF 1).choose
    let C_fl := (flatLT_continuousOn_and_abs_le ϱ hF).choose
    let C_pt := (torusGalSynth_proj_sub_abs_le hF).choose
    let C_mul3 := (squareFam_HmLeJ_mul_of_Cm hF 3 3).choose
    let C_alg3 := (hmLeRaw_mul_hm hF.a_pos hlt (m := 3) le_rfl).choose
    let M_pt : ℝ := C_pt * ((C_mul3 * (C_lin * D.δ) + C_mul3 * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) +
      C_alg3 * D.M_cr + C_lin * D.δ + C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B + M_F)
    let M_norm : ℝ := C_fl * C_sob1 + (C_lin * D.δ + C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) + D.M_cr) * C_sob1 +
      C_sob0 * C_lin_m * D.δ + C_sob0 * C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ)
    |(flatLT ϱ d₀ P gK q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(D.cr τ p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) gK))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) Fτ)) q) -
     (flatLT ϱ d₀ P g q -
      c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1 -
      c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1 -
      D.cr τ q * deriv (fun x => g (x, q.2)) q.1 +
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) g) q +
      sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) g) q +
      sobolevRep 1 (stripOfTorus P) Fτ q)| ≤
      M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * D_norm := by
  intro P d₀ d₁ gK C_sob0 C_sob1 C_fl C_pt C_mul3 C_alg3 M_pt M_norm
  have ha0 := hF.a_pos
  have hP := hF.torus μ hμ
  have hPs := stripOfTorus_isStrip hP
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  have hSob0 := (squareFam_CmLe_of_HmLe hF 0).choose_spec.2
  have hCsob0_pos : 0 < C_sob0 := (squareFam_CmLe_of_HmLe hF 0).choose_spec.1
  have hSob1 := (squareFam_CmLe_of_HmLe hF 1).choose_spec.2
  have hCsob1_pos : 0 < C_sob1 := (squareFam_CmLe_of_HmLe hF 1).choose_spec.1
  obtain ⟨C_sob2, hCsob2_pos, hSob2⟩ := squareFam_CmLe_of_HmLe hF 2
  have hFl := (flatLT_continuousOn_and_abs_le ϱ hF).choose_spec.2
  have hCfl_pos : 0 < C_fl := (flatLT_continuousOn_and_abs_le ϱ hF).choose_spec.1
  have hCpt_pos : 0 < C_pt := (torusGalSynth_proj_sub_abs_le hF).choose_spec.1
  have hCmul3_nn : 0 ≤ C_mul3 := (squareFam_HmLeJ_mul_of_Cm hF 3 3).choose_spec.1.le
  have hCalg3_nn : 0 ≤ C_alg3 := (hmLeRaw_mul_hm ha0 hlt (m := 3) le_rfl).choose_spec.1.le
  have hgK_per : PerX 1 gK := torusGalSynth_perX a_f K r UK
  have hgK_cont : ContinuousOn gK ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) UK
  have hgK_hm_r : HmLe 1 P r gK B :=
    torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl UK hUK_bd
  have hdiff_per : PerX 1 (fun p => gK p - g p) := fun p => by dsimp only; rw [hgK_per p, hg_per p]
  have hdiff_cont : ContinuousOn (fun p => gK p - g p) ((univ : Set ℝ) ×ˢ P.E) := hgK_cont.sub hg_cont
  have hdiff_cm1 : CmLe P 1 (fun p => gK p - g p) (C_sob1 * D_norm) :=
    hSob1 μ hμ _ D_norm hDn0 hdiff_per hdiff_cont (Nonlinear.HmLe_mono_m (by omega : 1 + 2 ≤ r - 2) hdiff_hm)
  have hgK_cm2 : CmLe P 2 gK (C_sob2 * B) :=
    hSob2 μ hμ gK B hB0 hgK_per hgK_cont (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ r) hgK_hm_r)
  have hg_cm2 : CmLe P 2 g (C_sob2 * Bg) :=
    hSob2 μ hμ g Bg hBg0 hg_per hg_cont (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ r - 2) hg_hm)
  have hdx_eq : (fun p : ℝ × ℝ => deriv (fun x => gK (x, p.2)) p.1) =
      torusGalSynth a_f K r (torusGalDxCLM a_f K r UK) :=
    funext (dx_torusGalSynth ha0 K (by omega) UK)
  have hdx_per : PerX 1 (fun p => deriv (fun x => gK (x, p.2)) p.1) := by
    rw [hdx_eq]; exact torusGalSynth_perX a_f K r _
  have hdx_cont : ContinuousOn (fun p => deriv (fun x => gK (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hdx_eq, hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) _
  have hdx_hm_r : HmLe 1 P r (fun p => deriv (fun x => gK (x, p.2)) p.1) (((K + 1 : ℕ) : ℝ) * B) := by
    rw [hdx_eq]
    exact torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl _
      ((sqrt_torusGalNormSq_dx_le ha0 hlt K r UK).trans (mul_le_mul_of_nonneg_left hUK_bd (by positivity)))
  have hdx_hm_3 : HmLe 1 P 3 (fun p => deriv (fun x => gK (x, p.2)) p.1) B := by
    rw [hdx_eq]
    exact Nonlinear.HmLe_mono_m (by omega : 3 ≤ r - 1)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) (Nat.sub_le r 1) _
        ((Real.sqrt_le_sqrt (torusGal_dx_normSq_le ha0 hlt K (by omega) UK)).trans hUK_bd))
  -- Term 0: `|flatLT gK q - flatLT g q|`:
  have ht0 : |flatLT ϱ d₀ P gK q - flatLT ϱ d₀ P g q| ≤ C_fl * C_sob1 * D_norm := by
    have hgK_cm1 : CmLe P 1 gK (C_sob2 * B) := ⟨hgK_cm2.1.of_le (by norm_num), fun l hl => hgK_cm2.2 l (by omega)⟩
    have hg_cm1 : CmLe P 1 g (C_sob2 * Bg) := ⟨hg_cm2.1.of_le (by norm_num), fun l hl => hg_cm2.2 l (by omega)⟩
    rw [flatLT_sub_of_cm1 ϱ hd₀ hd₀' hP hgK_cm1 hg_cm1 hq]
    have hfl := (hFl μ hμ _ (C_sob1 * D_norm) (by positivity) hdiff_per hdiff_cm1).2 q hq
    linarith
  -- Shared `|∂_x gK q - ∂_x g q| ≤ C_sob1 * D_norm`:
  have hdx_diff : |deriv (fun x => gK (x, q.2)) q.1 - deriv (fun x => g (x, q.2)) q.1| ≤ C_sob1 * D_norm := by
    have hsub_d := deriv_fun_sub (f := fun x => gK (x, q.2)) (g := fun x => g (x, q.2))
      (dx_differentiableAt_of_cm2 hgK_cm2 hq) (dx_differentiableAt_of_cm2 hg_cm2 hq)
    rw [← hsub_d]
    exact dx_abs_le_of_cm1 hP hdiff_cm1 hq
  -- Term 1 (`-c1 * ∂_x`):
  have ht1 : |torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1))| ≤
      C_pt / ((K + 1 : ℕ) : ℝ) * (C_mul3 * (C_lin * D.δ) * B) + (C_lin * D.δ) * (C_sob1 * D_norm) := by
    have hc1_3 : CmLe P 3 (c1T ϱ d₀ d₁ P (D.Z1 τ)) (C_lin * D.δ) :=
      ⟨hlin_τ.1.2.1.of_le (by exact_mod_cast (show 3 ≤ r by omega)), fun l hl => hlin_τ.1.2.2 l (by omega)⟩
    have hCmul_r := (squareFam_HmLeJ_mul_of_Cm hF r r).choose_spec.1.le
    have hp1 := torusGalSynth_proj_sub_abs_le_of_hm3 (K := K) hF hμ (by omega : 2 ≤ r) (by positivity) (by positivity)
      (show PerX 1 (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => gK (x, p.2)) p.1)) from
        fun p => by have hdx := hdx_per p; dsimp only at hdx ⊢; rw [hlin_τ.1.1 p, hdx])
      (hlin_τ.1.2.1.continuousOn.mul hdx_cont).neg
      (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_τ.1.1 hlin_τ.1.2 hdx_hm_r)
      (hmLe_neg_mul_dx_of_cm hF hμ 3 (by positivity) hB0 hlin_τ.1.1 hc1_3 hdx_hm_3) hq
    have hc1_q : |c1T ϱ d₀ d₁ P (D.Z1 τ) q| ≤ C_lin * D.δ := by
      have := hlin_τ.1.2.2 0 (Nat.zero_le r) q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    have hp2 : |-(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => gK (x, q.2)) q.1) -
          (-(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1))| ≤ (C_lin * D.δ) * (C_sob1 * D_norm) := by
      have heq : -(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => gK (x, q.2)) q.1) -
          (-(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1)) =
          -(c1T ϱ d₀ d₁ P (D.Z1 τ) q * (deriv (fun x => gK (x, q.2)) q.1 - deriv (fun x => g (x, q.2)) q.1)) := by ring
      rw [heq, abs_neg, abs_mul]
      exact mul_le_mul hc1_q hdx_diff (abs_nonneg _) (by positivity)
    exact (abs_sub_le _ _ _).trans (add_le_add hp1 hp2)
  -- Term 2 (`-c2 * ∂_x`):
  have ht2 : |torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1))| ≤
      C_pt / ((K + 1 : ℕ) : ℝ) * (C_mul3 * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B) +
      (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * (C_sob1 * D_norm) := by
    have hc2_3 : CmLe P 3 (c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) :=
      ⟨hlin_τ.2.1.2.1.of_le (by exact_mod_cast (show 3 ≤ r by omega)), fun l hl => hlin_τ.2.1.2.2 l (by omega)⟩
    have hCmul_r := (squareFam_HmLeJ_mul_of_Cm hF r r).choose_spec.1.le
    have hp1 := torusGalSynth_proj_sub_abs_le_of_hm3 (K := K) hF hμ (by omega : 2 ≤ r) (by positivity) (by positivity)
      (show PerX 1 (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => gK (x, p.2)) p.1)) from
        fun p => by have hdx := hdx_per p; dsimp only at hdx ⊢; rw [hlin_τ.2.1.1 p, hdx])
      (hlin_τ.2.1.2.1.continuousOn.mul hdx_cont).neg
      (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_τ.2.1.1 hlin_τ.2.1.2 hdx_hm_r)
      (hmLe_neg_mul_dx_of_cm hF hμ 3 (by positivity) hB0 hlin_τ.2.1.1 hc2_3 hdx_hm_3) hq
    have hc2_q : |c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q| ≤ C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) := by
      have := hlin_τ.2.1.2.2 0 (Nat.zero_le r) q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    have hp2 : |-(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => gK (x, q.2)) q.1) -
          (-(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1))| ≤
          (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * (C_sob1 * D_norm) := by
      have heq : -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => gK (x, q.2)) q.1) -
          (-(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1)) =
          -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * (deriv (fun x => gK (x, q.2)) q.1 - deriv (fun x => g (x, q.2)) q.1)) := by ring
      rw [heq, abs_neg, abs_mul]
      exact mul_le_mul hc2_q hdx_diff (abs_nonneg _) (by positivity)
    exact (abs_sub_le _ _ _).trans (add_le_add hp1 hp2)
  -- Term 3 (`-cr * ∂_x`):
  have ht3 : |torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(D.cr τ p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(D.cr τ q * deriv (fun x => g (x, q.2)) q.1))| ≤
      C_pt / ((K + 1 : ℕ) : ℝ) * (C_alg3 * D.M_cr * B) + D.M_cr * (C_sob1 * D_norm) := by
    have hCalg_r := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose_spec.1.le
    have hp1 := torusGalSynth_proj_sub_abs_le_of_hm3 (K := K) hF hμ (by omega : 2 ≤ r) (by positivity) (by positivity)
      (show PerX 1 (fun p => -(D.cr τ p * deriv (fun x => gK (x, p.2)) p.1)) from
        fun p => by have hdx := hdx_per p; dsimp only at hdx ⊢; rw [(D.hcr τ hτ).1 p, hdx])
      ((D.hcr τ hτ).2.2.1.1.continuousOn.mul hdx_cont).neg
      (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr0 (by positivity)
        (D.hcr τ hτ).1 (D.hcr τ hτ).2.2.1.1.continuousOn (D.hcr τ hτ).2.2.2 hdx_per hdx_cont hdx_hm_r hE_eq)
      (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq le_rfl hMcr0 hB0
        (D.hcr τ hτ).1 (D.hcr τ hτ).2.2.1.1.continuousOn (Nonlinear.HmLe_mono_m (by omega : 3 ≤ r) (D.hcr τ hτ).2.2.2)
        hdx_per hdx_cont hdx_hm_3 hE_eq) hq
    have hcr_q : |D.cr τ q| ≤ D.M_cr := by
      have := (D.hcr τ hτ).2.2.1.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    have hp2 : |-(D.cr τ q * deriv (fun x => gK (x, q.2)) q.1) - (-(D.cr τ q * deriv (fun x => g (x, q.2)) q.1))| ≤
        D.M_cr * (C_sob1 * D_norm) := by
      have heq : -(D.cr τ q * deriv (fun x => gK (x, q.2)) q.1) - (-(D.cr τ q * deriv (fun x => g (x, q.2)) q.1)) =
          -(D.cr τ q * (deriv (fun x => gK (x, q.2)) q.1 - deriv (fun x => g (x, q.2)) q.1)) := by ring
      rw [heq, abs_neg, abs_mul]
      exact mul_le_mul hcr_q hdx_diff (abs_nonneg _) hMcr0
    exact (abs_sub_le _ _ _).trans (add_le_add hp1 hp2)
  -- Terms 4 & 5 (`sobolevRep (R1Op)` and `sobolevRep (R2Op)`):
  have hR_K := hlin_τ.2.2.1 gK B hB0 hgK_per hgK_cont hgK_hm_r
  have hR_g := hlin_τ.2.2.2 g Bg hBg0 hg_per hg_cont hg_hm
  have hR_diff := hlin_τ.2.2.2 (fun p => gK p - g p) D_norm hDn0 hdiff_per hdiff_cont hdiff_hm
  have hR_sub_pt : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      R1Op ϱ d₀ d₁ P (D.Z1 τ) (fun w => gK w - g w) p =
        R1Op ϱ d₀ d₁ P (D.Z1 τ) gK p - R1Op ϱ d₀ d₁ P (D.Z1 τ) g p ∧
      R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (fun w => gK w - g w) p =
        R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK p - R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) g p := fun p hp => by
    have hlin := R1Op_R2Op_linear ϱ ha0 hlt hP hlo_eq hhi_eq
      ((D.hZ τ hτ).1.of_le (by norm_cast; omega))
      ((D.hZ1 τ hτ).1.of_le (by norm_cast; omega))
      (fun l hl w hw => ((D.hZ1 τ hτ).2.1 l (by omega) w hw).trans (by linarith))
      (D.Φ τ) gK g (-1 : ℝ) hgK_cm2.1 ⟨_, hgK_cm2.2⟩ hg_cm2.1 ⟨_, hg_cm2.2⟩
      (fun w hw l hl => ((D.hZ τ hτ).2.1 l (by omega) w ⟨trivial, hw⟩).trans hDδ_ext) p hp
    have hfn : (fun w => gK w + (-1 : ℝ) * g w) = fun w => gK w - g w := funext fun _ => by ring
    rw [hfn] at hlin
    exact ⟨by linarith [hlin.1], by linarith [hlin.2]⟩
  have hrep_sub_abs : ∀ (Op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (AK Ag Ad : ℝ),
      0 ≤ AK → 0 ≤ Ag → 0 ≤ Ad →
      HmLe 1 P 2 (Op gK) AK → HmLe 1 P 2 (Op g) Ag → HmLe 1 P 2 (Op (fun w => gK w - g w)) Ad →
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → Op (fun w => gK w - g w) p = Op gK p - Op g p) →
      |sobolevRep 1 (stripOfTorus P) (Op gK) q - sobolevRep 1 (stripOfTorus P) (Op g) q| ≤ C_sob0 * Ad :=
    fun Op AK Ag Ad hAK0 hAg0 hAd0 hOpK hOpg hOpd hlin_pt => by
      have hK2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (Op gK) AK := by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hOpK
      have hg2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (Op g) Ag := by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hOpg
      have hng2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 (fun w => (-1 : ℝ) * Op g w) (|-1| * Ag) :=
        Nonlinear.HmLe_smul (-1 : ℝ) hg2
      have hadd := sobolevRep_add (N := 1) le_rfl hPs hAK0 (by positivity) hK2 hng2
      have hsm := sobolevRep_smul (N := 1) le_rfl hPs (-1 : ℝ) hAg0 hg2
      have hsum_eq : sobolevRep 1 (stripOfTorus P) (fun w => Op gK w + (-1 : ℝ) * Op g w) q =
          sobolevRep 1 (stripOfTorus P) (Op gK) q - sobolevRep 1 (stripOfTorus P) (Op g) q := by
        rw [hadd, hsm]; ring
      have hae : (fun w => Op gK w + (-1 : ℝ) * Op g w) =ᵐ[cylMeasure (↑(1 : ℕ)) (stripOfTorus P)]
          Op (fun w => gK w - g w) := by
        rw [cylMeasure_eq_cylMeas]
        have hcyl : cylMeas (↑(1 : ℕ)) (stripOfTorus P).lo (stripOfTorus P).hi =
            volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE P.lo P.hi) := by
          simp only [Nat.cast_one, stripOfTorus]
          rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
        rw [hcyl]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with p hp
        have hpE : p.2 ∈ P.E := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, ← symE_eq_union hP.lo_pos]; exact hp.2
        rw [hlin_pt p hpE]; ring
      have hrep_eq : sobolevRep 1 (stripOfTorus P) (fun w => Op gK w + (-1 : ℝ) * Op g w) q =
          sobolevRep 1 (stripOfTorus P) (Op (fun w => gK w - g w)) q := by
        have hsp1 := sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_add hAK0 (by positivity) hK2 hng2)
        have hsp2 := sobolevRep_spec (N := 1) le_rfl hPs hAd0 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hOpd)
        exact eqOn_of_perX_continuousOn_ae_eq (by norm_num) hPs hsp1.1 hsp2.1 hsp1.2.1 hsp2.2.1
          (hsp1.2.2.2.trans (hae.trans hsp2.2.2.2.symm)) ⟨trivial, hq⟩
      rw [← hsum_eq, hrep_eq]
      have hsp2 := sobolevRep_spec (N := 1) le_rfl hPs hAd0 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hOpd)
      have hrep_hm := sobolevRep_hmLe (N := 1) le_rfl hPs le_rfl hAd0 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hOpd)
      have hcm0 := hSob0 μ hμ _ Ad hAd0 (by simpa [Nat.cast_one] using hsp2.1) hsp2.2.1
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep_hm)
      have h0 := hcm0.2 0 le_rfl q ⟨trivial, hq⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
  have ht4 : |torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) gK))) q -
        sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) g) q| ≤
      C_pt / ((K + 1 : ℕ) : ℝ) * (C_lin * D.δ * B) + C_sob0 * (C_lin_m * D.δ * D_norm) := by
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * B) (by positivity)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_K.1))
    have hrep_hm : HmLe 1 P r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) gK)) (C_lin * D.δ * B) := by
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using
        sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (A := C_lin * D.δ * B) (by positivity)
          (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_K.1)
    have hp1 := torusGalSynth_proj_sub_abs_le_of_hm3 (K := K) hF hμ (by omega : 2 ≤ r) (by positivity) (by positivity)
      (by simpa [Nat.cast_one] using hsp.1) hsp.2.1 hrep_hm (Nonlinear.HmLe_mono_m (by omega : 3 ≤ r) hrep_hm) hq
    have hp2 := hrep_sub_abs (R1Op ϱ d₀ d₁ P (D.Z1 τ)) (C_lin * D.δ * B) (C_lin_m * D.δ * Bg)
      (C_lin_m * D.δ * D_norm) (by positivity) (by positivity) (by positivity)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR_K.1)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hR_g.1)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hR_diff.1) (fun p hp => (hR_sub_pt p hp).1)
    exact (abs_sub_le _ _ _).trans (add_le_add hp1 hp2)
  have ht5 : |torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK))) q -
        sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) g) q| ≤
      C_pt / ((K + 1 : ℕ) : ℝ) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) +
      C_sob0 * (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * D_norm) := by
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (by positivity)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_K.2))
    have hrep_hm : HmLe 1 P r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK))
        (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) := by
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using
        sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (by positivity)
          (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR_K.2)
    have hp1 := torusGalSynth_proj_sub_abs_le_of_hm3 (K := K) hF hμ (by omega : 2 ≤ r) (by positivity) (by positivity)
      (by simpa [Nat.cast_one] using hsp.1) hsp.2.1 hrep_hm (Nonlinear.HmLe_mono_m (by omega : 3 ≤ r) hrep_hm) hq
    have hp2 := hrep_sub_abs (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ))
      (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * Bg)
      (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * D_norm) (by positivity) (by positivity) (by positivity)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR_K.2)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hR_g.2)
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r - 2) hR_diff.2) (fun p hp => (hR_sub_pt p hp).2)
    exact (abs_sub_le _ _ _).trans (add_le_add hp1 hp2)
  have ht6 : |torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) Fτ)) q -
        sobolevRep 1 (stripOfTorus P) Fτ q| ≤ C_pt / ((K + 1 : ℕ) : ℝ) * M_F := by
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := M_F) hMF
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hFτ_hm))
    have hrep_hm : HmLe 1 P r (sobolevRep 1 (stripOfTorus P) Fτ) M_F := by
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using
        sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (A := M_F) hMF
          (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hFτ_hm)
    exact torusGalSynth_proj_sub_abs_le_of_hm3 hF hμ (by omega : 2 ≤ r) hMF hMF
      (by simpa [Nat.cast_one] using hsp.1) hsp.2.1 hrep_hm (Nonlinear.HmLe_mono_m (by omega : 3 ≤ r) hrep_hm) hq
  have hsum_abs : ∀ a b c d e f1 g1 : ℝ,
      |a + b + c + d + e + f1 + g1| ≤ |a| + |b| + |c| + |d| + |e| + |f1| + |g1| := fun a b c d e f1 g1 =>
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  have hsplit : (flatLT ϱ d₀ P gK q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(D.cr τ p * deriv (fun x => gK (x, p.2)) p.1))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) gK))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK))) q +
      torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) Fτ)) q) -
     (flatLT ϱ d₀ P g q -
      c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1 -
      c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1 -
      D.cr τ q * deriv (fun x => g (x, q.2)) q.1 +
      sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) g) q +
      sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) g) q +
      sobolevRep 1 (stripOfTorus P) Fτ q) =
      (flatLT ϱ d₀ P gK q - flatLT ϱ d₀ P g q) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => g (x, q.2)) q.1))) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => g (x, q.2)) q.1))) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(D.cr τ p * deriv (fun x => gK (x, p.2)) p.1))) q -
        (-(D.cr τ q * deriv (fun x => g (x, q.2)) q.1))) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) gK))) q -
        sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) g) q) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) gK))) q -
        sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) g) q) +
      (torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) Fτ)) q -
        sobolevRep 1 (stripOfTorus P) Fτ q) := by ring
  rw [hsplit]
  have hle := (hsum_abs _ _ _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add ht0 ht1) ht2) ht3) ht4) ht5) ht6)
  have hring : C_fl * C_sob1 * D_norm +
      (C_pt / ((K + 1 : ℕ) : ℝ) * (C_mul3 * (C_lin * D.δ) * B) + C_lin * D.δ * (C_sob1 * D_norm)) +
      (C_pt / ((K + 1 : ℕ) : ℝ) * (C_mul3 * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B) +
        C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * (C_sob1 * D_norm)) +
      (C_pt / ((K + 1 : ℕ) : ℝ) * (C_alg3 * D.M_cr * B) + D.M_cr * (C_sob1 * D_norm)) +
      (C_pt / ((K + 1 : ℕ) : ℝ) * (C_lin * D.δ * B) + C_sob0 * (C_lin_m * D.δ * D_norm)) +
      (C_pt / ((K + 1 : ℕ) : ℝ) * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) +
        C_sob0 * (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * D_norm)) +
      C_pt / ((K + 1 : ℕ) : ℝ) * M_F =
      M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * D_norm := by
    dsimp only [M_pt, M_norm]; ring
  linarith

/-- **Pointwise Mild Limit Equation:**
If a sequence of odd Galerkin mild solutions `U K` at order `r` (`8 ≤ r`) satisfies a `K`-uniform `H^r`
bound `B` and converges in `C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2))` to `f`, then
`cylHmRep (f s) q` satisfies the exact pointwise mild integral equation for all `s : Icc (-T) 0`
and `q.2 ∈ P.E`! -/
lemma torusGal_mild_limit_eq (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r : ℕ} (hr : 8 ≤ r)
    {C_lin C_lin_m : ℝ} (hClin_pos : 0 < C_lin) (hClinm_pos : 0 < C_lin_m)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hab : (-T : ℝ) ≤ 0)
    (D : TorusLinData ϱ hF r μ hμ T)
    (hDδ_32 : D.δ ≤ 1 / 32)
    (hDδ_ext : D.δ ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose + 1)))
    (F : ℝ → ℝ × ℝ → ℝ) {M_F B : ℝ} (hMF : 0 ≤ M_F) (hB0 : 0 ≤ B)
    (hF_s : ∀ s ∈ Icc (-T) 0, PerX 1 (F s) ∧ OddGraph (F s) ∧ HmLe 1 (fam μ) r (F s) M_F)
    (A_K : ∀ K : ℕ, ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    (U : ∀ K : ℕ, C(Icc (-T) 0, TorusGal a_f K r))
    (hU_odd : ∀ K (s : Icc (-T) 0), IsOddTorusGal a_f K r (U K s))
    (hU_bd : ∀ K (s : Icc (-T) 0), √(torusGalNormSq hF.a_pos hlt K r r (U K s)) ≤ B)
    (hW_int : ∀ K (s : Icc (-T) 0), IntervalIntegrable
      (fun τ => A_K K τ (U K (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))) volume (-T) (s : ℝ))
    (hW_meas : ∀ K, AEStronglyMeasurable
      (fun τ => A_K K τ (U K (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))) (volume.restrict (Icc (-T) 0)))
    (hW_bd_0 : ∃ M0 : ℝ, ∀ τ ∈ Icc (-T) 0,
      ‖A_K 0 τ (U 0 (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f 0 r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M0)
    (hU_mild : ∀ K (s : Icc (-T) 0),
      U K s = ∫ τ in (-T)..(s : ℝ),
        (A_K K τ (U K (Set.projIcc (-T) 0 hab τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
    (hAK_eq : ∀ K, ∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K r,
      let ha0 := hF.a_pos
      let P := fam μ; let hP := hF.torus μ hμ; let d₀ := torusD0 a_f; let d₁ := torusD1
      let f := torusGalSynth a_f K r V
      A_K K s V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))
    (hlin_s : ∀ s ∈ Icc (-T) 0,
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin * D.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) ∧
      (∀ (g : ℝ × ℝ → ℝ) (B_m : ℝ), 0 ≤ B_m → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P (r - 2) g B_m →
        HmLe 1 P (r - 2) (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_m * D.δ * B_m) ∧
        HmLe 1 P (r - 2) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_m)))
    (f : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2)))
    (hf_lim : Tendsto (fun K => torusGalToCylHmCont hF.a_pos hlt
      (hF.torus μ hμ) (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) (by omega : 1 ≤ r) (Nat.sub_le r 2) (U K)) atTop (𝓝 f)) :
    let P := fam μ
    let d₀ := torusD0 a_f
    let d₁ := torusD1
    ∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ P.E →
      cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
        (flatLT ϱ d₀ P (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
         c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
         c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
         D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
         sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
         sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
         sobolevRep 1 (stripOfTorus P) (F τ) q) := by
  intro P d₀ d₁ s q hq
  have ha0 := hF.a_pos
  have hP := hF.torus μ hμ
  have hPs := stripOfTorus_isStrip hP
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hqE : q.2 ∈ symE a_f (π - a_f) := hE_eq ▸ hq
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd₀_hi : d₀ ≤ (π - P.hi) / 4 := by
    rw [hhi_eq, show π - (π - a_f) = a_f by ring]; exact min_le_right _ _
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  let m := r - 2
  set C_sob0 := (squareFam_CmLe_of_HmLe hF 0).choose
  have hCsob0_pos : 0 < C_sob0 := (squareFam_CmLe_of_HmLe hF 0).choose_spec.1
  have hSob0 := (squareFam_CmLe_of_HmLe hF 0).choose_spec.2
  set C_sob1 := (squareFam_CmLe_of_HmLe hF 1).choose
  set C_fl := (flatLT_continuousOn_and_abs_le ϱ hF).choose
  set C_pt := (torusGalSynth_proj_sub_abs_le hF).choose
  set C_mul3 := (squareFam_HmLeJ_mul_of_Cm hF 3 3).choose
  set C_alg3 := (hmLeRaw_mul_hm ha0 hlt (m := 3) le_rfl).choose
  have hCsob1_pos : 0 < C_sob1 := (squareFam_CmLe_of_HmLe hF 1).choose_spec.1
  have hCfl_pos : 0 < C_fl := (flatLT_continuousOn_and_abs_le ϱ hF).choose_spec.1
  have hCpt_pos : 0 < C_pt := (torusGalSynth_proj_sub_abs_le hF).choose_spec.1
  have hCmul3_nn : 0 ≤ C_mul3 := (squareFam_HmLeJ_mul_of_Cm hF 3 3).choose_spec.1.le
  have hCalg3_nn : 0 ≤ C_alg3 := (hmLeRaw_mul_hm ha0 hlt (m := 3) le_rfl).choose_spec.1.le
  let fK : ℕ → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) := fun K =>
    torusGalToCylHmCont ha0 hlt hP hlo_eq hhi_eq (by omega : 1 ≤ r) (Nat.sub_le r 2) (U K)
  have hfK_norm_lim : Tendsto (fun K => ‖fK K - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hf_lim
  have hfK_rep_eq : ∀ K (t : Icc (-T) 0), EqOn (cylHmRep (fK K t)) (torusGalSynth a_f K r (U K t)) ((univ : Set ℝ) ×ˢ P.E) := fun K t => by
    have hhm_r := torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (U K t) (hU_bd K t)
    have hhm_m : HmLe (↑(1 : ℕ)) (stripOfTorus P) m (torusGalSynth a_f K r (U K t)) B :=
      by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using Nonlinear.HmLe_mono_m (Nat.sub_le r 2) hhm_r
    exact cylHmRep_ofFn_eq_of_continuousOn (N := 1) le_rfl hPs (by omega : 2 ≤ m) hB0
      (by simpa [Nat.cast_one] using torusGalSynth_perX a_f K r (U K t))
      (show ContinuousOn (torusGalSynth a_f K r (U K t)) ((univ : Set ℝ) ×ˢ P.E) from by
        rw [hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) (U K t)) hhm_m
  have hdiff_hm : ∀ K (t : Icc (-T) 0),
      HmLe 1 P m (fun p => torusGalSynth a_f K r (U K t) p - cylHmRep (f t) p) ‖fK K - f‖ := fun K t => by
    have h1 := cylHmRep_hmLe_sub (N := 1) le_rfl hPs (by omega : 2 ≤ m) (fK K t) (f t)
    have h2 : HmLe 1 P m (fun p => cylHmRep (fK K t) p - cylHmRep (f t) p) ‖fK K - f‖ := by
      have hle : ‖fK K t - f t‖ ≤ ‖fK K - f‖ := ContinuousMap.norm_coe_le_norm (fK K - f) t
      have h1' : HmLe 1 P m (fun p => cylHmRep (fK K t) p - cylHmRep (f t) p) ‖fK K t - f t‖ := by
        simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1
      exact ⟨h1'.1, h1'.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle 2))⟩
    have hae : (fun p => torusGalSynth a_f K r (U K t) p - cylHmRep (f t) p) =ᵐ[cylMeasure 1 P]
        fun p => cylHmRep (fK K t) p - cylHmRep (f t) p := by
      rw [cylMeasure_eq_cylMeas]
      have hcyl : cylMeas 1 P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * 1) ×ˢ symE P.lo P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      rw [hcyl]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with p hp
      have hpE : p.2 ∈ P.E := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos, ← symE_eq_union hP.lo_pos]; exact hp.2
      rw [hfK_rep_eq K t ⟨trivial, hpE⟩]
    refine ⟨h2.1.congr hae.symm, ?_⟩
    have hweak : ∀ a b, weakL2Raw 1 P.lo P.hi a b (fun p => torusGalSynth a_f K r (U K t) p - cylHmRep (f t) p) =
        weakL2Raw 1 P.lo P.hi a b (fun p => cylHmRep (fK K t) p - cylHmRep (f t) p) := fun a b => by
      have hae' : (fun p => torusGalSynth a_f K r (U K t) p - cylHmRep (f t) p) =ᵐ[cylMeas 1 P.lo P.hi]
          fun p => cylHmRep (fK K t) p - cylHmRep (f t) p := by rwa [cylMeasure_eq_cylMeas] at hae
      unfold weakL2Raw
      congr 1; funext ψ; congr 2
      exact integral_congr_ae (hae'.mono fun p hp => by dsimp only at hp ⊢; rw [hp])
    have hs := h2.2
    change hmSqRaw 1 P.lo P.hi m m _ ≤ _ at hs ⊢
    unfold hmSqRaw at hs ⊢
    simpa only [hweak] using hs
  let IK : ℕ → ℝ → ℝ := fun K τ =>
    torusGalEvalCLM ha0 hlt K (by omega : 1 ≤ r) q hqE
      (A_K K τ (U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))
  let Iinf : ℝ → ℝ := fun τ =>
    flatLT ϱ d₀ P (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
    c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
    c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
    D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
    sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
    sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
    sobolevRep 1 (stripOfTorus P) (F τ) q
  set M_pt : ℝ := C_pt * ((C_mul3 * (C_lin * D.δ) + C_mul3 * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) +
    C_alg3 * D.M_cr + C_lin * D.δ + C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B + M_F)
  set M_norm : ℝ := C_fl * C_sob1 + (C_lin * D.δ + C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) + D.M_cr) * C_sob1 +
    C_sob0 * C_lin_m * D.δ + C_sob0 * C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ)
  have hMpt_nn : 0 ≤ M_pt := by dsimp only [M_pt]; positivity
  have hMnorm_nn : 0 ≤ M_norm := by dsimp only [M_norm]; positivity
  have hIK_diff : ∀ K, ∀ τ ∈ Icc (-T) 0,
      |IK K τ - Iinf τ| ≤ M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖ := fun K τ hτ => by
    let t := Set.projIcc (-T) 0 hab τ
    have hIK_val : IK K τ =
        flatLT ϱ d₀ P (torusGalSynth a_f K r (U K t)) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c1T ϱ d₀ d₁ P (D.Z1 τ) p * deriv (fun x => torusGalSynth a_f K r (U K t) (x, p.2)) p.1))) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 p * deriv (fun x => torusGalSynth a_f K r (U K t) (x, p.2)) p.1))) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (fun p => -(D.cr τ p * deriv (fun x => torusGalSynth a_f K r (U K t) (x, p.2)) p.1))) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (torusGalSynth a_f K r (U K t))))) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (torusGalSynth a_f K r (U K t))))) q +
        torusGalSynth a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) q := by
      dsimp only [IK]
      rw [hAK_eq K τ hτ (U K t)]
      simp only [map_add, torusGalEvalCLM_apply]
      rw [flatLT_torusGalSynth_eq ϱ hd₀ hd₀' ha0 hlt hP hlo_eq hhi_eq hd₀_hi (by omega) (hU_odd K t) hq]
    rw [hIK_val]
    have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ m) (f t)
    have hfg_hm : HmLe 1 P m (cylHmRep (f t)) ‖f‖ := by
      have h1 : HmLe 1 P m (cylHmRep (f t)) ‖f t‖ := by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hsp.2.2.2.2
      exact ⟨h1.1, h1.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f t) 2))⟩
    exact torusGal_mild_integrand_diff ϱ hF hlt hr hClin_pos hClinm_pos hμ D hDδ_32 hDδ_ext hτ
      (F τ) hMF hB0 (norm_nonneg f) (norm_nonneg _) (hF_s τ hτ).2.2
      K (U K t) (hU_bd K t)
      (cylHmRep (f t)) (by simpa [Nat.cast_one] using hsp.1) hsp.2.1 hfg_hm
      (hdiff_hm K t) (hlin_s τ hτ) hq
  -- Pass to the limit in `gK K s q = ∫ τ in (-T)..s, IK K τ`:
  have hIK_eq_eval : ∀ K, torusGalSynth a_f K r (U K s) q = ∫ τ in (-T)..(s : ℝ), IK K τ := fun K => by
    have h1 := congrArg (torusGalEvalCLM ha0 hlt K (by omega : 1 ≤ r) q hqE) (hU_mild K s)
    rw [torusGalEvalCLM_apply] at h1
    exact h1.trans (ContinuousLinearMap.intervalIntegral_comp_comm _ (hW_int K s)).symm
  have hrate_lim : Tendsto (fun K : ℕ => M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => M_pt / ((K + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat M_pt).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun K : ℕ => M_norm * ‖fK K - f‖) atTop (𝓝 0) := by
      simpa using hfK_norm_lim.const_mul M_norm
    simpa using h1.add h2
  have hIinf_meas : AEStronglyMeasurable Iinf (volume.restrict (Icc (-T) 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun K =>
      (torusGalEvalCLM ha0 hlt K (by omega : 1 ≤ r) q hqE).continuous.comp_aestronglyMeasurable (hW_meas K)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun K => by rw [Real.norm_eq_abs]; exact hIK_diff K τ hτ) hrate_lim
  have hIinf_int : IntervalIntegrable Iinf volume (-T) (s : ℝ) := by
    obtain ⟨M0, hM0⟩ := hW_bd_0
    let M_inf : ℝ := ‖torusGalEvalCLM ha0 hlt 0 (by omega : 1 ≤ r) q hqE‖ * max M0 0 +
      (M_pt / ((0 + 1 : ℕ) : ℝ) + M_norm * ‖fK 0 - f‖)
    have hi : IntegrableOn Iinf (Icc (-T) 0) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_inf)).mono' hIinf_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs]
        have h1 : |IK 0 τ| ≤ ‖torusGalEvalCLM ha0 hlt 0 (by omega : 1 ≤ r) q hqE‖ * max M0 0 := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hM0 τ hτ).trans (le_max_left _ _)) (norm_nonneg _))
        have h2 := hIK_diff 0 τ hτ
        have h3 : |Iinf τ| ≤ |IK 0 τ| + |IK 0 τ - Iinf τ| := by
          have := abs_sub (IK 0 τ) (IK 0 τ - Iinf τ); simpa [sub_sub_cancel] using this
        dsimp only [M_inf]; linarith)
    exact (hi.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
  have hlhs_lim : Tendsto (fun K => torusGalSynth a_f K r (U K s) q) atTop (𝓝 (cylHmRep (f s) q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) (by simpa using hfK_norm_lim.const_mul C_sob0)
    have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ m) (f s)
    have hper : PerX 1 (fun p => torusGalSynth a_f K r (U K s) p - cylHmRep (f s) p) := fun p => by
      dsimp only; have h1 := torusGalSynth_perX a_f K r (U K s) p; have h2 := hsp.1 p
      simp only [Nat.cast_one] at h2; rw [h1, h2]
    have hcont : ContinuousOn (fun p => torusGalSynth a_f K r (U K s) p - cylHmRep (f s) p) ((univ : Set ℝ) ×ˢ P.E) :=
      (show ContinuousOn (torusGalSynth a_f K r (U K s)) ((univ : Set ℝ) ×ˢ P.E) from by
        rw [hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) (U K s)).sub hsp.2.1
    have hcm0 := hSob0 μ hμ _ ‖fK K - f‖ (norm_nonneg _) hper hcont
      (Nonlinear.HmLe_mono_m (by omega : 0 + 2 ≤ m) (hdiff_hm K s))
    have h0 := hcm0.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero] at h0
  have hrhs_lim : Tendsto (fun K => ∫ τ in (-T)..(s : ℝ), IK K τ) atTop (𝓝 (∫ τ in (-T)..(s : ℝ), Iinf τ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) (by simpa only [mul_zero] using hrate_lim.const_mul T)
    have hIK_int : IntervalIntegrable (IK K) volume (-T) (s : ℝ) :=
      ⟨(torusGalEvalCLM ha0 hlt K (by omega : 1 ≤ r) q hqE).integrable_comp (hW_int K s).1,
       (torusGalEvalCLM ha0 hlt K (by omega : 1 ≤ r) q hqE).integrable_comp (hW_int K s).2⟩
    rw [← intervalIntegral.integral_sub hIK_int hIinf_int]
    have hbd : ∀ τ ∈ uIoc (-T) (s : ℝ), ‖IK K τ - Iinf τ‖ ≤ M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖ := fun τ hτ => by
      rw [uIoc_of_le s.2.1] at hτ
      rw [Real.norm_eq_abs]; exact hIK_diff K τ ⟨hτ.1.le, hτ.2.trans s.2.2⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(s : ℝ) - (-T)| ≤ T := by
      rw [abs_of_nonneg (by linarith [s.2.1])]; linarith [s.2.2]
    calc ‖∫ τ in (-T)..(s : ℝ), (IK K τ - Iinf τ)‖
        ≤ (M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖) * |(s : ℝ) - (-T)| := hle
      _ ≤ (M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖) * T :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = T * (M_pt / ((K + 1 : ℕ) : ℝ) + M_norm * ‖fK K - f‖) := by ring
  have hlhs_lim' : Tendsto (fun K => ∫ τ in (-T)..(s : ℝ), IK K τ) atTop (𝓝 (cylHmRep (f s) q)) := by
    simpa only [hIK_eq_eval] using hlhs_lim
  exact tendsto_nhds_unique hlhs_lim' hrhs_lim

/-! ## Section 3: Cauchy Convergence, Two-Data Difference Bound & Master Solver Package -/

/-- `torusGalInclCLM` intertwines `A_K` at order `r` and `A_m` at order `m ≤ r` on odd elements. -/
private lemma torusGalInclCLM_apply_AK (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r m : ℕ} (hm : 6 ≤ m) (hmr : m ≤ r)
    {C_lin : ℝ} (hClin_pos : 0 < C_lin)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (D : TorusLinData ϱ hF r μ hμ T)
    {τ : ℝ} (hτ : τ ∈ Icc (-T) 0) (K : ℕ)
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    (A_m : ℝ → (TorusGal a_f K m →L[ℝ] TorusGal a_f K m))
    (hAK_eq : ∀ V : TorusGal a_f K r,
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K r V
      A_K τ V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr τ q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) f)))
    (hAm_eq : ∀ V : TorusGal a_f K m,
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K m V
      A_m τ V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K m (by omega) V +
        torusGalProj a_f K m (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K m (fun q => -(c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K m (fun q => -(D.cr τ q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) f)) +
        torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) f)))
    (hlin_τ :
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 τ)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 τ)) (C_lin * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      (∀ (h : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 h →
        ContinuousOn h ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r h B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 τ) h) (C_lin * D.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) h) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)))
    {V : TorusGal a_f K r} (hV_odd : IsOddTorusGal a_f K r V) :
    torusGalInclCLM hF.a_pos hlt K hmr (A_K τ V) = A_m τ (torusGalInclCLM hF.a_pos hlt K hmr V) := by
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have ha0 : 0 < a_f := hF.a_pos
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hδ0 : 0 ≤ D.δ := D.hδ0
  have hδr0 : 0 ≤ D.δ_rem := D.hδr0
  have hΛ0 : 0 ≤ D.Λ := D.hΛ0
  have hMcr0 : 0 ≤ D.M_cr := D.hMcr0
  set f := torusGalSynth a_f K r V
  set B := √(torusGalNormSq ha0 hlt K r r V)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hincl_eq_emb : ∀ W : TorusGal a_f K r,
      torusGalInclCLM ha0 hlt K hmr W = torusGalEmbedCLM ha0 hlt le_rfl hmr W := fun W => by
    apply Prod.ext
    · rfl
    · funext k; rw [torusGalEmbedCLM_apply_mode_lt ha0 hlt le_rfl hmr W k.2]; rfl
  have hf_eq : torusGalSynth a_f K m (torusGalInclCLM ha0 hlt K hmr V) = f := by
    rw [hincl_eq_emb]; exact funext (torusGalSynth_embed ha0 hlt le_rfl (by omega) hmr V)
  have hf_per : PerX 1 f := torusGalSynth_perX a_f K r V
  have hf_cont : ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) V
  have hf_hm : HmLe 1 P r f B := torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl V le_rfl
  have hdx_eq : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
      torusGalSynth a_f K r (torusGalDxCLM a_f K r V) :=
    funext (dx_torusGalSynth ha0 K (by omega) V)
  have hdx_per : PerX 1 (fun p => deriv (fun x => f (x, p.2)) p.1) := by
    rw [hdx_eq]; exact torusGalSynth_perX a_f K r _
  have hdx_cont : ContinuousOn (fun p => deriv (fun x => f (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hdx_eq, hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) _
  have hdx_hm : HmLe 1 P r (fun p => deriv (fun x => f (x, p.2)) p.1) (((K + 1 : ℕ) : ℝ) * B) := by
    rw [hdx_eq]
    exact torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl _
      (sqrt_torusGalNormSq_dx_le ha0 hlt K r V)
  have hCmul_r := (squareFam_HmLeJ_mul_of_Cm hF r r).choose_spec.1.le
  have hCalg_r := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose_spec.1.le
  have hR := hlin_τ.2.2 f B hB0 hf_per hf_cont hf_hm
  rw [hAK_eq V, hAm_eq (torusGalInclCLM ha0 hlt K hmr V), hf_eq]
  simp only [map_add]
  have h0 : torusGalInclCLM ha0 hlt K hmr (flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K r (by omega) V) =
      flatLTGalCLM ha0 hlt hP hlo_eq hhi_eq K m (by omega) (torusGalInclCLM ha0 hlt K hmr V) :=
    torusGalInclCLM_flatLT ϱ ha0 hlt hP hlo_eq hhi_eq K (by omega) hmr hV_odd
  have h1 := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (squareFam_HmLeJ_mul_of_Cm hF r r).choose * (C_lin * D.δ) * (((K + 1 : ℕ) : ℝ) * B)) (by positivity)
    (hE_eq ▸ (hlin_τ.1.2.1.continuousOn.mul hdx_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_τ.1.1 hlin_τ.1.2 hdx_hm))
  have h2 := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (squareFam_HmLeJ_mul_of_Cm hF r r).choose * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * (((K + 1 : ℕ) : ℝ) * B)) (by positivity)
    (hE_eq ▸ (hlin_τ.2.1.2.1.continuousOn.mul hdx_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hlin_τ.2.1.1 hlin_τ.2.1.2 hdx_hm))
  have h3 := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose * D.M_cr * (((K + 1 : ℕ) : ℝ) * B)) (by positivity)
    (hE_eq ▸ ((D.hcr τ hτ).2.2.1.1.continuousOn.mul hdx_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr0 (by positivity)
      (D.hcr τ hτ).1 (D.hcr τ hτ).2.2.1.1.continuousOn (D.hcr τ hτ).2.2.2 hdx_per hdx_cont hdx_hm hE_eq))
  have hR1_s : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (R1Op ϱ d₀ d₁ P (D.Z1 τ) f) (C_lin * D.δ * B) := by
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR.1
  have hR2_s : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) f)
      (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) := by
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hR.2
  have h4 := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr (M := C_lin * D.δ * B) (by positivity)
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR1_s)).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (by positivity) hR1_s
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  have h5 := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B) (by positivity)
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR2_s)).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (by positivity) hR2_s
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  rw [h0, h1, h2, h3, h4, h5]

private lemma isOddTorusGal_sub {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) {K r : ℕ} (hr : 1 ≤ r)
    {U V : TorusGal a K r} (hU : IsOddTorusGal a K r U) (hV : IsOddTorusGal a K r V) :
    IsOddTorusGal a K r (U - V) := by
  have hsub : U - V = U + (-1 : ℝ) • V := by rw [neg_one_smul, sub_eq_add_neg]
  have hneg : ∀ {y : ℝ}, y ∈ symE a (π - a) → -y ∈ symE a (π - a) := fun hy => by
    simpa only [symE, mem_ofPred_eq, abs_neg] using hy
  rw [hsub]
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · change H1D.derivRep a (π - a) r (U.1 + (-1 : ℝ) • V.1) 0 (-y) =
        -H1D.derivRep a (π - a) r (U.1 + (-1 : ℝ) • V.1) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr (hneg hy), H1D.derivRep_smul_pt hlo r (-1) _ hr (hneg hy),
      H1D.derivRep_add_pt hlo hlt r _ _ hr hy, H1D.derivRep_smul_pt hlo r (-1) _ hr hy,
      hU.1 y hy, hV.1 y hy]; ring
  · change H1D.derivRep a (π - a) r ((U.2 k).1 + (-1 : ℝ) • (V.2 k).1) 0 (-y) =
        -H1D.derivRep a (π - a) r ((U.2 k).1 + (-1 : ℝ) • (V.2 k).1) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr (hneg hy), H1D.derivRep_smul_pt hlo r (-1) _ hr (hneg hy),
      H1D.derivRep_add_pt hlo hlt r _ _ hr hy, H1D.derivRep_smul_pt hlo r (-1) _ hr hy,
      (hU.2 k).1 y hy, (hV.2 k).1 y hy]; ring
  · change H1D.derivRep a (π - a) r ((U.2 k).2 + (-1 : ℝ) • (V.2 k).2) 0 (-y) =
        H1D.derivRep a (π - a) r ((U.2 k).2 + (-1 : ℝ) • (V.2 k).2) 0 y
    rw [H1D.derivRep_add_pt hlo hlt r _ _ hr (hneg hy), H1D.derivRep_smul_pt hlo r (-1) _ hr (hneg hy),
      H1D.derivRep_add_pt hlo hlt r _ _ hr hy, H1D.derivRep_smul_pt hlo r (-1) _ hr hy,
      (hU.2 k).2 y hy, (hV.2 k).2 y hy]

/-- Per-time forcing bound and exact Galerkin identity for two data `(D₁, F₁)` and `(D₂, F₂)` sharing `(Z, Z1)`. -/
private lemma torusGal_two_data_diff_step (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r : ℕ} (hr : 8 ≤ r)
    {C_lin : ℝ} (hClin_pos : 0 < C_lin)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    (D₁ D₂ : TorusLinData ϱ hF r μ hμ T)
    (hD1_32 : D₁.δ ≤ 1 / 32)
    (hZ_eq : D₁.Z = D₂.Z) (hZ1_eq : D₁.Z1 = D₂.Z1)
    {τ : ℝ} (hτ : τ ∈ Icc (-T) 0)
    {F1τ F2τ : ℝ × ℝ → ℝ} {M_F1 M_F2 B₂ Δ_Φ Δ_cr Δ_F : ℝ}
    (hMF1 : 0 ≤ M_F1) (hMF2 : 0 ≤ M_F2) (hB2 : 0 ≤ B₂)
    (hΔΦ0 : 0 ≤ Δ_Φ) (hΔcr0 : 0 ≤ Δ_cr) (hΔF0 : 0 ≤ Δ_F)
    (hF1τ : HmLe 1 (fam μ) r F1τ M_F1) (hF2τ : HmLe 1 (fam μ) r F2τ M_F2)
    (hΔΦ : ∀ k ≤ (r - 2) + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ k (fun w => D₁.Φ τ w - D₂.Φ τ w) p‖ ≤ Δ_Φ)
    (hΔcr : HmLe 1 (fam μ) (r - 2) (fun q => D₁.cr τ q - D₂.cr τ q) Δ_cr)
    (hΔF : HmLe 1 (fam μ) (r - 2) (fun q => F1τ q - F2τ q) Δ_F)
    {K : ℕ} (U₁ U₂ : TorusGal a_f K r)
    (hU1_odd : IsOddTorusGal a_f K r U₁) (hU2_odd : IsOddTorusGal a_f K r U₂)
    (hU2_bd : √(torusGalNormSq hF.a_pos hlt K r r U₂) ≤ B₂)
    (A₁_K A₂_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    (A₁_m : ℝ → (TorusGal a_f K (r - 2) →L[ℝ] TorusGal a_f K (r - 2)))
    (hA1K_eq : ∀ V : TorusGal a_f K r,
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K r V
      A₁_K τ V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D₁.Z1 τ) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D₁.cr τ q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D₁.Z1 τ) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f)))
    (hA2K_eq : ∀ V : TorusGal a_f K r,
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K r V
      A₂_K τ V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D₂.Z1 τ) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₂.Z τ) (D₂.Z1 τ) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D₂.cr τ q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D₂.Z1 τ) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₂.Z τ) (D₂.Z1 τ) f)))
    (hA1m_eq : ∀ V : TorusGal a_f K (r - 2),
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K (r - 2) V
      A₁_m τ V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K (r - 2) (by omega) V +
        torusGalProj a_f K (r - 2) (fun q => -(c1T ϱ d₀ d₁ P (D₁.Z1 τ) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (fun q => -(c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (fun q => -(D₁.cr τ q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D₁.Z1 τ) f)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f)))
    (hlin1_τ :
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D₁.Z1 τ)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D₁.Z1 τ)) (C_lin * D₁.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0) (C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ))) ∧
      (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D₁.Z1 τ) g) (C_lin * D₁.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) g) (C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ) * B_r)))
    (hlin2_τ :
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₂.Z τ) (D₂.Z1 τ) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₂.Z τ) (D₂.Z1 τ) 0) (C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ))) ∧
      (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₂.Z τ) (D₂.Z1 τ) g) (C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ) * B_r))) :
    let m : ℕ := r - 2
    let C_fld := (field_full_Hm_bounds hF.a_pos hlt zero_le_one m (by omega)).choose
    let C_dx := (dx_cm_bound_of_cm_succ hF.a_pos hlt m).choose
    let C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose
    let C_alg_m := (hmLeRaw_mul_hm hF.a_pos hlt (m := m) (by omega)).choose
    let C_df : ℝ := C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld + 1
    let f₂ := torusGalSynth a_f K r U₂
    let dΦ : ℝ × ℝ → ℝ × ℝ := fun w => D₁.Φ τ w - D₂.Φ τ w
    let F_diff : ℝ × ℝ → ℝ := fun q =>
      -((dΦ (q.1, q.2 + D₁.Z τ q)).1 * deriv (fun x => f₂ (x, q.2)) q.1) +
      -((D₁.cr τ q - D₂.cr τ q) * deriv (fun x => f₂ (x, q.2)) q.1) +
      ((dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
        (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1) +
      (F1τ q - F2τ q)
    let incl := torusGalInclCLM hF.a_pos hlt K (by omega : m ≤ r)
    HmLe 1 (fam μ) m F_diff (C_df * ((Δ_Φ + Δ_cr) * B₂ + Δ_F)) ∧
    incl ((A₁_K τ U₁ + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) F1τ)) -
      (A₂_K τ U₂ + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) F2τ))) =
      A₁_m τ (incl (U₁ - U₂)) + torusGalProj a_f K m (sobolevRep 1 (stripOfTorus (fam μ)) F_diff) := by
  dsimp only
  let m : ℕ := r - 2
  have ha0 : 0 < a_f := hF.a_pos
  have hmr : m ≤ r := by omega
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hE_cyl : P.E = cylE a_f (π - a_f) := by
    rw [hE_eq, symE_eq_union ha0]; rfl
  set C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose
  have hCfld_pos : 0 < C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose_spec.1
  have hFld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose_spec.2
  set C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose
  have hCdx_pos : 0 < C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose_spec.1
  have hDx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose_spec.2
  set C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose
  have hCmulm_pos : 0 < C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose_spec.1
  set C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose
  have hCalgm_pos : 0 < C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose_spec.1
  let f₂ := torusGalSynth a_f K r U₂
  let dΦ : ℝ × ℝ → ℝ × ℝ := fun w => D₁.Φ τ w - D₂.Φ τ w
  have hf2_per : PerX 1 f₂ := torusGalSynth_perX a_f K r U₂
  have hf2_cont : ContinuousOn f₂ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) U₂
  have hf2_hm_r : HmLe 1 P r f₂ B₂ :=
    torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl U₂ hU2_bd
  have hf2_hm_m : HmLe 1 P m f₂ B₂ := Nonlinear.HmLe_mono_m hmr hf2_hm_r
  have hdx2_eq : (fun p : ℝ × ℝ => deriv (fun x => f₂ (x, p.2)) p.1) =
      torusGalSynth a_f K r (torusGalDxCLM a_f K r U₂) :=
    funext (dx_torusGalSynth ha0 K (by omega) U₂)
  have hdx2_per : PerX 1 (fun p => deriv (fun x => f₂ (x, p.2)) p.1) := by
    rw [hdx2_eq]; exact torusGalSynth_perX a_f K r _
  have hdx2_cont : ContinuousOn (fun p => deriv (fun x => f₂ (x, p.2)) p.1) ((univ : Set ℝ) ×ˢ P.E) := by
    rw [hdx2_eq, hE_eq]; exact torusGalSynth_continuousOn ha0 hlt K (by omega) _
  have hdx2_hm_m : HmLe 1 P m (fun p => deriv (fun x => f₂ (x, p.2)) p.1) B₂ := by
    rw [hdx2_eq]
    exact Nonlinear.HmLe_mono_m (by omega : m ≤ r - 1)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) (Nat.sub_le r 1) _
        ((Real.sqrt_le_sqrt (torusGal_dx_normSq_le ha0 hlt K (by omega) U₂)).trans hU2_bd))
  have hdx2_hm_r : HmLe 1 P r (fun p => deriv (fun x => f₂ (x, p.2)) p.1) (((K + 1 : ℕ) : ℝ) * B₂) := by
    rw [hdx2_eq]
    exact torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl _
      ((sqrt_torusGalNormSq_dx_le ha0 hlt K r U₂).trans (mul_le_mul_of_nonneg_left hU2_bd (by positivity)))
  have hdΦ_cd : ContDiff ℝ (m + 3 : ℕ) dΦ :=
    ((D₁.hΦ τ hτ).1.of_le (by exact_mod_cast (show m + 3 ≤ r + 3 by omega))).sub
      ((D₂.hΦ τ hτ).1.of_le (by exact_mod_cast (show m + 3 ≤ r + 3 by omega)))
  have hdΦ_per : ∀ x y : ℝ, dΦ (x + 2 * π, y) = dΦ (x, y) := fun x y => by
    dsimp only [dΦ]; rw [(D₁.hΦ τ hτ).2.2.1 x y, (D₂.hΦ τ hτ).2.2.1 x y]
  have hZ_cd_m2 : ContDiffOn ℝ (m + 2 : ℕ) (D₁.Z τ) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) :=
    hE_cyl ▸ (D₁.hZ τ hτ).1.of_le (by exact_mod_cast (show m + 2 ≤ r + 4 by omega))
  have hZ_bd_1 : ∀ k ≤ m + 2, ∀ q ∈ (univ : Set ℝ) ×ˢ cylE a_f (π - a_f),
      ‖iteratedFDerivWithin ℝ k (D₁.Z τ) ((univ : Set ℝ) ×ˢ cylE a_f (π - a_f)) q‖ ≤ 1 := fun k hk q hq => by
    rw [← hE_cyl] at hq ⊢
    exact ((D₁.hZ τ hτ).2.1 k (by omega) q hq).trans (by linarith)
  have hfld := hFld P hP hlo_eq hhi_eq dΦ Δ_Φ hΔΦ0 hdΦ_cd hΔΦ hdΦ_per
    (D₁.Z τ) hZ_cd_m2 hZ_bd_1 (D₁.hZ τ hτ).2.2.1
  have hdΦ1_per : PerX 1 (fun q => (dΦ (q.1, q.2 + D₁.Z τ q)).1) := fun q => by
    dsimp only; have hZ := (D₁.hZ τ hτ).2.2.1 q; simp only [mul_one] at hZ ⊢
    rw [hZ, hdΦ_per]
  have ht1_hm : HmLe 1 P m (fun q => -((dΦ (q.1, q.2 + D₁.Z τ q)).1 * deriv (fun x => f₂ (x, q.2)) q.1))
      (C_mul_m * (C_fld * Δ_Φ) * B₂) :=
    hmLe_neg_mul_dx_of_cm hF hμ m (by positivity) hB2 hdΦ1_per hfld.1.1 hdx2_hm_m
  have ht1_cont : ContinuousOn (fun q => -((dΦ (q.1, q.2 + D₁.Z τ q)).1 * deriv (fun x => f₂ (x, q.2)) q.1))
      ((univ : Set ℝ) ×ˢ P.E) :=
    (hfld.1.1.1.continuousOn.mul hdx2_cont).neg
  have hdcr_per : PerX 1 (fun q => D₁.cr τ q - D₂.cr τ q) := fun q => by
    dsimp only; rw [(D₁.hcr τ hτ).1 q, (D₂.hcr τ hτ).1 q]
  have hdcr_cont : ContinuousOn (fun q => D₁.cr τ q - D₂.cr τ q) ((univ : Set ℝ) ×ˢ P.E) :=
    (D₁.hcr τ hτ).2.2.1.1.continuousOn.sub (D₂.hcr τ hτ).2.2.1.1.continuousOn
  have ht2_hm : HmLe 1 P m (fun q => -((D₁.cr τ q - D₂.cr τ q) * deriv (fun x => f₂ (x, q.2)) q.1))
      (C_alg_m * Δ_cr * B₂) :=
    hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hΔcr0 hB2
      hdcr_per hdcr_cont hΔcr hdx2_per hdx2_cont hdx2_hm_m hE_eq
  have ht2_cont : ContinuousOn (fun q => -((D₁.cr τ q - D₂.cr τ q) * deriv (fun x => f₂ (x, q.2)) q.1))
      ((univ : Set ℝ) ×ˢ P.E) :=
    (hdcr_cont.mul hdx2_cont).neg
  have hfld_m := hfld.2.1 m f₂ B₂ le_rfl hB2 hf2_hm_m
  have ht3a_hm : HmLe 1 P m (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q) (C_fld * Δ_Φ * B₂) :=
    hfld_m.2
  obtain ⟨hdxZ_cd, hdxZ_bd, hdxZ_per⟩ := hDx (D₁.Z τ) 1 zero_le_one
    (hE_cyl ▸ (D₁.hZ τ hτ).1.of_le (by exact_mod_cast (show m + 1 ≤ r + 4 by omega)))
    (fun k hk q hq => hZ_bd_1 k (by omega) q hq) (D₁.hZ τ hτ).2.2.1
  have ht3b_hmJ := (squareFam_HmLeJ_mul_of_Cm hF m m).choose_spec.2 μ hμ
    (fun q => deriv (fun x => D₁.Z τ (x, q.2)) q.1)
    (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q)
    (C_dx * 1) (C_fld * Δ_Φ * B₂) (by positivity) (by positivity)
    (hE_cyl.symm ▸ hdxZ_cd)
    (fun k hk q hq => by rw [hE_cyl] at hq ⊢; exact hdxZ_bd k hk q hq)
    (fun x y => by have h := hdxZ_per (x, y); simpa [PerX, mul_one] using h)
    hfld_m.1
  have ht3b_hm : HmLe 1 P m (fun q => -((dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1))
      (C_mul_m * (C_dx * 1) * (C_fld * Δ_Φ * B₂)) := by
    have hcomm : (fun q => deriv (fun x => D₁.Z τ (x, q.2)) q.1 * ((dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q)) =
        fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1 :=
      funext fun _ => mul_comm _ _
    rw [hcomm] at ht3b_hmJ
    have hsm := Nonlinear.HmLe_smul (-1 : ℝ) (show HmLe 1 P m _ _ from ht3b_hmJ)
    simpa only [neg_one_mul, abs_neg, abs_one, one_mul] using hsm
  have ht3_hm : HmLe 1 P m
      (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
        (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1)
      (C_fld * Δ_Φ * B₂ + C_mul_m * (C_dx * 1) * (C_fld * Δ_Φ * B₂)) := by
    have hsub_eq : (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
          (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1) =
        fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q +
          -((dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1) :=
      funext fun _ => by ring
    rw [hsub_eq]
    exact Nonlinear.HmLe_add (by positivity) (by positivity) ht3a_hm ht3b_hm
  have hFdiff_hm_sum := Nonlinear.HmLe_add (by positivity) hΔF0
    (Nonlinear.HmLe_add (by positivity) (by positivity)
      (Nonlinear.HmLe_add (by positivity) (by positivity) ht1_hm ht2_hm) ht3_hm) hΔF
  have hsum_le : C_mul_m * (C_fld * Δ_Φ) * B₂ + C_alg_m * Δ_cr * B₂ +
      (C_fld * Δ_Φ * B₂ + C_mul_m * (C_dx * 1) * (C_fld * Δ_Φ * B₂)) + Δ_F ≤
      (C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld + 1) * ((Δ_Φ + Δ_cr) * B₂ + Δ_F) := by
    have h1 : 0 ≤ (C_mul_m * C_fld + C_fld + C_mul_m * C_dx * C_fld) * (Δ_cr * B₂) := by positivity
    have h2 : 0 ≤ C_alg_m * (Δ_Φ * B₂) := by positivity
    have h3 : 0 ≤ (C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld) * Δ_F := by positivity
    have h4 : 0 ≤ (Δ_Φ + Δ_cr) * B₂ := by positivity
    linarith
  refine ⟨⟨hFdiff_hm_sum.1, hFdiff_hm_sum.2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hsum_le 2))⟩, ?_⟩
  let incl := torusGalInclCLM ha0 hlt K hmr
  have hsplit : (A₁_K τ U₁ + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) F1τ)) -
      (A₂_K τ U₂ + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) F2τ)) =
      A₁_K τ (U₁ - U₂) + ((A₁_K τ U₂ - A₂_K τ U₂) +
        (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) F1τ) -
         torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) F2τ))) := by
    rw [(A₁_K τ).map_sub]; abel
  rw [hsplit, map_add]
  have hpart1 : incl (A₁_K τ (U₁ - U₂)) = A₁_m τ (incl (U₁ - U₂)) :=
    torusGalInclCLM_apply_AK ϱ hF hlt (by omega) hmr hClin_pos hμ D₁ hτ K A₁_K A₁_m
      hA1K_eq hA1m_eq hlin1_τ (isOddTorusGal_sub ha0 hlt (by omega) hU1_odd hU2_odd)
  rw [hpart1]; congr 1
  have hA12_sub : A₁_K τ U₂ - A₂_K τ U₂ =
      (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1)) -
       torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1))) +
      (torusGalProj a_f K r (fun q => -(D₁.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1)) -
       torusGalProj a_f K r (fun q => -(D₂.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1))) +
      (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂)) -
       torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂))) := by
    rw [hA1K_eq U₂, hA2K_eq U₂, ← hZ_eq, ← hZ1_eq]
    abel
  rw [hA12_sub]
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
  have hCmul_r := (squareFam_HmLeJ_mul_of_Cm hF r r).choose_spec.1.le
  have hCalg_r := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose_spec.1.le
  have hδ10 := D₁.hδ0; have hδr10 := D₁.hδr0; have hΛ10 := D₁.hΛ0; have hMcr10 := D₁.hMcr0
  have hδ20 := D₂.hδ0; have hδr20 := D₂.hδr0; have hΛ20 := D₂.hΛ0; have hMcr20 := D₂.hMcr0
  have hc2_1_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (squareFam_HmLeJ_mul_of_Cm hF r r).choose * (C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ)) * (((K + 1 : ℕ) : ℝ) * B₂))
    (by positivity)
    (hE_eq ▸ (hlin1_τ.2.1.2.1.continuousOn.mul hdx2_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity)
      hlin1_τ.2.1.1 hlin1_τ.2.1.2 hdx2_hm_r))
  have hc2_2_incl : incl (torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1))) =
      torusGalProj a_f K m (fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1)) := by
    have hl2 := hlin2_τ.1; rw [← hZ_eq, ← hZ1_eq] at hl2
    exact torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
      (M := (squareFam_HmLeJ_mul_of_Cm hF r r).choose * (C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ)) * (((K + 1 : ℕ) : ℝ) * B₂))
      (by positivity)
      (hE_eq ▸ (hl2.2.1.continuousOn.mul hdx2_cont).neg)
      (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity) hl2.1 hl2.2 hdx2_hm_r))
  have hcr_1_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose * D₁.M_cr * (((K + 1 : ℕ) : ℝ) * B₂)) (by positivity)
    (hE_eq ▸ ((D₁.hcr τ hτ).2.2.1.1.continuousOn.mul hdx2_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr10 (by positivity)
      (D₁.hcr τ hτ).1 (D₁.hcr τ hτ).2.2.1.1.continuousOn (D₁.hcr τ hτ).2.2.2 hdx2_per hdx2_cont hdx2_hm_r hE_eq))
  have hcr_2_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := (hmLeRaw_mul_hm ha0 hlt (m := r) (by omega)).choose * D₂.M_cr * (((K + 1 : ℕ) : ℝ) * B₂)) (by positivity)
    (hE_eq ▸ ((D₂.hcr τ hτ).2.2.1.1.continuousOn.mul hdx2_cont).neg)
    (hmLe_to_raw hlo_eq hhi_eq (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr20 (by positivity)
      (D₂.hcr τ hτ).1 (D₂.hcr τ hτ).2.2.1.1.continuousOn (D₂.hcr τ hτ).2.2.2 hdx2_per hdx2_cont hdx2_hm_r hE_eq))
  have hR2_1_s : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂)
      (C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ) * B₂) := by
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hlin1_τ.2.2 f₂ B₂ hB2 hf2_per hf2_cont hf2_hm_r).2
  have hR2_2_s : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂)
      (C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ) * B₂) := by
    have hl2 := hlin2_τ.2 f₂ B₂ hB2 hf2_per hf2_cont hf2_hm_r; rw [← hZ_eq, ← hZ1_eq] at hl2
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hl2
  have hR2_1_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ) * B₂) (by positivity)
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR2_1_s)).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (by positivity) hR2_1_s
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  have hR2_2_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr
    (M := C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ) * B₂) (by positivity)
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hR2_2_s)).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) (by positivity) hR2_2_s
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  have hF1_s' : HmLe (↑(1 : ℕ)) (stripOfTorus P) r F1τ M_F1 := by
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF1τ
  have hF2_s' : HmLe (↑(1 : ℕ)) (stripOfTorus P) r F2τ M_F2 := by
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF2τ
  have hF1_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr (M := M_F1) hMF1
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hMF1 (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hF1_s')).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) hMF1 hF1_s'
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  have hF2_incl := torusGalInclCLM_proj ha0 hlt (K := K) (by omega : 1 ≤ m) hmr (M := M_F2) hMF2
    (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hMF2 (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hF2_s')).2.1)
    (hmLe_to_raw hlo_eq hhi_eq (by
      have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) hMF2 hF2_s'
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
  rw [hc2_1_incl, hc2_2_incl, hcr_1_incl, hcr_2_incl, hR2_1_incl, hR2_2_incl, hF1_incl, hF2_incl]
  have hproj_sub : ∀ {g₁ g₂ : ℝ × ℝ → ℝ} {A₁ A₂ : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ →
      ContinuousOn g₁ ((univ : Set ℝ) ×ˢ P.E) → ContinuousOn g₂ ((univ : Set ℝ) ×ˢ P.E) →
      HmLe 1 P m g₁ A₁ → HmLe 1 P m g₂ A₂ →
      torusGalProj a_f K m g₁ - torusGalProj a_f K m g₂ = torusGalProj a_f K m (fun q => g₁ q - g₂ q) := by
    intro g₁ g₂ A₁ A₂ hA1 hA2 hc1 hc2 hm1 hm2
    have hneg := torusGalProj_smul ha0 hlt (K := K) (by omega : 1 ≤ m) (-1 : ℝ) hA2 (hE_eq ▸ hc2) (hmLe_to_raw hlo_eq hhi_eq hm2)
    have hadd := torusGalProj_add ha0 hlt (K := K) (by omega : 1 ≤ m) hA1 (by positivity : 0 ≤ |-1| * A₂)
      (hE_eq ▸ hc1) (hE_eq ▸ (continuousOn_const.mul hc2))
      (hmLe_to_raw hlo_eq hhi_eq hm1) (hmLe_to_raw hlo_eq hhi_eq (Nonlinear.HmLe_smul (-1) hm2))
    have heq : (fun q => g₁ q + (-1 : ℝ) * g₂ q) = fun q => g₁ q - g₂ q := funext fun _ => by ring
    rw [heq] at hadd
    rw [hadd, hneg, neg_one_smul, sub_eq_add_neg]
  have hpair1 : torusGalProj a_f K m (fun q => -(c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1)) -
      torusGalProj a_f K m (fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1)) =
      torusGalProj a_f K m (fun q => -((dΦ (q.1, q.2 + D₁.Z τ q)).1 * deriv (fun x => f₂ (x, q.2)) q.1)) := by
    have hl2 := hlin2_τ.1; rw [← hZ_eq, ← hZ1_eq] at hl2
    have hsub := hproj_sub
      (g₁ := fun q => -(c2T ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1))
      (g₂ := fun q => -(c2T ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) 0 q * deriv (fun x => f₂ (x, q.2)) q.1))
      (by positivity) (by positivity)
      (hlin1_τ.2.1.2.1.continuousOn.mul hdx2_cont).neg (hl2.2.1.continuousOn.mul hdx2_cont).neg
      (Nonlinear.HmLe_mono_m hmr (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity)
        hlin1_τ.2.1.1 hlin1_τ.2.1.2 hdx2_hm_r))
      (Nonlinear.HmLe_mono_m hmr (hmLe_neg_mul_dx_of_cm hF hμ r (by positivity) (by positivity)
        hl2.1 hl2.2 hdx2_hm_r))
    rw [hsub]
    congr 1; funext q; unfold c2T dΦ; simp only [Prod.fst_sub]; ring
  have hpair2 : torusGalProj a_f K m (fun q => -(D₁.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1)) -
      torusGalProj a_f K m (fun q => -(D₂.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1)) =
      torusGalProj a_f K m (fun q => -((D₁.cr τ q - D₂.cr τ q) * deriv (fun x => f₂ (x, q.2)) q.1)) := by
    have hsub := hproj_sub
      (g₁ := fun q => -(D₁.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1))
      (g₂ := fun q => -(D₂.cr τ q * deriv (fun x => f₂ (x, q.2)) q.1))
      (by positivity) (by positivity)
      ((D₁.hcr τ hτ).2.2.1.1.continuousOn.mul hdx2_cont).neg ((D₂.hcr τ hτ).2.2.1.1.continuousOn.mul hdx2_cont).neg
      (Nonlinear.HmLe_mono_m hmr (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr10 (by positivity)
        (D₁.hcr τ hτ).1 (D₁.hcr τ hτ).2.2.1.1.continuousOn (D₁.hcr τ hτ).2.2.2 hdx2_per hdx2_cont hdx2_hm_r hE_eq))
      (Nonlinear.HmLe_mono_m hmr (hmLe_neg_mul_of_hm ha0 hlt hlo_eq hhi_eq (by omega) hMcr20 (by positivity)
        (D₂.hcr τ hτ).1 (D₂.hcr τ hτ).2.2.1.1.continuousOn (D₂.hcr τ hτ).2.2.2 hdx2_per hdx2_cont hdx2_hm_r hE_eq))
    rw [hsub]
    congr 1; funext q; ring
  have hpair3 : torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂)) -
      torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂)) =
      torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P)
        (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
          (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1)) := by
    have hR1_m := Nonlinear.HmLe_mono_m hmr hR2_1_s
    have hR2_m := Nonlinear.HmLe_mono_m hmr hR2_2_s
    have hR1_2 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hR1_m
    have hR2_2 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hR2_m
    rw [hproj_sub
      (A₁ := C_lin * (D₁.δ ^ 2 + D₁.δ_rem + D₁.Λ) * B₂)
      (A₂ := C_lin * (D₂.δ ^ 2 + D₂.δ_rem + D₂.Λ) * B₂) (by positivity) (by positivity)
      (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hR1_2).2.1
      (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hR2_2).2.1
      (by have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) (by positivity) hR1_m
          simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this)
      (by have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) (by positivity) hR2_m
          simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this)]
    have hrep_sub : (fun q => sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂) q -
          sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂) q) =
        sobolevRep 1 (stripOfTorus P)
          (fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
            (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1) := by
      have hnr2 := Nonlinear.HmLe_smul (-1 : ℝ) hR2_2
      have hadd := sobolevRep_add (N := 1) le_rfl hPs (by positivity) (by positivity) hR1_2 hnr2
      have hsm := sobolevRep_smul (N := 1) le_rfl hPs (-1 : ℝ) (by positivity) hR2_2
      have hfn_eq : (fun q => R2Op ϱ d₀ d₁ P (D₁.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂ q +
            (-1 : ℝ) * R2Op ϱ d₀ d₁ P (D₂.Φ τ) (D₁.Z τ) (D₁.Z1 τ) f₂ q) =
          fun q => (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 * f₂ q -
            (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 * f₂ q * deriv (fun x => D₁.Z τ (x, q.2)) q.1 := by
        funext q
        have hd1_1 : DifferentiableAt ℝ (fun w => (D₁.Φ τ w).1) (q.1, q.2 + D₁.Z τ q) :=
          ((D₁.hΦ τ hτ).1.fst.differentiable (by norm_cast)).differentiableAt
        have hd2_1 : DifferentiableAt ℝ (fun w => (D₂.Φ τ w).1) (q.1, q.2 + D₁.Z τ q) :=
          ((D₂.hΦ τ hτ).1.fst.differentiable (by norm_cast)).differentiableAt
        have hd1_2 : DifferentiableAt ℝ (fun w => (D₁.Φ τ w).2) (q.1, q.2 + D₁.Z τ q) :=
          ((D₁.hΦ τ hτ).1.snd.differentiable (by norm_cast)).differentiableAt
        have hd2_2 : DifferentiableAt ℝ (fun w => (D₂.Φ τ w).2) (q.1, q.2 + D₁.Z τ q) :=
          ((D₂.hΦ τ hτ).1.snd.differentiable (by norm_cast)).differentiableAt
        have hdy1 : (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).1 =
            (dyΦ (D₁.Φ τ) (q.1, q.2 + D₁.Z τ q)).1 - (dyΦ (D₂.Φ τ) (q.1, q.2 + D₁.Z τ q)).1 := by
          unfold dyΦ dΦ
          have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (fderiv_fun_sub hd1_1 hd2_1)
          simpa using this
        have hdy2 : (dyΦ dΦ (q.1, q.2 + D₁.Z τ q)).2 =
            (dyΦ (D₁.Φ τ) (q.1, q.2 + D₁.Z τ q)).2 - (dyΦ (D₂.Φ τ) (q.1, q.2 + D₁.Z τ q)).2 := by
          unfold dyΦ dΦ
          have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (fderiv_fun_sub hd1_2 hd2_2)
          simpa using this
        unfold R2Op; rw [hdy1, hdy2]; ring
      funext q
      have := congrFun hadd q
      rw [hsm, hfn_eq] at this
      dsimp only at this
      linarith
    rw [hrep_sub]
  have hpair4 : torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) F1τ) -
      torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) F2τ) =
      torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (fun q => F1τ q - F2τ q)) := by
    have hF1_m := Nonlinear.HmLe_mono_m hmr hF1_s'
    have hF2_m := Nonlinear.HmLe_mono_m hmr hF2_s'
    have hF1_2 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hF1_m
    have hF2_2 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hF2_m
    rw [hproj_sub hMF1 hMF2
      (sobolevRep_spec (N := 1) le_rfl hPs hMF1 hF1_2).2.1
      (sobolevRep_spec (N := 1) le_rfl hPs hMF2 hF2_2).2.1
      (by have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) hMF1 hF1_m
          simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this)
      (by have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) hMF2 hF2_m
          simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this)]
    have hrep_sub : (fun q => sobolevRep 1 (stripOfTorus P) F1τ q - sobolevRep 1 (stripOfTorus P) F2τ q) =
        sobolevRep 1 (stripOfTorus P) (fun q => F1τ q - F2τ q) := by
      have hnf2 := Nonlinear.HmLe_smul (-1 : ℝ) hF2_2
      have hadd := sobolevRep_add (N := 1) le_rfl hPs hMF1 (by positivity) hF1_2 hnf2
      have hsm := sobolevRep_smul (N := 1) le_rfl hPs (-1 : ℝ) hMF2 hF2_2
      have hfn_eq : (fun q => F1τ q + (-1 : ℝ) * F2τ q) = fun q => F1τ q - F2τ q := funext fun _ => by ring
      funext q
      have := congrFun hadd q
      rw [hsm, hfn_eq] at this
      dsimp only at this
      linarith
    rw [hrep_sub]
  rw [hpair1, hpair2, hpair3, hpair4]
  have ht1_per : PerX 1 (fun q => -((dΦ (q.1, q.2 + D₁.Z τ q)).1 * deriv (fun x => f₂ (x, q.2)) q.1)) :=
    fun p => by have hd := hdΦ1_per p; have hdx := hdx2_per p; dsimp only at hd hdx ⊢; rw [hd, hdx]
  have ht2_per : PerX 1 (fun q => -((D₁.cr τ q - D₂.cr τ q) * deriv (fun x => f₂ (x, q.2)) q.1)) :=
    fun p => by have hd := hdcr_per p; have hdx := hdx2_per p; dsimp only at hd hdx ⊢; rw [hd, hdx]
  rw [← torusGalProj_sobolevRep_eq_of_continuousOn ha0 hlt hP hlo_eq hhi_eq K m (by omega)
        (by positivity) ht1_per ht1_cont ht1_hm (by omega),
      ← torusGalProj_sobolevRep_eq_of_continuousOn ha0 hlt hP hlo_eq hhi_eq K m (by omega)
        (by positivity) ht2_per ht2_cont ht2_hm (by omega)]
  have hmerge : ∀ {g₁ g₂ : ℝ × ℝ → ℝ} {A₁ A₂ : ℝ}, 0 ≤ A₁ → 0 ≤ A₂ →
      HmLe 1 P m g₁ A₁ → HmLe 1 P m g₂ A₂ →
      torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) g₁) +
        torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) g₂) =
        torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (fun q => g₁ q + g₂ q)) := by
    intro g₁ g₂ A₁ A₂ hA1 hA2 hm1 hm2
    have h1s : HmLe (↑(1 : ℕ)) (stripOfTorus P) m g₁ A₁ := by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hm1
    have h2s : HmLe (↑(1 : ℕ)) (stripOfTorus P) m g₂ A₂ := by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hm2
    have h12 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) h1s
    have h22 := Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) h2s
    rw [← torusGalProj_add ha0 hlt (K := K) (by omega : 1 ≤ m) hA1 hA2
      (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hA1 h12).2.1)
      (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hA2 h22).2.1)
      (hmLe_to_raw hlo_eq hhi_eq (by
        have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) hA1 h1s
        simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
      (hmLe_to_raw hlo_eq hhi_eq (by
        have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ m) hA2 h2s
        simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))]
    have hadd := sobolevRep_add (N := 1) le_rfl hPs hA1 hA2 h12 h22
    congr 1; exact hadd.symm
  rw [hmerge (by positivity) (by positivity) ht1_hm ht2_hm,
      hmerge (by positivity) (by positivity) (Nonlinear.HmLe_add (by positivity) (by positivity) ht1_hm ht2_hm) ht3_hm,
      hmerge (by positivity) hΔF0
        (Nonlinear.HmLe_add (by positivity) (by positivity)
          (Nonlinear.HmLe_add (by positivity) (by positivity) ht1_hm ht2_hm) ht3_hm) hΔF]

/-- Admissibility package for `torusLinearSol_package`: collects the 5 smallness thresholds at
`ε_sol`, low-order (`r - 2`) measurability of `R1Op`/`R2Op`, and forcing regularity/measurability. -/
def TorusLinAdmissible (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (ε_sol : ℝ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ}
    (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) (M_F : ℝ) : Prop :=
  0 ≤ M_F ∧
  D.δ ≤ ε_sol ∧
  T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ) ≤ ε_sol ∧
  T ^ 2 * D.δ * √(T * (D.δ + D.δ ^ 2 + D.δ_rem + D.Λ)) ≤ ε_sol ∧
  T ^ 2 * (D.δ ^ 2 + D.δ_rem + D.Λ + D.M_cr) ≤ ε_sol ∧
  T ^ (3 + r) * (√(T * D.M_cr) + D.M_cr) ≤ ε_sol ∧
  (∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
    (∃ B, HmLe 1 (fam μ) (r - 2) f B) → ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable
      (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R1Op ϱ (torusD0 a_f) torusD1 (fam μ) (D.Z1 s) f) q)
      (volume.restrict (Icc (-T) 0))) ∧
  (∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
    (∃ B, HmLe 1 (fam μ) (r - 2) f B) → ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable
      (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R2Op ϱ (torusD0 a_f) torusD1 (fam μ) (D.Φ s) (D.Z s) (D.Z1 s) f) q)
      (volume.restrict (Icc (-T) 0))) ∧
  (∀ s ∈ Icc (-T) 0, PerX 1 (F s) ∧ OddGraph (F s) ∧ HmLe 1 (fam μ) r (F s) M_F) ∧
  (∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (F s) q)
      (volume.restrict (Icc (-T) 0)))

/-- Helper: `TorusGal` mild-ODE integrand is `AEStronglyMeasurable` and uniformly bounded on `Icc (-T) 0`. -/
private lemma torusGal_integrand_meas_and_bd {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {K r : ℕ} (hr : 2 ≤ r) {T : ℝ} (hab : (-T : ℝ) ≤ 0)
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r)) {M_A : ℝ} (hMA : 0 ≤ M_A)
    (hAK_bd : ∀ τ ∈ Icc (-T) 0, ‖A_K τ‖ ≤ M_A)
    (hAK_meas : ∀ V : TorusGal a_f K r, AEStronglyMeasurable (fun τ => A_K τ V) (volume.restrict (Icc (-T) 0)))
    (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ} (hMF : 0 ≤ M_F)
    (hF_hm : ∀ τ ∈ Icc (-T) 0, HmLe 1 P r (F τ) M_F)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      AEStronglyMeasurable (fun τ => sobolevRep 1 (stripOfTorus P) (F τ) q) (volume.restrict (Icc (-T) 0)))
    (U : C(Icc (-T) 0, TorusGal a_f K r)) :
    ∃ M_W : ℝ, 0 ≤ M_W ∧
      AEStronglyMeasurable
        (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))
        (volume.restrict (Icc (-T) 0)) ∧
      (∀ τ ∈ Icc (-T) 0,
        ‖A_K τ (U (Set.projIcc (-T) 0 hab τ)) +
          torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))‖ ≤ M_W) := by
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hAU_meas : AEStronglyMeasurable (fun τ => A_K τ (U (Set.projIcc (-T) 0 hab τ)))
      (volume.restrict (Icc (-T) 0)) :=
    Cyl.aestronglyMeasurable_sot_apply hab hMA A_K hAK_meas hAK_bd U
  have hF_rep_cont : ∀ τ ∈ Icc (-T) 0,
      ContinuousOn (sobolevRep 1 (stripOfTorus P) (F τ)) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := fun τ hτ => by
    have hFs : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (F τ) M_F := by
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm τ hτ
    rw [← hE_eq]
    exact (sobolevRep_spec (N := 1) le_rfl hPs hMF (Nonlinear.HmLe_mono_m hr hFs)).2.1
  have hF_rep_raw : ∀ τ ∈ Icc (-T) 0,
      HmLeRaw 1 a_f (π - a_f) r (sobolevRep 1 (stripOfTorus P) (F τ)) M_F := fun τ hτ => by
    have hFs : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (F τ) M_F := by
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hF_hm τ hτ
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr hMF hFs
    rw [HmLe_stripOfTorus_iff, Nat.cast_one] at hrep
    exact hmLe_to_raw hlo_eq hhi_eq hrep
  have hFK_meas : AEStronglyMeasurable
      (fun τ => torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))
      (volume.restrict (Icc (-T) 0)) :=
    aestronglyMeasurable_torusGalProj hlo hlt (K := K) (by omega : 1 ≤ r) hab hMF
      (fun τ => sobolevRep 1 (stripOfTorus P) (F τ)) hF_rep_cont hF_rep_raw
      (fun q hq => hF_meas q (hE_eq.symm ▸ hq))
  set C_proj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r (by omega)).choose
  have hCproj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r (by omega)).choose_spec
  refine ⟨M_A * ‖U‖ + C_proj * M_F, by have := hCproj.1.le; positivity, hAU_meas.add hFK_meas, fun τ hτ => ?_⟩
  have h1 : ‖A_K τ (U (Set.projIcc (-T) 0 hab τ))‖ ≤ M_A * ‖U‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hAK_bd τ hτ) (ContinuousMap.norm_coe_le_norm U _) (norm_nonneg _) hMA)
  have h2 : ‖torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))‖ ≤ C_proj * M_F :=
    hCproj.2 K _ M_F hMF (hF_rep_cont τ hτ) (hF_rep_raw τ hτ)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Helper: Cauchy limit of the canonical Galerkin sequence `U_K` in
`C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2))` together with initial value `0`,
`H^r` regularity bound, odd symmetry, and exact pointwise mild integral equation. -/
private lemma torusGal_cauchy_limit (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r : ℕ} (hr : 8 ≤ r)
    {C_lin_r C_lin_m C_ap_r C_ap_m ε_sol : ℝ}
    (hClinr_pos : 0 < C_lin_r) (hClinm_pos : 0 < C_lin_m)
    (hCapr_pos : 0 < C_ap_r) (hCapm_pos : 0 < C_ap_m)
    (hε_32 : ε_sol ≤ 1 / 32)
    (hε_ext : ε_sol ≤ 1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hF.a_pos hlt 2).choose + 1)))
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T)
    (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ}
    (hAdm : TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F)
    (A_r : ∀ K : ℕ, ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    (A_m : ∀ K : ℕ, ℝ → (TorusGal a_f K (r - 2) →L[ℝ] TorusGal a_f K (r - 2)))
    (U : ∀ K : ℕ, C(Icc (-T) 0, TorusGal a_f K r))
    (hU_odd : ∀ K (s : Icc (-T) 0), IsOddTorusGal a_f K r (U K s))
    (hU_ap : ∀ K (s : Icc (-T) 0), √(torusGalNormSq hF.a_pos hlt K r r (U K s)) ≤ C_ap_r * T ^ (3 + r) * M_F)
    (hW_meas : ∀ K, AEStronglyMeasurable
      (fun τ => A_r K τ (U K (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
      (volume.restrict (Icc (-T) 0)))
    (hW_bd : ∀ K, ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ τ ∈ Icc (-T) 0,
      ‖A_r K τ (U K (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W)
    (hU_mild : ∀ K (s : Icc (-T) 0), U K s = ∫ τ in (-T)..(s : ℝ),
      (A_r K τ (U K (Set.projIcc (-T) 0 (by linarith) τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))))
    (hAr_eq : ∀ K, ∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K r,
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K r V
      A_r K s V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))
    (hAm_eq : ∀ K, ∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K (r - 2),
      let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
      let d₀ := torusD0 a_f; let d₁ := torusD1; let f := torusGalSynth a_f K (r - 2) V
      A_m K s V =
        flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K (r - 2) (by omega) V +
        torusGalProj a_f K (r - 2) (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)))
    (hlin_r : ∀ s ∈ Icc (-T) 0,
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin_r * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
        HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_r * D.δ * B_r) ∧
        HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)))
    (hlin_m : ∀ s ∈ Icc (-T) 0,
      let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
      ∀ (g : ℝ × ℝ → ℝ) (B_m : ℝ), 0 ≤ B_m → PerX 1 g →
        ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P (r - 2) g B_m →
        HmLe 1 P (r - 2) (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_m * D.δ * B_m) ∧
        HmLe 1 P (r - 2) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_m))
    (hAp_m_app : ∀ (K : ℕ) (G : ℝ → ℝ × ℝ → ℝ) (M_G : ℝ) (_hMG : 0 ≤ M_G)
      (W : C(Icc (-T) 0, TorusGal a_f K (r - 2))),
      (∀ s : Icc (-T) 0, IsOddTorusGal a_f K (r - 2) (W s)) →
      ∀ (M_W : ℝ) (_hMW : 0 ≤ M_W),
      AEStronglyMeasurable
        (fun τ => A_m K τ (W (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ)))
        (volume.restrict (Icc (-T) 0)) →
      (∀ τ ∈ Icc (-T) 0,
        ‖A_m K τ (W (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ))‖ ≤ M_W) →
      (∀ s : Icc (-T) 0, W s = ∫ τ in (-T)..(s : ℝ),
        (A_m K τ (W (Set.projIcc (-T) 0 (by linarith) τ)) +
          torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ)))) →
      (∀ τ ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (G τ) M_G) →
      ∀ s : Icc (-T) 0, √(torusGalNormSq hF.a_pos hlt K (r - 2) (r - 2) (W s)) ≤ C_ap_m * T ^ (3 + (r - 2)) * M_G) :
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    let hab : (-T : ℝ) ≤ 0 := by linarith
    ∃ f : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2)),
      Tendsto (fun K => torusGalToCylHmCont hF.a_pos hlt (hF.torus μ hμ) (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
        (by omega) (by omega) (U K)) atTop (𝓝 f) ∧
      f ⟨-T, left_mem_Icc.2 hab⟩ = 0 ∧
      (∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (f s)) (C_ap_r * T ^ (3 + r) * M_F)) ∧
      (∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s))) ∧
      (∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ P.E →
        cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
          (flatLT ϱ d₀ P (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
            c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
            c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
            D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
            sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
            sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
            sobolevRep 1 (stripOfTorus P) (F τ) q)) := by
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  let m : ℕ := r - 2
  have ha0 : 0 < a_f := hF.a_pos
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union ha0]
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hMF : 0 ≤ M_F := hAdm.1
  have hδ0 := D.hδ0; have hδr0 := D.hδr0; have hΛ0 := D.hΛ0; have hMcr0 := D.hMcr0
  set B : ℝ := C_ap_r * T ^ (3 + r) * M_F
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  let fK : ℕ → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) := fun K =>
    torusGalToCylHmCont ha0 hlt hP hlo_eq hhi_eq (by omega) (by omega) (U K)
  set C_mul := (squareFam_HmLeJ_mul_of_Cm hF (r - 1) (r - 1)).choose
  set C_alg := (hmLeRaw_mul_hm ha0 hlt (m := r - 1) (by omega)).choose
  have hCmul_nn : 0 ≤ C_mul := (squareFam_HmLeJ_mul_of_Cm hF (r - 1) (r - 1)).choose_spec.1.le
  have hCalg_nn : 0 ≤ C_alg := (hmLeRaw_mul_hm ha0 hlt (m := r - 1) (by omega)).choose_spec.1.le
  set M_tail : ℝ :=
    (C_mul * (C_lin_r * D.δ) + C_mul * (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ)) +
      C_alg * D.M_cr + C_lin_r * D.δ + C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ)) * B + M_F
  have hMtail_nn : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
  -- Step 1: Cauchy bound `‖fK K₁ - fK K₂‖ ≤ C_ap_m * T ^ (3 + m) * (((m + 1) / (K₁ + 1)) * M_tail)` for `K₁ ≤ K₂`:
  have hcauchy_le : ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ →
      ‖fK K₁ - fK K₂‖ ≤ C_ap_m * T ^ (3 + m) * (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail) := by
    intro K₁ K₂ hK
    let emb := torusGalEmbedCLM ha0 hlt hK (by omega : m ≤ r)
    let incl := torusGalInclCLM ha0 hlt K₂ (by omega : m ≤ r)
    let W : C(Icc (-T) 0, TorusGal a_f K₂ m) :=
      ⟨fun s => emb (U K₁ s) - incl (U K₂ s),
       (emb.continuous.comp (U K₁).continuous).sub (incl.continuous.comp (U K₂).continuous)⟩
    have hW_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K₂ m (W s) := fun s =>
      isOddTorusGal_sub ha0 hlt (by omega)
        (torusGalEmbedCLM_odd ha0 hlt hK (by omega) (by omega) (hU_odd K₁ s))
        (torusGalInclCLM_odd ha0 hlt K₂ (by omega) (by omega) (hU_odd K₂ s))
    let E_tail : ℝ → TorusGal a_f K₂ m := fun τ =>
      let t := Set.projIcc (-T) 0 hab τ
      emb (A_r K₁ τ (U K₁ t) + torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (F τ))) -
        (A_m K₂ τ (emb (U K₁ t)) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (F τ)))
    let G : ℝ → ℝ × ℝ → ℝ := fun τ => torusGalSynth a_f K₂ m (E_tail τ)
    have hG_step : ∀ τ ∈ Icc (-T) 0,
        HmLe 1 P m (G τ) (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail) ∧
        emb (A_r K₁ τ (U K₁ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (F τ))) -
          incl (A_r K₂ τ (U K₂ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ r (sobolevRep 1 (stripOfTorus P) (F τ))) =
          A_m K₂ τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (G τ)) := by
      intro τ hτ
      let t := Set.projIcc (-T) 0 hab τ
      have hdef_bd : √(torusGalNormSq ha0 hlt K₂ m m (E_tail τ)) ≤
          ((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail :=
        torusGal_tail_defect_bound ϱ hF hr hClinr_pos hμ D hτ hK
          (A_r K₁ τ) (A_m K₂ τ) (U K₁ t) (hU_odd K₁ t) hB0 (hU_ap K₁ t)
          (F τ) hMF (hAdm.2.2.2.2.2.2.2.2.1 τ hτ).2.2
          (hAr_eq K₁ τ hτ (U K₁ t)) (hAm_eq K₂ τ hτ (emb (U K₁ t))) (hlin_r τ hτ)
      have hG_hm : HmLe 1 P m (G τ) (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail) :=
        torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (E_tail τ) hdef_bd
      refine ⟨hG_hm, ?_⟩
      have hG_proj : torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (G τ)) = E_tail τ := by
        rw [torusGalProj_sobolevRep_eq_of_continuousOn ha0 hlt hP hlo_eq hhi_eq K₂ m (by omega) (by positivity)
          (torusGalSynth_perX a_f K₂ m (E_tail τ))
          (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K₂ (by omega) (E_tail τ)) hG_hm (by omega),
          torusGalProj_torusGalSynth ha0 hlt (by omega) (E_tail τ)]
      rw [hG_proj]
      have hFτ_s : HmLe (↑(1 : ℕ)) (stripOfTorus P) r (F τ) M_F := by
        simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hAdm.2.2.2.2.2.2.2.2.1 τ hτ).2.2
      have hincl_F : incl (torusGalProj a_f K₂ r (sobolevRep 1 (stripOfTorus P) (F τ))) =
          torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (F τ)) :=
        torusGalInclCLM_proj ha0 hlt (K := K₂) (by omega : 1 ≤ m) (by omega : m ≤ r) hMF
          (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hMF (Nonlinear.HmLe_mono_m (by omega : 2 ≤ r) hFτ_s)).2.1)
          (hmLe_to_raw hlo_eq hhi_eq (by
            have := sobolevRep_hmLe (N := 1) le_rfl hPs (by omega : 2 ≤ r) hMF hFτ_s
            simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using this))
      have hincl_A : incl (A_r K₂ τ (U K₂ t)) = A_m K₂ τ (incl (U K₂ t)) :=
        torusGalInclCLM_apply_AK ϱ hF hlt (by omega) (by omega) hClinr_pos hμ D hτ K₂
          (A_r K₂) (A_m K₂) (hAr_eq K₂ τ hτ) (hAm_eq K₂ τ hτ) (hlin_r τ hτ) (hU_odd K₂ t)
      change emb _ - incl _ = A_m K₂ τ (emb (U K₁ t) - incl (U K₂ t)) + E_tail τ
      rw [incl.map_add, hincl_A, hincl_F, (A_m K₂ τ).map_sub]
      dsimp only [E_tail, t]; abel
    obtain ⟨M_W1, hMW1, hW1_bd⟩ := hW_bd K₁
    obtain ⟨M_W2, hMW2, hW2_bd⟩ := hW_bd K₂
    have hW_meas' : AEStronglyMeasurable
        (fun τ => A_m K₂ τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (G τ)))
        (volume.restrict (Icc (-T) 0)) := by
      have h_orig : AEStronglyMeasurable
          (fun τ => emb (A_r K₁ τ (U K₁ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (F τ))) -
            incl (A_r K₂ τ (U K₂ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ r (sobolevRep 1 (stripOfTorus P) (F τ))))
          (volume.restrict (Icc (-T) 0)) :=
        (emb.continuous.comp_aestronglyMeasurable (hW_meas K₁)).sub (incl.continuous.comp_aestronglyMeasurable (hW_meas K₂))
      refine h_orig.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using (hG_step τ hτ).2
    have hW_bd' : ∀ τ ∈ Icc (-T) 0,
        ‖A_m K₂ τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (G τ))‖ ≤
          ‖emb‖ * M_W1 + ‖incl‖ * M_W2 := fun τ hτ => by
      rw [← (hG_step τ hτ).2]
      exact (norm_sub_le _ _).trans (add_le_add
        ((emb.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hW1_bd τ hτ) (norm_nonneg _)))
        ((incl.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hW2_bd τ hτ) (norm_nonneg _))))
    have hW_mild' : ∀ s : Icc (-T) 0, W s = ∫ τ in (-T)..(s : ℝ),
        (A_m K₂ τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ m (sobolevRep 1 (stripOfTorus P) (G τ))) := fun s => by
      have hi1 : IntervalIntegrable
          (fun τ => A_r K₁ τ (U K₁ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₁ r (sobolevRep 1 (stripOfTorus P) (F τ)))
          volume (-T) (s : ℝ) :=
        (IntegrableOn.mono_set
          ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W1)).mono' (hW_meas K₁) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hW1_bd τ hτ))
          (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun τ => A_r K₂ τ (U K₂ (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K₂ r (sobolevRep 1 (stripOfTorus P) (F τ)))
          volume (-T) (s : ℝ) :=
        (IntegrableOn.mono_set
          ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W2)).mono' (hW_meas K₂) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hW2_bd τ hτ))
          (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
      change emb (U K₁ s) - incl (U K₂ s) = _
      rw [hU_mild K₁ s, hU_mild K₂ s,
        ← ContinuousLinearMap.intervalIntegral_comp_comm emb hi1,
        ← ContinuousLinearMap.intervalIntegral_comp_comm incl hi2,
        ← intervalIntegral.integral_sub ⟨emb.integrable_comp hi1.1, emb.integrable_comp hi1.2⟩
          ⟨incl.integrable_comp hi2.1, incl.integrable_comp hi2.2⟩]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le s.2.1] at hτ
      exact (hG_step τ ⟨hτ.1, hτ.2.trans s.2.2⟩).2
    have hW_ap := hAp_m_app K₂ G (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail) (by positivity)
      W hW_odd (‖emb‖ * M_W1 + ‖incl‖ * M_W2) (by positivity) hW_meas' hW_bd' hW_mild'
      (fun τ hτ => (hG_step τ hτ).1)
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro s
    have h1 := Nonlinear.HmLe_mono_m (by omega : m ≤ r)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega : 1 ≤ r) le_rfl (U K₁ s) (hU_ap K₁ s))
    have h2 := Nonlinear.HmLe_mono_m (by omega : m ≤ r)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega : 1 ≤ r) le_rfl (U K₂ s) (hU_ap K₂ s))
    have hW_synth : torusGalSynth a_f K₂ m (W s) =
        fun q => torusGalSynth a_f K₁ r (U K₁ s) q - torusGalSynth a_f K₂ r (U K₂ s) q := by
      funext q
      change torusGalSynth a_f K₂ m (emb (U K₁ s) - incl (U K₂ s)) q = _
      rw [torusGalSynth_sub ha0 hlt K₂ (by omega), torusGalSynth_embed ha0 hlt hK (by omega) (by omega)]
      have hincl_eq : incl (U K₂ s) = torusGalEmbedCLM ha0 hlt le_rfl (by omega : m ≤ r) (U K₂ s) := by
        apply Prod.ext; · rfl
        · funext k; rw [torusGalEmbedCLM_apply_mode_lt ha0 hlt le_rfl (by omega) (U K₂ s) k.2]; rfl
      rw [hincl_eq, torusGalSynth_embed ha0 hlt le_rfl (by omega) (by omega)]
    have hdiff_hm : HmLe (↑(1 : ℕ)) (stripOfTorus P) m
        (fun q => torusGalSynth a_f K₁ r (U K₁ s) q - torusGalSynth a_f K₂ r (U K₂ s) q)
        (C_ap_m * T ^ (3 + m) * (((m + 1 : ℕ) : ℝ) / ((K₁ + 1 : ℕ) : ℝ) * M_tail)) := by
      rw [← hW_synth]
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using
        torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (W s) (hW_ap s)
    exact cylHmOfFn_norm_sub_le (N := 1) le_rfl hPs hB0 hB0 (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h2) hdiff_hm
  -- Step 2: `CauchySeq fK` → limit `f`:
  have hCauchy : CauchySeq fK := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hrate : Tendsto (fun K : ℕ => C_ap_m * T ^ (3 + m) * (((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) * M_tail))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
      simpa using (h1.mul_const M_tail).const_mul (C_ap_m * T ^ (3 + m))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hrate) ε hε
    refine ⟨N, fun K₁ hK₁ K₂ hK₂ => ?_⟩
    wlog hle : K₁ ≤ K₂ generalizing K₁ K₂
    · rw [dist_comm]; exact this K₂ hK₂ K₁ hK₁ (le_of_not_ge hle)
    rw [dist_eq_norm]
    have h1 := hcauchy_le hle
    have h2 := hN K₁ hK₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact h1.trans_lt h2
  obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  -- Step 3: Initial value `f ⟨-T, ...⟩ = 0`:
  have heval_cont : ∀ t : Icc (-T) 0,
      Continuous (fun g : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) => g t) := fun t =>
    Metric.continuous_iff.2 fun g ε hε =>
      ⟨ε, hε, fun h hh => by
        rw [dist_eq_norm] at hh ⊢
        exact (ContinuousMap.norm_coe_le_norm (h - g) t).trans_lt hh⟩
  have hf_init : f ⟨-T, left_mem_Icc.2 hab⟩ = 0 := by
    have heval := ((heval_cont ⟨-T, left_mem_Icc.2 hab⟩).continuousAt.tendsto).comp hf_lim
    have h0 : ∀ K, fK K ⟨-T, left_mem_Icc.2 hab⟩ = 0 := fun K => by
      change cylHmOfFn 1 (stripOfTorus P) m (torusGalSynth a_f K r (U K ⟨-T, left_mem_Icc.2 hab⟩)) = 0
      have hU0 : U K ⟨-T, left_mem_Icc.2 hab⟩ = 0 := by
        rw [hU_mild K ⟨-T, left_mem_Icc.2 hab⟩]; exact intervalIntegral.integral_same
      rw [hU0]
      have hsynth0 : torusGalSynth a_f K r (0 : TorusGal a_f K r) = 0 := funext (torusGalSynth_zero ha0 K (by omega))
      rw [hsynth0]
      refine cylHmOfFn_eq_of_ae (N := 1) le_rfl hPs ?_
      change (((0 : Lp ℝ 2 (cylMeas (↑(1 : ℕ)) (stripOfTorus P).lo (stripOfTorus P).hi)) : ℝ × ℝ → ℝ)) =ᵐ[_] 0
      exact Lp.coeFn_zero ℝ 2 _
    have hconst : Tendsto (fun K => fK K ⟨-T, left_mem_Icc.2 hab⟩) atTop (𝓝 0) := by
      simp_rw [h0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique heval hconst
  -- Step 4: `H^r` regularity and `OddGraph` by closedness:
  have hfK_rep_eq : ∀ K (s : Icc (-T) 0), EqOn (cylHmRep (fK K s)) (torusGalSynth a_f K r (U K s)) ((univ : Set ℝ) ×ˢ P.E) :=
    fun K s => by
      have h1 := Nonlinear.HmLe_mono_m (by omega : m ≤ r)
        (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (U K s) (hU_ap K s))
      exact cylHmRep_ofFn_eq_of_continuousOn (N := 1) le_rfl hPs (by omega : 2 ≤ m) hB0
        (by simpa [Nat.cast_one] using torusGalSynth_perX a_f K r (U K s))
        (hE_eq.symm ▸ torusGalSynth_continuousOn ha0 hlt K (by omega) (U K s))
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1)
  have hf_hm : ∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (f s)) B := fun s => by
    have heval := ((heval_cont s).continuousAt.tendsto).comp hf_lim
    have hcl := isClosed_cylHmSub_hmLe (N := 1) le_rfl hPs (m := m) (m' := r) (by omega : 2 ≤ m) (B := B)
    have hmem : ∀ K, fK K s ∈ {w : CylHmSub 1 (stripOfTorus P) m | HmLe (↑(1 : ℕ)) (stripOfTorus P) r (cylHmRep w) B} := fun K => by
      show HmLe (↑(1 : ℕ)) (stripOfTorus P) r (cylHmRep (fK K s)) B
      have h1 := torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (U K s) (hU_ap K s)
      have h2 : HmLe 1 P r (cylHmRep (fK K s)) B :=
        Nonlinear.HmLe_congr_E (fun q hq => (hfK_rep_eq K s ⟨trivial, hq⟩).symm) h1
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h2
    have hres := hcl.mem_of_tendsto heval (Eventually.of_forall hmem)
    simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hres
  have hf_odd : ∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s)) := fun s => by
    have heval := ((heval_cont s).continuousAt.tendsto).comp hf_lim
    have hcl := isClosed_cylHmSub_oddGraph (N := 1) le_rfl hPs (m := m) (by omega : 2 ≤ m)
    have hmem : ∀ K, fK K s ∈ {w : CylHmSub 1 (stripOfTorus P) m | OddGraph (cylHmRep w)} := fun K => by
      show OddGraph (cylHmRep (fK K s))
      intro q
      by_cases hq : q.2 ∈ P.E
      · have hnq : (-q).2 ∈ P.E := by
          rw [hE_eq, symE, mem_ofPred_eq] at hq ⊢; simpa [abs_neg] using hq
        rw [hfK_rep_eq K s ⟨trivial, hq⟩, hfK_rep_eq K s ⟨trivial, hnq⟩]
        exact isOddTorusGal_oddGraph a_f K r (hU_odd K s) q
      · have hnq : (-q).2 ∉ P.E := fun h => hq (by rw [hE_eq, symE, mem_ofPred_eq] at h ⊢; simpa [abs_neg] using h)
        have hsp := cylHmRep_spec (N := 1) le_rfl hPs (by omega : 2 ≤ m) (fK K s)
        rw [hsp.2.2.1 q hq, hsp.2.2.1 (-q) hnq, neg_zero]
    exact hcl.mem_of_tendsto heval (Eventually.of_forall hmem)
  -- Step 5: Exact pointwise mild integral equation via `torusGal_mild_limit_eq`:
  have hW_int : ∀ K (s : Icc (-T) 0),
      IntervalIntegrable (fun τ => A_r K τ (U K (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) volume (-T) (s : ℝ) := fun K s => by
    obtain ⟨M_W, _, hbd⟩ := hW_bd K
    exact (IntegrableOn.mono_set
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W)).mono' (hW_meas K) (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hbd τ hτ))
      (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
  have hW_bd_0 : ∃ M0, ∀ τ ∈ Icc (-T) 0,
      ‖A_r 0 τ (U 0 (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f 0 r (sobolevRep 1 (stripOfTorus P) (F τ))‖ ≤ M0 := by
    obtain ⟨M0, _, h0⟩ := hW_bd 0; exact ⟨M0, h0⟩
  have hf_mild := torusGal_mild_limit_eq ϱ hF hlt hr hClinr_pos hClinm_pos hμ hab D
    (hAdm.2.1.trans hε_32) (hAdm.2.1.trans hε_ext) F hMF hB0 hAdm.2.2.2.2.2.2.2.2.1
    A_r U hU_odd hU_ap hW_int hW_meas hW_bd_0 hU_mild hAr_eq
    (fun s hs => ⟨(hlin_r s hs).1, (hlin_r s hs).2.1, (hlin_r s hs).2.2, hlin_m s hs⟩)
    f hf_lim
  exact ⟨f, hf_lim, hf_init, hf_hm, hf_odd, hf_mild⟩

/-- Internal package bundling the Galerkin approximations `(A_r, A_m, U)` and their limit `f`. -/
private structure TorusGalSolPkg (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) (r : ℕ) (hr : 8 ≤ r)
    (C_lin_r C_ap_r C_ap_m : ℝ) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hab : (-T : ℝ) ≤ 0)
    (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) (M_F : ℝ) where
  A_r : ∀ K : ℕ, ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r)
  A_m : ∀ K : ℕ, ℝ → (TorusGal a_f K (r - 2) →L[ℝ] TorusGal a_f K (r - 2))
  U : ∀ K : ℕ, C(Icc (-T) 0, TorusGal a_f K r)
  f : C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2))
  hU_odd : ∀ K (s : Icc (-T) 0), IsOddTorusGal a_f K r (U K s)
  hU_ap : ∀ K (s : Icc (-T) 0), √(torusGalNormSq hF.a_pos hlt K r r (U K s)) ≤ C_ap_r * T ^ (3 + r) * M_F
  hW_meas : ∀ K, AEStronglyMeasurable
    (fun τ => A_r K τ (U K (Set.projIcc (-T) 0 hab τ)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
    (volume.restrict (Icc (-T) 0))
  hW_bd : ∀ K, ∃ M_W : ℝ, 0 ≤ M_W ∧ ∀ τ ∈ Icc (-T) 0,
    ‖A_r K τ (U K (Set.projIcc (-T) 0 hab τ)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ))‖ ≤ M_W
  hU_mild : ∀ K (s : Icc (-T) 0), U K s = ∫ τ in (-T)..(s : ℝ),
    (A_r K τ (U K (Set.projIcc (-T) 0 hab τ)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus (fam μ)) (F τ)))
  hAr_eq : ∀ K, ∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K r,
    let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
    let d₀ := torusD0 a_f; let d₁ := torusD1; let g := torusGalSynth a_f K r V
    A_r K s V =
      flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K r (by omega) V +
      torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) g)) +
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g))
  hAm_eq : ∀ K, ∀ s ∈ Icc (-T) 0, ∀ V : TorusGal a_f K (r - 2),
    let ha0 := hF.a_pos; let P := fam μ; let hP := hF.torus μ hμ
    let d₀ := torusD0 a_f; let d₁ := torusD1; let g := torusGalSynth a_f K (r - 2) V
    A_m K s V =
      flatLTGalCLM ha0 hlt hP (hF.lo_eq μ hμ) (hF.hi_eq μ hμ) K (r - 2) (by omega) V +
      torusGalProj a_f K (r - 2) (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K (r - 2) (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K (r - 2) (fun q => -(D.cr s q * deriv (fun x => g (x, q.2)) q.1)) +
      torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) g)) +
      torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g))
  hlin_r : ∀ s ∈ Icc (-T) 0,
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin_r * D.δ)) ∧
    (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
      CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
    (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
      ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
      HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_r * D.δ * B_r) ∧
      HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r))
  hAp_m : ∀ (K : ℕ) (G : ℝ → ℝ × ℝ → ℝ) (M_G : ℝ) (_hMG : 0 ≤ M_G)
    (W : C(Icc (-T) 0, TorusGal a_f K (r - 2))),
    (∀ s : Icc (-T) 0, IsOddTorusGal a_f K (r - 2) (W s)) →
    ∀ (M_W : ℝ) (_hMW : 0 ≤ M_W),
    AEStronglyMeasurable
      (fun τ => A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ)))
      (volume.restrict (Icc (-T) 0)) →
    (∀ τ ∈ Icc (-T) 0,
      ‖A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ))‖ ≤ M_W) →
    (∀ s : Icc (-T) 0, W s = ∫ τ in (-T)..(s : ℝ),
      (A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
        torusGalProj a_f K (r - 2) (sobolevRep 1 (stripOfTorus (fam μ)) (G τ)))) →
    (∀ τ ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (G τ) M_G) →
    ∀ s : Icc (-T) 0, √(torusGalNormSq hF.a_pos hlt K (r - 2) (r - 2) (W s)) ≤ C_ap_m * T ^ (3 + (r - 2)) * M_G
  hf_lim : Tendsto (fun K => torusGalToCylHmCont hF.a_pos hlt (hF.torus μ hμ) (hF.lo_eq μ hμ) (hF.hi_eq μ hμ)
    (by omega) (by omega) (U K)) atTop (𝓝 f)
  hf_init : f ⟨-T, left_mem_Icc.2 hab⟩ = 0
  hf_hm : ∀ s : Icc (-T) 0, HmLe 1 (fam μ) r (cylHmRep (f s)) (C_ap_r * T ^ (3 + r) * M_F)
  hf_odd : ∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s))
  hf_mild : ∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ (fam μ).E →
    let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
    cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
      (flatLT ϱ d₀ P (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
        c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
        c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
        D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
        sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
        sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
        sobolevRep 1 (stripOfTorus P) (F τ) q)

/-- Two-data `H^{r-2}` distance bound between any two `TorusGalSolPkg` solutions sharing `(Z, Z1)`. -/
private lemma torusGalSolPkg_two_dist (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (hlt : a_f < π - a_f) {r : ℕ} (hr : 8 ≤ r)
    {C_lin_r C_ap_r C_ap_m : ℝ} (hClinr_pos : 0 < C_lin_r) (hCapr_pos : 0 < C_ap_r) (hCapm_pos : 0 < C_ap_m)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T) (hab : (-T : ℝ) ≤ 0)
    {D₁ D₂ : TorusLinData ϱ hF r μ hμ T} {F₁ F₂ : ℝ → ℝ × ℝ → ℝ}
    {M_F1 M_F2 Δ_Φ Δ_cr Δ_F : ℝ}
    (hMF1 : 0 ≤ M_F1) (hMF2 : 0 ≤ M_F2) (hD1_32 : D₁.δ ≤ 1 / 32)
    (hF1_s : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) r (F₁ s) M_F1)
    (hF2_s : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) r (F₂ s) M_F2)
    (hZ_eq : D₁.Z = D₂.Z) (hZ1_eq : D₁.Z1 = D₂.Z1)
    (hΔΦ0 : 0 ≤ Δ_Φ) (hΔcr0 : 0 ≤ Δ_cr) (hΔF0 : 0 ≤ Δ_F)
    (hΔΦ : ∀ s ∈ Icc (-T) 0, ∀ k ≤ (r - 2) + 3, ∀ p : ℝ × ℝ,
      ‖iteratedFDeriv ℝ k (fun w => D₁.Φ s w - D₂.Φ s w) p‖ ≤ Δ_Φ)
    (hΔcr : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (fun q => D₁.cr s q - D₂.cr s q) Δ_cr)
    (hΔF : ∀ s ∈ Icc (-T) 0, HmLe 1 (fam μ) (r - 2) (fun q => F₁ s q - F₂ s q) Δ_F)
    (p1 : TorusGalSolPkg ϱ hF hlt r hr C_lin_r C_ap_r C_ap_m hμ hab D₁ F₁ M_F1)
    (p2 : TorusGalSolPkg ϱ hF hlt r hr C_lin_r C_ap_r C_ap_m hμ hab D₂ F₂ M_F2) :
    let m : ℕ := r - 2
    let C_fld := (field_full_Hm_bounds hF.a_pos hlt zero_le_one m (by omega)).choose
    let C_dx := (dx_cm_bound_of_cm_succ hF.a_pos hlt m).choose
    let C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose
    let C_alg_m := (hmLeRaw_mul_hm hF.a_pos hlt (m := m) (by omega)).choose
    let C_df : ℝ := C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld + 1
    ‖p1.f - p2.f‖ ≤ (C_ap_m * C_df) * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * (C_ap_r * T ^ (3 + r) * M_F2) + Δ_F) := by
  dsimp only
  let m : ℕ := r - 2
  have ha0 : 0 < a_f := hF.a_pos
  let P := fam μ
  have hP : P.IsTorus := hF.torus μ hμ
  have hPs : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hT_pos : 0 < T := by linarith
  set C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose
  have hCfld_pos : 0 < C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose_spec.1
  set C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose
  have hCdx_pos : 0 < C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose_spec.1
  set C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose
  have hCmulm_pos : 0 < C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose_spec.1
  set C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose
  have hCalgm_pos : 0 < C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose_spec.1
  set C_df : ℝ := C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld + 1
  have hCdf_pos : 0 < C_df := by dsimp only [C_df]; positivity
  set B₁ := C_ap_r * T ^ (3 + r) * M_F1
  set B₂ := C_ap_r * T ^ (3 + r) * M_F2
  have hB10 : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB20 : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let fK₁ : ℕ → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) := fun K =>
    torusGalToCylHmCont ha0 hlt hP hlo_eq hhi_eq (by omega) (by omega) (p1.U K)
  let fK₂ : ℕ → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) := fun K =>
    torusGalToCylHmCont ha0 hlt hP hlo_eq hhi_eq (by omega) (by omega) (p2.U K)
  have hK_le : ∀ K : ℕ, ‖fK₁ K - fK₂ K‖ ≤
      (C_ap_m * C_df) * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * B₂ + Δ_F) := fun K => by
    let incl := torusGalInclCLM ha0 hlt K (by omega : m ≤ r)
    let W : C(Icc (-T) 0, TorusGal a_f K m) :=
      ⟨fun s => incl (p1.U K s - p2.U K s), incl.continuous.comp ((p1.U K).continuous.sub (p2.U K).continuous)⟩
    have hW_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K m (W s) := fun s =>
      torusGalInclCLM_odd ha0 hlt K (by omega) (by omega) (isOddTorusGal_sub ha0 hlt (by omega) (p1.hU_odd K s) (p2.hU_odd K s))
    let F_diff : ℝ → ℝ × ℝ → ℝ := fun τ q =>
      -((D₁.Φ τ (q.1, q.2 + D₁.Z τ q) - D₂.Φ τ (q.1, q.2 + D₁.Z τ q)).1 *
          deriv (fun x => torusGalSynth a_f K r (p2.U K (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1) +
      -((D₁.cr τ q - D₂.cr τ q) *
          deriv (fun x => torusGalSynth a_f K r (p2.U K (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1) +
      ((dyΦ (fun w => D₁.Φ τ w - D₂.Φ τ w) (q.1, q.2 + D₁.Z τ q)).2 *
          torusGalSynth a_f K r (p2.U K (Set.projIcc (-T) 0 hab τ)) q -
        (dyΦ (fun w => D₁.Φ τ w - D₂.Φ τ w) (q.1, q.2 + D₁.Z τ q)).1 *
          torusGalSynth a_f K r (p2.U K (Set.projIcc (-T) 0 hab τ)) q *
          deriv (fun x => D₁.Z τ (x, q.2)) q.1) +
      (F₁ τ q - F₂ τ q)
    have hstep : ∀ τ ∈ Icc (-T) 0,
        HmLe 1 P m (F_diff τ) (C_df * ((Δ_Φ + Δ_cr) * B₂ + Δ_F)) ∧
        incl ((p1.A_r K τ (p1.U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F₁ τ))) -
          (p2.A_r K τ (p2.U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F₂ τ)))) =
          p1.A_m K τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (F_diff τ)) :=
      fun τ hτ => torusGal_two_data_diff_step ϱ hF hlt hr hClinr_pos hμ D₁ D₂ hD1_32 hZ_eq hZ1_eq hτ
        hMF1 hMF2 hB20 hΔΦ0 hΔcr0 hΔF0 (hF1_s τ hτ) (hF2_s τ hτ)
        (hΔΦ τ hτ) (hΔcr τ hτ) (hΔF τ hτ) (p1.U K (Set.projIcc (-T) 0 hab τ)) (p2.U K (Set.projIcc (-T) 0 hab τ))
        (p1.hU_odd K _) (p2.hU_odd K _) (p2.hU_ap K _) (p1.A_r K) (p2.A_r K) (p1.A_m K)
        (p1.hAr_eq K τ hτ) (p2.hAr_eq K τ hτ) (p1.hAm_eq K τ hτ) (p1.hlin_r τ hτ)
        ⟨(p2.hlin_r τ hτ).2.1, fun g B_r hBr hgp hgc hgh => ((p2.hlin_r τ hτ).2.2 g B_r hBr hgp hgc hgh).2⟩
    obtain ⟨M_W1, hMW1, hW1_bd⟩ := p1.hW_bd K
    obtain ⟨M_W2, hMW2, hW2_bd⟩ := p2.hW_bd K
    have hW_meas : AEStronglyMeasurable
        (fun τ => p1.A_m K τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (F_diff τ)))
        (volume.restrict (Icc (-T) 0)) := by
      refine (incl.continuous.comp_aestronglyMeasurable ((p1.hW_meas K).sub (p2.hW_meas K))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using (hstep τ hτ).2
    have hW_bd : ∀ τ ∈ Icc (-T) 0,
        ‖p1.A_m K τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (F_diff τ))‖ ≤
          ‖incl‖ * (M_W1 + M_W2) := fun τ hτ => by
      rw [← (hstep τ hτ).2]
      exact (incl.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hW1_bd τ hτ) (hW2_bd τ hτ))) (norm_nonneg _))
    have hW_mild : ∀ s : Icc (-T) 0, W s = ∫ τ in (-T)..(s : ℝ),
        (p1.A_m K τ (W (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (F_diff τ))) := fun s => by
      have hi1 : IntervalIntegrable
          (fun τ => p1.A_r K τ (p1.U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F₁ τ)))
          volume (-T) (s : ℝ) :=
        (IntegrableOn.mono_set
          ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W1)).mono' (p1.hW_meas K) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hW1_bd τ hτ))
          (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun τ => p2.A_r K τ (p2.U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F₂ τ)))
          volume (-T) (s : ℝ) :=
        (IntegrableOn.mono_set
          ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_W2)).mono' (p2.hW_meas K) (by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ using hW2_bd τ hτ))
          (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
      change incl (p1.U K s - p2.U K s) = _
      rw [p1.hU_mild K s, p2.hU_mild K s, ← intervalIntegral.integral_sub hi1 hi2,
        ← ContinuousLinearMap.intervalIntegral_comp_comm incl (hi1.sub hi2)]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le s.2.1] at hτ
      exact (hstep τ ⟨hτ.1, hτ.2.trans s.2.2⟩).2
    have hW_ap := p1.hAp_m K F_diff (C_df * ((Δ_Φ + Δ_cr) * B₂ + Δ_F)) (by positivity)
      W hW_odd (‖incl‖ * (M_W1 + M_W2)) (by positivity) hW_meas hW_bd hW_mild (fun τ hτ => (hstep τ hτ).1)
    have hpow : 3 + m = 1 + r := by omega
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro s
    have h1 := Nonlinear.HmLe_mono_m (by omega : m ≤ r)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (p1.U K s) (p1.hU_ap K s))
    have h2 := Nonlinear.HmLe_mono_m (by omega : m ≤ r)
      (torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (p2.U K s) (p2.hU_ap K s))
    have hW_synth : torusGalSynth a_f K m (W s) =
        fun q => torusGalSynth a_f K r (p1.U K s) q - torusGalSynth a_f K r (p2.U K s) q := by
      funext q
      change torusGalSynth a_f K m (incl (p1.U K s - p2.U K s)) q = _
      have hincl_eq : incl (p1.U K s - p2.U K s) = torusGalEmbedCLM ha0 hlt le_rfl (by omega : m ≤ r) (p1.U K s - p2.U K s) := by
        apply Prod.ext; · rfl
        · funext k; rw [torusGalEmbedCLM_apply_mode_lt ha0 hlt le_rfl (by omega) _ k.2]; rfl
      rw [hincl_eq, torusGalSynth_embed ha0 hlt le_rfl (by omega) (by omega), torusGalSynth_sub ha0 hlt K (by omega)]
    have hdiff_hm : HmLe (↑(1 : ℕ)) (stripOfTorus P) m
        (fun q => torusGalSynth a_f K r (p1.U K s) q - torusGalSynth a_f K r (p2.U K s) q)
        ((C_ap_m * C_df) * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * B₂ + Δ_F)) := by
      rw [← hW_synth]
      have hbd_s : √(torusGalNormSq ha0 hlt K m m (W s)) ≤
          (C_ap_m * C_df) * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * B₂ + Δ_F) := by
        have := hW_ap s; rw [hpow] at this; linarith
      simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using
        torusGalSynth_hmLe_of_normSq ha0 hlt hlo_eq hhi_eq (by omega) le_rfl (W s) hbd_s
    exact cylHmOfFn_norm_sub_le (N := 1) le_rfl hPs hB10 hB20 (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h1)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using h2) hdiff_hm
  have hlim_norm : Tendsto (fun K => ‖fK₁ K - fK₂ K‖) atTop (𝓝 ‖p1.f - p2.f‖) :=
    (p1.hf_lim.sub p2.hf_lim).norm
  exact le_of_tendsto hlim_norm (Eventually.of_forall hK_le)

/-- **Master Torus Linear Solver Package (`torusLinearSol_package`):**
For `8 ≤ r`, provides universal constants `C_sol, C_diff, ε_sol > 0` (independent of `μ, T, D, F`)
and for every `μ ∈ Ioc 0 μ₀`, `1 ≤ T`, `T * μ ≤ 1`, a canonical linear solver
`solve : TorusLinData ϱ hF r μ hμ T → (ℝ → ℝ × ℝ → ℝ) → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus (fam μ)) (r - 2))`
satisfying:
- **(A)** Initial condition `0`, uniform `H^r` bound `C_sol * T ^ (3 + r) * M_F`, `OddGraph`, and the
  exact pointwise mild integral equation on `Icc (-T) 0 ×ˢ P.E`;
- **(B)** Two-data `H^{r-2}` Lipschitz / continuous-dependence bound
  `‖solve D₁ F₁ - solve D₂ F₂‖ ≤ C_diff * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * (C_sol * T ^ (3 + r) * M_F2) + Δ_F)`
  whenever `D₁.Z = D₂.Z` and `D₁.Z1 = D₂.Z1`! -/
theorem torusLinearSol_package (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 8 ≤ r) :
    ∃ (C_sol C_diff ε_sol : ℝ), 0 < C_sol ∧ 0 < C_diff ∧ 0 < ε_sol ∧ ε_sol ≤ 1 / 32 ∧
      ∀ {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {T : ℝ} (hT1 : 1 ≤ T), T * μ ≤ 1 →
        let P := fam μ
        let d₀ := torusD0 a_f
        let d₁ := torusD1
        let hab : (-T : ℝ) ≤ 0 := by linarith
        ∃ solve : TorusLinData ϱ hF r μ hμ T → (ℝ → ℝ × ℝ → ℝ) →
            C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) (r - 2)),
          -- (A) Existence, regularity, oddness, initial value, and pointwise mild equation:
          (∀ (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ},
            TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F →
            let f := solve D F
            f ⟨-T, left_mem_Icc.2 hab⟩ = 0 ∧
            (∀ s : Icc (-T) 0, HmLe 1 P r (cylHmRep (f s)) (C_sol * T ^ (3 + r) * M_F)) ∧
            (∀ s : Icc (-T) 0, OddGraph (cylHmRep (f s))) ∧
            (∀ (s : Icc (-T) 0) (q : ℝ × ℝ), q.2 ∈ P.E →
              cylHmRep (f s) q = ∫ τ in (-T)..(s : ℝ),
                (flatLT ϱ d₀ P (cylHmRep (f (Set.projIcc (-T) 0 hab τ))) q -
                  c1T ϱ d₀ d₁ P (D.Z1 τ) q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
                  c2T ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) 0 q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 -
                  D.cr τ q * deriv (fun x => cylHmRep (f (Set.projIcc (-T) 0 hab τ)) (x, q.2)) q.1 +
                  sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
                  sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ τ) (D.Z τ) (D.Z1 τ) (cylHmRep (f (Set.projIcc (-T) 0 hab τ)))) q +
                  sobolevRep 1 (stripOfTorus P) (F τ) q))) ∧
          -- (B) Two-data Lipschitz & continuous-dependence bound in `C(Icc (-T) 0, H^{r-2})`:
          (∀ (D₁ D₂ : TorusLinData ϱ hF r μ hμ T) (F₁ F₂ : ℝ → ℝ × ℝ → ℝ)
            {M_F1 M_F2 Δ_Φ Δ_cr Δ_F : ℝ},
            TorusLinAdmissible ϱ hF r ε_sol hμ D₁ F₁ M_F1 →
            TorusLinAdmissible ϱ hF r ε_sol hμ D₂ F₂ M_F2 →
            D₁.Z = D₂.Z → D₁.Z1 = D₂.Z1 →
            0 ≤ Δ_Φ → 0 ≤ Δ_cr → 0 ≤ Δ_F →
            (∀ s ∈ Icc (-T) 0, ∀ k ≤ (r - 2) + 3, ∀ p : ℝ × ℝ,
              ‖iteratedFDeriv ℝ k (fun w => D₁.Φ s w - D₂.Φ s w) p‖ ≤ Δ_Φ) →
            (∀ s ∈ Icc (-T) 0, HmLe 1 P (r - 2) (fun q => D₁.cr s q - D₂.cr s q) Δ_cr) →
            (∀ s ∈ Icc (-T) 0, HmLe 1 P (r - 2) (fun q => F₁ s q - F₂ s q) Δ_F) →
            ‖solve D₁ F₁ - solve D₂ F₂‖ ≤
              C_diff * T ^ (1 + r) * ((Δ_Φ + Δ_cr) * (C_sol * T ^ (3 + r) * M_F2) + Δ_F)) := by
  let m : ℕ := r - 2
  have ha0 : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  obtain ⟨C_lin_r, ε_lin_r, hClinr_pos, hεlinr_pos, hεlinr_32, hLin_r⟩ :=
    exists_torusGalLinOp_and_sol ϱ hF r (by omega)
  obtain ⟨C_lin_m, ε_lin_m, hClinm_pos, hεlinm_pos, _, hLin_m⟩ :=
    exists_torusGalLinOp_and_sol ϱ hF m (by omega)
  obtain ⟨C_ap_r, ε_ap_r, hCapr_pos, hεapr_pos, hAp_r⟩ :=
    torusGalSol_apriori_bound ϱ hF r (by omega) C_lin_r hClinr_pos
  obtain ⟨C_ap_m, ε_ap_m, hCapm_pos, hεapm_pos, hAp_m⟩ :=
    torusGalSol_apriori_bound ϱ hF m (by omega) C_lin_m hClinm_pos
  set C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose
  have hCfld_pos : 0 < C_fld := (field_full_Hm_bounds ha0 hlt zero_le_one m (by omega)).choose_spec.1
  set C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose
  have hCdx_pos : 0 < C_dx := (dx_cm_bound_of_cm_succ ha0 hlt m).choose_spec.1
  set C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose
  have hCmulm_pos : 0 < C_mul_m := (squareFam_HmLeJ_mul_of_Cm hF m m).choose_spec.1
  set C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose
  have hCalgm_pos : 0 < C_alg_m := (hmLeRaw_mul_hm ha0 hlt (m := m) (by omega)).choose_spec.1
  set C_df : ℝ := C_mul_m * C_fld + C_alg_m + C_fld + C_mul_m * C_dx * C_fld + 1
  have hCdf_pos : 0 < C_df := by dsimp only [C_df]; positivity
  set C_ext2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose
  have hCext2_pos : 0 < C_ext2 := (StripExt.stripExtOp_contDiff_and_bound ha0 hlt 2).choose_spec.1
  set ε_sol : ℝ := min ε_lin_r (min ε_lin_m (min ε_ap_r (min ε_ap_m (1 / (32 * (C_ext2 + 1))))))
  have hεsol_pos : 0 < ε_sol := by dsimp only [ε_sol]; positivity
  have hε_linr : ε_sol ≤ ε_lin_r := min_le_left _ _
  have hε_linm : ε_sol ≤ ε_lin_m := (min_le_right _ _).trans (min_le_left _ _)
  have hε_apr : ε_sol ≤ ε_ap_r := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_apm : ε_sol ≤ ε_ap_m := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_ext : ε_sol ≤ 1 / (32 * (C_ext2 + 1)) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hε_32 : ε_sol ≤ 1 / 32 := hε_linr.trans hεlinr_32
  refine ⟨C_ap_r, C_ap_m * C_df, ε_sol, hCapr_pos, by positivity, hεsol_pos, hε_32, ?_⟩
  intro μ hμ T hT1 hTμ
  dsimp only
  let P := fam μ; let d₀ := torusD0 a_f; let d₁ := torusD1
  have hP : P.IsTorus := hF.torus μ hμ
  have hlo_eq : P.lo = a_f := hF.lo_eq μ hμ
  have hhi_eq : P.hi = π - a_f := hF.hi_eq μ hμ
  have hT_pos : 0 < T := by linarith
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hbuild : ∀ (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ},
      TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F →
      Nonempty (TorusGalSolPkg ϱ hF hlt r hr C_lin_r C_ap_r C_ap_m hμ hab D F M_F) := by
    intro D F M_F hAdm
    have hMF := hAdm.1
    let D_m : TorusLinData ϱ hF m μ hμ T :=
      D.weaken (by omega) hAdm.2.2.2.2.2.2.1 hAdm.2.2.2.2.2.2.2.1
    have hex_r := fun K => hLin_r μ hμ T hT_pos D (hAdm.2.1.trans hε_linr) K
    choose A_r M_Ar hMAr hAr_bd hAr_meas hAr_eq _ hAr_lin hAr_sol using hex_r
    have hex_m := fun K => hLin_m μ hμ T hT_pos D_m (hAdm.2.1.trans hε_linm) K
    choose A_m M_Am hMAm hAm_bd hAm_meas hAm_eq _ hAm_lin _ using hex_m
    have hex_U := fun K => hAr_sol K F M_F hMF hAdm.2.2.2.2.2.2.2.2.1 hAdm.2.2.2.2.2.2.2.2.2
    choose U hU_spec _ using hex_U
    have hU_mild : ∀ K (s : Icc (-T) 0), U K s = ∫ τ in (-T)..(s : ℝ),
        (A_r K τ (U K (Set.projIcc (-T) 0 hab τ)) + torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ))) :=
      fun K => (hU_spec K).1
    have hU_odd : ∀ K (s : Icc (-T) 0), IsOddTorusGal a_f K r (U K s) := fun K => (hU_spec K).2
    have hW_props := fun K => torusGal_integrand_meas_and_bd ha0 hlt hP hlo_eq hhi_eq (by omega) hab
      (A_r K) (hMAr K) (hAr_bd K) (hAr_meas K) F hMF
      (fun τ hτ => (hAdm.2.2.2.2.2.2.2.2.1 τ hτ).2.2) hAdm.2.2.2.2.2.2.2.2.2 (U K)
    have hU_ap : ∀ K (s : Icc (-T) 0), √(torusGalNormSq ha0 hlt K r r (U K s)) ≤ C_ap_r * T ^ (3 + r) * M_F := fun K => by
      obtain ⟨M_W, hMW, hmeas, hbd⟩ := hW_props K
      exact hAp_r hμ hT1 hTμ D (hAdm.2.1.trans hε_apr) (hAdm.2.2.1.trans hε_apr)
        (hAdm.2.2.2.1.trans hε_apr) (hAdm.2.2.2.2.1.trans hε_apr) (hAdm.2.2.2.2.2.1.trans hε_apr)
        (A_r K) hMF (U K) (hU_odd K) hMW hmeas hbd (hU_mild K) (hAr_eq K) (hAr_lin K)
        (fun τ hτ => (hAdm.2.2.2.2.2.2.2.2.1 τ hτ).2.2)
    have hTpow_le : T ^ (3 + m) * (√(T * D.M_cr) + D.M_cr) ≤ ε_ap_m := by
      have h1 : T ^ (3 + m) ≤ T ^ (3 + r) := pow_le_pow_right₀ hT1 (by omega)
      have hMcr0 := D.hMcr0
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hAdm.2.2.2.2.2.1.trans hε_apm)
    have hAp_m_app : ∀ (K : ℕ) (G : ℝ → ℝ × ℝ → ℝ) (M_G : ℝ) (_hMG : 0 ≤ M_G)
        (W : C(Icc (-T) 0, TorusGal a_f K m)),
        (∀ s : Icc (-T) 0, IsOddTorusGal a_f K m (W s)) →
        ∀ (M_W : ℝ) (_hMW : 0 ≤ M_W),
        AEStronglyMeasurable
          (fun τ => A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
            torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (G τ)))
          (volume.restrict (Icc (-T) 0)) →
        (∀ τ ∈ Icc (-T) 0,
          ‖A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
            torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (G τ))‖ ≤ M_W) →
        (∀ s : Icc (-T) 0, W s = ∫ τ in (-T)..(s : ℝ),
          (A_m K τ (W (Set.projIcc (-T) 0 hab τ)) +
            torusGalProj a_f K m (sobolevRep 1 (stripOfTorus P) (G τ)))) →
        (∀ τ ∈ Icc (-T) 0, HmLe 1 P m (G τ) M_G) →
        ∀ s : Icc (-T) 0, √(torusGalNormSq ha0 hlt K m m (W s)) ≤ C_ap_m * T ^ (3 + m) * M_G :=
      fun K G M_G hMG W hW_odd M_W hMW hmeas hbd hmild hG =>
        hAp_m hμ hT1 hTμ D_m (hAdm.2.1.trans hε_apm) (hAdm.2.2.1.trans hε_apm)
          (hAdm.2.2.2.1.trans hε_apm) (hAdm.2.2.2.2.1.trans hε_apm) hTpow_le
          (A_m K) hMG W hW_odd hMW hmeas hbd hmild (hAm_eq K) (hAm_lin K) hG
    have hlin_r_short : ∀ s ∈ Icc (-T) 0,
        (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin_r * D.δ)) ∧
        (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
          CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
        (∀ (g : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 g →
          ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r g B_r →
          HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_r * D.δ * B_r) ∧
          HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_r * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_r)) :=
      fun s hs => ⟨(hAr_lin 0 s hs).1, (hAr_lin 0 s hs).2.1,
        fun g B_r hBr hgp hgc hgh => ((hAr_lin 0 s hs).2.2 g B_r hBr hgp hgc hgh).1 r B_r le_rfl hBr hgh⟩
    have hlin_m_short : ∀ s ∈ Icc (-T) 0,
        ∀ (g : ℝ × ℝ → ℝ) (B_m : ℝ), 0 ≤ B_m → PerX 1 g →
          ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P m g B_m →
          HmLe 1 P m (R1Op ϱ d₀ d₁ P (D.Z1 s) g) (C_lin_m * D.δ * B_m) ∧
          HmLe 1 P m (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) g) (C_lin_m * (D.δ ^ 2 + D.δ_rem + D.Λ) * B_m) :=
      fun s hs g B_m hBm hgp hgc hgh => ((hAm_lin 0 s hs).2.2 g B_m hBm hgp hgc hgh).1 m B_m le_rfl hBm hgh
    obtain ⟨f, hf_lim, hf_init, hf_hm, hf_odd, hf_mild⟩ :=
      torusGal_cauchy_limit ϱ hF hlt hr hClinr_pos hClinm_pos hCapr_pos hCapm_pos hε_32 hε_ext
        hμ hT1 D F hAdm A_r A_m U hU_odd hU_ap
        (fun K => (hW_props K).choose_spec.2.1)
        (fun K => ⟨(hW_props K).choose, (hW_props K).choose_spec.1, (hW_props K).choose_spec.2.2⟩)
        hU_mild hAr_eq hAm_eq hlin_r_short hlin_m_short hAp_m_app
    exact ⟨⟨A_r, A_m, U, f, hU_odd, hU_ap,
      (fun K => (hW_props K).choose_spec.2.1),
      (fun K => ⟨(hW_props K).choose, (hW_props K).choose_spec.1, (hW_props K).choose_spec.2.2⟩),
      hU_mild, hAr_eq, hAm_eq, hlin_r_short, hAp_m_app, hf_lim, hf_init, hf_hm, hf_odd, hf_mild⟩⟩
  let pkgOf : ∀ (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ},
      TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F →
      TorusGalSolPkg ϱ hF hlt r hr C_lin_r C_ap_r C_ap_m hμ hab D F M_F :=
    fun D F _ hAdm => Classical.choice (hbuild D F hAdm)
  classical
  let solve : TorusLinData ϱ hF r μ hμ T → (ℝ → ℝ × ℝ → ℝ) → C(Icc (-T) 0, CylHmSub 1 (stripOfTorus P) m) :=
    fun D F =>
      if h : ∃ M_F, TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F then
        (pkgOf D F h.choose_spec).f
      else 0
  have hsolve_eq : ∀ (D : TorusLinData ϱ hF r μ hμ T) (F : ℝ → ℝ × ℝ → ℝ) {M_F : ℝ}
      (hAdm : TorusLinAdmissible ϱ hF r ε_sol hμ D F M_F),
      solve D F = (pkgOf D F hAdm).f := by
    intro D F M_F hAdm
    have hex : ∃ M, TorusLinAdmissible ϱ hF r ε_sol hμ D F M := ⟨M_F, hAdm⟩
    dsimp only [solve]
    rw [dite_eq_left hex]
    have h0_hm : ∀ s ∈ Icc (-T) 0, HmLe 1 P m (fun _ : ℝ × ℝ => (0 : ℝ)) 0 := fun s hs => by
      have hsm := Nonlinear.HmLe_smul (0 : ℝ) (Nonlinear.HmLe_mono_m (by omega : m ≤ r) (hAdm.2.2.2.2.2.2.2.2.1 s hs).2.2)
      simpa only [zero_mul, abs_zero] using hsm
    have h0 := torusGalSolPkg_two_dist ϱ hF hlt hr hClinr_pos hCapr_pos hCapm_pos hμ hT1 hab
      hex.choose_spec.1 hAdm.1 (hex.choose_spec.2.1.trans hε_32)
      (fun s hs => (hex.choose_spec.2.2.2.2.2.2.2.2.1 s hs).2.2)
      (fun s hs => (hAdm.2.2.2.2.2.2.2.2.1 s hs).2.2)
      rfl rfl le_rfl le_rfl le_rfl
      (fun s _ k _ p => by simp)
      (fun s hs => by
        have hzero : (fun q : ℝ × ℝ => D.cr s q - D.cr s q) = fun _ => 0 := funext fun _ => sub_self _
        rw [hzero]; exact h0_hm s hs)
      (fun s hs => by
        have hzero : (fun q : ℝ × ℝ => F s q - F s q) = fun _ => 0 := funext fun _ => sub_self _
        rw [hzero]; exact h0_hm s hs)
      (pkgOf D F hex.choose_spec) (pkgOf D F hAdm)
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by simpa using h0) (norm_nonneg _)))
  refine ⟨solve, ?_, ?_⟩
  · intro D F M_F hAdm
    rw [hsolve_eq D F hAdm]
    exact ⟨(pkgOf D F hAdm).hf_init, (pkgOf D F hAdm).hf_hm, (pkgOf D F hAdm).hf_odd, (pkgOf D F hAdm).hf_mild⟩
  · intro D₁ D₂ F₁ F₂ M_F1 M_F2 Δ_Φ Δ_cr Δ_F hAdm1 hAdm2 hZ hZ1 hΔΦ0 hΔcr0 hΔF0 hΔΦ hΔcr hΔF
    rw [hsolve_eq D₁ F₁ hAdm1, hsolve_eq D₂ F₂ hAdm2]
    exact torusGalSolPkg_two_dist ϱ hF hlt hr hClinr_pos hCapr_pos hCapm_pos hμ hT1 hab
      hAdm1.1 hAdm2.1 (hAdm1.2.1.trans hε_32)
      (fun s hs => (hAdm1.2.2.2.2.2.2.2.2.1 s hs).2.2)
      (fun s hs => (hAdm2.2.2.2.2.2.2.2.2.1 s hs).2.2)
      hZ hZ1 hΔΦ0 hΔcr0 hΔF0 hΔΦ hΔcr hΔF (pkgOf D₁ F₁ hAdm1) (pkgOf D₂ F₂ hAdm2)

end SQG.NonlinClose2

